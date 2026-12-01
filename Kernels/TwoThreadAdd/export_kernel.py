"""Strict adapter for the initial, straight-line two-thread PTX fragment.
The vendored parser builds an AST; this adapter rejects unsupported AST nodes.
This translator is outside the Lean trusted kernel; translation correctness is
reviewed/tested, not proved. Run with project .venv/bin/python (stdlib only).
"""
from pathlib import Path
import argparse
import importlib.util
import sys

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
VENDOR = ROOT / "Frontend/vendor/tx_verify/parse_ptx.py"
spec = importlib.util.spec_from_file_location("tx_verify_parse_ptx", VENDOR)
parser = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = parser
spec.loader.exec_module(parser)

BEGIN = "-- BEGIN GENERATED PROGRAM"
END = "-- END GENERATED PROGRAM"

def require(condition, message):
    if not condition:
        raise ValueError(message)

def atom(o, kind):
    require(o.kind == kind and not o.children, f"expected {kind}, got {o}")
    return o.text

def reg(o, wide=False):
    import re
    text = atom(o, "register")
    pattern, count = (r"%rd([0-7])", 8) if wide else (r"%r([0-3])", 4)
    match = re.fullmatch(pattern, text)
    require(match is not None, f"register outside declared bank: {text}")
    return int(match[1])

def address_operand(o):
    require(o.kind == "address" and len(o.children) == 1, "unsupported address")
    return o.children[0]

def decode(source):
    p = parser.parse(source)
    require(p.directives == [[".version", "7.0"], [".target", "sm_80"],
                             [".address_size", "64"]], "unsupported module directives")
    require(not p.globals and len(p.functions) == 1, "expected one entry, no globals")
    f = p.functions[0]
    expected = [".visible", ".entry", "two_thread_add", "(", ".param", ".u64", "a",
                ",", ".param", ".u64", "b", ",", ".param", ".u64", "c", ")",
                ".reqntid", "2", ",", "1", ",", "1"]
    require(f.header == expected and not f.declaration, "unsupported entry/launch contract")
    declarations = [[".reg", ".b32", "%r", "<", "4", ">"],
                    [".reg", ".b64", "%rd", "<", "8", ">"]]
    require([s.tokens for s in f.body[:2]] == declarations, "unsupported declarations")
    require(all(s.kind == "declaration" for s in f.body[:2]), "missing register declarations")
    words, ptrs, result = set(), set(), []
    body = f.body[2:]
    for pos, s in enumerate(body):
        require(s.kind == "instruction" and not s.predicate and not s.negated,
                "only unpredicated straight-line instructions are supported")
        op, xs = s.opcode, s.operands
        def arity(n):
            require(len(xs) == n, f"{op}: expected {n} operands")
        def read(o, wide=False):
            n = reg(o, wide)
            require(n in (ptrs if wide else words), f"uninitialized register in {op}")
            return n
        if op == "ld.param.u64":
            arity(2); d = reg(xs[0], True); b = atom(address_operand(xs[1]), "symbol")
            require(b in ("a", "b", "c"), "unknown parameter")
            lean = f".param {d} .{b}"; ptrs.add(d)
        elif op == "mov.u32":
            arity(2); d = reg(xs[0])
            require(atom(xs[1], "register") == "%tid.x", "only %tid.x supported")
            lean = f".tid {d}"; words.add(d)
        elif op == "mul.wide.u32":
            arity(3); d, a = reg(xs[0], True), read(xs[1])
            k = atom(xs[2], "literal")
            require(k.isdecimal() and 0 <= int(k) < 2**32, "expected u32 literal")
            lean = f".mulWide {d} {a} {int(k)}"; ptrs.add(d)
        elif op == "add.u64":
            arity(3); d, a, b = reg(xs[0], True), read(xs[1], True), read(xs[2], True)
            lean = f".addPtr {d} {a} {b}"; ptrs.add(d)
        elif op == "ld.global.u32":
            arity(2); d, a = reg(xs[0]), read(address_operand(xs[1]), True)
            lean = f".load {d} {a}"; words.add(d)
        elif op == "add.u32":
            arity(3); d, a, b = reg(xs[0]), read(xs[1]), read(xs[2])
            lean = f".addWord {d} {a} {b}"; words.add(d)
        elif op == "st.global.u32":
            arity(2); a, r = read(address_operand(xs[0]), True), read(xs[1])
            lean = f".store {a} {r}"
        elif op == "ret":
            arity(0); require(pos == len(body)-1, "ret must be last")
            lean = ".ret"
        else:
            raise ValueError(f"unsupported opcode: {op}")
        result.append(lean)
    require(result and result[-1] == ".ret", "missing final ret")
    return p.source_sha256, result

def generated(source):
    digest, instructions = decode(source)
    return (BEGIN + "\n-- PTX SHA256: " + digest +
            "\ndef program : List Instr := [\n" +
            ",\n".join("  " + s for s in instructions) + "\n]\n" + END)

def update(check=False):
    folder = KERNEL
    target = folder / "Kernel.lean"
    text = target.read_text(encoding="utf-8")
    require(text.count(BEGIN) == text.count(END) == 1, "invalid generation markers")
    start, end = text.index(BEGIN), text.index(END) + len(END)
    new = text[:start] + generated((folder/"kernel.ptx").read_text(encoding="utf-8")) + text[end:]
    if check:
        require(new == text, "PTX/Lean drift: regenerate with Kernels/TwoThreadAdd/export_kernel.py")
        print("PTX/Lean generated region matches.")
    else:
        target.write_text(new, encoding="utf-8")
        print("Updated only TwoThreadAdd/Kernel.lean generated region.")

if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--check", action="store_true")
    try:
        update(args.parse_args().check)
    except (ValueError, IndexError) as e:
        raise SystemExit(str(e))
