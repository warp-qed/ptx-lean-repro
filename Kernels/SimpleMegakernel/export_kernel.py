"""Strict AST decoder for this two-CTA atomic-dispatch kernel."""
from pathlib import Path
import argparse
import importlib.util
import re
import sys

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
spec = importlib.util.spec_from_file_location(
    "tx_verify_parse_ptx", ROOT/"Frontend/vendor/tx_verify/parse_ptx.py")
parser = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = parser
spec.loader.exec_module(parser)
BEGIN, END = "-- BEGIN GENERATED PROGRAM", "-- END GENERATED PROGRAM"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def atom(o, kind):
    require(o.kind == kind and not o.children, f"expected {kind}")
    return o.text

def reg(o, bank):
    text = atom(o, "register")
    pattern = {"word": r"%r([0-2])", "ptr": r"%rd([0-2])",
               "pred": r"%p([0-1])"}[bank]
    m = re.fullmatch(pattern, text)
    require(m is not None, f"invalid {bank} register {text}")
    return int(m[1])

def addr(o):
    require(o.kind == "address" and len(o.children) == 1, "unsupported address")
    return o.children[0]

def literal(o):
    s = atom(o, "literal")
    require(s.isdecimal() and int(s) < 2**32, "expected u32 immediate")
    return int(s)

def decode(source):
    p = parser.parse(source)
    require(p.directives == [[".version","7.0"],[".target","sm_80"],
                             [".address_size","64"]], "unsupported module directives")
    require(not p.globals and len(p.functions)==1, "expected one entry")
    f = p.functions[0]
    expected = [".visible",".entry","simple_megakernel","(",".param",".u64","counter",
                ",",".param",".u64","x",",",".param",".u64","y",")",
                ".reqntid","1",",","1",",","1"]
    require(f.header == expected and not f.declaration, "unsupported entry contract")
    declarations = [[".reg",".b32","%r","<","3",">"],
                    [".reg",".b64","%rd","<","3",">"],
                    [".reg",".pred","%p","<","2",">"]]
    require([s.tokens for s in f.body[:3]]==declarations and
            all(s.kind=="declaration" for s in f.body[:3]), "unsupported declarations")
    labels, body = {}, []
    for s in f.body[3:]:
        if s.kind == "label":
            require(s.text not in labels, "duplicate label")
            labels[s.text] = len(body)
        else:
            require(s.kind=="instruction", "unsupported statement")
            body.append(s)
    require(len(body)==15 and body[-1].opcode=="ret", "expected 15 instructions and final ret")
    lean, reads, writes, successors = [], [], [], []
    for pc,s in enumerate(body):
        xs = s.operands
        require(not s.negated, "negated predicates are unsupported")
        require(not s.predicate or s.opcode=="bra", "only branches may be predicated")
        rd,wr = set(),set()
        def arity(n):
            require(len(xs)==n, f"{s.opcode}: wrong operand count")
        def read(o, bank):
            n=reg(o,bank);rd.add((bank,n));return n
        def write(o, bank):
            n=reg(o,bank);wr.add((bank,n));return n
        edges = [pc+1]
        if s.opcode=="ld.param.u64":
            arity(2);d=write(xs[0],"ptr");cell=atom(addr(xs[1]),"symbol")
            require(cell in ("counter","x","y"), "unknown parameter")
            ins=f".param {d} .{cell}"
        elif s.opcode=="atom.global.relaxed.gpu.add.u32":
            arity(3);d=write(xs[0],"word");ptr=read(addr(xs[1]),"ptr");n=literal(xs[2])
            ins=f".atomicAdd {d} {ptr} {n}"
        elif s.opcode=="setp.eq.u32":
            arity(3);d=write(xs[0],"pred");src=read(xs[1],"word");n=literal(xs[2])
            ins=f".setEq {d} {src} {n}"
        elif s.opcode=="bra":
            arity(1);label=atom(xs[0],"symbol")
            require(label in labels,"undefined label")
            target=labels[label]
            require(pc < target < len(body),"only forward in-range branches supported")
            if s.predicate:
                pred=parser.Operand("register",s.predicate)
                n=read(pred,"pred");pred_lean=f"(some {n})";edges=[pc+1,target]
            else:
                pred_lean="none";edges=[target]
            ins=f".branch {pred_lean} {target}"
        elif s.opcode=="mov.u32":
            arity(2);d=write(xs[0],"word");n=literal(xs[1]);ins=f".mov {d} {n}"
        elif s.opcode=="st.global.u32":
            arity(2);ptr=read(addr(xs[0]),"ptr");src=read(xs[1],"word")
            ins=f".store {ptr} {src}"
        elif s.opcode=="ret":
            arity(0);ins=".ret";edges=[]
        else:
            raise ValueError("unsupported opcode: "+s.opcode)
        lean.append(ins);reads.append(rd);writes.append(wr);successors.append(edges)
    # Forward CFG permits a single topological pass. A register must be
    # initialized on every syntactically possible incoming path.
    incoming={0:set()}
    for pc in range(len(body)):
        require(pc in incoming, "unreachable instruction outside this fragment")
        require(reads[pc] <= incoming[pc], f"uninitialized register at pc {pc}")
        state=incoming[pc] | writes[pc]
        for dst in successors[pc]:
            require(dst < len(body), "fallthrough outside program")
            incoming[dst] = incoming[dst] & state if dst in incoming else set(state)
    return p.source_sha256,lean

def generated(source):
    digest,ins=decode(source)
    return (BEGIN+"\ndef program : List Instr := [\n"+
            ",\n".join("  "+i for i in ins)+"\n]\n"+END)

def update(check):
    p=KERNEL/"Kernel.lean";text=p.read_text()
    require(text.count(BEGIN)==text.count(END)==1,"invalid generation markers")
    start,end=text.index(BEGIN),text.index(END)+len(END)
    new=text[:start]+generated((KERNEL/"kernel.ptx").read_text())+text[end:]
    if check:
        require(new==text,"SimpleMegakernel PTX/Lean drift: regenerate the program region")
        print("SimpleMegakernel: PTX/Lean region matches.")
    else:
        p.write_text(new);print("Updated SimpleMegakernel program region.")

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--check",action="store_true")
    try:update(ap.parse_args().check)
    except (ValueError,IndexError) as e:raise SystemExit(str(e))
