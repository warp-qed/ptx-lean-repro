"""Paper/source/result correspondence audit for SimpleMegakernel.
The executor below reads PTX AST directly; it does not call export_kernel.decode
or Lean's step/run. It shares the vendored syntax parser, which is a trust limit.
"""
from pathlib import Path
from html.parser import HTMLParser
from dataclasses import dataclass, replace
from collections import deque, defaultdict
from math import comb
import argparse
import hashlib
import importlib.util
import json
import subprocess
import sys

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
URL = "https://arxiv.org/html/2611.04447v1"
CACHE = ROOT/".isolation/references/2611.04447v1.html"
spec = importlib.util.spec_from_file_location(
    "paper_audit_ptx_parser", ROOT/"Frontend/vendor/tx_verify/parse_ptx.py")
parser = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = parser
spec.loader.exec_module(parser)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(ok, message):
    if not ok:
        raise ValueError(message)

class Listing(HTMLParser):
    def __init__(self):
        super().__init__()
        self.lines, self.depth, self.buf = [], 0, []
    def handle_starttag(self, tag, attrs):
        if tag == "div":
            if self.depth:
                self.depth += 1
            elif "ltx_listingline" in dict(attrs).get("class", "").split():
                self.depth, self.buf = 1, []
    def handle_data(self, text):
        if self.depth:
            self.buf.append(text)
    def handle_endtag(self, tag):
        if tag == "div" and self.depth:
            self.depth -= 1
            if not self.depth:
                self.lines.append("".join(self.buf).strip())

def parse_program(source):
    p = parser.parse(source)
    require(len(p.functions) == 1, "expected one function")
    ins, labels = [], {}
    for s in p.functions[0].body:
        if s.kind == "label":
            labels[s.text] = len(ins)
        elif s.kind == "instruction":
            ins.append(s)
        else:
            require(s.kind == "declaration", "unsupported AST statement")
    return ins, labels

def operand(o):
    return [o.kind, o.text, [operand(c) for c in o.children]]

def canonical(ins, labels, skip=0):
    result = []
    for s in ins[skip:]:
        operands = [operand(o) for o in s.operands]
        if s.opcode == "bra":
            require(s.operands[0].text in labels, "unknown branch label")
            operands = [["target_pc", labels[s.operands[0].text]-skip]]
        result.append([s.opcode, s.predicate, s.negated, operands])
    return result

def extract_reference(raw):
    text = raw.decode()
    start = text.index('id="S4.SS2"')
    end = text.index('id="S5"', start)
    p = Listing()
    p.feed(text[start:end])
    body = "\n".join(p.lines)
    wrapped = (".version 7.0\n.target sm_80\n.address_size 64\n"
               ".visible .entry reference() {\n"
               ".reg .b32 %r<3>;\n.reg .b64 %rd<3>;\n.reg .pred %p<2>;\n"
               + body + "\n}\n")
    ins, labels = parse_program(wrapped)
    require(len(ins) == 12, "paper listing shape changed; review reference")
    return {
        "url": URL+"#S4.SS2",
        "version": "2611.04447v1",
        "html_sha256": sha(raw),
        "published_listing_instruction_count": len(ins),
        "paper_reported_full_entry_instruction_count": 15,
        "body": canonical(ins, labels),
        "reviewed_claims": {
            "ctas": 2, "threads_per_cta": 1, "dtype": "u32",
            "counter_initial": 0, "outputs_initial": "unconstrained",
            "output_order": ["x", "y", "counter"], "result": [1, 2, 2],
            "ticket_pairs": [[0, 1], [1, 0]],
        },
    }

@dataclass(frozen=True)
class Thread:
    pc: int = 0
    regs: tuple = (None, None, None)
    ptrs: tuple = (None, None, None)
    preds: tuple = (None, None)
    exited: bool = False
    pending: tuple | None = None
    steps: int = 0
    atomics: int = 0

PARAMS = {"counter": 4096, "x": 8192, "y": 12288}
SLOTS = {4096: 0, 8192: 1, 12288: 2}
MASK = 2**32-1

def index(o, prefix):
    require(o.kind == "register" and o.text.startswith(prefix), "bad register")
    return int(o.text[len(prefix):])

def read(values, idx):
    require(0 <= idx < len(values) and values[idx] is not None, "uninitialized register")
    return values[idx]

def updated(values, idx, value):
    result = list(values)
    result[idx] = value
    return tuple(result)

def address(o, t):
    require(o.kind == "address" and len(o.children) == 1, "unsupported address")
    return read(t.ptrs, index(o.children[0], "%rd"))

def advance(ins, labels, t, mem, split_atomic=False):
    """One CTA instruction, or one half of an intentionally non-atomic control."""
    t = replace(t, steps=t.steps+1)
    if t.pending is not None:
        dst, slot, old, delta = t.pending
        m = list(mem)
        m[slot] = (old+delta) & MASK
        return replace(t, pc=t.pc+1, regs=updated(t.regs, dst, old),
                       pending=None, atomics=t.atomics+1), tuple(m)
    require(not t.exited and t.pc < len(ins), "bad PC")
    s = ins[t.pc]
    xs = s.operands
    execute = True
    if s.predicate:
        pred = read(t.preds, int(s.predicate[2:]))
        execute = not pred if s.negated else pred
    if not execute:
        return replace(t, pc=t.pc+1), mem
    nxt = replace(t, pc=t.pc+1)
    if s.opcode == "ld.param.u64":
        dst = index(xs[0], "%rd")
        value = PARAMS[xs[1].children[0].text]
        return replace(nxt, ptrs=updated(t.ptrs, dst, value)), mem
    if s.opcode == "atom.global.relaxed.gpu.add.u32":
        dst, slot, delta = index(xs[0], "%r"), SLOTS[address(xs[1], t)], int(xs[2].text)
        old = mem[slot]
        if split_atomic:
            return replace(t, pending=(dst, slot, old, delta)), mem
        m = list(mem)
        m[slot] = (old+delta) & MASK
        return replace(nxt, regs=updated(t.regs, dst, old), atomics=t.atomics+1), tuple(m)
    if s.opcode == "setp.eq.u32":
        dst = index(xs[0], "%p")
        value = read(t.regs, index(xs[1], "%r")) == int(xs[2].text)
        return replace(nxt, preds=updated(t.preds, dst, value)), mem
    if s.opcode == "bra":
        return replace(t, pc=labels[xs[0].text]), mem
    if s.opcode == "mov.u32":
        return replace(nxt, regs=updated(t.regs, index(xs[0], "%r"), int(xs[1].text)&MASK)), mem
    if s.opcode == "st.global.u32":
        m = list(mem)
        m[SLOTS[address(xs[0], t)]] = read(t.regs, index(xs[1], "%r"))
        return nxt, tuple(m)
    if s.opcode == "ret":
        return replace(nxt, exited=True), mem
    raise ValueError("executor does not model opcode "+s.opcode)

def explore(source, initial_xy=(0, 0), split_atomic=False):
    """All instruction interleavings for a fixed concrete launch; no output filter."""
    ins, labels = parse_program(source)
    start = ((Thread(), Thread()), (0, *initial_xy))
    queue, seen = deque([start]), {start}
    paths = defaultdict(int)
    paths[start] = 1
    outcomes, tickets, steps, atomics = set(), set(), set(), set()
    edges = schedules = terminals = 0
    while queue:
        state = queue.popleft()
        threads, mem = state
        if all(t.exited for t in threads):
            terminals += 1
            schedules += paths[state]
            outcomes.add((mem[1], mem[2], mem[0]))
            tickets.add(tuple(t.regs[0] for t in threads))
            steps.add(tuple(t.steps for t in threads))
            atomics.add(tuple(t.atomics for t in threads))
            continue
        for tid in (0, 1):
            if threads[tid].exited:
                continue
            nt, nm = advance(ins, labels, threads[tid], mem, split_atomic)
            ts = list(threads)
            ts[tid] = nt
            successor = (tuple(ts), nm)
            edges += 1
            paths[successor] += paths[state]
            if successor not in seen:
                seen.add(successor)
                require(len(seen) <= 100000, "state limit reached; not a completed enumeration")
                queue.append(successor)
    return {
        "initial_xy": list(initial_xy), "states": len(seen), "transitions": edges,
        "terminal_states": terminals, "complete_instruction_schedules": schedules,
        "outcomes_x_y_counter": sorted(map(list, outcomes)),
        "ticket_pairs": sorted(map(list, tickets)),
        "dynamic_step_pairs": sorted(map(list, steps)),
        "rmw_count_pairs": sorted(map(list, atomics)),
    }

def audit(refresh=False):
    reference = json.loads((KERNEL/"paper_reference.json").read_text())
    refreshed = False
    if refresh:
        CACHE.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["curl", "-fsSL", "--connect-timeout", "10", "--max-time", "30",
                        URL, "-o", str(CACHE)], check=True)
        fetched = extract_reference(CACHE.read_bytes())
        require(fetched["body"] == reference["body"], "downloaded paper/reference mismatch")
        require(fetched["html_sha256"] == reference["html_sha256"],
                "pinned paper HTML changed; review the source capture before updating it")
        refreshed = True
    source = (KERNEL/"kernel.ptx").read_text()
    ins, labels = parse_program(source)
    wrapper = [
        ["ld.param.u64", "", False, [["register", "%rd"+str(i), []],
         ["address", "", [["symbol", name, []]]]]]
        for i, name in enumerate(("counter", "x", "y"))
    ]
    require(canonical(ins[:3], labels) == wrapper, "address parameter wrapper mismatch")
    require(canonical(ins, labels, 3) == reference["body"], "paper PTX payload differs")
    positive = [explore(source, xy) for xy in [(0, 0), (MASK, 0x12345678), (1, 2)]]
    # The first atomic is instruction 4. Before it the other CTA may take k
    # parameter loads (0..3); afterward the two paths have 6 and 11-k steps.
    expected_schedules = 2 * sum(comb(3+k, k)*comb(17-k, 6) for k in range(4))
    for case in positive:
        require(case["complete_instruction_schedules"] == expected_schedules,
                "enumeration count differs from independent combinatorial count")
        require(case["outcomes_x_y_counter"] == [[1, 2, 2]], "wrong reference result")
        require(case["ticket_pairs"] == [[0, 1], [1, 0]], "missing or extra ticket ordering")
        require(case["rmw_count_pairs"] == [[1, 1]], "RMW count differs")
    mutants = {
        "wrong_x_value": source.replace("mov.u32 %r1, 1;", "mov.u32 %r1, 2;"),
        "wrong_second_ticket_test": source.replace(
            "setp.eq.u32 %p1, %r0, 1;", "setp.eq.u32 %p1, %r0, 2;"),
    }
    negative = {}
    for name, variant in mutants.items():
        require(variant != source, "mutation was not applied")
        result = explore(variant)
        expected = [[2, 2, 2]] if name == "wrong_x_value" else [[1, 0, 2]]
        require(result["outcomes_x_y_counter"] == expected, "mutant outcome differs")
        negative[name] = {"mutant_sha256": sha(variant.encode()), "enumeration": result}
    nonatomic = explore(source, split_atomic=True)
    require([0, 0] in nonatomic["ticket_pairs"], "lost-update control did not expose duplicate tickets")
    require([1, 0, 1] in nonatomic["outcomes_x_y_counter"], "lost update not detected")
    # This control changes atomic semantics; it is not an execution of the original PTX.
    negative["intentionally_split_rmw_control"] = nonatomic
    report = {
        "schema_version": 1, "paper": reference["url"],
        "paper_html_sha256_at_reference_capture": reference["html_sha256"],
        "payload_instruction_count": len(reference["body"]),
        "reconstruction_wrapper_instructions": 3, "reconstruction_total_instructions": len(ins),
        "payload_matches_paper_after_label_normalization": True,
        "source_sha256": {
            name: sha((KERNEL/name).read_bytes())
            for name in ["kernel.ptx", "Kernel.lean", "Proof.lean", "audit.py", "paper_reference.json"]
        },
        "parser_sha256": sha((ROOT/"Frontend/vendor/tx_verify/parse_ptx.py").read_bytes()),
        "schedule_count_crosscheck": {
            "formula": "2 * sum(comb(3+k,k)*comb(17-k,6), k=0..3)",
            "complete_instruction_schedules": expected_schedules,
        },
        "reference_executions": positive, "negative_controls": negative,
        "formal_evidence_in_Proof_lean": [
            "result_set_exact", "ticket_result_set_exact",
            "removing_atomicity_admits_wrong_result",
            "removing_counter_observation_admits_stale_result",
        ],
        "limits": [
            "Python executor enumerates SC instruction interleavings for the listed concrete launches only",
            "It shares the syntax parser, but not the Lean decoder or execution implementation",
            "A match of observable results is not a proof of full PTX model refinement",
            "Lean proof status is checked separately by scripts/check.sh",
            "No original author Lean artifact or GPU execution was compared",
        ],
    }
    return report, refreshed

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-report", action="store_true")
    ap.add_argument("--refresh-paper", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    report, refreshed = audit(args.refresh_paper)
    if args.write_report:
        (KERNEL/"paper_audit.json").write_text(json.dumps(report, indent=2)+"\n")
    else:
        require(report == json.loads((KERNEL/"paper_audit.json").read_text()),
                "audit evidence changed; review and regenerate paper_audit.json")
    print("SimpleMegakernel paper audit: 12 payload instructions match; "
          "3 exhaustive concrete-launch checks and 3 negative controls passed"
          + ("; paper downloaded and re-extracted." if refreshed else "."))
