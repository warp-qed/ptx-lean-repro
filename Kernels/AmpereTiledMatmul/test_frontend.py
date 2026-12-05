"""Source structure checks; semantic correspondence is checked in local Proof.lean."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"Frontend/vendor/tx_verify"))
from parse_ptx import parse
def main():
    directory=Path(__file__).resolve().parent
    module=parse((directory/"kernel.ptx").read_text(encoding="utf-8"))
    assert len(module.functions)==1
    entry=module.functions[0]
    instructions=[s for s in entry.body if s.kind=="instruction"]
    assert len(instructions)==109
    assert module.directives==[[".version","8.0"],[".target","sm_80"],[".address_size","64"]]
    assert module.globals==[[".extern",".shared",".align","16",".b8","tiles","[","]"]]
    assert sum(s.opcode=="bar.sync" for s in instructions)==2
    assert sum(s.opcode=="cp.async.ca.shared.global" for s in instructions)==2
    assert instructions[-1].opcode=="ret"
    print("AmpereTiledMatmul: complete independent source structure checked; Lean proof status is checked separately.")
if __name__=="__main__":
    main()
