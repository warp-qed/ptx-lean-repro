"""Source structure; semantic correspondence is separately checked in Proof.lean."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"Frontend/vendor/tx_verify"))
from parse_ptx import parse
def main():
    directory=Path(__file__).resolve().parent
    module=parse((directory/"kernel.ptx").read_text(encoding="utf-8"))
    assert len(module.functions)==1
    body=[s for s in module.functions[0].body if s.kind=="instruction"]
    assert len(body)==74
    assert sum(s.opcode.startswith("ld.param.") for s in body)==8
    assert sum(s.opcode=="ex2.approx.f32" for s in body)==2
    assert sum(s.opcode=="div.rn.f32" for s in body)==1
    assert body[-1].opcode=="ret"
    print("FlashAttention: independent source structure checked; Lean proof status is checked separately.")
if __name__=="__main__":
    main()
