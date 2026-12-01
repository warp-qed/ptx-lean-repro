import importlib.util
from pathlib import Path
spec=importlib.util.spec_from_file_location("mega_export",Path(__file__).with_name("export_kernel.py"))
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
source=Path(__file__).with_name("kernel.ptx").read_text()
_,ins=m.decode(source)
assert len(ins)==15 and ins[5]==".branch (some 0) 9" and ins[7]==".branch (some 1) 12"
bad=[
 source.replace(".relaxed.gpu.",".relaxed.cta."),
 source.replace(".relaxed.gpu.",".acquire.gpu."),
 source.replace(".reqntid 1",".reqntid 2"),
 source.replace("@%p0 bra JOB_X","@!%p0 bra JOB_X"),
 source.replace("@%p0 bra JOB_X","@%p0 bra MISSING"),
 source.replace("FINISH:\n    ret;","FINISH:\n    bra JOB_X;"),
 source.replace("setp.eq.u32 %p0, %r0","setp.eq.u32 %p0, %r1"),
 source.replace("@%p0 bra JOB_X","@%p1 bra JOB_X"),
 source.replace("atom.global","@%p0 atom.global"),
 source.replace("[%rd0], 1","[%rd0+4], 1"),
 source.replace("mov.u32 %r1, 1","mov.u32 %r1, 4294967296"),
]
for s in bad:
 try:m.decode(s)
 except (ValueError,IndexError):pass
 else:raise AssertionError("unsupported input accepted")
_,mutated=m.decode(source.replace("mov.u32 %r1, 1","mov.u32 %r1, 2"))
assert mutated!=ins
print(f"SimpleMegakernel frontend: valid input, {len(bad)} rejections, and changed-program detection passed.")
