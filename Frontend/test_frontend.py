"""Reject inputs that would otherwise invalidate the fragment assumptions."""
import importlib.util
from pathlib import Path
p = Path(__file__).with_name("export_kernel.py")
spec = importlib.util.spec_from_file_location("export_kernel", p)
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
source = (m.ROOT/"Kernels/TwoThreadAdd/kernel.ptx").read_text()
_, ins = m.decode(source)
assert len(ins) == 13 and ins[-1] == ".ret"
mutations = [
    source.replace("add.u32", "sub.u32"),
    source.replace("add.u32", "@%p0 add.u32"),
    source.replace(".reqntid 2", ".reqntid 3"),
    source.replace("add.u32 %r3, %r1, %r2", "add.u32 %r3, %r3, %r2"),
    source.replace("ld.global.u32", "ld.volatile.global.u32"),
    source.replace("ret;", "ret;\n add.u32 %r3, %r1, %r2;"),
    source.replace("[%rd5]", "[%rd5+4]"),
    source.replace("ret;", "fence.sc.gpu; ret;"),
]
for bad in mutations:
    try:
        m.decode(bad)
    except (ValueError, IndexError):
        pass
    else:
        raise AssertionError("unsupported PTX was accepted")
print(f"Frontend: valid source + {len(mutations)} rejection cases passed.")
