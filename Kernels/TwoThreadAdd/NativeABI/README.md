# Native parameter layout reference

Exact [kernel.ptx](../kernel.ptx) compiled with the already available CUDA13.2 V13.2.78 ptxas for sm_80; cuobjdump ELF metadata is preserved in [parameter-info.elf.txt](parameter-info.elf.txt). No GPU execution was performed.

KPARAM_INFO reports ordinal0/1/2 at offsets0/8/16, each8bytes; CBANK_PARAM_SIZE is24. The physical constant-bank base in this binary is0x160, distinct from these argument-buffer offsets. The source adapter uses the latter.

Tool/source/output hashes and replay arguments are recorded in [compiler-reference.json](compiler-reference.json). This is independent evidence for this exact compilation, not a Lean proof about ptxas, a unique driver ABI rule or a match to all compilers/the normative CUDA13.4.2 toolchain.
