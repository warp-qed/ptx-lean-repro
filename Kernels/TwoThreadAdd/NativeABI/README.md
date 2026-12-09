# Native parameter layout reference

Exact [kernel.ptx](../kernel.ptx) compiled with the already available CUDA13.2 V13.2.78 ptxas for sm_80; cuobjdump ELF metadata is preserved in [parameter-info.elf.txt](parameter-info.elf.txt). No GPU execution was performed.

KPARAM_INFO reports ordinal0/1/2 at offsets0/8/16, each8bytes; CBANK_PARAM_SIZE is24. The physical constant-bank base in this binary is0x160, distinct from these argument-buffer offsets. The source adapter uses the latter.

Tool/source/output hashes and replay arguments are recorded in [compiler-reference.json](compiler-reference.json). This is independent evidence for this exact compilation, not a Lean proof about ptxas, a unique driver ABI rule or a match to all compilers/the normative CUDA13.4.2 toolchain.

## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [parameter-info.elf.txt](parameter-info.elf.txt) | 这份 PTX 编译产物的 ELF 参数偏移、宽度和常量区元数据。 |
| [compiler-reference.json](compiler-reference.json) | 工具版本、编译/提取命令及输入输出摘要。 |

先读记录确认这是哪份源码和编译器，再看 ELF 参数表；对应的 Lean 入口证明在上一级目录。
