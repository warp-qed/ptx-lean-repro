# 辅助编译参考

这里保存同一份16位整数探针源码及其在现有 CUDA13.2.78、sm_80 下默认优化与 -O0 的两份实际 SASS 输出。配置名表示优化参数；均为当前这组参考证据。工具和源码哈希、退出码及可移植重放参数见 [compiler-reference.json](compiler-reference.json)。

只执行了 ptxas/cuobjdump，没有运行 GPU、安装工具或测量性能。根据 SASS 推断，这些样本有掩码或其他优化，不能据此获得未掩码额外精度的硬件反例。四个入口不计入论文应用 Kernel、Lean 检查数量或完整候选见证。重放参数的临时输出目录由运行者选择；仓库不收录 cubin。

规范仍固定 PTX9.4/CUDA13.4.2；辅助编译器版本不同。当前数学精度策略的实际 run 证明及限制见 [INTEGER16](../../Docs/INTEGER16.md)，这里没有认证编译器与 profile 的等价。

## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [probe.ptx](probe.ptx) | 当前 16 位整数探针的 PTX 源程序。 |
| [default.sass](default.sass) | 默认优化下实际得到的 SASS 输出。 |
| [O0.sass](O0.sass) | 同一探针在 -O0 下实际得到的 SASS 输出。 |
| [compiler-reference.json](compiler-reference.json) | 编译工具版本、参数、输入/输出摘要及退出结果。 |

先确认 compiler-reference.json 的工具版本，再逐条对照 probe.ptx 与两份 SASS；这些文件不证明通用硬件等价。
