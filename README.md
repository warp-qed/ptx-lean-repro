# PTXLean 复现

目标论文：[Formalizing PTX in Lean to Prove GPU Kernel Correctness](https://arxiv.org/abs/2611.04447)。

当前第一步是用双线程整数加法把证明流程跑通：**PTX → Lean 指令 → oracle 驱动的线程执行 → 事件 → 一致性约束 → 最终内存 → 正确性与存在性证明**。这一步实现论文的方法骨架；完整 NVIDIA 弱内存公理、同步、异步操作及论文复杂应用 kernel 尚未实现。

## 在哪里运行

唯一运行环境是 SSH 主机 `hina`：

```bash
ssh hina
cd ~/GPU_Kernel_形式化验证/PTXLean_复现
bash scripts/check.sh
```

需要临时执行命令时用 `bash scripts/run.sh lean --version`，或 `bash scripts/run.sh lake env lean Kernels/TwoThreadAdd/Proof.lean`。所有环境变量只影响该脚本及其子进程。

- `.toolchain/`：本项目 Lean 4.35.0 官方 Linux 二进制；发布包 SHA256 固定。
- `.venv/`：本项目 Python 虚拟环境，未安装第三方包，不继承用户 site-packages。
- `.isolation/`：elan/lake/XDG 缓存、配置、数据及临时目录。
- `.lake/`：本项目构建结果。
- 不修改 shell 配置、系统 Python、全局 elan/lake；不需要 CUDA 或 GPU。
- `toolchain.lock.json` 记录官方发布包地址、大小、SHA256 和版本；`scripts/bootstrap.sh` 可在 hina 重建项目内环境。现有环境已建立，无需重复下载。

这是进程环境和文件目录隔离，并非容器级安全沙箱。Lean 本身使用远端操作系统的基础动态库；Python 虚拟环境使用远端系统 Python 解释器。

## 文件为什么这样组织

```text
PTXLean_复现/
├── Common.lean
├── Common/
│   └── Functions.lean       # 通用函数更新：不固定字长、线程数或缓冲区
├── Frontend/
│   ├── vendor/tx_verify/    # 通用开源 PTX parser、许可证和来源
│   └── audit_sources.py    # 通用源码占位符审计和 parser 哈希检查
├── Kernels/
│   └── TwoThreadAdd/
│       ├── kernel.ptx      # 被证明的 PTX
│       ├── Kernel.lean     # 本例类型、语义、执行、一致性约束、程序及规约
│       ├── Proof.lean      # 本例全部引理、正确性和存在性证明
│       ├── export_kernel.py  # 本例专用 PTX → Lean 解码和生成
│       ├── test_frontend.py  # 本例解码器的接受/拒绝测试
│       └── README.md       # 本例模型与证明的解释
├── Kernels.lean
├── scripts/                # 通用环境隔离、引导、检查入口
├── lakefile.toml
├── lean-toolchain
├── toolchain.lock.json
└── validation.json
```

**归属规则：只有独立于所有 kernel 特化选择的实现才放 Common。** 固定的线程数、字长/内存片段模型、缓冲区布局、启动约束、事件合并方式以及专用解码器，都留在相应 kernel 文件夹；不能因为将来可能复用就先放进 Common。

当前的双线程 u32 语义和内存约束仍是本例的模型，统一位于 TwoThreadAdd/Kernel.lean；Common 只保留与值类型和 kernel 无关的函数更新操作。以后确有通用语义时，再明确其参数和适用范围后提取。

## 检查的含义

`scripts/check.sh` 先确认 PTX 与 Lean 生成区一致，运行前端拒绝测试，再构建并让 Lean 检查证明。修改 PTX 后，先运行：

```bash
bash scripts/run.sh python -I Kernels/TwoThreadAdd/export_kernel.py
bash scripts/check.sh
```

翻译器与数学模型仍需人工审核。Lean 检查的是这些定义之上的定理，没有证明 Python 翻译器正确，也没有证明模型与完整 PTX ISA 等价。当前未进行 ptxas 汇编或 A100 实机执行。

## 开源复用边界

复用 [mlc-ai/tx-verify 的 PTX parser](https://github.com/mlc-ai/tx-verify/blob/399dad554150824bb6e3784d8479808ff0c10e7b/Tools/parse_ptx.py)，固定提交 `399dad554150824bb6e3784d8479808ff0c10e7b`，保留 Apache-2.0 许可证和源文件 SHA256。它是相关工作的开源组件，不将其称为目标论文的原始 artifact。其余 Lean 模型和本例证明为这里的独立实现。
