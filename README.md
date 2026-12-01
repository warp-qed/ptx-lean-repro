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
│   ├── Types.lean         # 字长、指令、寄存器状态、事件
│   ├── Step.lean          # 一条指令怎样改变状态；顺序运行
│   ├── Execution.lean     # 两条线程轨迹组成一个候选执行
│   ├── MemoryModel.lean   # 当前片段的读来源和结果观测约束
│   └── Observer.lean      # 读取候选执行中的最终内存
├── Frontend/
│   ├── vendor/tx_verify/  # 固定版本开源 parser、许可证、来源
│   ├── export_kernel.py  # 严格解码支持的指令，更新生成区
│   └── test_frontend.py   # 不支持的输入必须拒绝
├── Kernels/
│   └── TwoThreadAdd/
│       ├── kernel.ptx    # 被证明的 PTX
│       ├── Kernel.lean   # 对应指令列表和 Pre/Post 规约
│       ├── Proof.lean    # 该 kernel 的全部证明
│       └── README.md     # 逐步解释此证明
├── Kernels.lean
├── scripts/
│   ├── bootstrap.sh
│   ├── env.sh
│   ├── run.sh
│   └── check.sh
├── lakefile.toml
└── lean-toolchain
```

共用的是“指令是什么意思”，每个 kernel 的程序、规约和证明始终放在自己的目录里。

## 检查的含义

`scripts/check.sh` 先确认 PTX 与 Lean 生成区一致，运行前端拒绝测试，再构建并让 Lean 检查证明。修改 PTX 后，先运行：

```bash
bash scripts/run.sh python -I Frontend/export_kernel.py
bash scripts/check.sh
```

翻译器与数学模型仍需人工审核。Lean 检查的是这些定义之上的定理，没有证明 Python 翻译器正确，也没有证明模型与完整 PTX ISA 等价。当前未进行 ptxas 汇编或 A100 实机执行。

## 开源复用边界

复用 [mlc-ai/tx-verify 的 PTX parser](https://github.com/mlc-ai/tx-verify/blob/399dad554150824bb6e3784d8479808ff0c10e7b/Tools/parse_ptx.py)，固定提交 `399dad554150824bb6e3784d8479808ff0c10e7b`，保留 Apache-2.0 许可证和源文件 SHA256。它是相关工作的开源组件，不将其称为目标论文的原始 artifact。其余 Lean 模型和本例证明为这里的独立实现。
