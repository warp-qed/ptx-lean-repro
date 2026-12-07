# PTX 前端

固定上游 TxVerify 的词法/parser 与通用源语法，只复用源码保存和序列化；不导入上游执行模型。原 parser、适配 serializer 和本项目存储扩展的来源及哈希在 [UPSTREAM.json](vendor/tx_verify/UPSTREAM.json)。

```text
PTX 文本 → storage_parser.py / export_source.py → Ptx.lean
         → Module / Entry / 指令解码 → 统一 Program
         → Launch + RuntimePointers/RuntimeStorage → KernelLaunch
```

保留类型、操作数、标签、限定符、地址空间和源码哈希；不支持形式明确报错。当前接通已表示的标量/内存/矩阵/同步/异步形式，完整原生模块/ABI/目标语义仍未认证。

`ModuleInitialization.lean` 处理显式模块数据装载；`decodeSourceLaunch` 接收当前 initial map，不重复套用全局初始化。固定存储支持共享/局部/全局/常量、已表示的数组/向量和初始化形式；其他表达式明确拒绝。

```bash
bash scripts/run.sh python -I Frontend/export_source.py Kernels/TwoThreadAdd/kernel.ptx -o Kernels/TwoThreadAdd/Ptx.lean --namespace Kernels.TwoThreadAdd.Source --check
```

`audit_sources.py` 校验固定工具哈希、当前所有 Kernel 的 AST 与可移植证书源码闭包。`test_source_export.py` 在 hina 中检查生成文本、escaping、分块和实际 Lean 解码。外部 parser/serializer 仍属于 [信任边界](../Docs/TRUSTED_COMPUTING_BASE.md)。

ConstantPointers.lean 在实际 decodeSourceLaunch 中拒绝显式 .ptr.const 参数与前向 cvta.const 的不支持组合；它不是完整原生 ABI 或任意 generic 指针分类证明。


Module 使用 decodeTargetedEntryBody 将声明的 GPU 目标绑定到实际指令。ldmatrix 在 sm_75 上携带全 lane shared 地址检查，在 sm_80+ 上保留行供应者地址规则；调用者提供的 half 格式解释不改变该目标条件。Entry/MatrixContext 的 body-only 解码没有模块目标，单独使用时仍需明确目标对应。

原生 host 参数字节入口见 [NativeParameters](NativeParameters.lean) 与 [NATIVE_PARAMETERS](../Docs/NATIVE_PARAMETERS.md)。它沿用源码 relocation、固定参数映像和 decodeSourceLaunch，并保留所有原检查。有限浮点只在输入边界转为既有实数抽象；NaN/无穷大、结构体 raw 浮点字段、任意位重解释及 tensor-map 原生编码不是该接口已认证的范围。
