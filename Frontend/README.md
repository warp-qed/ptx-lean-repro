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

`audit_sources.py` 校验固定工具哈希、当前所有 Kernel 的 AST 与可移植证书源码闭包。`test_source_export.py` 在项目隔离环境中检查生成文本、escaping、分块和实际 Lean 解码；它先通过 Lake 构建生成文件与证明断言实际导入的模块及其依赖，再以 `lean -j2` 检查，支持未构建测试模块的环境。外部 parser/serializer 仍属于 [信任边界](../Docs/TRUSTED_COMPUTING_BASE.md)。

ConstantPointers.lean 在实际 decodeSourceLaunch 中拒绝显式 .ptr.const 参数与前向 cvta.const 的不支持组合；它不是完整原生 ABI 或任意 generic 指针分类证明。


Module 使用 decodeTargetedEntryBody 将声明的 GPU 目标绑定到实际指令。ldmatrix 在 sm_75 上携带全 lane shared 地址检查，在 sm_80+ 上保留行供应者地址规则；调用者提供的 half 格式解释不改变该目标条件。Entry/MatrixContext 的 body-only 解码没有模块目标，单独使用时仍需明确目标对应。

原生 host 参数字节入口见 [NativeParameters](NativeParameters.lean) 与 [NATIVE_PARAMETERS](../Docs/NATIVE_PARAMETERS.md)。它沿用源码 relocation、固定参数映像和 decodeSourceLaunch，并保留所有原检查。有限浮点只在输入边界转为既有实数抽象；NaN/无穷大、结构体 raw 浮点字段、任意位重解释及 tensor-map 原生编码不是该接口已认证的范围。

## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [vendor/](vendor/) | 固定上游 parser/serializer 及来源记录；不含本项目第二套执行模型。 |
| [storage_parser.py](storage_parser.py)、[export_source.py](export_source.py) | 解析存储扩展，并把实际源 PTX 导出为 Lean 语法树。 |
| [audit_sources.py](audit_sources.py)、[test_source_export.py](test_source_export.py)、[Verify.lean](Verify.lean) | 源码哈希/AST/证书绑定审计、生成源码回归及前端 Lean 检查入口。 |
| [Lexical.lean](Lexical.lean)、[Operands.lean](Operands.lean)、[Predicate.lean](Predicate.lean)、[Parameters.lean](Parameters.lean)、[RealLiteral.lean](RealLiteral.lean) | 词法、操作数、谓词、参数声明与实数字面量的解析工具。 |
| [Entry.lean](Entry.lean)、[Module.lean](Module.lean)、[ModuleHeader.lean](ModuleHeader.lean)、[ModuleFeatures.lean](ModuleFeatures.lean)、[LaunchDirectives.lean](LaunchDirectives.lean) | 解码入口函数和模块，将版本/目标/启动声明连接到实际指令检查。 |
| [Storage.lean](Storage.lean)、[StorageInitializers.lean](StorageInitializers.lean)、[ModuleInitialization.lean](ModuleInitialization.lean)、[ModuleABI.lean](ModuleABI.lean) | 模块存储、初始化和 ABI 元数据；不自动认证任意 CUDA ABI。 |
| [Launch.lean](Launch.lean)、[RuntimePointers.lean](RuntimePointers.lean)、[RuntimeStorage.lean](RuntimeStorage.lean)、[ConstantPointers.lean](ConstantPointers.lean) | 把已解码程序、指针/存储配置和初始映像组成实际启动。 |
| [NativeParameters.lean](NativeParameters.lean)、[NativeLaunch.lean](NativeLaunch.lean)、[NativeMemory.lean](NativeMemory.lean)、[NativeMemoryRules.lean](NativeMemoryRules.lean)、[NativeGenericMemory.lean](NativeGenericMemory.lean)、[NativeGenericLaunch.lean](NativeGenericLaunch.lean) | 可选原生参数及设备 buffer 字节入口、generic 解析与实际启动桥接。 |
| [NativeFloatBufferRules.lean](NativeFloatBufferRules.lean) | 从任意长度的实际有限浮点字节数组推导逐元素切片、完整归一化及字节值；空数组不创建非空字段。 |
| [Scalar.lean](Scalar.lean)、[Memory.lean](Memory.lean)、[AddressConversion.lean](AddressConversion.lean)、[CvtaParam.lean](CvtaParam.lean)、[IntegerConversion.lean](IntegerConversion.lean)、[Real.lean](Real.lean)、[RealConversion.lean](RealConversion.lean) | 标量、访存、地址和数值转换指令的源语法解码。 |
| [Async.lean](Async.lean)、[Bulk.lean](Bulk.lean)、[MBarrier.lean](MBarrier.lean)、[CTABarrier.lean](CTABarrier.lean)、[Fence.lean](Fence.lean)、[Shuffle.lean](Shuffle.lean) | 复制、barrier/mbarrier、fence 与 shuffle 指令解码。 |
| [TensorMapReplace.lean](TensorMapReplace.lean) | 解码已表示的 global-address 描述符更新；whole-entry 的版本/目标/类型检查连接同一公共指令。其他字段明确拒绝。 |
| [Matrix.lean](Matrix.lean)、[MatrixContext.lean](MatrixContext.lean)、[Wgmma.lean](Wgmma.lean) | ldmatrix/MMA/WGMMA 及入口矩阵上下文解码。 |
| [OperandRegisterTypes.lean](OperandRegisterTypes.lean)、[ScalarRegisterTypes.lean](ScalarRegisterTypes.lean)、[MemoryRegisterTypes.lean](MemoryRegisterTypes.lean)、[CollectiveRegisterTypes.lean](CollectiveRegisterTypes.lean)、[ProtocolRegisterTypes.lean](ProtocolRegisterTypes.lean) | 检查操作数与寄存器类型；把类型信息交给统一指令准入。 |

建议阅读顺序：export_source.py → Entry/Module → 对应指令解码文件 → Launch；查看源对应的实际证明时回到各 Kernel 的 SourceProof/SourceLaunchProof。

普通 ld/st 的状态空间在前与语义限定符在前的拼写共用 Memory.lean 的属性检查；例如 ld.global.relaxed.gpu.u32 与 ld.relaxed.gpu.global.u32 得到相同指令。任意环境/操作数下的解码对应、完整模块及拒绝边界见 [MEMORY_SOURCE_FORMS](../Docs/MEMORY_SOURCE_FORMS.md)。

[TensorMapArguments.lean](TensorMapArguments.lean) 接受类型化 CUDA tiled2D 参数，显式检查被表示的枚举、尺寸和对齐，再构造原 TensorMap2D；不解码 opaque 128 字节。接口、单位和原生对应边界见 [TENSOR_MAP_ARGUMENTS](../Docs/TENSOR_MAP_ARGUMENTS.md)。

[NativeAllocations.lean](NativeAllocations.lean) 从有限分配视图检查地址范围、状态空间位宽和重叠兼容性，再构造公共 Layout/MemoryEnvironment；[NativeAllocationRules.lean](NativeAllocationRules.lean) 证明真实查表与全部视图逐字节对应。物理身份是逻辑 allocation/offset 元数据，尚未认证 CUDA allocator、relocation 或窗口来源。接口与十个独立 Kernel 和 MoE 顺序入口的连接见 [NATIVE_ALLOCATIONS](../Docs/NATIVE_ALLOCATIONS.md)。

[NativeAllocationFrameRules.lean](NativeAllocationFrameRules.lean) 从真实成功的分配表检查推导扩表保持关系，允许兼容别名与任意合法附加视图；所有范围、位宽和交叉兼容检查仍执行。[NativeInputFrameRules.lean](NativeInputFrameRules.lean) 保持实际输入字节解码、物理写入列表及整个初始化映像。[NativeExecutionFrameRules.lean](NativeExecutionFrameRules.lean) 保持固定参数/普通Oracle读取、query和成功的scalar load/store；不声称新增分配后所有执行与原环境等价。完整Kernel执行迁移边界见 [NATIVE_ALLOCATIONS](../Docs/NATIVE_ALLOCATIONS.md#合法扩表与输入保持)。

NativeExecutionFrameRules还证明已检查footprint的物理字节/值关系在扩表下双向保持，并保留安装同一不可变参数映像后的关系。TwoThreadAdd的任意Oracle/步数运行对应保存在其自己的 [NativeRunFrameProof](../Kernels/TwoThreadAdd/NativeRunFrameProof.lean)，未将特化控制流放入公共前端。

[NativeObservationDomain.lean](NativeObservationDomain.lean) 从实际检查通过的有限分配表枚举全部global字节，再调用公共 [ObserverDomainConstruction](../Common/Proof/Correspondence/ObserverDomainConstruction.lean) 按物理字节选择唯一虚拟代表。它覆盖全部设备的global视图、子分配偏移与别名；不加入输出或Oracle假设，已接入TwoThreadAdd扩表证书。

[NativeAtomicFrameRules.lean](NativeAtomicFrameRules.lean) 从实际AtomicData来源证明成功scalar RMW在合法扩表后保持原Oracle答案、操作数、读写载荷、参数写保护和完整下一状态，并证明两个真实facet的物理字节关系双向保持。它不添加原子性公理或直接断言任意执行等价；SimpleMegakernel在自身目录从原程序/Pre推导完整执行与最终证书。

[NativeCopyFrameRules](NativeCopyFrameRules.lean) 和 [NativeMatrixFrameRules](NativeMatrixFrameRules.lean) 保持原成功cp.async/ldmatrix的完整下一状态；矩阵规则保留全lane地址检查。[NativeReverseAccessFrameRules](NativeReverseAccessFrameRules.lean) 和 [NativeMatrixReverseFrameRules](NativeMatrixReverseFrameRules.lean) 在已证明所有实际footprint字节原来已分配后恢复原成功求值，不从新增分配直接推出逆向接受。Ampere的实际来源和完整运行连接放在其Kernel目录，范围见[AMPERE_ALLOCATION_FRAME](../Docs/AMPERE_ALLOCATION_FRAME.md)。

[NativeAllocatedAccessFrameRules](NativeAllocatedAccessFrameRules.lean) 对任意 Byte 类型及已在原布局逐字节覆盖的 footprint，证明合法扩表保持整个 atPhysical 字节/值关系；不要求重新构造访存或额外改变执行事件。

[NativePhysicalByteFrameRules](NativePhysicalByteFrameRules.lean) 证明任意字节类型、任意已覆盖实际访问在兼容扩表后仍指向同一物理字节和值；这是逐字节正向引理，不假设完整足迹覆盖，也不证明逆向访问接受。
