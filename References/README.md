# 固定来源与当前证据

- [sources.lock.json](sources.lock.json)：论文、PTX ISA、Mathlib 和复用工具的固定版本及哈希。
- [模型清单](model-inventory.json)：当前模块、物理层、导入、运行时可达性与22项统一约束；结构可达性不等于语义认证。
- `*-direct-parameter-check.json`：10 个正式 Kernel 和实际 MoE 组合的最终定理、源码传递闭包和检查结果。
- [verification.json](verification.json)：当前收尾检查范围、结果与 artifact 来源策略。
- [requirements-audit.json](requirements-audit.json)：项目要求的逐项验收结论。
- [Ampere 来源与规格](ampere-source-and-contract.json)：独立程序与论文已知范围的对应边界。

证据只绑定其列明的源码与检查范围。保留标准逻辑公理不代表已证明 parser、数学模型、编译器或硬件正确。公开树不存放开发阶段流水账或过期检查版本。


sources.lock.json 也固定只用于语义比较的独立参考实现。TensorLean/TensorLean 的元素级操作语义与本项目 Oracle/rf/co 的字节级公理模型有不同适用条件；当前未导入该实现。其数学布局与编码边界可作独立参考，不能作为本论文作者源码或完整 PTX9.4 对应证据。

模块清单和 Common 导航由 `scripts/generate_module_index.py` 从当前源码生成。结构生成不执行 Lean；验证证据另绑定完整传递源码闭包。模块移动后必须重验受影响闭包，不能只替换哈希后沿用通过结论。

## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [ampere-abi-sources.lock.json](ampere-abi-sources.lock.json) | Ampere 参数/源接口核对所用的固定资料。 |
| [ampere-source-and-contract.json](ampere-source-and-contract.json) | Ampere 独立重建程序与论文已知规格的对应范围。 |
| `*-direct-parameter-check.json`（11 份） | 10 个独立 Kernel 及 MoE 组合的最终定理、传递源码闭包与检查结果；到对应 Kernel README 第 10 节进入。 |
| [author-lecture125-source.json](author-lecture125-source.json) | 作者课程/讲义相关来源记录，不等于作者 Lean 源码。 |
| [event-address-context-reference-basis.json](event-address-context-reference-basis.json) | 按事件的地址映射专题的规范引用和核对范围。 |
| [Integer16/](Integer16/README.md) | 16 位探针 PTX、实际 SASS 和编译器参考记录。 |
| [integer16-operation-reference-basis.json](integer16-operation-reference-basis.json) | 16 位整数操作专题的规范引用和核对范围。 |
| [moe-history-admission-check.json](moe-history-admission-check.json) | 实际 MoE 的源准入、统一流 Admitted、终端 Observer 对应、全图 noMixed、原内存法则启用、写入区域、只读输入 W0 和 Observer 读源排除的完整源码闭包；不是共同历史22项最终证书。 |
| [moe-shared-history-check.json](moe-shared-history-check.json) | 同一实际共同图的原 Pre 下全称正确性、全部22项与 Complete 的逐 Pre 联合见证及独立 Pre 实例；检查范围及源码闭包由记录列明。 |
| [mbarrier-sync-check.json](mbarrier-sync-check.json) | mbarrier release/acquire、双方作用域、共同物理对象和同一22项候选 base 的对应；不认证完整生命周期或复制数据可见性。 |
| [wgmma-result-check.json](wgmma-result-check.json) | WGMMA A/累加器坐标、实际矩阵输入构造、带符号结果的双向比较及同一22项见证；保留完整同步条件。 |
| [wgmma-register-check.json](wgmma-register-check.json) | WGMMA 真实寄存器前缀、fence/wait/空组计数和同一22项候选结果规则的对应；不认证完整集体/shared/proxy协议。 |
| [wgmma-protocol-check.json](wgmma-protocol-check.json) | 当前完整WGMMA字段的实际事件对应、同一22项候选及真实run/目的寄存器连接；保留访问分解与shared/proxy边界。 |
| [model-inventory.json](model-inventory.json) | 全部 Lean 模块的路径、导入、层次、哈希和运行时可达性；是源码地图。 |
| [instruction-uses.json](instruction-uses.json) | 从登记 Kernel 的实际 PTX 和匹配的源 AST 提取 opcode、操作数形状、静态源码序号及源哈希；不等于论文81形式或 ISA 语义覆盖证明。 |
| [observer-domain-check.json](observer-domain-check.json) | Observer 的 global 物理像、唯一代表、实际事件读取覆盖与载荷、无重复和输出 framing 的完整源码闭包及检查范围。 |
| [protocol-context-reference-basis.json](protocol-context-reference-basis.json) | 按启动的协议上下文专题的规范引用和核对范围。 |
| [ptx-causality-reference-basis.json](ptx-causality-reference-basis.json) | PTX 因果关系专题的规范引用和核对范围。 |
| [requirements-audit.json](requirements-audit.json) | 项目要求的逐项验收状态与证据边界。 |
| [sequential-history-reference-basis.json](sequential-history-reference-basis.json) | 顺序启动历史专题的规范引用和核对范围。 |
| [sources.lock.json](sources.lock.json) | 论文、规范、Mathlib 和外部参考的固定版本及哈希。 |
| [simplemegakernel-native-memory-check.json](simplemegakernel-native-memory-check.json) | SimpleMegakernel 的实际 host 参数/设备 counter 字节到原 Pre、同一源启动及原三项证明的完整依赖记录。 |
| [twothreadadd-native-generic-input-check.json](twothreadadd-native-generic-input-check.json) | TwoThreadAdd generic 设备字节入口的证明记录。 |
| [twothreadadd-native-memory-check.json](twothreadadd-native-memory-check.json) | TwoThreadAdd 原生参数与设备 buffer 字节入口的证明记录。 |
| [verification.json](verification.json) | 实际验证的范围、工具/源码绑定及产物复用策略。 |
| [wgmma-pattern-reference-basis.json](wgmma-pattern-reference-basis.json) | WGMMA 描述符/地址图案专题的规范引用和核对范围。 |
| [sequential-initialization-reference-basis.json](sequential-initialization-reference-basis.json) | 共同图分配生命周期与一次 W0 的固定规范依据及未完成边界。 |

先看 verification.json 确认执行范围，再看具体 Kernel 证书；来源锁和专题 basis 说明依据，不能代替已经执行的证明检查。

[MoERouting 原生输入记录](moerouting-native-memory-check.json) 绑定三个实际 host 指针、N 与两块设备分数数组，连接原 Pre、全称 Post、同候选 Consistent/Complete，以及不依赖正确性或非空洞性定理的独立原生 Pre 实例；全部源布局、PTX 与专用证明位于 MoERouting 目录。当前公开源码检查状态见 verification.json。

[ampere-native-memory-check.json](ampere-native-memory-check.json) 绑定Ampere原生host/有限binary16设备输入到原Pre和原证书的完整依赖；包含独立普通维度与K=0的原生Pre实例。不是完整ABI/硬件认证。

[hopper-tensormap-arguments-check.json](hopper-tensormap-arguments-check.json) 绑定类型化 CUDA tiled2D 参数检查及 Hopper 原 Pre 下 A/B map 对应和设备参数别名对齐的源码闭包；不属于原生128字节描述符证书。

[stream-tensormap-publication-check.json](stream-tensormap-publication-check.json) 记录不同启动环境的 fence guard、实际共同历史 API 发布与必要 acquire 范围，以及同候选原内存法则下旧 rf 来源排除；不等于可变描述符流的完整准入或存在性证书。

[native-allocation-check.json](native-allocation-check.json) 绑定有限分配视图规则、实际拒绝边界和 TwoThreadAdd/Elementwise 的原生启动证明；含独立 Pre 可满足性，不认证驱动 allocator/relocation 来源。

[bulk-element-check.json](bulk-element-check.json) 绑定任意成功 relaxed.b128 bulk 元素的实际事件、16字节自然对齐及原公共强读写分类证明；不认证 weak 复制分解或整个 bulk 原子性。


[full-cta-barrier-check.json](full-cta-barrier-check.json) 绑定论文 full-CTA 的直接实际事件规则、无显式计数 return 范围的双向协议对应和 single/stream 同候选见证连接；未认证 aligned/warp 级 ISA 条件。


[shuffle-protocol-check.json](shuffle-protocol-check.json) 绑定实际事件、成员/代际/退出豁免和全部六项 shuffle 匹配字段的双向比较；使用独立 ISA 源 lane 公式并保留各 lane 控制字独立，连接同一 single/stream 候选见证，不认证架构收敛/静态指令调度。

[cold-workflow-evidence.json](cold-workflow-evidence.json) 记录公开入口实际退出0的1676模块冷检查、17/23项可执行回归和完整公理审计，并记录当前扩展树的实际整合检查与准确来源；不将基线通过记作当前树重新冷编译或完整模型认证。

[tensor-map-update-check.json](tensor-map-update-check.json) 绑定描述符地址更新的实际数据/事件来源、统一执行/源准入及明确的程序适用范围；完整可变描述符历史与原生位编码仍未认证。


[ordinary-anchor-check.json](ordinary-anchor-check.json)绑定普通内存/fence四种同步锚点的独立强限定符、双方作用域、proxy和完整区间比较，以及同一22项single/stream见证中的普通通信/base与SC顺序；不认证其他控制事件或完整ISA。


[integer16-arithmetic-check.json](integer16-arithmetic-check.json)绑定普通16位二元/一元提升计算的任意输入对应及实际寄存器写回，保留除零任意答案、signed两种舍入和原profile比较范围；不认证未规范化额外精度或完整机器包含关系。

[elementwise-native-allocation-certificate-check.json](elementwise-native-allocation-certificate-check.json) 绑定 Elementwise 任意合法兼容扩表的实际初始化、任意 Oracle/步数运行对应、全称原 Post、同候选全部22项 Consistent/Complete 和独立 Pre 实例。完整 Observer 域由实际有限分配表生成；证书不认证通用重定位或驱动分配来源。

[author-presentation-basis.json](author-presentation-basis.json) 固定作者 GPU MODE 第125讲的补充说明及实际核对页码。它用于对照论文的 Oracle、事件、Observer、协议与边界说明，不作为作者 Lean 源码或81种形式覆盖清单。

[ampere-native-execution-frame-check.json](ampere-native-execution-frame-check.json)绑定Ampere任意兼容扩表的实际输入保持、完整运行/源协议/逐字节来源、相同步数原Complete与程序事件对应；明确不声称扩大Observer域的最终Post或联合非空洞性已完成。

[MoECombine 扩表证书记录](moecombine-native-allocation-certificate-check.json) 绑定实际输入初始化、任意 Oracle/有限步数完整状态、全称原加法 Post、同一完整图的全部22项 Consistent/Complete 及独立原生零输入 Pre；包含额外 Observer、参数物理别名和未写输出尾部。
