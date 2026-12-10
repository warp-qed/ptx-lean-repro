# 共同历史的分配身份与初始化

同一个 Kernel 内的物理分配编号不保证能跨启动直接使用。例如两个启动都把参数区编号为 7，但它们有各自的 host 参数。把两者当成同一个物理字节，会错误地要求它们共享初值；把后继初始映像整体覆盖到历史图，又会丢掉 persistent global 字节的原始 W0 和历史写源。

## 文件与数据流

| 文件 | 作用 |
| --- | --- |
| [SequentialMemory](../Common/PTX/Composition/SequentialMemory.lean) | 分配生命周期、来源、每启动分配编号到共同身份的映射、初始池与地址解释。 |
| [SequentialMemoryGraph](../Common/PTX/Composition/SequentialMemoryGraph.lean) | 用上述地址/初始池构造原公共 ExecutionGraph，并声明 Covers 义务。 |
| [SequentialMemoryRules](../Common/Proof/Composition/SequentialMemoryRules.lean) | 初始化定位、解析条件、非坍缩及单启动恒等性质。 |
| [SequentialMemoryGraphRules](../Common/Proof/Composition/SequentialMemoryGraphRules.lean) | 实际访问与历史写源保持，以及原内存规则对初始化读源的限制。 |
| [SequentialInitialization](../Tests/Execution/SequentialInitialization.lean) | 两次原公共解释器候选的初始化回归；不是完整 Consistent/Complete 见证。 |

对第 s 个启动中的原物理字节 `(allocation, offset)`，元数据解析为共同分配身份 `identity`，得到 `(identity, offset)`。字节偏移、虚拟足迹、载荷、参与者、proxy、指令时钟和全局事件编号保持；既有虚拟别名先在原 Layout 中定位，再经过同一分配映射。

生命周期在启动序列上使用 `[birth, endExclusive)`；没有结束点的资源持续存活。越界、缺少分配表、错误出生阶段、缺少出生快照或来源绑定不匹配都会导致解析失败，不猜测来源。

## 每个身份的一次 W0

PTX ISA9.4 §8.2.6 的初始化是每个字节的一次假想 W0，不是另一条普通 PTX store。这里的来源只有两类：

- `incoming allocation`：读取流的实际输入映像；这类来源要求出生阶段为 0。
- `launch stage allocation`：读取指定出生阶段的实际 `snapshot.kernel.initial`，并核对局部分配绑定与出生阶段；不读取 Post 或某个期望结果。

`initialByte?` 返回可选来源值；总初始池对未分配空洞保留任意固定输入值。但 `resolve` 要求来源存在，因此缺失来源不能通过总函数的默认值进入有效访问。

持久资源保持同一个共同身份；后续真实写入保留为 `.event globalId` 读源，不以“后继最新快照”替换原始 W0。`selected_initial_source_value` 在原 noMixed/untainted 保护下使用同一公共 ValueAgreement，推导选择 `.initial` 时必须等于该身份的实际 W0。它不增强原读取保证。

## 访问与单启动桥

`NonCollapsing` 要求一次启动中的不同原物理分配不能被合并；原虚拟别名不受此限制，因为它们已经指向同一个原物理字节。`Covers` 要求实际事件的所有读取和写入都有有效映射。`covered_read_retained`、`covered_write_retained` 因而排除部分映射静默删掉访问的做法。

`singleLaunch` 直接使用原分配编号和该启动实际初值。`initialImage_singleton` 与 `layout_singleton` 对任意原候选成立，不要求加强 Kernel Pre，也不依赖选择正确 Oracle。它们是复用现有单 Kernel 证书所需的表示桥，尚非共同历史全部协议的搬运证明。

## 当前验证边界

初始化回归检查两个启动的参数初值 7/11 能共存，持久 global 的 W0 保持 3，越过私有生命周期及缺少出生快照会被拒绝。原候选的 Observer 可含 44；它不能把 W0 改成 44，原 ValueAgreement 会在适用保护下排除这种伪造初始读源。这些是原解释器候选和原内存条款上的 Regression/Boundary，不是新增 Kernel 或硬件 Allowed 结果。

当前实现是共同图的分配/初始化组件，不是另一套 Consistent。仍须从真实分配与状态空间所有权证明元数据、NonCollapsing/Covers、私有新生和持久 global/constant 的交接，再接完整 API/proxy cause、实际历史的地址局部性和同一见证的全部22项约束。原始轨迹投影用于事件身份和原访问对应，不能代替上述生命周期准入。可变 global tensor-map 的顺序准入限制保持。

本组件不修改指令解释器、原 Kernel PTX/Pre/Post 或异步协议。当前是否验证通过，以 [validation.json](../validation.json) 的实际范围为准；规范依据见 [固定来源](../References/sequential-initialization-reference-basis.json)。
