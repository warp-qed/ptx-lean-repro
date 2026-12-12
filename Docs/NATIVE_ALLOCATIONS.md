# 原生分配视图到公共内存布局

原生 host/device 字节入口需要公共 `MemoryEnvironment.layout`，才能把虚拟地址的每个字节映射到初始内存的物理身份。本接口从有限分配视图构造并检查该函数，然后复用现有原生输入解码与同一 PTX 执行模型。

## 输入、检查和真实查表

[NativeAllocations.lean](../Frontend/NativeAllocations.lean) 的 `NativeAllocation` 保存状态空间、64位虚拟基址、字节长度、逻辑 allocation 身份和 allocation 内偏移。它描述一个视图，允许同一 allocation 的子视图或不同虚拟地址别名。物理身份是本模型的逻辑字节身份，不是 CUDA 驱动物理地址编码。

对于视图 r 和地址 a，实际映射为：

```text
contains(r,a) := a.space = r.space ∧ r.base ≤ a.offset < r.base + r.size
physicalAt(r,a) := (r.allocation, r.allocationOffset + a.offset - r.base)
```

构造器先检查每个范围不超过2^64；构造 MemoryEnvironment 时另按 AddressModel 配置检查实际 global/constant/shared/local/param 位宽。两个视图若共享虚拟字节，必须具有相同 allocation 身份及相同虚拟到物理平移量；没有共享字节时允许不同映射。空视图不覆盖字节，不产生重叠约束。地址回绕、超出实际位宽或互相矛盾的映射返回明确错误。

```lean
def checkedMemory (p : Params) : Except String MemoryEnvironment :=
  Source.checkedNativeAllocationMemory
    (memory p).addressing (memory p).entryParameters (regions p)
```

该片段是 TwoThreadAdd 的实际调用形式；Elementwise 还显式传入构造固定参数映像所需的 initial。地址窗口和固定参数映像仍由已有接口提供。构造器不生成 Oracle 答案或预期输出，不修改原始 Pre。

## 证明与 Kernel 接入

[NativeAllocationRules.lean](../Frontend/NativeAllocationRules.lean) 证明：成功查表当且仅当存在声明视图覆盖该地址并映射到该物理字节；兼容重叠下查表次序不会隐藏另一个声明。成功构造 MemoryEnvironment 蕴含实际位宽检查、全表有效性及准确布局，且原地址窗口和入口参数映像保持。

| 文件 | 内容 |
| --- | --- |
| [TwoThreadAdd/NativeAllocationProof.lean](../Kernels/TwoThreadAdd/NativeAllocationProof.lean) | 三个各8字节的 global 缓冲区、24字节参数视图；任意原 noWrap/aligned/disjoint 下推导原布局并接入真实输入字节。 |
| [SimpleMegakernel/NativeAllocationProof.lean](../Kernels/SimpleMegakernel/NativeAllocationProof.lean) | counter/x/y 三个各4字节的 global 视图及24字节参数视图；从原范围/不重叠条件构造同一布局，连接实际 counter 输入，不固定 ticket 或输出初值。 |
| [Elementwise/NativeAllocationProof.lean](../Kernels/Elementwise/NativeAllocationProof.lean) | 两个各4N字节的 global 视图、原32字节参数布局；真实 host ABI 仍为28字节。覆盖 N=0，未增添正尺寸条件。 |
| [ScalarMatmul/NativeAllocationProof.lean](../Kernels/ScalarMatmul/NativeAllocationProof.lean) | 动态M×K、K×N、M×N的三个global视图及原40字节参数区；真实ABI36字节，保留空缓冲区例外及K=0。 |
| [MoERouting/NativeAllocationProof.lean](../Kernels/MoERouting/NativeAllocationProof.lean) | 检查共享九缓冲区arena及本启动32字节参数区，连接真实28字节host参数和两块分数数组。 |
| [MoEExperts/NativeAllocationProof.lean](../Kernels/MoEExperts/NativeAllocationProof.lean) | 同一arena及64字节参数区，连接实际60字节host参数、0/1路由及X/W0/W1输入。 |
| [MoECombine/NativeAllocationProof.lean](../Kernels/MoECombine/NativeAllocationProof.lean) | 同一arena及32字节参数区，连接两块N×H输入与原证书。 |
| [MoEPipeline/ArenaNativeAllocationRules.lean](../Kernels/MoEPipeline/ArenaNativeAllocationRules.lean) | 三阶段专用的九个arena视图、原空尺寸/不重叠例外及原globalLayout查表对应；不放入Common。 |
| [MoEPipeline/NativeAllocationProof.lean](../Kernels/MoEPipeline/NativeAllocationProof.lean) | 检查分配后初始化五块外部数组，三个阶段只走实际host参数启动；连接原SAME22历史及独立流入口Pre实例。 |
| [AmpereTiledMatmul/NativeAllocationLayoutProof.lean](../Kernels/AmpereTiledMatmul/NativeAllocationLayoutProof.lean)、[NativeAllocationProof.lean](../Kernels/AmpereTiledMatmul/NativeAllocationProof.lean) | A/B为2字节元素、C为4字节；36字节ABI保留40字节参数存储；逐CTA生成768×warps字节shared视图，保留任意原grid和K=0。 |
| [FlashAttention/NativeAllocationProof.lean](../Kernels/FlashAttention/NativeAllocationProof.lean) | 四块动态Q/K/V/O和48字节参数区；真实Scale与输入编码保持，空缓冲区及原非空key保护不加强。 |
| [HopperMatmulParam/NativeAllocationProof.lean](../Kernels/HopperMatmulParam/NativeAllocationProof.lean) | A/B/C、global参数别名与同一allocation3的显式参数视图，以及单CTA的4624字节shared视图；连接原类型化参数映像，不是opaque描述符字节解码。 |
| [Tests/Frontend/NativeAllocations.lean](../Tests/Frontend/NativeAllocations.lean) | 检查子分配偏移、兼容重叠、虚拟别名、冲突拒绝、空视图及32/64位越界拒绝。 |
| [native-allocation-check.json](../References/native-allocation-check.json) | 绑定十个独立 Kernel 的分配视图、MoE顺序入口、通用规则和回归的实际源码闭包及检查范围。 |

`layout_matches`、`Arena.native_layout_matches` 及各 `checked_memory_matches` 中的逐地址比较连接新查表函数与原模型布局；检查成功由原有范围、位宽和兼容性条件推出。构造后的环境交给各自已有的源入口：九个实际字节入口使用 `decodeNativeInputSourceLaunch`；Hopper 的 `decode` 使用 `decodeSourceLaunch` 与原类型化初始映像；MoE组合分别使用实际阶段的host参数入口。它们再连接原 Pre 下的全称正确性与同一个候选的 Consistent/Complete 存在性。独立 `pre_satisfiable` 只使用输入初始化、源启动及合法参数实例，不调用最终正确性或非空洞性结论。

MoE的九缓冲区结构属于这一个应用组合，保存在 `Kernels/MoEPipeline/` 并由三个阶段复用。`Arena.native_layout_matches` 对任意地址比较实际分配表查找和原arena布局；有效性只使用原 `Arena.Valid`，空视图不增加正尺寸条件。每个阶段另加自己的参数存储，28/60/32字节实际ABI与32/64/32字节参数分配范围分别保留。

组合入口先检查arena，再初始化Score0/Score1、X、W0/W1五块外部数组。随后三个 `decodeRouting` / `decodeExperts` / `decodeCombine` 对任意阶段输入映像检查本次分配视图并执行原host参数解码；不把Route/E0/E1/Y重新当作输入编码。原共同 `SequentialTrace`、资源计划、全称输出及同一个Consistent/Complete存在性见证保持。

Ampere的shared表对任意原grid逐CTA构造视图：CTA身份保留device/grid、cluster编号等于block编号，物理逻辑身份为4+block；长度为768×warps。原warps上限用于证明32位shared地址范围，不把grid限制为演示值，也不合并不同CTA的shared空间。两个输入保留binary16及原行/列主序，K=0和空输入例外保持。

Hopper的global参数别名与显式kernelParam视图均映射到原allocation3；参数窗口的全部原始padding保留，shared区域为4624字节、原32位shared地址模型。`source_launch`、全称Post、同候选Consistent/Complete和独立Pre实例从原类型化参数映像衔接；它不证明CUDA驱动生成的128字节opaque编码、实际物理分配来源或任意host字节解码。

## 范围与剩余义务

十个独立 Kernel 的基本分配视图和 MoE 顺序入口均使用与原布局相等的有限表；其中七个另有任意兼容扩表下的完整执行、全称 Post、同候选联合非空洞性和独立 Pre 证书。FlashAttention、HopperMatmulParam、MoEExperts 的扩表证书，以及 CUDA 驱动真实 allocator/relocation、窗口与 allocation 身份来源、跨启动释放重用仍未完成。Hopper 接口接收满足原 Pre 的类型化参数/描述符映像；九个实际 host/device 字节入口与该类型化入口分别记录，十个原生字节 ABI 尚未全部认证。当前 Lean 检查及精确源码 artifact 复用范围见 [validation.json](../validation.json)，完整论文/ISA/硬件语义认证仍未完成。

## 合法扩表与输入保持

当前补齐了任意合法扩表的查表、输入初始化和成功标量访存基础；TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、AmpereTiledMatmul、MoERouting和MoECombine已接通实际扩表的完整执行与最终证书；其余三个Kernel和通用重定位迁移仍未完成。

| 文件 | 范围 |
| --- | --- |
| [NativeAllocationFrameRules](../Frontend/NativeAllocationFrameRules.lean) | 检查合法原表与任意额外视图的范围、位宽、交叉兼容；从真实成功构造器推导保留已有映射。支持合法表的任意包含/重排，不依赖前缀隐藏冲突。 |
| [NativeInputFrameRules](../Frontend/NativeInputFrameRules.lean) | 保持实际归一化输入、物理写入列表与整个初始化函数；固定格式检查和物理别名去重保留。 |
| [NativeExecutionFrameRules](../Frontend/NativeExecutionFrameRules.lean) | 保持实际成功的makeMemoryAccess、标量load/store及其完整结果状态；固定参数、普通Oracle、query和参数写保护保持。 |
| [TwoThreadAdd/NativeAllocationFrameProof](../Kernels/TwoThreadAdd/NativeAllocationFrameProof.lean) | 在原范围/对齐/不重叠条件下连接实际分配表、原host/device输入和原Pre；额外视图不变成新的Kernel数据假设。 |

令 before/after 为两张已验证分配表，before的每个视图都包含在after中，则：

```text
Layout(before, address) = some physical
    ⇒ Layout(after, address) = some physical
```

证明利用整个after表的兼容性，允许兼容重叠/别名，不仅支持虚拟范围完全不相交的特例。追加构造器仍检查每个额外视图的状态空间位宽、全部额外视图之间的兼容性，以及它们与原视图的交叉兼容性；不接受相互冲突的表。

`NativeMemoryExtends` 将实际地址解释和不可变入口参数保持为同一值，并记录上述部分映射保持。它是从真实检查结果推导的前端关系，不是新的Consistent字段、Kernel Pre或结果回调。

对于旧环境中实际接受的输入转换，扩表后：

```text
initializeNativeGlobalInputs(before, base, buffers) = ok I
    ⇒ initializeNativeGlobalInputs(after, base, buffers) = ok I
```

这里的I是整个total初始内存函数，实际字节解码、浮点字段检查、物理allocation/offset、别名去重与所有未提供字节均保持。TwoThreadAdd已用其任意两组实际输入字节和任意other映像实例化该推导，并恢复原Pre，未使用最终正确性或非空洞性定理。

同一扩表关系还保持原来成功的makeMemoryAccess、evalLoad和evalStore：完整payload、事件、寄存器/16位backing、PC、指令时钟及query状态保持；固定参数读取与普通Oracle读取的答案/失败分类也保持。此处是成功求值的正向保持，不是所有执行的双向等价。

不能仅凭成功标量求值保持迁移全称正确性：额外分配可能让原先未分配地址的访问成功。TwoThreadAdd已从实际程序和原Pre排除新增执行行为，并在真实扩表图中重新推出原Post及同候选联合非空洞性，见下节；七个 Kernel 的对应已建立，其余三个仍需完成。没有新增分配成功即可正确的通用接口或更强Pre。实际驱动allocator/relocation和跨启动生命周期仍待建立。基础检查记录见 [native-allocation-frame-check.json](../References/native-allocation-frame-check.json)。

## TwoThreadAdd 的任意 Oracle 运行对应

[NativeRunFrameProof](../Kernels/TwoThreadAdd/NativeRunFrameProof.lean) 继续将上述部分映射扩展连接到实际公共解释器。原Pre不变，larger可以是任意满足已验证扩表关系的环境：

```text
原 Pre ∧ NativeMemoryExtends(memory p, larger)
  ⇒ ∀ thread Oracle steps,
       run(program, memory p, Oracle, steps)
         = run(program, larger, Oracle, steps)
```

等式比较完整MachineState，包括PC、寄存器、16位backing、query、指令时钟、状态和事件。不限于成功或完整执行，不要求正确Oracle值，也不额外假定访存落在原分配内。

证明中的 `Prefix` 是现有应用状态的证明侧分类：三个固定参数读取、线程/指针运算、两个数据读取、加法、store、exit和错误停机。`prefix_tick` 从原程序和原Pre证明每个可达状态在两个环境中具有同一下一步；`run_eq` 归纳任意步数。数据读取直接分类实际readLoadValue结果：错误答案在两边同样失败，任何合法32位值都由原分配检查支持；没有把期望输入值当成Oracle前提。该分类不解释新指令、不筛选候选，也不是第二套PTX执行器。

`originalCandidate` 保留同一个实际Oracle和步数，`finalState_eq`、`complete_iff` 和 `program_events_eq` 推出原候选与扩表候选的最终状态、Complete和程序事件对应。`originalObserved` 使用原合法观察域和同一observed函数；`observe_original_allocated` 对原有global物理字节证明观察值相同，`post_iff` 比较原Post所涉及的全部输出字节。

扩表可能增加global观察字节或改变虚拟别名代表，因此不声称完整观察事件图相同，也不由运行等价直接推断Consistent。下节保留真实新增Observer，从实际源事件和原内存保护分别证明全称Post与一个统一合法完成候选。

[NativeExecutionFrameRules](../Frontend/NativeExecutionFrameRules.lean) 还从实际成功的原makeMemoryAccess推出整个footprint的物理字节/值关系双向保持，并保留安装同一原生参数映像后的扩展关系。这些规则服务于下一步实际事件图迁移，不放宽任何运行或一致性检查。当前源码记录见 [native-run-frame-check.json](../References/native-run-frame-check.json)。

## TwoThreadAdd 的扩表完整证书

证明链保留原PTX、原Pre/Post、同一解释器及全部22项约束：

```text
实际检查通过的有限扩表 + 实际输入字节
  → 整个初始化I不变 + 原Pre
  → 任意Oracle/步数的真实运行对应
  → 全部新增Observer的真实事件图 + 原noMixedSizeRace
  → ∀ e, Consistent(e) ∧ Complete(e) → 原Post(observe(e))
同时 → ∃同一个e, Consistent(e) ∧ Complete(e)
```

`NativeGraphFrameProof` 从完整程序事件推导真实写入来源，证明参数读取字节未写；即便额外global视图指向参数物理allocation，也不假设整个global映像与参数区分离。写入沿真实程序顺序、线程退出、API完成和Observer边形成原cause，因而新增观察不会造成race。参数读取与Observer均不造成race，其余实际数据访存是对齐4B；由此推出原全局mixed-size保护，不额外假设noMixed/untaint。

`NativeCorrectnessFrameProof` 使用扩表图本身的统一Consistent见证：启用原条件内存法则，排除A/B的实际写入，推出普通Oracle读取的真实输入值，得到唯一C写入，再用Observer的实际读源/读值/因果规则证明原Post。没有先假定旧观察图Consistent，也没有更改Observer语义。

`NativeWitnessFrameProof` 和 `NativeNonvacuityFrameProof` 使用原Oracle/步数构造存在性候选。对每个程序读取和全部额外Observer读取，分别证明值来自实际唯一写入，或来自无写入字节的初始W0；allocation2中输出范围之外的额外字节也保留初始值。公共IndependentWriterWitness由这些已证事实构造同一rf/co等关系并验证原全部22项约束；Complete属于同一候选。该存在性选值不是对全称候选的Oracle约束。

公共 `ObserverDomainConstruction.ofCandidates` 对有限实际站点按物理字节去重。前端 `NativeObservationDomain` 枚举实际有限分配表的global字节，保留所有设备、偏移和兼容别名，证明覆盖后生成合法完整观察域。`NativeAllocationCertificate.checked_extension_certificates` 直接接受实际成功构造结果并生成该域；`extra_allocations_certified_native_inputs` 再连接任意原生输入和合法兼容额外视图，不要求调用者提供一个假定存在的观察域。原Pre由实际初始化独立推出，未使用最终Post或非空洞性结论。

此证书仅覆盖TwoThreadAdd的任意合法兼容扩表，不是其余Kernel的迁移、任意指针重定位、驱动allocator/窗口来源或跨启动释放重用的证明。源码闭包和实际检查范围见 [native-allocation-certificate-check.json](../References/native-allocation-certificate-check.json)。

## SimpleMegakernel 的扩表完整证书

[NativeAllocationCertificate](../Kernels/SimpleMegakernel/NativeAllocationCertificate.lean) 将同一有限表检查和完整Observer域构造连接到原双CTA ticket调度程序。任意合法兼容额外视图下，实际24字节host参数和counter输入保持整个初始化I，并独立推出原Pre。`checked_extension_certificates` 在任意满足原Pre的I下，证明扩表统一Consistent/Complete的全称原Post，并构造同一个合法完成候选；完整观察域由成功构造结果生成，不需调用者假定存在。运行器、PTX、原Pre/Post及原22项约束均不修改。

证明分三步。首先，`NativeRunFrameStates/Proof` 从实际程序分类任意Oracle ticket及全部分支：合法32位值走相同counter RMW，错误类型在两边同样停机；ticket既非0也非1时的no-job路径也保留。由原范围/对齐/不重叠条件证明任意有限步数的完整MachineState相同，没有额外的正确Oracle或访存域假设。通用 `NativeAtomicFrameRules` 只提供实际成功RMW的完整状态及两个facet保持，完整运行对应仍由本Kernel实际控制流推出。

其次，扩表图保留全部额外Observer及其物理别名。实际程序写入来源、参数未写、退出/API完成cause和原noMixed均由事件推出。`NativeCounterFrameProof/NativeCounterOrderFrameProof` 使用同一CandidateConstraints见证的原coherence、RMWAtomicity、SC-per-location与ValueAgreement，推导两个ticket为0/1及counter最终值2；再由真实分支推出x=1、y=2，公共Observer读源/因果法则给出原Post。ticket结论不是Pre，也不是Oracle筛选条件。

最后，存在性候选保留原实际Oracle/步数，counter的两个RMW分别读0/1并写1/2，原两个job分别写1/2。`NativeWitness*FrameProof` 对每个物理字节构造局部rank/co与真实读源，验证原SingleCopy/RMWAtomicity及全部其他内存法则；没有误用“每字节单写者”的见证。全部新增Observer字节来自实际最终写入或未写W0：即使allocation身份是0/1/2，三个4B单元范围之外的额外偏移也选择初始源。`NativeNonvacuityFrameProof` 验证原全部22项约束和同一候选的Complete。

当前任意合法兼容有限扩表证书共覆盖七个独立Kernel；其他三个Kernel、任意重定位、驱动allocator/窗口来源及跨启动释放重用仍待完成。证据见 [megakernel-native-allocation-certificate-check.json](../References/megakernel-native-allocation-certificate-check.json)。

## Elementwise 的扩表完整证书

[NativeAllocationCertificate](../Kernels/Elementwise/NativeAllocationCertificate.lean) 连接任意原始合法 N/grid/block、原输入实数和有限兼容分配扩表。原 PTX/Pre/Post、统一解释器、固定参数直接读取及22项约束保持。实际成功构造的有限表生成整个 Observer 域，调用者无需提供一个假定存在的观察域。

证明顺序为实际输入初始化与原 Pre → 任意 Oracle/有限步数的完整状态对应 → 完整实际事件来源、物理访问及 API 完成 → 同一原一致性见证下的 noMixed/输入未 taint/全称原 Post。错误类型、任意合法32位回答、越界线程和 N=0 均保留，没有用成功 load/store 的单向保持代替完整运行证明。

存在性逐一检查实际参数读取、X 读取及全部 Observer：输出范围读取真实仿射结果的写入，其余字节读取未写 W0。额外 global 视图可以与参数物理区别名，也可以覆盖原 Y 分配的未写尾部，不要求额外视图与旧视图完全不重叠。`NativeFrame.correctness_and_nonvacuity` 给出全称原 Post 及同一个 Consistent/Complete 候选；`extra_allocations_certified_native_inputs` 接上真实输入字节，`extended_pre_satisfiable` 独立证明初始化后的原 Pre 有实例。

当前这类扩表证书覆盖 TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、AmpereTiledMatmul、MoERouting 和 MoECombine，其余三个 Kernel、通用重定位、驱动来源和释放重用生命周期仍待完成。证据见 [elementwise-native-allocation-certificate-check.json](../References/elementwise-native-allocation-certificate-check.json)。

## ScalarMatmul 的扩表完整证书

[NativeAllocationCertificate](../Kernels/ScalarMatmul/NativeAllocationCertificate.lean) 在任意原 Pre 下，将任意合法兼容有限分配表接到同一个实际解释器和完整 Observer 域。实际36字节 host 参数及 A/B 行主序 binary32 输入保持整个初始化 I；原 M/N/K、空数组、K=0、原对齐/不重叠例外均保留。

证明先对任意 Oracle、任意有限步数推导原表与扩表的完整 MachineState 相等，包括错误回答导致的 fault、越界线程退出及每次循环读取；随后在实际扩表图上分类参数/输入/输出/全部 Observer，推导 noMixed 和输入未 taint。使用该候选自己的共同22项见证确定 A/B 的值、完整 K 维累加、唯一 C 写入和最终 Observer，得到 `NativeFrame.universal_correctness`。

`NativeFrame.joint_nonvacuity` 复用原实际 Oracle 与步数，并验证扩表图中每个真实读取的载荷，含参数物理别名、额外分配及输出尾部。`extended_zero_pre_instance` 独立完成实际初始化和原 Pre 构造；最终证书从成功检查的有限表生成全部观察域，不要求调用者假定存在。当前扩表证书覆盖七个独立 Kernel；其余三个、通用 relocation、驱动元数据与生命周期仍待完成。见 [源码证据](../References/scalarmatmul-native-allocation-certificate-check.json)。

Ampere 的任意合法兼容扩表已完成原 Pre 下全称原矩阵积 Post、逐 Pre 同候选全部22项 Consistent/Complete 联合非空洞性及独立实际初始化 Pre 构造。完整 Observer 域从实际检查通过的有限分配表生成，保留额外 global 视图和指向已写 shared backing 的物理别名。联合候选复用实际 Oracle/步数，观察字节从实际写入选源；原11项 EnabledMemoryLaws 和全部非内存协议在同一见证上证明，没有增加 Pre、投影旧 Consistent 或削弱异步语义。完整扩表证书现覆盖 TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、AmpereTiledMatmul、MoERouting、MoECombine 七个；其余三个、通用重定位、驱动来源、生命周期和完整论文/ISA 对应仍待完成。 证明文件与边界见 [AMPERE_ALLOCATION_FRAME](AMPERE_ALLOCATION_FRAME.md)。

## MoERouting 的扩表完整证书

[NativeAllocationCertificate](../Kernels/MoERouting/NativeAllocationCertificate.lean) 从实际检查通过的有限分配表生成完整 `GlobalObservationDomain`，连接28字节 host 参数、两块 binary32 分数输入、原 Pre、全称原 Post 与逐 Pre 联合非空洞性。其余七块 arena 设备缓冲区以及未提供字节保留任意原初值，不在路由启动时重置其他阶段的数据。

证明顺序为：

1. `NativeAllocationFrameProof` 保持实际完整初始化和原 Pre。`NativeRunFrameStates`、`NativePrefixTickFrameProof` 和 `NativeRunFrameProof` 对任意 Oracle、每个有限步数证明整个 MachineState 相等，包含错误类型 fault、inactive 提前退出和 N=0。逐步状态只是公共解释器的可达不变量。
2. `NativeCandidateFrameProof` 保持实际步数、Complete 和全部程序事件。`NativeGraphSourceFrameProof`、`NativeAccessFrameProof`、`NativeWriteSourceFrameProof` 分类完整扩大图中的参数读取、两次未知值 score 读取、真实 route 写入和所有额外 Observer；程序访问保持原物理字节/payload。
3. `NativeCompletionFrameProof` 和 `NativeMemoryRegimeFrameProof` 在同一扩大图建立真实写入到观察的完成因果关系、参数区无写入及原 mixed-size 保护。`NativeInputSupportFrameProof`、`NativeInputValueFrameProof` 从原读源/读值法则恢复实际两次 score 的输入值，未把期望值加入 Pre 或指定任意候选的 Oracle。
4. `NativeCorrectnessFrameProof` 证明实际比较/选择和路由 store 的载荷，再由真实事件唯一性、完成同步和原内存法则推出完整域中原 Post 的输出字节。该结论量化所有 Consistent/Complete 候选。
5. `NativeWitnessInventory*`、`NativeWitnessGraph*`、`NativeWitnessOutput*`、`NativeWitnessOrder*`、`NativeWitnessPayload*` 复用实际可执行 Oracle/步数，核对所有程序读和额外 Observer 的初始或真实 store 来源；`NativeNonvacuityFrameProof` 复用公共 IndependentWriterWitness 证明同一实际候选的全部22项约束和 Complete。`NativeAllocationPreSATProof` 另行用零输入独立构造原 Pre，不调用正确性或非空洞性证明。

完整观察域允许 global 视图指向参数物理存储及 route 分配的未写尾部；这些读取仍须满足同一公共模型。证据见 [moerouting-native-allocation-certificate-check.json](../References/moerouting-native-allocation-certificate-check.json)。完整模型、ISA 整体包含关系、真实 allocator/窗口来源和跨启动释放重用仍未认证。

## MoECombine 的扩表完整证书

输入为两块行主序 N×H binary32 矩阵，原输出规格仍为 Y[i,j]=E0[i,j]+E1[i,j]。扩展表保留原九块 arena 及32字节参数区；兼容的新视图可以增加 global 观察字节、物理别名及输出尾部。未提供的输入区域外字节保留调用者原初值，N=0 或 H=0 仍按原规格处理。

证明按实际执行推进：`NativeAllocationFrameProof` 保持完整初始化和原 Pre；`NativeRunFrameProof` 证明任意 Oracle/有限步数的完整状态相等；`NativeCompleteDataProof` 和 `NativeGraphSourceFrameProof` 恢复真实读写；`NativeCompletionFrameProof` 与 `NativeMemoryRegimeFrameProof` 推出完成因果和 noMixed；`NativeCorrectnessFrameProof` 从同一公共见证恢复输入及最终原 Post。

`NativeWitness*FrameProof` 与 `NativeNonvacuityFrameProof` 复用原可执行 Oracle/步数，检查新增 Observer、参数物理别名和未写输出尾部的所有真实读源，在同一完整图上构造全部22项约束及 Complete；没有投影旧 Consistent。`NativeAllocationPreSATProof` 独立构造原生零输入的 Pre；`NativeAllocationCertificate` 从真实检查通过的有限表生成完整 Observer 域并汇总三项结论。

所有专用证明留在 [Kernels/MoECombine](../Kernels/MoECombine/README.md)，最终入口为 [NativeAllocationCertificate](../Kernels/MoECombine/NativeAllocationCertificate.lean)，当前源码证据见 [扩表记录](../References/moecombine-native-allocation-certificate-check.json)。原 PTX、Pre/Post、公共解释器、22项约束及异步语义不变；此证书不代替完整模型、其他三个扩表 Kernel、真实驱动 relocation 或生命周期证明。
