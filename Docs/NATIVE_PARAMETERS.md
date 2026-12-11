# 原生参数与设备输入字节到统一启动入口

[NativeParameters](../Frontend/NativeParameters.lean)增加可选 host 字节缓冲区入口。它由同一 PTX 源码与实际参数符号 relocation 解出 ABI 布局，构造现有不可变 EntryParameterImage，再调用原 decodeSourceLaunch；没有新增解释器、Oracle 回调、一致性谓词或输出假设。

## 输入转换

- 布局必须通过既有 validFor，包含声明顺序、对齐、范围及不重叠条件。不存在“驱动必须采用 canonical layout”的假设。
- 参数区实际所需字节必须来自所给 buffer；短缓冲区明确报错，不能补0。缓冲区中参数区以内的 padding 保留原始字节。
- 整数、指针及未标注浮点字段的 raw 字节保留实际位模式；指针的状态空间、作用域归属及对齐继续由原源码启动接口检查。
- 按类型声明的有限 f16/bf16/f32/f64 输入，由 [NativeFloatInput](../Common/PTX/Base/NativeFloatInput.lean)直接提取 sign/exponent/fraction，计算精确有理值，再用既有 realBytes 进入论文的实数抽象。包含非正规数；两种零符号都映射实数0。这里不实现浮点舍入算术。
- NaN、无穷大及未选择原生主机编码的 TF32 明确拒绝。raw 字节数组内的浮点字段须提供下面的显式 ABI 字段说明；任意整数/浮点位重解释及原生 tensor-map 位编码仍未接入，不能把未标注 raw 数据猜成实数或描述符。

nativeFloatParameterWrites_of_slice 绑定实际 buffer 切片、little-endian 组装及有限值解码结果；nativeParameterBytes_of_empty_writes 说明无浮点补丁时实际输入字节按原样保留。decodeNativeParameterSourceLaunch_sound 证明成功的新入口必须通过既有源启动接口的全部检查，不会绕过准入。

[代表检查](../Tests/Frontend/NativeParameters.lean)包括两个宽度的负数、最小非正规值、half/bfloat 正常值、负零、非有限拒绝、整数保留、短 buffer 拒绝及真实 f32 字节到既有实数片段的转换。它们不是完整 IEEE 或所有 ABI 的认证。

## raw 结构体中的有限浮点字段

PTX 的 .param .align 4 .b8 args[8] 只保留字节数组声明，无法据此推断 host 结构体中哪些字节原来是浮点数。当前同一 nativeParameterBytes、nativeEntryParameterImage 和 decodeNativeParameterSourceLaunch 接口接受可选 NativeParameterFloatField 列表；省略时字段列表为空，原入口行为保持。

例如，host ABI 中一个8字节结构体包含偏移0的 uint32 和偏移4的 float，可传入字段说明 ⟨"args",4,.f32,1⟩。说明只包含原参数名、参数内字节偏移、格式和元素数量，没有数据值、Oracle 或结果回调。字段值仍从实际 buffer 中对应的 little-endian 字节解码成精确有理数，再生成原 realBytes 片段。

字段必须位于同名、无指针属性的原始 .b8 数组声明内部，元素数量须为正；越界、未知参数、试图覆盖普通标量/指针声明、重复或相互重叠的补丁均明确拒绝。未覆盖的 header、整数与 padding 字节保持原位模式。非有限值及 TF32 沿用有限输入解码器的拒绝路径。实际 PTX 读取的地址、对齐、输入来源及类型检查继续由原解释器负责，不因字段标注而放宽。

nativeParameterFieldWrites_sound 保留实际声明查找和字段范围检查；nativeParameterBytes_of_patch_groups 描述所有已检查补丁如何作用于实际输入字节。现有源启动 sound/of_checks 证明已经对任意字段列表量化，仍绑定同一个 decodeSourceLaunch。[结构体检查](../Tests/Frontend/NativeParameterFields.lean)证明实际含1.5的 binary32 buffer 保留整数 header、构造既有 EntryParameterImage，并由既有固定参数读取器得到该值；同时检查越界、未知参数、整数声明和重叠字段被拒绝。

字段说明是调用方提供的 host ABI 类型/布局信息，其正确性仍属于外部 ABI 对应义务。这里没有自动推断 C/C++ 结构体布局，也没有建立任意整数/浮点混合位视图或 float 算术结果重新编码为原生字节的语义，不能据此宣称完整原生 ABI 认证。

## 设备输入缓冲区

[NativeMemory](../Frontend/NativeMemory.lean)接收实际设备输入字节、明确的 global 状态空间虚拟地址及可选浮点字段位置/类型。每个字节经原 MemoryEnvironment.layout 解析到真实物理标识，并写入本次启动的固定初始图 I。字段仍只包含 offset/format/count，有限浮点数从实际 little-endian 字节解码；未标注字节保留位模式。地址超出该 global 地址宽度、任一字节未分配、字段越界或重叠、不同输入描述重复写入同一物理字节均明确拒绝。重复物理输入描述被拒绝不妨碍程序通过原布局的别名读取同一份输入。

[NativeMemoryRules](../Frontend/NativeMemoryRules.lean)证明成功输入的物理写入键唯一、每个接受的写入成为其物理字节的初值，以及没有提供的字节保持原 base。输出、无关内存及未初始化存储均不补0。[NativeLaunch](../Frontend/NativeLaunch.lean)先执行该输入检查，再调用原 decodeNativeParameterSourceLaunch；其 sound/of_checks 证明绑定同一条入口。普通 ld、collective 和一致性判定完全保持，没有将普通读改成直接读取 host buffer。

[代表检查](../Tests/Frontend/NativeMemory.lean)将包含整数 header 和实际 binary32 的8字节 buffer 归一化，证明其1.5实数片段进入原物理初值，并检查无关字节保留及未分配/重复物理描述/地址溢出被拒绝。这不是完整浮点 Kernel 或 CUDA 驱动 ABI 证书。

NativeGlobalBuffer 地址明确属于 global 状态空间；上述可选 generic 入口另按实际窗口检查。驱动 relocation、窗口元数据来源与实际分配标识的外部对应仍是义务。完整设备映像只覆盖调用方实际提供并通过检查的输入区域，其余任意初值由 base 保留。参数物理初值与固定参数映像的一般对应仍需具体布局证明。

## generic 设备输入指针

[NativeGenericMemory](../Frontend/NativeGenericMemory.lean)接收单独的 NativeGenericGlobalBuffer 类型，明确其地址是 generic 指针。根据固定 [PTX §6.4.1.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#generic-addressing)，generic 指针在不被 const/local/shared 窗口遮蔽时指向同数值的 global 地址。

checkNativeGenericGlobalBuffer 检查 generic 地址宽度，并对本次启动的每个线程、每个输入字节调用现有 resolve 与 entryParameterAddress：必须解析到本设备预期 global 字节，且不能是固定参数别名。只检查第一个线程或起始字节均不充分，因为窗口可以归属于特定线程，也可能只覆盖缓冲区后半段。歧义、const/local/shared 遮蔽、跨窗口、固定参数别名及地址溢出明确拒绝。

接受后，原始地址、实际 bytes 和格式字段原样转给已有 NativeGlobalBuffer 初始化器；原 global 宽度、分配、浮点字段与物理重复检查继续执行。没有新建 layout、改写指针或补齐未分配字节。native_generic_global_buffer_every_thread_byte 对任意成功转换推导每个 ThreadCoord/字节的相同分类，无须增加 Kernel Pre。

[NativeGenericLaunch](../Frontend/NativeGenericLaunch.lean)提供 decodeNativeGenericInputSourceLaunch，分类后调用同一个 decodeNativeInputSourceLaunch。sound/of_checks 证明连接原 host 参数转换、物理初始化及源码准入；普通数据仍查询原 Oracle，固定参数仍直接读。

[代表回归](../Tests/Frontend/NativeGenericMemory.lean)检查实际整数/header/有限浮点 buffer 经新入口得到原初值，还检查第二线程专属 local 窗口、中途 shared 窗口、const 窗口、global 内的参数别名、矛盾窗口、generic32 溢出与未分配输入拒绝。本接口检查调用方提供的窗口元数据，不认证 CUDA 驱动如何生成这些窗口或真实物理分配。

## TwoThreadAdd 接入

[NativeInputProof](../Kernels/TwoThreadAdd/NativeInputProof.lean)将三个实际64位指针的24个 little-endian host 字节接到原 PTX 的启动。证明新入口得到原 kernel，并原样复用原 Pre 下全称正确性、同一候选 Consistent/Complete 非空洞性和独立 Pre 可满足性。检查状态以 [validation.json](../validation.json) 为准，pending 为 true 时不能把目标当作通过。

[NativeMemoryProof](../Kernels/TwoThreadAdd/NativeMemoryProof.lean)进一步把两组任意32位输入的实际 little-endian 字节接到同一入口。parameterBase 只从实际24个 host 参数字节填充参数物理区，不预置 A/B；A/B 由通用设备输入转换经原布局分别进入原 allocation0/1，输出和其他初值任意保留。证明量化任意原合法指针布局和任意两组32位输入，在原 noWrap/aligned/disjoint 条件下推导原 Pre 的参数/inputA/inputB 三类字节条件，再复用原全称正确性及同候选 Consistent/Complete 非空洞性。native_pre_satisfiable 另给任意输入都有合法布局的启动。原 PTX、原 Pre/Post、普通数据 Oracle 和22项约束都没有改变。

这是 TwoThreadAdd 的实际参数+设备字节到原规约闭环，不是所有 Kernel 的完整原生输入认证，也不证明 CUDA 驱动的实际地址窗口或 constant-bank 选址。

[NativeGenericInputProof](../Kernels/TwoThreadAdd/NativeGenericInputProof.lean)进一步将 A/B 输入明确作为 generic 设备指针，证明在任意原 noWrap/aligned/disjoint 下，新公共检查得到原 global 输入映像，实际源启动等于原 kernel。generic_correctness_and_nonvacuity 保留原 Pre、原全称 Post 和同候选 Consistent/Complete；generic_pre_satisfiable 对任意两组输入提供合法布局。没有添加正确 Oracle、窗口成功或预期输出作为新的 Kernel 前提。当前 Kernel 自有窗口表为空，分类由真实公共 resolver 推导；不借此声称全部 Kernel 或驱动 ABI 已迁移。

该 Kernel 的[独立编译器参考](../Kernels/TwoThreadAdd/NativeABI/README.md)使用当前相同 kernel.ptx、已存在的 CUDA13.2 V13.2.78 ptxas 和 sm_80。ELF 元数据实际给出三个8字节参数、偏移0/8/16及总长24，与源 relocation 布局一致。没有 GPU 执行；本次二进制的 constant-bank base0x160 与参数区偏移是不同概念。它不证明所有编译器、驱动或规范 CUDA13.4.2 的 ABI。

## SimpleMegakernel 接入

[NativeInputProof](../Kernels/SimpleMegakernel/NativeInputProof.lean) 将 counter/x/y 的三个64位指针的24个实际 host 字节，经同一公共参数接口接到原参数映像与源启动。[NativeMemoryProof](../Kernels/SimpleMegakernel/NativeMemoryProof.lean) 再将设备 counter 的四个初始零字节通过原 global layout 写入 I，未提供的 x/y 及其他字节保持任意 base。noWrap/aligned/disjoint 沿用原分配条件，原参数字节与 counterZero 从实际输入构造推导；没有预设 ticket、最终输出或正确 Oracle。

该入口得到同一原 kernel，复用原全称正确性与同候选 Consistent/Complete，并独立给出合法布局的 Pre 实例。专项证据见 [native memory 记录](../References/simplemegakernel-native-memory-check.json)。它不认证驱动分配来源。整合状态仍以 validation.json 为准。

## Elementwise 的实际浮点参数与设备输入

[NativeInputProof](../Kernels/Elementwise/NativeInputProof.lean) 将原五个参数的28字节 host buffer 接到同一源码启动；X/Y/N 保持实际位模式，alpha/beta 从各自 binary32 字节解码为有限有理值，再进入既有实数抽象。[NativeMemoryProof](../Kernels/Elementwise/NativeMemoryProof.lean) 将任意 N 个实际 X 浮点字经原指针/layout 写入 I，包括 N=0 的空数组。原几何、覆盖、索引范围、对齐、地址不溢出和不重叠条件保持；原 Pre 的参数及 X 字节条件从输入构造推导。

[NativeFloatBufferRules](../Frontend/NativeFloatBufferRules.lean) 给出这条输入依赖的通用证明：任意长度数组的连续切片、有限字的逐元素转换、补丁键的逐字节唯一性和完整归一化。零长度使用空字段列表，不绕过既有非空字段检查。普通数据读取仍使用原 Oracle；Y 和其他未提供字节保留任意 base。

最终入口复用原全称正确性及同候选 Consistent/Complete，并提供独立原生 Pre 实例。原 Kernel 保留任意实数的原 Pre/Post；可选原生入口处理能由实际有限字节表示的输入，不增加 IEEE 计算或驱动 ABI 认证。当前源码绑定见 [Elementwise 证书](../References/elementwise-direct-parameter-check.json) 和 validation.json。

## ScalarMatmul 的二维矩阵与零内维度

[NativeInputProof](../Kernels/ScalarMatmul/NativeInputProof.lean) 将原 A/B/C 指针和 M/N/K 的36个实际 host 字节接到原参数映像。[NativeMatrixProof](../Kernels/ScalarMatmul/NativeMatrixProof.lean) 比较连续数组字节与原行主序 matrixByte；[NativeMemoryProof](../Kernels/ScalarMatmul/NativeMemoryProof.lean) 将 M×K 和 K×N 个实际有限 binary32 输入经原 layout 写入 I，保留 C 和其他未提供字节的任意初值，再推导原 Pre。没有增加尺寸为正、正确 Oracle 或预期输出条件；空缓冲区原有的对齐/不重叠例外保持。

同一源启动复用原全称正确性和同候选 Consistent/Complete。正常维度及 K=0 另有独立的实际源码启动/Pre 实例；这些实例不以正确性或非空洞性定理为前提。原来的三份检查入口继续保留，[Certificate](../Kernels/ScalarMatmul/Certificate.lean) 补充汇集原生入口；[证据记录](../References/scalarmatmul-direct-parameter-check.json) 绑定全部四个入口的依赖并集。

## MoERouting 的实际分数数组

[NativeInputProof](../Kernels/MoERouting/NativeInputProof.lean) 按原源码偏移 0/8/16/24 检查 Score0、Score1、Route 与 N 的28个 host 字节，得到原固定映像和同一源码启动。[NativeMemoryProof](../Kernels/MoERouting/NativeMemoryProof.lean) 将两块各含 N 个实际 binary32 字的分数数组逐元素解码，经原 arena 布局写入 I，再推出未修改的原 Pre。包括 N=0；原 arena.Valid、几何、覆盖及索引范围仍是外部分配/启动条件，其余字节保留任意 base。

[NativeCertificate](../Kernels/MoERouting/NativeCertificate.lean) 连接原全称正确性和同候选 Consistent/Complete；独立 native_pre_satisfiable 只调用字节构造与源码启动，另有联合 demo 证书。没有预设普通读取答案或最终专家编号。原来的任意实数 Pre/Post 保留，具体源码绑定和整合状态见 [原生输入记录](../References/moerouting-native-memory-check.json) 与 validation.json。

## Ampere 的半精度输入及两种物理布局

[NativeInputProof](../Kernels/AmpereTiledMatmul/NativeInputProof.lean) 将原A/B/C指针和M/N/K的36个host字节接到原固定参数映像及同一源码启动。[NativeMatrixProof](../Kernels/AmpereTiledMatmul/NativeMatrixProof.lean) 将实际连续有限浮点数组与原matrixByte逐字节比较，分别保留A行主序、B列主序。[NativeMemoryProof](../Kernels/AmpereTiledMatmul/NativeMemoryProof.lean) 只初始化两块有限binary16输入，经原layout映射后推导原Pre；C与其他未提供字节保留任意base。原全warp、尺寸整除、tile覆盖、对齐、不溢出和不重叠条件逐项保留，空矩阵及K=0不增加额外正性条件。

[NativeCertificate](../Kernels/AmpereTiledMatmul/NativeCertificate.lean) 复用原全称正确性及同候选Consistent/Complete，并独立构造普通维度和K=0的原生源码启动/Pre实例。参数仍直接读取，普通数据与矩阵答案仍经原Oracle及公共协议约束；没有预设累加器或输出。原任意实数Pre/Post不变，有限原生输入只是可表示子集。具体源码闭包和整合状态见[记录](../References/ampere-native-memory-check.json)及validation.json，不认证一般驱动/relocation或IEEE计算。

## MoECombine 的实际专家输出矩阵

[NativeInputProof](../Kernels/MoECombine/NativeInputProof.lean)按偏移0/8/16/24/28，将E0、E1、Y、N、H共32个host字节接到原固定参数映像和同一源码启动。[NativeMemoryProof](../Kernels/MoECombine/NativeMemoryProof.lean)将两块行主序N×H有限binary32输入，经原arena映射写入I；Y及其余未提供字节保留任意base。由实际字节推导原Pre的参数和两项输入条件，原arena.Valid、同设备、几何、行列覆盖及不溢出条件逐项保持。

[NativeCertificate](../Kernels/MoECombine/NativeCertificate.lean)复用原任意一致完成执行的Post证明及同候选Consistent/Complete，另独立构造原生源码启动与Pre实例。一般定理量化任意N/H及其实际有限输入，包括空输出；不添加尺寸正性、正确Oracle或结果条件。该独立输入适配器不在内部边界重放；三阶段共同历史入口见下文。完整驱动/relocation、IEEE算术或硬件仍未认证。源码闭包见[记录](../References/moecombine-native-memory-check.json)，整合状态以validation.json为准。

## MoEExperts 的整数路由与三块矩阵

[NativeInputProof](../Kernels/MoEExperts/NativeInputProof.lean)按原源码ABI编码Route、X、W0、W1、E0、E1六个指针与N/D/H，共60个实际host字节。[NativeBuffersProof](../Kernels/MoEExperts/NativeBuffersProof.lean)分别保留路由u32位模式与有限binary32解码，将N个路由、N×D个token和两块D×H权重经原arena写入I，并证明四组写入不会覆盖同一物理字节。路由输入必须对应原Pre的0/1选择；浮点转换条件只约束输入编码，不约束普通读取或计算输出。

[NativeMemoryProof](../Kernels/MoEExperts/NativeMemoryProof.lean)从实际输入推导未修改的原Pre，保留原arena.Valid、同设备、两专家网格、行列覆盖及索引不溢出条件；E0/E1和其余未提供字节保持任意base。没有增加N/D/H正性，空数组及D=0按原Pre处理。[NativeCertificate](../Kernels/MoEExperts/NativeCertificate.lean)连接原全称正确性及同候选Consistent/Complete，并独立构造实际输入/源码启动的Pre实例。该独立输入适配器不在内部边界重放，三阶段共同历史入口见下文；驱动/IEEE计算/硬件仍未认证。源码闭包与当前状态见[记录](../References/moeexperts-native-memory-check.json)及validation.json。

## MoE 原生流入口与同一共同历史

[NativeBuffersProof](../Kernels/MoEPipeline/NativeBuffersProof.lean)只接收五块外部输入：Score0/Score1各N个、X为N×D个、W0/W1各D×H个有限binary32字。公共归一化和原arena映射产生流入口字节，推出未修改的原InitialSpec；Route、E0/E1、Y及其他未提交分配保留任意base，另有显式frame证明。空数组不增加正性条件。

[NativeSourceProof](../Kernels/MoEPipeline/NativeSourceProof.lean)复用各子Kernel已经检查的28/60/32字节host参数桥，对任意三个incoming映像证明解码出的启动恰为原共同历史的三个启动。只有流入口初始化外部设备输入；内部边界只绑定host参数，继续使用前一阶段实际Observer/共同历史的原始交接，不重放Route/E0/E1输入适配器。

[NativeCertificate](../Kernels/MoEPipeline/NativeCertificate.lean)把这些构造连接到原统一流Consistent的全称正确性和同一候选Consistent/Complete存在性，保留全部22项约束；独立native_pre_satisfiable只使用输入构造、源码启动和配置实例。当前这是原生**输入与host源码到论文实数模型共同历史**的证书，不认证实际驱动传参、IEEE逐步舍入、输出物理位编码或硬件执行。中间值无需重新转成有限binary32。源码绑定见[记录](../References/moepipeline-native-input-check.json)，当前整合状态见validation.json。

## FlashAttention 的实际 Scale 与三块输入矩阵

[NativeInputProof](../Kernels/FlashAttention/NativeInputProof.lean)将Q/K/V/O四个指针、M/N/D及Scale共48个host字节，经原源码ABI归一化。程序使用ex2，而原parameterByte存储alpha/log(2)；因此实际有限binary32 Scale解码为s后，原数学系数为alpha=s×log(2)。desired_alpha_div_log对任意s证明这两种参数表达一致；没有把某个有限log2e近似量当作理想无理数，也没有要求任意给定alpha都能作为有限Scale直接存储。

[NativeMatrixProof](../Kernels/FlashAttention/NativeMatrixProof.lean)连接行主序数组与原matrixByte；[NativeMemoryProof](../Kernels/FlashAttention/NativeMemoryProof.lean)将M×D个Q、各N×D个K/V实际有限binary32输入经原布局写入I，再推出原Pre。原几何、覆盖、索引范围、条件性非空key、对齐、不溢出及不重叠条件逐项保持；不额外要求维度为正，空缓冲区例外保留，O与未提供字节保持任意base。

[NativeCertificate](../Kernels/FlashAttention/NativeCertificate.lean)复用原全称正确性及同候选Consistent/Complete，独立构造实际源码启动和Pre实例。原内积、在线softmax、任意实数Pre/Post和公共约束不变；原生输入只选出可由实际有限字表示的输入与上述系数。它不认证IEEE逐步误差、驱动/relocation或硬件。源码闭包见[记录](../References/flashattention-native-memory-check.json)，当前整合状态见validation.json。

## 尚未完成的通用对应

initial 仍是模型的初始字节图；可选设备输入入口已检查并初始化所给区域，其余字节保留 base。参数物理初值与固定映像、输入类型说明与 host ABI 的一般对应尚需逐布局建立。TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、MoERouting、AmpereTiledMatmul、MoECombine、MoEExperts 与 FlashAttention 已从实际参数与设备输入字节推导各自原 Pre；其余 Kernel 仍使用原有逻辑输入和原 Pre，不能据此宣称已全部迁移原生入口。


原生缓冲区适配不等于完整 ABI/编译器对应。驱动提供的实际 relocation、generic 指针窗口、constant-bank 及多模块生命周期仍需对应；结构体 raw buffer 的有限浮点字段已有显式类型/布局入口；调用方字段说明与真实 host ABI 的对应、任意位重解释仍需验证。原生 tensor-map 编码、设备更新及跨启动缓存历史仍是独立未完成项。既有10个 Kernel 的逻辑输入映像和原规约没有被该可选入口替换或加强。

有限 binary32/64 输入格式参考固定 [CUDA13.4.2 Floating Point §2.1](https://docs.nvidia.com/cuda/archive/13.4.2/floating-point/index.html#formats)；half/bfloat 格式以固定 [PTX ISA9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html) 为准。该格式说明与有限输入实现不能替代整套 IEEE/硬件行为包含证明。

## Tensor-map API 参数

[TensorMapArguments](../Frontend/TensorMapArguments.lean) 是独立的类型化参数到既有语义描述符接口。Hopper 的 A/B 参数已由原 Pre 推导其有效性及原 map 对应，但没有将未标注 raw 字节猜成描述符；opaque 编码与 CUDA 调用仍未接入。字段单位、专用定理和剩余义务见 [TENSOR_MAP_ARGUMENTS](TENSOR_MAP_ARGUMENTS.md)。
