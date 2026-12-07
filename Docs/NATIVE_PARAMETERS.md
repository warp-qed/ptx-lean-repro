# 原生参数字节到统一启动入口

[NativeParameters](../Frontend/NativeParameters.lean)增加可选 host 字节缓冲区入口。它由同一 PTX 源码与实际参数符号 relocation 解出 ABI 布局，构造现有不可变 EntryParameterImage，再调用原 decodeSourceLaunch；没有新增解释器、Oracle 回调、一致性谓词或输出假设。

## 输入转换

- 布局必须通过既有 validFor，包含声明顺序、对齐、范围及不重叠条件。不存在“驱动必须采用 canonical layout”的假设。
- 参数区实际所需字节必须来自所给 buffer；短缓冲区明确报错，不能补0。缓冲区中参数区以内的 padding 保留原始字节。
- 整数、指针及未标注浮点字段的 raw 字节保留实际位模式；指针的状态空间、作用域归属及对齐继续由原源码启动接口检查。
- 按类型声明的有限 f16/bf16/f32/f64 输入，由 [NativeFloatInput](../Common/PTX/NativeFloatInput.lean)直接提取 sign/exponent/fraction，计算精确有理值，再用既有 realBytes 进入论文的实数抽象。包含非正规数；两种零符号都映射实数0。这里不实现浮点舍入算术。
- NaN、无穷大及未选择原生主机编码的 TF32 明确拒绝。raw 字节数组内的浮点字段须提供下面的显式 ABI 字段说明；任意整数/浮点位重解释及原生 tensor-map 位编码仍未接入，不能把未标注 raw 数据猜成实数或描述符。

nativeFloatParameterWrites_of_slice 绑定实际 buffer 切片、little-endian 组装及有限值解码结果；nativeParameterBytes_of_empty_writes 说明无浮点补丁时实际输入字节按原样保留。decodeNativeParameterSourceLaunch_sound 证明成功的新入口必须通过既有源启动接口的全部检查，不会绕过准入。

[代表检查](../Tests/Frontend/NativeParameters.lean)包括两个宽度的负数、最小非正规值、half/bfloat 正常值、负零、非有限拒绝、整数保留、短 buffer 拒绝及真实 f32 字节到既有实数片段的转换。它们不是完整 IEEE 或所有 ABI 的认证。

## raw 结构体中的有限浮点字段

PTX 的 .param .align 4 .b8 args[8] 只保留字节数组声明，无法据此推断 host 结构体中哪些字节原来是浮点数。当前同一 nativeParameterBytes、nativeEntryParameterImage 和 decodeNativeParameterSourceLaunch 接口接受可选 NativeParameterFloatField 列表；省略时字段列表为空，原入口行为保持。

例如，host ABI 中一个8字节结构体包含偏移0的 uint32 和偏移4的 float，可传入字段说明 ⟨"args",4,.f32,1⟩。说明只包含原参数名、参数内字节偏移、格式和元素数量，没有数据值、Oracle 或结果回调。字段值仍从实际 buffer 中对应的 little-endian 字节解码成精确有理数，再生成原 realBytes 片段。

字段必须位于同名、无指针属性的原始 .b8 数组声明内部，元素数量须为正；越界、未知参数、试图覆盖普通标量/指针声明、重复或相互重叠的补丁均明确拒绝。未覆盖的 header、整数与 padding 字节保持原位模式。非有限值及 TF32 沿用有限输入解码器的拒绝路径。实际 PTX 读取的地址、对齐、输入来源及类型检查继续由原解释器负责，不因字段标注而放宽。

nativeParameterFieldWrites_sound 保留实际声明查找和字段范围检查；nativeParameterBytes_of_patch_groups 描述所有已检查补丁如何作用于实际输入字节。现有源启动 sound/of_checks 证明已经对任意字段列表量化，仍绑定同一个 decodeSourceLaunch。[结构体检查](../Tests/Frontend/NativeParameterFields.lean)证明实际含1.5的 binary32 buffer 保留整数 header、构造既有 EntryParameterImage，并由既有固定参数读取器得到该值；同时检查越界、未知参数、整数声明和重叠字段被拒绝。

字段说明是调用方提供的 host ABI 类型/布局信息，其正确性仍属于外部 ABI 对应义务。这里没有自动推断 C/C++ 结构体布局，也没有建立任意整数/浮点混合位视图或 float 算术结果重新编码为原生字节的语义，不能据此宣称完整原生 ABI 认证。

## TwoThreadAdd 接入

[NativeInputProof](../Kernels/TwoThreadAdd/NativeInputProof.lean)将三个实际64位指针的24个 little-endian host 字节接到原 PTX 的启动。证明新入口得到原 kernel，并原样复用原 Pre 下全称正确性、同一候选 Consistent/Complete 非空洞性和独立 Pre 可满足性。检查状态以 [validation.json](../validation.json) 为准，pending 为 true 时不能把目标当作通过。

该 Kernel 的[独立编译器参考](../Kernels/TwoThreadAdd/NativeABI/README.md)使用当前相同 kernel.ptx、已存在的 CUDA13.2 V13.2.78 ptxas 和 sm_80。ELF 元数据实际给出三个8字节参数、偏移0/8/16及总长24，与源 relocation 布局一致。没有 GPU 执行；本次二进制的 constant-bank base0x160 与参数区偏移是不同概念。它不证明所有编译器、驱动或规范 CUDA13.4.2 的 ABI。

## 未完成

initial 仍是模型的初始字节图；本接口不自动转换整个设备内存或覆盖初始图。使用具体 Kernel 的证明时仍需满足其原有 Pre，包括参数初始字节与固定输入映像的对应。TwoThreadAdd 的 native 证明保持原 Pre，并不增加正确 Oracle 或参数值假设。


原生缓冲区适配不等于完整 ABI/编译器对应。驱动提供的实际 relocation、generic 指针窗口、constant-bank 及多模块生命周期仍需对应；结构体 raw buffer 的有限浮点字段已有显式类型/布局入口；调用方字段说明与真实 host ABI 的对应、任意位重解释仍需验证。原生 tensor-map 编码、设备更新及跨启动缓存历史仍是独立未完成项。既有10个 Kernel 的逻辑输入映像和原规约没有被该可选入口替换或加强。

有限 binary32/64 输入格式参考固定 [CUDA13.4.2 Floating Point §2.1](https://docs.nvidia.com/cuda/archive/13.4.2/floating-point/index.html#formats)；half/bfloat 格式以固定 [PTX ISA9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html) 为准。该格式说明与有限输入实现不能替代整套 IEEE/硬件行为包含证明。
