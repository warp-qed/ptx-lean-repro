# 源码存储声明、启动检查与模块数据初始化

本批补齐的是源码到公共启动对象之间的存储语义。公共 step、普通数据 Oracle、22 项 CandidateConstraints 和已通过的异步规则保持原定义。完整论文范围、作者源码身份和原生 ABI/硬件对应仍未认证。

## 声明保留什么

[Storage](../../Frontend/Storage.lean) 为每个对象保留名称、地址空间、对齐、完整字节范围，以及可选的模块初始化数据。

| 声明 | 所有者与范围 | 模块初始化 |
| --- | --- | --- |
| 固定 shared | 每个实际 CTA 的声明范围 | 不添加值 |
| 固定 local | 每个实际线程的声明范围 | 不添加值 |
| 定义的 global/const | 当前设备的声明范围 | 默认零值或显式初始化数据 |
| 外部对象 | 使用提供的链接地址；无大小声明时只保留未知范围 | 不添加值 |

支持标量、合法 v2/v4 存储对象、固定多维数组和初始化时首维大小推断。向量默认对齐采用整体大小，数组范围采用各维乘积。模块作用域 local、shared/local 显式初始化、非法或尚未接入的声明形式均明确拒绝。

## 启动时检查什么

[RuntimeStorage](../../Frontend/RuntimeStorage.lean) 检查已提供地址的固定对象是否满足声明对齐、实际状态空间地址宽度和完整分配范围。shared/local 使用实际启动的 CTA/线程所有者；为一个代表线程分配 local 存储不足以通过整个启动检查。

[ModuleABI](../../Frontend/ModuleABI.lean) 检查命名地址的声明空间。global、const、shared、local 和入口参数不会仅因数值地址相同就互相替代。需要 generic 地址的用法仍通过实际 cvta 规则转换。

启动层不会为未给出地址的声明凭空分配对象；被指令引用而缺少地址的符号会在源码解码时拒绝。显式模块装载则要求每个定义了初始化数据的对象都有地址，即使该名字未出现在指令中；否则明确报错。未知范围的外部对象继续由公共执行器逐次检查实际访问范围。这些检查以提供的布局为依据，不等于证明了原生链接器或物理布局的正确性。

## 模块加载与 Kernel 启动分开

[ModuleInitialization](../../Frontend/ModuleInitialization.lean) 提供两层接口：

1. decodeSourceModuleStorage 从完整受检源码取得头部和存储声明。
2. decodeSourceModuleInitialMemory 为一次显式模块数据装载操作构造 InitialMemory。

模块装载检查实际地址、字节分配和重复物理目标，再把声明的初始值写入相应物理字节。普通 decodeSourceLaunch 接收运行时当前的 InitialMemory，保留这个映射，不重做模块初始化。因此前一个 Kernel 修改的 global 值能够进入后一个启动。

该接口表达模块装载操作；它没有建立原生动态链接器、跨多个模块实例的生命周期或并发 host 修改模型。调用方仍须正确安排装载与启动操作。

## 初始化数据怎么解释

[StorageInitializers](../../Frontend/StorageInitializers.lean) 按声明形状解析初始化列表，以稀疏字节记录显式内容，其余字节使用默认零值。多维数组逐维补零，例如第二行只给出一个元素时，不会把下一行的值移入该行空缺。

整数和位数据使用已表示范围内的整数常量。有限 f32/f64 十六进制常量复用现有 [RealLiteral](../../Frontend/RealLiteral.lean)，先取得精确有理数，再生成与公共模型相同的实数片段。这属于论文的精确实数抽象，没有新增运行时整数/浮点位转换假设。非有限值仍不属于该抽象。

当前尚未接入十进制浮点常量的舍入、符号/函数地址初始化、generic()/mask() 初始化表达式、完整常量表达式和完整链接/词法作用域。外部变量不能带初始化；显式 f16 初始化也按 PTX 声明规则拒绝。不能把本批描述为完整前端或完整 PTX 覆盖。

## 验证范围

[存储声明检查](../../Tests/Frontend/Storage.lean)、[启动布局检查](../../Tests/Frontend/RuntimeStorage.lean)及[模块初始化检查](../../Tests/Frontend/ModuleInitialization.lean)覆盖：完整对象范围、实际 local 所有者、向量与数组范围、默认零值、外部数据保留、整数小端数据、逐行补零、首维推断、有限浮点实数片段、命名空间检查，以及启动后不重置 global 数据。

实际通过时间和构建范围以[针对性整合记录](../source-storage-targeted-integration-check.json)为准。针对性通过不等于全项目验证通过。Kernel 源码构造、全称 Post、逐原 Pre 的一致完整见证和 Pre 可满足性也分别记录，不混合计数。

规范依据为固定 [PTX ISA 9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)，主要对应 §5.1.4–5.1.7、§5.4.1–5.4.5、§6.4.1 和 §9.7.10.23。模块数据生成的 InitialMemory 由现有公共初始化事件机制使用；本批没有修改内存公理。
