# Elementwise

[kernel.ptx](kernel.ptx) 的 18 条指令计算 \(Y_i=\alpha X_i+\beta\)。线程索引为 blockIdx.x * blockDim.x + threadIdx.x；越界线程走原退出分支。输入、输出按 f32 符号字节存储，算术遵循公共模型的实数抽象。

## 固定启动参数

五条实际 ld.param 读取 X/Y 两个 64 位指针、32 位 N、f32 alpha/beta，偏移为 0、8、16、20、24，共 28 字节。

alpha/beta 保持任意实数。原 Pre 已规定初始参数区的这些字节，因此 [Kernel.lean](Kernel.lean) 用本次初始内存中 allocation 2 的 28 字节构造固定启动映像。该映像在执行开始前固定；后续读写事件不会修改它。参数解码不查询或消耗 Oracle，缺失/非法字节报错。每条读取的事件、PC 和指令时钟保留。唯一普通输入读取使用每个线程的查询 0。

Pre/Post 原样保留：覆盖和索引不溢出、对齐/不溢出/不重叠，以及参数和 X 的字节约束；Post 要求 Y 的每个字节是上述仿射变换结果。

## 证明过程

1. [SourceProof.lean](SourceProof.lean) 检查 PTX、参数布局、统一准入及任意 alpha/beta 下的 Pre 可满足性。
2. [DirectParameterProof.lean](DirectParameterProof.lean) 从实际解释器的成功参数读取推出固定映像来源及逐字节关系。argumentSource/parameterValueSource 是实际字节解码等式，不是 Oracle 答案或新的一致性条件。
3. [LaunchArgumentsProof.lean](LaunchArgumentsProof.lean) 从原 Pre 的参数字节构造全部五个参数的实际解码证明，包括任意 alpha/beta 和零值。它复用公共整数/实数参数编解码证明。
4. [Proof.lean](Proof.lean) 从任意完成执行提取完整实际轨迹，覆盖越界退出及正常读入、FMA、写回路径。
5. [CorrectnessProof.lean](CorrectnessProof.lean) 由固定映像确定参数，再用同一图上的公共内存规则确定 X 的读取值和 Y 的最终 Observer 字节，得到 universal_correctness。
6. [NonvacuityProof.lean](NonvacuityProof.lean) 对每个原 Pre 构造真实执行。Oracle 只提供普通 X 读取；参数由固定字节读取。再证明同一图上的全部 22 项组件和完成性，得到 joint_nonvacuity。

[Certificate.lean](Certificate.lean) 同时检查上述全称正确性、逐 Pre 联合非空洞性及独立 Pre 可满足性。公理依赖仅为 propext、Classical.choice、Quot.sound。源码哈希及检查范围见 [验证记录](../../References/elementwise-direct-parameter-check.json)；完整论文模型与 ISA 语义对应仍由项目总状态另行记录。

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_launch_of_admitted` 使用公共 `KernelAdmitted` 已有的几何条件；该相等证明不额外提供本 Kernel 的正确性结论。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
