# 通用地址转换与顺序入口参数交接

本轮继续使用同一公共解释器和Consistent。实际检查阶段、时间与源码闭包见相邻检查记录。原22项CandidateConstraints、内存竞争/污染条件与已有异步语义保留；完整论文/ISA语义审核及作者源码身份仍未完成。

## 地址转换的规范与实际实现

基准为[固定PTX9.4 §9.7.10.23](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cvta)及§6.4.1.1。AddressConversion使用launch实际AddressModel窗口，连接global、const、local、当前CTA shared与generic的双向转换，以及generic到entry-parameter的转换。原有param到generic入口继续复用其实际parameterToGeneric实现；不是另一种参数读取模式。

转换先检查所属空间/owner，按窗口base和offset计算，并检查结果重新解析到同一对象；多个不同generic表示被明确列为未支持的地址布局。没有将所有空间简单视为相同整数。结果必须放得下指令声明的u32/u64宽度，不通过截断掩盖溢出。cluster shared转换仍拒绝，未当成当前CTA shared。

evalAddressConversion只更新一个寄存器与PC/指令时钟，不产生内存访问或Oracle查询。AddressConversionRules保留实际转换来源和控制/事件状态保持；Unified、Admission、RegisterAccess、RunEventRules及通用clock/PC证明均接入。generic到space的手工Opcode也必须使用寄存器源，不能绕过实际源码位置检查。

Frontend/AddressConversion保留方向、空间、宽度和支持的storage-symbol加有符号32位偏移。ModuleABI区分真实entry参数符号和extern shared符号；当前尚未支持的const/global/local模块storage声明不会被猜成已声明对象。寄存器源仍可指向这些空间。既有param-to-generic原源码继续得到原Opcode。

源码版本检查不再把所有cvta都当成PTX7.7的参数形式；参数形式仍检查7.7及param::entry的8.3门槛。整个已连接源码接口仍从PTX6.0/sm70起；没有因此声称支持更早完整PTX版本。

## 顺序交接中确认并修复的问题

公共SequentialStage原先只按“该物理字节能否由global地址解析到”决定是否继承上一kernel的observe。入口参数可以有generic/global别名，因此一个本应由新启动私有初始映像提供的参数字节也可能被上一输出覆盖。单独的Lean诊断确认了这条路径；它不表示现有独立kernel的正确性证书失效。

修正后的输入规则依次判断：

1. 若该物理字节属于本次launch的kernelParam布局，保留stage.privateInitial中的本次启动参数初值。
2. 否则，若是持久global字节，继承前一stage的实际observe。
3. 其余私有空间使用本stage.privateInitial。

因此global可访问不再意味着必须从上一kernel继承。input_parameter覆盖有global别名的参数；input_global/global_handoff明确要求目标字节不是本次参数存储；input_private保留原私有空间规则。没有给普通数据读取添加正确Oracle，也没有给Consistent添加额外约束。

实际MoE三阶段的参数都由原布局映射到私有allocation3，arena缓冲区分配号与3不同。新增布局事实从这些原定义直接证明，然后接回原routing/experts/combine契约；原Kernel的PTX、Pre/Post和完整数学规格均未增强。证明工具所需的布局条件不是新增的Kernel输入假设。

该地址转换/参数交接检查时尚未取消SequentialStage对TMA的静态拒绝；后续固定入口描述符扩展见[协议复核](sequential-entry-tensormap-protocol.md)。新启动参数初始化与tensormap跨launch缓存可见性是两项不同义务；前者修正不能证明后者。尤其不能由generic API同步推出自动刷新global tensor-map descriptor。

## 检查与边界

执行/源码检查覆盖窗口base、双向转换、local/const与global/parameter命名空间、CTA ownership、错误空间、明确拒绝路径，以及整条module的版本和符号种类。顺序参数检查使用实际global参数别名窗口，区分新host参数与上一global输出，并验证普通持久global字节仍继承上一值。

最终发布要求完整冻结源码的Lean检查、全项目定理公理审计、10个独立kernel证书和实际MoE组合重验，以及当前pin/AST/证书源码闭包检查通过。允许公理仍只为propext、Classical.choice、Quot.sound。局部检查通过不代替最终全项目检查；所有时间和哈希由终端实际收据填写。

剩余工作包括完整指令/源码类型/目标/ABI覆盖、机器相关16位运算语义复核、general tensor-map顺序边界与全部定义的规范对应。当前没有完整作者artifact，不把独立源码当作作者源码。
