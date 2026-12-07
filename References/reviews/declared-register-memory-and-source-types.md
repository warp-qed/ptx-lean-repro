# 声明寄存器访存、源码类型与整数一元入口

本轮在同一公共解释器上补齐声明寄存器宽于整数/raw访存分量时的传输，并加强整条entry的源码声明类型检查。实际通过阶段、时间、源码闭包见相邻检查记录。完整论文模型、全部PTX形式与作者源码身份仍未认证。

## 声明宽度和访存宽度各自保留

PTX9.4 §9.4.1 Tables27/28允许ld/st数据寄存器宽于指令数据类型。RegisterMemory包装现有Memory/VectorMemory求值器：load先按指令宽度执行原读取，再按有符号或其他整数/raw类型做符号/零扩展；store读取原进入状态的寄存器值，截取指令需要的低位，再执行原存储。内存事件的footprint和payload仍是原分量大小，不扩大为寄存器大小。

当前接入声明16/32/64位寄存器和不宽于它的整数/raw访存类型；向量逐分量保留各自声明宽度。原等宽源码仍生成原Opcode。当前声明宽度不表示GPU物理寄存器分配或PTX§9.6.1的机器相关16位运算提升。

标量参数数据仍直接解码host已传入的固定字节，整条标量参数load不消费Oracle；向量数据也直接读固定参数字节，但仍保留一次分量排列查询。普通global/shared数据读取的Oracle规则没有改变。

RegisterMemoryRules从成功求值提取原标量/向量事件与状态保持，连接Unified、Admission、RegisterAccess、RunEventRules及clock/PC通用证明。没有建立第二套内存公理，也没有添加临时架构寄存器。

## 源码声明类型不能只检查宽度

DeclaredRegClass从同一.reg源码声明保留ScalarType和原RegClass。原寄存器编号、重名拒绝和位宽查找不变。ModuleABI对完整entry，包括不可达指令，执行新增检查，然后继续原源码解码、限定符/版本/目标、ABI与统一程序准入。

- MemoryRegisterTypes按§9.4.1检查普通ld/st数据声明类型；浮点类型与整数类型不能仅因宽度相同而互换，raw寄存器的规范兼容性保留。
- ScalarRegisterTypes按§9.4 Table26检查所连接的标量运算；移位计数单独用u32，wide乘加的目的和加数用加倍宽度，setp/selp的谓词与数值部分分开检查。
- OperandRegisterTypes检查普通ld/st、atom、cvta的地址声明类型，以及原子操作的目的、参数和CAS替换值；sink仍交给原合法位置解码，立即数、地址relocation与特殊寄存器继续由实际解码器验证。
- 这些检查不声称完成矩阵/所有协议操作数的声明类型验证，也不提供IEEE位重解释。论文§5.1排除的浮点位操作仍是语义范围边界。

针对性检查同时保留合法配对：只改变.reg声明类型，原header、ABI和指令不变。它们区分新增规则的作用与原无效fixture导致的拒绝。其余已有源码检查均保留。

## 整数一元入口

把neg.s16/s32/s64、abs.s16/s32/s64和not.b16/b32/b64连接到原ScalarOpcode.integerUnary及既有integerUnary求值。浮点形式继续原实数入口；neg.u32等未支持形式显式拒绝。未添加替代求值或额外结果Oracle。

## 证据与未完成项

最终记录要求同一冻结源码上的全项目Lean检查、所有项目定理公理审计及当前源文件/生成AST/证书闭包检查通过后才发布。10个独立kernel的全称Post、逐原Pre一致完整执行见证与Pre可满足性，以及MoE实际顺序组合都要在这批公共定义下重新检查。

原22项CandidateConstraints、竞争/污染条件、Observer/Complete、现有异步语义与kernel的PTX/Pre/Post没有因本轮接入削弱。sink/b128/其余packed及转换形式、完整声明类型/ABI/target检查、跨launch tensormap特殊交接、全部定义对固定规范的语义复核仍有缺口；检查通过不等于这些已完成。
