# 标量实数格式转换与矩阵声明类型

本轮在原统一模型上连接f16/f32/f64标量浮点格式转换，并补充矩阵源码操作数和alternate-format寄存器声明检查。完整论文/ISA模型、作者源码身份、IEEE数值精度和硬件包含关系仍未认证；终端检查时间和源码闭包见相邻记录。

## 规范与范围

使用[固定PTX9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)的§9.7.10.24及§9.4 Table26。普通精度损失转换必须带浮点舍入；无精度损失的扩展或同格式plain转换不接受浮点舍入修饰符。积分舍入rni/rzi/rmi/rpi是另一类操作，不能悄悄当成保持值不变。

RealConversionInstruction保留sourceFormat、destinationFormat、rounding、实际源和目的寄存器。当前表示f16/f32/f64：窄化要求rn/rz/rm/rp之一；扩展/plain同格式转换要求无该修饰符。BF16/TF32、整数与浮点互转、积分舍入、packed、FTZ/sat以及较宽声明寄存器转换仍显式拒绝。

源格式读取沿用MachineState.real，随后把同一个精确实数置于目的格式标签。这采用论文§3.2的数值抽象，不是IEEE编码转换，也不证明格式舍入误差、NaN/Inf或溢出行为。半精度浮点格式转换与PTX§9.6.1的机器相关16位整数运算是不同问题；本轮没有声称实现后者。

## 统一执行接入

evalRealConversion不读取内存、不产生额外事件、不查询Oracle。实际成功求值的来源和状态保持证明连接统一Opcode、Admission、RegisterAccess、RunEventRules及通用clock/PC规则。ScalarOpcode.integerConvert及其实际求值器保留。

Frontend/RealConversion按源格式解析寄存器或已支持的精确十六进制浮点字面值，保留/检查限定符；涉及所表示浮点格式的cvt不能回退到整数转换并丢弃修饰符。整条module的声明类型检查同样覆盖带舍入修饰符的cvt。当前f16输入使用寄存器；f32/f64字面值按其自己的编码解析。

原普通数据Oracle、直接host参数数据、全部22项CandidateConstraints、原有异步协议以及Observer/Complete都没有因此修改。没有新增正确Oracle、race-free或untainted输入前提。

## 矩阵源码类型

CollectiveRegisterTypes检查当前MMA/WGMMA的f32目的/累加器，防止同宽u32/s32声明被误认为f32。Packed输入用b32、descriptor用b64的兼容规则分别保留，不把描述符的bit类型当成普通地址u64，也不把packed片段当成标量f32。

ldmatrix的目的片段按b32检查，地址寄存器按原整数/bit地址规则检查。实际矩阵decoder继续检查形状、格式、布局、tuple数量、限定符、目标架构与scale；新增类型validator不会替代这些检查。

PTX§5.2.3要求alternate-format数据使用fundamental bit类型声明。因此整条entry拒绝.reg.bf16，而.b16寄存器继续支持原BF16数据解释；TF32类型亦不作为fundamental寄存器声明接入。这不削弱既有BF16矩阵语义，也不把所有同宽bit兼容组合拒绝。

## 证据

执行检查从实际寄存器中的任意f16实数值推出统一cvt得到同值f32标签，而非只检查某个常量。源码检查同时保留合法与非法配对，包括宽化/窄化限定符、实际源字面值、类型错误、未支持修饰符、原整数转换以及矩阵f32/b32/u32声明区别。

最终发布要求完整冻结源码、全部项目定理公理审计、10个独立kernel的原Pre下全称Post/逐Pre联合非空洞性/Pre可满足性和实际MoE顺序组合重验，以及当前pin/AST/证书源码闭包通过。原PTX/Pre/Post不变。通过范围以实际收据记录，不能把本局部范围当成完整81形式对应或完整ISA支持。
