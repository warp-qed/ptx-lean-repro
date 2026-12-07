# 同步与协议指令的源码寄存器类型

ProtocolRegisterTypes在整条entry的原ModuleABI检查链中检查寄存器声明族，补足只有位宽检查时会接受f32计数或f64地址的问题。原decoder继续检查限定符、目标、operand数量、位宽、立即数和实际协议，未支持形式继续显式拒绝。

CTA barrier资源、shuffle偏移/边界/member mask和mbarrier计数/phase parity/timeHint使用32位整数族；opaque状态与cache policy单独按64位bit-word兼容性处理。地址继续使用原32/64位整数或bit地址规则。cp.async的source extent区分谓词与数值计数；bulk byte count和TMA坐标与descriptor/barrier地址分别检查。tensormap acquire地址也接入同一规则。

这不是IEEE浮点位重解释或全部ABI/硬件认证。bit类型允许的同宽声明兼容性保留，不能将opaque状态按普通数值一概处理。原同步/异步执行、Oracle、22项CandidateConstraints和全部Kernel的PTX/Pre/Post均不改变。

Tests/Frontend/ProtocolRegisterTypes使用合法/非法成对完整entry，保持指令和其他声明不变，区分地址与计数的独立检查。没有新增异步Kernel、Observer证明或存在性见证。完整冻结源码和全部项目定理公理审计通过后才发布。

规范为[固定PTX9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)的§9.4类型兼容性及对应指令operand定义；实际检查阶段、时间和闭包见相邻记录。
