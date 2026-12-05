# Hopper实际输出写入、输入只读与descriptor恢复

保留原 PTX、Pre/Post 与同图22项 CandidateConstraints；入口 ld.param 采用固定参数直接读取，其余异步与内存定义保留。当前证明接口已迁移，完整回归进行中。

## 实际写入来源：不需要预期读值

SharedWriteBase/Entry/LoopProof覆盖原源路径的入口、TMA、有限poll、WGMMA及refill。输出前缀的内存写入只可能在shared空间。GlobalWriteSourceProof通过实际StoreTrace归纳，定位任意global写为最后四条源store之一，保留真实事件、解释器access、payload和指令时钟。实际输出基址由固定 C 参数确定，普通数据 Oracle 不影响该指针。

## 连接原始Pre后的缓冲区隔离

GlobalBufferLayoutProof对原五个全局缓冲区证明每个byte的地址不回绕及物理allocation，严格使用原priority layout。OutputStoreLayoutProof把实际128×4个输出坐标的四个byte全部定位在C的2048byte范围内。

InputReadonlyProof 由 ParameterPrefixValueProof 的直接参数等式得到实际 C 指针，推出任意实际写入位于 allocation2 或6，无需 EnabledMemoryLaws。因此A、B、MapA、MapB和ABI都没有写入，相关读取不被taint。输入无写入/无taint结论已独立于全局 guard；descriptor 和矩阵读值恢复仍需启用原有内存规律。

## 实际TMA descriptor恢复

TensorMapValueProof对真实descriptor-read事件，使用构造器的实际footprint与payload、原初始化的tensorMapFragment和同图source/value规律恢复map。TmaMapSourceProof定位实际TmaTransfer的descriptor事件到相同完整图。PrefillMapValueProof把这一结论接到原EntrySnapshot四次实际预填充调用，实际map为A、B、A、B。

MapRegisterFrameProof证明原map寄存器经过真实poll/WGMMA/refill/backedge不变。RefillMapValueProof处理实际迭代快照里的两次补充调用，显式保留入口map寄存器已知条件。MapControlLogProof / OriginalPreMapControlProof 将该不变式绑定到全部实际源循环项，无需 EnabledMemoryLaws；AllSourceMapValueProof 的 descriptor 内容恢复仍保留该条件。


## 验证与剩余义务

直接参数及原 Pre 到 wait phase 的连接已通过 stage1278；全部相关模块、保留测试与 witness helpers 已通过统一回归。原矩阵 Post 和逐 Pre 联合见证尚未完成。具体仍需全局 noMixed、实际 copy 完成 phase 与消费 tile 对应、shared RF/value/untaint、安全复用、全 T 累加及 Observer Post。
