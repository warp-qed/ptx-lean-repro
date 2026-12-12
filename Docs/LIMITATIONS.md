# 当前限制

当前 10 个独立 Kernel 及实际 MoE 顺序组合已在统一模型中闭环。模型的完整指令覆盖、一致性定义的完整规范对应及语义可靠性仍未认证。

1. 作者 81 个固定限定符形式及原始 PTX/Lean 未取得，不能声称逐项同一或源码复刻。
2. 统一准入只开放已表示的形式；CTA sync 已支持省略计数及显式计数，arrive/reduction barrier、受限 proxy、其余 packed/转换/矩阵/TMA 形式仍有明确拒绝。显式计数的完整收敛/退出对应尚待审核。
3. 异步访问粒度、完整 proxy 方向与同步、目标限制、机器相关 16 位运算及完整原生 ABI 尚待复核。native 参数和所给设备 buffer 的可选入口已连接原 I；TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、MoERouting、AmpereTiledMatmul、MoECombine、MoEExperts与FlashAttention已由实际host/设备字节推导各自原Pre；TwoThreadAdd另含generic设备入口。但不认证所有ABI、驱动generic地址与分配映射、其余Kernel的完整原生入口、驱动层字节级MoE全流程或任意位重解释。
4. TMA 采用符号描述符，原生 descriptor 位编码对应未完成；顺序组合支持已表示的固定参数及普通constant/global描述符源协议。实际 global-address 更新/发布/消费历史已在原输入下证明任意 Consistent/Complete 候选的新鲜度、完整功能输出，以及逐输入的同候选联合非空洞性；其他字段、模式及原生位编码仍待完成。
5. 顺序组合采用固定单设备、持久 global 布局；分配释放、并发 host 写入与多设备执行不在当前接口内。
6. 精确实数浮点、一般终止性、UB-freedom、编译器及硬件正确性按 [信任边界](TRUSTED_COMPUTING_BASE.md) 分别处理。

这些限制不能通过加强具体 Kernel 的 Pre、删除原约束、无条件确定 WGMMA 结果或把不支持形式当作 no-op 来消除。

MoE五块原生外部输入和三次host参数已连接论文实数抽象下的原共同历史全称/同候选证书，内部不重放设备初始化；该输入连接不认证IEEE逐步计算、驱动或物理输出位编码，见[NATIVE_PARAMETERS](NATIVE_PARAMETERS.md)。
