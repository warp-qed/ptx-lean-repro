# 当前模型实现与迁移状态

当前工作树仅采用直接 ld.param 入口。Common/PTX/ParameterInput.lean 表示每次 launch 的固定参数字节镜像；Memory.readLoadValue 对 .param 直接解码，loadNextQuery 保持查询编号。缺失或编码不合法的参数导致 fault，没有 Oracle 回退。实际参数读事件、地址、对齐、类型与空间检查保留。

普通内存读取和 collective 回答继续使用 Oracle；Consistent = KernelAdmitted ∧ ComponentConsistent，全部22项同图约束及全局 mixed-size guard 保留，没有新增参数绑定过滤器。

9个实际 Kernel 已通过新语义下原 Pre/Post 的全称正确性、逐 Pre 联合 Consistent∧Complete 见证及独立 Pre 可满足性。实际 MoE 三阶段 observe 交接组合另有证书，不重复计数。对应可移植源码哈希与定理入口见 References/*-direct-parameter-check.json。

Hopper 已有四个固定参数的任意 Oracle 读取证明，依赖控制与数据证明已重检通过；矩阵 Post 与逐 Pre 联合见证仍未完成。全项目导入、既有测试及穷尽公理审计已通过；部分证书通过不等于整棵源码已通过回归。

旧参数 Oracle、候选 ABI 绑定与两个基础 Kernel 的私有解释器已从活动源码删除；追溯由 Git 历史承担。已验证的异步、同步、MMA/ldmatrix/WGMMA定义与证明保留。完整 PTX/论文语义对应仍未认证。
