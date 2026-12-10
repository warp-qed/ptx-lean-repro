# 项目目标与后续路线

最终目标是 [REQUIREMENTS](REQUIREMENTS.md) 所要求的独立、通用、可复用且语义可靠的完整论文 PTX 模型。10 个独立 Kernel 和实际 MoE 三阶段组合是当前应用基础，不能代替完整模型验收。项目状态以本公开仓库的源码及验证记录为准。

## 当前基础

当前支持范围使用同一个解释器、字节事件图、22 项 CandidateConstraints、Consistent、Complete 和 Observer。固定入口参数直接读取，普通数据与集体答案使用 Oracle 和公共协议约束。已验集合中的 Kernel 保留原始 Pre/Post，并分别提供全称正确性、同候选的逐 Pre 联合非空洞性及 Pre 可满足性。

公共模型、使用侧共享推导和具体 Kernel 已按实际依赖分层；导航、导入边界和证据绑定由检查脚本核对。当前源码的通过范围以 [validation.json](../validation.json) 为准。目录整理及构建通过不提高语义认证等级。

## 实施顺序与验收条件

1. **共同历史的初始化和分配生命周期。** 每个历史事件已保留所属启动的地址映射；分配生命周期、出生初始化及公共图组件见 SEQUENTIAL_INITIALIZATION。源准入已明确所有者、私有/持久生命周期、持久地址身份和真实 Observer 交接；实际 MoE 的九缓冲区 arena、各启动参数区及真实交接已推出全部源准入和统一流 Admitted；真实 allocator / relocation 的原生来源仍待建立。初始化遵循 ISA 的假想 W0，不用普通 store 代替；不能通过加强原 Kernel Pre 掩盖缺口。
2. **共同历史的完整一致性。** 统一 single/stream 输入域、API/逻辑输出 cut 的 base/cause、源准入及同一22项接口已接入；下一步为具体多启动历史构造共同 rf/co/sc/匹配，实际 MoEPipeline 已完成源准入、终端 Observer 表示桥及整个共享图的原 noMixedSizeRace 推导，只读输入 W0、实际写入区域及未来/陈旧 Observer 读源排除也已完成，接下来完成路由/专家生产区的读值、写者唯一性/taint 与共同见证的全部22项、Complete、原 Pre 下输出和逐 Pre 非空洞性，完成这一闭环，保留其配置、PTX 和原规约。现有单启动与阶段契约证书不能代替这个见证；保留原 mixed-size/taint 保护。可变 global tensor-map 在完成协议前继续明确拒绝。
3. **论文必要机制的独立语义审核。** 继续 cause、race/taint、范围受限发布、访问分解、指令形式、限定符和目标条件的核对。现有局部等价、16位规范化、WGMMA 坐标/相位证明不代替完整机器行为包含关系、producer 布局或真实精度认证。
4. **原生入口和描述符。** TwoThreadAdd 已有从实际参数/设备字节推导原 Pre 的闭环；其他 Kernel、relocation、窗口元数据、constant-bank、任意位重解释、原生 tensor-map 编码及设备更新仍需接入。
5. **模型可靠后推进证明自动化和成本基准。** 共享引理按实际依赖补充。保留全部异步实现、证明和测试；只因核心错误、必要协议或实际阶段依赖扩充。

每一步都要给出真实源码、量化范围、相关检查和明确剩余义务。不能以新增定理或文件数量替代接入程度和端到端验证。

## 检查与发布边界

已发布证据来自项目隔离环境；维护验证的资源上限为合计20 CPU、200 GiB，每模块1800秒。通常检查受影响依赖；模块身份或公共语义大范围变更时，重新检查完整闭包。产物复用必须有成功记录和完全相同的传递源码。

完整模型、完整 PTX/硬件行为包含关系及作者源码身份仍未认证。实际缺口见 [STATUS](STATUS.md)，逐项验收见 [requirements-audit.json](../References/requirements-audit.json)。公开访问入口为 warp-qed/ptx-lean-repro；发布操作见维护说明，开发检查点不进入当前公开文件树。
