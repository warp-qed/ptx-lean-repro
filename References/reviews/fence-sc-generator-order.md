# Fence-SC生成边与严格偏序的表示

固定[PTX9.4§8.9.3–8.9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#fence-sc-order)要求运行时Fence-SC偏序比较morally-strong的SC fences，并由该顺序产生同步。当前SCStructure保存无环的生成边，基础因果关系在外层取传递闭包。

[SCOrderRules](../../Common/PTX/SCOrderRules.lean)明确给出fenceSCOrder=TC(sc)。已检查它无自环、可传递、端点是SC fence，并比较原结构要求比较的morally-strong fence对。进一步证明ordinary_base_iff_closed_fence_sc：在普通同步关系中先把SC生成边展开为这个完整偏序，与在原base causality的闭包中展开，得到同一个关系。

这解释当前表示中生成边与偏序的区别，避免把sc生成边本身误称为已经传递的关系。运行时Ordering、SCStructure及原CandidateConstraints没有改变。没有增加论文明确省略的Fence-SC兼容性公理，也没有把最终字节cause改为传递闭包。

本轮等价性针对普通base关系；它不是完整PTX内存模型、任意外部SC见证转换、所有异步扩展或硬件包含关系的认证。原有其他机制仍分别审查。Lean实际检查时间、源码范围与标准公理依赖见[针对性整合记录](../source-storage-targeted-integration-check.json)，不以新增定理数量衡量整体复现程度。
