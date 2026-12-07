# 当前 Goal 与执行顺序

应用 goal 状态为 active。完整目标是独立实现论文 Formalizing PTX in Lean to Prove GPU Kernel Correctness v1 的全部建模范围，并满足 REQUIREMENTS.md；不以当前 Kernel 证书集合代替完整模型完成。

## 当前阶段：公共语义对应

文件整理、当前实现说明及源码同步已完成，继续推进公共内存/proxy 和必要指令/ABI 对应。当前10个 Kernel 的原 Pre 下全称正确性、逐 Pre 联合非空洞性及 Pre 可满足性，以及实际 MoE 组合，必须保持。

当前已验证 SC 生成边在实际集成 base-causality 中的闭包表示等价性，并有 StoreBuffering 字节图层符合性检查。后者仍不是统一 step 到完整 Consistent/Complete 的证书。

## 接下来的工作

1. 将基础弱内存关系级验证接入实际统一执行，继续核对公理适用条件及 proxy 路径。
2. 补齐论文实际需要的指令形式、限定符和目标条件，明确其余支持边界。
3. 推进原生 ABI/描述符及可变 tensor-map 跨启动缓存历史的实际缺口。
4. 公共引理按具体证明需求补充；证明自动化与成本测量在公共模型可靠后推进。

完整模型、完整规范对应和作者源码范围对应仍未完成。检查范围与未完成项以 STATUS.md、NEXT_PHASE.md 和 validation.json 为准。

每120分钟汇报实际进度；Lean仅在hina的隔离项目运行，合计最多20CPU、200GiB，每模块1800秒。相关修改合批，默认针对性检查，重要整合时再扩大范围。
