# 普通 release/acquire 消息传递

这是统一公共模型的实际 PTX 语义回归，应用 Kernel 数量仍为10。线程0先将 `data` 写为42，再用 `st.release.gpu` 将 `flag` 写为1；线程1用 `ld.acquire.gpu` 读标志，随后普通读取数据。初始两字均为0。

```text
线程0                              线程1
data := 42                         f := load.acquire.gpu(flag)
store.release.gpu(flag, 1)          d := load(data)
```

全称结论是 `Consistent(e) ∧ Complete(e) ∧ f=1 → d=42`。任意 Oracle、有限步数与完整实际 Observer 域都被量化；证明从统一规则推导 noMixed、untaint、RF 和结果。初值、数据地址和线程数是本回归的固定测试输入。

## 文件与阅读顺序

| 文件 | 内容 |
| --- | --- |
| kernel.ptx、Source.lean | 真实11条 PTX 和固定解析器导出的完整 AST；源码摘要由统一源门禁核对。 |
| Kernel.lean | 两线程启动、固定8字节布局、程序、四个内存操作及逐条解码等式。 |
| MemorySteps.lean、TraceProof.lean | 实际 load/store 求值，以及任意 Oracle 下完成运行的状态与事件归约。 |
| GraphSourceProof.lean、LookupProof.lean | 保留任意实际 Observer 尾部的完整事件图；推导地址、操作和唯一写入。 |
| StructuralProof.lean | 两组实际字节读写、标志操作双方 GPU scope 与完整区间的 moral strength、写入无 race 和标志读取 untaint。 |
| OrderingProof.lean | `flag=1` 排除初值源，得出发布写→获取读的 RF/Observation，再得到真实 release/acquire SW 和 data 的完整 base 顺序。 |
| OutcomeProof.lean | 相同虚拟字节的 generic proxy 路径产生实际 cause；从原内存规则推导全部4个数据字节和全称寄存器结果。 |
| Candidate.lean、CandidateOrderingProof.lean、CandidateMemoryProof.lean | 一个真实完成候选、覆盖全部8字节的 Observer 域、具体前向关系及每个读字节的实际先前写入。 |
| Proof.lean | 原22项统一 Consistent 的联合非空洞性、完整 module/source-launch 解码与最终汇总定理。 |

建议先看 `kernel.ptx → Kernel.lean → Proof.lean`，再沿上述证明阶段查细节。公共候选构造位于 `Common/Proof/Witness/ForwardSingleWriterCandidateRules.lean`，其中没有固定线程、事件编号、布局或预期结果。

## 证明主线

1. 完成执行给出真实事件：data写2、flag写3、flag读6、data读7；Observer 仍保留用户提供的整个域。
2. 两个标志操作作用域互相覆盖且完整访问同一区间，因此标志读取不受 race 污染。其值为1时，ValueAgreement 排除值为0的初始源；唯一标志写给出 `rf(3,6)`。
3. 原 release/acquire 模式得到 `sw(3,6)`，与两端真实 `po(2,3)`、`po(6,7)` 合成 `base(2,7)`。逐字节核对相同虚拟地址与 generic proxy，得到 `cause_b(2,7)`；没有将 cause 做传递闭包。
4. 原 CausalityWriteBeforeRead 排除早于data写的初值，唯一写入与 ValueAgreement 得到四个字节均来自42，解码得到 `d=42`。
5. 单独构造一个 `f=1,d=42` 的实际候选，证明全部22项约束和 Complete 同时成立，避免仅因不存在合法执行而成立。

正面见证中的 Oracle 和最终字节仅是待验证的候选输入，合法性经过同一公共规则证明；它们不进入全称结论的前提。绝对地址0/4用于模型回归，本目录不声称提供原生可运行设备入口、硬件包含关系或完整论文语义认证。
