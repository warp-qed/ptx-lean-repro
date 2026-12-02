# bulk .read 等待后的 shared buffer 重用

本例发起 shared[0..15] → global[0..15] 的 16 字节 bulk copy，提交 bulk group 并执行 wait_group.read 0；随后通过 mov 将 0 放入寄存器，再将该寄存器的 8 字节覆盖到 shared[0..7]，最后退出。

证明直接检查实际 step/run、唯一 commit、实际组序号和 requiredGroup。结论同时包含：

- 源读事件 2 已在等待 5 处完成，纯目标写事件 3 尚未由该等待完成。
- 对每个被覆盖的 shared 字节，实际源读 2 经 bulk-group 完成的 async→generic 可见性规则，因果先于覆盖写 6。
- 对这些字节，源读与覆盖写不构成 raceAt，尽管两次访问分别为 16 字节和 8 字节。

mov 不生成内存事件，因此只增加动态指令号，保持内存/等待事件 ID。st 使用寄存器源，符合 PTX ISA §9.7.10.11；立即数 store 的 AST 形式在前端被拒绝。

图来自实际执行，但 rf/co 仍为占位关系；本项不声称联合 ComponentConsistent、完整 Observer 输出或硬件准入。真实 kernel 的 shared 源初始化、前置 generic→async 同步及完整 source/ABI/target 检查仍需单独建立。
