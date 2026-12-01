# 模型组件语义测试

AsyncCopy 检查事务完成、mbarrier phase/wait、pending reservation 和 proxy/scope 保留。通过 scripts/check.sh 在 hina 隔离环境中运行，每个 Lean 测试源文件及其全部项目 theorem 依赖都单独检查。

当前没有统一 Consistent 的端到端 litmus 通过声明；组件测试不能替代语义对应审核。
