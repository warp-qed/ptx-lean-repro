# 在 hina 复现

唯一 Lean 执行位置：`/home/zixiang/GPU_Kernel_形式化验证/PTXLean_复现`。本机只同步源码与说明，不部署 Lean。工具链位于 `.toolchain/`，Python 位于 `.venv/`，缓存与运行记录位于 `.isolation/`。

```bash
bash scripts/check_all.sh --structure-only
bash scripts/check_all.sh --source-only
bash scripts/check_all.sh
```

第一条检查当前结构、依赖及文档链接；第二条还核对 parser 固定哈希与 PTX/AST 对应；第三条执行完整检查，包括现有源码适配器、生成源码 fixtures、全部模型/测试/Kernel 证明及全项目定理公理审计。前两条不证明 Lean 正确性。

完整证明检查的项目缓存为空，仅可使用固定外部库。日常针对性检查允许复用经过成功收据及完整传递源码哈希绑定的不可变 artifact，并必须说明范围。不可使用未经验证的项目缓存声称通过。

资源上限为所有项目任务合计 20 CPU、200 GiB；每模块 timeout 为 1800 秒。并行作业必须进入项目 user slice `ptx-lean.slice`，不得影响其他项目或修改全局环境。检查失败保留真实日志，不生成成功记录。

[validation.json](../validation.json) 是当前结果入口；[References](../References/README.md)说明可移植证据。构建成功不等于完整论文/硬件语义认证。

完整检查通过或失败后，generate_report.py 自动更新 validation.json；命令失败、缺少最终审计或出现不允许公理都不能生成通过记录。

## 公开构建入口

在同一 hina 隔离环境中：

```bash
bash scripts/run.sh lake build Common.PTX
bash scripts/run.sh lake build Common.Proof
bash scripts/run.sh lake build Tests
```

这些命令分别检查相应入口及其依赖，不能代替全项目 Audit。`Common.Proof` 导出常用共享引理，其他辅助模块由实际使用者显式导入。`Tests.lean` 汇总当前测试；`Audit.lean` 覆盖所有当前项目模块与定理。

模块索引及公共模型/共享证明导航由以下命令生成，结构检查以 `--check` 模式核对：

```bash
bash scripts/run.sh python -I scripts/generate_module_index.py
```

Git 禁用自动行尾转换，保留当前源码的真实字节；PTX 和 parser 保持其固定原始字节，不能让平台换行转换伪造源码差异。公开文件不保存阶段缓存；模块路径改变后，旧命名的编译产物不能用作当前证明证据。
