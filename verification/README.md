# 可复核性

本目录提供此次实际使用的工具版本、原始结果和复算命令。完整项目从空的项目构建目录开始，复用了版本锁定的 Mathlib 及其依赖缓存。单文件在另一目录直接导入 Mathlib 编译，没有使用本项目分模块的编译结果。

- [版本与校验和](versions.txt) 列出工具版本、Mathlib 提交、导出文件和检查器的 SHA-256。
- [构建日志](buildC.log) 中的总任务数包含库依赖。自行编写的证明在 41 个模块内，另有一个导入入口。
- [公理审查](auditC.log)、[通常记号的复核](statement.log)、[单文件编译](single.log) 与 [Lean 默认内核重放](replay_single.log) 分别保存。
- [Nanoda](nanodaC.log) 按 [nanoda.json](nanoda.json) 只允许三个标准公理，报告 76,817 条声明通过。日志中的下划线是关闭打印证明体后的显示方式。检查器接收了实际证明项。
- [con-ron](con-ron.log) 和 [con-leche](con-leche.log) 均运行于 `--verified` 模式，各接受 74,200 条声明。检查器使用不同计数单位。这三次外部核验都使用同一份联合导出，包含两条主定理、临界反例和传递依赖。它们复核的是同一证明。

## 使用 Lean 4.37.1 的 Linux 工具复现

先运行项目根目录说明中的构建命令，随后在同一目录执行以下命令。部分发行平台不包含全部外部检查器。导出文件约 592 MB，未纳入源码压缩包。命令按 Bash 写，避免其他终端对重定向文件自动转换编码。

```sh
lake env leanexport Ruzsa -- Ruzsa.primary_pseudo_polynomial Ruzsa.ruzsa_conjecture Ruzsa.ruzsa_sharpness > targets.ndjson
lake env nanoda_bin verification/nanoda.json
lake env con-ron --verified --jobs=4 --progress=30s targets.ndjson
lake env con-leche --verified --jobs=4 --progress=30s targets.ndjson
```

单文件可用下面的独立目录重放。最后一条使用 Lean 自身内核，与外部检查器分开。

```sh
lake env lean -DwarningAsError=true -o RuzsaStandalone.olean RuzsaStandalone.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v RuzsaStandalone'
```

另外尝试过的 `lean4lean` 直接读取编译对象时遇到格式版本不匹配，未计入成功项目。这里列出的三个外部检查器使用导出格式，无需读取该编译对象。此前一次 Nanoda 运行遇到输出文件配置问题，最终运行已改用标准输出并确认零错误。

同一份导出还经过 [Lean 自身的默认内核](from-export.log) 从导出格式重验，返回成功。可在生成导出后运行 `lake env leanchecker --from-export targets.ndjson`。
