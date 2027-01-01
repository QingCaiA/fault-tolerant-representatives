# 独立复核 · Independent checks

本目录来自 0.4 审稿复核程序。默认运行源码根目录的 verify.py 会在各卷程序之外再执行本目录。只运行本目录时，在根目录使用

~~~powershell
python -B -X utf8 verify.py --review-only
if ($LASTEXITCODE -ne 0) {throw '复核失败'}
~~~

[随书记录](../logs/Review.txt)与[预算报告](../logs/Alphabet.txt)可对照。未显式要求 --save 时不改写已保存的记录。

| 程序 | 核验对象 | 可复核的数量 |
|---|---|---|
| independent.py | 原号集合图与占名类图，公开周期一至六及自由日序 | 30,720 个输入组合，归并成 7,860 个不同的问题，另作 128 次删行比较 |
| finite.py | 五行与九行的键划分与闭游走 | 九行原支撑有 231 个顶点、296 条边、零自环。改留 8 时有 293 条边 |
| pentagon.py | 五组的强迫与原值 | 10、11、13 类 |
| counter.py | 双标记递推及 H 备用记录出现 | 三组大小，60、140、84 个相位 |
| star.py | 另写星形运算核对三列及右词 F 的序号 | 地址长一至三的 273 个非空子集 |
| witness.py | 同步和独立定权的边界、孤立行扰动、T1、T2 | T1 对六种故障串取最坏，T2 核给定方案最大可达圈均值 |
| volumes12.py | 梯图、压力二、十三槽和锚槽 | 144 个梯图匹配，175 个容量组，两图各 180 行 |
| localaudit.py | 第 17 节按直积方向重建局部秩 | 模 1009 验两组普通核与增广满列秩 |
| boundsaudit.py | 带颜色的有理数边际 | 12 类区间的 24 个端点 |
| treecheck.py 与 incidence.py | 去叶生成、轨道大小、带符号顶点质量的盒约束 | 6,919 类、68,812,800 棵带标号树，零幸存 |
| readers.py | 与书中实现直接对照 | 41,778 次短词读取，三列分别查 F，大例副本号和实际右站字母数 |

前十项不导入书中求解器或读器。最后一项把随书实现当作被测对象。0.4 审稿包中的不交首行变体已纳入正式的 [卷三策略测试](../III/strategy.py)，不在这里重复执行后计成第二条独立证据。核验覆盖有限数据和特定化简步骤。T2 上界按显示策略核算，所有策略的下界依赖纸笔证明。

The first ten checks run without importing the supplied solver or reader. The last compares independently enumerated residual words against the shipped reader and tests actual transmitted symbols. The disjoint first-day construction from the review is now part of the primary strategy test for Volume III. It is not counted twice. Threshold tests on every prefix do not by themselves prove a lower bound on the limsup of path averages. See the written forcing argument in T2.

For the four-order family the sweep uses four occupancy patterns, eight binary partitions at each station, four pairs of private-state and archive budgets, two fast budgets and fifteen nonempty supports. It compares the time layer only. Some supports fail the static requirements. The two graph computations share the admissible archive partitions and the walk routine. A separate orbit count and constrained linear optimization check the tree exclusion in III.17. The reduction to trees, the upper construction and the proof for unrestricted parameters remain mathematical arguments.
