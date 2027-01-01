# 《资源分配与匹配》0.4.2　研究增补与适用范围

**2027 年 1 月 2 日，依据研究稿与公开预印本。** 先按是否沿用同一输入、观察权限、预算和目标筛选。正文命题有本版重写的证明，研究短评仅报告相应原稿的结果。本次没有重演所有研究稿的计算或外部归约。

## 已写入正文的两项

**卷二 §13，命题 13.1。** S1《供货方案只存整行，最低要多少行》中的度二边界。给定有限简单二部图、唯一最便宜的正常完配、删任何边后仍有完配。最大度二时有 $m$ 个不交偶圈。只保供要两份，逐次保原价要 $m+1$ 份。读者可先用三圈例区分两个目标。Supply.lean 在完成偶圈分解后验证单圈翻转的强迫性与精确表长。原稿属于 ECON3。正常最优解不唯一、事故后可改拼预案，都要另作分析。

**卷四 §E.8，定理 E.7。** INTEGRATE《每个备用键还能容纳多少代表》定理 2。给定通过静态验收的非空表 $T$，$d_T$ 为实存占名类数，晨读上限 $f$，归档上限 $s$。每类按原价保留前 $\lceil d_T/(f+1)\rceil$ 份，不足全留。若 $s\le f$ 可只留一份。子表不依赖公开周期或站码。对每个给定的正周期，最优最坏均价不变，策略可随周期重选。只问一个周期另有 $p+1$ 的每类界，该组选行未必是价格前缀。

证明需分两次选代表。先在旧可达图按价格加势选择，再用更便宜者替换。直接把旧图的势赋给一条从未可达的廉价行缺少依据。新表的同键组至多 $f+1$ 人这一结论只针对接收过新代表的键，且只在通常分支需要。若慢读不比晨读贵，晨班可自行重做分割。PriceRun.lean 把实际读树和所有后续相位连起来，使用给定规范化代表与势。完整最优值等号仍由正文证明。

## 更新卷三对开放问题的描述

- **PURE14**《四公名、十四名以上的制胜损失》《十四名的全分类与两对名单》。四人全开单射，每名都能被禁且须冷却，逐原昨日核账。每个非空工人集 $I$ 可见的不同名字至少 $2|I|+2$ 个。至少十四名且原局三日可赢时，每一张精确统计表都能赢三天。十四名部分引用计算分类，原稿列 1,355,769 个同构类，其中 26 个统计核非零。本版引用原稿的分类统计，没有重跑这批分类。原局未必可一直赢。小于十四或缺少扩张条件的四人菜单留在问题范围内。
- **FACE27**《27 盘的具名删行与三日临界值》。27 盘、87 名、单位原权。指定零面上的两类受限支撑并集中有三日严格差。另一个放宽 H54 的域，以 H54 归一化权算术平均再除以 $31320/143$ 定义 $t$。对 $97807/125280<t\le25099/31320$ 的固定截面有三日等号。阈值处出现只能赢两天的表，不能据此判最短值。全域仍只取 $Z=J_2\le J_3\le J_\infty<\infty$。卷三 §17 的五十盘例第四天原局已输，两个例子不可互换。

## 卷二供货模型的边界

度二的证明使用完整方案，事故发生后不能将不同预案中的边重新拼成一份匹配。S1 研究稿还讨论最高度三时的复杂度。若将目标换成保证供货前提下的期望损失，还须指定事故分布。逐事故最低原价与期望节省是两个不同的量。上述扩展不作为本版已形式化定理。

## 公开研究对照

以下只作卷三的模型对照，按预印本摘要核对研究条件。它们研究竞争收益，不能用竞争比直接推算 $J_d/Z_d$。

1. Yilin Cheng，2026，[*Achieving 1−1/e in Online Matching with Unit-Capacity Reusable Resources*](https://arxiv.org/abs/2611.40846)。单位库存、相同的确定占用时长，随机策略与分数窗口松弛比较。
2. Pratik Chowdhury，2026，[*Optimal Deterministic Matching of Reusable Resources*](https://arxiv.org/abs/2612.01684)。多单位库存、固定时长和确定性策略，竞争界依赖最小库存。
3. Xiaohui Bei、Zhihao Gavin Tang、Wenhao Wu，2026，[*Beating One Half for Online Bipartite Matching with Reusable Resources*](https://arxiv.org/abs/2610.01993)。单位库存、请求顺序预定、按资源区分的随机占用时长。

## English reading note

Proposition II.13.1 counts whole supply plans under single-edge failures. Theorem E.7 in §E.8 preserves each public period's optimum on one price prefix of an already accepted deployment. It does not choose an optimal period. Volume III reports the four-worker classification under the stated expansion hypothesis and the restricted 27-board slices as manuscript results. The unrestricted persistent 27-board comparison remains open here. The three public papers above compare rewards against offline benchmarks. The book's storage minima require separate arguments.

Short identifiers refer to research manuscripts. They indicate neither independent human review nor priority.
