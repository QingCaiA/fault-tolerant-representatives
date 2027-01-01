# 《资源分配与匹配》0.4.2　统一符号、补证与研究增补

**QingCaiA · 2027 年 1 月 · 中英文四卷公开修订本**

先看合订本第 **5 页**，按旧字母查新记号。再看第 **6 页**，按同一对象跳到两卷原文。读到中间任一带记号的正文页，点内侧页脚可查本节释义，点节号或右栏页码回正文。书末的本节符号表兼供纸本。页码均从相应 PDF 的封面数起，节号和定理号分开使用。

## 本次直接改了哪些公式

| 对象 | 0.4.1 的用法 | 0.4.2 的写法 | 位置 |
|---|---|---|---|
| 事前保存的一张表 | $T$ 或 $S$ | $T$，投影写 $\pi_vT$ | I、II、III 基本模型与终章 |
| 故障支撑 | $A(x),F(x),L(x)$ | $A(x)$，测试禁名集用 $F$ | I §2、II §§6、9 |
| 行与请求各两张清单 | IV 用 $(H_x,P_x;D,F)$ | 行 $(H_x,A_x)$，请求 $(P,F)$，上限 $(h,b;r,d)$ | I §8、IV §2 |
| 支撑和投影两个上限 | 都有 $b_v$ | 支撑 $\beta_v$，投影 $b_v$，槽位比特 $\xi_v$ | I §§3、4、6，II §§5、7、8 |
| 岗位类数与和值种数 | 均用 $n$ | 岗位 $n$，和值 $\nu$ | II §§1–4、7–8、11–12 |
| 配对列缺额、可达类数、配对组数、闲置槽数 | 均用 $d$ | $\Delta,\sigma,\gamma,\ell$ | II §§2、3、5、8、11 |
| 需求向量、二元维数、普通槽数 | 均用 $r$ | $r,\kappa,\rho$ | II §§1–4、6、7–8 |
| 零类槽、锚槽、配对域、有向图 | $D,H,D,D$ | $D_0,H_0,\Omega,\vec G$ | II §§4、5、10、12 |
| 匹配菜单极值、给定菜单的联合长度 | $J_k,J_d$ | $J^{\rm mat}_k,J_d$ | II §3、III §1 |
| 占名集、原权、表权、原价 | $R_i$ 或 $W_i$，原权另写 $a_i$ | $R_i,w_i,x_i,c_i$ | III 基本模型、IV §E.2 |
| 左右站字母数、私态数 | $(\ell,r,K)$ 或 $(L_1,L_2,K)$ | $(L_1,L_2,K)$，总表上限 $H$ | III §§9–10、IV §E.2 |
| 原菜单与实存表的占名类数 | $d,D$ | $d_M,d_T$，显式标出计数域 | IV §§E.2–E.8 |
| 共同地址、地址长、副本号 | $T,n,b$ | $\mathcal A,\ell,j$，消息为 $r+Rj$ | IV §§E.6–E.7 |

把旧版的 $D^2\le d^2$ 写成 $d_T^2\le d_M^2$，读者就能在一行中看出两次计数的范围。$d_T$ 在截断前计算。$d_M$ 是单行筛选后原菜单的类数。两者都没有计入同类原号的重复次数。

保留了确实需要的局部用法。例如 $F$ 在卷四 §9 指安全表，直立 $\mathrm F$ 在 §E.6 是字母，卷三的 $H,F$ 还可指两个具体池。图的顶点名、槽位标签、证明中的哑变量和程序接口不作全局换名。局部记号按节列出，避免把模型专用字母当成跨卷通用量。

## 查定理

| 卷与编号 | 内容 | 中文合订 | 英文合订 | 中文单卷 | 英文单卷 |
|---|---|---:|---:|---:|---:|
| I §3 | 支撑上限 | 30 | 30 | 24 | 24 |
| I 定理 8.2 | 有限提取 | 87 | 87 | 81 | 81 |
| II §5 | 配对组与槽位 | 126 | 126 | 30 | 30 |
| II §8 | 闲置槽与和值 | 148 | 150 | 52 | 54 |
| II 命题 13.1 | 整份供货预案 | 183 | 188 | 87 | 92 |
| III §9 | 站码与存储 | 251 | 260 | 61 | 66 |
| III 定理 17.1 | 五十盘的第三天 | 293 | 307 | 103 | 113 |
| III T2 | 四行表的最坏均价 | 305 | 321 | 115 | 127 |
| IV 定理 2.1 | 同一询问协议 | 333 | 349 | 11 | 11 |
| IV E | 终章开篇 | 394 | 419 | 72 | 81 |
| IV 定理 E.2 | 长期判据 | 397 | 423 | 75 | 85 |
| IV 定理 E.3 | 行数上界与五组下界 | 399 | 424 | 77 | 86 |
| IV 定理 E.4 | 轮换构造 | 400 | 426 | 78 | 88 |
| IV 命题 E.5 | 共同地址 | 405 | 431 | 83 | 93 |
| IV 定理 E.7 | 按原价截断 | 410 | 437 | 88 | 99 |

## 公开声明、计算与书面证明

- 终章 21 个 Lean 4.19.0 模块，230 项公开定理声明。卷二新增 Supply 的 5 项与终章共用同一个检查入口。卷四原有 11 个 Lean 4.36.0 模块、87 项。共 33 个模块、322 项，含辅助引理。相对 0.4.1 的 175 项，增加 147 项，其中 Price 的 11 项来自现有 INTEGRATE 研究稿。声明数不能用作独立主定理的数量。
- **同一张子表。** 给定完整有限列表，逐键树搜索与服务边等价。保留全部原号的归档责任，重建真实晨读树。统一平方界保留整个类图，同时保留所有有限期限和每个正周期。清分母与同类均分接入共同的价格见证、投影和给定匹配。正有理可行性引理使用显式有序加法条件，未实例化 Mathlib 实数。
- **锐性。** 五组构造对任意 $d_M\ge10$ 证明无日期恰需 $2d_M$ 行。轮换构造从局部条件得到同步、周期整除与强迫备用记录。具体输入到全部条件、取等程序、异常行和无限满匹配的完整构造仍由正文论证。
- **均价。** 在按价有序、给定规范化程序及非负势的条件下，PriceRun 证明同一张价格前缀表的权重与程序兼容、相位间实际答复一致、每条路径逐步合法及任意正精度的最终均价上界。由任意旧程序抽取规范化代表及势、全局最优值双向等号仍需书面证明。Lean 不包含整套 Python 或由原始业务树生成输入的正确性。
- **供货。** 从图得到互不相交偶圈和正的翻转差价是纸笔步骤。给定这样的分解后，Supply 验证最优计划的强迫性和恰好 $m+1$ 行。度三复杂度未在本次形式化。
- **复算。** 新增 120 张图的 2,676 种状态、966,901 种候选键负载、255 个非空三位集合的 1,024 次回读。保留上版四卷程序及独立审稿复核。有限复算仅核对相应输入。完整源码包内查阅 Checks/Formal/README.md、Checks/logs、Research.md 及各卷 evidence/concordance.md。

## 版本核对

中英文合订本分别为 438、470 页，独立终章为 20、23 页。中文分卷 89、93、131、116 页，英文 89、98、144、132 页。合订本装订留白为中文 96、190、322 页与英文 96 页。两种语言各有 385 个具名标签、351 个书签。保留 0.4.1 的全部 319 个具名标签及原编号，另有 62 个符号入口和 4 个新增节或命题标签。中文 2,430 个内部链接，英文 2,498 个。

本版保留 0.4.1 的编号。正式引用请用 0.4.2 的公开记录。研究稿及新增形式化的范围按上文所述。未经人类同行评审，未作全球首创判断。

## English summary

Pages 5 and 6 of each collection provide a legacy key and paired definitions. In each volume, select the running notation to open its section entry. The row table is $T$, station sizes are $L_1,L_2$, and $d_M,d_T$ distinguish occupancy counts before and after choosing the table. Proposition II.13.1 treats indivisible backup plans. Theorem E.7 in §E.8 preserves every fixed period's optimal worst-case mean on one price prefix.

The epilogue contributes 230 public Lean declarations including lemmas. Five more cover the Boolean cycle model in II.13.1. Volume IV retains 87 earlier declarations. The cross-phase execution proof takes a normalized schedule and nonnegative potentials as input. Program extraction, full graph instantiation, infinite matching construction and global optimality still rely on written arguments. See Research.md for the scope of recent manuscripts and the three public preprints.
