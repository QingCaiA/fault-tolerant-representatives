# 匹配、选择与信息限制

**Matchings, choices and information constraints**

这 24 篇研究短文讨论一个共同问题。故障、请求或下一步选择尚未揭晓时，需要预先保留多少信息，才能在揭晓后交出符合要求的解？各篇分别计算完整解的数量、局部投影、可替换的位置、状态数或原件读取次数。它们的最优值不能直接换算。

These 24 notes ask what must be retained before a request, failure or next choice is known. Each note specifies its own cost measure, such as complete solutions, local projections, changed positions, states or probes. The table gives bilingual summaries. The proofs are in Chinese.

## 阅读与核验 · Reading and verification

- **纸笔 · Proof**　论证见正文。The written proof is self-contained.
- **纸笔与示例 · Examples**　一般结论由正文证明，链接程序用于算例或交叉核查。The linked program checks examples or arithmetic separately from the general proof.
- **计算辅助 · Computation**　至少一项结论用到有限分类、穷举或精确数值核验。The finite checks form part of at least one proof. Follow the full instructions in the note.

下表第一列链接正文，第三列链接核验入口和一份相关文献。各篇正文说明已有工作与本篇结论的区别。程序通常只需 Python 3.11 标准库。请在对应子目录中运行，保留断言，生成新文件时使用空白工作目录。部分穷举另需 C 编译器，要求见相应正文。有限试验不替代无界证明，文献对照不构成优先权认定。

Each title links to the note. The final column points to a verification entry point and a related publication. Run programs from the relevant directory with Python 3.11 and assertions enabled. Use fresh output paths. Some searches also require a C compiler. The literature links provide context, without establishing priority.

## 匹配的存在、替换与局部预算 · Matching, replacement and local budgets

| 专题 · Note | 结果与适用范围 · Result and scope | 证据与文献 · Evidence and reading |
|---|---|---|
| [排班与真配对的一次交换](A11/README.md)<br>One exchange for scheduling and pairing | 配对组共用同一域，禁配图由互不相交的团和完全二部图组成。弱解至多换入一槽，合并缺陷后至多重排三组。<br>For a shared pairing domain with forbidden cliques and bicliques, one new slot suffices. At most three groups change after defects are merged. | [计算辅助 · Computation](A11/exhaust.py)<br>[图系 · Graph systems](https://arxiv.org/abs/2105.10219) |
| [同一棵匹配树上的联合预算](A12/README.md)<br>Joint budgets on the same matching tree | 零价、全图单禁。四中心实例有相同的局部计数，最短根表却分别为 4 与 5。<br>In a zero-cost, single-failure family, equal local counts need not give equal optima. Four centers suffice for a 4 versus 5 separation. | [纸笔与示例 · Examples](A12/check.py)<br>[符号图 · Signed graphs](https://people.math.binghamton.edu/zaslav/Tpapers/6sp.pdf#page=2) |
| [删端点后的完美匹配](A15/README.md)<br>Perfect matchings after terminal deletions | 块内补图最大度固定时，保留所有端点删除响应的诱导子图最坏有二次规模。下界限于取诱导子图。<br>Bounded complement degree inside each block gives a tight quadratic bound for induced subgraphs preserving all deletion responses. Adding new edges changes the question. | [纸笔与示例 · Examples](A15/quadratic.py)<br>[匹配模拟 · Matching mimics](https://arxiv.org/pdf/2306.03605v2#page=33) |
| [预留空位与逐轮替换](A17/README.md)<br>Reserved slots and successive replacements | 每行服务一项、至多带两名，各位置单价下最优值保持。每轮改动为 $O(\log d/\log\log d)$，紧性要求预先固定分组与目标。<br>Under all position-cost optima, rows serving one request with at most two failure labels admit the stated bound in the number of external classes. Tightness assumes preset groups and targets. | [纸笔与示例 · Examples](A17/check.py)<br>[在线匹配 · Online matching](https://link.springer.com/article/10.1007/s00224-017-9838-x) |
| [三人岗位图的单步替换](A19/README.md)<br>One-step replacement for three workers | 两项资格由第一人决定，禁一个槽，池内含一张全局最短表。六槽首次迫使一次改动五个位置。<br>With a global optimum in the pool, a single slot failure and two services assigned by the first worker, six slots are the first size forcing five positions to change. | [纸笔与示例 · Examples](A19/check.py)<br>[匹配重构 · Reconfiguration](https://arxiv.org/abs/1904.06184) |

## 共同失效与代表表 · Shared failures and representative families

| 专题 · Note | 结果与适用范围 · Result and scope | 证据与文献 · Evidence and reading |
|---|---|---|
| [共同失效与诱导匹配](A3/README.md)<br>Shared failure and induced matchings | 一般二部资格矩阵与完全图作直积。无穷族在允许选择符号数时距诱导匹配数上界仅一。<br>For the direct product of a bipartite graph and a complete graph, an infinite family comes within one of the upper bound when the alphabet size may vary. | [纸笔与示例 · Examples](A3/check.py)<br>[图直积 · Graph products](https://arxiv.org/abs/2406.04020) |
| [保留全部异或目标的最低价](A7/README.md)<br>Minimum cost for every binary target | 二选一，有无名免费基准，其余价格非负。秩为 $d$ 时最坏恰需 $2(2^d-1)$ 组。全免费时恰需 $2d$ 组。<br>With an unlabeled free baseline, nonnegative costs and one failed label, these group bounds are sharp for simultaneous preservation of all targets. | [纸笔与示例 · Examples](A7/checks.py)<br>[容错基 · Fault-tolerant bases](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2025.83) |
| [二元约束与两层着色](A8/README.md)<br>Two levels of coloring under binary constraints | 各情境可由共同 2-CNF 和各自固定位表示时，两层着色精确刻画字典预算下的最短表。<br>A common 2-CNF with scenario-specific pins yields an exact nested coloring formulation under a local dictionary budget. No polynomial-time claim is made. | [纸笔与示例 · Examples](A8/check.py)<br>[二元式 · 2-SAT](https://www.logic.at/staff/salzer/papers/tr2sat.pdf) |
| [两点失效与三份备用](A14/README.md)<br>Three backups against two failures | 支撑大小至多三，每类有三份互不相交的备用。多重覆盖数 $6\le M\le11$ 时最坏恰需 $3M-5$ 行。<br>For supports of size at most three and three pairwise disjoint backups per class, the exact worst case is proved for multicover numbers six through eleven. | [计算辅助 · Computation](A14/exhaust.py)<br>[彩虹匹配 · Rainbow matchings](https://arxiv.org/abs/2212.07580) |
| [分层请求的保留阈值](A16/README.md)<br>Retention thresholds for ordered requests | 支撑等大且至少两点，资格向下封闭，禁额反向单调。仅逐请求扩大禁额时，有限通用保证恰对应链。<br>With uniform supports of size at least two and downward-closed eligibility, finite per-request budgets guarantee retention of a global optimum precisely for chains. | [纸笔与示例 · Examples](A16/check.py)<br>[临界超图 · Critical hypergraphs](https://arxiv.org/abs/2204.02859) |
| [二部图的逐边孤立覆盖](A23/README.md)<br>Edge-isolating covers in bipartite graphs | 每条边都可用避开其端点的 $D-2$ 个以内的点盖住其他边时，$250M<83D^2$。四分之一界未定。<br>For a nonempty simple bipartite graph with M edges, the bound uses all edge-isolating covers. The optimal constant remains open. | [纸笔与示例 · Examples](A23/check.py)<br>[交叉集对 · Set pairs](https://8pcc.wmi.amu.edu.pl/Content/Presentations/Zoltan_Furedi_presentation.pdf#page=7) |

## 梯图、偶环与配额 · Ladders, cycles and quotas

| 专题 · Note | 结果与适用范围 · Result and scope | 证据与文献 · Evidence and reading |
|---|---|---|
| [共同故障下的梯图匹配表](H8/README.md)<br>Ladder matchings under shared failures | 相邻横边提供服务，按完整匹配计行。每张合格表都含最短表，隐式需求下精确计数为 #P 完全。<br>For adjacent horizontal services each adequate family contains a minimum one. Computing its size for implicit requests is #P-complete under polynomial-time Turing reductions. | [纸笔与示例 · Examples](H8/check.py)<br>[鲁棒指派 · Robust assignments](https://arxiv.org/abs/1607.02437) |
| [单边删除与梯图配分函数](A5/README.md)<br>Single deletion and ladder partition functions | 开边界两排梯图，横边能量 1，竖边 0，逆温度 $\ln 2$。允许重赋正实权时，统计表和保优之外的额外表长均渐近于 $2\ln(1+\sqrt2)n/\ln n$。<br>For a single open ladder at the stated energies and temperature, the statistical support and the extra size beyond optimality preservation share this leading term. | [纸笔与示例 · Examples](A5/check.py)<br>[子集和秩 · Subset-sum rank](https://arxiv.org/abs/2612.10695) |
| [双边删除与独立偶环](A6/README.md)<br>Two deletions on independent even cycles | 每个环的较贵态概率为 $1/5$，权重可一次性重赋。统计支撑与联合额外支撑均为 $n+O(n/\log\log n)$。<br>At expensive-state probability one fifth and with fixed positive reweighting, statistical support and excess joint support have the same linear leading term. | [纸笔与示例 · Examples](A6/check.py)<br>[独立性 · Independence](https://arxiv.org/abs/1503.08154) |
| [精确配额的同余冲突](A9/README.md)<br>Congruence collisions under exact quotas | 每人两个私岗，合计度至多 $2q$。判定两份解的不同左用量能否逐类同余，$q=2$ 多项式可解，固定 $q\ge3$ 为 NP 完全。<br>For two private choices per applicant this is a decision dichotomy. The support-counting result separately assumes at most four classes per side component. | [纸笔与示例 · Examples](A9/audit.py)<br>[一般因子 · General factors](https://arxiv.org/abs/1106.3527) |
| [删边后的加权割障碍](A10/README.md)<br>Weighted cut obstructions after deletions | 两岸等大，行度有固定比例缺额。两组参数给出反向障碍，包含删率 $9/20$ 与上配额比例 $1957/6360$。<br>For balanced sides with a fixed row-degree deficit, two parameter ranges obstruct universal quota realization. These are sufficient conditions for failure. | [计算辅助 · Computation](A10/coefficients.py)<br>[正则因子 · Regular factors](https://www.math.u-szeged.hu/~csaba/cikkek/fesz-reg.pdf) |

## 切口秩、原件读取与索引 · Cut rank, probes and indexes

| 专题 · Note | 结果与适用范围 · Result and scope | 证据与文献 · Evidence and reading |
|---|---|---|
| [多数封闭与秩三切口](H6/README.md)<br>Majority closure at rank-three cuts | 二选一、私名、需求一或二。缩减前二元秩为三，整批非空且多数封闭时，非零不同行数、列数与有理秩均至多 27。<br>For nonempty majority-closed choices with private names and demands one or two, binary rank three before reduction gives three bounds of 27. All are sharp for double demands. | [计算辅助 · Computation](H6/复算.md)<br>[邻域等价 · Neighborhoods](https://arxiv.org/abs/0903.4796) |
| [匹配切口的闭集数](A18/README.md)<br>Flats at matching cuts | 两种匹配构造使最优分解树的活类峰值与有理线性代价峰值均等于给定二元列配置的闭集数。<br>Two matching families realize the flat count of any spanning configuration of distinct nonzero binary columns as both optimal peaks. The rank measure is linear over the rationals. | [纸笔与示例 · Examples](A18/physical.py)<br>[秩宽 · Rank-width](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2023.11) |
| [二元整行的最小静态索引](A24/README.md)<br>Indexes for binary row recovery | 每位至多两行共用，任意两行至多共一位。复制成本 $\tau\le5$ 或每行至多缺一次读取时，最少状态恰为 $2^\tau$。<br>For simple sharing and independent bits, arbitrary adaptive probing cannot beat direct copying under either condition. Queries restart and require the entire row. | [计算辅助 · Computation](A24/certificate.py)<br>[关系连接 · Joins](https://arxiv.org/abs/1711.03860) |
| [共享单禁的秩八答案数](A25/README.md)<br>Rank-eight answers without probes | 四位有理数分子和分母，地址总宽至多 40。秩八最大答案数可用八条真解实现，范围为 118 至 140。<br>For a rank-eight survival matrix with the stated output limits, eight solutions suffice for the extremum. Its exact value remains unknown. | [计算辅助 · Computation](A25/rebuild.py)<br>[超立方体 · Hypercube](https://arxiv.org/abs/1810.02729) |

## 预看、记忆与无限延拓 · Lookahead, memory and infinite extensions

| 专题 · Note | 结果与适用范围 · Result and scope | 证据与文献 · Evidence and reading |
|---|---|---|
| [逐日预看与一天冷却](A13/README.md)<br>Sliding lookahead and one-day cooldown | 互异禁词，每日选 $k$ 个名字。首日未知末 $\lfloor\sqrt k\rfloor$ 项时，最短行数的二进制对数首项为 $\sqrt k\log_2 k/8$。<br>With distinct daily bans and one-day cooldown, the sliding window gives the stated leading term. Locking the last visible action on day one changes it by a factor of four. | 纸笔 · Proof<br>[奇图 · Odd graphs](https://tmuetze.de/papers/odd.pdf) |
| [五环边信息的有限记忆](A20/README.md)<br>Finite edge memory on the pentagon | 每个有效边串至多两码。满写后只空等，若只能利用最近两条过期边，端点峰值的指数底数下极限严格超过 $\sqrt5$。<br>The strict gap above the static pentagon benchmark assumes two tags and limited recall of expired edges. Unrestricted two-tag memory is open. | [计算辅助 · Computation](A20/finite.py)<br>[五环容量 · Capacity](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf) |
| [首败位置的固定编码](A21/README.md)<br>Fixed first-failure codes | 失败保留已写前缀，两日冷却，可单独探测每个名字。最小字母数有闭包公式，两字母够用为 coNP 完全。<br>With all attempts available and singleton probes, deciding sufficiency of two fixed failure letters is coNP-complete for explicit local menus. | 纸笔 · Proof<br>[零误差编码 · Zero-error coding](https://scl.ece.ucsb.edu/sites/default/files/publications/d03_3_0.pdf) |
| [自动运算中的指定配对延拓](A22/README.md)<br>Prescribed edges in automatic operations | 非自环依赖只删首字。逐边延拓可判，但正则过滤器中是否含有成功边为递归可枚举完全，归约内至多一条成功。<br>For a fixed synchronous operation, each prescribed edge is decidable. Regular-filter nonemptiness is recursively enumerable complete. The underlying suffix test is due to earlier work. | 纸笔 · Proof<br>[后缀判空 · Suffix test](https://arxiv.org/pdf/1304.4150) |
