# 终章的 Lean 证明 · Epilogue formalization

使用 Lean 4.19.0 与 Std。在解压根目录运行下列命令，替换示例可执行文件路径。

~~~powershell
python -B -X utf8 verify.py --formal-only --lean-epilogue 'C:\Lean-4.19.0\bin\lean.exe'
if ($LASTEXITCODE -ne 0) {throw '终章核验未通过'}
~~~

检查器逐模块在空临时目录编译，警告当作错误。随后重新导入全部模块，按源码中的公开定理名逐一查询公理依赖。允许的依赖为 propext、Classical.choice、Quot.sound。完整输出见 [E-Lean.txt](../logs/E-Lean.txt)。计数包括引理和接口定理。

| 模块 | 公开声明 | 应从哪里开始核读 |
|---|---:|---|
| [DayTrim](../E/Lean/DayTrim.lean) | 6 | preserveEdge 处理单条边的换键，原有模块 |
| [Calendar](Calendar.lean) | 29 | normalize_periodic，tail_necessity，periodic_iff_closed，dateless_iff_loop，free_iff_cycle，finite_horizon，acyclic_lifetime，diagonal_iff_periodic |
| [Observation](Observation.lean) | 10 | searchIff，bothIff，Archive.unique，Archive.capacity，checkGroupIff |
| [Service](Service.lean) | 5 | edgeSpecification，originalUnique，commonReply，periodTest，arbitraryTest |
| [Ledger](Ledger.lean) | 15 | redistribute，trim_accounts，within_subtable，eligible_iff，morning_trim |
| [TableBound](TableBound.lean) | 13 | squareBound，periodBound，noDateBound，Reduction.threeSymbols，Reduction.dispatch |
| [Joint](Joint.lean) | 4 | combine，jointPeriod，jointNoDate，jointSquare |
| [Rotation](Rotation.lean) | 6 | oneMarker，returnIff，everyTriple，forcedRecord，allBackups |

| [Scale](Scale.lean) | 12 | accountsIff |
| [ScaleCone](ScaleCone.lean) | 10 | positiveAccounts |
| [ScaleJoint](ScaleJoint.lean) | 10 | equalize，periodQ，noDateQ，squareQ |
| [Link](Link.lean) | 9 | 双向传递服务边 |
| [LinkPlan](LinkPlan.lean) | 8 | 整图与期限 |
| [LinkTest](LinkTest.lean) | 19 | adjacentIff，periodicIff，freeIff，exactHorizon |
| [LinkShare](LinkShare.lean) | 4 | dateless，period，uniform，arbitrary |
| [Sharp](Sharp.lean) | 16 | datelessSharp |
| [SharpSync](SharpSync.lean) | 22 | periodNecessity，requiredRecords |
| [Price](Price.lean) | 11 | move，path，spare，periodDivisor |
| [ProbePrice](ProbePrice.lean) | 9 | identify，place，borrow，compile |
| [ProbePriceCut](ProbePriceCut.lean) | 6 | priceAccounts，priceProgram |
| [PriceRun](PriceRun.lean) | 6 | phases，stepLegal，sameTable，allPrefixes，meanBound |
| [Supply](Supply.lean) | 5 | forced，optimum |

## 代码与本版的记号

0.4.2 随书检查器共 22 个模块，235 项公开声明。终章 21 个模块 230 项，卷二 Supply 另 5 项。保留原代码接口。书中 $d_M$ 对应原菜单的 d，$d_T$ 对应实存表的 D 或 classes.length。书中 $T$ 在程序中常为 old、rows 或 stored，$R_i$ 是 bits、bit 或 cls 给出的占名位图。书中 $H$ 是整表上限，Price.lean 的 H 是势函数 $\phi$。Price.lean 来自 INTEGRATE 研究稿 Joint.lean，命名空间改为 RAMPrice。卷四另有 87 项旧证明，单独用 Lean 4.36.0。

### 从实际读树到长期费用

PriceRun 导入 Price 和 ProbePriceCut。phases 同时选择各相位的真实代表，重标读树叶子，使出边是下一相位对应位图的实际编号。invariant 和 stepLegal 对直接运行晨读树所得的轨迹归纳。sameTable 在任一给定类型的相位、禁令、键上，先定同一张表的正有理权，再接收满足条件的程序。allPrefixes 沿路径消去势。meanBound 把首日也计入，对每个正整数 $q$ 给出一个与未来禁令流无关的期限，此后缩放均价严格小于 $\lambda+1/q$。

输入包括完整、按价排列的桶和无重复名单，各相位的全原归档、已规范化的代表、按键读类的真实树、类间合法关系、合法首类及满足边不等式的非负势。价格、势与目标值用同一个整数尺度。这里没有从任意旧程序自动构造最大圈均价、势和上述规范化数据。程序的两站投影限制由给定的键函数承担。定理 E.7 的完整等号仍需正文。

Supply.lean 用任意有限的无重完备圈清单、每圈严格正的自然数翻转差价和逐圈二元选择。正常事件强迫基准，删去基准边的事件强迫唯一单翻转。optimum 同时给出足够的表和最短性。原图到独立圈的分解以及删非基准边时基准仍胜见卷二 §13。

PriceRun connects phases, returning an actual stored ID for the next dispatch. It proves legality and an eventual mean bound, uniform over every future ban stream, given a normalized policy, a valid first class and nonnegative edge potentials. The construction of those inputs from arbitrary programs is external. Supply starts after decomposition into independent cycles with positive switching increments.


# 终章 E.2、E.3 的服务程序与同表删减

Lean 4.19.0，Std。共 40 条公开定理声明，含辅助引理。先编译已有的 DayTrim、Calendar、Ledger、TableBound、Joint、Observation、Service、Scale、ScaleJoint，再依次加入 Link、LinkPlan、LinkTest、LinkShare。LinkShare 依赖 LinkPlan 和 ScaleJoint。用同一个临时目录作 LEAN_PATH，逐模块运行 `lean -j1 -DwarningAsError=true -o 模块名.olean 模块名.lean`。独立重导入四模块后，40 条的公理依赖均限于 propext、Classical.choice、Quot.sound。

- Link（9）从两站程序的真实边选出每个原号的许可私写，按源类选一行，导出 RAMTable.Valid。删行后逐叶翻译晨读树，并保留原站函数、所有原号的全部私写许可、归档树及两种深度上限。逆方向也能把子表的服务边送回原表。
- LinkPlan（8）把重新组装的服务边接回历史策略。period、dateless、arbitrary 同时给出实存行数、三符号上限、正整数账本、最低原价见证、节点投影和同一匹配内的预排包含关系。rawSymbols 约束整个原菜单。uniform 的平方子表保持整图，calendars 保证各有限期限、每个正周期与自由日序的双向等价。
- LinkTest（19）以可判等的原号和左右站值、完整原菜单、实存名单、名字清单为输入。能从名单构造键、禁令和去重类清单。布尔程序枚举两站写法、原号私写、源代表，逐键及逐禁令搜索有限深度读树，再查布尔幂。adjacentIff、periodicIff、loopIff、throughIff、freeIff、exactHorizon 证明这些检验在服务模型中的充要性。periodicCheck k 查 k+1 步闭游走，throughCheck n 查 n 夜即 n+1 天。compact 清单的自由日序界恰用实存类数 D，即查 2^D 天。参考算法未作效率保证。
- LinkShare（4）用 ScaleJoint 的有理数据和同类均分替代整数账本，RAMRational.period、dateless、uniform、arbitrary 同时交付同一张子表、正有理表权、原价见证、各项上限和真实长期策略或整图保持。核账以任意给定整类检验族为参数，书中的昨日及空禁或单禁取 Contract.test。

边界为已经给出的有限菜单、占名位、投影、预排及可行匹配。未从业务树或 JSON 生成这些输入，未证明物理匹配存在、Python 求解器正确或最短表搜索的全链路实现。另用单原号、单名字、零探测的两种占名输入实跑了 Lean 参考算法，未占名时四项通过，占名时四项均不通过。

## English

Link compiles a service edge and rebuilds genuine bounded readers after trimming. LinkPlan transports complete calendars and accounting to the same subtable. The square cut preserves the entire service graph in both directions. LinkTest verifies an exhaustive executable Lean reference algorithm for adjacency, all finite horizons, positive periods, the dateless clock and arbitrary dates. LinkShare combines the service bounds with rational equal sharing and original prices. The inputs are a finite menu, actual projections, bitmaps, bookings and a supplied matching. The proof does not cover extraction from a business tree, physical extension, JSON parsing, independent Python software, or an efficient implementation.


# E.3 的权重和价格

Lean 4.19.0 与 Std。建议在 Joint 后按 Scale、ScaleCone、ScaleJoint 顺序编译。ScaleCone 和 ScaleJoint 分别只依赖 Scale 及其上游。三模块共 32 项公开定理声明，包含辅助引理。

| 文件 | 声明数 | 可从下列定理读起 |
|---|---:|---|
| Scale.lean | 12 | RAMScale.priceOrder，measureExact，accountsIff，clearAccounts，restore |
| ScaleCone.lean | 10 | RAMCone.interpolate，integral，rationalize，positiveAccounts |
| ScaleJoint.lean | 10 | RAMShare.preserve，equalize，periodQ，noDateQ，squareQ |

**有理权与有理价。** Scale 以正分母和任意未约分的分子表示分数，权用自然数分子，价用整数分子。相等与比较按交叉乘法定义。清分母时，原菜单与已部署表的权共用一个正整数分母，价另取一个。证明覆盖按查询求和、正性、负价与并列比较、实存最低价见证和核账条件的双向转换。restore 可把同一单位中的新整数解还原为原菜单单位下的有理解。

**同支撑有理解。** ScaleCone 用整数线性不等式消元重证存在性，直接处理严格正性。取原菜单清分母后的一个单位为额外正坐标。若原权公共分母为 D，以实数解释时这个单位可以取 1/D。每个查询的目标是相应整数总数乘以这个单位。先从有限个正行权和该单位中取共同正下界。把每个查询写成相反的两条弱不等式。逐个消去未知量，保留零系数约束，配对其余的正负系数约束。反向插入一个坐标时，若当前点违反新约束，则移到该约束的边界，并将整个已解向量同步放大正整数倍。最后用得到的正整数单位和原始分母还原权。positiveAccounts 直接输出原支撑的 AccountsQ，原价见证沿用输入。只保证规定查询相等。若最初用了任意实权，改用有理权后，未被这些查询决定的类总权也可能改变。

**等分与行数。** ScaleJoint 从已经通过核账的有理表出发，将分母再细分，使每个非空保留类的行数都整除细分因子。该类每一旧行的质量由该类全体保留行平分。由此得到同类每行等权、每个留存行权为正，且任意整类测试的合计一律等于删减前的有理表。periodQ、noDateQ、squareQ 调用 TableBound 产生的真实子表，保留总预算、投影、同一份匹配和相应边的执行见证。squareQ 先取支撑和一套有理权，后量化任意合格的边族。价格字段由原有理价统一缩放后重设，validPriced 证明不影响边的有效性。

**边界。** ScaleCone.Space 和 OrderFacts 明列有序加法所用的运算律。Strict 表示没有负整数倍落在非负锥。positiveAccounts 要求全查询列表、无重复非空支撑、原价见证、一个正单位及原表权在该单位下满足逐项求和等式。论证适用于满足这些条件的有序加法模型。随书 Std 环境未导入 Mathlib 的 ℝ，未做具体实数类型实例化、外部求解器正确性或运行复杂度证明。缩表部分仍需原表可部署、预算与匹配证据、相关边的 Valid 输入。这里的等分是对清分母前已选定的有理可行表进行的。

## Rational ledgers, fixed support and equal shares

Scale compares possibly unreduced fractions by cross multiplication, with a separate common denominator for signed prices. It proves the two-way accounting correspondence, including ties, tested sums, positivity and actual minimum-price witnesses.

ScaleCone proves fixed-support rational feasibility by elimination in an abstract ordered additive setting. A positive unit interprets the cleared menu totals. For real-valued rows it can be the reciprocal of the common menu denominator. The proof finds a positive margin, eliminates a coordinate by pairing opposite coefficients, reconstructs an integral vector with a positive unit, and returns rational weights on the same support. Only the required query totals must agree during this conversion. The finite query enumeration, price witnesses and ordered arithmetic laws are explicit inputs. The Std development does not instantiate Mathlib real numbers or certify an LP implementation.

ScaleJoint then splits each rational class total evenly among its survivors. Every whole-class test agrees with the deployed rational table. The row bounds, fixed matching, node budgets and edge witnesses use the same support. In squareQ the support and weights precede the quantifier over edge families. The original deployment and valid-edge hypotheses remain in force.


## 无日期下界与逐日轮换

两模块用 Lean 4.19.0 及标准库，放在 Service、Ledger、DayTrim、Rotation 之后编译。共 38 条公开定理声明，含辅助引理。两模块已在独立目录内以 `-j1 -DwarningAsError=true` 编译，又重新导入检查三个主结论。所有依赖均限于 propext、Classical.choice、Quot.sound。

| 模块 | 声明数 | 入口 |
|---|---:|---|
| Sharp | 16 | RAMPentagon.mustCheap、mustDear、archiveWorks、fullLoop、datelessSharp |
| SharpSync | 22 | RAMSync.traceByClock、synchronized、forwardOnly、separate、marker、periodNecessity、requiredRecords |

**定理 E.3。** 对每个 $d≥10$，Sharp 按类号模五分组，每类各有便宜与昂贵两件。通过专名、共名和强迫名的真占名位，证明相邻等价于不相撞，每个单禁仍有后继，且可强迫任一邻居。最低价见证要求保留全部便宜行。无日期自环通过四步覆盖和五组左站取值互斥要求保留全部贵行。反向构造零次晨问、至多 $d-1$ 次归档探测的真实读树，核账全原菜单。datelessSharp 得实际表长恰 $2d$。核账使用自然数权，必要性仅用原价赢家条款，达到时全取单位权。重码或无效的名字只重复已有禁令或空禁。宽松投影限额、统一可补预排与业务树的实现由正文说明。

**定理 E.4。** SharpSync 由 Service 中的实际历史取逐日集合或相位并集，以专名、同侧槽禁和不相容对共名推出四相同步、只准正向、全槽覆盖、各入标必达及普通角色分离。Column 给定单行格式、固定站值和两项局部转移律，推得进位递推和每天唯一的标记移位。periodNecessity 推出给定周期必须满足 $4mn∣p$。Ports 给定 B、C 的局部取值规则、角色互异和 H 的许可选项，据此导出 P、Q 的占用排斥并构造 Rotation.Day 的全部字段。requiredRecords 证明同一输入表中每个指明的 H 角色、相位和入出标均须有本位及全部备用原件见证。

这些是带明确局部条件的必要性证明。实际菜单到 Column、Ports 的逐项实例化、异常行排除、不同符号的无重计数、总数 $N$、达到界的周期程序与无限匹配仍由正文承担。归档、权重和地址没有参与 E.4 的动态必要性推导。

## Dateless sharpness and rotating markers

Sharp constructs the five groups for every $d≥10$. The original cheapest-winner test forces all cheap rows. A dateless service loop forces all expensive rows. The full menu attains $2d$ with unit weights, a zero-probe morning answer and an explicit archive tree of depth at most $d-1$. The business tree and the common completion with loose caps are described in the text.

SharpSync starts with actual service histories or unions by phase. The name incidences imply synchronized phases, forward-only moves, full slot coverage, every incoming mark and separation of ordinary roles. Given the local column rules, the marker rotates and a public period is divisible by $4mn$. The local B, C and H record rules imply the exclusions needed by Rotation.Day. The private and backup H records are forced in the same retained table. The concrete menu instantiation, exceptional row exclusion, distinct counting, total $N$, attaining program and infinite extension remain written arguments.


## 定理 E.7 按原价截断

Lean 4.19.0 与 Std。ProbePrice 在 Observation 后编译，ProbePriceCut 同时导入 ProbePrice 和 ScaleJoint。两个文件统一使用 RAMPrice 命名空间，共 15 项公开定理声明，含辅助引理。

| 文件 | 项数 | 主要入口 |
|---|---:|---|
| ProbePrice.lean | 9 | identify，room，injection，place，borrow，rebuild，quota，compile |
| ProbePriceCut.lean | 6 | cutBound，cutCheapest，cutSupply，positiveCut，priceAccounts，priceProgram |

**真位探测。** identify 给任意 t 个不同位图的非空代表列表和任意指定答复，构造一棵 RAMProbe.Tree，使两支均非空，深度至多 t−1，且每个代表得到预定答复。relabelCorrect 证明只换叶子不增加深度。borrow 在慢读预算不超过快读预算时，把同一棵归档树编译成晨读树并自行支付全部探测。既不借用归档输出，也不重复运行旧快树。

**实际负载。** injection 从全菜单归档推出同一位图内各候选原号的键互异。room 按当前列表计数，place 逐次插入真正的同类低价留行，记录每个被删代表与替代品的配对。未删代表先占位。普通情形下，每个接收过新代表的键最终至多有 f+1 个代表，未接收的旧键无需满足该限制。quota 使用 (d+f)/(f+1) 的自然数商实现上取整。在 s≤f 的分支，截断数为 1，实际重建直接重问归档树，放置的辅助容量可以放宽。

**同一张表。** Sorted 的输入是已部署表实际占用的互异位图，以及每类按价排序、不重不漏的原号表，平价沿用给定次序。cut 用 List.take 取前缀，再按已部署表原顺序保留。priceAccounts 证明长度与静态核账、同类均分、各节点上限和原有匹配的保持。priceProgram 在同一截断表上为任一相位重建所有键与禁令的快读树，保留代表位图并逐行不涨价。旧目标以位图和禁令为参数，目标翻译函数作为输入。旧树答复按每种禁令离线给定。

**前提与边界。** 仍需给出排序数据、已规范化的相位代表、相位使用的全原归档和固定写键、旧读树与旧目标的一致性。两个文件不单独证明可达图取势、各相位目标翻译形成闭合的整周期程序、均价最优值的存在或跨周期取下确界。价格参数使用有符号整数，选用 RAMScale.scaledCost 即可与有理价核账使用同一尺度。

## Price-prefix reduction

ProbePrice proves a depth t−1 binary true-bit tree for any prescribed answers on t distinct bitmaps. It derives distinct candidate keys from the full archive and places representatives using current loads. Every changed key in the ordinary branch ends with at most f+1 representatives. When s≤f, an archive tree is recompiled as a separate morning program, charging its entire depth. Unchanged keys may simply relabel the leaves.

ProbePriceCut takes complete price-sorted buckets of the deployed table. Its priceAccounts and priceProgram use the same retained prefix. These cover static rational accounting, budgets and the given matching, then a per-phase reconstruction with explicit nonincreasing replacement prices and the original bitmap list. The normalized roster, frozen writes, archive, old replies and target translation remain inputs. Reachable-state potentials, interphase consistency and the long-run value comparison are outside these two modules.
