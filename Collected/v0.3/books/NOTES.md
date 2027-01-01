# 四卷修订本 0.3　编校与核验说明

QingCaiA　·　《资源分配与匹配》　·　2027 年 1 月

本版以第一卷双语修订版、第二至第四卷 0.2 为底稿。采用 174 × 246 mm 成品页，内侧留装订余量。各卷独立编页，四卷按顺序合订。合订本前四页为全套导引。中文第 88 页、英文第 88 和 170 页为有意保留的空白背页，确保各卷从右页开始。

## 写给读者

合订本第 3 页列出十组对读入口。先读卷一总论的四名供货商，再看卷二为什么两张姓名名单不足以还原原单，接着读卷三昨日派单对今天可行性的影响。卷四把“先把一份安排答应下来”变成指定边的延拓问题。四卷保留各自的模型约定。共用的数学工具与跨卷引用的条件都在使用处列出。

| 卷 | 中文页数 | 英文页数 | 本次主要改动 |
|---|---:|---:|---|
| I | 83 | 83 | 四卷总论、正权消元的保护对象、定理 6.5 的局部记录输入规模、定理 8.2 与卷四的关系 |
| II | 78 | 81 | 两个极值所取的不同输入类、强弱预算的区别、重组与删行、嵌套双图形式、共端任意度流判据、Frieze 和 Puleo 的相关工作 |
| III | 112 | 122 | 三种核账范围、推论 2.6 的有限期限秩上界、命题 5.6 的扰动与零容差右极限、特制权与单位权的比较、通信和回读的区别 |
| IV | 91 | 103 | 有限提取的重述、过滤器的适用条件、定理 7.4 的证明路线、可变输入和固定背景的分界、预留二词组的计数、Lean 的具体前提 |

推论 2.6 从卷一命题 7.1 的保护列消元法推出。命题 5.6 在卷三第 5.8 小节。例 5.2 的 142 是逐原情境精确统计且兼顾排班的最小值。对每个正的相对容差小于一，63 都是上界，充分小的正容差下取等。证明没有给出显式阈值。

## 验收记录

- 两种语言的 285 个具名标签逐一核对。旧稿 272 个具名标签均保留，新增 13 个含证明路线、命题及小节定位。标签数量不等于定理数量。
- 八册及第一卷中文导读均完成编译。抽查封面、目录、公式、表格、总论和索引。所有分卷正文嵌入字体。TeX 日志未见文字溢出、字形缺失、未定义引用或重复标签。系统字体的查找依赖本机环境，其他平台可能发生重排。
- 中文合订本 369 页、英文合订本 395 页，各 306 个书签。核对 2,059 与 2,110 个内部链接的目标，含卷内原链接、导航和页脚。卷内原链接逐项与单卷目标比对。外部网址保留，没有逐个核验其长期可访问性。
- 另从仅含源码和构建脚本的目录重排。两次合订本的每页在相同分辨率下灰度渲染一致。PDF 内部日期、字体标识和对象号可能不同。
- 四卷随书 Python 复算通过。第二卷按每侧 2 至 4 点枚举 363,404 个满足前提的带标记输入，其中 124,506 个标记共端。第三卷另跑第 8 节普通消元和七名菜单敏感性检验。第四卷的有限复算与原存档逐字相符。
- 卷四用 Lean 4.36.0 从空目录重建 11 个模块，检查 87 条具名定理的公理依赖。Saturation.lean 的 rounds_exact 以 init 和 localStep 为前提。自动机编译及完整归约的若干环节仍由正文承担。四卷均未作端到端形式化或人类同行审稿。
- 交付范围为可供编辑加工、送审与阅读的数学专著修订稿。尚未按具体出版社制作封脊、出血、印刷色彩配置或 PDF/X 文件。未以出版机构名义出具版本信息，也未上传或发布。

## English editorial note

This revision uses the revised first volume and version 0.2 of Volumes II–IV as its source texts. All four books keep independent pagination and statement numbering. There are four navigation pages in each collected edition. Blank versos put the next volume on a recto. The English collection has 395 pages and the Chinese collection 369. The catalogue offers 80 subject entries and direct links to both language editions.

The main additions are the shared worked example, the local-record encoding in I, the nested graphs and common-endpoint algorithm in II, Corollary 2.6 and Proposition 5.6 in III, and the proof map and quantifier distinctions in IV. In III, the right-hand limit of 63 rows concerns the specified seven-name construction at r = 10. The proof does not identify an explicit accuracy threshold.

The build checks cover references, labels, embedded fonts, internal links, rendered pages and a clean rebuild. The finite tests and the Lean checks have separate scopes. They do not certify the entire text. This is an editorial manuscript, with no human peer review, publisher-specific prepress certification or claim of global priority.
