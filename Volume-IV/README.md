# 资源分配与匹配 · 第四卷
## 无限系统、有效恢复与计算复杂度

**Resource Allocation and Matching IV**  
Infinite Systems, Effective Recovery and Computational Complexity  
QingCaiA · 2027 年 1 月 · 双语工作稿 0.1 / Working manuscript 0.1

[中文版 · 57 页](volume-iv-zh.pdf)　·　[English · 66 pages](volume-iv.pdf)　·　[复算代码 / Code](checks/finite.py)　·　[复算记录 / Results](evidence/replay.txt)

[下载双语书稿、LaTeX 源码与互动导读 / Download the offline edition](https://github.com/QingCaiA/fault-tolerant-representatives/raw/refs/heads/main/Volume-IV/Resource-Allocation-and-Matching-IV-v0.1.zip)

解压后用浏览器打开 guide.html，右上角可切换中英文。保持两份 PDF 与导读在同一目录。  
Extract the archive and open guide.html in your browser. The language switch is at the top right. Keep both PDFs alongside the guide.

开篇给出一条不能撤回的预排。右词 0000 属于哪条边？换成 1100 这份预排为什么失败？在导读中改动原词，可逐行检查强迫链。选定一个成功词后，点击任意列再从另外两列反查。第 10 节讨论只回读三位为什么需要 65 态。

For the main example start with the word 10001010. In the guide select any entry in a forced edge, then look up either of the other two entries. Change the word to 1100 to see the collision. The last panel computes the number of index states under a budget of probes. The guide runs locally without a network connection.

### 章节对照 / Parallel reading

页码从 PDF 封面数起。正文页码另计。Links use PDF page numbers including the cover.

| § | 中文 | 页 | English | Page |
|---|---|---:|---|---:|
| 1 | [一条指定边带来的七笔义务](volume-iv-zh.pdf#page=3) | 3 | [One prescribed edge creates seven obligations](volume-iv.pdf#page=3) | 3 |
| 2 | [有限代表表与安全表](volume-iv-zh.pdf#page=5) | 5 | [Representative tables and safe tables](volume-iv.pdf#page=5) | 5 |
| 3 | [每借一次就删去一个首字](volume-iv-zh.pdf#page=9) | 9 | [Each loan deletes the first letter](volume-iv.pdf#page=10) | 10 |
| 4 | [十八个状态为何要等到第四千零九十六位](volume-iv-zh.pdf#page=13) | 13 | [Why eighteen states can force 4,096 letters](volume-iv.pdf#page=15) | 15 |
| 5 | [不交区间与有限搜索界](volume-iv-zh.pdf#page=19) | 19 | [Disjoint intervals and a finite search bound](volume-iv.pdf#page=22) | 22 |
| 6 | [不交链中的计数器](volume-iv-zh.pdf#page=25) | 25 | [Counters in a disjoint chain](volume-iv.pdf#page=29) | 29 |
| 7 | [一对区间相交时怎样判空](volume-iv-zh.pdf#page=30) | 30 | [Deciding emptiness with one overlapping pair](volume-iv.pdf#page=35) | 35 |
| 8 | [两对相交怎样检验一次相等](volume-iv-zh.pdf#page=37) | 37 | [How two overlaps test equality](volume-iv.pdf#page=43) | 43 |
| 9 | [从任一列读回同一条边](volume-iv-zh.pdf#page=43) | 43 | [Reading the same edge from any column](volume-iv.pdf#page=50) | 50 |
| 10 | [三次回读为什么要六十五态](volume-iv-zh.pdf#page=48) | 48 | [Why three probes take sixty-five states](volume-iv.pdf#page=55) | 55 |
| 11 | [哪些条件改变了答案](volume-iv-zh.pdf#page=54) | 54 | [Which assumptions change the answer?](volume-iv.pdf#page=62) | 62 |

### 五处证明与适用域 / Five results in context

| 编号 | 范围 | PDF 页码 / PDF pages |
|---|---|---|
| 4.3 | 固定二倍运算、首尾限制和显式 DFA。判空、非空及给定二进制指数的成员检验均为 PSPACE 完全。 | [中 15](volume-iv-zh.pdf#page=15) / [EN 18](volume-iv.pdf#page=18) |
| 6.1 | 不交区间，改变显式同步背景。判空和非空均为 Ackermann 完全。 | [中 25](volume-iv-zh.pdf#page=25) / [EN 29](volume-iv.pdf#page=29) |
| 7.4 | 至多一对或恰一对相交的同层完全性。第 7.6 小节交代长 114 的伪成功词与修正。 | [中 34](volume-iv-zh.pdf#page=34) / [EN 40](volume-iv.pdf#page=40) |
| 8.1 | 深度至多二，允许两对共用一个区间。已有固定二进制表仅变过滤器就不可判。 | [中 37](volume-iv-zh.pdf#page=37) / [EN 43](volume-iv.pdf#page=43) |
| 10.1 | 显式末零成功词、公共词长、确定性静态索引、逐次重启、单比特回读、完整原边。 | [中 49](volume-iv-zh.pdf#page=49) / [EN 56](volume-iv.pdf#page=56) |

第 5 至 8 节沿用单主人删首链、三项服务、唯一同步右名和强迫性等承诺。区间条件只检查选中的链。第 9 节的查询复杂度从已经给定成功见证算起。第 10 节两段有限核算是证明的一部分，本目录附有按正文公式编写的独立复算程序。

The separate local review covers the disjoint classification and the one-pair versus two-pair decidability boundary. It does not cover the newer complexity classification in Theorem 7.4. That section cites the accompanying technical notes for detailed compilation estimates and the full operation. The full technical archive is not included in this public edition.

### 源码与复算 / Sources and checks

源码包内的英文入口为 tex/volume-iv.tex，中文入口为 tex/zh/volume-iv-zh.tex。从各自入口所在目录用 Tectonic 编译，或用 XeLaTeX 连续运行至交叉引用稳定。Windows 中文字体使用宋体、微软雅黑、楷体和仿宋，其他环境可使用 Fandol 字体。替换字体后分页可能变动。

Run Tectonic in the directory of each main file, or rerun XeLaTeX until references stabilize. Both editions share statement numbers. The compiled copies in this archive use the Windows CJK fonts. A Fandol fallback is included in the source configuration.

本版核对两版 52 个编号标签、16 条参考文献和每版 118 个 PDF 内部链接。文中有 13 个定理、10 个引理、7 个命题和 1 个推论，含对已有成果的整理与引述。导读已与参考程序比对 3,825 次查边和 2,367 组索引参数。

### 公开复算范围 / Reproducibility

在第四卷目录下用 Python 3.11 或更新版本运行以下命令。程序只用标准库。  
Run the following command in the Volume-IV directory with Python 3.11 or later. Only the standard library is required.

~~~text
python -B checks/finite.py
~~~

此程序从正文公式重算第 10 节两段有限证明，覆盖两读的 63 项、三读的 16,352 项，并核对三读首项 5499/21760。PDF 附录所述的完整核验包、内部专题稿和 Lean 研究档案未随本次书稿公开。定理 7.4 的一对相交定级不在此前独立复证范围内。

The script checks both finite ranges of Section 10 and the exact leading coefficient for three probes. The broader replay described in the PDF appendix uses separate local research archives. The public script covers the finite steps of the index proof only. SHA256SUMS covers the files inside the offline edition, excluding the manifest itself.

人工智能系统参与研究、写作、翻译与核验。未进行人类同行评审、全卷 Lean 形式化或系统性优先权调查。  
This working manuscript was prepared with AI assistance. It has not undergone human peer review, end-to-end Lean verification or a systematic priority review.
