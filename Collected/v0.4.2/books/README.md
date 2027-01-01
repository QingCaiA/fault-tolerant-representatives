# 资源分配与匹配　·　Resource Allocation and Matching

**QingCaiA　｜　四卷修订本 0.4.2　｜　January 2027**

从 [四卷书架](index.html) 打开各卷 PDF、双语主题索引及配套导读。全部解压后，可在本地浏览器阅读，无需网络。合订本第 2、3 页是总目录和跨卷对读。在合订本正文中点击外侧页码回到本卷目录，点击内侧记号查看本节符号。合订本第 5、6 页可跨卷查义。交互方式取决于阅读器。

Open [the offline catalogue](index.html) after extracting the archive. The collected editions have a general contents page and a paired reading guide. Select a page number in the main text to return to the volume contents, or the notation in the footer for local definitions. Pages 5 and 6 give a cross-volume key.

| 卷 | 中文单卷 | English | 阅读辅助 | 定位表 |
|---|---|---|---|---|
| I | [代表族、联合可行性与最优压缩](V1/volume-zh.pdf) | [Representative Families, Joint Feasibility and Optimal Compression](V1/volume.pdf) | [中文导读](V1/guide-zh.pdf) | [I](V1/evidence/concordance.md) |
| II | [联合可行性、容量结构与最优组合](V2/volume-ii-zh.pdf) | [Joint Feasibility, Capacity Structure and Optimal Composition](V2/volume-ii.pdf) | [岗位与预算](V2/guide.html) | [II](V2/evidence/concordance.md) |
| III | [统计代表、在线策略与动态系统](V3/volume-iii-zh.pdf) | [Statistical Representatives, Online Strategies and Dynamical Systems](V3/volume-iii.pdf) | [历史与统计](V3/guide.html) | [III](V3/evidence/concordance.md) |
| IV | [无限系统、有效恢复与计算复杂度](V4/volume-iv-zh.pdf) | [Infinite Systems, Effective Recovery and Computational Complexity](V4/volume-iv.pdf) | [指定词与回读](V4/guide.html) | [IV](V4/evidence/concordance.md) |

[中文合订本](RAM-zh.pdf)　·　[Collected English edition](RAM-en.pdf)　·　[编校与核验说明](NOTES.md)

[研究增补与取舍 / Recent results](Research.md) · [双语符号速查 / Symbol finder](symbols.html)

## 四卷终章 / Epilogue
[中文独立阅读本](V4/epilogue-zh.pdf) · [English reading copy](V4/epilogue.pdf) · [章节位置与核验证据 / Revision notes](NOTES.md)

终章在卷四第 11 节后、附录 A 前。两种语言的独立阅读本与第四卷使用同一份正文源码，页码单独编排。独立阅读本从题页数起第 2 页进入终章。正文从 E.1 的五行例读起。
The epilogue follows Section 11 of Volume IV. The reading copies use the same text with independent pagination. Begin with the five orders in E.1.

## 修改与重排 / Editing and building

各卷 V1 到 V4 的 tex 目录存放英文版，tex/zh 存放中文版。两种语言的源码独立。修改正文后，宜同步校订另一版。英文主文件依次为 volume.tex、volume-ii.tex、volume-iii.tex、volume-iv.tex，中文在相应文件名后缀前增加 -zh。卷一 prologue.tex 是四卷总论。front.tex 生成封面与卷首说明，subject.tex 生成索引。封面和正文示意图使用矢量图元。合订本六页总导引和链接由 collect.py 生成。

The main files are in V1 through V4 under tex, with an independent Chinese source tree in tex/zh. Edit both trees when changing a theorem. The collection script regenerates the six navigation pages and resolves individual book links inside the combined PDF.

在解压后的根目录用 Python 3.11 以上版本运行。Tectonic 须可从 PATH 调用。默认构建命令会改写包内的单卷、独立终章和中文导读 PDF，建议保留一份原始压缩包。已填充 Tectonic 本机缓存时可加 --cached。单独排一卷时，可在相应源码目录直接对主文件运行 Tectonic。合订另需 pypdf 6.21.4、ReportLab、Windows 的微软雅黑常规体和粗体。系统字体不随书分发。其他环境的分页可能不同。页码变动时须另行更新静态 HTML 和对照表。

Run the first command for the volumes and the second for the complete set. These commands replace PDFs in the unpacked copy. The Windows build used Tectonic 0.17.0 with system fonts. For collection, install pypdf 6.21.4 and ReportLab and make Microsoft YaHei regular and bold available to collect.py. A changed layout requires updating the static guide links and concordances.

~~~powershell
python -B -X utf8 build.py
python -B -X utf8 build.py --collect
~~~

## 验证入口 / Reproducing the checks

请在刚解压的源码包根目录运行，使用 Python 3.11 或以上，保留断言。数学核验仅需 Python 标准库。第一条先核对交付文件的 SHA-256，再依次运行各卷、专题、终章及独立复核。第二条只运行增量复算和审稿复核。

Run from an unpacked copy with Python 3.11 or later, assertions enabled. The numerical checks need only the standard library. The first command verifies the release manifest and runs the complete Python suite. The second runs the review checks alone.

~~~powershell
python -B -X utf8 verify.py --integrity
if ($LASTEXITCODE -ne 0) {throw '核验未通过'}
python -B -X utf8 verify.py --review-only
if ($LASTEXITCODE -ne 0) {throw '独立复核未通过'}
~~~

卷四旧有模块用 Lean 4.36.0，终章与卷二增补共 22 个模块用 Lean 4.19.0。把参数换成本机可执行文件路径。仅有其中一套工具链时可只传对应的一项。去掉 --formal-only 即在同一入口同时运行 Python 和 Lean。
Two Lean versions are used. Supply the executable paths for the desired toolchains. Omitting --formal-only includes the numerical checks.

~~~powershell
python -B -X utf8 verify.py --formal-only --lean 'C:\Lean-4.36.0\bin\lean.exe' --lean-epilogue 'C:\Lean-4.19.0\bin\lean.exe'
if ($LASTEXITCODE -ne 0) {throw 'Lean 核验未通过'}
~~~

[独立复核说明 / Review checks](Checks/Review/README.md) · [形式化边界 / Lean coverage](Checks/Formal/README.md) · [复核输出](Checks/logs/Review.txt) · [终章公理清单](Checks/logs/E-Lean.txt) · [各实例字母数](Checks/logs/Alphabet.txt)

**实际通信预算。** 若 copies 为 $k>0$，完整原号是基础编号和副本号 $j$。右站可见 $j$，实际发送 $r+Rj$，其中 $0\le r<R$。输入 budget 的第二格 $R$ 为基础字母数，实际右站字母数 $L_2=R2^k$。副本号固定地址前三位之后的 $k$ 位，因而实存表必须在同一块中。要求 $R$ 至少等于不同基础右投影数，复制字段和新增节点的投影限额宽松。基础例 $k=0$。large.json 中 $k=64$，$R=2$，故 $L_2=2^{65}$。

**Actual alphabet.** For copies equal to $k>0$, the right station observes the block number $j$. An identifier has both a base ID and a block number. A right message is $r+Rj$ with $0\le r<R$. The second budget entry counts base symbols. The actual alphabet has $R2^k$ symbols. Blocks fix the $k$ bits after the three-bit address prefix, forcing a common block. Here $R$ covers all distinct base right projections and the extra projection caps are nonbinding. Basic cases use $k=0$.

~~~powershell
python -B -X utf8 Checks/E/budget.py Checks/E/inputs/large.json
python -B -X utf8 Checks/E/check.py Checks/E/inputs/fiveX.json Checks/E/answers/fiveX.json --shortest
python -B -X utf8 Checks/E/check.py Checks/E/inputs/fiveY.json Checks/E/answers/fiveY.json --shortest
python -B -X utf8 Checks/E/check.py Checks/E/inputs/nine.json Checks/E/answers/nine.json --shortest
~~~

独立检查器可能重做枚举。否答不凭一个标记接受。默认验证不覆盖原件。--save 会更新日志，重建和更新日志都可能改变散列。发行散列只核对初始解压内容。核验资料见各卷 evidence、Checks/logs 和 validation.json。卷四的原软件许可保留。本书沿用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)，卷四的 [MIT 软件许可](V4/LICENSE-T2) 随原文件保留。

The checker can repeat exhaustive search to establish infeasibility or minimality. Running with --save replaces logs. Rebuilding or changing the logs can invalidate the original manifest. Inspect the supplied evidence folders, Checks/logs and validation.json. The monograph is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original [MIT software licence](V4/LICENSE-T2) in Volume IV is preserved.
