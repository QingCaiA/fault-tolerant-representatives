# 资源分配与匹配　·　Resource Allocation and Matching

**QingCaiA　｜　四卷修订本 0.3　｜　January 2027**

从 [四卷书架](index.html) 打开各卷 PDF、双语主题索引及配套导读。全部解压后，可在本地浏览器阅读，无需网络。合订本第 2、3 页是总目录和跨卷对读。在合订本正文中点击外侧页码回到本卷目录，点击内侧书名回到总目录。交互方式取决于阅读器。

Open [the offline catalogue](index.html) after extracting the archive. The collected editions have a general contents page and a paired reading guide. Select a page number in the main text to return to the volume contents, or the title in the footer for the general contents.

| 卷 | 中文单卷 | English | 阅读辅助 | 定位表 |
|---|---|---|---|---|
| I | [代表族、联合可行性与最优压缩](V1/volume-zh.pdf) | [Representative Families, Joint Feasibility and Optimal Compression](V1/volume.pdf) | [中文导读](V1/guide-zh.pdf) | [I](V1/evidence/concordance.md) |
| II | [联合可行性、容量结构与最优组合](V2/volume-ii-zh.pdf) | [Joint Feasibility, Capacity Structure and Optimal Composition](V2/volume-ii.pdf) | [岗位与预算](V2/guide.html) | [II](V2/evidence/concordance.md) |
| III | [统计代表、在线策略与动态系统](V3/volume-iii-zh.pdf) | [Statistical Representatives, Online Strategies and Dynamical Systems](V3/volume-iii.pdf) | [历史与统计](V3/guide.html) | [III](V3/evidence/concordance.md) |
| IV | [无限系统、有效恢复与计算复杂度](V4/volume-iv-zh.pdf) | [Infinite Systems, Effective Recovery and Computational Complexity](V4/volume-iv.pdf) | [指定词与回读](V4/guide.html) | [IV](V4/evidence/concordance.md) |

[中文合订本](RAM-zh.pdf)　·　[Collected English edition](RAM-en.pdf)　·　[编校与核验说明](NOTES.md)

## 修改与重排 / Editing and building

各卷 V1 到 V4 的 tex 目录存放英文版，tex/zh 存放中文版。两种语言的源码独立。修改正文后，宜同步校订另一版。英文主文件依次为 volume.tex、volume-ii.tex、volume-iii.tex、volume-iv.tex，中文在相应文件名后缀前增加 -zh。卷一 prologue.tex 是四卷总论。front.tex 生成封面与卷首说明，subject.tex 生成索引。封面和正文示意图使用矢量图元。合订本四页总导引和链接由 collect.py 生成。

The main files are in V1 through V4 under tex, with an independent Chinese source tree in tex/zh. Edit both trees when changing a theorem. The collection script regenerates the four navigation pages and resolves individual book links inside the combined PDF.

在解压后的根目录用 Python 3.11 以上版本运行。Tectonic 须可从 PATH 调用。默认构建命令会改写包内的单卷 PDF，建议保留一份原始压缩包。已填充 Tectonic 本机缓存时可加 --cached。单独排一卷时，可在相应源码目录直接对主文件运行 Tectonic。合订另需 pypdf 6.21.4、ReportLab、Windows 的微软雅黑常规体和粗体。系统字体不随书分发。其他环境的分页可能不同。页码变动时须另行更新静态 HTML 和对照表。

Run the first command for the volumes and the second for the complete set. These commands replace PDFs in the unpacked copy. The Windows build used Tectonic 0.17.0 with system fonts. For collection, install pypdf 6.21.4 and ReportLab and make Microsoft YaHei regular and bold available to collect.py. A changed layout requires updating the static guide links and concordances.

~~~powershell
python -B -X utf8 build.py
python -B -X utf8 build.py --collect
~~~

## 数学复算 / Reproduction

所有 Python 数学复算只需标准库，不要关闭断言。第一条命令运行四卷的有限检查，第二条还从空目录重建卷四 Lean 模块。自行替换本机 Lean 4.36.0 路径。各卷 evidence 目录内保存本次记录。检查算法的有限输入与纸笔证明覆盖的范围见各卷计算附录或来源说明。

The first command replays all finite checks with the standard library. The second also rebuilds Volume IV's Lean modules. Replace the example path with the location of Lean 4.36.0. Keep assertions enabled. The saved outputs in evidence cover the stated computations only.

~~~powershell
python -B -X utf8 verify.py
python -B -X utf8 verify.py --lean "C:\path\to\lean.exe"
~~~

SHA256SUMS 给出本包其余文件的校验值。内容改动后原校验值将不再适用。V4 中保留了原有软件许可文件。此版本供编校、研究与复核使用。未分配 ISBN 或新 DOI。

SHA256SUMS covers the other archive entries. The existing software licence in V4 is retained. No ISBN or new DOI has been assigned to this revision.
