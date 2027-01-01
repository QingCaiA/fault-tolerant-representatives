# 资源分配与匹配 第三卷 · Resource Allocation and Matching III

**统计代表、在线策略与动态系统**  
**Statistical representatives, online strategies and dynamical systems**  
QingCaiA · 2027 年 1 月 · 双语工作稿 0.1 / Working manuscript 0.1

[中文 PDF · 84 页](volume-iii-zh.pdf)　·　[English PDF · 93 pages](volume-iii.pdf)　·　[离线互动导读 / Interactive guide](guide.html)　·　[双语编号对照](evidence/concordance.md)　·　[复算记录](evidence/replay.txt)

### 从哪一页读起

- 想先动手试一次，打开导读，把奇偶参数从 +1 拖到 −1。先禁 p₁，再换第二天的禁名。把 000 的原权改为一票，观察同为八行的两张表为什么胜负相反。
- 想看封面上的 62 行为什么变成 142 行，读第 4、5 节。两张表都通过同样的 16,095 个原情境。为赢第三天，撤去 42 行，换入 122 行，净增 80 行。
- 想看每份单射按一票计时会怎样，先读第 11、12 节，再读第 13 至 15 节。47 盘例的最短差额在 904 到 1,112 行之间，52 盘例在 894 到 1,122 行之间。只核对次日的精确增量为 1,008 行。计算附录给出的两张显式表也相差 1,008 行。完整协议下两个最短值的确数均未给出。
- 要从原图重建真实匹配，可直接看第 16 节的五色图。

### Reading routes

The interactive guide lets you change the original weight of 000, keep a first move fixed as tomorrow's request changes, and audit even a deleted history. Sections 4 and 5 explain the cover. The move from 62 to 142 rows replaces 42 rows with 122 others. Sections 11–15 study what changes when each original injection has unit weight. For the 47-board example the full gap is between 904 and 1,112. For 52 boards it is between 894 and 1,122. The exact increase of 1,008 applies to the second-day constraints alone. The two explicit tables also differ by 1,008, without a claim of optimality for those tables. Section 16 reconstructs matchings edge by edge.

### 目录 / Contents

下面是从封面数起的 PDF 页序。两版正文均从 PDF 第 5 页开始，印刷页码从 1 起算。  
Page numbers here count the cover. Printed page 1 is PDF page 5 in both editions.

| § | 中文 | PDF | English | PDF |
|---:|---|---:|---|---:|
| 1 | [五个人，三天班](volume-iii-zh.pdf#page=5) | 5 | [Five people, three days](volume-iii.pdf#page=5) | 5 |
| 2 | [把明天的选择写进今天的检验](volume-iii-zh.pdf#page=9) | 9 | [Testing today's choice against tomorrow](volume-iii.pdf#page=9) | 9 |
| 3 | [第九行买到了什么](volume-iii-zh.pdf#page=14) | 14 | [What does the ninth row buy?](volume-iii.pdf#page=14) | 14 |
| 4 | [七名菜单与统计方程](volume-iii-zh.pdf#page=17) | 17 | [A seven-name menu and its statistical equations](volume-iii.pdf#page=17) | 17 |
| 5 | [第三天的转折](volume-iii-zh.pdf#page=22) | 22 | [The turn on day three](volume-iii.pdf#page=22) | 22 |
| 6 | [保留动作与重放编号](volume-iii-zh.pdf#page=28) | 28 | [Replacing actions and replaying identifiers](volume-iii.pdf#page=29) | 29 |
| 7 | [开放所有合法单射以后](volume-iii-zh.pdf#page=33) | 33 | [When every legal injection is available](volume-iii.pdf#page=35) | 35 |
| 8 | [哪些占用能从原历史中分辨](volume-iii-zh.pdf#page=39) | 39 | [What can original histories distinguish?](volume-iii.pdf#page=42) | 42 |
| 9 | [多留一行，明天能少记多少？](volume-iii-zh.pdf#page=44) | 44 | [How much memory can one more row save?](volume-iii.pdf#page=48) | 48 |
| 10 | [谁还需要知道昨天发生了什么？](volume-iii-zh.pdf#page=51) | 51 | [Who else needs yesterday's history?](volume-iii.pdf#page=56) | 56 |
| 11 | [三盘名单为什么没有差额](volume-iii-zh.pdf#page=54) | 54 | [Why three lists leave no gap](volume-iii.pdf#page=59) | 59 |
| 12 | [十五盘重新按单射计数](volume-iii-zh.pdf#page=58) | 58 | [Counting injections on the same fifteen boards](volume-iii.pdf#page=64) | 64 |
| 13 | [每份单射计一次，仍会失去全部安全首选](volume-iii-zh.pdf#page=62) | 62 | [Unit weights can erase every safe opening](volume-iii.pdf#page=68) | 68 |
| 14 | [可接部分要多留多少行](volume-iii-zh.pdf#page=68) | 68 | [The extra rows among extendible occupancies](volume-iii.pdf#page=75) | 75 |
| 15 | [把开局的每一笔账补齐](volume-iii-zh.pdf#page=73) | 73 | [Balancing every opening account](volume-iii.pdf#page=81) | 81 |
| 16 | [从 6,720 份匹配中挑出 75 份](volume-iii-zh.pdf#page=78) | 78 | [Choosing 75 of 6,720 matchings](volume-iii.pdf#page=87) | 87 |

### 复算 / Verification

解压完整资料包，在本说明所在目录运行下列命令。使用 Python 3.11 或更高版本，标准库即可。请保留断言。  
Extract the archive and run this command from its root with Python 3.11 or later, standard library only, assertions enabled.

~~~text
python -B checks/replay.py
~~~

可在 \`checks/large\` 中按计算附录调用 \`variants.Table(47)\` 或 \`variants.Table(52)\`。每个数组元素是一个盘的全部可选名字。输出中 \`direct_joint_rows\` 是显式构造的行数。脚本检查有理数、局部矩阵、证书、计数和指定的策略分支，大规模原单射未逐一展开。15 盘的绝对秩与一般性定理请同时核读纸笔推导。

In \`checks/large\`, use \`variants.Table(47)\` or \`variants.Table(52)\` as described in the appendix. Each list of names belongs to one board. The field \`direct_joint_rows\` measures an explicit construction. The programs check exact arithmetic, local matrices, certificates, counts and selected strategies. Large menus are evaluated in groups. For global ranks and general results, read the proofs as well.

### 重新排版 / Rebuilding

英文主文件在 \`tex\` 中，中文主文件在 \`tex/zh\` 中。分别在对应目录运行以下命令。  
Run the first command in \`tex\` and the second in \`tex/zh\`. Tectonic uses XeTeX. The Chinese source selects Windows Chinese fonts or the Fandol fallback. Pagination can vary with fonts.

~~~text
tectonic volume-iii.tex
tectonic volume-iii-zh.tex
~~~

保持两份 PDF 与 guide.html 在同一目录，导读中即可直接打开两版书稿。SHA256SUMS 包含其余所有随书文件的校验值。  
Keep both PDFs beside guide.html for navigation. SHA256SUMS covers all other files in the archive.

本稿由人工智能系统协助研究、写作、翻译与核验。未做人类同行评审、全卷 Lean 形式化或系统性优先权调查。  
AI systems assisted with research, writing, translation and checks. No human peer review, end-to-end Lean verification or systematic priority review has been performed.
