# Resource Allocation and Matching II

**Joint feasibility, capacity structure and optimal composition**  
QingCaiA · Working manuscript v0.1 · January 2027

[English manuscript · 64 pages](volume-ii.pdf) · [中文全稿 · 61 页](volume-ii-zh.pdf) · [阅读路线与核验记录](阅读路线与核验记录.md)

Three workers need distinct slots in five job classes. If the list of candidates can be specified freely, the worst case under one failure requires 25 stored assignments. If the candidates are all the matchings of one eligibility graph and only the first worker's edges carry names, the corresponding worst case is 22. The opening example has 264 matchings. Section 4 asks which of the 22-row tables can also meet every individual and pair budget.

| Sections | Question |
| --- | --- |
| 1–4 | How does a common eligibility graph change the storage bound? |
| 5–8 | Which local choices can be made simultaneously across blocks? |
| 9–10 | When can two complete assignments survive every single failure? |

## 中文导读

从第 1 节的十三个槽读起，再看第 4.3 节怎样只改一行，就把两名工人需要存储的槽号数从 6 和 4 变为 5 和 5。若关心计算复杂度，可先试第 10 节的七条边小图。

[下载第二卷离线包](https://github.com/QingCaiA/fault-tolerant-representatives/raw/refs/heads/main/Volume-II/Resource-Allocation-and-Matching-II-v0.1.zip)，解压后在浏览器中打开 [互动导读](导读-同一张表的预算.html)。导读可离线运行。两份 PDF 应与导读放在同一个目录，以便从实例跳到正文。

[第 4 节的独立证明](第4节-三人匹配六项预算证明.md) · [第一卷固定版本](https://github.com/QingCaiA/fault-tolerant-representatives/tree/dda0cc04a4ef590f77b7728877fc2c3f60bd7c14/Volume-I)

## Verification

Run the five programs from this directory using Python 3.11 with assertions enabled. They use the standard library.

```text
python checks/anchor.py
python checks/capacity.py
python checks/exchange.py
python checks/tree.py
python checks/two_plans.py
```

The enumeration in Section 5 supports the classification on four and six vertices. Section 8 uses enumeration for the four-slot repair lower bound with two specified budgets. The other examples check finite instances. See the [recorded results](阅读路线与核验记录.md) and [file checksums](SHA256SUMS).

To build the PDFs, run `tectonic volume-ii.tex` in [tex](tex/) and `tectonic volume-ii-zh.tex` in [tex/zh](tex/zh/). The Chinese edition uses xeCJK. The two editions share statement numbers and have independent pagination.

AI systems assisted with research, drafting, translation and checks. This working manuscript has not undergone human peer review or a systematic priority search. The complete volume has not been formalized in Lean.
