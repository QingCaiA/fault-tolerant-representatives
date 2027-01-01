# Resource Allocation and Matching I

**Representative families, joint feasibility and optimal compression**

QingCaiA · First edition · January 2027

[English manuscript](volume.pdf) · [中文全译本](volume-zh.pdf) · [五页导读](guide-zh.pdf) · [Review and checks / 审查与核验](Review.md)

Two clinics can rely on any two of four suppliers. A single supplier may be unavailable tomorrow. If the dispatcher stores the first available pair for each contingency, three pairs must be kept. Coordinating the choices takes only two. Put prices on the pairs, or ask for the total mass of surviving answers, and the question changes.

The volume follows this distinction from finite menus to a network problem with one shared failure. Sections 2 and 3 construct cost-preserving tables. Sections 4–6 ask when the same table can meet local budgets and global minima. Sections 7 and 8 study exact totals, recovery and the limits of advance planning. The two language editions share statement and equation numbers. Page numbers are independent.

两家诊所要在故障揭晓前备好方案。事先协调能少存一份，但如果每次还得选最便宜的一份，或者要算出全部可行安排的总权重，答案会怎样变化？初读可先翻五页导读，再读第 4 节的六格例子和第 7 节两次出现的 143。中文全译本包含八节正文、全部证明、图表与参考文献。各节使用的假设以该节为准。

## Reproduce the finite checks

Use Python 3.11 with assertions enabled. These scripts use the standard library and no network connection. Run from this directory.

```text
python checks/check_menus.py
python checks/check_joint.py
python checks/check_routing.py
```

The menu check enumerates minimal move sets for ten parameters, compares two advance tie orders and tests four boards under all 36,457 relevant failure sets. The other checks cover the rectangular budget example, the four-center matching tree, the ladder and small directed routing instances. The 128 routing tests concern two positions. These are finite checks. The general results rely on the written proofs.

## Build from source

Compile with a current XeLaTeX installation or Tectonic. For XeLaTeX, repeat until cross-references stabilize. Chinese sources use xeCJK, with SimSun and Microsoft YaHei on Windows and Fandol as the fallback. Run each build from the indicated source directory.

```text
cd tex
tectonic volume.tex
tectonic guide-zh.tex
cd zh
tectonic volume-zh.tex
```

## Companion reports

The [collection of 24 notes](https://github.com/QingCaiA/fault-tolerant-representatives/tree/484a13384fad983b38a24bc2ea2b9ba107be6ae5/Representatives) and [single-failure circulation report](https://github.com/QingCaiA/single-failure-circulations/tree/c7d34d4089ceb7e6b7929408f3adf7399dbd334d/SingleFailure) are earlier, separately versioned sources. The book gives its own statements, proofs and restrictions. AI systems assisted with the research, drafting, translation and review. There has been no human peer review or exhaustive determination of priority.
