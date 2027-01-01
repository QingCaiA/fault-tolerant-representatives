# Review, provenance and reproducibility

This edition was checked in separate GPT-6.3 ASTRA sessions with fresh contexts for the mathematical reviews and the literature search. Two reviewers read complementary sections, followed by a bilingual consistency pass. The readers were AI systems. This process is not a substitute for human peer review. It cannot establish priority.

## Corrections made during review

- **Section 3.** The sharpness example fixes the scalar data at one cut while allowing independently realized menus. The claim about 136 first optima minimizes over orders fixed in advance. An added example exhibits orders with four and five distinct answers on the same input. The cost of the four bits 0101 is six, while that of 1010 is four.
- **Section 4.** The common-column inference requires one independent set on the left. The tree construction attains the group and parent charges and respects the vertex budgets.
- **Sections 5 and 6.** Equivalent demands are identified before layering. The forbidden graph is taken over the full resource set. All filler records in the scheduling model must be unmarked and service-free. The one-cycle bound needs each leaf budget to accommodate its own minimum. The complexity claim uses explicit scheduling or pairing menus with checkable structure. A supplied shortest table is local.
- **Sections 7 and 8.** The two counts of 143 come from distinct requirements. Every nonalternating ladder matching is identified by its exact service set. The binary-tree example assumes all leaves are at the same depth. Its storage accounting excludes access to the original input.

## Closest comparisons

The search covered public journal pages, conference papers, author manuscripts, preprints and a thesis. Queries used public topic names. We examined set pairs, representative families, covering arrays, disjoint paths, survivable network design, integer decomposition, graph balance, positive subsampling and inverse subtraction games. The following comparisons are especially important when interpreting the results.

| Existing work | Relation to the volume |
| --- | --- |
| [Groenland et al., Section 3](https://arxiv.org/pdf/2312.03859#page=10) and [Fomin et al.](https://arxiv.org/abs/1304.4626) | Matrix representativity and weighted families provide starting points. Sections 1–3 specify which menus, costs, identities and budgets may vary. |
| [Sarkar and Colbourn, Section 3.3](https://arxiv.org/pdf/1606.06730#page=13) | Conflict coloring for partial assignments is an established device. Section 4 also charges distinct left projections under common constraints. |
| [Survivable paths in multilayer networks](https://www.mit.edu/~modiano/papers/CV_C_148.pdf) | A shared physical fault can affect several logical links. The leaf formula in Section 5 requires an encoding and recovery with a single marked arc per relevant name. |
| [Kaibel, Onn and Sarrabezolles, Sections 2–3](https://arxiv.org/pdf/1502.04301#page=3) | Integer decomposition and the last unit of a common intersection are precedents. The authors also discuss hardness with separate right-hand sides. In Section 6 every position at a given leaf uses the same menu. Two designated names must be avoided at equal or different positions. |
| [Piazzon, Sommariva and Vianello](https://arxiv.org/abs/1611.02065) | Positive subsampling gives the basic rank bound. Section 7 additionally requires minimizers on the same support or identifies indispensable rows under a specified test family. |
| [Alon's multipartite theorem, as stated in Theorem 3](https://arxiv.org/pdf/1209.3598#page=9) | The product bound follows from the classical inequality. Section 8 explains the oracle protocol, including unsuccessful calls, and gives a self-contained proof. |

## What the checks can establish

| Standalone check | Observed result |
| --- | --- |
| Menu enumeration | Ten values of the period parameter, from 3 to 12. For the four-board instance, 17,196 of 36,457 columns are feasible. A coordinated table of 98 attains the minimum cost in every such column. The tested advance order uses 136 rows. |
| Budgets and ladder | Two, three and four left slots give infeasibility, seven rows and four rows. The two signed four-center examples separate local counts from joint budgets. There are 144 ladder matchings, 2,816 feasible scenarios and 143 exact service classes. |
| Routing | Two markings on each of 64 directed graphs with two positions, testing 128 cases and 512 supported permutation instances. The separate ladder check examines 5,120 scenarios. |

The general lower bounds and reductions use the written proofs. The whole book has not been formalized in Lean. The tests do not verify arbitrary inputs. The literature search cannot rule out unindexed work, other languages, or results stated with different terminology.

## 中文说明

数学证明和文献对照由相互独立的 ASTRA 会话检查，修订后又做了双语终校。最重要的改动包括固定顺序的量词、局部预算下限、配对禁图的全集和复杂度定理的输入表示。文中明确区分既有方法、原专题结果和本卷的组织方式。三个复算程序只验证表中指定的有限实例。全卷没有统一的 Lean 形式化证明，也未经人类同行评审。检索范围不足以判定全球优先权。
