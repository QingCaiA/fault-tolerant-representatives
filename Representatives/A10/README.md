# 逐点删边后整数配额的加权割障碍

给定一张简单二部图，允许每个点损失至多 $k$ 条边，删除由同一个边集实现。然后在两岸分别给每点指定 $[L,U]$ 内的整数度数，两边总和相等。问题是余图能否对所有这样的请求都含有相应的子图。本文在行度有缺额而列度不限时，证明两组参数下必定存在破坏该保证的删边集和请求。

固定 $l=1/4$。当 $\lambda\in[2/5,401/1000]$，上配额比例 $u=3/4-\lambda$ 已可产生障碍。当 $\lambda=9/20$，本文给出的上配额比例为 $1957/6360$。两者都包含端点，更高上限仍允许使用原请求。具体条件、有限规模误差及取整如下。这里不主张对 $u$ 给出了完整的必要充分条件。

## 1　有限图定理

简单二部图 $G$ 两岸各 $N$ 点，整数尺度 $m\ge1$。每行度数不超过 $m$，$\eta=1-|G|/(mN)>0$。用 $L=\lfloor lm\rfloor,U=\lfloor um\rfloor,k=\lfloor\lambda m\rfloor$。记 $K_k(A,W)$ 为矩形内两端各点至多删 $k$ 条时的实际最大删量。设
$$
 Q_{L,U}(A,W)=U\min(|A|,|W|)-L(N-\max(|A|,|W|)),\qquad
 \mathcal E=\frac{2\sqrt{\lambda m}+3}{m}+\frac{2}{\sqrt N}.
$$

**定理 1。** 下表两组参数各有一个矩形满足
$$
 \frac{Q_{L,U}(A,W)-|G[A,W]|+K_k(A,W)}{mN}
 >\frac{\eta}{1000}-\mathcal E . \tag{1}
$$

|组|$\lambda$|$u$|行入选率 $x$|
|---|---|---|---|
|甲|$2/5\le\lambda\le401/1000$|$3/4-\lambda$|$1/2$|
|乙|$9/20$|$1957/6360$|$30/53$|

因而每行度数至多 $(1-\varepsilon)m$ 时，固定 $\varepsilon>0$ 后所有充分大的 $m,N$ 均有严格亏缺割。上配额增大仍可用原来的配额。两组都满足
$$
 r=u+\lambda=x+\frac l x-l,\quad b=\lambda/x,\quad \Delta=u-l,\quad
 1/2\le x\le 3/5.
$$
当配额在边界时，均匀的 $x$ 行和 $x$ 列仅在每行每列都能删足的理想情况下刚好打平。下面让列有不同入选概率，用删除网络本身控制无法同时删足的情形。

## 2　分数试验和一次加权极值

下文行列数除以 $N$，边数除以 $mN$，$e(T,W)$ 为归一化原边数。给行列概率 $p_i,q_j$，均值为 $x',y$，使用分数删量
$$
 0\le z_{ij}\le G_{ij}p_iq_j,\quad \sum_j z_{ij}\le\lambda m p_i,\quad
 \sum_i z_{ij}\le\lambda m q_j.
$$
最大分数亏缺为在上述约束中最大化
$$
 u\min(x',y)-l(1-\max(x',y))-\frac1{mN}\sum_{ij}(G_{ij}p_iq_j-z_{ij}).\tag{2}
$$
设 $\tau=\eta/1000$。反设所有指示向量试验以及所有 $p_i=x$、$q_j$ 任意的试验均至多 $\tau$。

对指示向量，行列集 $T,W$ 的补为 $S,C$，用小写 $t,w,s,c$ 记四个比例。写 $\delta=t+w-1,\ v=\min(s,c)$。需求为 $Q=u\delta+\Delta v$。行、列容量用 $\lambda m$，中间边容量一。最大可删量等于
$$
 K(T,W)=\min_{T'\subseteq T,\ W'\subseteq W}
  \big[\lambda(\delta-\delta')+e(T',W')\big]. \tag{3}
$$
源侧放 $T'$ 和 $W\setminus W'$ 即得到各割。有限实流可行集紧，最大流残余网络的可达集给出等值割。

**加权极值。** 令 $a=\lambda\Delta/u$。在全部矩形中最大化
$$
 \lambda\delta+a v-e(T,W)=(\lambda/u) Q-e(T,W). \tag{4}
$$
内矩形有 $v'\ge v$，故 (3) 中每项均至少为这个最大点的边数。取内矩形等于自身得 $K=e$。反设迫使该点 $Q\le\tau$，故 (4) 最大值至多 $2\tau$，用到 $\lambda/u\le2$。把全局上界代入任意 (3)，得 $K\ge\lambda\delta+a v-2\tau$。再用 $e\ge Q+K-\tau$ 得
$$
 e(T,W)\ge r\delta+H v-3\tau,\qquad H=\frac{r\Delta}{u}. \tag{5}
$$
这里允许 $\delta<0$。当 $\lambda>u$，$H$ 严格大于 $2\Delta$。这个系数来自把整个需求按 $\lambda/u$ 加权，免去分段迭代。

## 3　超过半数的行抽样及两种偏差

现在令 $p_i=x$。写 $d_j$ 为列度除以 $m$，$d_{T,j}$ 只计来自 $T$ 的边。对列函数 $g$ 写 $g(W)=\sum_{j\in W}g_j/N$，全列集为 $\Omega$。给定源侧行 $T$，逐列选割的较便宜一侧，最小保留量为下式。对于固定源侧行集 $T$，每列对最小割的贡献是 $q_j\min(\lambda m,xm d_{T,j})$，再加上行端的 $\lambda xm|S|$，用总分数边量减去该割容量并最大化即得
$$
 x\max_S\{\mathbb E_j q_j g_{S,j}-\lambda s\},\qquad
 g_{S,j}=d_j-\min(b,d_{T,j})=\max(d_j-b,d_{S,j}).
$$
需求为 $(u+l)x-l+\min_{\theta\in\{l,u\}}\theta(y-x)$。用 $r=x+l/x-l$，最佳亏缺除以 $x^2$ 后为
$$
 \max_{0\le q\le1}\min_{S,\ h\in\{l/x,u/x\}}
 \left[1-b-h+bs+\frac1x\mathbb E_j q_j(h-g_{S,j})\right]. \tag{6}
$$
反设给出有限混合 $(S,h)$ 使所有 $q$ 的收益至多 $4\tau$。确实，把每个纯选择的收益列成向量，$q$ 的像为紧凸集。它不交于所有坐标至少 $4\tau+\epsilon$ 的闭象限。最近点连线给出分离方向，因象限向各正坐标无界，法向各坐标可取非负，除以坐标和即为混合。让 $\epsilon$ 下降到零并取子列。混合后只用 $h$ 的均值，仍记 $h$。

每份割取 $W=\{j:d_{T,j}\le b\}$，$C=\Omega\setminus W$，记
$$
 f_0=b(t-c)-e(T,W),\qquad f=f_0-4\tau,\qquad
 g_S(\Omega)=1-b+bs+f_0-\eta.
$$
最后的等式直接逐列求和。用 $\bar g=\mathbb E g_S$，其中 $\mathbb E$ 只对混合取平均。置
$$
 D_+=\mathbb E_j(\bar g_j-h)_+,\qquad D_-=\mathbb E_j(h-\bar g_j)_+,\qquad
 R=\tfrac32(\eta+D_+)+D_-.
$$
对混合逐个最大化 $q_j$ 后，收益为 $\eta+D_+ +(1/x-1)D_- - \mathbb E f_0$。这里不能按 $x=1/2$ 把两个偏差等权。记 $F_0=\mathbb E f_0$。由 $1/x-1\ge2/3$ 以及 $\bar g(\Omega)=h+D_+-D_-$，
$$
 F_0\ge2R/3-4\tau,\qquad b\,\mathbb E t\ge1-h-4\tau . \tag{7}
$$
取下表的 $B,d,D$，用 $\beta=1-B$。字母 $D$ 在本证明中仅指表内系数，与原图无关。
 
|组|$B$|$d$|$D$|$h$ 所在区间|
|---|---|---|---|---|
|甲|$401/500$|$13/250$|$263/1000$|$[2/5,7/10]$|
|乙|$159/200$|$3/80$|$179/1000$|$[11/25,11/20]$|

两组 $b\le B$。令 $z=(1-h)/B$，则 $\mathbb E t\ge z-6\tau$。

## 4　两类割的联合约束

由 (5)、$e\ge0$ 同时得到
$$
 f\le d\delta-(D-d)v. \tag{8}
$$
详细核对如下。甲组 $4/5\le b\le401/500,\ H\ge2127/10000$，后式在最小 $u=349/1000$ 处直接计算。乙组 $b=159/200$，$H=1768573/12446520$。两组均有 $b-r\le d$ 与 $H\ge D-d$。若 $\delta\ge0$ 即得。若 $-v/2\le\delta<0$，还需 $H-(D-d)\ge(d-b+r)/2$，两组仍满足。若 $\delta<-v/2$，用 $f\le b\delta$ 及 $(b-d)/2\ge D-d$ 即可。

对任意这份割，行度上界给出
$$
 d(W)\le bw+(1-b)s-f_0,\qquad
 d(C)-bc\ge(1-b)t+f_0-\eta,
$$
其中 $d(W),d(C)$ 是列度求和。又每个别的响应在 $C$ 上至少为 $d(C)-bc$，故
$$
 f+\beta t\le hc+2R/3 .\tag{9}
$$
按 $s\le c$ 分为早类和其余的晚类。早类 $f+D s\le d w$，晚类 $f+D c\le d t$。令 $n_h=\beta D-d h>0$，晚类用 $h$ 倍后一式加 $D$ 倍 (9) 得
$$
 (h+D)f+n_h t\le 2D R/3 .
$$

早、晚类的期望都带指示量，不另归一。写 $P=\mathbb E_{\rm 早}1,\ X=\mathbb E_{\rm 早}w,\ J=\mathbb E_{\rm 早}s,\ F=\mathbb E_{\rm 早}f,\ Y=\mathbb E_{\rm 晚}t$。求和得
$$
 \begin{aligned}
 F+DJ&\le dX,\qquad Y\ge z-P+J-6\tau,\\
 (h+D)(F_0-4\tau-F)+n_hY&\le(1-P)2DR/3,\\
 F+\beta(P-J)&\le h(P-X)+PR .
 \end{aligned}\tag{10}
$$

还需一道交叉计数。固定早类的一份 $W$，其余每份早类响应都在同一补集 $C$ 上至少支付 $d(C)-bc$。因此全部早类在 $W$ 上的响应不超过
$$
 P(1-b-\eta+4\tau)+bJ+F-P[(1-b)(1-s)+f+4\tau-\eta]
 = bJ+F+P((1-b)s-f).
$$
晚类至多贡献 $(1-P)d(W)$。用 $hw\le\bar g(W)+D_-$、$D_-\le R$，对固定早类再求和，得到
$$
 hX+F-(1-b)J-(1-P)bX\le P(bJ+F+R). \tag{11}
$$
这里对同一列子集逐份计算响应，未假定两份割的列集相同。

## 5　严格矛盾和可复算代数

从 (7)、(10)、$1000\tau\le R$ 得
$$
 n_hY\le(h+D)(F-R/3)-6n_h\tau .
$$
确实 $(h+D)(R/3-8\tau)\ge 2DR/3+6n_h\tau$，两组分别用 $h$ 下界即可。故 $F\ge R/3$，$X\ge J$。定义
$$
 A=B(X-J)-F-R,\quad B'=(B-h)X+\beta J-F,\quad
 C'=hX+F-\beta J-R,\quad E=(h+D)(F-R/3)-n_hJ.
$$
将 (11) 中的 $(1-P)b(X-J)$ 用 $B$ 放宽，配合 (10) 得
$$
 PA\le B',\qquad C'\le(h-\beta)P,\qquad n_h(z-P)\le E.
$$
由 $dX\ge DJ+F,F\ge R/3,R>0$ 得 $A,C',zA-B'>0$。为逐项核对此处正性，可先代入 $F=V+R/3$ 与 $X=(DJ+F+Z)/d$，其中 $V,Z\ge0$。最后一项的展开是 $\beta X-(1-h+\beta)J+(1-z)F-zR$，代入上下界各系数即可核对。于是 $B'\ge0,z>P$，再用 $P(zA-B')\le B'(z-P)$，推出
$$
 \mathcal P=n_h(zA-B')C'-B'(h-\beta)E\le0 .\tag{12}
$$

相反，令 $V=F-R/3,\ R'=R/3,\ Z=dX-DJ-F$，全非负且 $R'>0$。把 (12) 左端写成 $J,V,R',Z$ 的二次式，系数是 $h$ 的至多三次多项式。在甲组把 $h$ 区间于 $53/100$ 分成两段，乙组直接用全段。每段 $[a,c]$ 用 $t=(h-a)/(c-a)$ 写成
$$
 (1-t)^3 Q_0+3(1-t)^2t Q_1+3(1-t)t^2 Q_2+t^3Q_3.
$$
每个 $Q_i$ 除 $JV$ 项外系数全正。若 $JV$ 系数为 $-g<0$，扣除 $g(J-V)^2/2$ 后所有系数非负且 $R'^2$ 系数仍正。因此 $\mathcal P>0$，矛盾。[有理数复算](coefficients.py) 用三次插值核对每个系数的符号，同时对区间端点复核消元前的严格不等式。

## 6　还原整数攻击

故至少一种分数试验的 (2) 严格大于 $\tau$。按概率独立抽行、列。两点都入选时，另用独立随机数以 $z_{ij}/(p_iq_j)$ 尝试删掉关联，分母为零则跳过。给定一行入选，该行各次尝试独立，均值之和与方差之和均不超过 $\lambda m$，对列同理。每点超出 $k$ 条的期望至多 $\sqrt{\lambda m}+1$。先逐行撤销多删边，再逐列撤销，期望增回量至多 $2N(\sqrt{\lambda m}+1)$。两侧样本比例各自期望绝对偏差至多 $1/(2\sqrt N)$。需求对两坐标的偏差最多放大两倍，向下取整上限损失至多 $1/m$，向下取整下限无害。合并得 (1)，用实际最大删量只会提高亏缺。

若 $|A|\le|W|$，给 $A$ 内全部行和 $W$ 内任意 $|A|$ 列赋 $U$，其他点赋 $L$，反方向交换角色。总量相同，需求 $a(A)+b(W)-T=Q_{L,U}$。在矩形内用容量 $k,1,k$ 整数增广，取得同时符合两侧限额的删单。任何可行应答至少在矩形中选出 $Q_{L,U}$ 条。于是正亏缺就是失败证书。可穷举矩形并输出第一份，未主张多项式时间。


## 7　适用边界与核验

当 $m,N$ 增大且 $\mathcal E=o(\eta)$，式 (1) 给出严格正亏缺。特别地，固定正比例行度缺额满足此条件。$\lambda=9/20,\ u=3/10$ 的组合在任意小正缺额下未由本证明覆盖。证明中的 $x=30/53$ 依赖参数等式 $u+\lambda=x+l/x-l$，直接把 $u$ 改小会在第 (6) 式中损失与缺额无关的常数。这里不从某个矩形的边数直接扣除理论最大删额，实际可同时删除的数量由式 (3) 求出。

[Csaba 对高最小度二部图的正则生成子图研究](https://www.math.u-szeged.hu/~csaba/cikkek/fesz-reg.pdf) 从两侧高最小度保证正则因子。[一般因子的度数表模型](https://arxiv.org/abs/1106.3527) 询问是否存在满足各点许可度数表的子图。本文要否定的是先受逐点删除、再实现每张等总量配额表的统一保证。割上的需求为给定矩形可达到的最大值，由第 6 节的显式配额达到。

用 Python 3.11 标准库执行以下命令，保持断言启用。

~~~text
python -B -X utf8 coefficients.py
~~~

程序对 $J,V,R',Z$ 的单位向量和两两相加的向量求值，取得齐次二次式的十个系数。每个系数视为 $h$ 的三次以下多项式，在四个等距点插值得到四个 Bernstein 系数，并在五个点复核恒等式。三个闭区间覆盖两组参数。程序只验证有理数代数，其余推理见正文。
