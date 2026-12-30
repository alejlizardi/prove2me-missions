# Towers without rainbow cycles: the written proof

This proof was written by AI agents (Claude models) in December 2026. It has not been refereed; the Lean proof is the check. The case $j=1$ and the constant $c_0$ below are due to [Keevash, Mubayi, Sudakov and Verstraëte (2007)](https://people.maths.ox.ac.uk/keevash/papers/rainbow-turan-full-version.pdf), Proposition 1.6, who deduce $\limsup f(n)/(n\log_2 n)\ge c_0$ for the same $f$; see also [Alon, Bucić, Sauermann, Zakharov and Zamir](https://arxiv.org/abs/2309.04460), Observations 9.1 and 9.3.

## Conventions

All graphs are finite and simple. An edge colouring is proper if edges sharing a vertex have different colours. A cycle is rainbow if all its edges have different colours. The number $f(n)$ is the largest number of edges of an $n$-vertex graph that has some proper edge colouring without a rainbow cycle. Put $c_0=\dfrac{3}{2\log_2 6}=0.5802\ldots$

## Theorem

For every integer $j\ge1$, $f(2\cdot3^j)\ge(2j+1)\,3^j$. Hence
$$\limsup_{n\to\infty}\frac{f(n)}{n\log_2 n}\ge\frac{1}{\log_2 3}=0.6309\ldots>c_0,$$
and $f(18)\ge45>c_0\cdot18\cdot\log_2 18$.

## The construction

The graph $G_j$ has the vertices $(x,L)$ and $(x,R)$ with $x=(x_1,\dots,x_j)\in\mathbb Z_3^j$. There are $2j+1$ colours: $(1,s)$ with $s\in\{0,1,2\}$, and $(i,s)$ with $2\le i\le j$ and $s\in\{1,-1\}$. The colour $(i,s)$ joins $(x,L)$ to $(y,R)$, where
$$y_i=x_i+s,\qquad y_l=-x_l\ (l<i),\qquad y_l=x_l\ (l>i).$$
Each colour is a perfect matching between the two sides. For $j=1$ the graph is $K_{3,3}$ coloured by $\mathbb Z_3$. Call $i$ the *level* of the colour $(i,s)$ and $s$ its *shift*.

## Claim: no nonempty closed walk in $G_j$ has pairwise different colours

Suppose there is such a walk. Its length is even, because every step changes the side. Moving the starting point by one step along the closed walk, if necessary, we may assume that it starts in $L$. Then step $t$ ($t=1,2,\dots$) goes from $L$ to $R$ for odd $t$ and from $R$ to $L$ for even $t$. A step of colour $(i,s)$ adds $(-1)^{t-1}s$ to $x_i$, negates $x_l$ for $l<i$, and fixes $x_l$ for $l>i$; the inverse map negates the lower coordinates too.

**Step 1. Every level is used an even number of times, and at most twice.** Use downward induction for $i=j,\dots,2$. Suppose that every level above $i$ occurs an even number of times. If level $i$ occurred exactly once, coordinate $i$ would return as $x_i+e$ with $e=1$ or $e=-1$, since the number of negations by higher levels is even. The walk would not close. Level $i$ has only two colours, so it occurs $0$ or $2$ times. Finally, the total length is even, so level $1$ also occurs an even number of times. It has three colours, so it occurs $0$ or $2$ times.

**Step 2. Signs.** Fix a level $i$. By Step 1 the levels above $i$ occur an even number of times in total. So the change of coordinate $i$ along the walk is
$$\sum_{t}\ s_t\,(-1)^{t-1}(-1)^{h_t},$$
where $t$ runs over the steps of level $i$, $s_t$ is the shift of step $t$, and $h_t$ is the number of earlier steps of level above $i$. Here the negations after step $t$ and those before it have the same parity. Let $g_t$ be the number of earlier steps of level at most $i$. Then $t-1=h_t+g_t$, and therefore
$$(-1)^{t-1+h_t}=(-1)^{g_t}.$$

**Step 3. The lowest level.** Let $i$ be the lowest level that occurs. Its two steps are the only steps of level at most $i$, so by Step 2 their signs are $+1$ and $-1$. Coordinate $i$ changes by $s-s'$, where $s$ and $s'$ are the shifts of two different colours of level $i$. These shifts differ modulo $3$, so the walk does not close. This is a contradiction. $\square$

## The graph $G_j$ has the required properties

For walks of length $2$ the claim says that two different colours never give the same edge. So $G_j$ is simple, and since each of the $2j+1$ colours is a perfect matching, $G_j$ is $(2j+1)$-regular and properly coloured. A rainbow cycle would be a nonempty closed walk with pairwise different colours, so there is none.

The graph has $n=2\cdot3^j$ vertices. Each of the $3^j$ vertices in $L$ has degree $2j+1$, so there are $(2j+1)\,3^j$ edges. This proves $f(2\cdot3^j)\ge(2j+1)\,3^j$.

## The limit

For $n=2\cdot3^j$ the ratio is
$$\frac{(2j+1)\,3^j}{n\log_2 n}=\frac{2j+1}{2\,(1+j\log_2 3)}.$$
It increases with $j$ to $1/\log_2 3$. Its first values are $0.5803,\ 0.5995,\ 0.6082,\ 0.6131$. So the upper limit of $f(n)/(n\log_2 n)$ along $n=2\cdot3^j$ is at least $1/\log_2 3$, and the upper limit over all $n$ is at least as large. Moreover $1/\log_2 3>c_0$, since this is equivalent to $6^2>3^3$.

## Eighteen vertices

The case $j=2$ gives $f(18)\ge5\cdot9=45$. The inequality $45>c_0\cdot18\cdot\log_2 18$ is equivalent to $6^5>18^3$, that is, $7776>5832$. The ratio is $45/(18\log_2 18)=0.5995\ldots$

The written source also gives another graph with $18$ vertices and $45$ edges, found by computer. That graph has two sides indexed by $0,\dots,8$, and colour $c$ joins $u$ to the entry $P_c[u]$:

- $P_0=[0,1,2,3,4,5,6,7,8]$
- $P_1=[1,4,5,6,0,8,7,3,2]$
- $P_2=[2,5,1,7,8,4,3,6,0]$
- $P_3=[3,7,8,0,6,2,4,1,5]$
- $P_4=[4,0,6,5,1,3,2,8,7]$

It is bipartite and $5$-regular with $5$ colours, so a rainbow cycle in it would have length $4$. A computer search over all rainbow paths found none.

## Where the Lean proof goes another way

The Lean proof first proves the formula for the change of a coordinate along every walk, closed or not, and deduces Step 1 from it. A walk that starts in $R$ is given a sign; its starting point is not moved. The bound $f(18)\ge45$ comes from the tower with $j=2$, and the graph found by computer is not formalised. Lean numbers levels and steps from $0$, so level $1$ and step $1$ here are level $0$ and step $0$ there.
