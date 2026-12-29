# Every caterpillar on t vertices stops within t - 1 rounds

## Main theorem

For a graph T and a graph G on a finite vertex set, the T-process adds in each round all pairs whose addition creates a new copy of T.
tau_T(G) is the number of rounds until nothing changes, and M_T(n) is the maximum of tau_T(G) over all graphs G on n vertices.
A *caterpillar* is a tree whose non-leaf vertices induce a path v_1 ... v_k, k >= 1 (the *spine*). S(1,2) is the double star with one
leaf at one spine vertex and two at the other; it has 5 vertices.

> **Theorem.**
> 1. M_{S(1,2)}(n) <= 3 for every n >= 7.
> 2. Let n >= 7 and let F be a copy of S(1,2) together with n - 5 isolated vertices. After one round of the S(1,2)-process from F, both
>    spine vertices of the copy are adjacent to all vertices outside the copy; after two rounds the graph is complete.
> 3. In particular M_{S(1,2)}(n) <= 4 = t - 1 for every n >= 7.
> 4. **M_T(n) <= t - 1 for every caterpillar T on t vertices and every n >= 2t.**

Stars are included in 4 (k = 1). The trees on one and two vertices have no non-leaf vertex and are not caterpillars. For t <= n < 2t nothing is claimed
in 4.

This text and the Lean proof were written by AI agents (Claude models). The text has not been refereed; the Lean proof is the check. An earlier written argument for
4 rested on several other results that were assumed there, one of them with a computer enumeration of trees. The proof below is a different one and assumes none of them.

Credit: the star case (Section 2) is Lemma 3.1 of D. Fabian, P. Morris, T. Szabó, [arXiv:2311.18786](https://arxiv.org/abs/2311.18786), who also introduced the method of
following a copy of a tree through a vertex cover. The single-copy argument of Section 1 is close to R. Vasquez, *Minimum Weakly Saturated Graphs and Bootstrap Percolation in General Host Graphs*,
[arXiv:2609.01851](https://arxiv.org/abs/2609.01851), Theorem 9, on other double stars.

The proof: Sections 1 and 2 settle S(1,2) and the stars. Sections 3 to 5 set up a vertex cover of a caterpillar with k >= 2 and split into three cases. Case H is
finished in Section 7, case F in Section 12, case K in Section 13. Section 14 puts everything together.

## 0. Conventions and basic facts

T is a graph on t vertices, G a graph on a vertex set V with |V| = n. A *copy of T in G* is an injective map phi : V(T) -> V that maps every edge of
T to an edge of G. For x != y in V, a *copy through xy over G* is an injective map psi : V(T) -> V that maps some edge of T to xy and every other edge
of T to an edge of G or to xy (by injectivity, only one edge goes to xy). G_0, G_1, ... is the T-process from G_0. *Round j* is the step from G_j to G_{j+1}; it
is *stable* if G_j = G_{j+1}. So tau = min{j : round j is stable}. A pair is *new in round j* if it is in G_{j+1} but not in G_j.

**Fact 0.** Let xy not be an edge of G. Then G + xy has more copies of T (subgraphs isomorphic to T) than G iff there is a copy of T through xy over G.
*Proof.* Every subgraph of G is one of G + xy. So the number is larger iff some subgraph S of G + xy isomorphic to T is not a subgraph of G, that is, uses xy.
An isomorphism T -> S is then a copy through xy over G. Conversely the image of a copy through xy is such an S. QED

**Basic facts.**
 (a) G_j is a subgraph of G_{j+1}.
 (b) If there is a copy through xy over G_j, then xy is in G_{j+1}. Every new pair of round j has a copy through it over G_j.
 (c) If round j is stable, or G_j is complete, then tau <= j.
 (d) If tau >= 1, there is a copy of T in G_1, hence in G_j for all j >= 1.
 (e) Isomorphic graphs T, T' have the same process from G_0.
 (f) If "no round j < N is stable" implies that G_N is complete, then tau <= N.
 (g) If G_0 is a subgraph of G'_0 on the same vertex set, then G_j is a subgraph of G'_j for all j.
*Proof.* (a), (c), (e) are clear and (b) is Fact 0. (d) A new pair xy of round 0 has a copy through it over G_0; it is a copy in G_0 + xy, a subgraph of G_1. (f) If some
round j < N is stable, tau <= j; otherwise use (c). (g) A copy through xy over G_0 is one over G'_0, so xy is in G'_1 (also if it was in G'_0 before); induction. QED

When a running time is bounded, tau >= 1 may be assumed.

## 1. The double star S(1,2)

S(1,2) has edges ab, al, bm, bm'. Let n >= 7, let A, B, L, M, M' be distinct vertices, W the set of the n - 5 >= 2 others, and let F have the
edges AB, AL, BM, BM' only. F_i is the process from F.

*F_1 contains Aw and Bw for every w in W.* Move L to w: (a, b, l, m, m') -> (A, B, w, M, M') is a copy through Aw over F. Move M to w: (A, B, L, w, M') is a copy through Bw.

*F_2 is complete.* Let w != w' be in W. The copies are written (a, l, b, m, m'), and the pair al is the new one.

| pair | copy | edges used |
|---|---|---|
| w w' | (w, w', B, M, M') | wB, BM, BM' |
| w L | (w, L, A, B, w') | wA, AB, Aw' |
| w M | (w, M, A, B, w') | wA, AB, Aw' |
| A M | (A, M, B, w, w') | AB, Bw, Bw' |
| B L | (B, L, A, w, w') | BA, Aw, Aw' |
| L M | (L, M, A, w, w') | LA, Aw, Aw' |
| M M' | (M, M', B, w, w') | MB, Bw, Bw' |

M' in place of M is the same. The pairs AB, AL, BM, BM', Aw, Bw are in F_1. This proves part 2 of the Theorem.

*Part 1.* Let G_0 be a graph on n >= 7 vertices with tau >= 1. By (d), G_1 contains a graph F as above. By (g), G_3 contains F_2, so G_3 is complete and tau <= 3. Part 3 follows. QED

## 2. Stars (Fabian, Morris, Szabó)

**Lemma 1.** M_{K_{1,d}}(n) <= d for all d >= 0 and all n.
*Proof.* If a vertex x has at least d - 1 neighbours in G_j (d >= 1), then x is adjacent to all others in G_{j+1}: for a non-neighbour y take the star with centre x,
the leaf y and d - 1 neighbours. Conversely, if xy is new in round j, then d >= 1, and the end z of xy that is the centre of the new star has at least d - 1 neighbours in G_j;
z is not adjacent to all others in G_j, but it is in G_{j+1}.
 Suppose tau > d. Then rounds 0, ..., d are not stable, and d >= 1. By induction G_i contains at least i vertices that are adjacent to all others, for i <= d - 1: each round adds one. In
G_{d-1} let U be a set of d - 1 such vertices. Every vertex not in U has the d - 1 neighbours in U, so it is adjacent to all others in G_d. So G_d is complete and tau <= d, a contradiction. QED

## 3. Ranked covers, spreading, frames

Let U be a vertex cover of T. Then V(T) - U is independent, so all neighbours of a vertex outside U lie in U. This is used all the time.
For u in U the *exits* of u are its neighbours outside U; ex(u) is their set. A *leaf exit* of u is an exit whose only neighbour is u. u is *lone* if it has no neighbour in U.

A *ranked cover* is a vertex cover U with ranks r(u) in {1, 2, ...}, u in U, such that every u in U has an exit x with r(c) < r(u) for all neighbours c != u of x.

**Lemma 2 (leaf swap).** Let phi be a copy of T in G_j, ab an edge of T, and w a vertex outside the image of phi. If phi(c)w is in G_j for all neighbours c != b of a, then phi(b)w is in G_{j+1}.
*Proof.* Move a to w and keep phi elsewhere. This is a copy through phi(b)w over G_j. QED

**Lemma 3 (hub).** Let T be a tree with t >= 2, x != y in V, and Z a clique of G_j with |Z| >= t - 2 and x, y not in Z, and let x be adjacent in G_j to all of Z. Then xy is in G_{j+1}.
*Proof.* Let q be a leaf of T with neighbour a. Map a to x, q to y, and the other vertices injectively into Z. QED

**Definition.** An injective map phi : V(T) -> V *frames* U in G if every edge of T inside U goes to an edge of G, and every vertex of phi(U) is adjacent in G to every vertex of O := V - phi(U), the
*outside*. If phi frames U in G_j, it does so in all later graphs. A pair that is new in such a round lies inside phi(U) or inside O.

**Lemma 4 (spreading).** Let (U, r) be a ranked cover with all ranks at most rho, and phi a copy of T in G_j.
 (a) For u in U and w outside the image of phi: phi(u)w is in G_{j+r(u)}.
 (b) If n >= t + 1, then phi frames U in G_{j+2rho}.
*Proof.* (a) Induction on r(u). Take the exit x of u from the definition. Its neighbours c != u have r(c) <= r(u) - 1, so phi(c)w is in G_{j+r(u)-1}. Lemma 2 at that time with a = x, b = u.
 (b) Let u be in U and w in O. If w is outside the image of phi, use (a). Otherwise w = phi(x) with x not in U. Choose w' outside the image of phi, and let phi' be phi with x moved to w'. The edges at x go
to pairs phi(c)w' with c in U, which are in G_{j+rho} by (a). So phi' is a copy in G_{j+rho}, w is outside its image, and phi' = phi on U. By (a) for phi', phi(u)w is in G_{j+2rho}. QED

*Extending maps.* From here on, most copies psi over a graph G in which phi frames U are built in the same way. psi is given on U and on some vertices outside U, and all other vertices outside U are
mapped injectively to unused vertices of O. If a vertex u of U goes to a vertex of phi(U), its edges to vertices outside U that are mapped into O are edges of G, because phi frames U. The same holds for edges inside U on which psi = phi.

## 4. A cover vertex with few exits

**Lemma 5.** Let T be a tree with t >= 3, (U, r) a ranked cover with all ranks at most rho, and let some u in U have exactly one exit x, or exactly two exits x, x' where x' is a leaf.
Then tau_T(G_0) <= 4 + rho for every G_0 on n >= 2t vertices.
*Proof.* Let phi be a copy of T in G_1 and W the complement of its image, |W| = n - t >= t.
 *Time 1 + rho.* phi(c)w is an edge for all c in U, w in W (Lemma 4(a)).
 *Time 2 + rho: W is a clique.* Let y != y' be in W. Put psi(u) = y, psi(x) = y', in the second case psi(x') = phi(u), and psi = phi elsewhere. It is injective. The edge ux goes to yy'. The edge ux' goes to y phi(u). An edge uc
with c in U goes to y phi(c). An edge xc with c != u has c in U and goes to y' phi(c). x' has no other edge. All other edges are kept. So psi is a copy through yy'.
 *Time 3 + rho: W is joined to everything.* For q in W and p in the image of phi use Lemma 3 with x = q, y = p, Z = W - {q}.
 *Time 4 + rho: complete.* For p != q in the image of phi use Lemma 3 with x = p, y = q, Z = W. QED

## 5. The cover of a caterpillar, and three cases

Let k >= 2, l_1, ..., l_k >= 0 with l_1, l_k >= 1. Cat(l_1, ..., l_k) is the tree with the path v_1 ... v_k and l_i leaves attached to v_i. It has t = k + L vertices, L = l_1 + ... + l_k. v_i is *hairy* if l_i >= 1, *bald* if
l_i = 0. A *run* is a maximal set of consecutive bald spine vertices. Let p(i) be the distance from v_i back to the last hairy vertex: p(i) = 0 if v_i is hairy, and p(i) = p(i-1) + 1 if v_i is bald. Put

  **U = {v_i : p(i) even},  r(v_i) = 1 + p(i)/2.**

All hairy vertices are in U. Let beta be the number of bald vertices in U.

**Lemma 6.** (U, r) is a ranked cover, and all ranks are at most floor(k/2) and at most 1 + beta.
*Proof.* A leaf edge has its hairy end in U. For a spine edge v_i v_{i+1} either v_{i+1} is hairy, or p(i+1) = p(i) + 1 and one of the two numbers is even. So U is a vertex cover. If p(i) = 0, a leaf at v_i is the exit asked for; it has no other neighbour.
If p(i) = 2m >= 2, take x = v_{i-1}: p(i-1) = 2m - 1 is odd, so x is bald and not in U. Its only other neighbour is v_{i-2}, with p(i-2) = 2m - 2 and rank m < m + 1.
 If p(i) >= 1, then i <= k - 1 and p(i) <= i - 1 <= k - 2, so r(v_i) <= floor(k/2); hairy vertices have rank 1 <= k/2. In the run of v_i the vertices with p = 2, 4, ..., p(i) are bald and in U, so p(i)/2 <= beta. QED

**Cases.**
 - **Case H**: some run has even length, or some hairy vertex has at most two exits.
 - **Case F**: not H, and p(i) <= 1 for all i (no two consecutive bald vertices).
 - **Case K**: not H, and p(i) >= 2 for some i.

**Lemma 7.** (a) In case H some u in U satisfies the condition of Lemma 5.
 (b) Not in case H, every hairy vertex has a leaf exit and at least 3 exits, and every bald vertex of U is lone and has exactly 2 exits. So a vertex of U that has a neighbour in U is hairy, and so is that neighbour.
*Proof.* (a) Let v_i be the last vertex of a run of even length b. p(i) = b is even, so v_i is in U. v_{i+1} is hairy, so it is in U; p(i-1) = b - 1 is odd. So v_{i-1} is the only exit. A hairy vertex with at most two exits has a leaf among them.
 (b) The first part is clear. Let v_i in U be bald. p(i) >= 2 is even, so v_{i-1} is not in U. v_{i+1} exists since v_k is hairy. It is bald, since otherwise the run of v_i would have the even length p(i). So p(i+1) is odd and v_{i+1} is not in U. QED

## 6. Paths

**Lemma 8.** M_{P_a}(n) <= 3 for a >= 3 and every n.
*Proof.* Let tau >= 1. G_1 contains a path u_1 u_2 ... u_a; let Q be its vertex set. Copies of P_a are written as sequences.
 *G_2: u_1 and u_a are adjacent to everything.* For u_1 u_j, j >= 3: u_{j-1}, ..., u_1, u_j, ..., u_a. For u_1 w, w not in Q: w, u_1, ..., u_{a-1}. The same for u_a by symmetry.
 *G_3 is complete.* Let x, y be different from u_1, u_a and not adjacent in G_2.
 - x, y not in Q: y, x, u_1, ..., u_{a-2}.
 - x = u_i, y not in Q: the sequence y, u_i, u_{i-1}, ..., u_1, u_a, u_{a-1}, ..., u_{i+1} without its last vertex.
 - x = u_i, y = u_j, i + 2 <= j: u_2, ..., u_{i-1}, u_1, u_{i+1}, ..., u_{j-1}, u_a, u_{a-1}, ..., u_{j+1}, u_j, u_i (the first piece is empty if i = 2, and u_a, ..., u_{j+1} is u_a alone if j = a - 1). It uses every vertex of Q once. The
   pairs at u_1 and u_a are in G_2, u_j u_i is the new pair, the others are path edges. QED

## 7. Case H

By Lemmas 5, 6 and 7(a), tau <= 4 + floor(k/2) for n >= 2t. We have t - 1 = k + L - 1 and L >= 2.
 - L = 2: 4 + floor(k/2) <= k + 1 iff k >= 5. The exceptions k = 2, 3, 4 are the paths P_4, P_5, P_6.
 - L = 3: 4 + floor(k/2) <= k + 2 iff k >= 3. The exception k = 2 is S(1,2).
 - L >= 4: 4 + floor(k/2) <= k + 3 holds as k >= 2.

For the four exceptions tau <= 3 <= t - 1 by Lemma 8 and Section 1 (n >= 2t >= 8). So **tau <= t - 1 in case H.**

## 8. Counting in trees

**Lemma 9.** Let U be a vertex cover of a tree T, and e the number of edges inside U. Then t - 1 = e + sum over u in U of |ex(u)|.
*Proof.* T has t - 1 edges. Each has both ends in U, or exactly one end u in U, and then the other end is an exit of u. QED

**Lemma 10.** Let A, B be disjoint vertex sets of a forest, A non-empty, such that every vertex of A has at least m neighbours in B. Then m|A| + 1 <= |A| + |B|.
*Proof.* There are at least m|A| edges between A and B, and the forest induced on A + B has at most |A| + |B| - 1 edges. QED

**Lemma 11 (rigidity).** Let U be a vertex cover of a tree T in which every vertex has at least 2 exits. (a) If C is a vertex cover with |C| <= |U|, then C = U. (b) Let phi frame U in G and let no two vertices of O be adjacent in G. If psi is a copy
through xy over G and x or y is in phi(U), then psi(U) = phi(U).
*Proof.* (a) Let D = U - C, D' = C - U; |D'| <= |D|. If D is non-empty, the at least 2 exits of each u in D are in C, because u is not, so they are in D'. Lemma 10 gives 2|D| + 1 <= |D| + |D'| <= 2|D|, a contradiction. So U is a subset of C, and C = U by size.
 (b) Every edge of G and the pair xy have an end in phi(U). So C = {a : psi(a) in phi(U)} is a vertex cover of T with |C| <= |U|. By (a) C = U, so psi(U) is a subset of phi(U), with equality by size. QED

## 9. Linear forests on their own vertex set

A *linear forest* F is a disjoint union of paths with a_1, ..., a_c >= 1 vertices. It has s = a_1 + ... + a_c vertices and e = s - c edges. We consider the F-process on a set X with |X| = s from a graph H_0 that contains a copy of F. A pair xy is added to H iff X can be partitioned into
sequences of lengths a_1, ..., a_c such that all consecutive pairs are edges of H or equal to xy, and xy is a consecutive pair. A sequence whose consecutive pairs are edges can be *cut* into sequences of any lengths with the same sum. The vertex sets of the paths of
the copy in H_0 are the *blocks*.

**Lemma 12.** (a) If s >= 2, the process stops within e + 3s - 6 rounds. (b) If F has an edge and an isolated vertex, it stops within 4 rounds.

*Step 1: every block is a clique in H_2.* Blocks of size at most 2 are cliques in H_0. Let u_1, ..., u_a be the path of a block with a >= 3. Keep the paths of the other blocks and rearrange this one with the sequences of Lemma 8 that stay inside Q: after one round u_1 and u_a are joined to the
whole block, after two the block is a clique. All blocks are treated in the same two rounds.

*Step 2: the sizes are not all equal; H_4 is complete.*
 Round 2. Let K, K' be blocks of sizes a < b, x in K, y in K'. Sequence 1: all of K ending in x, then y, then b - a - 1 further vertices of K'. Sequence 2: the other a vertices of K'. The other blocks are kept. So in H_3 all pairs between blocks of different sizes are edges.
 Round 3. Let K, K' be two blocks of the same size a, x in K, y in K', and C a block of size c' != a. If a >= 2: sequence 1 is x, y and a - 2 further vertices of K'; one vertex z of K' is left. The sequence K - {x}, C, z has a + c' vertices, and its consecutive pairs are in H_3; cut it into lengths a and c'.
 If a = 1: c' >= 2, and the sequence y, x followed by c' - 2 vertices of C has length c'; the two vertices of C that are left are single vertices. The other blocks are kept. So H_4 is complete.

*Step 3: all sizes are a >= 3; at most 3c - 1 rounds.* Claim: if X is partitioned into g cliques of H_j whose sizes are multiples of a, the process stops at a time <= j + 3(g - 1). Induction on g; if g = 1, H_j is complete. Let g >= 2 and let round j not be stable. A new pair x'y' joins two
classes, x' in K, y' in K', |K| = alpha a, |K'| = beta a.
 (*) If x'y' is in H_i, i >= j, then xy is in H_{i+1} for all x in K - {x'}, y in K' - {y'}. Sequence 1: x, y and a - 2 vertices of K' - {y, y'}. Let R be the rest of K'; it contains y'. The sequence K - {x} ending in x', then y', then R - {y'} has (alpha + beta - 1)a vertices; cut it into pieces of
length a. Cut the other classes in the same way.
 So by time j + 2 all xy with x != x', y != y' are edges. For y != y' choose x'' in K - {x'} and y'' in K' - {y, y'}; (*) for the edge x''y'' gives x'y by time j + 3. In the same way xy' for x != x'. Then K + K' is a clique of H_{j+3} and there are g - 1 classes. This proves the claim.
 By Step 1 it applies with j = 2, g = c: at most 2 + 3(c - 1) = 3c - 1 rounds.

*Step 4: all sizes are 2; at most 6c - 6 rounds.* A pair xy is added iff X - {x, y} has a perfect matching in H. Consider partitions of X into classes of two types in H_j: *full* classes are cliques of even size >= 2; *bipartite* classes are K = K^0 + K^1 with |K^0| = |K^1| >= 2 and all pairs between K^0 and
K^1 edges. Let g be the number of classes, h the number of bipartite ones, and Phi = 2g + h >= 2. Claim: the process stops at a time <= j + 3(Phi - 2). Induction on Phi. If g = 1 and h = 0, H_j is complete. Otherwise Phi >= 3. Let round j not be stable and x'y' new. Classes that are not mentioned are
matched inside themselves.
 - *x', y' in one class K.* K is bipartite and x', y' are on the same side, say K^0. For x != y in K^1 match x'y', and K^0 - {x', y'} with K^1 - {x, y}. So K^1 is a clique in H_{j+2}. For x != y in K^0 match an edge zz' of K^1, and K^1 - {z, z'} with K^0 - {x, y}. So K is a
   clique in H_{j+3}, and Phi drops by 1.
 - *x' in K, y' in K', K != K'.* Write K = K^0 + K^1, K' = K'^0 + K'^1 with equal halves and all pairs between the two halves of a class edges, x' in K^0, y' in K'^1 (take any halves of a full class). For x in K^1, y in K'^0 match x'y', K^0 - {x'} with K^1 - {x}, K'^1 - {y'} with K'^0 - {y}. So all pairs between
   K^1 and K'^0 are in H_{j+2}. For x in K^0, y in K'^1 take z in K^1, z' in K'^0 and match zz', K^1 - {z} with K^0 - {x}, K'^0 - {z'} with K'^1 - {y}. So all pairs between K^0 and K'^1 are in H_{j+3}. Now K + K' is a bipartite class with sides K^0 + K'^0 and K^1 + K'^1. g drops by 1 and h grows by at most 1, so Phi drops by at least 1.

 In H_0 the blocks are c full classes, Phi = 2c, which gives 3(2c - 2) = 6c - 6. (The Lean proof treats the two cases together, by one switching argument for two sides that are not the two sides of one class.)

*End of the proof.* (b) The sizes are not all equal: Step 2. (a) Sizes not all equal: e >= 1 and s >= 3, so e + 3s - 6 >= 4. All sizes 1: F has no edge and nothing is ever added; 0 <= 3s - 6. All sizes a >= 3: 3c - 1 <= 9c - 6 <= 3s - 6. All sizes 2: 6c - 6 = 3s - 6. QED

## 10. Rounds that only use the cover

T[U] is the graph induced by T on U. In a caterpillar, for U inside the spine, it is a linear forest.

**Lemma 13.** Let U be a vertex cover of T, n >= t, and let phi frame U in G_{j_0}. Suppose the T[U]-process on the vertex set U, from every start that contains T[U], stops within M rounds. Then there is a j with j_0 <= j <= j_0 + M such that round j is stable, or some new pair of round j has a copy psi
through it over G_j with psi(U) != phi(U).
*Proof.* Suppose not. Let H_i be the graph on U in which ab is an edge iff phi(a)phi(b) is in G_{j_0+i}. H_0 contains T[U]. We show that H_{i+1} is the T[U]-step of H_i for 0 <= i <= M.
 *A pair added to H_i by the T[U]-step is in H_{i+1}.* A copy theta : U -> U of T[U] through ab over H_i gives psi = phi theta on U; extend it by an injective map of V(T) - U into O (|O| = n - |U| >= t - |U|). Edges with one end outside U go to pairs between phi(U) and O. So psi is a copy through phi(a)phi(b).
 *A new pair of H_{i+1} is added by the T[U]-step.* It comes from a new pair xy of round j_0 + i with a copy psi through it, and psi(U) = phi(U). Then phi^{-1} psi restricted to U is a map U -> U. The edge of T that goes to xy lies inside U: if it had an end outside U, xy would be a pair between phi(U)
and O, which is not new. So phi^{-1} psi is a copy of T[U] through the pair over H_i.
 By assumption H_{i+1} = H_i for some i <= M. But round j_0 + i is not stable, and by the last argument its new pairs lie inside phi(U), so H_{i+1} != H_i. Contradiction. QED

## 11. Pairs inside the cover

Let phi frame U in G. A *full* vertex is a vertex of O that is adjacent in G to all other vertices.

**Lemma 14.** Let U be a vertex cover of T, n >= t + 1, phi frame U in G_j, and z a full vertex of G_j. Let a != b be in U, and suppose
 (i) a has a leaf exit, or (ii) a is lone, and some c in U is lone and has a leaf exit.
Then phi(a)phi(b) is in G_{j+1}.
*Proof.* (i) Let q be the leaf exit. Put psi(b) = z, psi(q) = phi(b), psi = phi on U - {b}, and map the other vertices outside U injectively into O - {z}. The edge aq goes to phi(a)phi(b), and q has no other edge. Edges at b go to pairs at z. All others are edges since phi frames U.
 (ii) If c = a, use (i). If c = b, use (i) with a and b exchanged. Otherwise let q be the leaf exit of c. Put psi(c) = phi(a), psi(q) = phi(b), psi(a) = phi(c), psi(b) = z, psi = phi on the rest of U, and map the other vertices outside U injectively into O - {z}. The edge cq goes to phi(a)phi(b), and q has no other edge.
As c and a are lone, their other edges go to exits, so to pairs between phi(a) or phi(c) and O. Edges at b go to pairs at z. All others are edges as before. QED

## 12. Case F

**Lemma 15 (threshold).** Let U be a vertex cover of T, n >= t + 1, phi frame U in G_j, and let u in U have a leaf exit q and d >= 2 exits. If v in O has at least d - 2 neighbours in O, then v is full in G_{j+1}.
*Proof.* Let y != v be a non-neighbour of v. As phi frames U, y is in O. Let ex(u) = {q, x_1, ..., x_{d-1}}, and let z_1, ..., z_{d-2} be distinct neighbours of v in O; they differ from y. Put psi(u) = v, psi(q) = phi(u), psi(x_1) = y, psi(x_{i+1}) = z_i, psi = phi on U - {u}, and map the other
t - |U| - d vertices outside U injectively into the n - |U| - d other vertices of O. The edge ux_1 goes to vy. The other edges at u go to v phi(u), v z_i and v phi(c) with c in U. All other edges at the x_i have their other end in U - {u}, and go to pairs between O and phi(U). q has no other edge. The rest is as always. So vy is in G_{j+1}. QED

**Lemma 16 (count).** Let U be a vertex cover of a tree T in which every vertex has at least delta exits, let phi frame U in G, and suppose every vertex of O that is not full has at most delta - 3 neighbours in O. Let psi be a copy through xy over G, xy not in G. Then psi maps U into phi(U) + D, where D is the
set of full vertices, and x, y are in phi(U).
*Proof.* Let A be the set of u in U with psi(u) in O - D, and B the set of vertices outside U that psi maps into phi(U) + D. By injectivity (|U| - |A|) + |B| <= |U| + |D|, so |B| <= |A| + |D|. Suppose A is non-empty and u is in A. psi(u) is not full, and all vertices of D are among its at most delta - 3 neighbours in O. So
it has at most delta - 3 - |D| neighbours in O - D. The exits of u go to neighbours of psi(u) in G + xy; at most delta - 2 - |D| of them go to O - D. So at least |D| + 2 exits of u are in B. Lemma 10 gives (|D| + 2)|A| + 1 <= |A| + |B| <= 2|A| + |D|, so |D||A| + 1 <= |D|, a contradiction as |A| >= 1. So A is empty.
 Let xy = psi(a)psi(b) with ab an edge of T and a in U. psi(a) is not full, as xy is not in G; so it is in phi(U), and then psi(b) is too, because phi frames U. QED

**Lemma 17.** Let U be a vertex cover of a tree T in which every vertex has a leaf exit and at least delta >= 3 exits, and some vertex u_0 has exactly delta. Let the T[U]-process from every start that contains T[U] stop within M rounds. Then tau <= 3 + M + delta for n >= t + 1.
*Proof.* By (f) assume that no round before time 3 + M + delta is stable. All ranks 1 make U a ranked cover, by the leaf exits. Let phi be a copy in G_1; by Lemma 4(b) it frames U in G_j for all j >= 3. Let D_j be the set of full vertices of G_j.
 *There is a full vertex at time 4 + M.* By Lemma 13 with j_0 = 3 there is a round j, 3 <= j <= 3 + M, with a new pair and a copy psi through it such that psi(U) != phi(U). Suppose D_{j+1} is empty. By Lemma 15 for u_0, every vertex of O has at most delta - 3 neighbours in O in G_j. By Lemma 16 psi(U) is a subset of phi(U), hence equal to it: a contradiction.
 *phi(U) is a clique from time 5 + M on*, by Lemma 14(i).
 *|D_{5+M+i}| >= i + 1 for 0 <= i <= delta - 3.* True for i = 0. Let j = 5 + M + i, i < delta - 3, and suppose D_{j+1} = D_j. By Lemma 15 every vertex of O - D_j has at most delta - 3 neighbours in O. By Lemma 16 the new pairs of round j lie inside phi(U), which is a clique: a contradiction, since round j is not stable. So the number grows.
 *The end.* At time 2 + M + delta there are at least delta - 2 full vertices. They are neighbours of every other vertex of O, so by Lemma 15 all vertices of O are full one round later. With the clique phi(U) and the frame, G_{3+M+delta} is complete. QED

**Case F is finished.** Here U is the set of hairy vertices. Let s = |U|; s >= 2, as v_1 and v_k are in U. Let e be the number of edges inside U and delta the least number of exits. By Lemma 7(b), Lemma 17 applies with delta >= 3, and M = e + 3s - 6 by Lemma 12(a). By Lemma 9, t - 1 >= e + s delta. So

  tau <= 3 + M + delta = e + 3(s - 1) + delta <= e + s delta <= t - 1,

because (s - 1)(delta - 3) >= 0.

## 13. Case K

**Lemma 18.** Let U be a vertex cover of T, n >= t + 1, phi frame U in G_j, and let some u in U be lone with exactly two exits. If v, x, y are distinct vertices of O and vx is in G_j, then vy is in G_{j+1}.
*Proof.* Let x_1, x_2 be the exits of u. Put psi(u) = v, psi(x_1) = y, psi(x_2) = x, psi = phi on U - {u}, and map the other vertices outside U injectively into O - {v, x, y}; there is room since n - |U| - 3 >= t - |U| - 2. The edges at u go to vy and vx. All others are edges since phi frames U. QED

**Lemma 19.** Let (U, r) be a ranked cover of a tree T with all ranks at most rho. Let every u in U have at least 2 exits, and have a leaf exit or be lone. Let some u in U be lone with exactly 2 exits. Let the T[U]-process from every start that contains T[U] stop within M rounds. Then for n >= 2t
 (a) tau <= 5 + 2 rho + M;  (b) tau <= 4 + 2 rho + M if some c in U is lone and has a leaf exit.
*Proof.* Assume that no round before the bound is stable. Let phi be a copy in G_1. It frames U in G_j for all j >= 1 + 2 rho.
 *Time 2 + 2 rho + M: some xy with x, y in O is an edge.* By Lemma 13 with j_0 = 1 + 2 rho there is a round j <= 1 + 2 rho + M with a new pair and a copy psi through it such that psi(U) != phi(U). If O had no edge at time 2 + 2 rho + M, then it has none in G_j, and the new pair is not inside O. By Lemma 11(b) psi(U) = phi(U), a contradiction.
 *Time 3 + 2 rho + M: x is full*, by the frame and Lemma 18.
 *Time 4 + 2 rho + M.* O is a clique: for v, w in O - {x}, vx is an edge, so vw is one by Lemma 18. By Lemma 14 with z = x, phi(a)phi(b) is an edge for all a != b in U of which one has a leaf exit. In (b) this holds for all a != b in U, by Lemma 14(ii). So in (b) the graph is complete.
 *Time 5 + 2 rho + M.* The pairs that are left are phi(a)phi(b) with a, b in U. Use Lemma 3 with x = phi(a), y = phi(b), Z = O: |O| = n - |U| >= t. QED

(This last step is one of the places where n >= 2t is used; the other is Lemma 5.)

**Case K is finished.** p takes the value 2 somewhere, so beta >= 1. Let h be the number of hairy vertices, h >= 2, and e the number of edges inside U. By Lemma 7(b), Lemma 19 applies with rho = 1 + beta (Lemma 6), and by Lemma 9

  t - 1 >= e + 3h + 2 beta.

 *U has no inner edge (e = 0).* The T[U]-process never adds anything, M = 0. v_1 is lone and has a leaf exit. So tau <= 4 + 2(1 + beta) = 6 + 2 beta <= 3h + 2 beta <= t - 1.

 *U has an inner edge (e >= 1).* A bald vertex of U is isolated in T[U], so M = 4 by Lemma 12(b). Both ends of an inner edge are hairy. They are not v_1 and v_k, because a bald vertex lies between these two. So h >= 3.
 - If some hairy vertex is lone, then tau <= 4 + 2(1 + beta) + 4 = 10 + 2 beta <= 1 + 9 + 2 beta <= t - 1.
 - Otherwise v_1 and v_k have neighbours in U, which are hairy, so v_1, v_2, v_{k-1}, v_k are hairy. They are four different vertices, since a bald vertex lies between v_1 and v_k. So h >= 4 and tau <= 5 + 2(1 + beta) + 4 = 11 + 2 beta <= 1 + 12 + 2 beta <= t - 1.

## 14. Conclusion

**Lemma 20.** Let T be a caterpillar with spine v_1, ..., v_k, k >= 1, and l_i the number of leaves adjacent to v_i. Then l_1, l_k >= 1, and T is isomorphic to Cat(l_1, ..., l_k) (for k = 1, the star with l_1 leaves).
*Proof.* T is connected and has a non-leaf, so every vertex has a neighbour. A leaf q has exactly one neighbour y, and y is not a leaf: otherwise {q, y} would be all of T, which would have no non-leaf. So every leaf is adjacent to exactly one v_i and to no leaf. v_1 has at least two neighbours, and at most one of them is on the spine; so l_1 >= 1, and likewise
l_k >= 1. Send the spine to the spine and the l_i leaves of Cat at position i bijectively to the leaves adjacent to v_i. This is a bijection. It preserves and reflects adjacency: spine vertices are adjacent iff they are consecutive, a leaf is adjacent to its own spine vertex only, and two leaves are never adjacent. QED

**Proof of part 4.** Let T be a caterpillar on t vertices and n >= 2t. By Lemma 20 and (e) we may take T = Cat(l_1, ..., l_k). If k = 1, T is the star K_{1,t-1}, and M_T(n) <= t - 1 by Lemma 1. If k >= 2, exactly one of the cases H, F, K holds, and tau <= t - 1 by Sections 7, 12 and 13. QED
