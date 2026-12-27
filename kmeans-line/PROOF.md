# The k-means method on a line stops after polynomially many steps

## Main theorem
Let n >= k >= 2 and let x_1 < ... < x_n be real numbers. A state is a sequence 0 = b_0 <= b_1 <= ... <= b_k = n; cluster j is
{x_p : b_{j-1} < p <= b_j}. One step of Lloyd's method takes a state with all clusters non-empty, forms the k cluster means, and
assigns every point to the nearest mean, ties to the left mean. A run is a sequence of states b^0, b^1, ..., b^T in which each b^{t+1} is the
step of b^t, b^{t+1} != b^t, and b^0, ..., b^{T-1} have no empty cluster (b^T may have one; the run then ends). L(n,k) is the largest
possible T, over all points and all starting states. With N = n - k,

> **L(n,k) <= 1 + 2 (k-1) floor(k/2) floor((N+2)^2 / 4).**

The bound does not depend on the positions of the points. (A start from arbitrary partitions or centres reaches such a state after one step.)

The proof: Lemmas 1-3 and the count per value, then paragraph D at the end.

## Setting
x_1 < ... < x_n; 0 = b_0 < b_1 < ... < b_k = n; m(a,c) = mean of x_{a+1..c} for a < c; M_j = m(b_{j-1}, b_j).
Step: b'_0 = 0, b'_k = n, and for 0 < j < k: b'_j = #{p : 2 x_p <= M_j + M_{j+1}}. (Ties go left. M_j < M_{j+1}, so this
is the nearest-mean rule.) Hence for 1 <= q <= n: b'_j >= q iff M_j + M_{j+1} >= 2 x_q. (*)
Only the state *before* a step needs non-empty clusters; b' may have empty ones (the run then ends).

**Terms.** For a cut 0 < i < k and a level 1 <= p <= n, a step b -> b' is a *down-crossing* of p by i if b_i >= p > b'_i, and an *up-crossing* if
b_i < p <= b'_i. Its *left mean* is M_i and its *right mean* is M_{i+1}, both taken in the state b before the step. For fixed (i,p), a fixed run and a fixed
direction, D^R(z) is the number of crossings with right mean exactly z, D^L(z) the number with left mean exactly z, and D the number of all.

## Lemma 1 (barrier). Let 0 < i < k, 1 <= p <= n, z > x_p.
There are indices 0 <= A < i < B <= k, integers q_A < ... < q_B with q_i = p, 1 <= q_j <= n for A < j < B,
and reals mu_{A+1},...,mu_B with mu_{i+1} = z, such that
 (a) mu_j + mu_{j+1} = 2 x_{q_j} for A < j < B;
 (b) left end: q_A = 0, or A = 0 and q_0 >= 1. Right end: q_B = n+1, or B = k and q_k <= n;
 (c) for A < j <= B and all integers 0 <= a < c <= n: a >= q_{j-1}, c >= q_j imply m(a,c) > mu_j;
     a < q_{j-1}, c < q_j imply m(a,c) < mu_j.
*Proof, right side.* Suppose q = q_{j-1} in [1,n] and mu_j > x_q are given (start: j = i+1). Let q_j be the least r in
q+1..n with m(q,r) > mu_j, or n+1 if there is none.
 (+) If a >= q, c >= q_j, c <= n, then m(a,c) >= m(q,q_j) > mu_j (m is increasing in both arguments).
 (-) If a <= q-1, c <= q_j - 1, then m(a,c) <= m(q-1, q_j - 1), the average of x_q < mu_j and (if q_j - 1 > q) of
     x_{q+1..q_j - 1}, whose mean is <= mu_j by minimality. So it is < mu_j.
If q_j = n+1 put B = j. Otherwise m(q, q_j) > mu_j gives x_{q_j} > mu_j. If j = k put B = k. Otherwise
mu_{j+1} := 2x_{q_j} - mu_j > x_{q_j}, and continue.
*Left side.* mu_i := 2x_p - z < x_p. Suppose q = q_j in [1,n] and mu_j < x_q. Let q_{j-1} be the largest r in 1..q-1 with
m(r-1, q-1) < mu_j, or 0 if there is none.
 (-) a <= q_{j-1} - 1, c <= q-1 (so q_{j-1} >= 1): m(a,c) <= m(q_{j-1} - 1, q-1) < mu_j.
 (+) a >= q_{j-1}, c >= q: m(a,c) >= m(q_{j-1}, q), the average of x_q > mu_j and (if q_{j-1} < q-1) of
     x_{q_{j-1}+1..q-1}, whose mean is >= mu_j by maximality. So it is > mu_j.
If q_{j-1} = 0 put A = j-1. Otherwise x_{q_{j-1}} <= m(q_{j-1} - 1, q-1) < mu_j; if j-1 = 0 put A = 0; otherwise
mu_{j-1} := 2x_{q_{j-1}} - mu_j < x_{q_{j-1}}, and continue. QED

## Lemma 2 (sign changes). For a state b let s_j = + if b_j >= q_j, else -, for A <= j <= B, and V(b) = number of
j in A+1..B with s_{j-1} != s_j. If b -> b' is a step then V(b') <= V(b).
*Proof.* s_A and s_B do not depend on the state: q_A = 0 gives +; b_0 = 0 < q_0 gives -; q_B = n+1 gives -; b_k = n >= q_k gives +.
Let d_j = M_j - mu_j (A < j <= B). By (c), s_{j-1} = s_j = + gives d_j > 0, and s_{j-1} = s_j = - gives d_j < 0. By (*) and (a),
s'_j = + iff d_j + d_{j+1} >= 0 (A < j < B). Let e_j = + if d_j >= 0, else -. Then e_j is one of s_{j-1}, s_j, and s'_j is
one of e_j, e_{j+1}. So s' is read off from e^ = (s_A, e_{A+1}, ..., e_B, s_B) at non-decreasing places, and e^ from s at
non-decreasing places. Reading a word at non-decreasing places does not increase its number of changes. QED

## Lemma 3 (loss of two). If in the step b_i crosses level p and d_{i+1} = 0 or d_i = 0, then V(b') <= V(b) - 2.
*Proof.* Down-crossing: s_i = +, s'_i = -, so d_i + d_{i+1} < 0; one is 0, the other < 0. Since neither is > 0 and s_i = +, (c) gives
s_{i-1} = s_{i+1} = -. Redefine e_i = e_{i+1} = -. Still e_i, e_{i+1} are values of s at i-1, i+1. Still s'_i = e_i. For s'_{i+1}: if d_{i+1} = 0
and s'_{i+1} = +, then d_{i+2} >= 0, so e_{i+2} = +; if s'_{i+1} = - it equals e_{i+1}. Same for s'_{i-1} when d_i = 0.
Up-crossing: s_i = -, d_i + d_{i+1} >= 0, one is 0, the other >= 0; so s_{i-1} = s_{i+1} = +, and e_i = e_{i+1} = + already.
In both cases s' is read off, at non-decreasing places, from s with entry i deleted; deleting it from -+- or +-+ loses 2 changes. QED
(If i+1 = B or i-1 = A the fixed end signs are used and the argument is the same.)

## Theorem (count per value). For fixed (i,p), a direction, and a real z: D^R(z) <= k/2 and D^L(z) <= k/2. So sum D^R^2 + sum D^L^2 <= kD.
*Proof.* A crossing step with means L < R: down gives b_i >= p so R > x_p, and L < x_p since L + R < 2x_p. Up gives b_i < p so L < x_p, and
R > x_p since L + R >= 2x_p. For D^R(z) use the barrier with mu_{i+1} = z: each such step has d_{i+1} = 0. For D^L(y) use the barrier with
mu_{i+1} = 2x_p - y, so mu_i = y: d_i = 0. V starts at most B - A <= k, never rises, loses 2 each time. QED

## Combinatorial core, stated separately (for formalization)

No real extension is needed. Lemmas 1, 2, 3 and the Theorem above are the full proof. For formalization:

**W (words).** Let A <= B, s : [A,B] -> Bool, phi : [A,B] -> [A,B] non-decreasing. Then changes(s o phi) <= changes(s). If also A < i < B,
i is not in the image of phi, and s(i-1) = s(i+1) != s(i), then changes(s o phi) <= changes(s) - 2.
*Proof.* An index j with s(phi(j-1)) != s(phi(j)) gives a change of s inside (phi(j-1), phi(j)]; these intervals are disjoint. For the second part
let s~ be s with the value at i replaced by s(i-1). Then s~ o phi = s o phi and changes(s~) = changes(s) - 2.

**S (one step).** Input: Booleans s_A..s_B, s'_A..s'_B with s'_A = s_A, s'_B = s_B; reals d_{A+1}..d_B; for A < j <= B: s_{j-1} = s_j = true implies d_j > 0,
s_{j-1} = s_j = false implies d_j < 0; for A < j < B: s'_j = true iff d_j + d_{j+1} >= 0. Output: s' = s o phi for a non-decreasing phi with |phi(j) - j| <= 1.
If moreover s'_i != s_i and (d_i = 0 or d_{i+1} = 0) for some A < i < B, then s_{i-1} = s_{i+1} != s_i and phi can be chosen to avoid i.
(phi = chi o psi. psi(j) in {j, j+1} picks e, with psi(A) = A and psi(B) = B+1; chi(j) in {j-1, j} picks s, with chi(A) = A and chi(B+1) = B. In the second case
chi(i) = i-1 and chi(i+1) = i+1. The sign choices are those in the proofs of Lemmas 2 and 3.)

**B (barrier).** Lemma 1 above. Uses only: x strictly increasing; m increasing in both arguments; m(q-1,r) is a weighted average of x_q and m(q,r), and m(q,r+1) of
m(q,r) and x_{r+1}. Two inductions, one to the right and one to the left.

**C (per-value count).** W + S + B: for each cut i, level p, direction and real z, the number of crossings with right mean z is at most floor(k/2);
the same for left mean z. (V starts at <= B - A <= k and drops by >= 2 each time.) This implies the claimed inequality, not conversely.

**D (final count: the main theorem).** Fix a cut i and a value a = i + j, 0 <= j <= N. Every step that takes b_i from a to something smaller is
a down-crossing of the *same* level p = a. Its right mean m(a, b_{i+1}) has at most N+1-j values (b_{i+1} in a+1..i+1+N), its left mean m(b_{i-1}, a) at most j+1
values (b_{i-1} in i-1..a-1). By C there are at most floor(k/2) min(N+1-j, j+1) such steps. Steps from a upwards all cross level a+1, with the same bound. (Down needs j >= 1,
up needs j <= N-1.) Since sum_{j=0}^{N} min(N+1-j, j+1) = floor((N+2)^2/4), and every changing step moves some cut,

> **L(n,k) <= 1 + 2 (k-1) floor(k/2) floor((N+2)^2/4) = O(k^2 (n-k+1)^2), N = n-k.**

For i = 1 the left mean, and for i = k-1 the right mean, has only one value for given a, so these cuts move at most 2N floor(k/2) times each. Hence
L(n,2) <= 1 + 2N and L(n,3) <= 1 + 4N.
