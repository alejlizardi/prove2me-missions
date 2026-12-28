# T(n) = L(n) for all n >= 9

Let N = n-1 and

    F(n,a) = (11n^2 - 27n - 8 + a(2n + 17 - 21a))/6,
    L(n)   = max { F(n,a) : a integer, a >= 0, 3a+2 <= n, 2a = N (mod 3) }.

**Theorem.** The worst-case number of steps of the three-state ring before the first legitimate configuration is
T(n) = L(n) for every n >= 9. In particular T(n) = (116/63) n^2 + O(n).

| part | statement | how it is proved |
|---|---|---|
| Section 2 | T(n) >= L(n), n >= 9 | explicit executions, by hand |
| Sections 3-7 | T(n) <= L(n), n >= 71 | explicit potential, by hand |
| Section 8 | T(n) <= L(n), 9 <= n <= 70 | by-hand reduction to a finite recursion over (first letter; 4 small integers), evaluated by a 60-line program in under a second |

There is no gap left. The only computer-dependent part is the finite evaluation for 9 <= n <= 70 (Section 8).
Section 9 lists the checks made with programs; the proof does not rely on them. Section 10 gives the idea of the potential.

---

## 1. Arrows and the step count

For 1 <= j <= N let d_j = x_j - x_{j-1} (mod 3). If d_j = 1 there is a letter **L** at position j, if d_j = -1 a letter **R**. The
letters, read by increasing position, form the *word*. M = number of letters, h = N - M = number of empty positions (holes),
s = #L - #R (mod 3). The rules become:

* *move*: an R goes one position right into a hole, or an L goes one position left into a hole;
* **A** at y: L,L at (y,y+1) become one R at y. **C** at y: R,R at (y,y+1) become one L at y+1. **D** at y: R,L at (y,y+1) vanish;
* **B**: an L at position 1 becomes R;
* **E**: if position N is empty and s = 0, an L appears at N. **F**: if there is an R at N and s = 2, it becomes an L.

(Middle machine i adds 1 to d_i and subtracts 1 from d_{i+1} and is enabled iff d_i = -1 or d_{i+1} = 1; the bottom turns d_1 = 1 into -1; the top
is enabled iff d_1+...+d_{N-1} = 0 and d_N != 1, and then sets d_N = 1.) Moves, A, C, D keep s; B adds 1 to s; after E or F, s = 1.

**Lemma 1.** A legitimate configuration has at most two letters. If it has two, it is an adjacent pair RL, or its last letter is an R at N.
Configurations with at most one letter are legitimate.

*Proof.* An L at j enables machine j-1, an R at j < N enables machine j, an R at N enables the top iff the other d's sum to 0. Two letters enable the same machine
only if they are an adjacent pair RL. So if every letter enables a machine, M letters enable at least M/2 machines: M <= 2, and for M = 2 we have an adjacent RL.
Otherwise the last letter is an R at N that enables nothing and the other M-1 letters enable at least (M-1)/2 machines; M >= 4 is impossible, and M = 3 forces the other two to be an adjacent RL,
but then the other d's sum to 0 and the top is enabled, a contradiction. With no letter only the top is enabled; with one letter exactly one machine is. QED

**Lemma 2.** Let Pos = sum over L's of (N-j) minus sum over R's of (N-j). In every step 1 = (change of Pos) + weight, with weights

    move, D: 0;   A at y: 3(N-y);   C at y: -3(N-y-1);   B: 2N-1;   E, F: 1.

*Proof.* A middle machine i changes sum (N-j)d_j, computed with integers, by (N-i)-(N-i-1) = 1. In A the value d_i = 2 is replaced by -1 (further change -3(N-i)); in C the value
d_{i+1} = -2 is replaced by 1 (further change +3(N-i-1)). B changes d_1 from 1 to -1: -2(N-1). The top acts where the coefficient is 0. QED

**Gaps.** The *gap* of an R at position j with r letters to its right is g = N-j-r, the number of holes to its right. 0 <= g <= h, and gaps do not increase from left to right.

## 2. Lower bound

Fix a >= 0 with 2a = N (mod 3), 3a+1 <= N, N >= 8. Put b = N-1-a. Start from the full configuration L at 1, R at 2..a+1, L at a+2..N (word L R^a L^b, s = N-2a = 0).

**Phase 1.** For i = 0,...,a-1 the word is L R^{a+i} L^{b-2i} with the R's at 2,...,a+i+1. Move the next two L's to y = a+i+2 and y+1 and do A at y: weight 3(b-i-1).
(There are enough L's: b-2a = N-1-3a >= 0.) The result is L R^{2a} L^{b'}, b' = b-2a, R's at 2,...,2a+1, all with gap at least N-(2a+1)-b' = a.

**Phase 2.** For j = 0,...,a-1 do a round. Invariant: the word is L R^{2a-2j} L^{b'+j}, all R's have gap >= a-j; here s = N-5a+3j = 0.
(1) The tail L's can be moved left until N is empty; do E (weight 1). Now all R's have gap >= G := a-j-1.
(2) Twice: move the first L to 1 and do B (2N-1), so that the word begins with RR; move the R's other than the first two right until their gaps are G, then the second R until its gap is G, then the first R next to it; do C.
Its weight is -3(k+G), k the number of letters right of the pair.
The word goes L R^{2a-2j} L^c, R^{2a-2j+1}L^c, L R^{2a-2j-1}L^c, R^{2a-2j}L^c, L R^{2a-2j-2}L^c with c = b'+j+1, so the invariant holds for j+1. The two values of k are b-j, b-j-1, and k+G = N-2-2j, N-3-2j.
The round has total weight 1+2(2N-1)-3(2N-5-4j) = 14-2N+12j. After phase 2 the word is L^{N-2a}.

**Phase 3.** For k = N-2a, N-2a-3, ..., 3 (multiples of 3) start from the word L^k:
1. Move the first three L's to 1,2,3; A at 2: 3(N-2), word L R L^{k-3}, s = 0.
2. Make N empty, E: 1, word L R L^{k-2}.
3. B: 2N-1, word RRL^{k-2}. Move the second R to gap 0, the first next to it; C: -3(k-2), word L^{k-1}.
4. Move the first L to 1; B: 2N-1, word R L^{k-2}, the R at 1.
5. If k >= 6: move the next two L's to 2,3; A at 2: 3(N-2), word RRL^{k-4}; C with gap 0: -3(k-4), word L^{k-3}. Total for this k: 10N+5-6k.
6. If k = 3: the word is RL with the L at N, s = 0. Move the L to N-1, E (1): RLL; A at 2 (3(N-2)): RR at 1,2. Move the second R to N-1, the first to N-2, the second to N. Total 10N-15, Pos(end) = -2.

No legitimate configuration occurs before the end: the words with fewer than 3 letters that occur are LR with the R at 2 < N, LL, RL with the R at 1 and the L at N or N-1, and RR; by Lemma 1 only the last can be legitimate, when an R is at N, which is the end.

With K = (N-2a)/3 and Pos(start) = (N-1)-[aN-a(a+3)/2]+b(b-1)/2, Lemma 2 gives the number of steps

    -4 - Pos(start) + sum_{i<a} 3(b-i-1) + sum_{j<a}(14-2N+12j) + sum_{i=1..K}(10N+5-18i)
      = (11N^2-5N)/6 - 4 + aN/3 + 19a/6 - 7a^2/2 = F(n,a).

(-4 is Pos(end) = -2 together with (10N-15)-(10N+5-18) = -2.) So T(n) >= L(n). QED

---

## 3. Upper bound: marks, and what a step does

From here on a configuration has M >= 2 letters unless said otherwise. Write its word as x v, x the first letter. Let p, q be the numbers of L's and R's **in v**, so h = N-1-p-q, and LR(v) the number of pairs
(an L of v, a later R of v). Define **tau** by the first letter and s:

| (x,s) | (L,0) | (L,2) | (R,0) | (L,1) | (R,2) | (R,1) |
|---|---|---|---|---|---|---|
| tau | 0 | 1 | 1 | 2 | 2 | 3 |

A *mark* is either an R of v, V, with data (i,z): i = number of R's of v up to and including V, z = gap of V; or the empty mark, with i = 0 and z undefined.
Put d = q-i and

    zeta = min(z, (i-tau)/2) for a mark V,     zeta = -tau/2 for the empty mark.

**Reference function.** Let g = 10N/3-2p-4q and

    W = N(10p+11q)/3 - p^2 - 4pq - (5/2)q^2 - (7/3)p - q/6 - theta_s g + { 2N + g/2 + l_s  if x = L;   r_s  if x = R },
    theta = (0,1,1/2),  l = (-8/3,-4/3,-1),  r = (0,1/3,-1/3)   for s = 0,1,2.

We shall define a function F = F_N(tau,q,h,zeta), non-increasing in zeta, and put

    Phi(c) = 2 LR(v) + W - (N+11)/3 - min over all marks of F(tau,q,h,zeta).

The *cost* of an event is [2LR(v)+W](before) - [2LR(v)+W](after) - weight. It is a polynomial computed by substitution (all of these are re-derived symbolically in `identities.py`).

**Lemma 3 (events).** Let c -> c' be a step between configurations with at least 2 letters, and take a mark of c'. Then there is a mark of c such that one of the following lines holds
((tau,q,h,zeta) belongs to c, primes to c'; "cost >=" is the cost of the step). Put

    c_tau(q,h) = N + 3h - 3q + 5 + 3tau.

| event | tau' | q' | h' | zeta' | cost |
|---|---|---|---|---|---|
| move | tau | q | h | <= zeta | = 0 |
| A inside v | tau | q+1 | h+1 | either <= zeta+1/2, or = z+1 = zeta+1 with the second cost bound | >= 0; in the second case >= 3(h-z), z >= 0 the gap of the mark |
| C inside v | tau | q-2 | h+1 | <= zeta+1 | >= c_tau(q,h) |
| D inside v | tau | q-1 | h+2 | <= zeta if mark empty, <= zeta+2 otherwise | >= c_tau(q,h)+3h+3 |
| E | tau+2 | q | h-1 | = zeta-1 | = 0 |
| F | tau+1 (tau = 1,2) | q-1 | h | <= zeta | = N+h-2q+3 |
| B, s = 1,2 | tau | q | h | = zeta | = 0 |
| B, s = 0 | 0 -> 3 | q | h | <= zeta, and zeta' <= z | = 2N+3h-3q+1 |
| C at the front | tau-1 | q-1 | h+1 | = zeta (mark of c nonempty) | >= 3z, and >= 3z+3 if tau = 3 |
| A at the front | tau+1 | q | h+1 | <= zeta | >= N+3h-q+2, and >= N+3h-q+5 if tau = 1,2 |
| D at the front, then L | tau-1 | q | h+2 | <= zeta+1/2 | >= 3h+q+3 |
| D at the front, then R | tau | q-1 | h+2 | <= zeta | >= c_tau(q,h)+3h+3 |

*Proof.* *Moves.* Word unchanged; an R that moves loses 1 of its gap, no other gap changes. Take the same mark.

*Events inside v.* Let the pair have a' L's and b' R's of v before it, c' L's and d' R's after it, hl holes to its left, hr = h-hl holes to its right.
- A: y = 2+a'+b'+hl, LR(v) changes by a'-2d', and the cost is a'+d'+3hl. If the mark of c' is an old R right of the pair, take it: z' = z, i' = i+1, so zeta' <= zeta+1/2. If it is the empty mark, take the empty mark.
  If it is an old R left of the pair: z' = z+1 (one letter fewer to its right), i' = i, and hl >= h-z. If z+1 <= (i-tau)/2, then zeta = z, zeta' = z+1: second case. Otherwise zeta' = (i-tau)/2 < z+1; all these numbers are multiples of 1/2, so z >= zeta'-1/2 and zeta >= zeta'-1/2.
  If it is the new R, its gap is z' = h-hl+1. Take the last R of v left of the pair, if there is one: i' = i+1 and z >= h-hl = z'-1. If z >= z' then zeta' <= zeta+1/2. If z = z'-1 then hl = h-z and we argue as before (if z+1 <= (i+1-tau)/2 then z <= (i-tau)/2 - 1/2, zeta = z, zeta' = z+1; otherwise
  zeta' = (i+1-tau)/2 <= z+1/2 and zeta >= zeta'-1/2). If there is no such R take the empty mark: zeta' = min(z',(1-tau)/2) <= zeta+1/2.
- C: LR(v) changes by d'-2a', N-y-1 = c'+d'+hr, and the cost is c_tau(q,h)+a'+d'+3hr. Take the same mark: right of the pair z' = z, i' = i-2; left of it z' = z+1, i' = i.
- D: LR(v) changes by -a'-d', the cost is N+6h-3q+8+3tau+2a'+2d' = c_tau+3h+3+2a'+2d'. Same mark: right z' = z, i' = i-1; left z' = z+2, i' = i.

*E.* N is empty, so every gap is >= 1; each falls by 1. Same mark; h' = h-1, tau' = tau+2, so zeta' = zeta-1 (also for the empty mark).
*F.* The last R is the last letter of v (M >= 2); it has all p L's of v before it. Mark of c': an R before it, or empty; take the same: i' = i, z' = z.
*B.* v is unchanged; L with s becomes R with s+1. Same mark.
*C at the front.* x = R and the first letter of v is an R, V1, of gap g1; the pair has weight -3(M-2+g1). If the mark of c' is an R, it has z <= g1; take the same: i' = i-1, tau' = tau-1, so zeta' = zeta. If it is empty take V1: i = 1, z = g1, and zeta = min(g1,(1-tau)/2) = (1-tau)/2 = zeta' since tau >= 1.
*A at the front.* x = L, v = L v''. weight 3(N-y) <= 3(N-1), LR(v) loses q. Same mark, i' = i.
*D at the front.* x = R, v = L v''. If v'' begins with L, that letter becomes x, LR(v) loses 2q; same mark, i' = i. If v'' begins with an R, that R becomes x, v'' loses it, LR(v) loses q, the cost is N+6h-q+8+3tau. The mark of c' is the same R with i' = i-1; if it is empty take the first R of v (i = 1, zeta = (1-tau)/2 as above). QED

## 4. The potential

Let Q(u,H,X) = 3(u^2-u+uH-2XH-3uX+3X^2+X). With r = u-X and Y = H-X this is

    (Q0)  Q = 3[ r(r-1) + (r-X) Y ].

For integers u, h >= 0, tau in {0,...,4} and a half-integer Z (element of (1/2)Z) with Z+tau/2 <= u/2 put

    E_tau(u,h,Z) = 0 if u = 0;    E_tau(u,h,Z) = max{ 0, Q(u, h+tau/2, Z+tau/2) + (3/4)[tau odd] } if u >= 1.

    c'_tau(q,h) = max{ c_tau(q,h)/2 + kappa_tau,  (3/5)N + (6/5)(h-q) + (3/5)tau + lambda_tau },
    kappa = (-2,-1/2,-2,-1/2),   lambda = (0,6/5,0,6/5)     for tau = 0,1,2,3.

    C_tau(q,h;m) = sum_{j<m} c_tau(q-2j,h+j) = m c_tau(q,h) + 9m(m-1)/2.

An *option* at (tau,q,h,zeta) is a triple (m,e,Z), m >= 0 an integer, e in {0,1}, with u := q-2m-e >= 0, Z a half-integer, and

    (4)   Z <= zeta + m,     Z <= (q-2m-tau)/2 - e.

The second condition says X <= u/2 for X = Z+(tau+e)/2. The *value* of the option is

    C_tau(q,h;m) + e c'_tau(q-2m,h+m) + E_{tau+e}(u, h+m, Z).

V(tau,q,h,zeta) is the minimum of the values of all options (H := h+m+(tau+e)/2 is the second argument of Q). Finally let w = q-h-tau/2-N/3, t_+ = max(t,0),

    CAP(tau,q,h) = (11/200)N^2 - (1/2) w_+^2,         F = min(V, CAP).

**Formulas for Q** (each by expansion; also in `identities.py`):

    (Q1) Q(u,H,u/2) = (3/4)u^2-(3/2)u.
    (Q2) Q(u,H,X)-Q(u,H,X+1/2) = 3[H+3(u/2-1/2-X)+1/4].
    (Q3) Q(u+1,H+1,X+1) = Q(u,H,X) - 3(H-X).
    (Q4) Q(u+1,H+1,X+1/2)-Q(u,H,X) = 3(3u/2-2X-1/4).
    (Q5) Q(u,H,X) = Q(u-1,H+1/2,X-1/2) + 3X - 9/4.
    (Q6) Q(u,H+3/2,X+1/2) = Q(u,H,X) - 3H - 3/4.
    (Q7) Q(u,H+3/2,X)-Q(u,H,X) = (9/2)(u-2X).
    (Q8) with r = u-X, Y = H-X:  Q(u-2,H-1/2,X-1/2) = Q(u,H,X) - 9r - 3Y + 45/4.

By (Q2), E is non-increasing in Z on the allowed half-integers. Hence:
- the minimum over Z is attained at Z = min(zeta+m, (q-2m-tau)/2-e), and V, F are non-increasing in zeta;
- E_tau(u,h,Z) >= (3/4)u^2-(3/2)u for all u >= 0, and for u >= 1, E_tau is at least the expression Q+(3/4)[tau odd] ("raw value").
- if u = 1 and X = 1/2 then the raw value is -3/4 or 0, so E = 0.

Both terms of c'_tau(q,h) depend on q,h only through h-q and increase with h-q. We use the differences

    (5) c_{tau+1}(q,h) = c_tau(q,h)+3,   c_tau(q-1,h) = c_tau(q,h)+3,   c_tau(q,h+1) = c_tau(q,h)+3.

## 5. The main inequality

**Proposition 4.** Let N >= 70. In every line of Lemma 3, F(tau,q,h,zeta) <= cost + F(tau',q',h',zeta'). (All configurations satisfy h, q >= 0 and q+h <= N-1.)

It suffices to prove (I) CAP(before) <= cost + CAP(after), and (II) for every option (m,e,Z') after, F(before) <= cost + value(m,e,Z'). In (II) we name an option before. When we say "same m, e" we compare the three parts of the value.
In (II) if the part E before equals 0 it only remains to compare the parts C and c' (E after is >= 0); this will be true in all cases below, and we do not repeat it.

### 5.1 (I): CAP

We need (1/2)w'_+^2 - (1/2)w_+^2 <= cost.
* move, A inside, B with s = 1,2, E: w' = w and cost >= 0.
* C inside: w' = w-3, cost >= c_tau = -3w+5+(3/2)tau. If w <= 0 the left side is 0 <= 5. If 0 < w < 3 it is -w^2/2 <= 5-3w. If w >= 3 it is -3w+9/2 <= 5-3w. The D events (inside; front, then R) also have w' = w-3 and cost >= c_tau.
* C at the front, A at the front, D at the front then L: w' = w-3/2, cost >= 0 (N-q >= 1).
* B, s = 0 (tau = 0): w' = w-3/2, cost = N+1-3w. If w < 3/2: the cost is positive (N >= 70), left side <= 0. If w >= 3/2 the left side is -(3/2)w+9/8, and N+1-3w+(3/2)w-9/8 >= 0 because w <= N-1-N/3.
* F: w' = w-3/2, tau <= 2. From q+h <= N-1: q <= (N-1+w+tau/2+N/3)/2, so cost = N+3-(q-h)-q = N+3-(w+tau/2+N/3)-q >= 7/2-(3/2)w-(3/4)tau >= 2-(3/2)w. If w < 0 this is positive; if 0 <= w < 3/2 we need 2-(3/2)w+w^2/2 >= 0, true; if w >= 3/2 we need
  7/2-(3/4)tau-9/8 >= 0, true.

### 5.2 (II) for all events except F and B with s = 0

**Move; B with s = 1,2.** tau, q, h the same and zeta' <= zeta: every option after is an option before with the same value.

**E.** Before take (m,e,Z'+1). (4) holds; H and X are the same, so E is the same (tau and tau+2 have the same parity). C(after)-C(before) = 3m by (5) (tau+2, h-1), and c' after minus before is 3/2 for the first term and -6/5+6/5 = 0 for the second. (kappa, lambda depend only on the parity of tau.)

**C inside.** Before take (m+1,e,Z'): Z' <= zeta'+m <= zeta+m+1, and u, h+m, H, X agree: q-2(m+1) = q'-2m, h+m+1 = h'+m. So the values differ by c_tau(q,h) <= cost.

**A inside.** q' = q+1, h' = h+1, so c_tau is the same at both and C is the same; c' is the same. Let u' = q+1-2m-e, u = u'-1.

*u >= 1, same m, e.* Let X', H' belong to Z' and H = H'-1.
 (i) Suppose Z'-1/2 satisfies Z'-1/2 <= zeta+m. It also satisfies the second condition of (4) before, because that bound is 1/2 smaller than after. Take Z = Z'-1/2, X = X'-1/2 <= u/2. By (Q4), Q(u+1,H+1,X+1/2)-Q(u,H,X) >= 3(u/2-1/4) > 0.
 So E(before) <= E(after). This covers the case zeta' <= zeta+1/2.
 (ii) Otherwise zeta' = zeta+1 = z+1, cost >= 3(h-z), and Z' > zeta+m+1/2, so Z' = z+1+m. Take Z = Z'-1 = zeta+m. By (Q3) the raw value before is the raw value after plus 3(H-X) = 3(h+m-Z) = 3(h-z) <= cost.
*u = 0*: same (m,e), Z small enough; E = 0.
*u = -1*, i.e. q+1 = 2m+e. If e = 1 take (m,0): then u = 0, and we save c'_tau(1,h+1+m) >= (3/5)N > 0 (second term, h+m >= 0). If e = 0 then m >= 1; take (m-1,1): u = 0. The value before is C_tau(m-1)+c'_tau(1,h+m-1), after C_tau(m-1)+c_tau(2,h+m)+E.
 With t = h+m: c_tau(2,t) = N+3t-1+3tau; c'_tau(1,t-1) = max{ (N+3t-1+3tau)/2+kappa_tau, (3/5)N+(6/5)(t-2)+(3/5)tau+lambda_tau } <= c_tau(2,t). 

**D inside; D at the front, then R.** q' = q-1, h' = h+2, cost >= c_tau(q,h)+3h+3, zeta' <= zeta+2. Let u' = q-1-2m-e.
*u' >= 1*: before take (m+1,e,Z), so u = u'-1 >= 0. C_tau(q,h;m+1) = c_tau(q,h)+C_tau(q-1,h+2;m), because c_tau(q-2j-2,h+j+1) = c_tau(q-1-2j,h+2+j); c' is equal as well (h-q argument h-q+3m+3 in both). H = H'-1. So the allowance for E is 3h+3. If u = 0 done. Let u >= 1.
 If Z'-1/2 <= zeta+m+1, take Z = Z'-1/2 and conclude by (Q4) as in A(i) (the second bound in (4) is 1/2 smaller). Otherwise Z' = zeta+m+2, zeta' = zeta+2, so the mark is nonempty, and zeta >= -1 (z >= 0, i >= 1, tau <= 3).
 Take Z = Z'-1 = zeta+m+1; by (Q3) the raw value grows by 3(H-X) = 3(h+m+1-Z) = 3(h-zeta) <= 3h+3.
*u' = 0*: q = 2m+1+e. C_tau(q-1,h+2;m) = C_tau(q,h;m)+9m. If e = 0 take (m,1): u = 0, and we need c'_tau(1,h+m) <= cost+9m; here cost+9m >= N+6h-3(2m+1)+8+3tau+9m = N+6h+3m+5+3tau, and
 c'_tau(1,h+m) = max{(N+3h+3m+2+3tau)/2+kappa_tau, (3/5)N+(6/5)(h+m-1)+(3/5)tau+lambda_tau} is smaller. If e = 1 take (m+1,0): u = 0, we need c_tau(q-2m,h+m) = c_tau(2,h+m) = N+3h+3m-1+3tau <= cost+9m+c'_tau(1,h+2+m);
 cost+9m >= N+6h-3(2m+2)+8+3tau+9m = N+6h+3m+2+3tau. True.

**C at the front.** tau' = tau-1, q' = q-1, h' = h+1, zeta' = zeta, cost >= 3z+3[tau=3]. Same (m,e,Z'): the two bounds in (4) are the same before and after. u = u'+1 >= 1. By (5), c_{tau-1}(q-1,h+1) = c_tau(q,h)+3, so C after is larger by 3m.
c'_{tau-1}(q-1-2m,h+1+m)-c'_tau(q-2m,h+m): first term 3/2+kappa_{tau-1}-kappa_tau = 0, 3, 0 for tau = 1,2,3; second term 12/5-3/5+lambda_{tau-1}-lambda_tau = 3/5, 3, 3/5. So it is >= 0, and >= 3 for tau = 2.
Let t = tau+e, X = Z'+t/2. After, the arguments are (u-1,H+1/2,X-1/2). By (Q5) and the parity terms, raw(before)-raw(after) = 3X-9/4 +- 3/4 (+ for t odd) = 3Z'+3[t>=3] (check t = 1,2,3,4).
If u' >= 1, E(after) >= raw(after), and 3Z' <= 3zeta+3m <= 3z+3m is covered by the cost and C; the extra 3 (when t >= 3) is covered by the cost if tau = 3, and by c' if tau = 2, e = 1.
If u' = 0, then u = 1, q = 2m+e+1; before take Z = (q-2m-tau)/2-e = (1-t)/2, i.e. X = 1/2, so E = 0. It is allowed: (1-t)/2 <= 0 <= z+m and (1-t)/2 <= (i-tau)/2+m as i >= 1.

**A at the front.** tau' = tau+1, h' = h+1, q' = q, zeta' <= zeta, tau <= 2. Same (m,e,Z') (the second bound in (4) is larger before). C after is larger by 6m, c' after minus before is >= 3-3/2 resp. 6/5+3/5-6/5 > 0. With t = tau+e: X = X'-1/2, H = H'-3/2. By (Q6), for u >= 1, raw(before) - raw(after) = 3H+3/4 +- 3/4 (+ for t odd)
= 3h+3m+(3/2)t+(3/2)[t odd]. This must be <= cost+6m. As the event removes an L of v, p >= 1 and N-q >= h+2. tau = 0: the cost is >= 4 and + 3h, and (3/2)t+(3/2)[t odd] <= 3. tau = 1 (t <= 2): cost >= 3h+7, needed 3h+3. tau = 2 (t <= 3): cost >= 3h+7, needed 3h+6.

**D at the front, then L.** tau' = tau-1, h' = h+2, q' = q, zeta' <= zeta+1/2. Take (m,e,Z'-1/2): allowed. C after larger by 3m; c' after minus before: 3-3/2+(kappa_{tau-1}-kappa_tau) >= 0, 12/5-3/5+(lambda_{tau-1}-lambda_tau) >= 3/5. X = X', H' = H+3/2, so by (Q7) and X <= u/2, raw(before) <= raw(after)+3/4, and cost >= 3.

### 5.3 (II) for B with s = 0

tau = 0, tau' = 3, q, h the same, cost b0 = 2N+3h-3q+1, zeta' = min(z,(i-3)/2) (or -3/2 for the empty mark) <= zeta. Given (m,e,Z') after, u = q-2m-e, H' = h+m+(3+e)/2, X' = Z'+(3+e)/2 <= u/2, r = u-X' >= 0, Y = H'-X' = h+m-Z' >= 0
(as Z' <= zeta'+m <= h+m). C_3(q,h;m) = C_0(q,h;m)+9m.

*u >= 2.* Before take m+1 and the same e; C_0(q,h;m+1) = C_3(q,h;m)+c_0(q,h). c'_0(q-2m-2,h+m+1)-c'_3(q-2m,h+m) is -3/2 for the first term and 18/5-9/5-6/5 = 3/5 for the second, so at most 3/5.
 If X' <= u/2-1/2 take Z = Z'+1 (allowed: zeta' <= zeta; X = X'-1/2 <= (u-2)/2), H = H'-1/2. By (Q8), raw(before) <= raw(after)-9r-3Y+45/4+3/4. So value(before)-value(after) <= N+3h-3q+5+3/5+12 <= b0, since N >= 17.
 If X' = u/2 take Z = Z'+1/2, so X = (u-2)/2 (allowed). By (Q1) raw(before) <= raw(after)-(3u-6)+3/4, and N+3h-3q+5+3/5+3/4 <= b0.
*u = 1.* Same m, e; C and c' are not larger before. Take X = 1/2, i.e. Z = (1-e)/2, if allowed: E = 0. Since zeta >= 0, it is allowed unless m = e = 0 and zeta = 0; then q = 1, and Z = 0 has E = max(0,Q(1,h,0)) = 3h <= b0 = 2N+3h-2.
*u = 0.* Same m, e; E = 0.

### 5.4 (II) for F

tau is 1 or 2, tau' = tau+1, q' = q-1, h' = h, zeta' <= zeta, cost f = N+h-2q+3. By (5) C_{tau+1}(q-1,h;m) = C_tau(q,h;m)+6m. Recall N-h-q >= 1.

*Option (m,1,Z') after.* Before take (m+1,0,Z'+1): u = q-2m-2 = u'; H = h+m+1+tau/2 = H', X = Z'+1+tau/2 = X', same parity, and (4) holds. So E is equal. Needed: c_tau(q,h)+9m <= f+6m+c'_{tau+1}(q-1-2m,h+m). With the first term of c' the right side minus the left side is at least
(N-h-q)/2 + (3/2)m + 7/2 - (3/2)tau + kappa_{tau+1} >= 1/2 for tau = 1 and for tau = 2.

*Option (m,0,Z') after, when q <= N/3+4m+2.* Before take (m,1,Z'): u = q-2m-1 = u', H and X and the parity agree, (4) holds. Needed: c'_tau(q-2m,h+m) <= f+6m. First term: f+6m-(N+3h-3q+9m+5+3tau)/2-kappa_tau = (N-h-q)/2+1/2+(3/2)m-(3/2)tau-kappa_tau >= 0 for tau = 1 (1/2+1/2-3/2+1/2 = 0) and tau = 2 (1/2+1/2-3+2 = 0).
Second term: f+6m-(3/5)N-(6/5)(h-q+3m)-(3/5)tau-lambda_tau = (2/5)N-h/5-(4/5)q+(12/5)m+3-(3/5)tau-lambda_tau >= (1/5)N-(3/5)q+1/5+(12/5)m+6/5 (used h <= N-1-q), which is >= 0 when q <= N/3+4m+7/3.

*Option (m,0,Z') after, when q > N/3+4m+2.* We show that its value is >= CAP(after); then CAP(before) <= f+CAP(after) by (I) finishes. Let q' = q-1 = N/3+y, so 4m+1 < y <= 2N/3. By (5) and h >= 0, C_{tau+1}(q',h;m) >= m(N-3q')+(9/2)m^2 = -3my+(9/2)m^2, and
E >= (3/4)(q'-2m)^2-(3/2)(q'-2m) >= (3/4)(N/3+y/2)^2-(3/2)N = N^2/12+Ny/4+(3/16)y^2-(3/2)N. The function -3my+(9/2)m^2 decreases for m <= y/3, so for m <= y/4 it is at least -(15/32)y^2. Together the value is at least
N^2/12 + y(N/4-(9/32)y) - (3/2)N >= N^2/12-(3/2)N >= (11/200)N^2 >= CAP, because (9/32)(2/3) < 1/4 and N >= 53. QED (Proposition 4)

## 6. From the inequality to the number of steps

**Proposition 5.** Let N >= 70. For every illegitimate configuration c the number of steps that can be made before a legitimate configuration is reached is at most Psi(c) := Phi(c)-Pos(c).

*Proof.* Induction on that number (it is finite). Let c -> c' be the first step. By Lemma 2 it suffices to show

    (6)  Phi(c) >= weight + Phi(c')   if c' is illegitimate,      Phi(c) >= weight + Pos(c')   if c' is legitimate.

If c' has at least 2 letters: take the mark of c' at which F is minimal and the mark of c from Lemma 3. Since Phi-differences are cost + weight up to the F-terms, Proposition 4 gives Phi(c) >= weight+Phi(c'). (c has at least 2 letters, being illegitimate.)

So for legitimate c' with 2 letters it is enough that Phi(c') >= Pos(c'). We need the values of Phi for short words. Below "ref" is 2LR(v)+W-(N+11)/3, and F <= V is bounded by one option:

| word | (s,tau) | ref | bound for F |
|---|---|---|---|
| RL | (0,1) | 3N-7 | 0 (q = 0) |
| LR, R at N | (0,0) | 7N-11 | 2N-4 (option m = 0, e = 1: c'_0(1,N-2) = max(2N-4,(9N-18)/5)) |
| RR | (1,3) | -2 | 0 (mark i = 1: zeta = -1, m = 0, X = 1/2) |
| LL | (2,1) | 5N-8 | 0 |
| RLL | (1,3) | 3N-8 | 0 |
| LRL | (1,2) | 7N-12 | 0 (i = 1: zeta = -1/2, X = 1/2) |
| RLR | (2,2) | 5N-9 | 0 (same) |
| RRL | (2,2) | 5N-11 | 0 (same) |
| RLRR | (1,3) | 7N-11 | 3/4 (last R: i = 2, zeta = -1/2, X = 1, raw value 3/4) |

By Lemma 1 a legitimate c' with two letters is one of: an adjacent RL, Pos = -1 <= 3N-7; LR with the R at N, Pos <= N-1 <= 5N-7; RR with the second R at N and the first at j, Pos = -(N-j), which is <= -2 <= Phi if j <= N-2.
There remains c' = RR at (N-1,N). It comes from an illegitimate c. By a move? Then c is RR at (N-2,N), which is legitimate (only machine N-2 is enabled), no. B: the first R is at 1 < N-1, no. C, E, F create an L that stays in the word, no. A: from LLR the new R at y has the other R beyond y+1, no; from RLL the last R is at y <= N-1, no.
D at (y,y+1): the pair stood inside RRRL (then N is occupied by the vanished L or empty, no), RRLR (the remaining R's are at <= y-1 and >= y+2, not adjacent, no), or RLRR as its first two letters. In that case Phi(c) >= 7N-11-3/4 > -1 = weight+Pos(c'). So (6) holds.

If c' has at most one letter (then Pos(c') <= N-1 if it is L, <= 0 if it is R or empty), the step is one of: RR -> L by C at y; c is illegitimate, so its second R is not at N, y+1 <= N-1, and weight+Pos(c') = -2(N-y-1) <= -2 <= Phi(c). LL -> R by A at y: weight+Pos(c') = 2(N-y) <= 2N-2 <= 5N-8.
RL -> empty: 0 <= 3N-7. RLL -> L, LRL -> L by D: N-1 <= 3N-8, 7N-12. RLR -> R, RRL -> R: 0. QED

## 7. The start: Psi(c) <= L(n) for n >= 71

Let c be any configuration with M >= 2 letters. Fix the first letter and p, q, h.

**Lemma 6.** -Pos(c)+2LR(v) <= st + h[x = L, q = 0], where st = -+(N-1) + sum_{j=1..q}(N-1-j) - sum_{j=1..p}(N-1-q-j) + hp (upper sign for x = L).
*Proof.* Let the k-th letter be at k+u_k; 0 <= u_1 <= u_2 <= ... <= h. -Pos = -sum d_k(N-k)+sum d_k u_k. The sum -sum_{v} d_k(N-k)+2LR(v) does not depend on the order of the letters in v: exchanging neighbours L,R -> R,L changes the first part by +2 and the second by -2. For the order R^qL^p it gives the terms of st. In sum d_k u_k the L's of v
contribute at most hp and the R's of v at most 0; x = L contributes u_1, which is at most the u of the first R of v if q >= 1, and at most h if q = 0; x = R contributes <= 0. QED

Let U = st + W - (N+11)/3. Then Psi(c) <= U + h[x=L,q=0] - min over marks of F. Put, for m >= 0, **a = q-3m-h-tau/2**. By expansion (`identities.py`),

    (7)  U = C_tau(q,h;m) + 3a(a-1) + (3/4)[tau odd] + F(n,a) + k,      k = -h^2-(tau/2)(N-a-tau/2)+k_0,

with k_0 = 0,0,1/8 for (L,0),(L,1),(L,2) and k_0 = -7/8,-11/8,-1 for (R,0),(R,1),(R,2). Here F(n,a) is the polynomial of the statement also for non-integral a. Since a <= q-tau/2 <= N-1-tau/2: k <= 0 for tau even, and for tau odd

    (8)  k <= -(1/2)(N-a-1/2)+1/8   (for tau = 3 because (3/2)(N-a-3/2) >= (1/2)(N-a-1/2) when a <= N-2),   k + 3/4 <= 3/8.

Facts about L(n), n >= 71. Let B0 = F(n,0) = (11n^2-27n-8)/6.
* (L1) If tau is even and a is an integer then F(n,a) <= L(n). Indeed x v has s = +-1+p-q (mod 3), and N = 1+p+q+h, so 2q+h = N, N-1, N-1 (mod 3) for (L,0), (L,1), (R,2), hence 2a = 2q-2h-tau = 2q+h-tau = N (mod 3). If 0 <= a <= (n-2)/3, F(n,a) is in the maximum. If a < 0 or a > (n-2)/3 (> (2n+17)/21), then F(n,a) <= B0.
* (L2) L(n) >= B0, since F(n,1), F(n,2) >= B0 for n >= 13.
* (L3) L(n) >= B0+(2n+17)^2/504-63/8: a(2n+17-21a)/6 has its maximum (2n+17)^2/504 at a0 = (2n+17)/42, and some admissible a is within 3/2 of a0 (for n >= 71, 3/2 <= a0 <= (n-2)/3-3/2); (7/2)(9/4) = 63/8.
* (L4) F(n,-b)+3b(b+1) = B0-b(2n-1+3b)/6 <= B0 for b >= 0.

**q = 0.** Then F(tau,q,h,zeta) = 0 (the only option is m = e = 0; CAP > 0), a = -b with b = h+tau/2, and by (7), (L4) Psi <= B0-b(2n-1+3b)/6+(3/4)[tau odd]+k+h <= B0 (for tau odd, k+3/4 <= 0 since a < 0; (2n-1)b/6 >= h). OK by (L2). From now on q >= 1.

**CAP.** Use (7) with m = 0; then a-N/3 = w and F(n,a)+3a(a-1) = B0+N^2/18+a/6-w^2/2. So U-CAP <= B0+N^2/18+N/6+3/8-(11/200)N^2. By (L3) L(n)-(U-CAP) >= (2N+19)^2/504-63/8-N^2/1800-N/6-3/8 > 0 for N >= 70 (at N = 70: 50.1-7.9-2.8-11.7-0.4 = 27.3; the derivative is positive).

**Options (m,0,Z).** Let u = q-2m, X = Z+tau/2, r = u-X. By (4) and zeta <= h: H-X = h+m-Z >= 0, X <= u/2, r >= a, r >= u/2. The value of the option is C_tau(q,h;m)+E with, for u >= 1, E >= 3r(r-1)+(3/4)[tau odd] by (Q0).
(For u = 0, X = 0 may be taken: zeta+m >= -tau/2. Then a <= r = 0.)
- a >= 1/2: then u >= 1 (else 0 = r >= a) and r(r-1) >= a(a-1), so U - value <= F(n,a)+k. For tau even this is <= L(n) by (L1). For tau odd, by (8) it is at most F(n,a)+a/2-N/2+3/8 <= B0+(2n+20)^2/504-n/2+7/8 = B0+(2n+17)^2/504+(12n+111)/504-n/2+7/8 <= L(n) by (L3), as n >= 19.
- a <= 0, a = -b: E >= 0, so by (7), (L4) U - value <= B0+(3/4)[tau odd]+k <= B0 <= L(n) (for tau odd, a <= -1/2 and (8) give k+3/4 <= -N/2+7/8).

**Options (m,1,Z).** Now u = q-2m-1, X = Z+(tau+1)/2 <= u/2, r = u-X >= a-3/2 =: b, r >= u/2; again H-X = h+m-Z >= 0. The value is C_tau(q,h;m)+c'+E with
c' = c'_tau(q-2m,h+m) >= (3/5)N+(6/5)(h-q+3m)+(3/5)tau+lambda_tau = (3/5)N-(6/5)a+lambda_tau (second term), and E >= 3r(r-1)+(3/4)[tau even] if u >= 1; E >= 0 always. (If u = 0, X = 0 may be taken: (4) for X = 0 is -(tau+1)/2 <= zeta+m, true. Then b <= r = 0.)

*tau even* (a integer, k <= 0, lambda = 0).
- a >= 2: b >= 1/2, so u >= 1 and r(r-1) >= b(b-1). 3a(a-1)-3b(b-1) = 9a-45/4. So U - value <= F(n,a)+9a-12-(3/5)N+(6/5)a = F(n,a)+(51/5)a-12-(3/5)N.
  If 21a <= N+41, this is <= F(n,a), since (51/5)(N+41)/21-12 <= (3/5)N for N >= 70. If 21a > N+41, use F(n,a) = F(n,a-3)+N+41-21a: the bound is F(n,a-3)+(2/5)N+29-(54/5)a <= F(n,a-3), since (54/5)(N+41)/21 >= (2/5)N+29 for N >= 70. Both are <= L(n) by (L1) (a and a-3 are in the same class mod 3).
- a = 1: E >= 0, 3a(a-1) = 0, c' > 0: U - value <= F(n,1) <= L(n). - a <= 0: c' > 0, and U - value <= B0 as above.

*tau odd* (a in 1/2+Z, lambda = 6/5, (8)).
- a >= 5/2: b >= 1. U - value <= F(n,a)+k+3/4+9a-45/4-(3/5)N+(6/5)a-6/5 <= F(n,a)+(107/10)a-(11/10)N-11.325. The maximum over a of a(2n+17-21a)/6+(107/10)a is (2n+81.2)^2/504 <= (2n+17)^2/504+0.51n+12.51. So the bound is at most B0+(2n+17)^2/504-0.59n+2.3 <= L(n) by (L3), as n >= 18.
- a = 3/2: 3a(a-1)+3/4 = 3, F(n,3/2) = B0+n/2-29/8, k <= -N/2+9/8, c' >= (3/5)N-3/5: U - value <= B0+1.6-(3/5)N < B0.
- a = 1/2: 3a(a-1)+3/4 = 0, F(n,1/2) = B0+(2n+6.5)/12, k <= -N/2+5/8, c' > 0: U - value < B0.
- a < 0: as for options (m,0,Z), with c' > 0.

Hence Psi(c) <= L(n) for all c, and with Proposition 5, **T(n) <= L(n) for all n >= 71.** QED

## 8. 9 <= n <= 70

For these n we use the best potential of the same shape, computed by recursion. A *state* is (x; i,d,p; z): first letter x, i+d = q, p, h = N-1-p-q >= 0, and 0 <= z <= h if i >= 1 (z absent if i = 0). Let Y(state) be the maximum, over all paths in the following list of transitions, of the sum of their weights plus a terminal value.
Always k means M-2 = p+q-1; new z's are capped at the new h; a transition is allowed only if the new numbers are >= 0. w0 = 3(N-2)-3q.

    lower z:  z -> z-1, weight 0
    B (x=L):  x -> R, 2N-1
    E (s=0, h>=1, and z>=1 if i>=1):  p+1, z-1, weight 1
    F (s=2, d>=1):  d-1, p+1, weight 1-2p
    A:  p-2 and  [i>=1: i+1, w0-(d+1)]; [d+1, w0]; [i>=1: d+1, z+1, w0-3(h-z)]; [i>=1: i+1, w0-d]; [i>=1: i+1, z+1, w0-d-3(h-z)]; [i=0: i=1, z=h+1, w0-d]
    C:  p+1 and  [i>=3: i-2, -3p-(d+1)-3z]; [d>=2: d-2, -3p]; [d>=2, i>=1: d-2, z+1, -3p]
    D:  p-1 and  [i>=2: i-1, -2(d+1)]; [d>=1: d-1, z+2, weight 0]
    C front (x=R, i>=1):  x=L, i-1, -3k-3z
    A front (x=L, p>=1):  x=R, p-1, 3(N-1)-2q
    D front (x=R):  [p>=2: x=L, p-2, -4q];  [p>=1, i>=1: i-1, p-1, -2q]
    terminal values:  L: N-1;  R: 0;  RL: 0;  RR: -2 (no transitions from RR);  word class x=R, p=1, q=2: may stop with -5.

**Lemma 7.** With Phi_Y(c) = 2LR(v)+max over marks of c of Y(x;i,d,p;z), z the gap of the mark, Proposition 5 holds for every N >= 8 with Phi_Y in place of Phi.
*Proof.* The proof of Lemma 3 lists, for each event and each mark of c', a mark of c; the pairs that occur and the bounds of the weight + change of 2LR(v) are exactly the transitions above
(A: weight 3(N-2)-3q-a'-d'-3hl; C: -3p-a'-d'-3hr; D: -2a'-2d'; in the cases with a mark right of the pair d' >= d+1; for a new R d' = d; for C with the mark right of the pair hr >= z). When the listed z' is larger than the gap of the mark of c' we use "lower z". For the new R with z' = h-hl+1 and an R to its left of gap z >= h-hl: if z >= z', use the fourth A-transition and lower z; if z = z'-1, hl = h-z, the fifth.
So Phi_Y(c) >= weight+Phi_Y(c') whenever c' has at least two letters. The short words are treated as in Section 6: legitimate c': RL: Phi_Y >= 0 >= -1; LR: B then RR gives Y >= 2N-1-2 >= N-1 >= Pos; RR with the first R at j <= N-2: -2; RR at (N-1,N) arises only from RLRR, where Phi_Y >= 2*2-5 = -1.
c' with at most one letter: RR -> L: Phi_Y(RR) = -2 >= -2(N-y-1); LL -> R: Y >= 3(N-1) >= 2(N-1) by the transition "A front"; RL -> empty: 0; RLL -> L, LRL -> L: by the D transitions Y+2LR >= N-1; RLR -> R and RRL -> R: >= 0 in the same way. QED

The recursion is well-founded: every transition except "lower z" lowers 5M+psi(x,s), psi(L,.) = (6,0,3), psi(R,.) = (2,-4,-1), by at least 1. With Lemma 6,

    T(n) <= max over (x;i,d,p) with p+q >= 1 of  st + h[x=L,q=0] + Y(x;i,d,p;h).

(Y does not decrease in z.) `rel1.cpp` evaluates the right side. For every n = 9,...,70 the result is exactly L(n) (file `dp_9_70.txt`); `dp.py` is an independent implementation written from the list above, run for 9 <= n <= 30 with the same results. With Section 2, T(n) = L(n) for 9 <= n <= 70. Values:
n = 9..26: 109, 137, 170, 212, 250, 296, 348, 396, 455, 517, 575, 647, 719, 787, 872, 954, 1034, 1130. Together with Section 7 the Theorem is proved. **QED**

## 9. Checks made (not used in the proof)

* `identities.py`: all costs in Lemma 3, (Q0)-(Q8), (7), and the algebra of Section 7, symbolically.
* `endtoend.cpp`: the potential of Sections 3-4 evaluated in exact integers on real configurations run with the original x_i rules. For n = 71, 72, 73, 74, 90, 100, 141, 400, 1000, over 19 million steps from random, block-structured and extremal starts: inequality (6) and Psi <= L(n) were never violated; minimal slack 0 in both.
* `ftest3.cpp`: Proposition 4 and the start bound on **all** states of Section 8, n = 40, 61, 80, 90, 100 (with 0.65 or 0.6 as the coefficient in c'): no violation, start bound exactly L(n).
* `chk1.cpp`: Lemma 7 on all configurations, 5 <= n <= 12, against the exact longest path. The recursion even gives the true T(n) for n = 5,...,8 (22, 39, 57, 79).
* `rel1.cpp` also gives exactly L(n) for all n = 71,...,160 and for n = 175, 180, 181, 182, 191, 200.

## 10. What the potential means (schedules)

The reference function W makes all events of the extremal execution free and all other events cost something: an A costs 3 x (holes to the left of the pair), a front C costs 3 x (gap), an inner C costs about N+3h-3q. So an execution is a schedule of events with these costs,
T = (constant of the start) - (total cost), and the question is the cheapest schedule. If no inner C, D, F is used, the R's form a queue: front C's consume it, A's refill it, each E needs gap >= 1 at the last R. Its cheapest cost is given in closed form by Q, and it does not depend on the order in which A's and front C's are done
(this is the exchange argument, and why many different extremal executions exist). V says that every schedule is at least as expensive as a normal form: first m inner C's, then at most one single removal of an R (e), then the pure queue schedule. Proposition 4 is the statement that any first event followed by a normal form is not cheaper than a normal form.
The m inner C's turn the start value of q into F(n,q-3m) exactly, which is why the maximum over a appears.
