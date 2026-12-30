# Directed Hamiltonian cycles in Cayley digraphs of nilpotent groups whose primes exceed their number

## Main theorem

> **Theorem.** Let $G \ne 1$ be a finite nilpotent group whose order has $t$ distinct prime divisors, all greater than $t$, and let $T$ be a generating set of $G$.
>
> 1. If some homomorphism $f : G \to \mathbb{Z}/p$, $p$ prime, has $f(s) = 1$ for all $s \in T$, then the Cayley digraph $\mathrm{Cay}(G;T)$, with arcs $g \to gs$ for $s \in T$, has a directed Hamiltonian cycle.
> 2. This holds in particular if $|T|$ is the minimum number of generators of $G$.

This text and the Lean proof were written by AI agents (Claude models). The text has not been refereed; the Lean proof is the check.

Credit. The case $t = 1$ is Theorem 6.1 of D. Witte, *Cayley digraphs of prime-power order are hamiltonian*, [J. Combin. Theory Ser. B 40 (1986), 107–112](https://doi.org/10.1016/0095-8956(86)90068-7), for every generating set $T$. The case where the differences $ab^{-1}$ ($a, b \in T$) generate a $p$-group is Corollary 3.3 of Morris, [arXiv:1103.5293](https://arxiv.org/abs/1103.5293). Lemma 3 below is Lemma 2.4 of Maghsoudi, Marušič and Miraftab, [arXiv:2611.13415](https://arxiv.org/abs/2611.13415). The paper of Duan and Huang, [*On Hamiltonian Property of Cayley Digraphs*](https://doi.org/10.1007/s10255-024-1023-9) (2024), was not read, only its abstract; overlap with it is not excluded.

The idea is to lift a cycle from a quotient by any normal subgroup $H$, keeping in some layers several labels undecided, and to decide them one quotient at a time.

## 1. Conventions

Groups are finite. $\pi(G)$ is the set of primes dividing $|G|$, and $d(G)$ is the minimum number of generators of $G$. For $D \subseteq K$, $\langle D \rangle^K$ is the normal closure of $D$ in $K$. $\Phi$ denotes the Frattini subgroup and $V(K) = K/\Phi(K)$. A subset of $K$ generates $K$ if and only if its image generates $V(K)$.

Let $K$ be nilpotent, with Sylow subgroups $K_p$. Then $K$ is the direct product of the $K_p$, and $V(K)$ is the direct sum of the $\mathbb{F}_p$-spaces $V_p(K) = K_p/\Phi(K_p)$. The commutator subgroup lies in $\Phi(K)$. So $V(K)$ is commutative and $K$ acts trivially on it by conjugation. We write $V(K)$ additively. The *$p$-part* of an element of $V(K)$ is its component in $V_p(K)$.

A directed Hamiltonian cycle of a digraph on $n$ vertices is a bijection $c$ from $\mathbb{Z}/n$ to the vertices with arcs $c(i) \to c(i+1)$. For one vertex it is the loop. "Cycle" below means directed Hamiltonian cycle, and "connected" means strongly connected.

## 2. Layered digraphs

Let $m \ge 1$ and let $A_0, \dots, A_{m-1}$ be non-empty subsets of $K$, indexed by $\mathbb{Z}/m$. $L(K;A)$ is the digraph on $\mathbb{Z}/m \times K$ with arcs $(i,k) \to (i+1, ka)$, $a \in A_i$. $\mathrm{Cay}(K;A_0)$ is the case $m = 1$. A *difference* of layer $i$ is an element $ab^{-1}$ with $a, b \in A_i$.

**Connectedness.** *$L(K;A)$ is connected if and only if $W = A_0A_1\cdots A_{m-1}$ generates $K$.*

*Proof.* One turn through the layers leads from $(0,k)$ to exactly the vertices $(0,kw)$, $w \in W$. So the vertices $(0,k)$ reachable from $(0,1)$ are those with $k$ a product of elements of $W$; as $K$ is finite, these $k$ form the subgroup $\langle W \rangle$. If $L(K;A)$ is connected, $\langle W \rangle = K$. Conversely let $\langle W \rangle = K$. From any vertex one gets forward to layer $0$, and from there to all of layer $0$. The vertex $(i,k)$ is reached from $(0,kp^{-1})$, where $p$ is a product of labels of the layers $0, \dots, i-1$. ∎

**(D)** *If $K$ is nilpotent and the images of the differences of all layers generate $V(K)$, then $L(K;A)$ is connected.*

*Proof.* $V(K)$ is commutative, so $W$ maps to a sumset, and the differences of this sumset contain the images of the differences of each $A_i$. Hence $\langle W \rangle\Phi(K) = K$ and $\langle W \rangle = K$. ∎

**(C)** *If every $A_i = \{a_i\}$ has one element, $L(K;A)$ has a cycle if and only if $g = a_0a_1\cdots a_{m-1}$ generates $K$.*

*Proof.* Every vertex has one outgoing arc. The walk from $(0,1)$ is at $(0,g^r)$ after $mr$ steps. If $g$ generates $K$, it visits all $m|K|$ vertices before it closes. Conversely, a digraph with a cycle is connected, so $W = \{g\}$ generates $K$. ∎

**Lemma 1 (passing to a normal subgroup).** *Let $H$ be normal in $K$, let $C_i \subseteq A_i$ be non-empty, and let $L(K/H;\, C \bmod H)$ have a cycle. Put $M = m|K/H|$. Let $(i_n, Hk_n)$, $n \in \mathbb{Z}/M$, be its vertices in order and $c_n \in C_{i_n}$ a label of its $n$-th arc. Put*

$$
A'_n = \{\, k_n c k_{n+1}^{-1} : c \in C_{i_n},\ Hc = Hc_n \,\}.
$$

*Then $A'_n \subseteq H$, and if $L(H;A')$ has a cycle, so has $L(K;A)$.*

*Proof.* We have $Hk_nc = Hk_nc_n = Hk_{n+1}$, so $A'_n \subseteq H$. The map $(n,h) \mapsto (i_n, hk_n)$ is a bijection from $\mathbb{Z}/M \times H$ to $\mathbb{Z}/m \times K$. It sends the arc $(n,h) \to (n+1,\, hk_nck_{n+1}^{-1})$ to $(i_n, hk_n) \to (i_n+1,\, hk_nc)$, which is an arc of $L(K;A)$. ∎

Call layer $i$ *reserved* if $C_i$ is constant modulo $H$. For a reserved layer $i$ and $x \in K/H$ there is exactly one $n$ with $i_n = i$ and $Hk_n = x$; call it the *copy* $(i,x)$. For it $A'_n = k_nC_ik_{n+1}^{-1}$, and the differences of $A'_n$ are the elements $k_n(ab^{-1})k_n^{-1}$ with $a, b \in C_i$: **copies differ by conjugation.**

**Lemma 2.** *Let $K$ be nilpotent, and let $H$ be the normal closure in $K$ of the differences $ab^{-1}$ ($a, b \in C_i$) of some set of reserved layers. Then the differences of the copies of these layers in $L(H;A')$ generate $V(H)$. In particular $L(H;A')$ is connected.*

*Proof.* $H$ is generated by the elements $k(ab^{-1})k^{-1}$, $k \in K$. Let $n$ be the copy $(i,Hk)$ and write $k = hk_n$ with $h \in H$. Conjugation by $h$ is trivial on $V(H)$, so $k(ab^{-1})k^{-1}$ has the same image in $V(H)$ as $k_n(ab^{-1})k_n^{-1}$. The last claim is (D). ∎

## 3. One prime

**Lemma 3.** *If $K$ is a $q$-group, $q$ prime, and $L(K;A)$ is connected, it has a cycle.*

*Proof.* Induction on $|K|$. If all $A_i$ have one element, use connectedness and (C); this includes $K = 1$. Otherwise let $s$ be a layer with $|A_s| \ge 2$ and let $H = \langle ab^{-1} : a, b \in A_s \rangle^K \ne 1$.

(i) *$H \ne K$.* $L(K/H;\, A \bmod H)$ is connected, so it has a cycle by induction. Layer $s$ is reserved, with $C = A$. By Lemma 2 $L(H;A')$ is connected. By induction it has a cycle, and Lemma 1 gives one of $L(K;A)$.

(ii) *$H = K$.* The differences of $A_s$ generate $V(K)$. Keep one label $a_i$ in each layer $i \ne s$, and let $v \in V(K)$ be the sum of the images of these $a_i$. The elements $\bar a + v$, $a \in A_s$, have the same differences as the images $\bar a$, so they span the $\mathbb{F}_q$-space $V(K)$. Choose $B \subseteq A_s$ such that $b \mapsto \bar b + v$ is a bijection from $B$ to a basis of $V(K)$, and replace $A_s$ by $B$. The product set of the layers now maps onto this basis, so the digraph is still connected. If $|B| = 1$, use (C). If not, let $f : K \to \mathbb{F}_q$ be the homomorphism through $V(K)$ with value $1$ on the basis. Then $ab^{-1} \in \ker f \ne K$ for $a, b \in B$, so we are in case (i). A cycle of the smaller digraph is one of $L(K;A)$. ∎

The Lean proof follows this version; an earlier written version rotated the indices so that $s = 0$ and took $B$ minimal instead of choosing it through a basis.

## 4. Rich digraphs

Let $\mathcal{P}$ be a finite set of primes. Let $K$ be nilpotent. $L(K;A)$ is *rich* (relative to $\mathcal{P}$) if there are

- a nilpotent group $X \ne 1$ with $\pi(X) \subseteq \mathcal{P}$, acting on $V(K)$ such that for each prime $p$ the elements of $X$ of order prime to $p$, that is the Sylow $p'$-part $X_{p'}$, act trivially on $V_p(K)$;
- a finite set $J$ and distinct layers $n(j,x)$ ($j \in J$, $x \in X$) with label sets $\{a_0^{j,x}, \dots, a_{r_j}^{j,x}\}$;
- vectors $v_{j,i} \in V(K)$, $1 \le i \le r_j$, such that $a_i^{j,x}(a_0^{j,x})^{-1}$ has image $x \cdot v_{j,i}$ in $V(K)$, and all $x \cdot v_{j,i}$ together generate $V(K)$.

Nothing is asked of the other layers.

**(P)** *Let $K$ be nilpotent with $\pi(K) \subseteq \mathcal{P}$. Let $H \ne K$ come from Lemma 1, where $H$ is the normal closure of the differences of a non-empty set $J$ of reserved layers. Then $L(H;A')$ is rich, with $X = K/H$ acting by conjugation, $n(j,x)$ the copy $(j,x)$, and $v_{j,i}$ the image of $c_ic_0^{-1}$ in $V(H)$ for $C_j = \{c_0, c_1, \dots\}$.*

*Proof.* $H$ acts trivially on $V(H)$ by conjugation, so $X$ acts. $X$ is nilpotent, $X \ne 1$, and $\pi(X) \subseteq \pi(K) \subseteq \mathcal{P}$. An element of $K/H$ of order prime to $p$ has a representative in $K$ of order prime to $p$. This commutes with $K_p$ because $K$ is nilpotent, so it acts trivially on $V_p(H)$. In the copy $n = (j,x)$ the labels are $k_nc_ik_{n+1}^{-1}$, and $(k_nc_ik_{n+1}^{-1})(k_nc_0k_{n+1}^{-1})^{-1} = k_nc_ic_0^{-1}k_n^{-1}$ has image $x \cdot v_{j,i}$. The generation of $V(H)$ is Lemma 2. ∎

**Proposition 6.** *Let every $p \in \mathcal{P}$ be greater than $t = |\mathcal{P}|$, and let $\pi(K) \subseteq \mathcal{P}$. Then every rich $L(K;A)$ has a cycle.*

*Proof.* Induction on $|K|$. If $|K| = 1$, all labels are $1$ and (C) applies. Let $|K| > 1$. (Lean uses only $|K| = 1$ as the base case; groups of prime-power order are not split off.)

Write $V_p$ for $V_p(K)$. Every prime dividing $|X|$ is at least $t+1$ and $X \ne 1$, so $|X| \ge t+1$. As $X$ is nilpotent, $X = X_p \times X_{p'}$ for each $p$.

*Notation.* Let $E = \{(j,i) : j \in J,\ 1 \le i \le r_j\}$. For $e = (j,i) \in E$ write $v_e = v_{j,i}$. For $\Gamma \subseteq E \times X$ let $C(\Gamma)$ keep in layer $n(j,x)$ the label $a_0^{j,x}$ and those $a_i^{j,x}$ with $((j,i),x) \in \Gamma$. The other layers are fixed in each case. Let $H(\Gamma)$ be the normal closure of the corresponding $a_i^{j,x}(a_0^{j,x})^{-1}$. Let $U(\Gamma)$ be the span of the $x \cdot v_e$, $(e,x) \in \Gamma$, and $U_p(\Gamma) = U(\Gamma) \cap V_p$, so that $U(\Gamma)$ is the direct sum of the $U_p(\Gamma)$, and $U_p(\Gamma)$ is spanned by the $p$-parts of the $x \cdot v_e$.

$U(\Gamma)$ is the image of $H(\Gamma)$ in $V(K)$, because conjugation is trivial on $V(K)$. Therefore $V(K/H(\Gamma)) = V(K)/U(\Gamma)$. It follows that $K_p \le H(\Gamma)$ if and only if $U_p(\Gamma) = V_p$, and that the $p$-part of $K/H(\Gamma)$ is cyclic if and only if $U_p(\Gamma)$ has codimension at most $1$ in $V_p$.

*The end of both cases.* In each case we find $\Gamma$ with $H(\Gamma) \ne K$ and a choice of the other layers such that every layer $n(j,x)$ with an element of $\Gamma$ keeps exactly $C(\Gamma)$, and the quotient by $H = H(\Gamma)$ has a cycle. If $\Gamma$ is empty, then $H = 1$, and Lemma 1 for the trivial subgroup gives a cycle of $L(K;A)$: the sets $A'_n$ are $\{1\}$, so $L(1;A')$ has a cycle. If $\Gamma$ is not empty, the layers with an element of $\Gamma$ are reserved, and $H$ is the normal closure of their differences. By (P) $L(H;A')$ is rich, and $|H| < |K|$. By induction it has a cycle, and Lemma 1 gives one of $L(K;A)$.

**Case I: for some $p$ the $p$-parts of the $v_e$ do not span $V_p$.** Let $\Gamma = E \times X_{p'}$. As $X_{p'}$ is trivial on $V_p$, $U_p(\Gamma)$ is the span of the $p$-parts of the $v_e$, which is not $V_p$. For $q \ne p$ the group $X_p$ is trivial on $V_q$, so $U_q(\Gamma)$ is the span of the $q$-parts of all $x \cdot v_e$, $x \in X$, which is $V_q$. So $K/H(\Gamma)$ is a non-trivial $p$-group.

Keep all labels in all layers. In the layers $n(j,x)$ with $x \in X_{p'}$ this is $C(\Gamma)$. The images of the differences of all layers generate $V(K)$, hence also $V(K/H(\Gamma))$. By (D) the quotient digraph is connected, so it has a cycle by Lemma 3.

**Case II: the $v_e$ span $V(K)$.** Since $V(K) \ne 0$, the empty set $\Gamma_0$ has $U(\Gamma_0 \times 1) \ne V(K)$. Take $\Gamma_0 \subseteq E$ maximal with this property. It is not all of $E$; fix $e \in E \setminus \Gamma_0$. Let $U_p = U_p(\Gamma_0 \times 1)$ and $D_0 = \{p : U_p \ne V_p\}$, which is non-empty.

By maximality $U(\Gamma_0 \times 1)$ and $v_e$ together span $V(K)$. So for $p \in D_0$ the space $U_p$ is a hyperplane, the kernel of a linear map $\varphi_p : V_p \to \mathbb{F}_p$. We extend $\varphi_p$ to $V(K)$ by $0$ on the other $V_q$. Then $\varphi_p(v_e) \ne 0$.

Call $p \in D_0$ *good* if $U_p$ is $X_p$-invariant. Then it is $X$-invariant, and $X$ acts on the line $V_p/U_p$. The part $X_{p'}$ acts trivially, and so does the $p$-group $X_p$, because the automorphism group of $\mathbb{F}_p$ has order $p-1$. Hence $\varphi_p(x \cdot v) = \varphi_p(v)$ for all $x \in X$ and $v \in V(K)$.

If $p \in D_0$ is not good, there are $g_p \in \Gamma_0$ and $x_p \in X_p$ with $\varphi_p(x_p \cdot v_{g_p}) \ne 0$. Adding $(g_p, x_p)$ to $\Gamma_0 \times 1$ makes the $p$-part all of $V_p$. It changes no $U_q$ with $q \ne p$, because $x_p$ is trivial on $V_q$ and the $q$-part of $v_{g_p}$ is in $U_q$.

Do this for a set $B$ of primes that are not good: for all of them if $D_0$ contains a good prime, and for all but one if not. The result is a set $\Gamma$ with the following properties. Let $D = \{p : U_p(\Gamma) \ne V_p\} = D_0 \setminus B$.

- $D$ is non-empty, and $|D| + |B| = |D_0| \le t$.
- $U_p(\Gamma) = U_p$ for $p \in D$, so $K/H(\Gamma)$ is cyclic with $\pi(K/H(\Gamma)) = D$.
- Either $|D| = 1$, or all $p \in D$ are good.
- The elements $x \in X$ that occur in $\Gamma$ are among $1$ and the $x_p$, $p \in B$. These are at most $1 + |B|$. Call every other $x \in X$ *unused*.

Keep $C(\Gamma)$ in all layers $n(j,x)$ and one label in every other layer. In the layers $n(j,x)$ with $x$ unused this is the single label $a_0^{j,x}$. All layers are now constant modulo $H(\Gamma)$, so by (C) the quotient has a cycle if and only if the product of the labels generates the cyclic group $K/H(\Gamma)$. This holds if and only if $u_p \ne 0$ for all $p \in D$, where $u_p$ is the value of $\varphi_p$ on the image of the product. If in a layer with $x$ unused the label $a_0^{j,x}$ is replaced by $a_i^{j,x}$, then $u_p$ increases by $\varphi_p(x \cdot v_{j,i})$.

- *$|D| = 1$, $D = \{p\}$.* If $u_p \ne 0$, we are done. Let $u_p = 0$. Since $|B| \le t - 1$, we have $|X| \ge t + 1 > 1 + |B|$, so there is an unused $x^\ast$. The vectors $x^\ast \cdot v_{e'}$, $e' \in E$, span $V(K)$, so $\varphi_p(x^\ast \cdot v_{e'}) \ne 0$ for some $e' = (j,i)$. Replace $a_0$ by $a_i$ in the layer $n(j,x^\ast)$. The new value is not $0$.
- *$|D| \ge 2$.* There are at least $|X| - 1 - |B| \ge t - |B| \ge |D|$ unused elements; choose $|D|$ of them. Let $e = (j,i)$ be the element fixed above. For $0 \le s \le |D|$ replace $a_0$ by $a_i$ in the layers $n(j,x)$ for $s$ of the chosen $x$. As all $p \in D$ are good, the value becomes $u_p + s\,\varphi_p(v_e)$. Since $|D| + 1 \le t + 1 \le p$, these are distinct residues for $s = 0, 1, \dots, |D|$. So each $p \in D$ excludes at most one $s$. There are $|D| + 1$ values of $s$, so some $s$ remains for which all values are non-zero.

In both cases the quotient has a cycle, and $H(\Gamma) \ne K$ because $D$ is non-empty. ∎

For $|D| = 1$ the Lean proof is the one given here, through (C); an earlier written version kept all labels in the unused layers and used connectedness and Lemma 3.

## 5. The theorem

**The coset condition.** *Let $T$ generate $G \ne 1$. The following are equivalent: (a) $T$ lies in one coset of a proper normal subgroup; (b) $\langle ab^{-1} : a, b \in T \rangle^G \ne G$; (c) some homomorphism $f : G \to \mathbb{Z}/p$, $p$ prime, has $f(s) = 1$ for all $s \in T$.*

*Proof.* (a) ⇒ (b): if $T \subseteq gN$, all $ab^{-1}$ are in $gNg^{-1} = N$. (b) ⇒ (c): let $H$ be the normal closure. All elements of $T$ have the same image in $G/H$, so $G/H$ is cyclic, generated by this image, and not trivial. It maps onto some $\mathbb{Z}/p$ with this generator going to $1$. (c) ⇒ (a): $T \ne \emptyset$ since $G \ne 1$, so $f \ne 0$, and $T$ lies in one coset of $\ker f$. ∎

This argument uses neither nilpotency nor finiteness nor the condition on the primes; the Lean statement keeps these hypotheses of the setting.

**Theorem 5.** *Let $G \ne 1$ be nilpotent, $t = |\pi(G)|$, and suppose every prime dividing $|G|$ is greater than $t$. Let $T$ be a generating set of $G$ whose elements all lie in one coset of a proper normal subgroup. Then $\mathrm{Cay}(G;T)$ has a directed Hamiltonian cycle.*

*Proof.* Take $K = G$, $m = 1$, $A_0 = C_0 = T$, $\mathcal{P} = \pi(G)$ and $H = \langle ab^{-1} : a, b \in T \rangle^G \ne G$. The group $G/H$ is cyclic, generated by the common image of the elements of $T$, so the quotient has a cycle by (C). Layer $0$ is reserved. By (P) $L(H;A')$ is rich. Proposition 6 gives it a cycle, and Lemma 1 gives one of $L(G;T) = \mathrm{Cay}(G;T)$. ∎

**Corollary 7.** *Let $G \ne 1$ be nilpotent, $t = |\pi(G)|$, all primes dividing $|G|$ greater than $t$, and $T$ a generating set with exactly $d(G)$ elements. Then $\mathrm{Cay}(G;T)$ has a directed Hamiltonian cycle.*

*Proof.* We have $d(G) = d(V(G))$. Generators of the spaces $V_p(G)$ can be combined componentwise, so $d(G) \le \max_p \dim V_p(G)$. Take $p$ with $d(G) \le \dim V_p(G)$. The image of $T$ spans $V_p(G)$ and has at most $\dim V_p(G)$ elements, so $T$ maps bijectively to a basis. The linear map with value $1$ on this basis gives a homomorphism $f : G \to \mathbb{Z}/p$ with $f(s) = 1$ for all $s \in T$. So (c) holds, hence (a), and Theorem 5 applies. ∎

The hypothesis $G \ne 1$ cannot be omitted in Corollary 7: for $G = 1$ one has $T = \emptyset$, and the digraph has one vertex and no loop.

*Proof of the main theorem.* Part 1 is Theorem 5 with condition (c) instead of (a). Part 2 is Corollary 7. ∎
