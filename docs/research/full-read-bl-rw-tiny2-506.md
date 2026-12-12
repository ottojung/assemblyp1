# Subcase (i) for `e>1`: proved empty for `d<=9` by the common 9-mer template (no branching), single-`P` block templates empty for every `e>=2`, and the sporadic finite example showing (S1) is essential; the case `d>=10` remains open (#506 milestone 2)

Status: **research note. Result: subcase (i) is proved empty whenever `d=gcd(L,h)<=9`, for every `e=h1-L1>=1` and in particular for `e>1` (Theorem D9, Section 2; the proof uses only `E9` and primitivity, not all-zero `Delta`, not `C_506`, and not the letter gap). The single-`P` block-template family `g=Q^{L1-1}P`, `S=Q^{h1-1}P` is proved to have no all-zero example with `P!=Q` for any `e>=2` (Theorem BT, Section 3). A sporadic primitive binary word at `(L1,h1,d)=(3,5,8)` shows that divisibility plus autocorrelation period `g0` alone do not force period `d` (Section 4, verified finite); it fails (S1) and 9-mer divisibility, so it is not a counterexample to subcase (i). For `d>=10` existence of a primitive all-zero `E9` pair in `C_506` with small letter gap is **open**; necessary conditions proved here are `d>=10`, branching of the 9-mer template, and not of single-`P` block form (Section 5). Conditional on existence of any all-zero pair, (FEAT) is false for `Psi_W` (Section 6, proved modulo the named imports there, as in the tiny note). Finite exhaustive evidence at listed parameters is in the verifier ([C][D][F]). `(GUARD)` for `L<h<2L` stays **OPEN**. No Lean, no milestone claim, no general lower bound.** Exactly `eps=1/20`; no other noise rate is considered. Session 50, 2026-12-12, branch `research/506-s50-rwtiny2-20261212`, based on `origin/research/506-s50-rwtiny-20261212` at `5ae9b1ca`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps=1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A<=C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output).

Sources read and restated/rechecked (nothing imported beyond the labelled items):
[full-read-bl-rw-tiny-506.md](full-read-bl-rw-tiny-506.md) on `origin/research/506-s50-rwtiny-20261212` at `5ae9b1ca` (Lemma SL, Corollary PER, Lemma TS/(S1), Theorem E1 for `e=1`, and the conditional (FEAT) statement; the needed parts are restated with proof sketches in Sections 1 and 6 and rechecked there, and Theorem E1 is not needed below except as background);
[full-read-bl-rw-506.md](full-read-bl-rw-506.md) (block-attribution notation `A_{XY},B_{XY}`, Lemma Q quantization, Lemma D>0, and the definition of `R_W^{tiny}` subcase (i); the block formulas are re-derived for general block counts in Section 3);
[full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) (definitions of `Psi_W` components and (FEAT), restated only in Section 6).

Companion finite verifier:
[`verify_506_full_read_bl_rw_tiny2.py`](verify_506_full_read_bl_rw_tiny2.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 7.

Labels: **proved** (argument here, modulo named audited inputs at their stated scope where explicitly said), **verified finite** (exact bounded computation; evidence for listed parameters only), **conditional** (hypothesis in the same sentence), **open**.

## 0. Result in one paragraph

Write `d=gcd(L,h)`, `L=dL1`, `h=dh1`, `gcd(L1,h1)=1`, `e=h1-L1>=1`, `g0=h-L=de`. Subcase (i) asks for `(S,g) in E9` with `S in C_506(L)` primitive, `L<h<2L`, small letter gap, and `Delta_{s,a,b}=0` for every `s=1..L-1` and letters `a,b`. **Theorem D9 (proved): if `d<=9` and `(S,g) in E9` then both words have period `V0<=d`, where `V0` is the number of distinct cyclic 8-mers in the common 9-mer template; hence neither can be primitive (as `L1>=2`).** The proof builds the common 9-mer template multigraph `H` (total `d` edges), takes an Eulerian circuit word `B` of length `d`, shows `H` has no branching vertex when `d<=9` (an 8-mer repeat in `B` at shift `s` forces the two following letters to agree, because a window of 8 consecutive residues covers all but at most one residue mod `d`), and concludes that the 8-mer sequence of each word follows a deterministic finite automaton `sigma` whose cycle is the whole support. All-zero `Delta` is not used. **Theorem BT (proved): for `e>=2`, no pair of single-`P` block form `g=Q^{L1-1}P`, `S=Q^{h1-1}P` with `P!=Q` has all-zero `Delta`** (the middle/edge defect equations force `D_A(0)=-sum_o d_od_o^T=0`, hence `P=Q`). The remaining case `d>=10`, `e>1` is **open**: a hypothetical primitive example must have a branching 9-mer template, must satisfy (S1) `sum_{r=1}^{g0}K_r=e kk^T`, and must not be single-`P` block form; no such pair is constructed and none is ruled out here. If one existed, (FEAT) would be false for `Psi_W` at that pair (Section 6, conditional).

## 1. Notation and the two necessary conditions from the tiny note (restated, rechecked)

For a word `X` of length `N` and lag `t`, `C_X(t;a,b)=#{i:X_i=a,X_{i+t}=b}` (indices mod `N`), `R_X(t;a,b)=C_X(t;a,b)/N`, `A_X(t)` the matrix `(R_X(t;a,b))_{a,b}`. Symmetry: `A_X(N-t)=A_X(t)^T`. `Delta_{s,a,b}=R_S(g0+s;b,a)-R_g(s;b,a)`. Order-1 equality (implied by `E9`) gives integers `k_a>=0`, `sum_a k_a=d`, with `c_a(g)=L1 k_a`, `c_a(S)=h1 k_a`, `p_a=k_a/d`.

**Lemma SL/PER (tiny note, rechecked).** All-zero `Delta` iff `A_S(t)=A_g(t)` for `1<=t<L` (same-lag equality); then `A_g(t+g0)=A_g(t)` for `1<=t<=L-g0-1`, and with `rho(t)=((t-1) mod g0)+1`, `A_X(t)` depends only on `rho(t)` for `X in {g,S}`, `1<=t<|X|`. *Proof sketch (full proof in tiny note Sections 2):* transpose the `S`-symmetry at `h-t=g0+(L-t)` and use `g`-symmetry, and conversely; iteration of `t->t-g0` gives period `g0`. **Proved as in tiny note; rechecked here.**

For an all-zero pair and `1<=t<L`, `L1*C_S(t)=h1*C_g(t)`, so there is an integer matrix `K_t>=0` with `C_g(t)=L1 K_t`, `C_S(t)=h1 K_t`, row and column sums `k_a`; put `K_0=diag(k)`. By PER, `K_t=K_{rho(t)}`; write `K_r` (`1<=r<=g0`) for the fundamental matrices.

**Lemma TS/(S1) (tiny note, rechecked).** `sum_{r=1}^{g0} K_r = e kk^T`. *Proof sketch:* for any word, `sum_{t=0}^{N-1}C_X(t)=c(X)c(X)^T`; grouping `t>=1` by `rho(t)` for `g` (length `L-1=Q_L g0+R_L`) and for `S`, where `h-1=(L-1)+g0` gives quotient `Q_L+1` and same remainder, then subtracting cancels `diag(k)` and the partial block and leaves the coefficient `h1-L1=e`. **Proved as in tiny note; rechecked here.** (S1) is used only as a necessary condition in Sections 4-5 and in the finite filters; Theorems D9 and BT do not use (S1).)

## 2. Theorem D9: `E9` with `d<=9` forces period `<=d` (proved here)

**Theorem D9.** *Let `L<h<2L`, `d=gcd(L,h)`, and `(S,g) in E9` (equal cyclic order-9 frequencies; order-1 equality is a marginal). If `d<=9` then `g` and `S` are both invariant under shift by `V0`, where `V0` is the number of distinct cyclic 8-mers occurring in `g` (equivalently in `S`, equivalently support vertices of the template below). In particular `V0<=d<L` and `V0<h`, so neither word is primitive. A fortiori there is no subcase-(i) pair with `d<=9`, for any `e>=1`.*

*Proof.* Let `n_g(w)`, `n_S(w)` be cyclic occurrence counts of 9-mers `w in Sigma^9` in `g,S`. `E9` says `n_g(w)/L=n_S(w)/h`, i.e. `h1 n_g(w)=L1 n_S(w)`; coprimality gives an integer `K^9_w>=0` with `n_g(w)=L1 K^9_w`, `n_S(w)=h1 K^9_w`, and `sum_w K^9_w = L/L1 = d`.

Let `H` be the directed multigraph with vertices the 8-mers `v` with `m_v:=sum_{x}K^9_{vx}>0` (9-mers with prefix `v`), and `K^9_w` parallel edges `v->suffix8(w)` for each 9-mer `w`. Then `sum_v m_v=d`. Each vertex is balanced: out-degree `sum_x K^9_{vx}` equals `(1/L1)` times the number of occurrences in `g` of 8-mers `v` (each such occurrence is the prefix of a unique 9-mer window), and in-degree `sum_y K^9_{yv}` equals `(1/L1)` times the number of occurrences of `v` as a suffix, i.e. the same count by cyclic shift; both equal a common `m_v`. The cyclic vertex sequence of `g` traverses every edge of `L1*H` (each template edge `L1 K^9_w` times), so the underlying undirected graph of `H` on its support is connected. By the standard Eulerian theorem for directed graphs (Hierholzer: take a maximal trail, balancedness forces it to close, splice in trails from unused edges reachable by connectivity, induct on the number of edges), `H` has an Eulerian circuit using each edge exactly `K^9_w` times. Writing the circuit vertices as `v_0,...,v_{d-1}` cyclically and `B_t` for the first letter of `v_t`, the length-`d` word `B` satisfies: the cyclic 9-mer windows of the infinite periodic word `B^infty` are exactly the edges of the circuit, i.e. `w` occurs `K^9_w` times per period. (This is the usual de Bruijn-circuit correspondence: consecutive vertices overlap in 7 letters, and the 9 letters starting at each position are the corresponding edge.)

*No branching for `d<=9`.* Call a vertex *branching* if it has two distinct outgoing edges in `H`. Suppose vertex `v` has distinct outgoing edges `e!=e'` (same length-9 prefix `v`, hence differing only in the last letter). In `B^infty` they occur at positions `i,j mod d` with 8-mers `v` and next letters `B_{i+8}!=B_{j+8}` (indices mod `d`). Also `i!=j mod d` (otherwise the windows at the same position of `B^infty` would coincide). Put `s=j-i!=0 mod d`. The 8-mer equality gives `B_{x+s}=B_x` for all `x` in the set `W={i,i+1,...,i+7}` (residues mod `d`).

- If `d<=8`, `W` contains every residue mod `d`, so `B_{i+8}=B_{j+8}` (they differ by `s`), contradiction.
- If `d=9`, `W` misses exactly one residue. Consider the graph on `Z_9` with edges `x~x+s` for `x in W`. With all `x in Z_9` included, its components are the cosets of the subgroup generated by `s`, each a cycle of length `9/gcd(9,s) in {3,9}`. Deleting the single missing edge from one cycle (length at least 3) leaves that component connected (a path); other components are unchanged. Hence `B` is constant on each `<s>`-coset, in particular `B_{i+8}=B_{j+8}` (difference `s`), contradiction.

Thus **no vertex of `H` is branching**: each support vertex `v` has a unique distinct outgoing edge `e_v`. Define `sigma(v)=suffix8(e_v)`.

*Deterministic iteration and period.* Every 9-mer occurring in `g` is a support edge (its `K^9` is positive), and every support edge occurs in `g` (count `L1 K^9_w>=1`). Hence the cyclic 8-mer sequence `(v_p)_{p in Z_L}` of `g` visits every support vertex, and `v_{p+1}=sigma(v_p)` for all `p` (the window at `p` is the unique edge `e_{v_p}`). The forward `sigma`-orbit of `v_0` is this sequence; since `sigma^L(v_0)=v_0`, `v_0` lies on a `sigma`-cycle, and the orbit, being all `V0` support vertices, is that cycle. Therefore `sigma` cyclically permutes the support, `v_{p+V0}=v_p` for all `p`, and taking first letters, `g_{p+V0}=g_p` for all `p`. Finally `V0<=sum_v m_v=d` (each `m_v>=1` integer), and `d<L` since `L1>=2` (no integer `h1` satisfies `L1<h1<2L1` for `L1=1`, using `h<2L`). So shift by `V0` (`0<V0<L`) fixes `g`: `g` is not primitive. The same argument with `S` (its 8-mer sequence follows the same `sigma` and visits every support vertex, as each template edge occurs `h1 K^9_w>=1` times in `S`) gives period `V0` for `S`, and `V0<=d<h`. `[]`

**Corollary (d=1 included).** Subcase (i) is empty for `d<=9` (in particular for `d=1`, where already `sum k_a=1` forces a constant word). **Proved.**

*Remark (no-branching in general).* The last paragraph shows more: for **every** `d`, if the common 9-mer template `H` has no branching vertex then both words have period `V0<=d`. Hence any primitive `E9` pair (all-zero or not) with `d>=10` must have a branching template. Branching is possible for `d>=10` at the template level (e.g. the word `a^9 b` of length 10 has the 8-mer `a^8` with continuations `a` and `b`; see Section 5/[F]).

## 3. Theorem BT: single-`P` block templates are empty for `e>=2` (proved here)

**Theorem BT.** *Let `M>=1`, `Q!=P` words of length `M` over the alphabet with the same letter counts, `L1>=3`, `h1=L1+e` with `e>=2` and `gcd(L1,h1)=1`, `g=Q^{L1-1}P` (length `L=L1 M`), `S=Q^{h1-1}P` (length `h=h1 M`). Then `Delta` is not identically zero. In fact all-zero `Delta` would force `P=Q`.*

*Proof.* For `X,Y in {Q,P}` and `0<=r<M`, let `A_{XY}(r)=sum_{o<M-r} e_{(X_o,Y_{o+r})}` and `B_{XY}(r)=sum_{o>=M-r} e_{(X_o,Y_{o+r-M})}` (`B=0` for `r=0`), `F(r)=A_{QQ}(r)+B_{QQ}(r)`, and
```
a_* = A_QP+A_PQ-2A_QQ,   b_* = B_QP+B_PQ-2B_QQ,
a_0 = A_PP-A_QQ,         b_0 = B_PP-B_QQ,
Sp_int = a_*+b_*,  Sp_edge = a_*+b_0,  Sp_g0 = a_0+b_*   (all at lag r).
```
For a word `X_N` with `N` blocks (`N-1` blocks `Q`, one block `P`, cyclically), lag `s=JM+r` (`0<=J<=N-1`) decomposes by source block: offsets `o<M-r` land in block distance `J`, offsets `o>=M-r` in distance `J+1 mod N`. Block pairs at cyclic distance `t` are: `t=0`: `QQ` (`N-1` times) and `PP` (once); `1<=t<=N-1`: `QP`, `PQ` (once each) and `QQ` (`N-2` times) — because exactly one block is `P`. Hence `Cnt_N(JM+r)=N F(r)+Sp_N(J,r)` where
```
Sp_N(0,r)=Sp_g0(r),  Sp_N(J,r)=Sp_int(r) (1<=J<=N-2),  Sp_N(N-1,r)=Sp_edge(r).
```
(This is the rw block-attribution lemma with general `N,J`; verified against brute force in verifier [E].) For the pair `(g,S)`, `g0=eM`, and `Delta` at `s=JM+r` compares `S` at block index `J+e`. The `F` terms cancel after normalisation (`h1F/h=L1F/L=F/M`), so `Delta=0` iff `Sp_S(J+e,r)/h1 = Sp_g(J,r)/L1`.

Cases (`L1>=3`, `e>=2`, so `1<=e<=h1-2` and a middle index exists):
- `1<=J<=L1-2`: both defects are `Sp_int`, so `Sp_int(r)/h1=Sp_int(r)/L1`, forcing `Sp_int(r)=0` for all `r` (`J>=1` gives every `r=0..M-1`).
- `J=L1-1`: both defects are `Sp_edge`, forcing `Sp_edge(r)=0` for all `r`.
- `J=0`, `r>=1`: `Sp_S=Sp_int=0`, so `Sp_g0(r)=0` for `r>=1`. At `r=0`, `Sp_g0(0)=A_PP(0)-A_QQ(0)=diag(c(P))-diag(c(Q))=0` by equal block counts (equal counts also follow from order-1 equality of the pair: `h1 c(g)=L1 c(S)` expands to `e c(P)=e c(Q)`).

Thus all three defects vanish. Now `D_A(r):=A_QP(r)+A_PQ(r)-A_PP(r)-A_QQ(r) = a_*-a_0 = Sp_int(r)-Sp_g0(r)=0` for every `r`. At `r=0`, writing `q_o=e_{Q_o}`, `p_o=e_{P_o}` (basis vectors) and `d_o=p_o-q_o`,
```
D_A(0) = sum_o [ q_o p_o^T + p_o q_o^T - p_o p_o^T - q_o q_o^T ]
       = - sum_o d_o d_o^T = 0.
```
Taking traces, `sum_o ||d_o||^2=0`, so `d_o=0` for all `o`, i.e. `P=Q`, contradiction. `[]` (The identity is checked on a sample in verifier [E]; the proof above is for all `Q,P,M`.)

**Corollary.** The natural `e>1` generalisation of the rw certified family (block counts differing by `e`, one distinguished block `P` in each word) contains no all-zero pair. This does not rule out multi-block-type templates (for instance the two-cycle template in Section 5), which necessarily have branching `H` when primitive.

## 4. Sporadic finite example: divisibility + period alone do not force period `d`

The following is an exact finite instance (verifier [A][C2]), **not** a counterexample to subcase (i).

Let `(L1,h1,d)=(3,5,8)` (`e=2`, `g0=16`, `L=24`, binary subalphabet `{0,1}`) and
```
w = 100110011101010001000000   (positions 0..23; nine 1s, fifteen 0s; k=(5,3))
```
Then (exact): every lag count `C_w(t;a,b)` is divisible by `L1=3`; `C_w(t+16)=C_w(t)` for `1<=t<=7`; `w` is primitive (no nontrivial rotation fixes it) and not period-8. But (S1) fails: `sum_{r=1}^{16}K_r(0,0)=48!=50=e*k_0^2` (and `(1,1)`: `16!=18`); the partial sum at `(0,0)` is `22!=20=beta*k_0^2-k_0` (`beta=1`); and the 24 cyclic 9-mers are all distinct (count 1 each), so 9-mer divisibility by 3 fails. Hence `w` admits no partner `S` even at the level of the total-sum necessary condition (S1), and no `E9` partner (also excluded by Theorem D9 since `d=8<=9`).

At the same parameters, exhaustive enumeration (verifier [C2], exact) gives 104 binary words satisfying divisibility+period-`g0`, of which 48 are primitive and 56 are period-8; imposing (S1) leaves exactly the 56 period-8 words ([C]). **Lesson (proved by the finite instance):** any proof for `d>=10` must use (S1) or `E9` essentially; divisibility+period alone are insufficient in general. The tiny note's searches [C][D] there did not include (S1); with (S1) added, the listed binary parameters in verifier [C] (`(3,5,5,2),(3,5,5,3),(3,5,6,3),(3,5,7,3),(3,5,8,3),(4,7,5,2),(5,7,4,2),(5,9,4,2)`) and the alphabet-3 case in [D] have survivors exactly the period-`d` words. This is **verified finite** evidence at those parameters only; the `d<=8` cases there are already covered for `E9` pairs by Theorem D9, while [C] (without 9-mer divisibility) is evidence toward the stronger g-alone+(S1) statement at those parameters.

## 5. The remaining case `d>=10`, `e>1` (open), with necessary conditions

**Open question.** Does there exist a pair `(S,g)` with `S in C_506(L)`, `S` (and `g`) primitive, `L<h<2L`, `(S,g) in E9`, letter gap `<1/(250 sqrt L)`, `d=gcd(L,h)>=10`, `e=h1-L1>1`, and `Delta_{s,a,b}=0` for all `s,a,b`?

Proved necessary conditions for any such hypothetical pair (in fact for any primitive `E9` pair, plus all-zero-specific ones):
1. `d>=10` (Theorem D9). **Proved.**
2. The common 9-mer template `H` has a branching vertex (an 8-mer with two distinct continuations in the template). **Proved** (contrapositive of the no-branching paragraph in Section 2, valid for all `d`).
3. (S1) holds: `sum_{r=1}^{g0}K_r=e kk^T`, and the partial-sum equation of Lemma TS. **Proved modulo Lemma TS restated in Section 1.**
4. Not single-`P` block form (Theorem BT, for the all-zero conclusion). **Proved.**
5. `S in C_506(L)` and gamma-small are additional filters that Theorems D9/BT do not use; a construction would have to verify them separately (distinct `(L-1)`-mers / de Bruijn decoder for `C_506`, and `gamma_Let<1/(250 sqrt L)` exactly).

Branching templates do exist for `d>=10` at the template level, so condition 2 is not vacuous: e.g. `B=a^9 b` (`d=10`) has 8-mer `a^8` with continuations `a,b`; its template is a self-loop at `a^8` plus a 9-cycle through `a^8`. For this specific template at `(L1,h1)=(3,5)`, verifier [F] exhausts all Eulerian trails (block orders of loop block `a` and long block `ba^8`: 20 orders for `g`, 252 for `S`): `E9` holds for every pair, and all-zero same-lag equality holds exactly for the 4 alternating pairs, which are period-10 (non-primitive). **Verified finite, this template and parameters only.** This shows the template-level branching obstruction is sharp as a template statement, while the all-zero condition still excludes this example; it does not settle other branching templates or parameters.

No pair satisfying conditions 1-5 is constructed here, and no proof covering all `d>=10` is given. In particular the case `e` prime with `d>=10` is **open** in this note (the `d<=9` theorem covers all `e`, prime or composite, in that range).

## 6. Conditional failure of (FEAT) if an all-zero pair existed (conditional)

Restated from tiny note Section 4 (rechecked): `M(S,g)=min{D_B(q_S,q_g),8750(ln2)L/h^4}`, `kappa=10^-9`, `Phi_eff=max{Phi_Let, max_a Phi_UM,a, max_w Phi_LIN9,w/T_w, max_{s,a,b}Phi_BND,sab/T_B}`, with `Phi_Let=0` below its letter threshold, `Phi_UM` driven by order-1 gaps, `Phi_LIN9` by order-9 gaps, `Phi_BND` by `Delta`; and rw Lemma D>0: if `g` primitive and `L<h<2L` then `M(S,g)>0`.

**Conditional statement (proved modulo those restated definitions and Lemma D>0).** *If `(S,g) in R_W cap E9` has all-zero `Delta`, then `Phi_eff(S,g;u)=0<kappa*M(S,g)` for every `u>=3`; i.e. (FEAT) is false for `Psi_W` at that pair.* Indeed UM/LIN9/boundary gaps vanish and `Phi_Let=0` by threshold in `R_W`, while `M>0`. `[]`

By Theorems D9/BT such a hypothetical pair would necessarily have `d>=10`, branching template, and non-single-`P`-block form. Plainly: **no** such pair is exhibited here, so no unconditional failure of (FEAT) is claimed. If one existed, a guard would need a statistic outside `Psi_W` detecting the residual signal below the letter threshold — in `R_W` the remaining population signal is the letter second moment `gamma_Let=lambda^2 W_block(S)` of order `Theta(1/L)` (with `W_block>=1/h` by the audited guard4 Lemma 4.1, imported in the tiny note), together with higher-order/count-variance statistics not in `Psi_W`; whether an `O(nL)` statistic detects it uniformly at `n>=C N*` is not proved here.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_bl_rw_tiny2.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] the sporadic word of Section 4 (divisibility+period, primitivity, (S1)/partial/9-mer failures); [B] period-`d` instances with `d<=9` (E9, `K_d=diag(k)`, all-zero `Delta`, period `d`); [C] binary exhaustive filters with (S1) at eight listed parameter tuples (survivors exactly period-`d`); [C2] at `(3,5,8,3)` without (S1): 104 survivors, 48 primitive; [D] alphabet-3 exhaustive with divisibility+period+(S1)+9-mer divisibility at `(3,5,4)`, counts `(6,3,3,0)` (12 period-4 survivors); [E] block-template `D_A(0)` identity on a sample and generalised `Sp` formulas vs brute-force lag counts at every lag for a sample pair; [F] the `d=10` loop+9-cycle branching template at `(3,5)`: all 20x252 block-order pairs have `E9`, all-zero matches are exactly the 4 alternating period-10 pairs.

Recorded output 2026-12-12:

```
    NUMERIC-INT sporadic (3,5,8) k=(5,3): divisibility+period-g0 hold, primitive, not period-8; S1 sums (0,0)=48!=50, (1,1)=16!=18; partial(0,0)=22!=20; 9mers 24 distinct count1 (exact)
[ok] [A] sporadic word: divisibility+period-g0 do not force period d; S1 and 9-mer divisibility fail (exact finite instance)
    NUMERIC-INT period-d B=(0, 1, 2, 3) L1=3 h1=5 d=4: E9 holds, K_d=diag(k), Delta=0 all s, period d (exact)
    NUMERIC-INT period-d B=(0, 1, 1, 2, 3) L1=3 h1=5 d=5: E9 holds, K_d=diag(k), Delta=0 all s, period d (exact)
    NUMERIC-INT period-d B=(0, 0, 1, 2) L1=4 h1=7 d=4: E9 holds, K_d=diag(k), Delta=0 all s, period d (exact)
    NUMERIC-INT period-d B=(0, 0, 1, 2, 3, 1, 2, 3) L1=3 h1=4 d=8: E9 holds, K_d=diag(k), Delta=0 all s, period d (exact)
    NUMERIC-INT period-d B=(0, 1, 2, 3, 0, 1, 2, 3, 1) L1=3 h1=5 d=9: E9 holds, K_d=diag(k), Delta=0 all s, period d (exact)
[ok] [B] period-d instances (d<=9): E9, K_d=diag(k), all-zero Delta, non-primitive (exact finite instances; proof in note)
    NUMERIC-INT binary+S1 L1=3 h1=5 d=5 k1=2: survivors=10=C(d,k1), primitive=0, period-d=10 (exact)
    NUMERIC-INT binary+S1 L1=3 h1=5 d=5 k1=3: survivors=10=C(d,k1), primitive=0, period-d=10 (exact)
    NUMERIC-INT binary+S1 L1=3 h1=5 d=6 k1=3: survivors=20=C(d,k1), primitive=0, period-d=20 (exact)
    NUMERIC-INT binary+S1 L1=3 h1=5 d=7 k1=3: survivors=35=C(d,k1), primitive=0, period-d=35 (exact)
    NUMERIC-INT binary+S1 L1=3 h1=5 d=8 k1=3: survivors=56=C(d,k1), primitive=0, period-d=56 (exact)
    NUMERIC-INT binary+S1 L1=4 h1=7 d=5 k1=2: survivors=10=C(d,k1), primitive=0, period-d=10 (exact)
    NUMERIC-INT binary+S1 L1=5 h1=7 d=4 k1=2: survivors=6=C(d,k1), primitive=0, period-d=6 (exact)
    NUMERIC-INT binary+S1 L1=5 h1=9 d=4 k1=2: survivors=6=C(d,k1), primitive=0, period-d=6 (exact)
[ok] [C] binary exhaustive with S1 (listed parameters): survivors are exactly the period-d words, none primitive (finite evidence only)
    NUMERIC-INT binary no-S1 (3,5,8,3): survivors=104, primitive=48, period-8=56 (exact; S1 in [C] removes the 48 primitive ones)
[ok] [C2] (3,5,8,3) without S1: primitive divisibility+period survivors exist (exact finite check; S1 essential there)
    NUMERIC-INT alphabet3 (3,5,4) k=(2,1,1,0) counts=(6,3,3,0): survivors(div+period+S1+9mer)=12, primitive=0, period-4=12 (exact)
[ok] [D] alphabet-3 exhaustive with S1+9mer (listed case): survivors exactly period-4 words, none primitive (finite evidence only)
    NUMERIC-INT block sample M=6: D_A(0)=-sum d_o d_o^T, trace=-4=-2*2 (exact; identity proved in note)
[ok] [E] block-template Sp formulas (general L1,h1) match brute-force lag counts at every lag for the sample (exact; formulas proved in note)
    NUMERIC-INT d=10 figure-eight (3,5): block orders U=20 V=252, E9 all pairs, all-zero matches=4, all period-10 non-primitive (exact exhaustive for this template)
[ok] [F] d=10 branching template (loop+9-cycle): exhaustive block orders, all-zero+E9 only alternating/period-10 (finite evidence)
OK: all tiny2 checks passed
```

The computations are evidence for the finite instances and filter counts at the listed parameters/templates; the all-parameter statements (Theorem D9 including its no-branching lemma, Theorem BT, and the restated Lemma SL/PER/(S1) sketches) are the proofs in Sections 1-3.

## 8. Failed approaches (recorded)

- *Divisibility + period `g0` alone forcing period `d`.* False in general: the sporadic primitive word in Section 4 satisfies both at `(3,5,8)` (verifier [A][C2]). It fails (S1) by `(48,16)!=(50,18)` and 9-mer divisibility, so any proof for `d>=10` must use (S1) and/or `E9` beyond pair lags `<=8` marginals.
- *Total sums forcing a single diagonal `K_{dm}` for `e>1`.* Lemma TS/(S1) forces only the two block sums; for `e>1` (`beta>=1`) the second block is a sum of `d(e-beta)+1>=2` matrices. No single-matrix conclusion follows from totals alone (counting observation; the sporadic example shows the equations are not vacuous).
- *Extending the no-branching argument beyond `d<=9` at template level.* False as a template statement: for `d=10` the word `a^9 b` has a branching 8-mer (`a^8` with continuations `a,b`), because a window of 8 consecutive residues misses 2 edges of the shift graph on `Z_10`, which can disconnect a cycle component. Verifier [F] shows this specific branching template still has no primitive all-zero pair at `(3,5)`, but that is finite and template-specific.
- *Generalising the rw block family to block-count difference `e>1`.* Proved impossible for single-`P` blocks (Theorem BT): the scaling mismatch between `g` and `S` defects forces all defects to vanish, and `D_A(0)` is a negative sum of squares. Multi-block-type templates are not covered by Theorem BT.
- *Using MI `d>=4` as the final word on `d`.* Theorem D9 supersedes it for `E9` pairs (no MI import is used here): `E9` plus `d<=9` already forces period `<=d`. The MI hypothesis `Delta_{1..8}=0` alone is weaker than full `E9`.

## 9. Limitations

- Theorem D9 is proved here from `E9` alone (plus `L<h<2L` for `L1>=2`); it does not use all-zero `Delta`, `C_506`, gamma-small, (S1), or any MI/guard import. The Eulerian-circuit step uses the standard directed Eulerian theorem, with a Hierholzer sketch in Section 2.
- Theorem BT assumes exact single-`P` block form with equal block letter counts; it does not cover multi-type block templates or general words.
- Lemma SL/PER/(S1) are restated from the tiny note with proof sketches and rechecked; they are used only for necessary conditions and finite filters, not for Theorems D9/BT. Theorem E1 (`e=1`) from the tiny note is background only.
- Section 6 is conditional on the wholeread `Phi` definitions and rw Lemma D>0 as restated there (same scope as tiny note Section 4); no unconditional (FEAT) failure is claimed, and no example in `R_W^{tiny}` is constructed here.
- The `d>=10` case, including `e` prime with `d>=10`, remains **open** as labelled in Section 5. No pair is constructed, no general impossibility for `d>=10` is proved, and `(GUARD)` is not proved in any form.

## Ledger

- **Question.** Decide subcase (i) for `e>1` (#506 milestone 2, exactly `eps=1/20`): does a pair `(S,g)` with `S in C_506(L)`, `S` primitive, `L<h<2L`, `(S,g) in E9`, and all gaps `Delta=0` exist when `e=h1-L1>1`? Otherwise prove none exists or give labelled partial results. Base `origin/research/506-s50-rwtiny-20261212` at `5ae9b1ca`.
- **Result.** **Empty for `d<=9` (all `e`, proved); single-`P` block templates empty for all `e>=2` (proved); open for `d>=10`, `e>1`.** Theorem D9: `E9` with `d<=9` forces period `V0<=d` via the common 9-mer template Eulerian circuit and absence of branching (window-8 argument on `Z_d`); all-zero/`C_506`/gamma are not needed. Theorem BT: block pairs `Q^{L1-1}P/Q^{h1-1}P` with `e>=2` and all-zero force `P=Q` via `D_A(0)=-sum_o d_od_o^T`. A sporadic primitive binary word at `(3,5,8)` satisfies divisibility+period-`g0` but fails (S1) (`48!=50`) and 9-mer divisibility, showing those conditions are essential. For `d>=10` a hypothetical example must have branching template, satisfy (S1), and pass `C_506`/gamma checks; existence is open (finite evidence: [C][D][F]). Conditional on any all-zero `R_W cap E9` pair, (FEAT) is false for `Psi_W` and a guard needs a statistic outside `Psi_W`; no such pair is constructed. `(GUARD)` stays **OPEN**.
- **Epistemic class.** New proved template/no-branching theorem for `d<=9` (all `e`) and new proved block-template impossibility for `e>=2`; one exact finite sporadic instance separating divisibility+period from (S1); finite exhaustive evidence at listed parameters/templates only ([C][D][F]); conditional (FEAT) statement modulo named restated imports. Not an audit, no Lean, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps=1/20`; Lemma SL/PER/(S1) restated from tiny note and rechecked (Section 1); wholeread `Phi` definitions and rw Lemma D>0 only in conditional Section 6; standard directed Eulerian theorem with Hierholzer sketch in Section 2. No MI import used.
- **Evidence.** Proofs in Sections 1-3, 5-6; `verify_506_full_read_bl_rw_tiny2.py` recorded in Section 7 ([A] sporadic word and (S1)/9-mer failures; [B] period-`d` instances `d<=9`; [C] binary+(S1) exhaustive at eight tuples, survivors exactly period-`d`; [C2] without (S1) at `(3,5,8,3)`: 104 survivors, 48 primitive; [D] alphabet-3+(S1)+9-mer at `(3,5,4)`: 12 period-4; [E] block `Sp` formulas and `D_A(0)` identity sample; [F] `d=10` loop+9-cycle template exhaustive block orders at `(3,5)`, all-zero only alternating period-10).
- **Failed approaches.** Divisibility+period alone forcing period (sporadic finite counterexample, fails (S1)); total sums alone isolating one diagonal `K_{dm}` for `e>1` (only block sums forced); extending no-branching beyond `d<=9` (false at template level, `a^9b` branching at `d=10`; that template still fails all-zero at `(3,5)` by [F]); single-`P` block generalisation to `e>1` (proved `P=Q`); relying on MI `d>=4` for `E9` pairs (superseded by Theorem D9).
- **Recommended next packet.** (i) Independent audit of this note (priority: Eulerian/B correspondence for `d<9` wrapping windows, the `d=9` graph-connectivity step, the `V0<=d<L` primitivity step, and Theorem BT category/scaling at `r=0`). (ii) Decide `d>=10`: either prove impossibility using (S1) plus branching-template decomposition (e.g. compression at forced vertices, then block-level all-zero forcing on cycle orders in the spirit of Theorem BT/[F]), or construct a certified branching-template pair and verify `C_506`, gamma-small, primitivity and every gap exactly. (iii) In parallel, decide whether the stronger g-alone statement (divisibility+period+(S1) forcing period `d` for all parameters, suggested by [C] at listed parameters) is true, with the sporadic example as the boundary case showing (S1) cannot be dropped.
- **Branch and commit.** Branch `research/506-s50-rwtiny2-20261212`, based on `origin/research/506-s50-rwtiny-20261212` at `5ae9b1ca`; verifier commit `45454364`, note commit recorded in the push (see git log on the branch). Not merged; no GitHub post.
