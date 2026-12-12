# Sub-cases (iii) and (ii) of `R_W^{tiny}` outside the tiny-note sufficient condition: `E_9` forces `d>=10` (empty for `d<=9`), the untruncated letter component rejects all of `R_W` for `L<=30605`, sharper exact boundary and LIN9 sufficient conditions, and no nontrivial block-template pair in the remaining range except possibly for `T_B^{max}>1500000/1201`; the rest is open (#506 milestone 2)

Status: **research note. Result, exactly scoped:** (1) For sub-case (iii) (`R_W^{tiny} cap E_9`, some gap nonzero, necessarily at `s>8`): the `d<=9` part is **proved empty** for primitive `g` (new support/`d>=10` Lemma in Section 4, proved here modulo the finite index-closure check [C] in the verifier); (FEAT) via the boundary component is proved under an improved exact sufficient condition (Section 3, proved here modulo named imports), strictly weaker than the tiny-note condition; `Psi_W` itself (not (FEAT) as defined, whose `Phi_Let` is truncated to `0` in `R_W`) is **proved to reject via its letter component** whenever the exact letter inequality of Section 2 holds, in particular for every pair in `R_W` with `L<=30605` (proved here modulo the audited `Psi_W` Theorem R(i) proof and named imports); no nontrivial block-template pair lies in the remaining range unless `T_B^{max}(L)>1500000/1201` (Section 5, proved here modulo the audited rw block-attribution lemma). What remains open in (iii) is exactly: `d>=10`, the letter inequality fails (`L` large, exact form in Section 2), and `m_max` is below the Section 3 threshold. No certified counterexample pair is constructed. (2) For sub-case (ii) (`R_W^{tiny} \ E_9`): the same letter bypass and the same improved boundary condition apply (both stated for all of `R_W^{tiny}`), and (FEAT) via LIN9 is **proved** whenever some differing `w in supp_9(g)` satisfies the exact small-count inequality of Section 7 (proved here modulo the restated `Phi` definitions and the `ln2` bracket). What remains open in (ii) is exactly: the letter inequality fails, the Section 3 boundary condition fails (including the all-`Delta=0` sub-subcase, where LIN9 is the only (FEAT) route), and every differing `w` fails the Section 7 inequality. `(GUARD)` for `L<h<2L` is **OPEN**. No Lean, no milestone claim, no general lower bound.** Exactly `eps=1/20`; no other noise rate is considered. Session 50, 2026-12-12, branch `research/506-s50-rwtiny3-20261212`, based on `origin/optimal-noisy` at `1bfe210f`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps=1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A<=C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output).

Sources read and used, at their stated scopes (nothing beyond the labelled items is imported):
[full-read-bl-rw-506.md](full-read-bl-rw-506.md) repaired version at `98c195e7` on `origin/optimal-noisy` (definitions of `R_W`, `R_W^{tiny}`, `Delta`, `Psi_W` components, `M(S,g)`, `kappa=10^-9`, (FEAT); Lemma Q quantization `Delta=m/(L1h)`; Lemma BA block attribution in its Section 4.2, used only in Section 5 below);
[full-read-bl-rw-tiny-506.md](full-read-bl-rw-tiny-506.md) repaired version on `origin/optimal-noisy` (subdivision (i)-(iii) of `R_W^{tiny}`; Section 5 sufficient condition `d*10^9>=214375*T_B^{max}(L)*L1` for (iii), whose proof this note sharpens in Section 3; sub-case (i) is **not** worked on here, per packet instructions);
[full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) audited (definitions of `Phi_Let` (zero below the letter threshold), `Phi_UM`, `Phi_LIN9`, `Phi_BND`, `T_B`, `T_w`, `M(S,g)=min{D_B,8750(ln2)L/h^4}` restated in Section 1; Theorem R and in particular its letter-case proof (i) in Section 6, used in Section 2 exactly as labelled there);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) audited Lemma 4.1 (`W_block>=1/h`, labelled (I-W) below) and Lemma 4.3 (`E_9` integrality for `s<=8`, labelled (I-E9int) below, used only for the already-known location `s>8` in (iii));
[full-read-bl-mi-506.md](full-read-bl-mi-506.md) audited Lemma D / `d=2,3` impossibility (labelled (I-MI-d); **not** needed for the new `d>=10` lemma in Section 4, which assumes the stronger hypothesis `E_9` instead of `Delta_{1..8}=0`; (I-MI-d) is mentioned only as context there).

Companion finite verifier:
[`verify_506_full_read_bl_rw_tiny3.py`](verify_506_full_read_bl_rw_tiny3.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 9.

Labels: **proved** (argument here, modulo named audited imports at their stated scope), **verified finite** (exact bounded computation; the finite index-closure check [C] is exhaustive over the 8 indices and is load-bearing only for the six listed period pairs in Section 4), **conditional** (hypothesis in the same sentence), **open**.

## 0. Result in one paragraph

Let `(S,g) in R_W^{tiny}` (so `L>11856` modulo (I-W) by repaired rw Section 2, `(I-E9int)` gives `Delta_s=0` for `s<=8` in sub-case (iii), `d=gcd(L,h)`, `L=dL1`, `h=dh1`, `m_max=max|m_{s,a,b}|` for the Lemma Q integers). Section 2 proves `Psi_W` rejects every such pair via its letter component (bypassing the truncated `Phi_Let` in (FEAT)) whenever `(98/225)^2*250*10^9*h^4 >= 253*6125*L^5`, in particular whenever `L<=30605`. Section 3 proves (FEAT) via the boundary component whenever `m_max^2*d*h1^2*10^9 >= (588490/3)*T_B^{max}(L)*L1^3` (improving the tiny-note condition, which corresponds to denominator bound `35` and dropping the `(h1/L1)^2` factor). Section 4 proves every `E_9` pair with primitive `g` and `L1>=2` has `d>=10`; hence sub-case (iii) with `d<=9` (in particular every `g0<=8` pair) is empty. Section 5 proves a nontrivial block-template tiny pair has block count ratio `a/d<200/49`, so in the Section 3 remaining range such a pair needs `T_B^{max}(L)>1500000/1201`. Section 7 proves (FEAT) via LIN9 in sub-case (ii) under an exact per-pattern small-count inequality. The complements of these proved ranges in (iii) and (ii) are stated exactly in Sections 6-7 and remain **open**; no pair in them is constructed and no (FEAT) failure is proved there. `(GUARD)` stays **OPEN**.

## 1. Definitions restated

Throughout `eps=1/20`. Notation and formulas are as in repaired rw Section 1 at `98c195e7` (wholeread Sections 5.2 and 8, audited restatement): `M(S,g)=min{D_B(q_S,q_g),8750(ln2)L/h^4}`, `kappa=10^-9`, `gamma_Let=lambda^2[W_block(S)+L^2*sum_a(p_a(S)-p_a(g))^2]`, `f_w=c_9(w;S)/h`, `F_w=c_9(w;g)/L`, `gamma_w=|f_w-F_w|`, and
```
Phi_Let     = gamma_Let^2/[L^2(1+3 gamma_Let)]  if gamma_Let >= 1/(250 sqrt L), else 0,
Phi_LIN9,w  = (gamma_w/2)^2/[400(f_w+1/L) + (17/30) gamma_w],   w in supp_9(g),
T_w         = (u+3+ceil(log2(2/F_w)))/u,
Phi_BND,sab = (Delta_{s,a,b}/2)^2/[8+(2/3)|Delta_{s,a,b}|],  T_B=(u+4+ceil(log2(16L)))/u (u>=3),
Phi_eff = max{Phi_Let, max_a Phi_UM,a, max_w Phi_LIN9,w/T_w, max_{s,a,b} Phi_BND,sab/T_B},
(FEAT): Phi_eff(S,g;u) >= kappa*M(S,g).
```
`R_W`, `R_W^{tiny}`, `Delta_{s,a,b}=m_{s,a,b}/(L1h)` are as in repaired rw Sections 1 and 6 at `98c195e7` (Lemma Q there, audited import). In `R_W`, order-1 equality holds, so `gamma_Let=lambda^2 W_block(S)`, and `Phi_Let=0` by the threshold clause since `gamma_Let<1/(250sqrt L)` throughout `R_W`. Let (I-ln2) be the exact bracket `ln2<7/10` (repaired rw verifier [A] at `98c195e7`). Hence `M(S,g)<=8750*(7/10)*L/h^4=6125L/h^4` whenever the cap is the minimum, and in all cases `M(S,g)<=6125L/h^4` modulo (I-ln2) (used only as an upper bound on `M` in Sections 2, 3, 7; if `M=0` the (FEAT) conclusions there are trivial since all `Phi` terms are `>=0`, and the ratio steps below assume `M>0`).

Untruncated letter expression (used only in Section 2, **not** part of (FEAT) as defined): `Phi_Let^{untr}=gamma_Let^2/[L^2(1+3 gamma_Let)]` for all `gamma_Let>=0`.

## 2. Letter bypass for all of `R_W^{tiny}` (proved modulo named imports; not (FEAT))

**Proposition LET.** *Let `(S,g) in R_W` (hence in either sub-case (iii) or (ii) when also tiny) and suppose the exact inequality*
```
(98/225)^2 * 250 * 10^9 * h^4  >=  253 * 6125 * L^5        (LET)
```
*holds. Then `Psi_W` rejects `g` under `S` with probability `>=1-2^-u` at `n>=2^60 N*(B,L,2^-u)`, for every `B>=h` and `u>=3`, via its letter component. In particular this holds for every pair in `R_W` with `L<=30605`. This is proved modulo (I-W), (I-ln2), and the Theorem R(i) proof in wholeread Section 6 (audited), including its imports (I1),(I4),(I5) at their stated scopes. It is **not** a proof of (FEAT) as defined in Section 1, because `Phi_Let=0` in `R_W` by truncation.*

*Proof.* Order-1 equality gives `gamma_Let=lambda^2 W_block(S)` with `lambda^2=196/225`. By (I-W) (`W_block(S)>=1/h` for primitive `S`, `L<h`) and `h<2L`, `gamma_Let>(196/225)(1/(2L))=98/(225L)`. By the defining `R_W` bound `gamma_Let<1/(250sqrt L)<=1/250` (`L>=1`), so `1+3gamma_Let<=253/250`. Hence, with `Phi_Let^{untr}` as in Section 1,
```
Phi_Let^{untr} >= (98/(225L))^2 / [L^2*(253/250)] = (98/225)^2*(250/253)/L^4.
```
Modulo (I-ln2), `kappa*M(S,g)<=6125L/(10^9 h^4)`. Thus `Phi_Let^{untr}>=kappa*M(S,g)` follows from (LET) by clearing denominators (verifier [A] checks the exact Fraction threshold `coeff*10^9/6125=627200000/20493`, floor `30605` at `h=L`, and `letter_ok(30605,30605)=True`, `letter_ok(30606,30606)=False`; since `h>=L`, (LET) holds whenever `L<=30605`).

It remains to convert `Phi_Let^{untr}>=kappa*M` into rejection by the letter component of `Psi_W`. This is exactly the argument of Theorem R(i) in wholeread Section 6 (audited), with `Phi_Let` replaced by `Phi_Let^{untr}`: that proof uses the hypothesis `gamma_Let>=1/(250sqrt L)` only to identify the truncated `Phi_Let` with the untruncated expression. (Theorem R is stated for `L>=18`; here `L>11856` modulo (I-W) by repaired rw Section 2, so that range hypothesis is met.) Its steps are: `tau_L^2/(gamma_Let^2/4)=196(u+1)L^2/(n gamma_Let^2)<=196(u+1)/(n Phi_Let^{untr})` (using `gamma_Let^2/L^2>=Phi_Let^{untr}`, since `1+3gamma_Let>=1`), giving `tau_L<=gamma_Let/2` from `n*Phi_Let^{untr}>=C_W*kappa*u*ln2/6` (from `n>=C_W*max(h^4u/(52500L),u*ln2/(6D_B))`, imports (I1),(I5) as in Theorem R); `Var_S(Z)<=L^2(1+3gamma_Let)` (import (I4)) giving per-group deviation probability `<=4Var/(m gamma_Let^2)<=8G/(n Phi_Let^{untr})<=1/4` for `m>=n/(2G)`, `G=6u+19`, above the gate; and the median-of-means step from (I4) giving acceptance probability `<=exp(-G/8)<=2^{-(u+1)}<=2^-u`. No other property of the threshold is used. `[]` (Verifier [A] checks only the exact constant/threshold arithmetic; the probabilistic steps are the imported Theorem R(i) proof.)

Remark. Section 2 is a bypass of (FEAT), not (FEAT) itself: in `R_W` the defined `Phi_eff` sets the letter term to `0`, so (FEAT) in the remaining range of Sections 6-7 must come from boundary/LIN9 terms (in (iii), boundary only, since UM/LIN9 vanish on `E_9`). The bypass nevertheless proves `Psi_W` soundness on the stated range, which is the operational content needed for the guard.

## 3. Sharper boundary sufficient condition in the tiny case (proved here modulo (I-ln2) and Lemma Q)

**Proposition BND.** *Let `(S,g) in R_W^{tiny}` with `m_max:=max|m_{s,a,b}|>=1` (Lemma Q integers; if `m_max=0` the boundary component is `0`). If*
```
m_max^2 * d * h1^2 * 10^9  >=  (588490/3) * T_B^{max}(L) * L1^3,   T_B^{max}(L)=(7+ceil(log2(16L)))/3,   (BND)
```
*then (FEAT) holds at `(S,g)` via the boundary component, for every `u>=3`. This improves the tiny-note Section 5 condition `d*10^9>=214375*T_B^{max}(L)*L1`: (BND) with `m_max>=1` is implied by that condition being replaced by the weaker hypothesis displayed, because `(588490/3)<214375` and the factor `(h1/L1)^2>1` is retained. (BND) is sufficient, not proved necessary.*

*Proof.* Take `(s,a,b)` attaining `m_max`, `gamma=|Delta_{s,a,b}|=m_max/(L1h)<1/(50h)` (tininess). `Phi_BND=gamma^2/(32+(8/3)gamma)>=gamma^2/Dden` with `Dden=32+(8/3)gamma<=32+(8/3)/(50h)<=32+2/75=2402/75` (using `h>=2`; the middle inequality is `gamma<1/(50h)`). For `u>=3`, `T_B=(u+4+C)/u=1+(4+C)/u` with `C=ceil(log2(16L))` is decreasing in `u`, so `T_B<=T_B^{max}(L)=(7+C)/3`. Modulo (I-ln2), `M<=6125L/h^4` (Section 1; if `M=0` there is nothing to prove). Hence, for `M>0`,
```
(Phi_BND/T_B)/(kappa*M) >= [gamma^2/(Dden*T_B^{max})] / [6125L/(10^9 h^4)]
  = m_max^2 * h^2 / (Dden*6125*T_B^{max}*L*L1^2)
  = m_max^2 * d * h1^2 * 10^9 / ((588490/3)*T_B^{max}*L1^3),
```
using `gamma=m_max/(L1h)`, `h=dh1`, `L=dL1` (so `h^2/(L*L1^2)=d*h1^2/L1^3`) and `Dden*6125=(2402/75)*6125=588490/3`. The last ratio is `>=1` iff (BND) holds. Verifier [B] checks `Dden<=2402/75`, `588490/3<214375`, the ratio algebra on samples, and sample `m_need` values (minimal `m>=1` satisfying (BND): `d=10,L1=100000,e=1` gives `5`; `d=490,L1=100000,e=1` gives `1`). `[]`

Define the **BND-open range** in `R_W^{tiny}` by failure of (BND) (with the convention that `m_max=0` is BND-open, boundary component `0`). Outside it, (FEAT) is proved via boundary for both sub-cases (no `E_9` hypothesis is used in Proposition BND beyond tininess and Lemma Q). The improvement over the tiny-note condition is only the constant `214375 -> 588490/3` (factor `35/(2402/75)=1.093...` from the denominator bound, using tininess `gamma<1/(50h)` instead of `gamma<=1`) times `(h1/L1)^2<4`: it shrinks the remaining range by a bounded factor and does not close it asymptotically, since `m_need` in (BND) still grows like `sqrt(T_B^{max}*L1/d)` up to the displayed exact factors. This is a proved limitation of the cap-based boundary estimate alone, not a disproof of (FEAT) there (actual `M=D_B` may be below the cap).

## 4. `E_9` support, shortest cycles, and `d>=10` (proved here; finite check [C])

This section assumes `E_9(S,g)` (order-1 and order-9 cyclic frequencies equal), `L<h<2L`, `g` primitive. It is used only for sub-case (iii).

**Lemma SUPP.** *On `E_9`, for every `w in Sigma^9`, `c_9(w;g)=L1*t_w` and `c_9(w;S)=h1*t_w` for an integer `t_w>=0`; `sum_w t_w=d`; hence the number of distinct 9-mers occurring in `g` (equivalently in `S`) is at most `d`. **Proved here.***

*Proof.* `E_9` is `c_9(w;S)/h=c_9(w;g)/L`, i.e. `L1*c_9(w;S)=h1*c_9(w;g)` after cancelling `d=gcd(L,h)`; coprimality of `(L1,h1)` gives `c_9(w;g)=L1*t_w`, `c_9(w;S)=h1*t_w` with `t_w in Z>=0` (same coprime argument as Lemma Q in repaired rw). Summing over `w`, `L=sum_w c_9(w;g)=L1*sum_w t_w=dL1`, so `sum_w t_w=d`. Distinct occurring 9-mers are those with `t_w>=1`, at most `sum_w t_w=d` of them. `[]`

Let `H_t` be the directed multigraph with vertices the 8-mers occurring in `g`, and `t_w` parallel edges for each occurring 9-mer `w` (edge from its first 8 letters to its last 8 letters); `H` denotes the underlying simple digraph (one edge per occurring 9-mer). `H_t` has `d` edges counting multiplicity, is balanced (indegree=outdegree at each vertex counting multiplicity, since `g` is a closed walk using edge `w` exactly `c_9(w;g)=L1*t_w` times in the `L1`-fold duplication; dividing by `L1` gives balance of `H_t`), and its support (vertices/edges occurring) is strongly connected (the closed walk `g` visits every occurring edge). Also `L1>=2`: `L1=1` would give `h1<2L1=2`, so `h1=1` and `h=L`, contradicting `L<h`.

**Lemma ELL.** *Let `v in Sigma^8`, `z in Sigma`, `w_z` the successor of `v` in the de Bruijn graph `B(Sigma,8)` by letter `z`. Let `ell(z)` be the length of the shortest directed cycle through the edge `v->w_z` in `B(Sigma,8)`. Then `ell(z)=min{8-b: b in [0,7], prefix_b(v)=suffix_b(v), v[b]=z} union {9}`, with the convention that the minimum over the empty set is `9` (border `b=0` is vacuous, giving candidate `8` when `z=v[0]`; border `b=7` occurs iff `v` is constant, giving candidate `1`). Moreover, for `z!=z'`, `ell(z)+ell(z')>=10`. **Proved here modulo the finite index-closure check [C] for the six gcd-1 period pairs listed below.***

*Proof.* Distance in `B(Sigma,8)` from `u` to `v` equals `8-m`, where `m` is the longest suffix of `u` equal to a prefix of `v`: appending `v[m..7]` to `u` gives a walk of length `8-m` to `v`; conversely a walk of length `t<=8` from `u` to `v` has last 8 letters `v`, so `suffix_{8-t}(u)=prefix_{8-t}(v)`, giving `t>=8-m`, and `t>8` is `>=9>=8-m`. Hence `ell(z)=1+dist(w_z,v)`. Overlap `m=8` means `w_z=v`, i.e. `v` constant and `z` that letter, giving `ell=1` (border `b=7`). For `1<=m<=7`, `suffix_m(w_z)=prefix_m(v)` iff `suffix_{m-1}(v)=prefix_{m-1}(v)` (border `b=m-1`) and `z=v[m-1]=v[b]`, giving `ell(z)=9-m=8-b`. Maximising `m` minimises `8-b` over borders with `v[b]=z`; if no `m>=1` works, `m=0` and `ell(z)=9`. This is the displayed formula. Border `b` (prefix=`suffix`) is equivalent to period `p=8-b` of the length-8 string `v` (`v[i]=v[i+p]` for `i+p<8`), by reindexing.

Now let `z!=z'`. If `v=a^8` is constant, borders are all `b` with `v[b]=a`, so `ell(a)=1` and `ell(z)=9` for `z!=a`; any distinct pair sums to `>=10`. Assume `v` nonconstant; then no period `1` occurs, so `ell(z),ell(z')>=2` or `=9`. If one equals `9`, the sum is `>=11`. Else `p:=ell(z)<=8` and `q:=ell(z')<=8` are periods of `v` with `z=v[8-p]`, `z'=v[8-q]`. If `p+q>=10` there is nothing to prove. Suppose `p+q<=9`; swapping, `p<q` (if `p=q` then `z=z'`, contradiction). With `2<=p<q<=8` and `p+q<=9`, the only pairs are `(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(4,5)` (verifier [C] enumerates this list). If `gcd(p,q)=1` (pairs `(2,3),(2,5),(2,7),(3,4),(3,5),(4,5)`), the period equalities `v[i]=v[i+p]`, `v[i]=v[i+q]` generate, on indices `{0..7}`, a single equivalence class (finite index closure, verifier [C]: each listed pair closes to one class), so `v` is constant, contradiction. If `gcd(p,q)>1`, the remaining pairs are exactly the multiples `(2,4),(2,6),(3,6)` (verifier [C]); then `8-q` and `8-p` are congruent mod `p` and both in `[0,7]`, so period `p` gives `v[8-q]=v[8-p]`, i.e. `z'=z`, contradiction. Hence `p+q>=10`. `[]` (Verifier [F] records the sharp instance `v=00100100`, borders `[0,1,2,5]`, periods `[3,6,7,8]`, `ell(1)=3`, `ell(0)=7`, sum `10`.)

**Theorem D10.** *Under `E_9`, `L<h<2L`, `g` primitive (so `L1>=2` as above), `d>=10`. In particular sub-case (iii) with `d<=9` — including every pair with `g0=h-L<=8`, since `d<=g0` — is empty. **Proved here modulo verifier [C] (via Lemma ELL) and the elementary Eulerian cycle decomposition sketched below.***

*Proof.* If every vertex of `H` has distinct outdegree `1`, the successor map `f` on occurring 8-mers is deterministic, and the vertex sequence of `g` satisfies `v_{i+1}=f(v_i)` cyclically. Hence all `v_i` lie on one `f`-cycle of length `ell<=|vertices(H)|<=|edges(H)|<=d` (each vertex has outdegree `>=1` in `H`, so `#vertices<=#edges`), and `g_{i+ell}=g_i` for all `i` (first letters of equal vertices). With `p0=gcd(ell,L)`, steps of size `ell` generate `p0Z_L`, so `g` has period `p0|L` with `p0<=ell<=d<L` (`L=dL1`, `L1>=2`), contradicting primitivity of `g`. Thus some occurring `v` has two distinct outgoing edges in `H`, adding letters `z!=z'`.

Decompose the balanced multigraph `H_t` (total `d` edges) into directed simple cycles: repeatedly take a shortest directed closed walk in the remaining balanced multigraph (which exists: following remaining edges from any vertex with a remaining edge must eventually repeat a vertex, giving a closed walk; a shortest such is simple), remove it (balance is preserved), and continue. The cycles containing a copy of edge `z` and a copy of edge `z'` are distinct: a simple cycle visits `v` once, using exactly one outgoing edge at `v`. Their lengths `A',B'` satisfy `A'>=ell(z)`, `B'>=ell(z')` (they are cycles through those edges in `B(Sigma,8)`), and `A'+B'<=d` (edge-disjoint in the multigraph). By Lemma ELL, `A'+B'>=ell(z)+ell(z')>=10`, so `d>=10`. `[]`

Remark. Theorem D10 uses `E_9` (Lemma SUPP), not merely `Delta_{1..8}=0`; the audited (I-MI-d) conclusion `d>=4` under the weaker hypothesis is not comparable and is not used here. Theorem D10 does not by itself prove (FEAT) for `d>=10`; it only removes `d<=9` from sub-case (iii).

## 5. Block templates cannot lie in the BND-open range except possibly for very large `T_B^{max}` (proved here modulo rw Lemma BA)

Consider a block-template pair `S=Q^aP`, `g=Q^{a-1}P` (`a>=2`, block length `M`, `P!=Q` words of length `M` over `Sigma`), in `R_W^{tiny}` (either sub-case). Then `d=M`, `L1=a`, `h1=a+1`, `g0=M`, and order-1 equality forces `c(P)=c(Q)`: writing `q_x=c_x(Q)`, `delta_x=c_x(P)-c_x(Q)`, equality `((a+1)q_x+delta_x)/(a+1)=(aq_x+delta_x)/a` gives `a*delta_x=(a+1)*delta_x`, so `delta_x=0`. Let `t=#{o:P[o]!=Q[o]}>=1`, `delta_o=e_{P[o]}-e_{Q[o]}`.

For `1<=r<M`, repaired rw Lemma BA(i) (audited import, Section 4.2 there) gives at lag `s=r` (`J=0`): `K_r=a*D(r)-Sp_{g0}(r)`, where `D(r)=A_{QP}(r)+A_{PQ}(r)-A_{PP}(r)-A_{QQ}(r)` (the `A`-parts in rw notation), `Sp_{g0}(r)=(A_{PP}-A_{QQ})+(B_{QP}+B_{PQ}-2B_{QQ})`, and `Delta_r=K_r/(a h)`. Tininess is `|K_r(x,y)|<a/50` for all `r,x,y`.

**Lemma BT.** *For a nontrivial (`P!=Q`) block-template pair in `R_W^{tiny}`, `a/d<200/49` (with `d=M`). **Proved here modulo rw Lemma BA(i).***

*Proof.* Bound `|Sp_{g0}(r;x,y)|<=4t`: `A_{PP}-A_{QQ}` sums over `o<M-r` and is nonzero only for `o` in the support of `delta` or `o+r` in the support (at most `2t` values, each term in `{-1,0,1}`), so `<=2t` in absolute value; `B_{QP}-B_{QQ}` sums over `o>=M-r` and differs only when the destination offset `o+r-M` is in the support (at most `t` values), similarly `B_{PQ}-B_{QQ}` differs only when `o` is in the support (at most `t` values), and `(B_{QP}+B_{PQ}-2B_{QQ})=(B_{QP}-B_{QQ})+(B_{PQ}-B_{QQ})`, so `<=2t`. Total `<=4t`.

Expand `D(r;x,y)=-sum_{o<M-r} delta_o(x)delta_{o+r}(y)` (from `e_{P}=e_{Q}+delta_o` in each `A` term: `QP+PQ-PP-QQ=-delta_o tensor delta_{o+r}`). If some entry `D(r;x,y)!=0` (an integer), then `a<=a|D(r;x,y)|<=|K_r|+|Sp_{g0}|<a/50+4t`, so `a*49/50<4t<=4M=4d`, i.e. `a/d<200/49`. If `D(r)=0` for all `r`, summing `D(r)+D(r)^T` over `r=1..M-1` gives `-sum_{o!=o'}delta_o tensor delta_{o'}=sum_o delta_o tensor delta_o` (using `sum_o delta_o=c(P)-c(Q)=0`), while the left side is `0`; taking traces gives `sum_o||delta_o||^2=0`, so every `delta_o=0` and `P=Q`, contradiction. Hence the first case must occur. `[]`

**Corollary BT2.** *A nontrivial block-template pair in `R_W^{tiny}` lying in the BND-open range (Section 3) must satisfy `T_B^{max}(L)>1500000/1201`, i.e. `ceil(log2(16L))>=3740` (so `L>2^3735`). **Proved here modulo rw Lemma BA(i), (I-ln2), Lemma Q.***

*Proof.* If `m_max=0` (all gaps zero), Lemma BT's proof gives `a<=4t` or `P=Q` (from `aD(r)=Sp_{g0}(r)` at `J=0`), so `a/d<=4<200/49` directly. If `m_max>=1`, BND-open means `m_max^2*d*h1^2*10^9<(588490/3)*T_B^{max}*a^3` (Section 3 with `L1=a`, `h1=a+1`), hence `d*h1^2*10^9<(588490/3)*T_B^{max}*a^3`, i.e. `a/d>(h1/a)^2*10^9/((588490/3)*T_B^{max})>10^9/((588490/3)*T_B^{max})`. Combined with `a/d<200/49` (Lemma BT), `10^9/((588490/3)*T_B^{max})<200/49`, i.e. `T_B^{max}>49*10^9/(200*(588490/3))=1500000/1201`. With `T_B^{max}=(7+C)/3`, `C=ceil(log2(16L))`, this needs `C>=3740` (verifier [D]: minimal such `C` is `3740`, so `16L>2^3739`, i.e. `L>2^3735`). `[]`

## 6. Sub-case (iii): exactly what remains open

Sub-case (iii) is `(S,g) in R_W^{tiny} cap E_9` with some `Delta_s!=0` (necessarily `s>8` by (I-E9int)). Assembling Sections 2-5, (FEAT) for `Psi_W` in (iii) is **proved** in each of the following proved ranges (labels in parentheses):

- `d<=9`: empty, no pair exists (Theorem D10, **proved** modulo [C]).
- Letter inequality (LET) holds (in particular `L<=30605`): `Psi_W` rejects via letter component (**proved modulo imports in Section 2**; this is soundness of `Psi_W`, not (FEAT) as defined).
- (BND) holds with the actual `m_max>=1`: (FEAT) via boundary (**proved** modulo (I-ln2), Lemma Q).

The remaining range in (iii) is therefore exactly: `d>=10`, (LET) fails, and (BND) fails (i.e. `m_max^2*d*h1^2*10^9<(588490/3)*T_B^{max}(L)*L1^3`, including the possibility `m_max>=1` small relative to `sqrt(T_B^{max}*L1/d)` up to the exact factors in (BND)). By Corollary BT2, no nontrivial block-template pair lies in this remaining range unless `T_B^{max}(L)>1500000/1201`. Whether (FEAT) holds throughout this remaining range (via actual `D_B<cap` making `M=D_B`, or a sharper variance/boundary estimate), or whether an exact certified pair in it violates (FEAT), is **open**. No pair in the remaining range is constructed here; the figure-eight instances in verifier [G] are `E_9` primitive pairs at `(d,L1)=(10,20),(10,40)` with `max|m|` equal to `399,219,1599,1115` respectively (far above the tiny bound `L1/50` and above `m_need=1` at those parameters), i.e. they are not tiny and do not settle the remaining range (**verified finite, evidence only**).

## 7. Sub-case (ii): LIN9 sufficient condition and exactly what remains open

Sub-case (ii) is `(S,g) in R_W^{tiny} \ E_9`. Sections 2 (letter bypass) and 3 (boundary (BND)) apply verbatim to all of `R_W^{tiny}`, hence to (ii) in their stated ranges. In addition:

**Proposition LIN.** *Let `(S,g) in R_W^{tiny}` (no `E_9` hypothesis) and let `w in supp_9(g)` differ (`gamma_w>0`), with `c=c_9(w;g)>=1`, `B_w=ceil(log2(2L/c))`, `T_w^{max}=(6+B_w)/3`. If the exact inequality*
```
gamma0^2 / ([1600(c+1)/L + (1600+34/15)*gamma0] * T_w^{max})  >=  6125*L/(10^9*h^4),
  gamma0=1/(L1*h),                                                    (LIN)
```
*holds, then (FEAT) holds at `(S,g)` via the LIN9 component, for every `u>=3`. **Proved here modulo (I-ln2) and the restated `Phi_LIN9/T_w/M` definitions in Section 1.***

*Proof.* Nonzero `gamma_w` is a difference `|c_9(w;S)/h-c_9(w;g)/L|` with nonzero integer numerator over `Lh` after reduction to Lemma Q denominator `L1h` (same computation as Lemma Q: `|L1*c_9(w;S)-h1*c_9(w;g)|>=1`), so `gamma_w>=gamma0=1/(L1h)`. Also `f_w<=F_w+gamma_w=c/L+gamma_w`. Hence the denominator of `Phi_LIN9,w` satisfies `1600(f_w+1/L)+(68/30)gamma_w<=1600(c+1)/L+(1600+34/15)gamma_w`, so `Phi_LIN9,w>=gamma_w^2/[1600(c+1)/L+(1600+34/15)gamma_w]`. The function `gamma|->gamma^2/(A+B gamma)` (`A,B>0`) is increasing on `gamma>0` (for `0<gamma1<gamma2`, `gamma1^2(A+B gamma2)-gamma2^2(A+B gamma1)=(gamma1-gamma2)(A(gamma1+gamma2)+B gamma1 gamma2)<0`), so the bound is minimized at `gamma_w=gamma0`, giving the numerator in (LIN). `T_w=(u+3+B_w)/u=1+(3+B_w)/u` is decreasing in `u>=3`, so `T_w<=T_w^{max}`. Modulo (I-ln2), `kappa*M<=6125L/(10^9h^4)` (Section 1; if `M=0` trivial). Thus (LIN) implies `Phi_LIN9,w/T_w>=kappa*M`. Verifier [E] checks the monotonicity identity on samples and evaluates the exact ratio lower bound on samples (e.g. `c=1,d=4,L1=3000` passes with ratio `8648642880320/74125061493>1`; `c=1000,d=4,L1=3000` fails), illustrating that (LIN) is a genuine per-pattern condition, not automatic. `[]`

The remaining range in (ii) is therefore exactly: (LET) fails, (BND) fails (including `m_max=0`, where boundary/LIN9/UM/letter-(FEAT) terms are all zero except possibly LIN9 with `gamma_w>0` from `not E_9`), and every differing `w` fails (LIN). By Corollary BT2 a nontrivial block-template pair in this remaining range needs `T_B^{max}(L)>1500000/1201` (the block-template argument in Section 5 uses only tininess and order-1 equality, hence applies in (ii) as well; if `m_max=0` the same proof gives `a/d<=4`). Whether (FEAT) holds throughout this remaining range via actual `D_B`, or a certified pair there violates (FEAT) (for LIN9, via a proved lower bound `D_B>=Phi_LIN9/(kappa*T_w)` together with the cap comparison), is **open**. No such pair is constructed here. (Import context, not used: audited MI Theorems L/S give `Psi_2` rejection under `Delta_{1..8}=0` at their stated conditions/normalisations; Proposition LIN is the direct (FEAT)-normalised analogue for tiny pairs without that exact-zero hypothesis, with `T_w^{max}` at `u=3` and the cap `6125L/h^4`.)

## 8. Failed approaches (recorded)

- *Sharper `T_B` / denominator constants alone.* Section 3 improves the tiny-note boundary condition only by the exact factors `(2402/75)/35` in the denominator bound and `(h1/L1)^2<4`. Since `m_need` in (BND) still grows like `sqrt(T_B^{max}L1/d)` (exact formula in Section 3), constants cannot close the remaining range for large `L1/d`; this is proved by the ratio formula, not merely a failure to find a bound.
- *Upper-bounding `D_B` by pair/boundary marginals.* Data processing gives `D_B(full)>=D_B(marginal)`, the wrong direction for proving (FEAT) via `M=D_B` small: tiny boundary gaps lower-bound `D_B` only at order `gamma^2`, far below `kappa^{-1}*Phi_BND~10^9*gamma^2/T_B`. No upper bound on `D_B` from `E_9`+tiny pair marginals is proved here, and none is claimed.
- *Letter component as (FEAT).* `Phi_Let` is identically `0` in `R_W` by definition (Section 1); Section 2 therefore proves `Psi_W` rejection (bypass), not (FEAT). Conflating the two would be an error; the ranges are labelled accordingly.
- *Block-template counterexamples.* Ruled out in the remaining range except possibly `T_B^{max}>1500000/1201` (Lemma BT/Corollary BT2). The earlier hope of cancelling `aD(r)` against `Sp_{g0}(r)` at a separating lag is limited by `|Sp_{g0}|<=4t<=4d`, forcing `a/d<200/49` for any nontrivial tiny template.
- *Figure-eight `E_9` patterns as tiny counterexamples (finite evidence).* At the listed patterns in verifier [G], `max|m|` is hundreds/thousands, far above the tiny bound `L1/50`; those instances are not in `R_W^{tiny}` at all. This is finite evidence only and does not prove the remaining range empty or nonempty.

## 9. Finite verifier

`python3 docs/research/verify_506_full_read_bl_rw_tiny3.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] letter constants and threshold (`coeff=19208/102465`, threshold `627200000/20493`, floor `30605`); [B] boundary denominator bound `2402/75`, new constant `588490/3<214375`, ratio algebra and sample `m_need` values; [C] Fine-Wilf index closures for the six gcd-1 pairs and enumeration of the nine period pairs; [D] block-template threshold arithmetic (`T*>1500000/1201`, minimal `C=3740`); [E] LIN9 monotonicity identity and exact ratio evaluations on samples; [F] sharpness instance `v=00100100` (`ell(1)+ell(0)=10`); [G] figure-eight finite instances (`E_9`, primitive, `max|m|` values listed; evidence only).

Recorded output 2026-12-12:
```
    NUMERIC-INT letter coeff=19208/102465 thresh(h=L)=627200000/20493 floor=30605 (exact)
    NUMERIC-INT letter_ok(30605,30605)=True letter_ok(30606,30606)=False (exact)
[ok] [A] letter-bypass constants: coeff, exact threshold floor 30605 at h=L (exact Fraction)
    NUMERIC-INT Dden_max=2402/75 const_new=Dden*6125=588490/3 old=214375 (exact)
    NUMERIC-INT m_need d=10 L1=100000 e=1: 5 (exact; T_Bmax=31/3)
    NUMERIC-INT m_need d=490 L1=100000 e=1: 1 (exact; T_Bmax=37/3)
[ok] [B] boundary constants: Dden<=2402/75, const_new<214375, ratio algebra on samples (exact)
[ok] [C] FW closure: gcd-1 pairs (2,3),(2,5),(2,7),(3,4),(3,5),(4,5) close to one class on {0..7}; period-pair enumeration p<q<=8,p+q<=9,p>=2 is the 9 listed pairs, multiples exactly (2,4),(2,6),(3,6) (exact)
    NUMERIC-INT block threshold T_Bmax > 1500000/1201 (exact Fraction; floor=1248)
    NUMERIC-INT minimal C=ceil(log2(16L)) with T_Bmax>T*: Cmin=3740 (so L>2^(Cmin-5)=2^3735)
[ok] [D] block-template arithmetic: a/d<200/49; BND-open overlap needs T_Bmax above exact threshold (exact)
    NUMERIC-INT LIN9 ratio_lb c=1 d=4 L1=3000 B_w=15: 8648642880320/74125061493 >=1:True (exact)
    NUMERIC-INT LIN9 ratio_lb c=1 d=1 L1=3000 B_w=13: 540540180020/67065531827 >=1:True (exact)
    NUMERIC-INT LIN9 ratio_lb c=2 d=4 L1=3000 B_w=14: 432432144016/5294352833 >=1:True (exact)
    NUMERIC-INT LIN9 ratio_lb c=1000 d=4 L1=3000 B_w=5: 8648642880320/19429884945163 >=1:False (exact)
    NUMERIC-INT LIN9 ratio_lb c=10 d=490 L1=100000 B_w=24: 147004410044100147/660007200850 >=1:True (exact)
[ok] [E] LIN9: monotonicity identity on samples; exact ratio_lb evaluations (c=1 passes, c=1000 fails at sample) (exact)
    NUMERIC-INT v=00100100 borders=[0, 1, 2, 5] periods=[3, 6, 7, 8] ell(1)=3 ell(0)=7 sum=10 (exact)
[ok] [F] sharpness: v=00100100 has ell(1)+ell(0)=3+7=10 (exact finite instance)
    NUMERIC-INT fig8 blocked L1=20: L=200 h=210 max|m|=399 m_need=1 tiny_bound=2/5 prim=(True,True) (exact; finite evidence only)
    NUMERIC-INT fig8 runs L1=20: L=200 h=210 max|m|=219 m_need=1 tiny_bound=2/5 prim=(True,True) (exact; finite evidence only)
    NUMERIC-INT fig8 blocked L1=40: L=400 h=410 max|m|=1599 m_need=1 tiny_bound=4/5 prim=(True,True) (exact; finite evidence only)
    NUMERIC-INT fig8 runs L1=40: L=400 h=410 max|m|=1115 m_need=1 tiny_bound=4/5 prim=(True,True) (exact; finite evidence only)
[ok] [G] fig8 finite instances: E9, primitive, max|m|>m_need at listed (L1,pattern) (finite evidence only)
OK: all tiny3 checks passed
```

The computations are evidence for the finite instances and exact constant identities in the listed ranges; the all-parameter statements (Sections 2-7) are the proofs in the text, with [C] exhaustive over the 8 indices for the six listed period pairs.

## 10. Limitations

- Modulo named imports at their stated scopes: repaired rw Lemma Q and Lemma BA(i) at `98c195e7`; (I-W) and (I-E9int) (guard4 audited); (I-ln2); wholeread Theorem R(i) proof including its imports (I1),(I4),(I5) at audited scope (Section 2 only, with `Phi_Let` replaced by the untruncated expression as justified there); wholeread `Phi` definitions restated in Section 1. (I-MI-d) is not used for any proved claim here.
- Theorem D10 assumes `E_9` and primitive `g` with `L1>=2`; it does not apply in sub-case (ii) (no `E_9`) and does not prove (FEAT) for `d>=10`. Proposition LET is `Psi_W` soundness via the letter component, not (FEAT) as defined. Propositions BND/LIN are sufficient via the cap `M<=6125L/h^4` modulo (I-ln2); failure of (BND)/(LIN) does not prove (FEAT) failure (actual `D_B` may be smaller).
- No pair in the remaining ranges of Sections 6-7 is constructed, no (FEAT) failure is proved unconditionally, and `(GUARD)` for `L<h<2L` is not proved in any form. Sub-case (i) is untouched per packet instructions.

## Ledger

- **Question.** Decide sub-case (iii) of `R_W^{tiny}` outside the tiny-note sufficient condition `d*10^9>=214375*T_B^{max}(L)*L1`, then sub-case (ii) the same way (#506 milestone 2, exactly `eps=1/20`): prove (FEAT) for `Psi_W` (e.g. sharper boundary estimate via actual `D_B`/`T_B(u)=O(log L)` or via the letter component) or construct an exact certified pair where (FEAT) fails. Base `origin/optimal-noisy` at `1bfe210f`.
- **Result.** **(iii) partially proved, remainder open.** New: `E_9`+primitive `g` forces `d>=10` (Theorem D10), so `d<=9` (including `g0<=8`) is empty in (iii); improved exact boundary sufficient condition (BND) with constant `588490/3` and `(h1/L1)^2` retained; letter-component bypass proves `Psi_W` rejects all of `R_W` under exact inequality (LET), in particular `L<=30605`; nontrivial block templates in the remaining range need `T_B^{max}>1500000/1201`. Remaining (iii) range stated exactly in Section 6 is **open** (no counterexample constructed). **(ii) partially proved, remainder open.** Same letter bypass and (BND) apply; new exact LIN9 small-count sufficient condition (LIN) proves (FEAT) via LIN9 when a differing pattern satisfies it. Remaining (ii) range stated exactly in Section 7 is **open**. `(GUARD)` stays **OPEN**.
- **Epistemic class.** New proved support/shortest-cycle/`d>=10` lemmas (modulo finite index-closure check [C]), new proved exact sufficient conditions (BND)/(LIN) and letter-bypass threshold (modulo named audited imports), new proved block-template exclusion (modulo rw Lemma BA(i)); finite evidence only for figure-eight instances [G]. No Lean, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps=1/20`; imports (I-W), (I-E9int) (location of nonzero gaps in (iii) only), (I-ln2), repaired rw Lemma Q/Lemma BA(i), wholeread `Phi` definitions and Theorem R(i) proof (Section 2 only) at their audited stated scopes (Section 10).
- **Evidence.** Proofs in Sections 2-7; verifier `verify_506_full_read_bl_rw_tiny3.py` recorded in Section 9 ([A] letter threshold floor `30605`; [B] boundary constant `588490/3` and sample `m_need`; [C] FW closures and period-pair enumeration; [D] block threshold `1500000/1201`, `Cmin=3740`; [E] LIN9 monotonicity and sample ratios; [F] sharpness `ell(1)+ell(0)=10`; [G] fig8 finite instances, evidence only).
- **Failed approaches.** Cap-based boundary constants alone (only bounded-factor improvement, exact `m_need` growth in Section 3); upper-bounding `D_B` by pair marginals (wrong direction by data processing); using the letter component inside (FEAT) as defined (truncated to `0` in `R_W`; Section 2 is a bypass, labelled as such); block-template separating-lag cancellation (bounded by `|Sp_{g0}|<=4t`, Lemma BT); tested figure-eight patterns (not tiny, finite evidence [G]).
- **Recommended next packet.** (a) Independent audit of this note (in particular Section 2's Theorem R(i) substitution, Section 4's decomposition/`ell(z)` argument, and Section 5's `Sp_{g0}` bound). (b) Decide the Section 6 remaining range in (iii): either prove `m_max>=m_need` from `E_9`+tiny+`d>=10` via the branching-vertex excursion counts at lags given by decomposition-cycle lengths, or construct a certified pair there (non-block-template, with proved `D_B` lower bound exceeding `Phi_BND/(kappa*T_B)`). (c) Decide the Section 7 remaining range in (ii): either prove (LIN) for some differing `w` from approximate divisibility `|m_{s,a,b}|<L1/50` (`s<=8`) replacing MI's exact `Delta_{<=8}=0`, or construct a certified tiny pair violating all of (LET)/(BND)/(LIN) with proved `D_B` bound.
- **Branch and commit.** Branch `research/506-s50-rwtiny3-20261212`, based on `origin/optimal-noisy` at `1bfe210f`; verifier commits `4334c733`, `3ddc9f50`, note commit recorded in the push (see git log on the branch). Not merged; no GitHub post.
