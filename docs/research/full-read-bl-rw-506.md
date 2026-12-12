# The residual class `R_W` of the whole-read length guard is nonempty: exact boundary-gap quantization `Delta in (1/(L1 h))Z` (not `(1/h)Z` in general), a certified primitive `C_506` pair in `R_W` rejected by the all-boundary-lag statistic, (FEAT) proved whenever some gap is at least `1/(50h)`, and the remaining tiny-gap subcase open (#506 milestone 2)

Status: **research note, independently audited at `5ab9a0df` (branch `research/506-s50-rwaudit-20261212`), overall PASS with textual repairs R1a-R6c and no claim refuted; those repairs are applied here. Result: goal (a) is FALSE — `R_W` is nonempty (a certified pair is constructed in Section 4 and finite-checked in the verifier); goal (b) is proved only on the subclass of `R_W` where some boundary gap is at least `1/(50h)` (Section 3, an improvement of the unaudited wholeread class-(B) threshold `1/h` to `1/(50h)` at the same `kappa=10^-9`), and is OPEN on the remaining tiny-gap subclass `R_W^{tiny}` (Section 6; the open class is `R_W^{tiny}` with its three sub-cases (i) `E_9` with all `Delta=0`, (ii) `\E_9`, (iii) `E_9` with a tiny nonzero gap at some `s>8`); goal (c) is met — the certified pair of Section 4 lies in `R_W`, and the `Psi_W` all-boundary-lag statistic (which uses neither `h` nor `B`, worst-case `O(nL)`) is proved to reject it at `n>=2^60 N*` (Section 5, using only the imported audited `X5(2)` lower bound and Bernstein, not the unaudited wholeread Theorem R). The naive integrality suggestion behind (a) is false in general: `Delta_{s,a,b}` is an integer multiple of `1/(L1 h)`, where `L=dL1`, `h=dh1`, `d=gcd(L,h)`, and `|Delta|<1/h` is `|m|<L1` for an integer `m`, which does not force `m=0` (Sections 1 and 4.4 give an exact counterexample value `(A0-1)/(A0 h)`). `(GUARD)` for `L<h<2L` stays **OPEN**. No Lean, no milestone claim, no general lower bound.** Exactly `eps=1/20`; no other noise rate is considered. Session 50, 2026-12-12, branch `research/506-s50-rwfix-20261212`, based on `origin/research/506-s49-rw-20261212` at `cabfd1b8` (itself based on `origin/research/506-s49-wholeread-20261212` at `3cac2f5c`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps=1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A<=C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output).

Sources read and used. Unaudited base note, restated and re-checked here (nothing below imports its Theorem R wholesale):
[full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) on `origin/research/506-s49-wholeread-20261212` at `3cac2f5c` (definitions of `Psi_W`, its all-boundary-lag component, `Phi_BND`, `T_B`, `M(S,g)`, `kappa=10^-9`, (FEAT), and `R_W` in its Sections 1.1, 2, 5.2, 8 — rechecked in Sections 1, 3, 5 below and in verifier [A][F][G]; its Section 6 threshold algebra for the boundary case is not used, the rejection in Section 5 is proved directly from `X5(2)`).
Audited imports, at their stated scopes (labelled (I-*) in the text):
[composition3-promise-506.md](composition3-promise-506.md) audited `X5` items 1–4, in particular `X5(2)` `N*(B,L,2^-u)>=B^4u/(52500L)` for `B>L`, `u>=3`, and monotonicity in `B` (restated in
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) Section 1.1);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) Lemma 4.1 (`W_block>=1/h`) and Lemma 4.3 (`E_9` integrality for `s<=8`), audited/re-audited;
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) Bernstein form (via guard3/guard4), Corollary 3.4c exponent shift (conditional there on imported `X2'(c)`), and the distinct-`(L-1)`-mer criterion (I8) (guard3 Proposition 5.1 argument via wholeread (I8), for the `S in C_506` step in Section 4.4);
[full-read-bl-mi-506.md](full-read-bl-mi-506.md) audited Lemma D and the `d=2,3` impossibility (Sections 2–3 there; used only for the remark in Section 6, where only `Delta_{1..8}=0` is needed).

Companion finite verifier:
[`verify_506_full_read_bl_rw.py`](verify_506_full_read_bl_rw.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 8.

Labels: **proved** (argument here, modulo the named (I-*) audited inputs at their stated scope), **imported** (proved in a named audited note at its stated scope), **verified finite** (exact bounded computation; evidence for the parametric formulas, which are proved in the text), **conditional** (hypothesis in the same sentence), **open**.

## 0. Result in one paragraph

Restating the wholeread definitions (Section 1), `R_W` is the class of pairs `(S,g)` with `S in C_506`, `L<h<2L`, `g` primitive of length `L`, equal order-1 frequencies `p_a(S)=p_a(g)`, letter gap `gamma_Let<1/(250sqrt L)`, and every boundary gap `|Delta_{s,a,b}|<1/h` (`s=1..L-1`). (a) `R_W` is **not empty**: Section 4 constructs, for `M=96` and `A0=31617`, `S=Q^{A0}P` (`h=3035328`) and `g=Q^{A0-1}P` (`L=3035232`) from an explicit binary template `Q` and a two-site swap `P`, and proves every `R_W` condition exactly (order-1 equal; `gamma_Let=(196/225)(8/h)<1/(250sqrt L)`; every `|Delta|<1/h` by the block-attribution case split; `S` primitive with distinct `(L-1)`-mers, hence in `C_506`; `g` primitive). (b) (FEAT) `Phi_eff>=10^-9*M(S,g)` is **proved** on the subclass of `R_W` (indeed of all pairs) with `max|Delta|>=1/(50h)`, via the boundary component (Section 3); this covers the certified pair, whose lag-2 gap is `(A0-1)/(A0h)`, between `1/(50h)` and `1/h`. (c) The all-boundary-lag statistic of `Psi_W` (Section 5) rejects the certified pair with probability `>=1-2^-u` at `n>=2^60 N*(B,L,2^-u)`, `B>=h`, proved directly. What remains open is exactly the tiny-gap subclass `R_W^{tiny}`: all `|Delta|<1/(50h)` (equivalently `|m_{s,a,b}|<L1/50`), subdivided in Section 6. `(GUARD)` stays **OPEN**.

## 1. Definitions and exact quantization (proved here)

Throughout `eps=1/20`, `K(a,a)=19/20`, `K(a,b)=1/60` (`a!=b`), `lambda=14/15`, `M=K^{-1}` (diagonal `59/56`, off-diagonal `-1/56`). For a word `X`, `R_X(t;u,v)=#{i:X_i=u,X_{i+t}=v}/|X|` (indices mod `|X|`), `p_a(X)=R_X(0;a,a)`, `c_a(X)` the count of `a`. For `L<h<2L`, `g0=h-L`, the boundary gap is `Delta_{s,a,b}(S,g)=R_S(g0+s;b,a)-R_g(s;b,a)`, `1<=s<=L-1`. The letter gap is `gamma_Let=lambda^2[W_block(S)+L^2 sum_a(p_a(S)-p_a(g))^2]` with `W_block(S)=sum_a Var_W(count_a(W))` over uniform length-`L` windows `W` of `S` (wholeread Section 1.1 restated). Write `d=gcd(L,h)`, `L=dL1`, `h=dh1`, `gcd(L1,h1)=1`, and `C_S(s;a,b)`, `C_g(s;a,b)` for the unnormalised lag counts.

**Lemma Q (quantization; proved here).** *For every pair `(S,g)` and every `s,a,b`,*
```
Delta_{s,a,b} = m_{s,a,b}/(L1 h),   m_{s,a,b} := L1*C_S(g0+s;b,a) - h1*C_g(s;b,a) in Z.
```
*Hence `Delta in (1/(L1 h))Z`, the least possible nonzero `|Delta|` is `1/(L1 h)=d/(Lh)`, and `|Delta|<1/h` iff `|m_{s,a,b}|<L1`. In general `Delta` is **not** a multiple of `1/h`, and `|Delta|<1/h` does not force `Delta=0`. If moreover `p(S)=p(g)` then `c_a(g)=L1 k_a`, `c_a(S)=h1 k_a` for integers `k_a>=0` with `sum k_a=d`, i.e. `p_a=k_a/d`.*

*Proof.* `Delta=C_S/h-C_g/L`; over the common denominator `Lh=d^2L1h1` the numerator is `L C_S-h C_g=d(L1C_S-h1C_g)=d*m`, giving `m/(dL1h1)=m/(L1h)`. `|Delta|<1/h` iff `|m|/(L1h)<1/h` iff `|m|<L1`. Order-1 equality is `L c_a(S)=h c_a(g)`, i.e. `L1c_a(S)=h1c_a(g)`; coprimality gives `h1|c_a(S)`, `L1|c_a(g)`, write `c_a(S)=h1k_a`, `c_a(g)=L1k_a`; summing over `a` gives `sum k_a=d`. `[]` (Verifier [E2] exhibits the exact value `Delta=(A0-1)/(A0h)` of Section 4, a multiple of `1/(L1h)` with `L1=A0` that is not a multiple of `1/h`.)

**Special case `E_9`, `s<=8` (imported (I-E9int), proof rechecked).** If all order-1 and order-9 frequencies of `S,g` agree (`E_9(S,g)`), then for `s<=8`, `R_g(s)=R_S(s)` (a lag-`s` pair frequency is a marginal of the cyclic order-9 frequencies, summing over the other seven positions of the length-9 window — the positions other than offsets `0` and `s`; verifier [I] checks this marginal at `s=1..8`, including `s=8`), so `Delta_{s,a,b}=R_S(g0+s;b,a)-R_S(s;b,a) in (1/h)Z`; with `|Delta|<1/h` this forces `Delta_{s,a,b}=0` for `s<=8`. The `(1/h)Z` guarantee of Lemma 4.3 holds under `E_9` for `s<=8` (outside that scope it can fail; individual gaps may still lie in `(1/h)Z` — e.g. the non-`E_9` `a=3` template pair has `3792/4592` zero gaps, verifier [I], and whenever `L1=1` every gap lies in `(1/h)Z` by Lemma Q alone); this guarantee does not apply to a general pair in `R_W` (no `E_9` is assumed there) nor to `s>8`. (Guard4 Lemma 4.3, **imported (I-E9int)**.)

**Lemma D>0 (proved here modulo invertibility of `K`).** *If `g` is primitive of length `L` and `L<h<2L`, then `D_B(q_S,q_g)>0` for every `S` of length `h`.* Proof: the `L` rotations of `g` are distinct (a nontrivial rotation fixing `g` gives a period), so each length-`L` window of `g` has `p_g(w)=1/L` on its support. If `p_S=p_g` then a support window would have `S`-multiplicity `h/L`, not an integer since `L∤h` for `L<h<2L` — impossible. Hence `p_S!=p_g`, `q_S!=q_g` (`K^{⊗L}` invertible, inverse `M^{⊗L}`), and `D_B>0` iff the laws differ (guard2 Lemma 2.1, **imported** scope as in wholeread (I5)). `[]`

Definitions restated from wholeread Sections 5.2 and 8 (rechecked; verifier [K] checks the zero-gap values used in Section 6(i)): `M(S,g)=min{D_B(q_S,q_g),8750(ln2)L/h^4}`, `kappa=10^-9`, with `gamma_a=lambda|p_a(S)-p_a(g)|`, `sigma_a^2=Var_S(X_a/L)` for `X_a(Y)` the count of `a` in a read `Y`, `f_w=c_9(w;S)/h`, `F_w=c_9(w;g)/L`, `gamma_w=|f_w-F_w|`,
```
Phi_Let     = gamma_Let^2/[L^2(1+3 gamma_Let)]  if gamma_Let >= 1/(250 sqrt L), else 0,
Phi_UM,a    = (gamma_a/2)^2/[2 sigma_a^2 + gamma_a/3],
Phi_LIN9,w  = (gamma_w/2)^2/[400(f_w+1/L) + (17/30) gamma_w],   w in supp_9(g),
T_w         = (u+3+ceil(log2(2/F_w)))/u,
Phi_BND,sab = (Delta_{s,a,b}/2)^2/[8+(2/3)|Delta_{s,a,b}|],  T_B=(u+4+ceil(log2(16L)))/u (u>=3),
Phi_eff = max{Phi_Let, max_a Phi_UM,a, max_w Phi_LIN9,w/T_w, max_{s,a,b} Phi_BND,sab/T_B},
(FEAT): Phi_eff(S,g;u) >= kappa*M(S,g),
R_W = { (S,g): S in C_506, L<h<2L, g primitive length L, p(S)=p(g), gamma_Let<1/(250sqrt L),
        |Delta_{s,a,b}|<1/h for all s,a,b }.
```
In particular `Phi_Let:=0` below the `1/(250sqrt L)` threshold, which holds throughout `R_W`; `Phi_UM,a=0` if `gamma_a=0` and `Phi_LIN9,w=0` if `gamma_w=0`.

## 2. `R_W` is empty for `L<=11856` (proved modulo (I-W))

If `p(S)=p(g)` then `gamma_Let=lambda^2 W_block(S)`. By guard4 Lemma 4.1 (**imported (I-W)**: for primitive `S`, `L<h`, `W_block(S)>=1/h`), `gamma_Let>=(196/225)(1/h)>(196/225)(1/(2L))=98/(225L)` (using `h<2L`). The condition `gamma_Let<1/(250sqrt L)` would give `98/(225L)<1/(250sqrt L)`, i.e. `L>(24500/225)^2`; exactly, `225^2*11856=600210000<=600250000=24500^2<600260625=225^2*11857` (verifier [F]), so `L>11856`. Hence `R_W cap {L<=11856}` is empty. **Proved modulo (I-W).** (Consistent with wholeread Section 7.3 and guard4 Corollary 6.4; the pair of Section 4 has `L=3035232`.)

## 3. (FEAT) whenever some boundary gap is at least `1/(50h)` (proved here)

**Lemma B50.** *Let `L>=18`, `L<h<2L`, `u>=3`, and suppose `|Delta_{s,a,b}|>=1/(50h)` for some `s,a,b`. Then `Phi_BND,sab/T_B>=kappa*M(S,g)`; in particular (FEAT) holds at `(S,g)` via the boundary component. This improves the wholeread class-(B) threshold `1/h` to `1/(50h)` at the same `kappa`.*

*Proof.* Write `gamma=|Delta|in[0,1]`; `Phi_BND=gamma^2/(32+(8/3)gamma)`, increasing in `gamma>0` (for `0<gamma1<gamma2`, `gamma1^2(32+c gamma2)-gamma2^2(32+c gamma1)=(gamma1-gamma2)(32(gamma1+gamma2)+c gamma1 gamma2)<0` with `c=8/3`). For `gamma>=1/(50h)`, `Phi_BND>=gamma^2/(32+8/3)>=gamma^2/35`. Also `T_B<=L`: indeed `ceil(log2(16L))<=L` for `L>=8` (since `16L<=2^L` by induction from `L=8`: `16(8)=128<=256`, and `16(L+1)<=2^L+16<=2^{L+1}` for `L>=4`), so `T_B<=1+(4+L)/3=(L+7)/3<=L` for `L>=4` (using `u>=3`, `T_B=1+(4+ceil(log2(16L)))/u`). And `M(S,g)<=8750(ln2)L/h^4<=6125L/h^4` using `ln2<7/10` (verifier [A], atanh(1/3) series with exact geometric tail bound, rechecked here). If `M(S,g)=0` the conclusion `Phi_BND/T_B>=kappa*M(S,g)=0` is trivial since `Phi_BND,T_B>0` (verifier [K]); assume `M(S,g)>0` for the ratio. Hence
```
(Phi_BND/T_B)/M >= [gamma^2/(35L)]/[6125L/h^4] = gamma^2 h^4/(214375 L^2)
                 = (gamma h)^2 * (h^2/L^2)/214375 > (gamma h)^2/214375 >= 1/(2500*214375)
                 = 1/535937500 > 10^-9 = kappa,
```
using `gamma h>=1/50` and `h>L`. Verifier [F] checks `1/535937500>1/10^9` exactly. `[]`

**Corollary.** For `L>=18` (hence for every pair in `R_W`, by Section 2, which modulo (I-W) excludes `L<=11856`), on `R_W` (FEAT) is proved whenever `max|Delta|>=1/(50h)`, i.e. whenever some `|m_{s,a,b}|>=L1/50`. The only remaining part of `R_W` for (FEAT) is the tiny subclass `R_W^{tiny}` defined in Section 6.

## 4. A certified pair in `R_W` (proved here; template inputs verified finite)

### 4.1 Template

Let `M=96`, `Q` the binary word (alphabet `{A,C}`, encoded `0/1` in the verifier)
```
Q = ACACACACCCACCACAACCCACCCACCAACAACACACACCCAACCACCCAACAACAAAACACCCAACCAACCCACCACACCCCACCCAAACACAAC
```
and `P` obtained from `Q` by swapping the symbols at offsets `q1=49` (`Q=A->P=C`) and `q2=51` (`Q=C->P=A`); `P=Q` elsewhere. Thus `d:=q2-q1=2`, `P` and `Q` have the same letter counts (53 `C`'s; verifier [B]), and they differ exactly at `{49,51}`. The marker `K0=Q[0:24]` (offsets `0..23`, avoiding both sites, hence the same in `P`) occurs in each of `QQ,QP,PQ` exactly at starts `0,96` (verifier [B], exact).

For an integer `a>=2` put `S_a=Q^aP` (length `h=(a+1)M`), `g_a=Q^{a-1}P` (length `L=aM`), so `g0=M`, `gcd(L,h)=M`, `L1=a`, `h1=a+1`. The certified pair is at `a=A0=31617` (Section 4.4): `L=3035232`, `h=3035328`.

### 4.2 Block-attribution lemma (proved here)

For `X,Y in {Q,P}` and `0<=r<M` define `4x4` count matrices
`A_{XY}(r)=sum_{o<M-r} e_{(X[o],Y[o+r])}`, `B_{XY}(r)=sum_{o>=M-r} e_{(X[o],Y[o+r-M])}` (`B=0` if `r=0`), where `e_{(x,y)}` is the basis matrix at source letter `x`, destination letter `y`. Write `F(r)=A_{QQ}(r)+B_{QQ}(r)` and
```
Sp_int(r)  = (A_QP+A_PQ-2A_QQ) + (B_QP+B_PQ-2B_QQ),
Sp_edge(r) = (A_QP+A_PQ-2A_QQ) + (B_PP-B_QQ),
Sp_g0(r)   = (A_PP-A_QQ) + (B_QP+B_PQ-2B_QQ),
D(r)       = (A_QP+A_PQ-A_PP-A_QQ)   (= Sp_S0-Sp_g0 below),
```
all at the same `r`. Let `Cnt_S(t),Cnt_g(s)` be the unnormalised lag-count matrices and `K_{s}=a*Cnt_S(M+s)-(a+1)*Cnt_g(s)` for `1<=s<L=aM`, so `Delta_s=Cnt_S/h-Cnt_g/L=K_s/(a h)` entrywise and `|Delta|<1/h` iff `|K_s|<a` entrywise.

**Lemma BA.** *For every `a>=2` and `s=JM+r`, `0<=r<M`: (i) `J=0` (`1<=r<M`): `K_s=a*D(r)-Sp_g0(r)`. (ii) `1<=J<=a-2` (vacuous if `a=2`): `K_s=-Sp_int(r)`. (iii) `J=a-1`: `K_s=-Sp_edge(r)`.*

*Proof.* Decompose lag pairs by the block `i` of the first endpoint and its offset `o`. In `g_a` (cycle of `a` blocks: `a-1` of `Q`, one `P`), lag `s`: offsets `o<M-r` land in block `i+J` at offset `o+r` (contribution `A_{X_i,X_{i+J}}(r)`), offsets `o>=M-r` land in block `i+J+1` at offset `o+r-M` (contribution `B_{X_i,X_{i+J+1}}(r)`). In `S_a` (cycle of `a+1` blocks), lag `M+s=(J+1)M+r`: landings are in blocks `i+J+1` and `i+J+2` respectively. In a cycle with exactly one `P` block, block pairs at distance `0` are `QQ` (count `N-1`) and `PP` (1); at any distance `1<=t<=N-1` they are `QP` (1: the source `t` blocks before `P`), `PQ` (1: source `P`), `QQ` (`N-2`). Applying these counts case by case:
(i) `J=0`: `Cnt_g=(a-1)A_{QQ}+A_{PP}+(a-2)B_{QQ}+B_{QP}+B_{PQ}=aF+Sp_g0`; `Cnt_S=(a-1)A_{QQ}+A_{QP}+A_{PQ}+(a-1)B_{QQ}+B_{QP}+B_{PQ}=(a+1)F+Sp_S0` with `Sp_S0=(A_{QP}+A_{PQ}-2A_{QQ})+(B_{QP}+B_{PQ}-2B_{QQ})`; hence `K_s=a*Sp_S0-(a+1)*Sp_g0=a*D(r)-Sp_g0(r)` (the `B`-terms of `Sp_S0-Sp_g0` cancel). (Here distance `2` in `S_a` needs `a+1>=3`, i.e. `a>=2`.)
(ii) `1<=J<=a-2`: `Cnt_g=aF+Sp_int` (distances `J,J+1` in the `a`-cycle), `Cnt_S=(a+1)F+Sp_int` (distances `J+1,J+2` in the `(a+1)`-cycle, same `Sp_int`), so `K_s=-Sp_int`.
(iii) `J=a-1`: `Cnt_g` uses distances `a-1` (nonwrap) and `0` (wrap): `(a-2)A_{QQ}+A_{QP}+A_{PQ}+(a-1)B_{QQ}+B_{PP}=aF+Sp_edge`; `Cnt_S` uses distances `a` and `0`: `(a-1)A_{QQ}+A_{QP}+A_{PQ}+aB_{QQ}+B_{PP}=(a+1)F+Sp_edge`; so `K_s=-Sp_edge`. `[]` (Verifier [C2] checks these formulas against brute-force lag counts at every lag for `a=3,4`.)

### 4.3 Finite template inputs (verified finite)

Exact computation on the template (verifier [C]):
- `D(r)=0` for all `1<=r<96`, `r!=2`;
- `D(2)=Sp_g0(2)=E` where `E=[[1,-1],[-1,1]]` on source/destination letters `(A,C)` and `0` for entries involving `G,T`;
- `max|Sp_int(r)|=max|Sp_edge(r)|=2` (`0<=r<96`) and `max|Sp_g0(r)|=2` (`1<=r<96`), entrywise.

### 4.4 The certified pair at `a=A0=31617` (proved here modulo [C] inputs and (I8)-type distinct-mer criterion proved below)

Let `A0=31617`, `S=S_{A0}`, `g=g_{A0}`, `L=3035232`, `h=3035328`.

*Order-1 equal.* `c(P)=c(Q)`, so `c(S)=(A0+1)c(Q)` and `c(g)=A0 c(Q)`; dividing by `h=(A0+1)M` and `L=A0M` gives the same `p` (indeed `p_a=k_a/96` with `k_a=c_a(Q)`, matching Lemma Q).

*All boundary gaps `<1/h`, and one gap `>=1/(2h)`.* By Lemma BA and Section 4.3: case (i) `r!=2`: `K_s=-Sp_g0(r)`, `|K_s|<=2<A0`; case (i) `r=2`: `K_s=A0*E-E=(A0-1)E`, `|K_s|<=A0-1<A0`, with `(A,A)` entry `K=A0-1>0`; cases (ii),(iii): `|K_s|<=2<A0`. Hence every entry satisfies `|Delta|=|K_s|/(A0h)<1/h`, and `Delta_{2,A,A}=(A0-1)/(A0h)` (source/destination `A`), which is `<1/h`, `>=1/(2h)`, `>=1/(50h)`, and not a multiple of `1/h` (verifier [E][E2]). In Lemma Q terms `m_{2,A,A}=A0-1<L1=A0`.

*Letter gap small.* Length-`M` windows of `S` (the complement arcs of length-`L` windows, since `g0=M`) have count vector `c(Q)+sum_{j:p_j in window}delta_j`, where `p_1=A0M+49`, `p_2=A0M+51` are the `P`-block site positions and `delta_1=e_C-e_A`, `delta_2=-delta_1` (each length-`M` window meets every offset mod `M` once; the letter at a site offset is the `P` letter iff the window contains that site's `P`-block copy). Exactly `2` starts contain `p_1` but not `p_2` and `2` contain `p_2` but not `p_1` (the `M-d=94` starts containing both have deviation `0`); the mean deviation is `0` since `delta_1+delta_2=0`. Hence `W_block(S)=(4 starts)*(||delta_1||^2=2)/h=8/h` (verifier [D] brute-checks `W_block=8/h` at `a=3,4`). With order-1 equality, `gamma_Let=(196/225)(8/h)`. At `A0=31617` (the least `a>=2` with this property, verifier [E][J]) the exact squared inequality `gamma_Let^2<1/(62500L)` holds, i.e. `gamma_Let<1/(250sqrt L)` (both sides positive; squaring is exact). Numerically `gamma_Let=49/21342150`. Minimality: the squared ratio `gamma_at(a)^2*62500*aM` (with `gamma_at(a)=(196/225)(8/((a+1)M))`) is proportional to `a/(a+1)^2`, strictly decreasing for `a>=1` since `(a+1)^3<a(a+2)^2` iff `a^2+a-1>0`; hence failure at `A0-1` implies failure for every `2<=a<A0`, and verifier [J] also loops the exact integer form of the inequality over all `2<=a<A0` and confirms `A0` is least.

*Primitivity of `S` and `g`.* Any adjacent block pair in the cyclic words `S_{A0},g_{A0}` is `QQ,QP`, or `PQ` (one `P` block; `PP` never occurs cyclically), and any length-24 window lies in one block or spans one boundary, hence in one of the checked concatenations `QQ,QP,PQ`. So marker occurrences in either word are exactly at starts `0 mod 96`. The block `P` contains the marker at offset `0`, so any occurrence of `P` as a length-`M` window starts at `0 mod 96` (aligned); aligned blocks are `Q` (`A0` resp. `A0-1` times) and `P` (once). Hence `P` occurs exactly once in each of `S,g`. A nontrivial rotation fixing either word would preserve its unique `P`-occurrence start, forcing the shift to be `0`; both words are primitive. (Verifier [D] checks the unique occurrence at `a=3,4`.)

*`S in C_506`.* We show the `h` cyclic `(L-1)`-mers of `S` are distinct, by a decoder. Let `W_r` be the `(L-1)`-mer starting at `r`. (a) The first marker occurrence in `W_r` is at offset `d0=(-r) mod 96` (marker starts in `S` are exactly `0 mod 96`, no spurious occurrences), fully inside since `d0+24<=119<=L-1`; so `W_r` determines `r mod 96`. (b) Positions `=49 mod 96` in `S` carry `A` except `p_1`, which carries `C`; positions `=51 mod 96` carry `C` except `p_2=A0M+51`, which carries `A`. If `p_1 in W_r` at offset `o`, the unique `C` at phase-49 offsets gives `(r+o)=p_1` in `Z_h`, i.e. the recovery formula `r equiv p_1-o (mod h)` (the congruence form is needed since the window may wrap past the end of `S`; as an element of `Z_h` it still determines `r`); else if `p_2 in W_r` at offset `o`, the unique `A` at phase-51 offsets likewise gives `r equiv p_2-o (mod h)` (verifier [J] implements this mod-`h` form and recovers every start at `a=2,3,4`). (c) Else the complementary arc of length `M+1=97`, starting at `c=(r+L-1) mod h` (representative `0<=c<h`), contains both `p_1,p_2`. If `p_1<c<=p_2` the forward distance from `c` to `p_1` is `>=h-2>M`; if `c>p_2` it is `>=1+p_1>M` (as `p_1>=241`); so `c<=p_1` and then `p_2-c<=M`, i.e. `c in [p_2-96,p_1]`, an interval of `95` consecutive integers. On it `c=r+L-1=r-1 (mod 96)` is determined by `r mod 96` (residues are distinct mod 96 on `95` consecutive integers), hence `c` and `r=c-(L-1) mod h` are recovered from `W_r`. In all cases `r` is a function of `W_r` alone, so the `(L-1)`-mers are distinct. A standard de Bruijn-cycle argument (the same criterion as wholeread (I8), guard3 Proposition 5.1 argument) then gives a singleton own-length `L`-spectrum fibre: the `(L-1)`-mers are vertices of a directed 1-regular graph whose edges are the `L`-mers, forming the single `S`-cycle; any length-`h` word with the same `L`-mer multiset traverses the same forced cycle, hence is a rotation of `S`. So `S in C_506(L)`. `[]` (Verifier [D] brute-checks distinctness at `a=3,4`.)

**Conclusion (proved here modulo the finite inputs [B][C] and the stated de Bruijn argument).** `(S,g)` at `A0=31617` is a primitive pair with `S in C_506`, `L<h<2L`, `p(S)=p(g)`, `gamma_Let<1/(250sqrt L)`, and `|Delta_{s,a,b}|<1/h` for all `s,a,b`: i.e. **`(S,g) in R_W`, so `R_W` is nonempty and goal (a) is false.** Its largest boundary gap is `(A0-1)/(A0h)`, so by Lemma B50 it also satisfies (FEAT) via the boundary component (verifier [G] checks the pair-specific ratio at the worst exponent `u=3`).

*Remark on brute instances.* At `a=3,4` the verifier confirms order-1 equality, all `|Delta|<1/h`, distinct `(L-1)`-mers, unique `P`, and `W_block=8/h` by direct computation; gamma-small fails at those small `a` (it is exactly the `A0` choice that makes it hold). At `a=2` some `|Delta|=1/h` (entries with `|K|=2=a`), consistent with the case split requiring `|Sp|<a`.

## 5. The statistic that rejects the certified pair (proved here modulo (I-X5) and (I-Bern))

The statistic is the all-boundary-lag component of `Psi_W` (wholeread Section 2(b), restated): given candidate `g`, reads `Y_1..Y_n` of length `L`, and exponent `u>=3`, for `s=1..L-1` and letters `a,b` form `xibar_{s,a,b}=(1/n)sum_i M(a,Y_{i,0})M(b,Y_{i,L-s})` and reject `g` if any `|xibar_{s,a,b}-R_g(s;b,a)|>tau_B`, `tau_B^2=64(u+4+ceil(log2(16L)))/n`, with the `Psi_W` gate (`n<10^7L(u+ceil(log2L)+3)` rejects in `O(1)`). It uses neither `h` nor `B` (`s` ranges over read positions `1..L-1`; candidate values come from `g`). Runtime, rechecked: above the gate `n>=10^7L`, so the `O(L^2)` candidate preprocessing (all lag counts of `g`) is `O(nL)`; per read, the vector `M(·,Y_{i,0})` is computed once and `16` products per position `p=1..L-1` (`s=L-p`) are accumulated, `O(L)` per read; comparisons are `O(L)`. Below the gate the cost is `O(1)<=O(nL)` for `n>=1`. Total worst-case `O(nL)`.

*Mean (re-proved).* Given the clean window, the noises at positions `0` and `L-s` (distinct) are independent and `sum_y K(y,alpha)M(a,y)=1[alpha=a]`, so `E_S[xi_{s,a,b}]=Pr_R[S_R=a,S_{R+L-s}=b]=R_S(g0+s;b,a)` (reindex `j=R+L-s`, using `-(L-s)=g0+s (mod h)`); the candidate value is the same computation under `g`, `R_g(s;b,a)`. Gap `=Delta_{s,a,b}`.

*Variance/range (re-proved, verifier [A]).* `E[xi^2]=E_W[e_1e_2]<=(3307/3136)^2<4` with `e` the conditional second moment (`3307/3136` on a match, `59/3136` off); `xi` takes values in `{3481,-59,1}/3136` (range `<2`), and its mean lies in that interval, so the centred bound is `<2`. Hence `Var<=4`.

**Proposition R_A0 (proved here modulo (I-X5), (I-Bern)).** *For the pair `(S,g)` of Section 4.4, every `B>=h`, every `u>=3`, and `n>=2^60 N*(B,L,2^-u)`, `Pr_S[the statistic accepts g]<=2^-u`.*

*Proof.* Use the entry `s=2`, `(a,b)=(A,A)`, gap `gamma0=(A0-1)/(A0h)>0` (Section 4.4). By (I-X5) (`X5(2)` at `B>=h>L`, monotonicity), `n>=2^60 h^4u/(52500L)`. Acceptance implies `|xibar-R_S(g0+2;A,A)|>=gamma0-tau_B`; we show `tau_B<=gamma0/2`, so acceptance implies a deviation `>=gamma0/2` from the true mean, bounded by Bernstein (I-Bern) by `2exp(-n Phi)` with `Phi=(gamma0/2)^2/(8+(2/3)gamma0)` (denominator `2*4+(2/3)*2*(gamma0/2)`). Now `tau_B^2/(gamma0^2/4)=256(u+4+ceil(log2(16L)))/(n gamma0^2)<=256*52500L*T_B(u)/(2^60 h^4 gamma0^2)` with `T_B(u)=(u+4+ceil(log2(16L)))/u<=T_B(3)=11` at this `L` (`ceil(log2(16L))=26`; `1+C/u` decreasing in `u`), which is `<1` by exact Fraction arithmetic (verifier [G], `tau_ratio<1`). And `nPhi/(u+1)>=[2^60h^4Phi/(52500L)]*[u/(u+1)]>=[2^60h^4Phi/(52500L)]*(3/4)>7/10>ln2` (verifier [G]; `ln2<7/10` from [A]), so `2exp(-nPhi)<=2exp(-(u+1)ln2)=2^-u`. `[]`

General `delta` form (**conditional** on the imported exponent shift (I-shift), guard3 Corollary 3.4c conditional on `X2'(c)`): at `u=ceil(log2(1/delta))+2`, `n>=2^65 N*(B,L,delta)` implies the hypothesis above (`25*2^60<=2^65`, verifier [H]), giving rejection probability `>=1-2^-u>=1-delta/4`. No completeness claim for the statistic alone is made here (under a true rotation candidate the same Bernstein bound with gap `0` is the wholeread Section 4(b) argument, not needed for this pair).

## 6. What remains open: exactly the tiny-gap subclass (no claim beyond this section)

Define
```
R_W^{tiny} = { (S,g) in R_W : |Delta_{s,a,b}| < 1/(50h) for all s,a,b }
           = { (S,g) in R_W : |m_{s,a,b}| < L1/50 for all s,a,b }   (Lemma Q).
```
By Lemma B50, (FEAT) holds on `R_W \ R_W^{tiny}`. On `R_W^{tiny}` the following is **open**, subdivided exactly:

(i) **`R_W^{tiny} cap E_9` with all `Delta_s=0` for all `s`.** Then `s<=8` vanishing is already forced by (I-E9int); moreover `Delta_s=0` for all `s` gives `L1|C_g(s)` and `h1|C_S(g0+s)` for all `s` (coprime argument of Lemma Q), so `R_g(s) in (1/d)Z` for all `s`. In this subcase `Phi_eff=0` exactly (UM, LIN9 and boundary gaps are `0` by the Section 1 definitions restated above; `Phi_Let:=0` below the letter threshold, which holds in `R_W`), while `M(S,g)>0` by Lemma D>0; hence **(FEAT) is false at any such pair** (proved here, conditional on existence). Whether such a pair exists (primitive, in `C_506`, gamma-small) is **open** — neither constructed nor excluded here. This is the all-lag strengthening of guard4's `E*` question. Caveat: `Phi_Let=0` below threshold is a sufficient-definition artifact of (FEAT) as stated in wholeread Section 5.2; (FEAT) failure at a hypothetical such pair would not by itself prove `Psi_W` accepts there (its letter component is not analysed at that scale here).

(ii) **`R_W^{tiny} \ E_9`.** (FEAT) on (ii) would need the LIN9 inequality `Phi_LIN9,w/T_w>=kappa*M(S,g)` at some differing `w in supp_9(g)` — a `D_B`-normalised MI-9 inequality in the tiny subclass (the prompt's LIN9) — **or a sharper-than-B50 boundary estimate using the actual `D_B`** (equivalently a sharper `T_B`); neither is proved, so (ii) is **open**. (When all `Delta_s=0` in (ii) the boundary component is `0` and LIN9 is the only route; that sub-subcase is the MI residual.) The audited MI note proves true-scale MI-9 outside its residual `R_res(u)` under the stricter hypothesis `Delta_{s}=0` for `s<=8` exactly (its Theorems L/S, **imported** at that scope); that hypothesis is stronger than tiny (nonzero `|m|<L1/50` allowed here), and the normalisations differ (`C=2^40` MI at the tested coordinate vs `kappa=10^-9`, `T_w` union factor and `M=min{D_B,8750ln2 L/h^4}` here), so no direct translation is claimed. The MI note's certified-scale family is outside `R_W` entirely: for its 490-template, the generic block-attribution case `J=0` (Lemma BA(i), which uses only one `P` block) gives `D(17)=E`, `Sp_g0(17)=0` and `D(s)=Sp_g0(s)=0` for `s=1..8` (verifier [L]; brute lag-17 gap `1/h` at `a=2,3,4`), hence `K_s=aD(s)-Sp_g0(s)` gives `Delta_s=0` for `s<=8` and `Delta_{17}=1/h` for **every** block count `a`, so it does not settle (ii) in either direction.

(iii) **`R_W^{tiny} cap E_9` with some `Delta_s!=0`, `s>8`.** `s<=8` gaps are `0` by (I-E9int); a tiny nonzero gap at `s>8` gives boundary signal below what Lemma B50's crude bound (`T_B<=L`, `M<=6125L/h^4`) certifies. Whether (FEAT) holds there (via the actual `D_B`, a sharper `T_B=O(log L)` bound, or LIN9=0 so boundary only) is **open**.

Structural remark (proved here modulo (I-MI-d) at the rechecked scope): in `R_W^{tiny}cap E_9` with `L>=18` (the range of the MI note and of wholeread Theorem R) one has `Delta_{1..8}=0`, `d>=4` by the audited MI Lemma D and `d=2,3` impossibility — rechecked: that proof uses only `Delta_{1..8}=0`, order-1 equality (a consequence of summing `Delta=0`), and primitivity of `S`, not the `not E_9` clause in MI's definition of its class `R`. No stronger exclusion is proved here.

**Verdicts.** (a) **False**: `R_W` is nonempty (Section 4). The suggested mechanism "`|Delta|<1/h` forces `Delta=0` because gaps are multiples of `1/h`" is false in general (Lemma Q; exact counterexample value in Section 4.4); the `(1/h)Z` guarantee of Lemma 4.3 holds under `E_9` for `s<=8` (outside that scope it can fail; individual gaps may still lie in `(1/h)Z`). (b) **Partly proved**: (FEAT) on all of `R_W` with `max|Delta|>=1/(50h)`; open on `R_W^{tiny}` as subdivided above. (c) **Met for the certified pair**: Section 5's all-boundary-lag statistic (no `h`, no `B`, `O(nL)`) rejects it at `n>=2^60N*`. **`(GUARD)` for `L<h<2L` remains OPEN**; no tag upgrade, no strong-form claim, no lower bound.

## 7. Failed approaches (recorded)

- *Integrality forcing `Delta=0` in `R_W`.* False: denominators are `h` and `L`; the exact quantum is `1/(L1h)` (Lemma Q). The certified pair has `Delta_{2,A,A}=(A0-1)/(A0h)`, nonzero with `|m|=A0-1<L1`. The `(1/h)Z` guarantee of Lemma 4.3 holds under `E_9` for `s<=8` (guard4 Lemma 4.3; outside that scope it can fail, while individual gaps may still lie in `(1/h)Z`).
- *Emptiness via the letter gap.* `W_block>=1/h` (I-W) excludes only `L<=11856` (Section 2); at `A0` the letter gap `Theta(1/L)` is below threshold with `W_block=8/h` (the bound is tight up to the constant `8` on this family).
- *Boundary (FEAT) at the minimal tiny gap by the crude bound alone.* Lemma B50's ratio is `>(gamma h)^2/214375`; for `gamma h=|m|/L1` with `|m|` bounded this is `O(1/L1^2)`, below `kappa` — but this shows only that the crude sufficient bound (`T_B<=L`, `M<=6125L/h^4`) is insufficient in `R_W^{tiny}`, not that (FEAT) fails there (actual `D_B` may be smaller than `6125L/h^4`, and `T_B=O(log L)` is sharper than `T_B<=L`).
- *Importing MI true-scale results into (FEAT) on `R_W^{tiny}\E_9`.* Blocked by hypothesis mismatch (`Delta_{<=8}=0` exact vs tiny nonzero) and normalisation mismatch (`2^40` MI vs `kappa/T_w/M`); see Section 6(ii). The certified-scale MI failure family does not help: it is outside `R_W`.
- *One-site swaps.* A swap of two sites in a block template (hierarchy/estar/MI families) has a separating lag with gap exactly `1/h` in the sparse templates, hence lies outside `R_W`; the present template escapes that only because at the site-distance lag `r=2` the finite input satisfies `Sp_g0(2)=D(2)` exactly, turning the would-be gap `1/h` into `(A0-1)/(A0h)`. Whether the analogous finite input can be made to vanish (`Sp_g0=D=0` at every lag, for an all-zero-gap pair) is the open subcase 6(i); with two changed sites `D(d)!=0` is forced at their distance (the per-offset expression in Lemma BA(i) is a sum of basis matrices that cannot cancel for a single site pair), so an all-zero example would need a different defect structure with cancellations across several site pairs — not constructed here.

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_rw.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] `KM=I`, `lambda^2`, `E[M^2]` values, lag-product range, `69/100<ln2<7/10` by the atanh series with geometric tail; [B] template counts, exact diff sites, marker occurrences in `QQ/QP/PQ`; [C] attribution inputs `D(r)`, `Sp_int/Sp_edge/Sp_g0` bounds and `D(2)=Sp_g0(2)=E`; [C2] attribution formulas vs brute-force `K` at `a=3,4` (every lag); [D] brute instances `a=3,4`: order-1 equality, all `|Delta|<1/h`, distinct `(L-1)`-mers, unique `P` in `S` and `g`, `W_block=8/h`; [E] `A0=31617` parameters, gamma inequality exact at `A0` and failing at `A0-1` (failure for every `2<=a<A0` is looped in [J]), all-case `|K|<A0`, `gcd=96`; [E2] `Delta_{2,A,A}=(A0-1)/(A0h)` quantization values; [F] Lemma B50 ratio `1/535937500>10^-9` and the `11856` integer window; [G] pair rejection constants (`tau` ratio `<1`, exponent const `>7/10`, (FEAT) ratio `>1` at worst `u=3`, exact Fractions with `ceil(log2(16L))=26`); [H] `25*2^60<=2^65` bookkeeping; [I] audit repairs R1a/R1b (length-9 marginal over the other seven positions at `s=1..8` including `s=8`, the non-`E_9` `a=3` pair with `3792/4592` zero gaps, `Delta_{2,A,A}=(a-1)/(a h)` at `a=3,4` not in `(1/h)Z`, the `L1=1` case); [J] audit repairs R4a/R4b (Section 4.4 decoder in mod-`h` form recovering every start at `a=2,3,4`, gamma minimality by exact loop over all `2<=a<A0` with `a/(a+1)^2` monotonicity); [K] audit repairs R3/R6a (`R_W` implies `L>11856>=18`, the trivial `M=0` clause, `Phi_Let:=0` below threshold and `Phi_UM=Phi_LIN9=0` at zero gap); [L] audit repair R6c (MI 490-template `D(s)=Sp_g0(s)=0` for `s<=8`, `D(17)=E`, `Sp_g0(17)=0`, hence `Delta_{17}=1/h` for every `a` by block case `J=0`, brute `a=2,3,4`).

Recorded output 2026-12-12:

```
[ok] [A] KM=I, lambda^2=196/225, E[M^2]={3307,59}/3136, lag range<2, 69/100<ln2<7/10 by atanh(1/3) series with geometric tail (exact)
[ok] [B] template: M=96, sites 49/51 swapped A<->C, counts equal (53 C), diffs exactly {49,51}, marker Q[0:24] occurs in QQ/QP/PQ exactly at 0,96 (exact)
[ok] [C] attribution inputs: D(r)=0 for 1<=r<96, r!=2; D(2)=Sp_g0(2)=[[1,-1],[-1,1]] on (A,C); max|Sp_int|=max|Sp_edge|=max|Sp_g0|=2 (exact)
[ok] [C2] block-attribution formulas == brute-force K for every lag at a=3,4 (exact)
    NUMERIC-INT a=3: L=288 h=384 order1 equal, all |Delta|<1/h, distinct (L-1)-mers 384/384, P once in S and g, W_block=8/384 (exact)
    NUMERIC-INT a=4: L=384 h=480 order1 equal, all |Delta|<1/h, distinct (L-1)-mers 480/480, P once in S and g, W_block=8/480 (exact)
[ok] [D] brute instances a=3,4 (exact; gamma-small is [E] at A0 only)
    NUMERIC-INT A0=31617 L=3035232 h=3035328 gamma=49/21342150 (minimal a for gamma-small, exact); max|K| over cases = A0-1 (exact)
[ok] [E] at A0: gamma_Let<1/(250 sqrt L) (squared exact), all |K|<A0 hence all |Delta|<1/h, gcd(L,h)=96 (exact)
[ok] [E2] Delta_{2,A,A}=(A0-1)/(A0 h): <1/h, >=1/(2h), not a multiple of 1/h, is the multiple A0-1 of 1/(L1 h) (exact)
[ok] [F] gap>=1/(50h) => Phi_BND/T_B >= kappa*M (ratio>=1/535937500>1e-9); 225^2*11856<=24500^2<225^2*11857 (exact)
    NUMERIC-INT ceil_log2(16L)=26 T_B(3)=11 tau_ratio<1, exponent const>7/10, FEAT ratio>1 (exact Fractions)
[ok] [G] boundary statistic: tau_B<=gap/2 and n*Phi_BND>=(u+1)ln2 at n>=2^60*h^4*u/(52500L); FEAT holds at the pair (exact)
[ok] [H] 25*2^60<=2^65; A0>max|Sp|; L0>11856 (exact)
[ok] [I] R1a/R1b: marginal over the other seven positions of a length-9 window holds at s=1..8 incl. s=8 (old '7-s' count is -1); a=3 pair is not E_9 yet 3792/4592 gaps are 0; Delta_2AA=(a-1)/(a h) at a=3,4 not in (1/h)Z; L1=1 gives (1/h)Z by Lemma Q (exact)
    NUMERIC-INT decoder a=2: recovers all 288 starts, cases {'b1': 191, 'b2': 2, 'c': 95} (exact, mod-h case (b))
    NUMERIC-INT decoder a=3: recovers all 384 starts, cases {'b1': 287, 'b2': 2, 'c': 95} (exact, mod-h case (b))
    NUMERIC-INT decoder a=4: recovers all 480 starts, cases {'b1': 383, 'b2': 2, 'c': 95} (exact, mod-h case (b))
[ok] [J] R4a/R4b: Section 4.4 decoder in mod-h form recovers every start at a=2,3,4 (cases b1/b2/c all occur); gamma minimality at A0 by exact loop over all 2<=a<A0 and a/(a+1)^2 monotonicity (exact)
[ok] [K] R3/R6a: R_W pairs have L>11856>=18 (B50 corollary scope); M=0 clause is >=0=kappa*0; Phi_Let:=0 below threshold (0 at A0), Phi_UM=Phi_LIN9=0 at zero gap (exact)
[ok] [L] R6c: MI template D(s)=Sp_g0(s)=0 (s=1..8), D(17)=E, Sp_g0(17)=0, hence by block case J=0 Delta_s=0 (s<=8) and Delta_17=1/h for every a (brute CC entry a=2,3,4; exact)
OK: all R_W residual checks passed
```

The computations are evidence for the finite instances and template inputs; the all-`a` statements (attribution Lemma BA, decoder, `W_block`, quantization, Lemma B50) are the proofs in Sections 1–6, with the finite inputs they consume checked in [B][C].

## 9. Limitations

- Modulo the named audited inputs (I-X5), (I-Bern), (I-W) (Section 2 only), (I-E9int), (I-shift) (general-delta form only, Section 5), (I-MI-d) (remark in Section 6 only), the distinct-`(L-1)`-mer criterion (I8) (guard3 Proposition 5.1 / wholeread (I8), audited at the used scope, for the `S in C_506` step in Section 4.4 — the one-sentence de Bruijn sketch there is the argument and is listed here as an audited import), and the guard2 `D_B>0 iff` scope used in Lemma D>0. The unaudited wholeread Theorem R is not imported; only its definitions (restated) and its boundary statistic are used, with the boundary constants rechecked in [A][F][G].
- The certified pair is parametric in the block count `a` with the explicit value `A0=31617`; its properties for that `a` are proved from the finite template inputs [B][C] via Lemma BA and the decoder, not by exhibiting a 3M-letter word. Brute-force instances for the 96-template are at `a=3,4` in [D] (the Section 4.4 decoder is also run at `a=2,3,4` in [J]); the MI-template lag-17 check in [L] is brute at `a=2,3,4`.
- (FEAT) on `R_W^{tiny}` is open in the three subcases of Section 6; (FEAT) failure in subcase 6(i) is proved conditional on existence, and existence there is open. `(GUARD)` for `L<h<2L` (weak or strong) is not proved; no completeness claim for `Psi_W` as a whole is made in this note.

## Ledger

- **Question.** Decide the residual class `R_W` of the whole-read length guard (#506 milestone 2, exactly `eps=1/20`): prove it empty (e.g. via boundary-gap integrality), or prove (FEAT) on all of `R_W`, or give a certified pair in `R_W` with an `O(nL)` statistic (no `h`, no `B`) rejecting it / prove the strongest exact partial statement. Base `origin/research/506-s49-wholeread-20261212` at `3cac2f5c`; re-check anything used from the unaudited note.
- **Result.** **(a) false, (b) partly proved, (c) met for the constructed pair; `(GUARD)` OPEN.** Exact quantization `Delta=m/(L1h)`, `|Delta|<1/h iff |m|<L1` (not forced to `0`; the `(1/h)Z` guarantee of Lemma 4.3 holds under `E_9` for `s<=8` — outside that scope it can fail, individual gaps may still lie in `(1/h)Z`). `R_W` empty for `L<=11856` (modulo imported `W_block>=1/h`). (FEAT) proved whenever `max|Delta|>=1/(50h)` (improving wholeread's `1/h` threshold). Certified pair `(S_{31617},g_{31617})` from the explicit `M=96` template (sites 49/51 swapped, marker `Q[0:24]`) lies in `R_W` (all conditions proved exactly, template inputs finite-verified) but has lag-2 gap `(A0-1)/(A0h)`, hence satisfies (FEAT) and is rejected by the all-boundary-lag statistic at `n>=2^60N*` (constant `2^65` general-delta conditional on the imported shift). Remaining open: (FEAT) on `R_W^{tiny}` (all gaps `<1/(50h)`), subdivided into all-zero-`Delta` `E_9` (where (FEAT) would be false if a pair exists; existence open), tiny `\E_9` (LIN9 or a sharper-than-B50 boundary estimate via the actual `D_B` open), and tiny `E_9` with `s>8` nonzero gaps.
- **Epistemic class.** New proved quantization lemma, emptiness range, and (FEAT) threshold extension; a new certified parametric pair with proved membership (finite template inputs exact-checked, all-`a` arguments in text) and a proved rejection at the pair modulo named audited imports. Conditional and open parts labelled in every statement. Independently audited at `5ab9a0df` (overall PASS, textual repairs R1a-R6c applied here, no claim refuted); no Lean, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps=1/20`; imports (I-X5), (I-Bern), (I-W), (I-E9int), (I-shift), (I-MI-d), (I8) distinct-`(L-1)`-mer criterion and the guard2 `D_B` scope at their audited stated scopes (Section 9). Wholeread definitions restated and boundary constants rechecked; its Theorem R not imported.
- **Evidence.** Proofs in Sections 1–6; `verify_506_full_read_bl_rw.py` recorded in Section 8 ([A] channel/ln2; [B] template/marker; [C][C2] attribution inputs and formulas vs brute force; [D] brute `a=3,4` instances incl. distinct mers and `W_block=8/h`; [E][E2] `A0` gamma/K/quantization; [F] `1/(50h)` ratio and `11856` window; [G] rejection constants; [H] bookkeeping; [I] R1a/R1b marginal and non-`E_9` zero gaps; [J] mod-`h` decoder and gamma all-`a` loop; [K] R3 scope/`M=0`/`Phi` zero values; [L] MI lag-17 datum). Independent audit at `5ab9a0df`: overall PASS with textual repairs R1a-R6c, applied here.
- **Failed approaches.** Boundary integrality forcing zero in `R_W` (false quantum `1/(L1h)`); letter-gap emptiness beyond `L<=11856` (`W_block=8/h` on the certified family); crude boundary (FEAT) bound in the tiny subcase (insufficient, not a disproof); direct MI-to-(FEAT) translation (hypothesis/normalisation mismatch; MI family outside `R_W`); two-site swap templates of hierarchy/estar/MI type (separating gap exactly `1/h` in those sparse templates — the present template works only because `Sp_g0(2)=D(2)` finite-checked); all-zero-gap `E_9` exclusion beyond `d>=4`.
- **Recommended next packet.** (i) The separate audit of wholeread Theorem R (not relied on here; the audit of this note at `5ab9a0df` is complete and its repairs R1a-R6c are applied here). (ii) Decide `R_W^{tiny}` subcase 6(i): construct an all-lag zero-gap `E_9` pair with gamma-small (paired-defect cancellations at every lag, beyond the `s<=8` estar pattern) or prove it forces non-primitivity/outside `C_506` (here (FEAT) would be false if a pair exists, by the Section 1 definition of `Phi_Let`). (iii) Decide 6(ii)/(iii): prove the D_B-normalised LIN9 inequality `Phi_LIN9,w/T_w>=10^-9*M` for some differing `w` under the tiny hypothesis `|m|<L1/50` (approximate divisibility replacing MI's exact `Delta_{<=8}=0`), **or a sharper-than-B50 boundary estimate via the actual `D_B` and `T_B=O(log L)`**; or construct a tiny pair violating it with a proved `D_B` lower bound. (iv) Sharpen Lemma B50 with `T_B=O(log L)` to shrink the tiny threshold, and check whether `Psi_W`'s letter component at `C_W=2^60` closes subcase 6(i) despite `Phi_Let=0` by definition.
- **Branch and commit.** Branch `research/506-s50-rwfix-20261212`, based on `origin/research/506-s49-rw-20261212` at `cabfd1b8`; verifier repairs commit `428e8527`, note commit recorded in the push (see git log on the branch). Independently audited at `5ab9a0df`, repairs R1a-R6c applied here. Not merged; no GitHub post.
