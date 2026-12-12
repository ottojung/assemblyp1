# Subcase (i) of `R_W^{tiny}`: all-zero boundary gaps force same-lag equality and `g0`-periodic autocorrelation; the consecutive case `h1=L1+1` (`e=1`) is impossible for primitive `g`, the remaining `e>1` case is open with exact necessary conditions (#506 milestone 2)

Status: **research note. Result: subcase (i) is proved empty when `e:=h1-L1=1` (Theorem E1, Section 3; this includes every block-template family `Q^aP` used in the earlier notes, whose parameters are consecutive), and is OPEN when `e>1`, where two exact necessary conditions are proved (same-lag equality Lemma SL and autocorrelation period `g0` Corollary PER, and the total-sum equations Lemma TS) and finite exhaustive searches at listed small parameters find no primitive survivor (verifier [C][D], finite evidence only). Conditional on existence of any all-zero pair, (FEAT) is false for `Psi_W` (Section 4, proved modulo the named imports there); no such pair is constructed here. Subcase (iii) is proved (FEAT) via the boundary component only under an explicit sufficient inequality on `(d,L1,L)` (Section 5, proved modulo the named imports there) and is otherwise open; subcase (ii) remains open (Section 6). `(GUARD)` for `L<h<2L` stays **OPEN**. No Lean, no milestone claim, no general lower bound.** Exactly `eps=1/20`; no other noise rate is considered. Session 50, 2026-12-12, branch `research/506-s50-rwtiny-20261212`, based on `origin/research/506-s49-rw-20261212` at `cabfd1b8`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps=1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A<=C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output).

Sources read and used, at their stated scopes:
[full-read-bl-rw-506.md](full-read-bl-rw-506.md) on `origin/research/506-s49-rw-20261212` at `cabfd1b8` (definitions of `R_W`, `R_W^{tiny}`, `Delta`, `Psi_W` components, `M(S,g)`, `kappa=10^-9`, (FEAT); Lemma Q quantization `Delta=m/(L1h)`; Lemma B50; Section 6 subdivision (i)-(iii) — restated and rechecked below, nothing imported beyond the labelled items);
[full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) (definitions of `Phi_Let` (zero below the letter threshold), `Phi_UM`, `Phi_LIN9`, `Phi_BND`, `T_B`, `M(S,g)=min{D_B,8750(ln2)L/h^4}`);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) audited Lemma 4.3 (`E_9` integrality for `s<=8`, labelled (I-E9int) below) and Lemma 4.1 (`W_block>=1/h`, labelled (I-W) where used);
[full-read-bl-mi-506.md](full-read-bl-mi-506.md) audited Lemma D and `d=2,3` impossibility (labelled (I-MI-d) below; used only where `Delta_{1..8}=0` exactly is available, as rechecked in the rw note Section 6).

Companion finite verifier:
[`verify_506_full_read_bl_rw_tiny.py`](verify_506_full_read_bl_rw_tiny.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 8.

Labels: **proved** (argument here, modulo named (I-*) audited inputs at their stated scope), **verified finite** (exact bounded computation; evidence for listed parameters only), **conditional** (hypothesis in the same sentence), **open**.

## 0. Result in one paragraph

Subcase (i) is the class of pairs `(S,g)` in `E_9` (order-1 and order-9 frequencies equal) with `S in C_506(L)`, `S,g` primitive, `L<h<2L`, letter gap small (so in `R_W`), and `Delta_{s,a,b}=0` for every `s=1..L-1` and letters `a,b`. Write `d=gcd(L,h)`, `L=dL1`, `h=dh1`, `e=h1-L1>=1`, `g0=h-L=de`. Lemma SL (proved here) shows all-zero is equivalent to same-lag equality `R_S(t)=R_g(t)` for `t=1..L-1`; Corollary PER shows both autocorrelation sequences are then `g0`-periodic on nonzero lags. Lemma TS (proved here) gives the total-sum equations `sum_{r=1}^{g0}K_r=e kk^T` and `sum_{r=1}^{d beta-1}K_r=beta kk^T-diag(k)` (`beta>=1`) resp. `sum_{r=1}^{de-1}K_r=e kk^T-diag(k)` (`beta=0`), where `K_r` are the scaled lag-count matrices and `L1=alpha e+beta`. When `e=1` (equivalently `beta=0`, since `gcd(L1,e)=1`), Lemma TS gives `K_d=diag(k)`, i.e. `g_{i+d}=g_i` for all `i`; with `L1>=2` this makes `g` (and `S`) a proper repetition, contradicting primitivity (Theorem E1, **proved**). Hence **no subcase-(i) pair with `h1=L1+1` exists** — in particular no all-zero pair of the block-template form `S=Q^aP, g=Q^{a-1}P` with `P!=Q` (those parameters are consecutive). When `e>1`, Lemma TS forces only a sum of `d(e-beta)+1` matrices to equal `(e-beta)kk^T+diag(k)`, not a single diagonal matrix; whether a primitive all-zero `E_9` pair with `e>1`, `S in C_506` and small letter gap exists is **open**. Finite exhaustive searches (verifier [C][D]) find no primitive word satisfying even the `g`-alone necessary conditions (divisibility by `L1` at all lags plus period `g0`) at the listed small parameters; this is finite evidence only, not an all-parameter proof. If an `e>1` all-zero pair did exist, (FEAT) would be false for `Psi_W` at that pair (Section 4, **conditional on existence**, modulo imports there), and a guard would have to detect the residual second-moment signal below the letter threshold by a component outside `Psi_W`.

## 1. Definitions restated

Throughout `eps=1/20`. For a word `X` of length `N` and lag `t`, `R_X(t;a,b)=#{i:X_i=a,X_{i+t}=b}/N` (indices mod `N`), `C_X(t;a,b)=N*R_X(t;a,b)`, `p_a(X)=R_X(0;a,a)`, `c_a(X)` the count of `a`. Write `A_X(t)` for the `4x4` matrix `R_X(t;.;.)`. Basic symmetry, used repeatedly:
```
A_X(N-t) = A_X(t)^T   (0<=t<N),   A_X(0)=diag(p(X)).
```
(Lemma D>0 and the `Phi` definitions are restated in Section 4 from the rw/wholeread notes.) `Delta_{s,a,b}(S,g)=R_S(g0+s;b,a)-R_g(s;b,a)`, `1<=s<=L-1`, `g0=h-L`. Renaming `(a,b)` shows `Delta=0` for all `a,b` at a given `s` iff the matrices satisfy `A_S(g0+s)=A_g(s)`. Order-1 equality `p(S)=p(g)` (part of `E_9` and of `R_W`) is as in rw Lemma Q: `p_a=k_a/d`, `c_a(g)=L1k_a`, `c_a(S)=h1k_a` for integers `k_a>=0` summing to `d`. Also `gcd(L1,h1)=1`, `L1>=2` (no integer `h1` with `L1<h1<2L1` exists for `L1=1`), and `e=h1-L1<L1` (from `h<2L`).

**Special case `E_9`, `s<=8` (imported (I-E9int)).** On `E_9`, `R_g(s)=R_S(s)` for `s<=8` (marginal of order-9 frequencies), so `Delta_{s,a,b}=R_S(g0+s;b,a)-R_S(s;b,a) in (1/h)Z` for `s<=8`; with `|Delta|<1/h` this forces `Delta=0` for `s<=8`. (Guard4 Lemma 4.3, audited; restated in rw Section 1.)

## 2. Same-lag equivalence and period `g0` (proved here)

**Lemma SL.** *Assume order-1 equality. The following are equivalent:*
```
(i)  A_S(g0+s)=A_g(s) for all s=1..L-1   (all-zero Delta);
(ii) A_S(t)=A_g(t) for all t=1..L-1      (same-lag equality).
```

*Proof.* (i)=>(ii): fix `t` in `1..L-1`. Then `A_S(t)^T=A_S(h-t)` and `h-t=g0+(L-t)` with `1<=L-t<=L-1`, so by (i) at `s=L-t`, `A_S(h-t)=A_g(L-t)`. Transposing, `A_S(t)=A_g(L-t)^T=A_g(t)` (last equality is the symmetry for `g`, since `A_g(L-t)=A_g(t)^T`). (ii)=>(i): fix `s` in `1..L-1`. `A_S(g0+s)^T=A_S(h-g0-s)=A_S(L-s)=A_g(L-s)` by symmetry and (ii) at `L-s` (in `1..L-1`); transposing again gives `A_S(g0+s)=A_g(L-s)^T=A_g(s)`. `[]`

**Corollary PER.** *Under (i) (equivalently (ii)), for `1<=t<=L-g0-1`, `A_g(t+g0)=A_g(t)`. Consequently, with `B_r=A_g(r)` for `1<=r<=g0` and `rho(t)=((t-1) mod g0)+1`, `A_g(t)=B_{rho(t)}` for `1<=t<=L-1` and `A_S(t)=B_{rho(t)}` for `1<=t<=h-1`.*

*Proof.* For `1<=u<=L-g0-1`, `A_g(g0+u)=A_S(g0+u)` by (ii) (since `g0+u<L`) and `A_S(g0+u)=A_g(u)` by (i) at `s=u`. Iterating the reduction `t -> t-g0` while `t>g0` gives `A_g(t)=B_{rho(t)}`. For `S`: if `t<L`, `A_S(t)=A_g(t)=B_{rho(t)}`; if `t>=L`, `A_S(t)=A_g(t-g0)` by (i) at `s=t-g0` (which lies in `[L-g0,L-1]`) and `rho(t-g0)=rho(t)`. `[]` (Verifier [B] checks both conclusions on periodic instances.)

**Divisibility.** For `1<=t<=L-1`, `C_g(t)/L=C_S(t)/h`, i.e. `L1*C_S(t)=h1*C_g(t)`; coprimality gives an integer matrix `K_t>=0` with `C_g(t)=L1K_t`, `C_S(t)=h1K_t`, row and column sums `k_a` (summing over either index gives the letter counts `L1k_a` resp. `h1k_a`). Put `K_0=diag(k)`. By Corollary PER, `K_t=K_{rho(t)}` for `t>=1` (with `K_r` for `1<=r<=g0` the lag-`r` matrices), and the same holds for `S` at all lags `1<=t<=h-1` with the `h1` scaling. (The divisibility for lags `t>=L` in `S` follows by the transpose symmetry from lags `<L`, consistently with Corollary PER.)

## 3. Total sums and the consecutive case `e=1` (proved here)

**Lemma TS.** *In the notation above, let `L-1=Q_L g0+R_L`, `h-1=Q_S g0+R_S` with `0<=R_L,R_S<g0`. Then `Q_S=Q_L+1`, `R_S=R_L`, and*
```
sum_{r=1}^{g0} K_r = e kk^T,                                            (S1)
diag(k) + Q_L * sum_{r=1}^{g0} K_r + sum_{r=1}^{R_L} K_r = L1 kk^T.     (Gsum)
```
*Writing `L1=alpha e+beta`, `0<=beta<e`: if `beta>=1` then `Q_L=alpha`, `R_L=d beta-1` and (Gsum) becomes `sum_{r=1}^{d beta-1}K_r=beta kk^T-diag(k)`; if `beta=0` then `Q_L=alpha-1`, `R_L=de-1` and (Gsum) becomes `sum_{r=1}^{de-1}K_r=e kk^T-diag(k)`.*

*Proof.* For any word `X` of length `N`, `sum_{t=0}^{N-1}C_X(t;a,b)=c_a(X)c_b(X)` (for each `i` with `X_i=a`, as `t` runs over `Z_N`, `i+t` runs over all positions, contributing `c_b(X)`). Hence `sum_t A_X(t)=N p(X)p(X)^T`. For `g` this is `sum_{t=0}^{L-1}K_t/d = Lpp^T`, i.e. `sum_t K_t=L1kk^T` (using `p=k/d`); for `S`, `sum_t K_t^S=h1kk^T`. Grouping `t>=1` by `rho(t)`: `t=qg0+r` (`q>=0`, `1<=r<=g0`) with `t<=L-1=Q_Lg0+R_L` gives `q<Q_L` for all `r` plus `q=Q_L`, `r<=R_L` for the partial block, whence (Gsum) after adding `K_0=diag(k)`. The same grouping for `S` gives the analogue with `(Q_S,R_S)`. Since `h-1=(L-1)+g0`, division by `g0` increments the quotient by `1` and keeps the remainder: `Q_S=Q_L+1`, `R_S=R_L`. Subtracting the two grouped sums (the `diag(k)` and partial-block terms cancel) gives (S1) with coefficient `h1-L1=e`. The `alpha,beta` form is the division `L-1=dL1-1` by `g0=de`: if `beta>=1`, `L-1=de*alpha+(d beta-1)` with `0<=d beta-1<de`; if `beta=0`, `L-1=de*alpha-1=de(alpha-1)+(de-1)` (here `alpha>=1` since `e<L1` and `L1=alpha e`, so `alpha>=2` unless `e=L1`, excluded). Substituting `Q_L` in (Gsum) and using (S1) gives the two displayed partial-sum equations (the coefficient `L1-Q_Le` equals `beta` resp. `e`). `[]` (Verifier [A] checks the parameter identities on a sample range; the proof above is for all parameters.)

Note `gcd(L1,e)=gcd(L1,h1)=1`, so `beta=0` (i.e. `e|L1`) iff `e=1`. **Proved.**

**Theorem E1 (consecutive case empty; proved here).** *There is no all-zero pair `(S,g)` with `e=h1-L1=1`, order-1 equality, and `g` primitive (or `S` primitive). In particular there is no subcase-(i) pair with `h1=L1+1`: every all-zero such pair has `g_{i+d}=g_i` for all `i` and `S_{i+d}=S_i` for all `i`, hence is a proper repetition since `L1>=2` and `h1=L1+1>=3`.*

*Proof.* If `e=1` then `beta=0`, `g0=d`, `R_L=d-1`. Lemma TS gives `sum_{r=1}^{d-1}K_r=kk^T-diag(k)` (since `e=1`) and `sum_{r=1}^{d}K_r=kk^T` by (S1). Subtracting, `K_d=diag(k)`. Hence `C_g(d;a,b)=L1K_d(a,b)=0` for `a!=b`: no position `i` has `g_i!=g_{i+d}`, i.e. `g_{i+d}=g_i` for all `i` (indices mod `L`). Invariance under shift by `d` in `Z_L` with `0<d<L` (as `L1>=2`) means `g` is composed of repetitions of its length-`d` block (`L1` times), so `g` is not primitive. The same argument with `C_S(d;a,b)=h1K_d(a,b)` gives `S` period `d`, non-primitive since `h1>=3`. `[]`

**Corollary (block templates).** *No pair `S=Q^aP`, `g=Q^{a-1}P` (`a>=2`, block length `M`, `P!=Q`) has all-zero `Delta`. Indeed those parameters are `d=M`, `L1=a`, `h1=a+1`, so `e=1` and Theorem E1 applies to any such pair, regardless of `Q,P`.* **Proved** (as a special case of Theorem E1; this strengthens the two-site remark in rw Section 7, which was for the specific sparse templates there).

**Remaining case `e>1` (open).** Then `beta in [1,e-1]` with `gcd(beta,e)=1`, and Lemma TS gives (S1) and `sum_{r=1}^{d beta-1}K_r=beta kk^T-diag(k)`. Subtracting from (S1) yields only
```
sum_{r=d beta}^{de} K_r = (e-beta) kk^T + diag(k),
```
a sum of `d(e-beta)+1>=2` matrices (since `e-beta>=1` and `d>=1`; in fact `d>=4` under (I-MI-d) where applicable, Section 5), not a single matrix. The deduction `K_d=diag(k)` above used `R_L=g0-1`, i.e. `beta=0`. No argument here forces any single `K_r` (`r>=1`) to be diagonal when `e>1`, and no example is constructed. Whether a primitive all-zero `E_9` pair with `e>1`, `S in C_506(L)` and `gamma_Let<1/(250 sqrt L)` exists is **open**.

*Finite evidence (verified finite, listed parameters only).* Verifier [C] exhaustively enumerates binary words `g` at `(L1,h1,d,k1) in {(3,5,5,2),(3,5,5,3),(3,5,7,3),(3,5,7,4),(4,7,5,2),(5,7,4,2),(5,8,4,2),(5,9,4,2),(2,3,7,3)}` satisfying the `g`-alone necessary conditions from Corollary PER and divisibility (all lag counts divisible by `L1`, and `K_{t+g0}=K_t` for `1<=t<=L-g0-1`): in each case the survivor count equals the number `C(d,k1)` of period-`d` words (every period-`d` word satisfies both conditions, its lag counts being `L1` times those of its length-`d` block, and `g0` is a multiple of `d`), none primitive, hence the survivors are exactly those period-`d` words. Verifier [D] does the same for alphabet-4 counts `(3,3,3,3)` and alphabet-3 counts `(6,3,3,0)` at `(3,5,4)`: survivors `24` resp. `12`, all period `4`, none primitive. These are exact finite checks at those parameters only; they do not prove the `e>1` case in general. Verifier [C2] records that without the period condition primitive divisibility-only words do exist at `(2,3,7)` (`119` survivors, `84` primitive for `k1=3`): divisibility alone does not force a period, so the period condition (which uses the coupling to `S`) is essential.

## 4. If an all-zero pair existed, (FEAT) would be false (conditional on existence)

Restated from rw/wholeread Sections 1 and 5.2: `M(S,g)=min{D_B(q_S,q_g),8750(ln2)L/h^4}`, `kappa=10^-9`, and `Phi_eff=max{Phi_Let, max_a Phi_UM,a, max_w Phi_LIN9,w/T_w, max_{s,a,b}Phi_BND,sab/T_B}` with `Phi_Let=0` when `gamma_Let<1/(250 sqrt L)`, `Phi_UM,a` driven by the order-1 gap `gamma_a`, `Phi_LIN9,w` by the order-9 gap `gamma_w`, and `Phi_BND,sab` by `Delta_{s,a,b}`. Also (rw Lemma D>0, restated): if `g` is primitive and `L<h<2L` then `D_B(q_S,q_g)>0` for every `S` (the `L` rotations of `g` are distinct, so `p_g` is `1/L` on its support, whereas `p_S=p_g` would require the non-integer multiplicity `h/L`), hence `M(S,g)>0`.

**Conditional statement (proved here modulo the restated definitions and rw Lemma D>0).** *If `(S,g)` is in `R_W cap E_9` with `Delta_{s,a,b}=0` for all `s,a,b`, then `Phi_eff(S,g;u)=0<kappa*M(S,g)`; i.e. (FEAT) is false for `Psi_W` at that pair, for every `u>=3`.* Indeed UM gaps vanish by order-1 equality, LIN9 gaps vanish by `E_9`, boundary gaps vanish by assumption, and `Phi_Let=0` by its defining threshold since `(S,g) in R_W` has `gamma_Let<1/(250 sqrt L)`; while `M(S,g)>0` by Lemma D>0. `[]`

Plainly: **no** such pair with `e=1` exists (Theorem E1), so this conditional failure is vacuous in the consecutive case. For `e>1` existence is open (Section 3), so no unconditional failure of (FEAT) is claimed. If an `e>1` example existed, any guard must then detect a signal outside all `Psi_W` components: the only remaining population signal in `R_W` is the letter second moment `gamma_Let=lambda^2 W_block(S)` (order-1 equal), which by (I-W) (guard4 Lemma 4.1, `W_block>=1/h`) lies in `[98/(225L), 1/(250 sqrt L))` for `h<2L` — i.e. a `Theta(1/L)`-scale second-moment deviation — together with higher-order / count-variance statistics (e.g. `9`-mer count variances) not in `Psi_W`. Whether any worst-case `O(nL)` statistic detects that signal at `n>=C N*(B,L,delta)` uniformly is not proved here (and (FEAT) failure alone would not prove `Psi_W` accepts, since its letter component is defined with the sufficient threshold above; cf. the caveat in rw Section 6(i)).

## 5. Subcase (iii): tiny `E_9` pairs with gaps only at `s>8` (partial)

Let `(S,g) in R_W^{tiny} cap E_9` with some `Delta_{s,a,b}!=0` for `s>8` (and `|Delta|<1/(50h)` throughout, by tininess). By (I-E9int), `Delta_s=0` for `s<=8`. By the audited MI Lemma D argument (labelled (I-MI-d): its proof uses only `Delta_{1..8}=0`, order-1 equality, and primitivity of `S`, as rechecked in rw Section 6), `d>=4` in this situation and `d=2,3` are impossible. **Proved modulo (I-E9int), (I-MI-d).**

*Boundary sufficient condition (proved here modulo (I-ln2)).* Let `(I-ln2)` be the exact bracket `ln2<7/10` (atanh(1/3) series with geometric tail, verified finite in rw verifier [A]). For `gamma=|Delta_{s,a,b}|<=1`, `Phi_BND=gamma^2/(32+(8/3)gamma)>=gamma^2/35`. For `u>=3`, `T_B=(u+4+ceil(log2(16L)))/u<=T_B^{max}(L):=(7+ceil(log2(16L)))/3`. Also `M(S,g)<=6125L/h^4` by (I-ln2). Hence
```
(Phi_BND/T_B)/M >= gamma^2 h^4/(214375 * T_B^{max}(L) * L).
```
By rw Lemma Q quantization, a nonzero gap satisfies `gamma>=1/(L1h)`. Using `h>L` gives the clean sufficient bound
```
(Phi_BND/T_B)/M > d/(214375 * T_B^{max}(L) * L1).
```
Consequently (FEAT) holds via the boundary component whenever `d*10^9 >= 214375*T_B^{max}(L)*L1` (exact Fraction condition; verifier [E] checks the constants `35*6125=214375` and sample thresholds). **Proved modulo (I-ln2) and rw Lemma Q.** This improves rw Lemma B50's crude `T_B<=L` bound to the sharp `T_B^{max}=O(log L)`, at the cost of the explicit `(d,L1,L)` condition above.

The remaining tiny `E_9` case — some `Delta_s!=0` (`s>8`) with `d*10^9 < 214375*T_B^{max}(L)*L1`, in particular fixed small `d` (e.g. `d=4`) with `L1` large, and a minimal gap `|m|=1` — is **open**: UM and LIN9 signals are `0` on `E_9` and `Phi_Let=0` below threshold, so (FEAT) there would have to come from the actual `D_B(q_S,q_g)` being smaller than the cap `6125L/h^4` (making `M=D_B`), which is not estimated here for such pairs, or from a sharper variance bound. No pair in this remaining subclass is constructed here (the e=1 all-zero obstruction of Theorem E1 does not apply, since gaps are nonzero), and no failure of (FEAT) is proved there.

## 6. Subcase (ii): tiny pairs outside `E_9` (open)

For `(S,g) in R_W^{tiny} \ E_9`, (FEAT) would need `Phi_LIN9,w/T_w>=kappa*M(S,g)` at some differing `w in supp_9(g)`. The audited MI note proves true-scale MI-9 outside its residual `R_res(u)` under the exact hypothesis `Delta_s=0` for `s<=8` (its Theorems L/S, at MI normalisation `C_0=2^40`). Tiny nonzero gaps `0<|Delta_s|<1/(50h)` for `s<=8` break the exact divisibility in MI Lemma D (lag counts need not be divisible by `L1`; only `|m_{s,a,b}|<L1/50` holds by Lemma Q), and the normalisations differ (`kappa=10^-9`, union factor `T_w`, and `M=min{D_B,8750(ln2)L/h^4}` here vs. MI at the tested coordinate there). No translation is proved here, and no tiny pair violating the `D_B`-normalised LIN9 inequality is constructed. Subcase (ii) is **open**, exactly as in rw Section 6(ii). The MI certified-scale family is outside `R_W` (lag-17 gap `1/h`), so it settles (ii) in neither direction (rw Sections 4, 6).

## 7. Failed approaches (recorded)

- *Divisibility alone forcing a period.* False for `g` alone: at `(L1,h1,d,k1)=(2,3,7,3)` there are primitive binary words length `14` with every lag count even (verifier [C2]: `84` primitive among `119` survivors). The coupling to `S` (period `g0`, Corollary PER) is essential; with it, the listed finite searches find only period-`d` survivors ([C][D], finite evidence).
- *Total sums forcing `K_{d beta}` diagonal for `e>1`.* Lemma TS forces only the sum `sum_{r=d beta}^{de}K_r=(e-beta)kk^T+diag(k)`; the single-matrix conclusion `K_d=diag(k)` in Theorem E1 used `beta=0` essentially. For `e>1` the two total-sum equations (two matrix equations in `de` unknown matrices `K_1..K_{de}` with margins `k`) do not by themselves isolate one `K_r` — labelled counting observation, not an existence proof.
- *Importing MI `d>=4` / true-scale MI into the tiny cases.* Blocked by hypothesis mismatch: MI Lemma D and Theorems L/S assume `Delta_{1..8}=0` exactly, while (ii) (and the `s>8` part of (iii)) allow tiny nonzero gaps; see Sections 5-6.
- *Crude boundary bound in the tiny case.* Rw Lemma B50's `T_B<=L` bound gives ratio `>(gamma h)^2/214375`, which at the minimal gap `gamma h=1/L1` is `O(1/L1^2)`, below `kappa`. Section 5 sharpens `T_B` to `O(log L)` but still leaves the small-`d`/large-`L1` case open; insufficiency of a bound is not a disproof of (FEAT).

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_rw_tiny.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] total-sum parameter identities `Q_S=Q_L+1`, `R_S=R_L`, `L1=Q_Le+beta` on a sample range and the `e=1` subtraction `B_d=diag(k)` as exact Fraction matrix identities; [B] periodic pairs (`B` repeated `L1` resp. `h1` times) satisfy all-zero `Delta`, same-lag equality and period `g0`, and are non-primitive; [C] binary exhaustive `g`-alone filters (divisibility by `L1` at all lags plus period `g0`) at the nine listed parameter tuples — survivors exactly `C(d,k1)` period-`d` words, none primitive; [C2] the same filter without period at `(2,3,7,3)` has primitive survivors; [D] alphabet-4 / alphabet-3 exhaustive filters at `(3,5,4)` counts `(3,3,3,3)` and `(6,3,3,0)` — survivors `24` resp. `12`, all period `4`; [E] (iii) constants `35*6125=214375`, `T_B^{max}` values and the sufficient-condition threshold on samples (exact Fractions).

Recorded output 2026-12-12:

```
[ok] [A] total-sum parameter identities Q_S=Q_L+1, R_S=R_L, L1=Q_L*e+beta (sample range L1<=40; all-parameter proof in note)
[ok] [A2] e=1 subtraction: B_d = kk^T - (kk^T-diag(k)) = diag(k) (exact Fraction matrix identity on samples)
    NUMERIC-INT periodic B=(0, 1, 2, 3) L1=3 h1=5: L=12 h=20 Delta=0 all s, same-lag equal, period-g0 holds, period d (exact)
    NUMERIC-INT periodic B=(0, 0, 1, 2) L1=2 h1=3: L=8 h=12 Delta=0 all s, same-lag equal, period-g0 holds, period d (exact)
    NUMERIC-INT periodic B=(0, 1, 1, 2, 3) L1=4 h1=7: L=20 h=35 Delta=0 all s, same-lag equal, period-g0 holds, period d (exact)
[ok] [B] periodic pairs satisfy all-zero/same-lag/period-g0 and are non-primitive (exact finite instances)
    NUMERIC-INT binary L1=3 h1=5 d=5 k1=2: survivors(period+divisibility)=10=C(d,k1), primitive=0 (exact)
    NUMERIC-INT binary L1=3 h1=5 d=5 k1=3: survivors(period+divisibility)=10=C(d,k1), primitive=0 (exact)
    NUMERIC-INT binary L1=3 h1=5 d=7 k1=3: survivors(period+divisibility)=35=C(d,k1), primitive=0 (exact)
    NUMERIC-INT binary L1=3 h1=5 d=7 k1=4: survivors(period+divisibility)=35=C(d,k1), primitive=0 (exact)
    NUMERIC-INT binary L1=4 h1=7 d=5 k1=2: survivors(period+divisibility)=10=C(d,k1), primitive=0 (exact)
    NUMERIC-INT binary L1=5 h1=7 d=4 k1=2: survivors(period+divisibility)=6=C(d,k1), primitive=0 (exact)
    NUMERIC-INT binary L1=5 h1=8 d=4 k1=2: survivors(period+divisibility)=6=C(d,k1), primitive=0 (exact)
    NUMERIC-INT binary L1=5 h1=9 d=4 k1=2: survivors(period+divisibility)=6=C(d,k1), primitive=0 (exact)
    NUMERIC-INT binary L1=2 h1=3 d=7 k1=3: survivors(period+divisibility)=35=C(d,k1), primitive=0 (exact)
[ok] [C] binary exhaustive (listed parameters): divisibility+period-g0 survivors are exactly the period-d words, none primitive (finite evidence)
    NUMERIC-INT binary (2,3,7) divisibility-only: survivors=119, primitive=84 (exact; period condition essential)
[ok] [C2] (2,3,7) without period-g0: primitive divisibility-only words exist (exact finite check)
    NUMERIC-INT alphabet4 (3,5,4) k=1111 counts=3333: survivors=24, primitive=0, periods=['4'] (exact)
    NUMERIC-INT alphabet3 (3,5,4) k=2110 counts=6330: survivors=12, primitive=0, periods=['4'] (exact)
[ok] [D] alphabet<=4 exhaustive (listed cases): survivors exactly period-4 words, none primitive (finite evidence)
    NUMERIC-INT L=18 T_Bmax=16/3 (exact Fraction)
    NUMERIC-INT L=100 T_Bmax=6 (exact Fraction)
    NUMERIC-INT L=1000 T_Bmax=7 (exact Fraction)
    NUMERIC-INT L=11857 T_Bmax=25/3 (exact Fraction)
    NUMERIC-INT L=3035232 T_Bmax=11 (exact Fraction)
[ok] [E] (iii) constants: 35*6125=214375, T_Bmax formula, sufficient condition d/(214375*T_B*L1)>=1e-9 exact on samples (proof in note)
OK: all R_W^tiny checks passed
```

The computations are evidence for the finite instances and parameter identities in the listed ranges; the all-parameter statements (Lemma SL, Corollary PER, Lemma TS, Theorem E1, and the Section 5 sufficient condition) are the proofs in Sections 2-5.

## 9. Limitations

- Modulo the named imports at their stated scopes: (I-E9int) (guard4 Lemma 4.3, audited), (I-MI-d) (MI Lemma D / `d=2,3` impossibility, audited, used only in Section 5 where `Delta_{1..8}=0` holds), (I-W) (guard4 Lemma 4.1, `W_block>=1/h`, used only for the `Theta(1/L)` letter-gap range in Section 4), (I-ln2) (`ln2<7/10`, exact finite bracket in rw verifier [A], used only in Section 5), rw Lemma Q quantization and rw Lemma D>0 (restated in Sections 1 and 4; Lemma Q's proof is reproduced by the divisibility calculation in Section 2 for the lags used here), and the wholeread `Phi` definitions (restated in Section 4). The unaudited wholeread Theorem R is not imported.
- Theorem E1 is unconditional (given order-1 equality, included in `E_9`/`R_W`) but only for `e=1`. The `e>1` all-zero case, the small-`d`/large-`L1` part of (iii), and all of (ii) remain open as labelled. No pair is constructed in `R_W^{tiny}` here, no (FEAT) failure is proved unconditionally, and `(GUARD)` for `L<h<2L` is not proved in any form.

## Ledger

- **Question.** Decide subcase (i) of `R_W^{tiny}` for `Psi_W` (#506 milestone 2, exactly `eps=1/20`): does an all-zero-`Delta` pair `(S,g) in E_9` with `S in C_506(L)`, `S` primitive, `L<h<2L` exist (with `g` primitive and small letter gap, as in `R_W`)? If settled, attack (iii) (tiny `E_9`, gaps only at `s>8`), then (ii) (tiny outside `E_9`, `D_B`-normalised LIN9). Base `origin/research/506-s49-rw-20261212` at `cabfd1b8`.
- **Result.** **(i) proved empty for `e=h1-L1=1` (including all `Q^aP` block templates), open for `e>1`.** New proved equivalence: all-zero `Delta` iff same-lag equality `A_S(t)=A_g(t)` (`1<=t<L`), hence both autocorrelations are `g0`-periodic (`g0=de`) on nonzero lags. New proved total-sum equations (S1)/(EqR). For `e=1`: `K_d=diag(k)`, so `g` and `S` have period `d`, contradicting primitivity — no subcase-(i) pair with consecutive reduced lengths exists. For `e>1`: only the sum `sum_{r=d beta}^{de}K_r=(e-beta)kk^T+diag(k)` is forced; existence of a primitive all-zero `E_9` pair in `C_506` with small letter gap is open (finite exhaustive evidence at listed small parameters finds none, verifier [C][D]). Conditional on existence of any all-zero pair, (FEAT) is false for `Psi_W` (`Phi_eff=0<M`), and a guard must detect the residual `Theta(1/L)` letter second moment by a component outside `Psi_W`. **(iii)** proved (FEAT) via boundary under the explicit sufficient condition `d*10^9>=214375*T_B^{max}(L)*L1` (modulo imports), otherwise open. **(ii) open.** `(GUARD)` stays **OPEN**.
- **Epistemic class.** New proved same-lag/period/total-sum lemmas and a new proved emptiness theorem for the consecutive subclass of (i); finite exhaustive evidence (labelled, listed parameters only) for the `g`-alone necessary conditions in the `e>1` case; conditional (FEAT)-failure statement; partial proved sufficient condition for (iii). Not an audit, no Lean, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps=1/20`; imports (I-E9int), (I-MI-d), (I-W), (I-ln2) and rw Lemma Q / Lemma D>0 at their stated scopes (Section 9). Wholeread `Phi` definitions restated; Theorem R not imported.
- **Evidence.** Proofs in Sections 2-6; `verify_506_full_read_bl_rw_tiny.py` recorded in Section 8 ([A] parameter identities and `e=1` subtraction; [B] periodic instances incl. period `g0`; [C] nine binary exhaustive filters, survivors exactly period-`d`; [C2] primitive divisibility-only words without period at `(2,3,7)`, showing period essential; [D] alphabet-4/3 exhaustive filters at `(3,5,4)`, survivors period `4` only; [E] (iii) constants and thresholds).
- **Failed approaches.** Divisibility alone forcing a period (finite counterexample (2,3,7) for `g` alone); total sums alone forcing a single diagonal `K_r` when `e>1` (only a sum of `d(e-beta)+1` matrices is forced); importing MI exact-zero results into tiny/joint cases (hypothesis and normalisation mismatch); crude boundary bound for tiny gaps (rw Lemma B50 constants insufficient at minimal gap, insufficiency is not a disproof).
- **Recommended next packet.** (i) Independent audit of this note (priority: Lemma SL transpose indices, Corollary PER iteration at boundaries `t=g0,L`, Lemma TS block counting, Theorem E1 primitivity step, Section 5 constants). (ii) Decide the `e>1` all-zero case: either prove `K_{d beta}` (or some `K_{dm}`) diagonal from period-`g0` + divisibility + `E_9` (e.g. via the order-9 de Bruijn graph / Eulerian circuit `B` of length `d`, or a prime-divisor polynomial argument), or construct an exact certified `e>1` pair (paired/multi-site defect cancellations at every lag with `S in C_506`, gamma-small) via a parametric template whose block-attribution matrices satisfy Lemma TS with a nondiagonal `K_{d beta}`. (iii) Decide (iii) in the remaining range `d*10^9<214375*T_B^{max}(L)*L1`: estimate `D_B(q_S,q_g)` from above/below in terms of the `s>8` gaps, or construct a minimal-gap tiny `E_9` pair there. (iv) Decide (ii): prove the `D_B`-normalised LIN9 inequality under approximate divisibility `|m|<L1/50`, or construct a tiny counterexample with proved `D_B` bound.
- **Branch and commit.** Branch `research/506-s50-rwtiny-20261212`, based on `origin/research/506-s49-rw-20261212` at `cabfd1b8`; verifier commit `33ffdc39`, note commit recorded in the push (see git log on the branch). Not merged; no GitHub post.
