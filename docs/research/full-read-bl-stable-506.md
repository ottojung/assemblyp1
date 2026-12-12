# Stable collapse for the whole-read length guard: `COLLAPSE` checked and re-proved, exact period stabilisation at `tau<1/(2h)`, defect bounds, an `e=1` narrowing, and a matrix-level obstruction in the remaining range of sub-case (iii) (#506 milestone 2)

Status: **research note. Result, exactly scoped:** (1) Lemma `COLLAPSE` of the wplus note (branch `research/506-s50-wplus-20261212` at `48989430`, under independent audit, not trusted there) is **checked and re-proved here** (Section 2): it holds, with no counterexample; the proof below is self-contained from the restated definitions and does not import wplus. (2) **New proved stable period lemma** (Section 3): if order-1 equality holds and every boundary gap satisfies `|Delta|<1/(2h)` (explicit threshold `tau(L,h)=1/(2h)`; the tiny regime `|Delta|<1/(50h)` is inside this), then both autocorrelation sequences are *exactly* `g0`-periodic on nonzero lags (`g0=h-L`), and the scaled same-lag and boundary integers coincide after reduction mod `g0`. (3) **Stable total-sum equation** (Section 4, proved) with an explicit integer error matrix bounded by `(L-1)/50` in the tiny regime. (4) **Stable defect bound** (Section 5, proved): with `b=#{i:S_{i+L}!=S_i}` and `K_def=h*W_block(S)`, under order-1 equality `b<=K_def`, `K_def` is an even nonnegative integer, each of the `d=gcd(L,h)` shift-by-`L` orbits contributes `0` or at least `2` defects, and in `R_W` one has `K_def<9*sqrt(L)/980`; also `b=h1` times the off-diagonal mass of the lag-`rho(L)` matrix. (5) **The all-zero subcase is empty in both (ii) and (iii)** (proved via the reproved `COLLAPSE`; this also covers every tiny pair with `L1<=50`, where integrality forces all gaps to be `0`). (6) **`e=1` narrowing** (Section 6, proved modulo the named tiny3 `BND` import): a primitive tiny `R_W` pair with `e=h1-L1=1` must satisfy `81L>960400*h1^2`; hence, whenever `T_B^{max}(L)<=60443457`, (FEAT) via the boundary component already holds (or the pair is empty), leaving `e=1` open only for `T_B^{max}>60443457` (i.e. `L>2^181330260`) together with `(LET)` failing. (7) **Exact obstruction for `e>=2` in sub-case (iii)** (Section 7, verified finite): an explicit pair-lag matrix shadow at `(d,L1,h1)=(10,200001,200003)` in the tiny3 remaining range (`d>=10`, `(LET)` fails, `(BND)` fails) satisfying every pair-lag stable condition proved here (exact `g0`-periodicity by construction, grouped total sums, margins, nonnegativity, `m_max=2` tiny with nonzero gaps only at lags `>8`, gamma-small window variance, defect bound `b=2<=K_def`, and lag-period primitivity shadow). Therefore those stable pair-lag lemmas plus the cap-based `(BND)/(LET)` estimates do **not** prove (FEAT) in the remaining range of (iii); the missing ingredient is word/E9-template realizability beyond pair lags and/or an upper bound on the actual `D_B`. Whether any word pair realizes the matrix shadow is **open**; no word pair in the remaining range is constructed here and no failure of (FEAT) is proved. Sub-case (ii) in general `e>=2`, and LIN9 there, remain **open** (the matrix shadow carries no 9-mer data and makes no LIN9 claim). `(GUARD)` stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps=1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A<=C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output).

Sources read and used, at their stated scopes (nothing beyond the labelled items is imported):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) on `origin/optimal-noisy` (audited; definitions of `Psi_W`, `Phi` components, `(FEAT)`, `M(S,g)`, `R_W` in Sections 1.1, 2, 5.2, 8 — restated in Section 1 below);
[full-read-bl-rw-506.md](full-read-bl-rw-506.md) on `origin/optimal-noisy` (audited, repaired version; Lemma Q quantization, Lemma B50 `(FEAT)` for gaps `>=1/(50h)`, subdivision (i)-(iii) of `R_W^{tiny}` in Section 6 — restated below; the one-line quantization algebra is also re-derived in Section 3);
[full-read-bl-rw-tiny-506.md](full-read-bl-rw-tiny-506.md) and [full-read-bl-rw-tiny2-506.md](full-read-bl-rw-tiny2-506.md) on `origin/optimal-noisy` (audited; Lemma SL/PER/(S1) for the all-zero case, Theorem E1 for `e=1` all-zero, Theorem D9 — context and restated only where reproved below);
[full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md) on `origin/optimal-noisy` (audited and repaired; `(LET)` letter bypass for `L<=30605`, `(BND)` boundary sufficient condition in Section 3 there, `(LIN)` in Section 7 there, and the exact remaining ranges in Sections 6-7 there — used in Sections 6-7 below exactly as labelled);
the wplus note `full-read-bl-wplus-506.md` on `origin/research/506-s50-wplus-20261212` at `48989430` (under independent audit, **not imported**; its Lemma `COLLAPSE` statement and proof in its Sections 3.1-3.3 are checked independently in Section 2 below, and every use of `COLLAPSE` below refers to the reproof here).

Companion finite verifier:
[`verify_506_full_read_bl_stable.py`](verify_506_full_read_bl_stable.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 9.

Labels: **proved** (argument here, modulo named audited imports at their stated scope where explicitly said), **proved modulo named audited imports**, **conditional** (hypothesis in the same sentence; dependence on `COLLAPSE` always refers to the reproof in Section 2), **open**, **verified finite** (exact bounded computation; evidence for listed instances only).

Claim-status summary:

| Claim | Status |
|---|---|
| Lemma `COLLAPSE` (all-zero + order-1 `=>` constant window counts, `S_{i+L}=S_i`, period `d`) | proved here (Section 2, independent reproof; wplus not imported) |
| Sub-case (i) empty for every `d,e`; all-zero subcase empty in (ii) and (iii); `L1<=50` tiny empty | proved here (Section 2, from reproved `COLLAPSE` + primitivity) |
| Lemma `STAB-PER`: `|Delta|<1/(2h)` `=>` exact `g0`-periodic autocorrelations | proved here (Section 3) |
| Lemma `STAB-S1`: grouped total sums + integer error matrix, bound `<(L-1)/50` tiny | proved here (Section 4; Lemma Q margins reproved inline) |
| Lemma `DEF`: `b<=K_def`, `K_def` even, orbit transitions, `K_def<9sqrt(L)/980` in `R_W`, lag-`L` formula, Diophantine `|h1P-L1Q|<=12 m_max` | proved here (Section 5) |
| `e=1` narrowing: primitive tiny `R_W` forces `81L>960400h1^2`; (FEAT) via (BND) for `T_B^{max}<=60443457` | proved here modulo tiny3 `(BND)` ((I-ln2), Lemma Q there) (Section 6) |
| Matrix shadow at `(10,200001,200003)` satisfies all pair-lag stable conditions, `(LET)`/`(BND)` fail, `d=10` | verified finite (Section 7, verifier [F]) |
| Obstruction: pair-lag stable lemmas + cap estimates do not prove (FEAT) in remaining (iii) range, `e>=2` | proved here from the verified finite shadow, scoped to the listed conditions (Section 7) |
| Realization of the matrix shadow by an `E9` word pair; (FEAT) in remaining (iii)/(ii) ranges; LIN9 in (ii) | open (Sections 7-8) |

## 1. Definitions restated

Throughout `eps=1/20`, `lambda=14/15`. For a word `X` of length `N`, `R_X(t;a,b)=#{i:X_i=a,X_{i+t}=b}/N` (indices mod `N`), `A_X(t)` the matrix `(R_X(t;a,b))_{a,b}`, `C_X(t;a,b)=N*R_X(t;a,b)`, `p_a(X)=R_X(0;a,a)`, `c_a(X)` its count. Symmetry: `A_X(N-t)=A_X(t)^T` for `0<=t<N`, `A_X(0)=diag(p(X))`. Row sums `Sum_b R_X(t;a,b)=p_a(X)`, column sums `Sum_a R_X(t;a,b)=p_b(X)`.

Let `L<h<2L`, `g0=h-L`, `d=gcd(L,h)`, `L=dL1`, `h=dh1`, `gcd(L1,h1)=1`, `e=h1-L1>=1` (so `1<=e<L1` and `L1>=2`). The boundary gap matrix is `delta_s(a,b)=R_S(g0+s;a,b)-R_g(s;a,b)` for `1<=s<=L-1`; the notation of [full-read-bl-rw-506.md](full-read-bl-rw-506.md) is `Delta_{s,a,b}=delta_s(b,a)`. Magnitudes and maxima are identical under transposition. Write `tau=max_{s,a,b}|Delta_{s,a,b}|`. Scaled integers (pure algebra, for every pair):
```
m_s(a,b) := L1*C_S(g0+s;a,b) - h1*C_g(s;a,b),   delta_s(a,b) = m_s(a,b)/(L1*h),
M_t(a,b) := L1*C_S(t;a,b)   - h1*C_g(t;a,b),     eps_t(a,b)   = M_t(a,b)/(L1*h),
```
where `eps_t=A_S(t)-A_g(t)` is the same-lag deviation, `1<=t<=L-1`. Indeed `C_S/h-C_g/L=(LC_S-hC_g)/(Lh)=M/(dL1h1)=M/(L1h)` since `dh1=h`, and similarly for `m_s`. In particular `|Delta|<1/(50h)` (tiny) iff every `|m_s|<L1/50`.

`R_W` and `R_W^{tiny}` are as in [full-read-bl-rw-506.md](full-read-bl-rw-506.md) Section 6: `S in C_506` (in particular primitive), primitive `g` of length `L`, order-1 equality `p(S)=p(g)`, letter gap `gamma_Let<1/(250sqrt L)`, every `|Delta|<1/h`; tiny adds every `|Delta|<1/(50h)`. Sub-cases: (i) `E_9` with all `Delta=0`; (ii) not `E_9`; (iii) `E_9` with some `Delta!=0` (then necessarily at some `s>8` by the imported `(I-E9int)` of [full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md) Section 1). Here
```
W_block(S) = sum_a Var_R(count_a(W_R)),   W_R = length-L window of S at uniform start R in Z_h,
gamma_Let  = lambda^2 [ W_block(S) + L^2 sum_a (p_a(S)-p_a(g))^2 ].
```
Under order-1 equality `gamma_Let=lambda^2 W_block(S)`. The tiny3 remaining ranges, restated exactly from [full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md) Sections 6-7: in (iii), `d>=10`, `(LET)` fails, and `(BND)` fails, where `(BND)` with `m_max=max|m_{s,a,b}|` is
```
m_max^2 * d * h1^2 * 10^9 >= (588490/3) * T_B^{+max}(L) * L1^3,
T_B^{+max}(L) = (7+ceil(log2(16L)))/3,
```
and `(LET)` is `(98/225)^2*250*10^9*h^4 >= 253*6125*L^5`; in (ii), additionally every differing `w` fails tiny3 `(LIN)`. (FEAT), `Phi` components, `M(S,g)=min{D_B,8750(ln2)L/h^4}`, `kappa=10^-9` are as in [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) Section 5.2 / [full-read-bl-rw-506.md](full-read-bl-rw-506.md) Section 1, imported at those scopes only where labelled below.

Write `L1=alpha*e+beta` with `0<=beta<e` (so `beta=0` iff `e=1`, since `gcd(L1,e)=gcd(L1,h1)=1`). Dividing `L-1` by `g0=de`: if `beta>=1` then `L-1=alpha*(de)+(d*beta-1)`, quotient `Q_L=alpha`, remainder `R_L=d*beta-1`; if `beta=0` then `L-1=(alpha-1)*(de)+(de-1)`, quotient `Q_L=alpha-1`, remainder `R_L=de-1=g0-1`. For `h-1=(L-1)+g0` the quotient is `Q_L+1` with the same remainder. Put `rho(t)=((t-1) mod g0)+1` for `t>=1`. Note `rho(L)=R_L+1`, i.e. `rho(L)=d*beta` if `beta>=1` and `rho(L)=g0` if `beta=0`.

## 2. Task 1: `COLLAPSE` checked and re-proved (proved here)

**Lemma SL (quantitative form, proved here).** *For `1<=t<=L-1`, `eps_t(a,b)=delta_{L-t}(b,a)` entrywise. In particular all-zero `Delta` iff `A_S(t)=A_g(t)` for all `1<=t<=L-1`.*

*Proof.* `A_S(t)^T=A_S(h-t)` and `h-t=g0+(L-t)` with `1<=L-t<=L-1`, so `A_S(h-t)=A_g(L-t)+delta_{L-t}` as matrices, where `delta_s` denotes the matrix `(delta_s(a,b))_{a,b}`. Transposing and using `A_g(L-t)^T=A_g(t)` (the `g`-symmetry at length `L`) gives `A_S(t)=A_g(t)+delta_{L-t}^T`. Conversely, if `A_S(t)=A_g(t)` for all `1<=t<=L-1`, then for `1<=s<=L-1`, `A_S(g0+s)^T=A_S(h-g0-s)=A_S(L-s)=A_g(L-s)` by the `S`-symmetry and same-lag equality at `L-s`; transposing and using `A_g(L-s)^T=A_g(s)` gives `A_S(g0+s)=A_g(s)`, i.e. all-zero `Delta`. `[]` (No order-1 hypothesis is used in the transposition argument; order-1 is used at `t=0` below. Verifier [B] checks `eps_t=delta_{L-t}^T` on all binary pairs at `(L,h)=(4,6)`.)

**Lemma COLLAPSE (reproved here).** *Let `L<h<2L`, `S` of length `h`, `g` of length `L`, `p_a(S)=p_a(g)` for all `a`, and `Delta_{s,a,b}=0` for all `s,a,b`. Then (i) `A_S(t)=A_g(t)` for `1<=t<=L-1`; (ii) `Var_R(count_a(W_R))=0` for every `a`, hence `W_block(S)=0` and `gamma_Let=0`; (iii) `count_a(W_R)=c_a(g)` for every `R,a`, and `S_{i+L}=S_i` for every `i in Z_h`.*

*Proof.* (i) is Lemma SL. For (ii), fix a word `X` of length `N>=L` and a letter `a`. With `R` uniform in `Z_N`,
```
E[count_a^2] = sum_{i,j=0}^{L-1} Pr[X_{R+i}=a, X_{R+j}=a]
             = L*R_X(0;a,a) + 2*sum_{t=1}^{L-1} (L-t)*R_X(t;a,a).      (*)
```
Indeed the diagonal contributes `L*R_X(0;a,a)`; for `i<j` with `t=j-i`, `U=R+i` is uniform in `Z_N` and the probability is `R_X(t;a,a)`, with `L-t` such pairs; for `i>j` it is `R_X(i-j;a,a)`. Apply `(*)` to `X=g` (`N=L`): every length-`L` window is a rotation, so `count_a=c_a(g)` identically and the left side is `c_a(g)^2`. Apply `(*)` to `X=S` (`N=h`): by (i) for `t>=1` and `R_S(0;a,a)=p_a(S)=p_a(g)=R_g(0;a,a)` by order-1 equality for `t=0`, the right side for `S` equals that for `g`, i.e. `E_S[count_a^2]=c_a(g)^2`. Also `E_S[count_a]=L*p_a(S)=c_a(g)`. Hence the variance is `0` for every `a`; summing gives `W_block(S)=0` and `gamma_Let=0`. For (iii), a variance-`0` integer count over a finite uniform space is constant, with constant value its mean `c_a(g)`. The count vectors of `W_R` and `W_{R+1}` are both `(c_a(g))_a` and differ by `e_{S_{R+L}}-e_{S_R}` (indices mod `h`), so `S_{R+L}=S_R` for every `R`. `[]` (Verifier [A] checks `(*)` exhaustively on binary words at `N=8,L=5` and (ii)-(iii) on periodic instances; finite evidence only — the all-parameter statement is the proof above.)

**Corollary (empty all-zero case, proved here via the reproved COLLAPSE).** *There is no pair `(S,g)` with `L<h<2L`, `S` primitive (in particular `S in C_506`), `p(S)=p(g)`, and all-zero `Delta`, for any `d` or `e`. Consequently sub-case (i) of `R_W^{tiny}` is empty, the all-zero subcase of (ii) is empty, and the all-zero subcase of (iii) is empty. Moreover every tiny pair with `L1<=50` is empty.*

*Proof.* By COLLAPSE(iii), `S` is invariant under `+L` in `Z_h`. Bezout gives integers `u,v` with `uL+vh=d=gcd(L,h)`, so `uL=d (mod h)`; invariance under `+L` iterated `u` times (using `S_{i-L}=S_i` if `u<0`) gives `S_{i+d}=S_i` for all `i`. Since `d|h` and `0<d<h` with quotient `h1>L1>=1`, hence `h1>=2`, `S` is a nontrivial repetition, contradicting primitivity. `E_9` is used only through order-1 equality, so the conclusion covers (ii) and (iii) all-zero subcases as well as (i). Finally, tiny means `|m_{s,a,b}|<L1/50` for integers `m_{s,a,b}`; if `L1<=50` then `|m|<1` for every entry, so all `m_{s,a,b}=0`, i.e. `Delta=0`, and the preceding paragraph applies. `[]`

**Verdict on Task 1 (proved here):** `COLLAPSE` as stated in the wplus note is correct; no counterexample exists under its hypotheses (`L<h<2L`, order-1 equality, all-zero gaps). The boundary cases are exactly the non-primitive periodic instances in verifier [A], where conclusions (i)-(iii) hold and primitivity fails, so primitivity in `C_506` is the essential extra hypothesis in `R_W`.

## 3. Stable period lemma `STAB-PER` (proved here)

**Lemma STAB-PER.** *Let `L<h<2L` and `tau:=max|Delta|<1/(2h)` (explicit threshold `tau(L,h)=1/(2h)`; order-1 equality is not needed). Then for all `a,b`:*
```
C_g(t+g0;a,b)=C_g(t;a,b)  for 1<=t<=L-g0-1,
C_S(t+g0;a,b)=C_S(t;a,b)  for 1<=t<=L-1.
```
*Hence `C_X(t)=C_X(rho(t))` for `1<=t<|X|`, `X in {g,S}`: both autocorrelations are exactly `g0`-periodic on nonzero lags. Moreover `delta_s(a,b)=eps_{rho(s)}(a,b)` as matrices after reduction, so with `M_r` as in Section 1 (`1<=r<=g0`; note `r<=g0<L`), `max|M_r|=max_{s,a,b}|m_{s,a,b}|=:m_max`, and `M_r=0` for `r<=8` iff the corresponding same-lag deviations vanish.*

*Proof.* By Lemma SL (quantitative), `|eps_t(a,b)|=|delta_{L-t}(b,a)|<=tau` for `1<=t<=L-1`, hence `|M_t(a,b)|=L1*h*|eps_t(a,b)|<=L1*h*tau`, and directly `|m_t(a,b)|<=L1*h*tau`. For `1<=t<=L-g0-1`,
```
m_t(a,b)-M_{t+g0}(a,b) = h1*(C_g(t+g0;a,b)-C_g(t;a,b)),
m_t(a,b)-M_t(a,b)      = L1*(C_S(t+g0;a,b)-C_S(t;a,b)),
```
by subtracting the definitions in Section 1 (direct integer algebra; verifier [B] checks both identities on all binary pairs at `(4,6)`). Each left side has absolute value `<=2*L1*h*tau<L1` because `tau<1/(2h)`. The first left side is a multiple of `h1` with absolute value `<L1<h1`, hence `0`. The second is a multiple of `L1` with absolute value `<L1`, hence `0`; the second identity is valid for every `1<=t<=L-1` (it uses `M_t`, not `M_{t+g0}`, and `t+g0<=h-1`). Iterating `t->t-g0` while `t>g0` gives `C_X(t)=C_X(rho(t))`: for `g`, each reduction step has predecessor `u=t-g0` with `1<=u<=L-g0-1`; for `S`, each step has predecessor `1<=u<=L-1`. The final assertions follow: `delta_s` at lag `s` reduces by periodicity in both words to `eps_{rho(s)}`, and `|m_s|=L1*h*|delta_s|=|M_{rho(s)}|` entrywise up to the fixed transposition between `Delta` and `delta`. `[]`

**Corollary (proved here).** *In `R_W^{tiny}` (`tau<1/(50h)<1/(2h)`), `STAB-PER` applies. In sub-case (iii), `M_r=0` for `r<=8` (imported `(I-E9int)` gives `Delta=0` for `s<=8`, hence `M_s=0` there by the last assertion), and `m_max>=1` iff some `M_r!=0`, in which case necessarily `r>8` in (iii).*

Remark. The threshold `1/(2h)` is sufficient, not claimed optimal. The proof shows the mechanism: at the tiny scale the scaled integers `m_t,M_t` are too small (`<L1/50` each) for the period-step differences, which are multiples of `L1` resp. `h1>L1`, to be nonzero. This is the exact stabilisation of tiny Corollary PER (which assumed all-zero gaps).

## 4. Stable total sums `STAB-S1` (proved here)

Assume order-1 equality in addition to `STAB-PER`. One-line Lemma Q margins (cf. audited [full-read-bl-rw-506.md](full-read-bl-rw-506.md)): `L1*c_a(S)=h1*c_a(g)` and coprimality give integers `k_a>=0`, `Sum_a k_a=d`, with `c_a(g)=L1*k_a`, `c_a(S)=h1*k_a`, `p_a=k_a/d`. For `1<=r<=g0` put `K^g_r=C_g(r)/L1`, `K^S_r=C_S(r)/h1` (rational matrices), `delta_r=K^S_r-K^g_r=M_r/(L1*h1)`. Each `K^X_r` has row sums `k_a` and column sums `k_b`; each `M_r` has all row and column sums `0`.

For any word, `Sum_{t=0}^{N-1}C_X(t)=c(X)c(X)^T`. Grouping `t>=1` by `rho(t)` using `STAB-PER` (counts `Q_L` per residue, plus one extra for `r<=R_L`; for `S` the quotient is `Q_L+1` with the same remainder) and dividing by `L1` resp. `h1` gives the exact grouped equations
```
diag(k) + Q_L*Sum_{r=1}^{g0} K^g_r + Sum_{r<=R_L} K^g_r = L1*kk^T,        (G')
diag(k) + (Q_L+1)*Sum_{r=1}^{g0} K^S_r + Sum_{r<=R_L} K^S_r = h1*kk^T.    (S')
```

**Lemma STAB-S1 (proved here).** *Under `STAB-PER` + order-1 equality, with `w_r=Q_L+1_{r<=R_L}` (`1<=r<=g0`, `Sum w_r=L-1`) and `Err1=Sum_r w_r*delta_r`,*
```
Sum_{r=1}^{g0} K^S_r = e*kk^T - Err1,
Sum_{r=1}^{g0} C_S(r) = e*h1*kk^T - Emat,   Emat := (Sum_r w_r*M_r)/L1,
```
*where `Emat` is an integer matrix with zero row/column sums and entrywise `|Emat(a,b)|<=(L-1)*h*tau`; in the tiny regime `|Emat(a,b)|<(L-1)/50`.*

*Proof.* Subtracting `(G')` from `(S')`: `(Q_L+1)Sum K^S-Q_L Sum K^g+Sum_{r<=R_L}delta_r=(h1-L1)kk^T=e*kk^T`. The left side is `Sum K^S+Q_L Sum delta_r+Sum_{r<=R_L}delta_r=Sum K^S+Err1`. Multiplying by `h1` and using `h1*delta_r=M_r/L1` gives the second display; integrality of `Emat` follows since both `Sum C_S(r)` and `e*h1*kk^T` are integer matrices (`k` integral). Zero margins are inherited from the `M_r`. The bound is `|Emat|<=Sum_r w_r|L1*h*tau|/L1=(L-1)h*tau`. `[]` (Verifier [D] checks `(G')`/`(S')` in integer form on periodic instances satisfying `STAB-PER`; verifier [F] checks `STAB-S1` entrywise on the matrix instance of Section 7.)

## 5. Stable defect bound `DEF` (proved here)

Assume order-1 equality. Let `c_R` be the count vector of the length-`L` window of `S` starting at `R in Z_h`, `mu` its mean vector. By order-1 equality `mu_a=L*p_a(S)=c_a(g)=L1*k_a` is an **integer** vector (this hypothesis is essential: verifier [C] records the fractional-mean word `00100101` at `L=4` with `b=6>K_def=4`, where the conclusion fails). Put
```
K_def := Sum_R ||c_R-mu||^2 = h*W_block(S),   b := #{i in Z_h : S_{i+L} != S_i}.
```

**Lemma DEF (proved here).** *(a) `K_def` is a nonnegative even integer; each term is `0` iff `c_R=mu`, else `>=2`. (b) `b<=K_def`. (c) Writing `b_r` for the number of defects in the `r`-th orbit of `+L` on `Z_h` (the `d` residue classes mod `d`, each cyclic of length `h1`), each `b_r` is `0` or `>=2`; hence `b!=1` and the number of nonconstant orbits is `<=b/2<=K_def/2`. (d) Triangular bound: `Var_a(count_a)=2*Sum_{t=1}^{L-1}(L-t)*eps_t(a,a)`, so `K_def<=4*h*tau*L*(L-1)` (tiny: `K_def<2L(L-1)/25`). (e) In `R_W`, `K_def<9*sqrt(L)/980` (equivalently `K_def^2<81L/960400`). (f) Under `STAB-PER`, `b=h1*Sum_{a!=b}K^S_{r0}(a,b)` with `r0=rho(L)` (`=d*beta` if `beta>=1`, `=g0` if `beta=0`); with `P:=Sum_{a!=b}C_g(r0;a,b)` (integer `>=0`) and `Q:=b`, `|h1*P-L1*Q|<=12*m_max`.*

*Proof.* (a) `c_R-mu` is an integer vector with coordinate sum `0`; hence `||.||^2` is even (`x^2=x mod 2`, sum `0`), and a nonzero such vector has at least two nonzero coordinates, so norm squared `>=2`. (b) `c_{R+1}-c_R=e_{S_{R+L}}-e_{S_R}`, nonzero iff `R` is a defect index. If `b=0` there is nothing to prove. Else the cyclic sequence `(c_R)` has exactly `b` maximal constant runs. Let `E={R:c_R!=mu}`. If there is no `mu`-run then `|E|=h>=b`. If there is a `mu`-run and a non-`mu` run, run types strictly alternate around the cycle (two adjacent `mu`-runs would merge), so `#mu-runs=#nonmu-runs` and `b=2*#nonmu-runs<=2|E|`. In all cases `b<=2|E|<=Sum_{R in E}||c_R-mu||^2=K_def` by (a). (c) `+L` preserves residues mod `d` and acts on the class `{r+dj:j in Z_{h1}}` as `j->j+L1`, a single cycle since `gcd(L1,h1)=1`. A nonconstant cyclic sequence has at least two transitions. (d) is `(*)` of Section 2 applied to `S` and `g` and subtracted (means equal by order-1), then `|eps_t|<=tau` and `2*Sum_{t=1}^{L-1}(L-t)=L(L-1)` per letter, summed over the four letters and multiplied by `h`. (e) `gamma_Let=lambda^2*W_block<1/(250sqrt L)` with `lambda^2=196/225` gives `W_block<9/(1960sqrt L)`, and `K_def=h*W_block<2L*9/(1960sqrt L)=9sqrt(L)/980` using `h<2L`. (f) `b=Sum_{a!=b}C_S(L;a,b)` (pairs at lag `L` with distinct letters); by `STAB-PER` for `S`, `C_S(L)=C_S(r0)`, and `C_S(r0)=h1*K^S_{r0}`. Finally `h1*P-L1*Q=Sum_{a!=b}(h1*C_g(r0;a,b)-L1*C_S(r0;a,b))=-Sum_{a!=b}M_{r0}(a,b)`, a sum of `12` entries each bounded by `m_max` in absolute value. `[]` (Verifier [C] checks (a)-(c) exhaustively on filtered binary words with integer mean, plus the fractional-mean counterexample; verifier [F] checks (e)-(f) on the matrix instance.)

**Remark (proved here).** Lemma DEF(b) is only useful in `R_W` because the `R_W` gamma bound (e) gives `K_def=O(sqrt L)`, whereas the gap bound (d) under tiny gaps alone gives only `K_def=O(L)`. Primitivity forces `K_def>0` in `R_W` (if `K_def=0` then `b=0`, so `S` has period `d` by Bezout as in Section 2, contradicting primitivity), hence `K_def>=2` by (a) — a weak, self-contained form of the imported `(I-W)` bound `W_block>=1/h` at the stated scope, not a reproof of `(I-W)` in general.

## 6. The case `e=1` after stabilisation (proved modulo tiny3 `(BND)`)

Assume tiny (`tau<1/(50h)`), order-1 equality, and `e=h1-L1=1` (so `g0=d`, `Q_L=L1-1`, `R_L=d-1`, `beta=0`, `r0=d`). If `m_max=0` the pair is empty by Section 2; henceforth a primitive pair has `m_max>=1`.

**Lemma E1-STAB (proved here).** *(a) `M_d=0` entrywise. (b) `K^g_d=K^S_d=diag(k)-Sum_{r=1}^{d-1}M_r` (as matrices; `M_r` are the integer matrices of Section 1). (c) `D_int:=Sum_{a!=b}K^g_d(a,b)` is a nonnegative integer, `b=h1*D_int`, and `D_int<9sqrt(L)/(980*h1)`. Consequently a primitive tiny `R_W` pair with `e=1` must satisfy `81L>960400*h1^2`, i.e. `d>960400*(L1+1)^2/(81*L1)`.*

*Proof.* (a) `STAB-S1` gives the integer matrix `Emat=(Sum_r w_r M_r)/L1` with `w_r=L1` for `r<d` and `w_d=L1-1`. Modulo `L1`, `Sum_r w_r M_r = -M_d (mod L1)` entrywise, and integrality of `Emat` forces `L1|M_d(a,b)` for all `a,b`. Tiny gives `|M_d(a,b)|<=m_max<L1/50<L1`, so `M_d=0`. (b) From `(G')` at `e=1`: `diag(k)+L1*Sum_{r=1}^{d}K^g_r-K^g_d=L1*kk^T`, i.e. `K^g_d=diag(k)+L1*(Sum K^g-kk^T)`. By `STAB-S1`, `Sum K^g-kk^T=-(Err1+Sum delta_r)=-Sum_r(w_r+1)delta_r`. Here `w_r+1=h1=L1+1` for `r<d` and `w_d+1=L1`; with `delta_d=0` by (a) and `L1*h1*delta_r=M_r`, this gives `K^g_d=diag(k)-Sum_{r<d}M_r`. Also `K^S_d=K^g_d` since `delta_d=0`. (c) Off-diagonal entries of `K^g_d` are `-Sum_{r<d}M_r(a,b)`, integers by (b), and `>=0` since `K^g_d=C_g(d)/L1>=0` entrywise; hence `D_int` is a nonnegative integer. By Lemma DEF(f) with `r0=d`, `b=h1*D_int`. By Lemma DEF(b),(e), `D_int=b/h1<=K_def/h1<9sqrt(L)/(980h1)`. If `81L<=960400*h1^2`, the right side is `<=1`, and strictness gives `D_int<1`, so `D_int=0`, `b=0`, and `S` has period `d`, contradicting primitivity. The displayed `d` bound is `81*d*L1>960400*(L1+1)^2` rearranged. `[]` (Verifier [D] checks the `e=1` conclusions on periodic instances; verifier [E] checks the threshold arithmetic.)

**Corollary E1-FEAT (proved modulo tiny3 `(BND)`, i.e. modulo `(I-ln2)` and Lemma Q at the audited scopes of [full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md) Section 3).** *Let `(S,g)` be primitive tiny in `R_W` with `e=1`. If `T_B^{max}(L)=(7+ceil(log2(16L)))/3<=60443457`, then `(FEAT)` holds via the boundary component (tiny3 `(BND)`), unless the pair is empty. Hence the `e=1` part of the tiny3 remaining ranges is open only when `T_B^{max}(L)>60443457` (equivalently `ceil(log2(16L))>=181330265`, i.e. `L>2^181330260`) and `(LET)` fails and `d>960400*(L1+1)^2/(81*L1)`.*

*Proof.* By Lemma E1-STAB(c), primitivity forces `81*d*L1>960400*h1^2`, i.e. `d>960400*h1^2/(81*L1)`. With `m_max>=1` (Section 2 excludes `m_max=0`), the left side of tiny3 `(BND)` exceeds `d*h1^2*10^9>960400*h1^4*10^9/(81*L1)`. With `h1=L1+1`, `(BND)` therefore holds whenever `(960400*10^9/(81*L1))*(L1+1)^4 >= (588490/3)*T_B^{max}*L1^3`, i.e. whenever `T_B^{max} <= (1960000000000/32427)*(1+1/L1)^4`. Since `(1+1/L1)^4>1` and `floor(1960000000000/32427)=60443457` (verifier [E]), `T_B^{max}<=60443457` suffices. Tiny3 `(BND)` then gives `(FEAT)` via boundary, modulo its named imports. `[]`

Remark. This closes `e=1` for every `L` with `T_B^{max}<=60443457` — in particular for all `L` arising in any feasible computation — but it is **not** a uniform all-`L` proof: the residual `T_B^{max}>60443457` is astronomically large yet logically nonempty, and is stated exactly above rather than hidden. The same integrality trick does not extend verbatim to `e>=2`: there `w_r` takes the two values `alpha+1,alpha` (for `beta>=1`) and no single `M_r` is forced to vanish modulo `L1` (Section 7 gives a finite instance where the stable congruences hold with `M_r!=0` at `r=10,11,12`).

## 7. General `e>=2`: exact matrix obstruction in sub-case (iii) (verified finite)

This section gives an exact finite instance of *pair-lag matrix data* — nonnegative rational matrices `K^g_r,K^S_r` (`1<=r<=g0`) with margins `k`, extended to all lags by `rho` — satisfying every pair-lag condition proved in Sections 3-5, at parameters in the tiny3 remaining range of sub-case (iii) with `e>=2`, where `(LET)` and `(BND)` both fail. It is **not** claimed to come from words (word realizability of an autocorrelation sequence, and the `E9` 9-mer template counts, are additional inputs not encoded in pair lags). The conclusion is scoped accordingly: the stable pair-lag lemmas plus cap-based `(BND)/(LET)` estimates do not prove `(FEAT)` there.

**Instance (verified finite, verifier [F]).** Alphabet letters `{0,1,2,3}` with `k=(5,5,0,0)` (letters `2,3` unused). Parameters: `d=10`, `e=2`, `beta=1`, `alpha=100000`, `L1=200001=alpha*e+beta`, `h1=200003`, `L=2000010`, `h=2000030`, `g0=20`, `R_L=9`, `Q_L=alpha`. For `1<=r<=20` let `x_r` be
```
r:    1 2 3 4 5 6 7 8 9 | 10 11 12 13 14 15 16 17 18 19 20
x_r:  5 5 5 5 0 0 0 0 0 |  4  0  0  5  5  5  5  4  0  0  0
```
(so `Sum_{r<=9}x_r=20`, `Sum_{r=1}^{20}x_r=48`), and `u_r` be `u_10=2`, `u_11=u_12=-1`, `u_r=0` otherwise. For `u!=0` define `res(u)=(-u*100001) mod 200001 in [0,200001)` and `off(u)=(h1*res(u)+u)/200001` (an integer by construction, since `h1=2 mod L1` and `res(u)=-u/2 mod L1`); explicitly `res_10=200000`, `off_10=200002`, `res_11=res_12=100001`, `off_11=off_12=100002`, and `res_r=off_r=0` if `u_r=0`. Put `G_r=L1*x_r+res_r`, `T_r=h1*x_r+off_r`, `xi^g_r=G_r/L1`, `xi^s_r=T_r/h1`, and `K^X_r` the `4x4` matrix with `2x2` block `[[xi,5-xi],[5-xi,xi]]` on letters `{0,1}` and zeros elsewhere (`X=g` resp. `S` with `xi^g,xi^s`).

Exact properties (all checked in verifier [F] with `Fraction`s; `STAB-PER` holds by the `rho`-extension):
```
xi^g_r, xi^s_r in [0,5];  margins of every K^X_r are k=(5,5,0,0);
M_r := L1*C^S_r - h1*C^g_r has (1,1)-entry u_r and form [[u,-u],[-u,u]] on {0,1};
m_max = max|u_r| = 2 < L1/50 (tiny at matrix level);
u_r=0 for r<=8, u_r!=0 only for r=10,11,12 (all >8: the (iii) lag location);
grouped equations (G'),(S') hold entrywise; STAB-S1 holds entrywise;
Var_1 = 2*Sw/(L1*h) with Sw := Sum_r u_r*W_r = 300000,
  W_r := Sum_{t<=L-1, rho(t)=r}(L-t) (arithmetic-series values);
gamma := (196/225)*(2*Var_1) satisfies gamma^2 < 1/(62500*L)
  (gamma-small, the R_W letter condition, at matrix level);
K_def := h*(2*Var_1) = 400000/66667, defect from lag r0=rho(L)=10:
  P:=2*(5L1-G_10)=2, Q:=2*(5h1-T_10)=2, |h1*P-L1*Q|=4<=12*m_max, Q<=K_def;
(LET) fails: (627200000/20493)*h^4/L^5 < 1;
(BND) fails at m_max=2: 4*d*h1^2*10^9 < (588490/3)*T_B^{+max}*L1^3,
  T_B^{+max}=32/3;
lag-period primitivity shadow: K^S_{r+p}!=K^S_r (cyclic mod 20) for every
  shift p=1..19, and K^S_20 != diag(k).
```
Here `d=10>=10`, so the instance sits in the tiny3 sub-case (iii) remaining parameter range (with `e=2`, `beta=1`), and the nonzero matrix gaps occur only at lags `t` with `rho(t) in {10,11,12}`, all `>8`. For the lag-period shadow: if words realizing the shadow had a (minimal) period `p|h` with `p<h`, then `C_S(t+p)=C_S(t)` for all `t>=1` with `t+p<h` and `C_S(p)=diag(c(S))`; under the `rho`-extension the first identity says the cyclic `K^S` sequence (indices mod `20`) is invariant under shift by `p mod 20` — excluded for every nonzero shift by the check above — while `p mod 20=0` would give `K^S_{rho(p)}=K^S_{20}=diag(k)`, also excluded. Hence no such realization is non-primitive at lag level.

**Obstruction statement (proved from the verified finite instance, scoped as stated).** *The conjunction of the pair-lag conditions `STAB-PER`, `STAB-S1` (equivalently the grouped equations), margins/nonnegativity, tiny `m_max`, gamma-small window variance, Lemma DEF(b),(e),(f) (with `b` computed from the lag-`L` matrix), and lag-period primitivity shadow, does not imply `(FEAT)` via the cap estimate `M<=6125L/h^4` at these parameters: both sufficient routes `(LET)` and `(BND)` fail, `d>=10`, and no contradiction with primitivity arises at lag level (any word period `p|h`, `p<h`, realizing the shadow would force a cyclic lag shift fixing the `K^S` sequence or `K^S_20=diag(k)`, both excluded above).*

**What is not claimed (open).** No words `S,g` realizing these matrices are exhibited, and none are claimed to exist: realizability of a cyclic autocorrelation sequence by words (positive-definiteness beyond the single length-`L` window variance checked here, and the joint `E9` 9-mer template counts on the small de Bruijn graph of tiny3 Section 4) is strictly stronger than pair-lag data, and word-level realizability may well exclude this shadow. Likewise no upper bound on the actual `D_B(q_S,q_g)` is proved or refuted: pair marginals lower-bound, not upper-bound, Bhattacharyya divergence, so `(FEAT)` at a hypothetical realization could still hold through `M=D_B<cap`. For sub-case (ii) the shadow makes no `(LIN9)` claim at all, since 9-mer frequencies are not pair-lag data; `(LIN)` failure is part of the (ii) remaining range and is neither verified nor refuted here. `[]`

## 8. What remains open, exactly

- **Sub-case (iii), `e>=2`:** `d>=10`, `(LET)` fails, `(BND)` fails, tiny, `E9` (hence `M_r=0` for `r<=8`, some `M_r!=0` for `r>8`), plus `STAB-PER`, `STAB-S1`, `DEF`. Section 7 shows these pair-lag consequences do not close the range. Next input must be genuinely word/template level: tiny3's branching-vertex excursion counts at decomposition-cycle lags in the common `E9` template (which constrain 9-mer joint counts, not pair lags alone), a proved upper bound on actual `D_B`, or a certified word pair in the range with a proved `D_B` lower bound exceeding `Phi_BND/(kappa*T_B)`. **Open.**
- **Sub-case (iii), `e=1`:** only `T_B^{max}>60443457` with `(LET)` failing and `d>960400*(L1+1)^2/(81*L1)` remains after Sections 2 and 6 (plus tiny3 `(LET)` for `L<=30605`, subsumed). **Open** in that explicit residual.
- **Sub-case (ii), all `e`:** `(LET)` fails, `(BND)` fails, every differing `w` fails `(LIN)`, tiny, not `E9`. The all-zero locus is now empty by Section 2 (proved), and `e=1` is narrowed as above (proved modulo tiny3 `(BND)`); for `e>=2` the pair-lag shadow of Section 7 satisfies the `Delta_{<=8}=0` pair-lag hypothesis of the audited MI residual but carries no 9-mer information, so neither `(LIN)` success/failure nor an MI-type conclusion is obtained. **Open.**
- `(GUARD)` for `L<h<2L`, weak or strong: **open**. No general lower bound is claimed; Sections 6-7 are a proved narrowing and a scoped obstruction for the stable pair-lag route specifically.

## 9. Finite verifier

`python3 docs/research/verify_506_full_read_bl_stable.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] triangular identity `(*)` exhaustive binary `N=8,L=5` and periodic all-zero instances (`Delta=0`, same-lag, `W=0`, `S_{i+L}=S_i`, period `d`, non-primitive); [B] the scaled identities `m_t-M_{t+g0}=h1*(C_g(t+g0)-C_g(t))` and `m_t-M_t=L1*(C_S(t+g0)-C_S(t))` and `eps_t=delta_{L-t}^T` on all `1024` binary pairs at `(L,h)=(4,6)`; [C] Lemma DEF(a)-(c) on filtered exhaustive binary words with integer mean (`392` words at `(h,L) in {(8,4),(6,4),(9,6),(8,6)}`), plus the fractional-mean counterexample `00100101` (`b=6>K_def=4`); [D] grouped total sums under `PER` and the `e=1` conclusions `M_d=0`, `K_d^g=diag(k)` on periodic instances, plus a nontrivial `e=1` matrix instance (`d=10`, `L1=200001`, `u_9=1`) of `K^g_d=diag(k)-Sum_{r<d}M_r`; [E] `e=1` threshold algebra (`81L<=960400h1^2` form, `(1960000000000/32427)` floor `60443457`, gamma squared form); [F] the Section 7 matrix instance (all properties listed there, including both congruences implicit in the grouped equations, `Sw=300000`, `K_def=400000/66667`, `P=Q=2`, `(LET)`/`(BND)` failure, lag-period shadow); [G] constants `lambda^2=196/225`, `9/1960`, `9/980`, `588490/3`.

Recorded output 2026-12-12:
```
[ok] [A] triangular identity exhaustive binary N=8 L=5; periodic all-zero instances Delta=0, W=0, S_{i+L}=S_i, period d (exact)
[ok] [B] STAB-PER scaled identities + eps=Delta^T on all 1024 binary pairs (L,h)=(4,6) (exact algebra instances)
[ok] [C] defect bound b<=K_def (mu integer), K_def even, b!=1, orbit transitions 0-or->=2 on filtered exhaustive binary words (392 words; exact); fractional-mu counterexample b=6>K=4 recorded
[ok] [D] grouped total sums under PER + e=1 M_d=0/K_d=diag on periodic instances; nontrivial e=1 matrix instance of K^g_d=diag(k)-Sum_{r<d}M_r (exact)
    NUMERIC-INT e1 BND-T coefficient floor T*=60443457 (coeff=1960000000000/32427) (exact)
[ok] [E] e=1 thresholds: 81L<=960400 h1^2 form, BND T* floor, gamma squared form (exact Fractions)
    NUMERIC-INT matrix instance: d=10 L1=200001 h1=200003 L=2000010 h=2000030 mmax=2 Sw=300000 Kdef=400000/66667 P=Qb=2 gamma^2<1/(62500L) (exact)
    NUMERIC-INT LET ratio<1 and BND fail (m=2, TBmax=32/3) (exact)
[ok] [F] matrix-level obstruction instance: PER/grouped/S1/margins/nonneg, mmax=2 tiny, u=0 for r<=8, gamma-small (Var), defect b=2<=Kdef, LET+BND fail, lag-period shadow primitive (exact finite)
[ok] [G] constants: lambda^2=196/225, 9/1960, 9/980, 588490/3 (exact)
OK: all stable checks passed
```

The computations are evidence for the finite instances and exact constant identities in the listed ranges; the all-parameter statements (`COLLAPSE` reproof, `STAB-PER`, `STAB-S1`, `DEF`, `E1-STAB`) are the proofs in Sections 2-6.

## 10. Failed approaches (recorded)

- *Window-defect bound alone forcing a constant orbit / period.* Lemma DEF gives `b<=K_def<9sqrt(L)/980` and at most `K_def/2` nonconstant orbits, but in the remaining range `d` can be as small as `10` while `K_def` is a small even integer `>=2` (Section 7 shadow: `b=2`, one nonconstant orbit, `d=10`); no constant orbit is forced in general, and even with constant orbits present the pair-lag shadow is consistent. The bound also fails without integer mean (verifier [C] fractional counterexample), which is why order-1 equality is a load-bearing hypothesis in Lemma DEF.
- *Stable total sums alone isolating a diagonal block for general `e`.* `STAB-S1` has error `Emat` with entries `<(L-1)/50`; multiplying through to form the tiny second block sum amplifies the error by `Q_L+1~L1/e`, and the resulting congruences are satisfied with nonzero `M_r` in Section 7. Only for `e=1`, where `w_d=L1-1` isolates `M_d` modulo `L1` and `h1=L1+1` collapses the coefficient, does integrality force `M_d=0` and the exact `K_d` formula (Section 6).
- *Diagonal forcing at lag `rho(L)` from defect smallness alone.* `b=h1*offdiag(K^S_{r0})` with `b<=K_def` only bounds the off-diagonal mass by `K_def/h1`, which for large `L` exceeds the `1/h1` quantum; the Section 7 shadow has off-diagonal mass `2/h1` (`b=2`) with `P=2`, satisfying the Diophantine `|h1P-L1Q|=4<=12m_max`. Exact diagonality would need `K_def<2`, impossible for primitive pairs in `R_W` since `K_def>=2`.
- *Promoting the matrix shadow to a word pair or to (FEAT) failure.* Not claimed: pair-lag matrices do not encode word realizability (full positive-definiteness of the length-`h` lag sequence), `E9` 9-mer counts, `C_506` membership, or an upper bound on `D_B`. The shadow obstructs only the listed pair-lag + cap-estimate route (Section 7, scoped statement).
- *Figure-eight / block-template word constructions at large scale.* The alternating-template defect words tested in preparation have a boundary gap `1/h` (scaled `m=L1` at lag `1`), violating tininess and the `STAB-PER` threshold `1/(2h)`; they are therefore outside `R_W^{tiny}` and settle nothing in the remaining range (finite evidence from preparation computations, not used in any proof above).

## 11. Limitations

- `COLLAPSE`, `STAB-PER`, `STAB-S1`, `DEF`, and `E1-STAB` are proved here from the restated definitions (Lemma Q margin algebra re-derived inline in Sections 1 and 4). Corollary E1-FEAT is **proved modulo** tiny3 `(BND)` at its audited scope in [full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md) Section 3 (its imports `(I-ln2)` and Lemma Q there). The location `s>8` in sub-case (iii) uses imported `(I-E9int)` (guard4 Lemma 4.3, audited, via tiny3 Section 1) only as labelled. The wplus note is not imported anywhere; dependence on `COLLAPSE` is dependence on the reproof in Section 2.
- The Section 7 shadow is a finite exact matrix instance, not a word pair: no claim is made that words `S,g` (let alone `E9` words in `C_506`) realize it, that (FEAT) fails anywhere, or that `(LIN9)` fails in (ii). Its proved content is exactly the scoped obstruction in Section 7.
- No Lean claim, no milestone-completion claim, no general lower bound. `Psi_W` completeness/runtime/Theorem R are not reproved or modified here; by the reproved `COLLAPSE` the `m_max=0` locus needs no statistic (it is empty under primitivity), for both (ii) and (iii), whereas tiny3 left the (ii) `m_max=0` sub-subcase to LIN9 — that locus is now closed by emptiness, at the stated scopes.

## Ledger

- **Question.** Remaining open ranges of the whole-read length guard (#506 milestone 2, exactly `eps=1/20`) via a quantitative stable version of `COLLAPSE`: (1) check `COLLAPSE` from the wplus note yourself, counterexample or proof; (2) if it holds, prove a stable version for gaps below an explicit `tau(L,h)` and use primitivity/`C_506`/`E_9` to reach (FEAT) or rejection at `n>=C N*`, aiming at the tiny3 remaining ranges of (iii) and (ii); (3) if the stable version fails, give the exact obstruction or a certified pair. Base `origin/optimal-noisy` at `b43a3bda`.
- **Result.** **(1) `COLLAPSE` holds — reproved here (proved), no counterexample; all-zero case empty in (i), (ii), (iii), and for `L1<=50` tiny.** **(2) Stable version proved in exact form:** `STAB-PER` at explicit threshold `tau=1/(2h)` (tiny `1/(50h)` included) gives *exact* `g0`-periodic autocorrelations, `STAB-S1` with integer error `<(L-1)/50`, and `DEF` (`b<=K_def<9sqrt(L)/980`, orbit/Diophantine corollaries). For `e=1` this closes the tiny range except `T_B^{max}>60443457` with `(LET)` failing (proved modulo tiny3 `(BND)`). **(3) For `e>=2` in (iii) the stable pair-lag route is obstructed exactly:** a verified finite matrix shadow at `(d,L1,h1)=(10,200001,200003)`, `m_max=2`, in the `(LET)`/`(BND)`-failing remaining range, satisfies all pair-lag stable conditions above; word/E9 realizability or a `D_B` upper bound is the missing ingredient (open). Sub-case (ii) for `e>=2` and all `(LIN9)` conclusions remain open; `(GUARD)` open.
- **Epistemic class.** New proved lemmas (`STAB-PER`, `STAB-S1`, `DEF`, `E1-STAB`, reproved `COLLAPSE`/SL/triangular identity) from restated definitions; one corollary proved modulo the named audited tiny3 `(BND)` import; one exact finite matrix instance (verified finite) supporting a scoped obstruction to the pair-lag + cap route; all remaining ranges labelled open. No Lean, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps=1/20`; tiny3 `(BND)` modulo `(I-ln2)` + Lemma Q (Section 6 corollary only); `(I-E9int)` for the `s>8` location in (iii) only; wholeread/rw/tiny/tiny2 definitions at audited scopes as restated. Wplus note read for context, not imported.
- **Evidence.** Proofs in Sections 2-6; obstruction instance in Section 7; `verify_506_full_read_bl_stable.py` recorded in Section 9 ([A] triangular identity exhaustive binary `N=8`; [B] scaled `STAB-PER` identities on all `1024` binary pairs at `(4,6)`; [C] defect bound on `392` filtered exhaustive words + fractional-mean counterexample `b=6>K=4`; [D] grouped sums + `e=1` formulas on periodic instances; [E] `e=1` thresholds, `T*=60443457`; [F] matrix instance `Sw=300000`, `K_def=400000/66667`, `P=Q=2`, `(LET)`/`(BND)` fail; [G] constants).
- **Failed approaches.** Defect bound alone (no forced constant orbit; fails without integer mean); stable block-sum isolation for general `e` (error amplification by `Q_L`, congruences satisfiable with `M_r!=0`); diagonal forcing at lag `rho(L)` (off-diagonal mass can be `2/h1>0`); promoting the matrix shadow to words/(FEAT) failure (realizability, 9-mer counts, `D_B` upper bound not encoded); figure-eight/block defect words (gap `1/h`, outside tiny).
- **Recommended next packet.** (i) Independent audit of this note (priority: `STAB-PER` threshold/range bookkeeping, `STAB-S1` integrality, `DEF` run-counting under integer mean, `E1-STAB` coefficient `(L1+1)/h1=1`, and the Section 7 shadow's grouped/Var/defect checks). (ii) For (iii) `e>=2`: use the common `E9` template beyond pair lags — branching-vertex excursion counts at decomposition-cycle lags, or positive-definiteness of the full lag sequence — or prove no word realizes shadows of Section 7 type; alternatively construct a certified `E9` word pair in the range with a proved `D_B` lower bound. (iii) For (ii): prove `(LIN)` for some differing `w` from `STAB-PER`/`STAB-S1` plus 9-mer approximate divisibility, or construct a certified tiny pair violating `(LET)/(BND)/(LIN)`. (iv) The `e=1`, `T_B^{max}>60443457` residual needs a non-`(BND)` ingredient (actual `D_B` or template argument) — stated exactly in Section 6.
- **Branch and commit.** Branch `research/506-s50-stable-20261212`, based on `origin/optimal-noisy` at `b43a3bda`; verifier commit `dee1c32`, note commit recorded in the push (see git log on the branch). Not merged; no GitHub post.
