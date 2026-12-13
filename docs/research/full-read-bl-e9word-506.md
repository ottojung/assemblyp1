# Word realizability closes sub-case (iii) for `e>=2`: the stable pair-lag shadow fails word symmetry, and symmetry + grouped-sum integrality + window counts prove `R_W^{tiny}` with `e>=2` empty, hence `(FEAT)` vacuous there (#506 milestone 2)

Status: **research note; independently audited at `60eec139` (branch `research/506-s50-e9audit-20261212`, verifier `7f7b939e`), overall PASS with repairs R-E1 to R-E3 and no claim refuted; those repairs are applied here. Result: goal (A) for the packet scope, proved here modulo the named audited imports in Section 9 (the emptiness proof itself uses none of the stable note's unaudited results; every ingredient it needs is re-derived in Sections 2 and 4).** Precisely: (1) The exact pair-lag matrix shadow at `(d,L1,h1)=(10,200001,200003)`, `m_max=2`, from the unaudited stable note is recomputed in Section 3 and verifier [C]: its listed grouped/`STAB-S1`/variance/`(LET)`/`(BND)` conditions hold (the `(LET)` theta (via the `6125` cap) and `(BND)` constant `588490/3`, both modulo the imported `(I-ln2)` at tiny3 audited scope), but its `rho`-extension violates the elementary word symmetry `C_X(r*)=C_X(r)^T` at 16 of 20 residues, so no pair of words realizes it. (2) **New proved emptiness theorem (Section 4):** there is no pair `(S,g)` with `L<h<2L`, `e=h1-L1>=2`, `S` primitive, order-1 equality, `gamma_Let<1/(250sqrt L)`, and tiny boundary gaps `|Delta|<1/(2h)` (in particular none in `R_W^{tiny}`). The proof uses only exact autocorrelation periodicity at the tiny scale (reproved `STAB-PER`), the symmetry consequence `M_{r*}=M_r^T`, the grouped total-sum integer matrix `Emat` (reproved `STAB-S1` diagonal), the triangular window-variance identity, and an orbit-sum identity grouping lags by `r <-> r*`; it gives `K_a = dL1 * Emat(a,a)` for every letter `a`, whence either some `Emat(a,a)>=1` forcing `gamma_Let>98/225` (contradicting `R_W`), or every `K_a=0` forcing `S_{i+L}=S_i`, period `d`, contradicting primitivity. No `E9` template argument, no positive-definiteness beyond symmetry, and no `D_B` estimate is needed. (3) Consequently sub-case (iii) with `e>=2` in the tiny3 remaining range (`d>=10`, `(LET)` fails, `(BND)` fails) is **empty**, and `(FEAT)` holds there vacuously (Section 5). The same proof with the `beta=0` orbit grouping also covers `e=1` (Corollary in Section 4.3, labelled separately; the packet conclusion for `e>=2` does not depend on it). Hence (i), (ii) and (iii) of `R_W^{tiny}` are empty for every `d` and `e` (ambient emptiness theorem plus the `e=1` corollary; `S` primitive as in the scope lock). `(GUARD)` for `L<h<2L` is **not** claimed here (Section 8); the strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half. Exactly `eps=1/20`; no other noise rate is considered. No Lean, no milestone claim.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps=1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A<=C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output).

Sources read and used, at their stated scopes (nothing beyond the labelled items is imported):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock, including primitivity of truths);
[full-read-bl-rw-506.md](full-read-bl-rw-506.md) on `origin/optimal-noisy` (audited; definitions of `R_W`, `R_W^{tiny}` sub-cases (i)-(iii), `Delta`, `gamma_Let`, `M(S,g)`, `kappa`, `(FEAT)` in its Sections 1 and 6, Lemma Q in its Section 1 — restated below, with the Lemma Q margin algebra re-derived inline; its Lemma B50 is context only and is not used in the emptiness proof);
[full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md) on `origin/optimal-noisy` (audited and repaired; the remaining range of sub-case (iii) in its Section 6: `d>=10`, `(LET)` fails, `(BND)` fails, with `(BND)` in its Section 3 — used only to state the packet range and in the finite shadow check [C]);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) on `origin/optimal-noisy` (audited Lemma 4.3, labelled `(I-E9int)` below, used only for the already-known location `s>8` of a nonzero gap in sub-case (iii); the emptiness proof does not use it);
[full-read-bl-wplus-506.md](full-read-bl-wplus-506.md) on `origin/optimal-noisy` (audited Lemma `COLLAPSE`, sub-case (i) empty — context only; not used below, since Section 4 covers the all-zero case by the same argument);
the stable note `docs/research/full-read-bl-stable-506.md` on `origin/research/506-s50-stable-20261212` at `a3bbf96` (**unaudited, not imported**; its `STAB-PER`, `STAB-S1`, `DEF`, `E1-STAB` statements and its Section 7 shadow parameters are treated as claims: the ingredients used here are re-proved in Sections 2 and 4, and the shadow is recomputed in Section 3 / verifier [C]).

Companion finite verifier:
[`verify_506_full_read_bl_e9word.py`](verify_506_full_read_bl_e9word.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 7.

Labels: **proved** (argument here, modulo named audited imports at their stated scope where explicitly said), **proved modulo named audited imports**, **verified finite** (exact bounded computation; evidence for listed instances only), **open**.

Claim-status summary:

| Claim | Status |
|---|---|
| Lemma `SL` quantitative (`eps_t=delta_{L-t}^T`) | proved here (Section 2) |
| Lemma `PER` (`|Delta|<1/(2h)`tiny `=>` exact `g0`-periodic autocorrelations; re-derivation of stable `STAB-PER` at its threshold) | proved here (Section 2) |
| Symmetry corollary `C_X(r*)=C_X(r)^T`, `M_{r*}=M_r^T` | proved here (Section 2) |
| Grouped sums + integer `Emat` (re-derivation of stable `STAB-S1` diagonal) | proved here (Section 2) |
| Stable shadow: listed conditions hold, word symmetry fails at 16/20 residues | verified finite (Section 3, verifier [C]); `(LET)` theta (via the `6125` cap) and `(BND)` constant `588490/3`, both modulo `(I-ln2)` at tiny3 audited scope |
| Orbit identity `sum_O W_r=(dL1/2)sum_O n_r` (`beta>=1`, and `beta=0` analogue) | proved here (Section 4.1), finite instances [B] |
| Identity `K_a=dL1*Emat(a,a)` for every letter `a` | proved here (Section 4.2) |
| Theorem `EMPTY-TINY-E2`: no primitive tiny pair with `e>=2` in `R_W`; sub-case (iii) `e>=2` remaining range empty, `(FEAT)` vacuous there | proved here (Sections 4.2, 5) modulo restated `R_W` definitions (rw audited) |
| `e=1` analogue (all tiny empty) | proved here (Section 4.3, separate corollary; not needed for `e>=2`) |
| `(GUARD)`, strong form, milestone completion | open / not claimed (Section 8) |

## 1. Definitions restated

Throughout `eps=1/20`, `lambda=14/15`, `lambda^2=196/225`. For a word `X` of length `N`, `C_X(t;a,b)=#{i:X_i=a,X_{i+t}=b}` (indices mod `N`, `0<=t<N`), `R_X(t;a,b)=C_X(t;a,b)/N`, `A_X(t)=(R_X(t;a,b))_{a,b}`, `c_a(X)` the count of letter `a`, `p_a(X)=c_a(X)/N`. Symmetry: `A_X(N-t)=A_X(t)^T`, i.e. `C_X(N-t)=C_X(t)^T`. Row sums `Sum_b C_X(t;a,b)=c_a(X)`, column sums `Sum_a C_X(t;a,b)=c_b(X)`.

Let `L<h<2L`, `g0=h-L`, `d=gcd(L,h)`, `L=dL1`, `h=dh1`, `gcd(L1,h1)=1`, `e=h1-L1>=1` (so `1<=e<L1` and `L1>=2`; in particular `g0=de`). For `1<=s<=L-1` the boundary gap matrix is `delta_s(a,b)=R_S(g0+s;a,b)-R_g(s;a,b)`; the rw notation is `Delta_{s,a,b}=delta_s(b,a)`, with identical maxima under transposition. Tiny means `max|Delta|<1/(50h)`. Sub-case (iii) of `R_W^{tiny}` is `E9` (equal cyclic order-1 and order-9 frequencies) with some `Delta!=0`, necessarily at some `s>8` by the imported `(I-E9int)`. The tiny3 remaining range in (iii) is exactly `d>=10`, `(LET)` fails, and `(BND)` fails, where `(BND)` with `m_max` the Lemma Q maximum (Section 2) is as in tiny3 Section 3.

Window counts: for `R` uniform in `Z_h`, `count_a(W_R)` is the count of `a` in the cyclic length-`L` window of `S` starting at `R` (positions `R,...,R+L-1` mod `h`),
```
W_block(S) = sum_a Var_R(count_a(W_R)),
gamma_Let  = lambda^2 [ W_block(S) + L^2 sum_a (p_a(S)-p_a(g))^2 ].
```
Under order-1 equality (`p(S)=p(g)`, part of `R_W`), `gamma_Let=lambda^2 W_block(S)`. Write `K_a=sum_R (count_a(W_R)-mu_a)^2 = h*Var_R(count_a)` with `mu_a=L*p_a(S)=c_a(g)` (integer by order-1 equality), and `Kdef=sum_a K_a=h*W_block(S)`. `R_W` requires `S in C_506` (in particular `S` primitive, scope lock), `g` primitive, order-1 equality, `gamma_Let<1/(250sqrt L)`, and every `|Delta|<1/h`; tiny adds every `|Delta|<1/(50h)`. `(FEAT)`, `M(S,g)=min{D_B,8750(ln2)L/h^4}`, `kappa=10^-9` are as in rw Section 1 (audited restatement), used here only for the vacuity statement in Section 5.

Scaled integers (pure algebra, every pair), for `1<=t<=L-1`:
```
m_s(a,b) := L1*C_S(g0+s;a,b) - h1*C_g(s;a,b),   delta_s = m_s/(L1*h),
M_t(a,b) := L1*C_S(t;a,b)   - h1*C_g(t;a,b),     eps_t   = M_t/(L1*h),
```
where `eps_t=A_S(t)-A_g(t)`. Indeed `C_S/h-C_g/L=(LC_S-hC_g)/(Lh)=M/(dL1h1)=M/(L1h)`. Tiny `|Delta|<1/(50h)` is `|m_s|<L1/50` for all entries; the proof in Section 2 needs only `|Delta|<1/(2h)`, i.e. `|m_s|,|M_t|<L1/2` (for `M_t` this uses Lemma `SL` below).

Order-1 margins (Lemma Q second half, re-derived): `L1*c_a(S)=h1*c_a(g)` and `gcd(L1,h1)=1` give integers `k_a>=0` with `c_a(g)=L1*k_a`, `c_a(S)=h1*k_a`, `sum_a k_a=d`, `p_a=k_a/d`.

Write `L1=alpha*e+beta` with `0<=beta<e` (`alpha=floor(L1/e)>=1` since `e<L1`). If `beta>=1` then `L-1=alpha*g0+(d*beta-1)`, quotient `Q_L=alpha`, remainder `R_L=d*beta-1`. If `beta=0` then `gcd(L1,e)=gcd(L1,h1)=1` (a common divisor of `L1,e` divides `h1=L1+e`) and `e|L1`, hence `e=1`, `alpha=L1`, and `L-1=(alpha-1)*g0+(g0-1)`. Put `rho(t)=((t-1) mod g0)+1` for `t>=1`, and `r*=rho(L-r)` for `1<=r<=g0`; since `h=L+g0`, also `r*=rho(h-r)`. Note `L mod g0 = d*beta` if `beta>=1`, and `=0` if `beta=0`.

## 2. Reproved stable ingredients: periodicity, symmetry, grouped sums

**Lemma SL (quantitative, proved here).** *For `1<=t<=L-1`, `eps_t(a,b)=delta_{L-t}(b,a)` entrywise. In particular `|M_t|<L1/2` under `max|Delta|<1/(2h)`.*

*Proof.* `A_S(t)^T=A_S(h-t)` and `h-t=g0+(L-t)`, so `A_S(h-t)=A_g(L-t)+delta_{L-t}` as matrices. Transposing and using `A_g(L-t)^T=A_g(t)` gives `A_S(t)=A_g(t)+delta_{L-t}^T`. The bound follows from `|eps_t|=|delta_{L-t}|` and the scaling in Section 1. `[]` (Verifier [A] checks this on all binary pairs at `(4,6)`.)

**Lemma PER (proved here; re-derivation of stable `STAB-PER` at threshold `tau(L,h)=1/(2h)`).** *If `max|Delta|<1/(2h)` then for all `a,b`: `C_g(t+g0;a,b)=C_g(t;a,b)` for `1<=t<=L-g0-1`, and `C_S(t+g0;a,b)=C_S(t;a,b)` for `1<=t<=L-1`. Hence `C_X(t)=C_X(rho(t))` for `1<=t<|X|`, `X in {g,S}`.*

*Proof.* Direct subtraction of the definitions in Section 1 gives, for every entry `(a,b)`,
```
m_t - M_{t+g0} = h1*(C_g(t+g0)-C_g(t))   (1<=t<=L-g0-1),
m_t - M_t      = L1*(C_S(t+g0)-C_S(t))   (1<=t<=L-1),
```
since `C_S(g0+t)=C_S(t+g0)` cancels in the first and `C_g(t)` cancels in the second. Each left side has absolute value `<2*(L1/2)=L1` (using `|m_t|,|M_t|<L1/2`). The first left side is a multiple of `h1>L1`, hence `0`; the second is a multiple of `L1` with absolute value `<L1`, hence `0`. Iterating `t -> t-g0` while the predecessor is `>=1` (predecessor `<=L-g0-1` for `g`, `<=L-1<=h-g0-1` for `S` at each step) gives `C_X(t)=C_X(rho(t))`. `[]` (Verifier [A] checks both displayed identities on all binary pairs at `(4,6)`; the all-parameter statement is the proof. Tiny `1/(50h)` is inside the threshold.)

**Corollary SYM (proved here).** *Under Lemma PER, for every `r=1..g0` and `X in {g,S}`: `C_X(r*)=C_X(r)^T`; consequently `M_{r*}=M_r^T`, and for every letter `a`, `u_{r*}^{(a)}=u_r^{(a)}` where `u_r^{(a)}:=M_r(a,a)`.*

*Proof.* `C_X(r)^T=C_X(N-r)` (`N=|X|`, word symmetry, `1<=r<=g0<N`) and `C_X(N-r)=C_X(rho(N-r))=C_X(r*)` by Lemma PER (`1<=N-r<N`). The same `r*` works for both words since `L=h-g0` gives `L=h (mod g0)`. Then `M_{r*}=L1*C_S(r)^T-h1*C_g(r)^T=M_r^T`. `[]`

**Grouped sums and integer `Emat` (proved here; re-derivation of stable `STAB-S1`).** *Assume order-1 equality and Lemma PER. For `1<=r<=g0` let `n_r=#{t in [1,L-1]: rho(t)=r}` (`w_r` in stable notation) and `n'_r=#{t in [1,h-1]: rho(t)=r}=n_r+1`. With `K^X_r=C_X(r)/scale` (`scale=L1` for `g`, `h1` for `S`),*
```
diag(k) + sum_r n_r K^g_r = L1*kk^T,        (G')
diag(k) + sum_r (n_r+1) K^S_r = h1*kk^T.    (S')
```
*Hence, with `eps^sharp_r=K^S_r-K^g_r=M_r/(L1*h1)` (distinct from the boundary `delta_s` of Section 1, at scale `L1*h`) and `Err1=sum_r n_r eps^sharp_r`, `sum_r K^S_r = e*kk^T-Err1`, and the matrix `Emat:=h1*Err1=(sum_r n_r M_r)/L1` is an integer matrix, equal to `e*h1*kk^T - sum_r C_S(r)`. Its diagonal entries `Emat(a,a)` are integers.*

*Proof.* For any word, `sum_{t=0}^{N-1} C_X(t)=c(X)c(X)^T` (each ordered pair of positions `(i,j)` occurs exactly once as `(i,i+t)`). The `t=0` term is `diag(c(X))`; grouping `t>=1` by `rho` via Lemma PER gives the counts `n_r` (for `g`) and `n'_r=n_r+1` (for `S`, since `h-1=L-1+g0`). Dividing by `L1` resp. `h1` and using `c(g)=L1*k`, `c(S)=h1*k` gives `(G')`/`(S')`. Subtracting gives `sum_r K^S_r+Err1=e*kk^T`. Multiplying by `h1` gives the displayed formula for `Emat`; integrality follows since `sum_r C_S(r)` and `e*h1*kk^T` are integer matrices (`k` integral). `[]` (Verifier [A] checks the total-sum identity on all binary pairs at `(4,6)`; [D] checks `(G')`/`(S')` on periodic instances.)

Shape of `n_r`: if `beta>=1`, `n_r=alpha+1` for `1<=r<=d*beta-1` (the *low* group; empty if `d*beta=1`) and `n_r=alpha` for `d*beta<=r<=g0` (the *high* group). If `beta=0` (so `e=1`, `alpha=L1`, `g0=d`), `n_r=L1` for `1<=r<g0` and `n_{g0}=L1-1`.

## 3. Audit of the stable matrix shadow (verified finite)

The stable note (unaudited, branch and commit above) Section 7 gives, at `(d,L1,h1)=(10,200001,200003)` (`e=2`, `beta=1`, `alpha=100000`, `g0=20`), nonnegative rational matrices `K^g_r,K^S_r` (`1<=r<=20`) on letters `{0,1}` (`k=(5,5,0,0)`) of the form `[[xi,5-xi],[5-xi,xi]]` with `xi^g_r=G_r/L1`, `xi^s_r=T_r/h1`, `G_r=L1*x_r+res_r`, `T_r=h1*x_r+off_r`, where `x=(5,5,5,5,0,0,0,0,0,4,0,0,5,5,5,5,4,0,0,0)` and `(res_u,off_u)` encode `M_r=L1*C^S_r-h1*C^g_r` with `(1,1)`-entry `u_r`, `u_10=2`, `u_11=u_12=-1`, else `0`. Verifier [C] recomputes this instance exactly from those stated parameters and confirms the stable note's listed finite claims: margins/nonnegativity, `m_max=2<L1/50`, `u_r=0` for `r<=8`, grouped equations `(G')`/`(S')` entrywise, `STAB-S1` entrywise, `S_w=300000` for the window variance, matrix-level `gamma^2<1/(62500L)`, defect values `P=Q=2` at lag `10`, and failure of `(LET)` and of `(BND)` at `m_max=2` (the `(LET)` theta (via the `6125` cap) and the `(BND)` constant `588490/3` are the tiny3 Section 2/3 constants, both modulo `(I-ln2)` at tiny3 audited scope).

**Word symmetry fails (verified finite, new here).** Any words realizing these matrices under the `rho`-extension and satisfying Lemma PER must satisfy Corollary `SYM`: `C_X(r*)=C_X(r)^T` for every `r`, for both `X=g,S`. Here `r*=rho(L-r)` with `g0=20`, `d*beta=10`, i.e. `1<->9, 2<->8, 3<->7, 4<->6, 5<->5, 10<->20, 11<->19, 12<->18, 13<->17, 14<->16, 15<->15`. The shadow matrices are symmetric (`[[xi,5-xi],[5-xi,xi]]^T` is itself), so Corollary `SYM` would require `xi_{r*}=xi_r` for every `r`, i.e. `G_{r*}=G_r` and `T_{r*}=T_r`. This fails at 16 of the 20 residues (verifier [C] lists them: `1,2,3,4,6,7,8,9,10,11,12,13,17,18,19,20`); e.g. at `r=1`, `r*=9` but `G_1=5L1 != 0=G_9` and `T_1=5h1 != 0=T_9`. Hence **no pair of words realizes the shadow** under the `rho`-extension: directly, at `t=1` word symmetry requires `C_X(L-1)=C_X(1)^T`, i.e. `C_X(9)=C_X(1)^T` by periodicity, which the shadow violates. The same computation shows the shadow's `u_r` is not orbit-constant (`u_10=2 != u_20=0`, etc.), which is exactly the hypothesis Corollary `SYM` would impose on diagonal entries.

Diagnostic (exact, verifier [C]): for the shadow, `sum_r n_r u_r=0`, so its `Emat(0,0)` (Section 2 formula) is `0`, while its matrix-level window variance gives `K_0=2*S_w/L1=600000/200001 != 0`. The word identity `K_a=dL1*Emat(a,a)` proved in Section 4 would require `K_0=d*sum_r n_r u_r=0`; it fails for the shadow precisely because `u` is not orbit-constant. Symmetrising `u` alone (`u_20=2`, `u_19=u_18=-1` added) gives `S_w=0` exactly (verifier [C]); Section 4 shows every symmetric realization with primitive `S` and `R_W` gamma-small is impossible in any case, so no symmetrised variant rescues a word realization in `R_W^{tiny}` with `e>=2`.

Assessment of the stable scoped obstruction: the stable note's obstruction statement lists `STAB-PER`, `STAB-S1`, margins/nonnegativity, tiny `m_max`, gamma-small variance, defect items, and a lag-period shadow, and concludes those listed conditions plus cap estimates do not prove `(FEAT)`. As a statement about that list it is not refuted by [C] (the listed finite conditions do hold, modulo `(I-ln2)` for `(LET)` theta and `(BND)`). But the list omits Corollary `SYM`, which is not an extra template hypothesis: it is the word symmetry `C_X(N-t)=C_X(t)^T` transported through Lemma PER, i.e. part of the full pair-lag sequence of any words. Adding it (Sections 2 and 4) reverses the conclusion in the `e>=2` range. This packet therefore does not import the stable obstruction; it reproves the needed ingredients and adds the missing symmetry grouping.

## 4. Main proof: orbit identity, `K_a=dL1*Emat(a,a)`, emptiness

### 4.1 Orbit/W identity (proved here)

For `1<=r<=g0` put `W_r=sum_{t>=1, rho(t)=r}(L-t)` and `S_r=sum_{t>=1, rho(t)=r} t` (sums over `1<=t<=L-1`), and `n_r` as in Section 2. The map `t -> L-t` is a bijection from `{t:rho(t)=r}` to `{t:rho(t)=r*}`, so `W_r=S_{r*}`. Hence for every orbit `O` under `r <-> r*`, `sum_{r in O} W_r = sum_{r in O} S_r`. Also `S_r=n_r*r+g0*n_r(n_r-1)/2` (arithmetic series `r, r+g0, ...`).

**Lemma ORBIT (`beta>=1`, i.e. the packet case `e>=2`).** *For every `r*`-orbit `O`, `sum_{r in O} W_r = (dL1/2) * sum_{r in O} n_r`. Consequently, for every orbit-constant integer sequence `u_r` (`u_{r*}=u_r`), `sum_r u_r W_r = (dL1/2) * sum_r n_r u_r`.*

*Proof.* The involution preserves the low group `[1,d*beta-1]` (`r* = d*beta-r` there) and the high group `[d*beta,g0]` (`d*beta <-> g0`, and `r* = g0+d*beta-r` for `d*beta<r<g0`); `n_r` is constant on each group (`alpha+1` low, `alpha` high). For an orbit `O` in a group, `sum_O S_r = n_O * sum_O r + |O|*g0*n_O(n_O-1)/2` with `n_O` the common `n_r`. The centre `(sum_O r)/|O|` is `d*beta/2` in the low group (pair sums `d*beta`; a low fixed point satisfies `r=d*beta-r`, i.e. `r=d*beta/2`) and `(g0+d*beta)/2` in the high group (pair sums `g0+d*beta`, including `{d*beta,g0}`; a high fixed point satisfies `r=g0+d*beta-r`). Hence `sum_O S_r = |O|*n_O*[centre + g0(n_O-1)/2]`. Low: `centre+g0*alpha/2 = (d*beta+g0*alpha)/2 = dL1/2` (since `L1=alpha*e+beta`, `g0=de`). High: `(g0+d*beta)/2+g0(alpha-1)/2=(d*beta+g0*alpha)/2=dL1/2`. Since `sum_O n_r=|O|n_O` and `sum_O W_r=sum_O S_r`, the orbit identity follows; summing over orbits with `u` constant on each orbit gives the displayed consequence. `[]` (Verifier [B] checks `W_r=S_{r*}`, the orbit identity, centre sums, and the consequence for two deterministic orbit-constant test sequences on 762 grid cases `d<=6,e<=5,L1<40` including both parities and empty-low-group cases; finite evidence only.)

### 4.2 The identity `K_a=dL1*Emat(a,a)` and emptiness for `e>=2` (proved here)

Assume order-1 equality, Lemma PER (tiny `<1/(50h)` is inside its threshold), and fix a letter `a`. The triangular identity (proved in Section 2 form: `E[count_a^2]=L*R_X(0;a,a)+2*sum_{t=1}^{L-1}(L-t)R_X(t;a,a)` for cyclic length-`L` windows of any word `X` of length `>=L`; verifier [A] checks it exhaustively at `N=8,L=5`) applied to `g` gives `Var_g(count_a)=0` (every length-`L` window of `g` is a rotation of `g`), and applied to `S` minus `g` (order-1 equality cancels the `t=0` and mean terms) gives
```
Var_S(count_a) = 2 * sum_{t=1}^{L-1} (L-t) * eps_t(a,a)
               = 2/(L1*h) * sum_r u_r^{(a)} W_r,
```
using Lemma PER (`eps_t=eps_{rho(t)}=M_{rho(t)}/(L1h)`). By Corollary `SYM`, `u_r^{(a)}` is orbit-constant. For `e>=2` we have `beta>=1` (Section 1: `beta=0` would give `e=1`), so Lemma ORBIT gives `sum_r u_r W_r=(dL1/2)sum_r n_r u_r^{(a)}`. Therefore
```
K_a = h*Var_S(count_a) = (2/L1) * sum_r u_r W_r = d * sum_r n_r u_r^{(a)}.
```
Comparing with Section 2, `Emat(a,a)=(sum_r n_r u_r^{(a)})/L1`, hence for every letter `a`:
```
K_a = dL1 * Emat(a,a).        (KEY)
```
`Emat(a,a)` is an integer (Section 2) and `K_a>=0`, so `Emat(a,a)>=0`.

**Theorem EMPTY-TINY-E2 (proved here).** *There is no pair `(S,g)` with `L<h<2L`, `e>=2`, `S` primitive, order-1 equality, `gamma_Let<1/(250sqrt L)`, and `max|Delta|<1/(2h)` (in particular no pair in `R_W^{tiny}` with `e>=2`). Primitivity of `g` and `E9` are not assumed.*

*Proof.* Two cases on the integers `Emat(a,a)` in (KEY).

Case 1: some `Emat(a,a)>=1`. Then `K_a>=dL1=L`, so `Kdef=sum_b K_b>=L` and `W_block(S)=Kdef/h>=L/h>1/2` (using `h<2L`). With order-1 equality, `gamma_Let=lambda^2 W_block(S)>(196/225)(1/2)=98/225`. But `98/225>1/250>=1/(250sqrt L)` for every `L>=1`: squared, `(1/(250sqrt L))^2=1/(62500L)<=1/62500<(98/225)^2` since `98^2*62500*L-225^2` is a positive-slope linear form in `L` with positive value at `L=1` (verifier [F] encodes exactly this all-`L` linear form), contradicting `gamma_Let<1/(250sqrt L)`.

Case 2: every `Emat(a,a)=0`. Then (KEY) gives `K_a=0` for every `a`: every length-`L` window of `S` has count vector `mu=(c_a(g))_a`. Comparing windows at `R` and `R+1` (which differ by `e_{S_{R+L}}-e_{S_R}`, indices mod `h`) gives `S_{R+L}=S_R` for every `R in Z_h`. Positive Bezout form: `k` = inverse of `L1` modulo `h1` satisfies `1<=k<h1` and `kL=d (mod h)` (since `kL1=1+qh1` gives `kL=d+qh`; verifier [E] checks this on all `2<=L<h<=300`). Iterating shift-by-`L` invariance `k` times gives `S_{i+d}=S_i` for all `i`, with `0<d<h` and `d|h`: `S` is the `h1`-fold repetition (`h1>=2`) of its length-`d` first block, a nontrivial rotation fixing `S`, contradicting primitivity of `S` (scope lock). `[]`

### 4.3 The `e=1` analogue (proved here, separate corollary)

For completeness, and labelled separately so that the packet conclusion above does not depend on it: if `beta=0` then `e=1` (Section 1), `g0=d`, `alpha=L1`, `n_r=L1` for `r<g0` and `n_{g0}=L1-1`. The involution is `r*=g0-r` for `1<=r<g0` and `g0*=g0`, with orbits `{r,g0-r}`, possibly `{g0/2}` if `g0` is even, and `{g0}`. On each orbit `O`, `sum_O S_r=(dL1/2)sum_O n_r` still holds: for `O` contained in `[1,g0-1]`, `n_r=L1` is constant and the centre is `g0/2=d/2`, giving `centre+g0(L1-1)/2=dL1/2`; for `O={g0}`, `S_{g0}=(L1-1)g0+g0(L1-1)(L1-2)/2=g0*L1(L1-1)/2=(dL1/2)(L1-1)`. Hence (KEY) holds verbatim for `e=1`, and Theorem EMPTY-TINY-E2 extends to every `e>=1`: `R_W^{tiny}` (with `S` primitive) is empty. Verifier [B] includes `e=1` grid cases for the orbit identity. This corollary is **proved here** by the same argument; it is not used for the `e>=2` result, and no claim in Sections 5-6 depends on it.

## 5. Consequence for sub-case (iii), `e>=2`: `(FEAT)` vacuous in the remaining range

Sub-case (iii) with `e>=2` in the tiny3 remaining range is, by definition (tiny3 Section 6, audited import), a pair in `R_W^{tiny} cap E9` with some `Delta!=0` (necessarily at `s>8` by `(I-E9int)`), `d>=10`, `(LET)` failing, and `(BND)` failing. Theorem EMPTY-TINY-E2 shows the ambient class `R_W^{tiny}` with `e>=2` and `S` primitive (in particular `S in C_506`) is empty, without assuming `E9`, `d>=10`, `(LET)` failure, or `(BND)` failure. Hence the remaining range in (iii) for `e>=2` is empty, and `(FEAT)` holds on it vacuously: a universal statement over the empty class. This is goal (A) for the packet scope, in the same vacuous form as wplus Theorem W+(i) for sub-case (i). No non-vacuous rejection statistic conditional on existence is claimed or needed, and no `D_B` lower or upper bound is proved or used. The matrix shadow of Section 3 is unrealizable by words for the independent symmetry reason shown there; Theorem EMPTY-TINY-E2 is the statement that every would-be shadow (symmetric or not, `E9` template or not) in `R_W^{tiny}` with `e>=2` and primitive `S` is unrealizable, because any word pair would satisfy (KEY).

## 6. Failed approaches (recorded)

- *Positive-definiteness (PSD) of the full autocorrelation sequence.* Not needed. Word symmetry `C_X(N-t)=C_X(t)^T` plus exact periodicity already pairs the lags `r <-> r*` strongly enough (Corollary `SYM` + Lemma ORBIT) to force (KEY). A PSD argument would be strictly more than is required here; none is used.
- *`E9`-template excursion counts at decomposition-cycle lags (tiny3/stable suggested route).* Not needed. The proof is `E9`-free (and `d>=10`-free): template excursion analysis is bypassed entirely. This explains why that route stalled at the matrix shadow, which encodes no template data but also breaks the more basic symmetry data.
- *Defect bound at the single lag `rho(L)` alone (stable `DEF(f)` route).* Insufficient as used there: at matrix level the shadow has defect `b=2<=Kdef=400000/66667`, satisfying that one-lag condition. The closing argument needs the full window variance summed over all lags `t=1..L-1` grouped by `rho`-orbits, matched against the grouped-sum integer `Emat` — not a single-lag defect count.
- *Symmetrising the shadow's `u`.* Mirroring `u` to `r=18,19,20` collapses `S_w` to `0` exactly (verifier [C]), forcing matrix `K_0=0`; in any word realization (KEY) then forces every `K_a=0`, i.e. period `d`, contradicting primitivity. Keeping the original `u` breaks orbit-constancy/symmetry. There is no middle `u` in `R_W^{tiny}` with `e>=2`: (KEY) + integrality + gamma bound leave only `K_a=0`.
- *Proving a `D_B` upper bound to get `(FEAT)` via actual `M=D_B` (tiny3/stable alternative).* Unnecessary once the class is empty; no bound on `D_B(q_S,q_g)` is proved here in either direction.
- *Constructing a certified tiny pair violating `(FEAT)` (goal B).* Not pursued to a construction because Theorem EMPTY-TINY-E2 rules out any such pair with `e>=2` (indeed any `e`, by Section 4.3) under the stated hypotheses; a purported example would have to violate order-1 equality, gamma-smallness, tininess at threshold `1/(2h)`, or primitivity of `S`.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_bl_e9word.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] `eps=delta^T`, the two `m-M` identities, and total sums `sum_t C_X(t)=c(X)c(X)^T` on all 1024 binary pairs at `(L,h)=(4,6)`, plus the triangular identity on all binary words at `N=8`, window `5`; [B] `W_r=S_{r*}`, `n_r` shapes, centre sums, orbit identity `sum_O W=(dL1/2)sum_O n`, and its consequence for two deterministic orbit-constant test sequences, on 762 grid cases (`d<=6`, `e<=5`, `L1<40`, `gcd(L1,h1)=1`, including `beta=0`); [C] the stable shadow recomputed (grouped equations entrywise, `S_w=300000`, `Kdef=400000/66667`, `(LET)`/`(BND)` failure, constants modulo `(I-ln2)` at tiny3 audited scope), symmetry failure at 16/20 residues for both words (full matrices), the lag-period shadow, the derived `theta`, the `K_0=600000/200001 != d*sum(n_r u_r)=0` diagnostic, and symmetrised-`u` value `S_w=0`; [D] periodic instances (`S=B^h1`, `g=B^L1`, including `e>=2` and `e=1` cases): `Delta=0`, `M_r=0`, `K_a=0`, period `d`, non-primitive; [E] positive Bezout form on all `2<=L<h<=300`; [F] `98/225>1/250>=1/(250sqrt L)` in exact squared form, as an all-`L` positive-slope linear form with the value at `L=1` checked; [G] `beta=0 iff e=1` under `gcd(L1,h1)=1` on a finite grid.

Recorded output 2026-12-12:

```
[ok] [A] eps=delta^T, m-M identities, total sums on all 1024 binary pairs at (4,6); triangular identity on all binary N=8, Lw=5 (exact)
[ok] [B] orbit/W identity W_r=S_{r*}, sum_O W=(dL1/2)sum_O n, and sum uW=(dL1/2)sum nu for orbit-constant u, on 762 grid cases d<=6,e<=5,L1<40 (exact)
    NUMERIC-INT shadow: Sw=300000 Kdef=400000/66667 TBmax=32/3 theta=627200000/20493 symmetry failures g=[1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20] s=[1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20] (exact)
[ok] [C] shadow recomputed: listed grouped/S1/Var/LET/BND conditions hold (LET theta derived; constants modulo (I-ln2) at tiny3 audited scope), lag-period shadow holds, but full-matrix word symmetry C_X(r*)=C_X(r)^T fails at 16/20 residues for both words; K0=600000/200001 != d*sum(n_r u_r)=0; symmetrised u gives Sw=0 (exact)
[ok] [D] periodic instances (e>=2 and e=1 cases): M_r=0, K_a=0, constant window counts, period d, non-primitive (exact)
[ok] [E] Bezout: k = L1^{-1} mod h1 in [1,h1), kL = d (mod h), all 2<=L<h<=300 (exact)
[ok] [F] 98/225 > 1/250 >= 1/(250 sqrt L) for all L>=1 (squared: 98^2*62500*L-225^2 positive-slope linear form, value at L=1 checked) (exact)
[ok] [G] beta=0 iff e=1 under gcd(L1,h1)=1 on finite grid e<=50, L1<=200 (exact)
OK: all e9word checks passed
```

The computations are evidence for the finite instances and exact constant identities in the listed ranges; the all-parameter statements (Lemmas `SL`, `PER`, `SYM`, grouped sums/`Emat`, `ORBIT`, identity (KEY), Theorem EMPTY-TINY-E2 and its `e=1` corollary) are the proofs in Sections 2 and 4.

## 8. What remains open, exactly (no claim beyond this section)

- `(GUARD)` for `L<h<2L`, weak or strong: **not claimed here.** Theorem EMPTY-TINY-E2 empties the tiny residual for every `e` (Section 4.3), and rw Lemma B50 (audited) gives `(FEAT)` on `R_W` with some `|Delta|>=1/(50h)`; combining those two with wholeread Theorem R and its classes/completeness transfer is a separate reconciliation step outside this packet's scope and is not proved or imported here. No strong-form, composition-tag, or milestone-completion claim is made.
- Non-vacuous conditional rejection on a hypothetical tiny pair (dropping primitivity of `S`): **open** as a statistic question and not needed here, since no primitive pair exists. On non-primitive periodic instances (verifier [D]) all gaps vanish and `(FEAT)` discussion is the wplus Section 4 discussion, untouched here.
- Sub-case (ii) with `e>=2`: the proof of Theorem EMPTY-TINY-E2 does not assume `E9`, so it also empties `R_W^{tiny} cap not-E9` for `e>=2` (and, by Section 4.3, for all `e`). This is recorded as a proved consequence of the same argument, not as a separate packet result; no `(LIN9)` statement is made or needed.
- The stable note itself (unaudited): its `STAB-PER`/`STAB-S1` ingredients used here are reproved in Section 2, its `DEF`/`E1-STAB` conclusions are not imported (the `e=1` corollary in Section 4.3 is proved by the orbit method instead), and its Section 7 scoped obstruction is assessed in Section 3. An independent audit of the stable note remains a separate packet; nothing here certifies its remaining statements.

## 9. Limitations and import ledger

- Modulo the restated `R_W`/`Delta`/`gamma_Let` definitions (rw note, audited, Sections 1 and 6 there) and the scope-lock meaning of primitivity. Lemma Q margins, Lemma `SL`, Lemma `PER`, Corollary `SYM`, grouped sums/`Emat` integrality, the triangular identity, Lemma `ORBIT`, and (KEY) are proved here from those definitions; the stable note (`origin/research/506-s50-stable-20261212` at `a3bbf96`, unaudited) is not imported anywhere.
- `(I-E9int)` (guard4 Lemma 4.3, audited, via tiny3 Section 1) is used only for the location `s>8` in the definition of sub-case (iii); Theorem EMPTY-TINY-E2 does not use it, `E9`, `d>=10`, `(LET)`, or `(BND)`.
- `(I-ln2)` (`ln2<7/10`, rw verifier [A], audited) is used only inside the finite shadow `(LET)`- and `(BND)`-failure check [C] (`(LET)` theta via the `6125` cap, and tiny3 `(BND)` constant `588490/3`, both at tiny3 audited scope); the emptiness proof is independent of it.
- Lemma B50 (rw, audited), wholeread Theorem R, and the wplus `COLLAPSE` lemma are context only and are not used in Sections 2-5. `(GUARD)` transfer is explicitly not claimed (Section 8).
- Finite checks [A]-[G] cover only the listed instances/grid; they are evidence for the algebraic identities at those instances, not substitutes for the all-parameter proofs.

## Ledger

- **Question.** Decide sub-case (iii) of `R_W^{tiny}` for `e>=2` in the remaining ranges, using word realizability (#506 milestone 2, exactly `eps=1/20`): (A) prove `(FEAT)` there by showing the stable matrix shadow (and every shadow like it) unrealizable by primitive words with the `E9` template, window counts and defect bound; or (B) construct a certified pair violating `(FEAT)` with a proved `D_B` lower bound; or (C) prove `(FEAT)` on a sub-range with exact obstruction for the rest. Stable note treated as unaudited claims and re-derived where used. Base `origin/optimal-noisy` at `d3a473a`.
- **Result.** **(A) proved, in emptiness form.** The stable shadow at `(10,200001,200003)`, `m_max=2`, satisfies its listed grouped/`S1`/variance/`(LET)`/`(BND)` conditions (recomputed, modulo `(I-ln2)` for `(LET)` theta and `(BND)`) but violates word symmetry `C_X(r*)=C_X(r)^T` at 16/20 residues, so no words realize it (Section 3). Moreover every word pair in `R_W^{tiny}` with `e>=2` and `S` primitive is impossible (Theorem EMPTY-TINY-E2, Section 4): symmetry + periodicity give orbit-constant `u_r^{(a)}`, the orbit identity gives `K_a=dL1*Emat(a,a)` with `Emat(a,a)` integer, and either `Emat(a,a)>=1` forces `gamma_Let>98/225` (against `R_W`) or all `K_a=0` forces period `d` (against primitivity). Hence sub-case (iii) `e>=2` in the tiny3 remaining range is empty and `(FEAT)` holds vacuously there (Section 5). The `beta=0` grouping extends this to `e=1` (Corollary, Section 4.3). No counterexample pair (goal B) exists in this scope; PSD, `E9` excursions, and `D_B` bounds are not needed. `(GUARD)` not claimed.
- **Epistemic class.** New proved lemmas (`PER`/`SYM`/grouped-`Emat` re-derivations, `ORBIT`, identity (KEY)) and a new proved emptiness theorem from restated definitions; one exact finite audit of the unaudited stable shadow (symmetry failure) with its listed conditions recomputed; finite verifier evidence labelled by instance. No Lean, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps=1/20`; restated `R_W` definitions (rw audited); `(I-E9int)` only for the `s>8` location in (iii); `(I-ln2)` only for the finite `(LET)`/`(BND)` shadow check. Stable note not imported; tiny3 remaining-range statement imported at audited scope only to define the packet range.
- **Evidence.** Proofs in Sections 2-5; shadow audit in Section 3; `verify_506_full_read_bl_e9word.py` recorded in Section 7 ([A] scaled identities on 1024 binary pairs + triangular identity; [B] orbit identity on 762 grid cases; [C] shadow grouped/S1/Var/LET/BND + 16-residue symmetry failure + `K0` diagnostic; [D] periodic instances; [E] Bezout to 300; [F] gamma arithmetic; [G] `beta=0 iff e=1` grid).
- **Failed approaches.** PSD/full-spectrum route (unnecessary: symmetry suffices); `E9` excursion/template route (unnecessary: proof is `E9`-free); single-lag defect bound at `rho(L)` (shadow satisfies it at matrix level, `b=2<=Kdef`); symmetrising the shadow `u` (`S_w` collapses to `0`, forcing period `d` in any realization); `D_B` upper-bound route (unnecessary once the class is empty); constructing a `(FEAT)`-violating tiny pair (ruled out in scope by EMPTY-TINY-E2).
- **Recommended next packet.** (i) Independent audit of this note (priority: Lemma `PER` range/threshold bookkeeping, Corollary `SYM` at `r=g0`, grouped-sum counts `n_r/n'_r`, Lemma `ORBIT` fixed-point/centre cases including empty low group, identity (KEY) against `Emat` integrality, and the Section 3 shadow recomputation). (ii) Reconciliation packet (separate scope): combine EMPTY-TINY-E2 (all `e`, Section 4.3) with audited rw Lemma B50 and the wholeread Theorem R transfer to decide what `(FEAT)`/`(GUARD)` statement now follows for `L<h<2L` — explicitly not claimed here. (iii) Audit of the stable note's remaining statements (`DEF`, `E1-STAB` as stated there) if they are still wanted; this note's `e=1` corollary supersedes the need for `E1-STAB` for the tiny-emptiness conclusion but does not certify the stable note.
- **Branch and commit.** Branch `research/506-s50-e9word-20261212`, based on `origin/optimal-noisy` at `d3a473a`; verifier commit `e83189b`, note commit recorded in the push (see git log on the branch). Not merged; no GitHub post.
