# Audit: B>L near-twin g0=1,k=1 drift-certificate subcase (#506, exactly `epsilon = 1/20`)

**Audit verdict: PASS (with minor repairs R-BLNTG-1..R-BLNTG-3 applied in place).**

Target (read-only): `origin/research/506-s51-bl-neartwin-g01-20261228` @ `37d4f1225a134d40c64318841e9461f18ee98a5c`.
Audited files: [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md), [verify_506_bl_neartwin_g01.py](verify_506_bl_neartwin_g01.py).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only, exactly `epsilon = 1/20`; no other noise rates; no milestone-closure claim). This audit does not claim milestone 2 closure, `B>L` residual closure, or any general lower bound.

## 1. Scope / regime

The note is scoped to the intended subcase of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5 / Theorem R: `B > L >= 2`, `L < 2.2e9`, `S,g in C_B` (primitive circular, singleton own-length `L`-spectrum fibre, unknown true lengths `L <= h,h' <= B`), near-twin (`D_B(q_S,q_g) < kappa L/B^3`, not a rotation, `|g| != |S|`), with `g0 := gcd(|S|,|g|)=1` and `k := k(S,g)=1`. The `epsilon=1/20` parameters/constants (`lambda`, `K`, `C`, `c_B`, `v5`, `kappa`, `G0`, `Q_LC`, `Q_B`) match the scope lock and audited source notes.

No other noise rate, no closure claim, and no general lower bound is made.

## 2. Correctness checks

**g0=1, k=1 reduction (correct).** R2 (Theorem R / near-twin-residual, audited) gives `g0 < sqrt(L/5.5e8)`. For `L < 2.2e9`, this is `< sqrt(4)=2`, hence integer `g0=1`. Lemma K gives `k(S,g) <= g0`, and `k>=1` because `p_S != p_g`; hence `k=1` (different letter compositions). Lemma GJ gives `J subset {L-k+1,...,L}` containing both endpoints, so `k=1 => J={L}`, `N=L-k+1=L`, `m=1`, `nu=ceil(N/m)=L`. This matches bl-neartwin-residual §5.

**Single-letter reduction (correct).** With `g0=1`, `a0=|S|`, `b0=|g|`, `lcm=a0*b0`. `D_1(x)=p_S^{(1)}(x)-p_g^{(1)}(x)=(b0*c_S^{(1)}(x)-a0*c_g^{(1)}(x))/lcm`. `f_*(x)=lcm*D_1(x)=b0*c_S^{(1)}(x)-a0*c_g^{(1)}(x) in Z`. `sum_x f_*(x)=b0*|S|-a0*|g|=0` (pure-top, singleton). `Phi=sum_x f_*(x)^2=lcm^2*||D_1||_2^2 >= 2` because `k=1` gives a nonzero integer zero-sum vector. The window statistic `W_{f_*,T}(X)=sum_{i=1}^{L} f_*(X_i)=lcm*sum_x D_1(x)*n_{x,T}(s;L)` is the standard count rewrite. `beta_T(f_*)=Var(W_{f_*,T})/(L*Phi)` matches the uniform-near-twin definition with `nu=N=L`.

**Cauchy-Schwarz drift bound (proved, correct).** Let `Y_x(s)=n_{x,T}(s;L)-L*p_T^{(1)}(x)`, `E_s Y_x=0` by uniform cyclic start. Cauchy-Schwarz gives `(sum_x f(x)Y_x(s))^2 <= Phi_f*||Y(s)||_2^2`; averaging over `s` and dividing by `L*Phi_f` yields `beta_T(f) <= (1/L)E_s||Y(s)||_2^2 = Drift_T(L)`. The identity `E_s||Y(s)||_2^2 = sum_x Var_s(n_{x,T}(s;L))` is by definition. This is a valid proof.

**Sufficient conditions (proved, correct as stated).** (a) Substituting `beta_{f_*} <= Dmax` and `N=L` into Cor A B^4 form `(1+beta)(L/N)(lcm/B^2)^2 <= Q_B` gives `(1+Dmax)(lcm/B^2)^2 <= Q_B`, equivalently `1+Dmax <= Q_B*B^4/lcm^2`. (b) Substituting into the two-point target `(1+beta)*Gamma <= Q_LC*L` gives `(1+Dmax)*Gamma <= Q_LC*L`. (c) Under near-twin-ness `Gamma < kappa*L*lcm^2/B^3`, (b) follows from `1+Dmax <= Q_LC*B^3/(kappa*lcm^2)`. Algebra checked.

**Arithmetic note (correct).** `Q_LC/kappa = 1.26e11/3.163e-9 ~ 3.984e19`, so `Q_LC*B^3/(kappa*lcm^2) >= Q_LC/(kappa*B) ~ 3.984e19/B` (using `lcm <= |S||g| <= B^2`). This is `>= Q_B` iff `B <= Q_LC/(kappa*Q_B) = 3.984e19/2.1e7 ~ 1.897e12`; in that range condition (c) is no stronger (i.e. no harder to satisfy) than (a).

**No overclaim.** The note does not claim the open target in general, does not construct a witness satisfying all §4 necessary conditions, does not claim `B>L` residual closure or milestone 2 closure, and labels the result as proved sufficient conditions / finite sanity check, not Lean-checked. This matches the requested "witness/counterexample/open as appropriate" discipline.

## 3. Verifier

Commands run:
- `python3 -I docs/research/verify_506_bl_neartwin_g01.py` -> `OK`
- `python3 -I docs/research/verify_506_bl_neartwin_g01.py --mutate` -> `MUTATION FAIL` (exit 1)
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`

The verifier is stdlib-only and deterministic. It checks constants, the `g0=1`/`N=L` instantiation, the Cauchy-Schwarz drift bound on 300 random finite words/contrasts, constant-composition-window `Drift=0` cases, B^4 equivalence algebra, `Q_LC/kappa`/two-point bound arithmetic, the `Drift_T(L) <= L` upper bound on 200 random cases, and a tiny sampled binary sanity search. The mutation mode breaks a constant and is caught.

Non-vacuity caveat (not a correctness failure): the `--mutate` path only breaks `Q_B` (caught by a constant-equality assertion), so it confirms harness execution but not sensitivity of the drift-bound inequality; the small-range B^4 search is also intrinsically vacuous at lengths `<=9` (`beta <= L <= 9 << Q_B`) as the note states. The core mathematical claim is the Cauchy-Schwarz proof in the note; the finite checks are consistency/sanity checks.

## 4. Repairs applied

- **R-BLNTG-1 (justification):** Remark (i) in [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) gave the correct bound `Drift_T(L) <= L` but an insufficient reason (`|n_x-L*p_x|<=L` alone gives only `<=4L` at that step). Replaced with the exact variance bound: `Var_s(n_x) <= E_s[n_x^2] <= L*E_s[n_x] = L^2*p_T(x)`, summing to `E_s||Y||_2^2 <= L^2`.
- **R-BLNTG-2 (claim precision):** Ledger Result headline changed from "Proved under explicit conditions" to "Proved explicit sufficient conditions (not the open target in general)" to avoid skim-level overclaim; body already stated the limitation.
- **R-BLNTG-3 (wording):** "finite exhaustive search..." changed to "small sampled search..." to match the sampled implementation and the note's own caveat.

No mathematical conclusion was strengthened.

## 5. Remaining gap (open, per note)

The g0=1,k=1 subcase remains open in general: prove `(1+beta_{lcm D_1})*Gamma <= Q_LC*L` for all near-twin cross-length singleton-fibre pairs with different letter compositions in this regime, or construct an explicit witness satisfying all §4 necessary conditions of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md). The note gives only explicit sufficient conditions via the drift bound.

## Ledger

**Question:** Independent audit of `bl-neartwin-g01-506.md` / `verify_506_bl_neartwin_g01.py` (M2, #506, `epsilon=1/20` only).

**Result:** PASS with minor repairs R-BLNTG-1..R-BLNTG-3. The g0=1,k=1 reduction, Cauchy-Schwarz drift bound, and B^4/two-point/near-twin sufficient conditions are mathematically correct and correctly scoped; no target-closure claim is made.

**Epistemic class:** audit of a small proved-sufficient-condition note plus finite sanity verifier. Not Lean-checked.

**Evidence:** source cross-check against `bl-neartwin-residual-506.md` (R2/R3/J/N), `uniform-near-twin-contest-506.md` (Cor A / Lemma 3.3 forms), `near-twin-residual-506.md` (R2/Lemma K); `python3 -I docs/research/verify_506_bl_neartwin_g01.py` (`OK`); `python3 -I docs/research/verify_506_bl_neartwin_g01.py --mutate` (`MUTATION FAIL`, exit 1); `python3 scripts/check-research-docs.py` (pass).

**Failed approaches:** none (audit packet).

**Recommended next packet:** bound `Drift_T(L)` (or `beta_{f_*}` directly) above using singleton-fibre / near-twin structure in the `g0=1,k=1` regime, or construct an explicit coprime-length singleton-fibre near-twin pair with large single-letter window drift meeting all bl-neartwin-residual §4 conditions.
