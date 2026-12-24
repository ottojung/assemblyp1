# Independent audit: logtrunc-506.md (log-truncated profile-to-contest reduction, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `docs/research/logtrunc-506.md` and
`docs/research/verify_506_logtrunc.py` at
`d9a7ded399f7f657f86b0fbaaef09998704e4671`
(`origin/research/506-s51-logtrunc-20261224`), audited on
`research/506-s51-logtruncaudit-20261224`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only: exactly `epsilon = 1/20`, `B = L = h >= 2`, primitive
circular singleton own-length `L`-spectrum fibre truths, unknown `h,B`,
`N_A <= C N*` uniformly in `B>=L` and `0 < delta <= 1/8`, worst-case
word-RAM `O(nL)` for `n>=1`).
**Model:** `P_g(Y) = (1/L)(1/60)^L S_g(Y)`,
`S_g(Y)=sum_{theta=0}^{L-1} 57^{M_theta(Y,g)}`, `M_theta(Y,g)=|{j: Y_j == g_{j+theta}}|`,
uniform rotation, iid symmetric substitution, `K(a,a)=19/20`, `K(a,b)=1/60`.

## Method

Read the target note and verifier from scratch against the cited repaired/audited
notes (scope lock; nearpercontest-506 R-NPC-1..4 / audit PASS with repairs;
tournament-composition-506 TC §4.4 two-sided form, R-TC-1..8; x10-fastlr-506
Lemma 1/2 and R-FLR-1..10 audit PASS with repairs; m2-gap-map-506). Re-derived
Lemma 1 (truncation/`N_K` bounds), Lemma 2 (coefficient-scaled fixed-point
error), Lemma 3 (integer/word representation), and Proposition 1 (per-read/per-
contest cost, antisymmetry, two-sided TC error). Ran the target verifier
(default and `--mutate`) and wrote an independent audit verifier
[verify_506_logtrunc_audit.py](verify_506_logtrunc_audit.py) (stdlib only, no
code reuse from the target verifier). Also ran the gap-map verifier and
`scripts/check-research-docs.py`.

## Item-by-item verdicts

### 1. Log-truncated profile reduction / TC §4.4 compatibility — **PASS after repair R-LTR-1**

Lemma 1 is correct. `K=ceil(log_57(16 m L^2))` gives `57^K >= 16 m L^2` and
`T-T_K = sum_{k>K} r_k 57^{-k} <= L*57^{-(K+1)} <= L/(57*16*m*L^2) = 1/(912*m*L)
<= 1/(16*m*L)`; since `T_K >= r_0 >= 1`, `ln T-ln T_K <= (T-T_K)/T_K <= 1/(16*m*L)`.
The integer identity `N_K = 57^K T_K = sum_{k=0}^{K} r_k 57^{K-k}` and bounds
`57^K <= N_K <= L*57^K <= 912*m*L^3` are correct (`K>=1` here since `16*m*L^2>=64`).

The coefficient-scaling fix (R-NPC-2 shape) is correctly applied: the note
evaluates the four *terms* `ln L`, `L*ln 60`, `(M*-K)*ln 57`, `ln(N_K)` to
absolute error `delta_term = 1/(64*m*L)` each, giving `|l^-V| <= 4*delta_term = 1/(16*m*L)`
and total `|l^-ln q_g| <= 1/(8*m*L)`. This avoids the naive base-log-then-multiply
blow-up by `|M*-K|` (the target verifier's mutation C and the audit verifier
both exhibit concrete failures of the naive form). The separation `V = ln q_g - (ln T-ln T_K)`
is algebraically exact.

Proposition 1(2)-(4) is correct and TC-compatible. Per read
`|l^(g,Y_r)-ln q_g(Y_r)| <= 1/(8*m*L)`, so
`|Lambda^-Lambda| <= 2m/(8*m*L)=1/(4*L) <= 1/8 <= 1` (`L>=2`). Antisymmetry
holds because the same deterministic `l^` value is used for a candidate
independently of the opponent. The two-sided test `phi=1[Lambda^(g,g')>0]`
(tie to `g'`) satisfies the repaired TC §4.4(a) form: `phi=0 => Lambda <= 1 => P_g^m <= e P_{g'}^m`,
hence `Pr_g[phi=0] <= e*sum_y min(P_g^m,P_{g'}^m)`; `phi=1 => Lambda^(g',g)<0 => Lambda(g',g)<1`,
hence `Pr_{g'}[phi=1] <= e*sum_y min(P_g^m,P_{g'}^m)`; total `<= 2e*sum_y min(P_g^m,P_{g'}^m)`.
This matches tournament-composition-506 §4 item 4(a) (`C'=2e`, `C''=1`, `m` reads)
and is the same two-sided calculation as near-twin-narrow Theorem T / nearpercontest
Corollary LT-TC (repaired).

**R-LTR-1 (repaired).** Lemma 2 stated the fixed-point-evaluator assumption for
an integer coefficient `a` with `|a| <= L`. This is sufficient for the `L*ln 60`
term but too narrow for `a = M*-K`: `K = ceil(log_57(16*m*L^2))` can exceed `L`
for small `L` and moderate/large `m`, so `|M*-K|` can be `K > L` (concrete
witness: `L=2,m=100,K=3,M*=0`, `|M*-K|=3 > 2`). The mathematical argument and
cost conclusion are unaffected because `|M*-K| <= max(L,K) = O(L+log(mL))` and
the value remains `O(1)`-word / `O(log(mL))`-bit representable as Lemma 3
already states. Repaired the assumption to require a deterministic evaluator for
`|a| <= L+K` (in particular `a=L` or `a=M*-K in {-K,...,L}`) and to name
determinism explicitly (used by Proposition 1 antisymmetry). The audit verifier
includes this counterexample as check G.

### 2. Coefficient-scaled fixed-point evaluation / word-RAM & integer cost accounting — **PASS with minor note**

The cost accounting is internally consistent after R-LTR-1. Lemma 3's bounds
(`K = O(log(mL))`, `N_K <= 912*m*L^3`, coefficients of bit length `O(log(nL))`,
fixed-point grid/integer-part `O(log(nL))` bits, hence `O(1)` words of
`w=Theta(log(nL+2))`) are correct. Proposition 1(1),(3) give `O(L+log(nL))` word
operations per profile and `O(m(L+log(nL)))` per contest after profiles (plus
one-time `o(nL)` preprocessing), with `O(L)` workspace: two passes/one pass over
`L` profile entries (find `M*`, bin `r_0,...,r_K`) plus `O(K)` Horner base-57
steps and `O(log(mL))` fixed-point term evaluations. The accounting is
conditional on the stated deterministic fixed-point evaluator assumption
(standard in this word-RAM model but not constructed as an explicit algorithm
here); the note is transparent that Lemma 2 is conditional on this assumption.

Minor note (not a repair): Proposition 1(1) says "One pass..." but binning
`r_k = M*-M_theta` needs `M*` known first; this is plainly two linear passes /
one max pass plus one binning pass, still `O(L)`. No cost claim changes.

### 3. Finite computation / verifier — **PASS (pinned; non-vacuous; minor weakness noted)**

Target verifier default and mutation mode pass:
- `python3 docs/research/verify_506_logtrunc.py`: `OK (16453 checks)`, `peak_rss_mb=16.6`.
- `python3 docs/research/verify_506_logtrunc.py --mutate`: `OK`, mutations
  `truncation=28, naive-coeff=40, antisymmetry=1, no-M*=20, sign-flip=1400`.

The verifier is pinned (fixed seed `50620261224`), deterministic, stdlib-only,
and exercises the main claims: exact Lemma-1 integer/rational bounds (A),
coefficient-scaled term-rounding error (B), concrete naive-coefficient failure
(C), end-to-end Lambda error/antisymmetry (D), exact tiny read-law TC two-sided
bound and implication checks (E), and integer/bit/word-size bounds (F). The
mutation harness catches the intended semantic breaks.

Weaknesses (not falsifying): it uses Python `float`/`math.log` (float64) rather
than exact rational/interval log arithmetic (safe at tested sizes; the note's
key inequality is rational, and the audit verifier checks that rational path);
it does not test the `|M*-K|<=L` assumption text (the audit verifier does);
and the `--mutate` "antisymmetry" catch count is 1 (a single constructed case),
though the default D checks cover antisymmetry exactly over many pairs.

### 4. Scope / honesty — **PASS**

The note stays within the scope lock: exactly `epsilon=1/20`, `B=L=h>=2`,
primitive circular singleton own-length `L`-spectrum fibre truths, uniform-start
iid symmetric substitution, common read length `L`, unknown `h,B`, `n>=1`,
word-RAM `w=Theta(log(nL+2))`. It is independent of near-periodic structure as
claimed (Proposition 1 consumes only profile values; Remark states no periodicity/
defect/coset/SEP assumption). It does not claim `O(nL)` profile computation for
all `B=L` candidates, exact sign, closure of O3/O4/O8, closure of the
`B=L` near-twin/large-gcd remainder, any leaf upgrade, or milestone 2. No Lean,
no `axiom`/`sorry`/`admit`, no new mathematical claim beyond the stated lemma.

### 5. Target verifier / independent audit verifier — **PASS**

Required target checks run:
- `python3 docs/research/verify_506_logtrunc.py`: `OK (16453 checks)`.
- `python3 docs/research/verify_506_logtrunc.py --mutate`: `OK` (5 mutations caught).

Independent audit verifier (new, stdlib only, no code reuse):
[verify_506_logtrunc_audit.py](verify_506_logtrunc_audit.py) checks Lemma 1
integer/rational bounds and `K` minimality (A), term-by-term coefficient-scaled
rounding and rational/float log-truncation combination (B), concrete
naive-coefficient failures (C), exact antisymmetry and end-to-end `|Lambda^-Lambda|<=1`
on small exhaustive/random cases (D), exact tiny read-law product enumeration
with the structural TC implication (`Lambda^<=0 => Lambda<=1`, `Lambda^>0 => Lambda>=-1`)
and the `2e*minsum` bound (E), representation/bit/word bounds (F), and the
R-LTR-1 coefficient-range witness (G).
- `python3 docs/research/verify_506_logtrunc_audit.py`: `OK (24779 checks)`, `peak_rss_mb=14.4`.

## Required checks

- `python3 docs/research/verify_506_logtrunc.py`: PASS (`16453` checks).
- `python3 docs/research/verify_506_logtrunc.py --mutate`: PASS (5 mutations caught).
- `python3 docs/research/verify_506_logtrunc_audit.py`: PASS (`24779` checks, peak 14.4 MB).
- `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1788 gap-map checks passed`.
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

## Repairs applied

- **R-LTR-1:** narrowed/fixed Lemma 2 fixed-point assumption to the actual
  coefficient range `|a| <= L+K` (covers `M*-K in {-K,...,L}`; the old `|a|<=L`
  is false for small-`L`/larger-`m` cases such as `L=2,m=100,K=3,M*=0`) and made
  the evaluator determinism explicit. No mathematical conclusion changed.

## Residual risks / non-blocking notes

- Lemma 2 is conditional on a deterministic fixed-point log evaluator with the
  stated absolute-error/cost contract; the evaluator is not constructed. This is
  an explicit assumption, standard for the word-RAM model, and the R-NPC-2
  coefficient-scaling hazard is correctly handled.
- The verifier uses float64 for log values (adequate at tested ranges); the audit
  verifier separately checks the rational truncation identity/inequality.
- No milestone-2 closure, no `O(nL)` all-candidate profile computation, no
  exact-sign claim, and no O3/O4/O8/leaf status change.

Overall for merge into `optimal-noisy`: **PASS with repairs R-LTR-1 (applied on this audit branch)**
