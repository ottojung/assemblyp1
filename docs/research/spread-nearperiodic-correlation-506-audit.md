# Audit: h=L spread near-periodic correlation/obstruction note (#506 M2)

Status: independent audit note. 2026-12-28.

Target (already pushed, not modified by this audit):
`origin/research/506-s51-spreadperiodcorr-20261228` @
`5d8070d00471e8ee5b50e538e8912a6ff2709870` ("Add h=L spread near-periodic
correlation obstruction note (#506 M2)").

Audited files:
- `docs/research/spread-nearperiodic-correlation-506.md`
- `docs/research/verify_506_spread_nearperiodic_correlation.py`

Scope lock (checked, unchanged): exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates. No milestone closure claim.

## Verdict

**PASS (with minor repairs R-SPCA-1..R-SPCA-4).**

The note's mathematical core is correct for the stated direct-per-lag route:
the explicit lag statistic is unbiased, the null variance formula is exact,
the O(kL) cost accounting is correct, the all-lag obstruction is correctly
scoped as a Gaussian-surrogate route obstruction (not a word-RAM lower bound),
and the note does not claim O(L)-per-read all-lag certification or milestone 2
closure. The verifier passes and is non-vacuous.

## Checklist

### 1. Correlation/obstruction correctness

- **Lemma 1 (unbiasedness), PASS.** For fixed rotation `R` and `d != 0 mod L`,
  indices `j` and `j+d` differ; conditional independence given `R` and the
  iid symmetric-substitution channel give
  `E[chi_j chi_{j+d} | R] = E[chi_j|R] E[chi_{j+d}|R] = [S_{R+j}!=a][S_{R+j+d}!=a]`,
  summing to `c_P(d)`. The O(L)-per-read pass count (one modular index, two
  lookups, one multiply/add per position) is correct.
- **Corollary 1a (k-lag cost), PASS.** `T_D(Y)=(X_d(Y))_{d in D}` is `O(kL)`
  per read by k independent O(L) passes (or one pass accumulating k lags).
  The note correctly states "an `O(L)`-per-read *all-lag* statistic only if
  `k = O(1)`, which does not certify the full lag profile."
- **Lemma 2 (null variance), PASS.** Exhaustive pairing argument is correct:
  mean-zero independent chi_j leave only pairings `j=k` and `j=k+d, j+d=k`,
  the latter occurring iff `2d == 0 mod L`. This gives `L*s0^2` (non-half lag)
  and `2*L*s0^2` (half lag, even L). Matches exact finite enumeration in the
  verifier.
- **Corollary 2a (SNR formula), PASS with R-SPCA-1.** Mean gap 1 vs null mean 0
  gives per-read deflection `1/Var_null(X_{d0}) = 1/(L*s0^2)` (non-half lag);
  averaging r independent reads gives `r/(L*s0^2)`. Correctly labeled as
  "exact for the moments; the use of SNR as a detection proxy is a standard
  Gaussian-surrogate reading, not a finite-sample theorem here."
- **Proposition 3 (coverage/SNR obstruction), PASS with R-SPCA-2/3/4.** The
  algebra is correct: per-lag requirement `r_d >= R_* := L*s0^2*T(L,delta)`;
  total lag-evaluations `>= m_u*R_*`; `k_avg = (sum r_d)/n >= m_u*s0^2*T/(C*(u+ln L))`.
  Asymptotic reading `m_u ~ L/2`, `T ~ 2 ln L` gives `k_avg ~ (s0^2/C)*L`.
  The proposition is explicitly scoped to direct per-lag evaluation and labeled
  "route obstruction, not a word-RAM lower bound"; the Gaussian-surrogate
  threshold is labeled [judgement]. No O(L)-per-read all-lag claim is made.
- **Counterexample (L=11, P={0,3}), PASS.** `c_P(3)=c_P(8)=1` and
  `c_P(d)=0` for other nonzero d; `E[X_1|R]=0` while `E[X_3|R]=1` by Lemma 1.
  This is a real failure mode for a fixed-lag statistic.
- **Lemma 4 (noise-pair density), PASS.** Formula is algebraically correct:
  `E[Z]=(L-f)p_bg+f*p_def=L/20+14f/15`;
  `Var(Z)=(L-f)p_bg(1-p_bg)+f*p_def(1-p_def)`, with `p_bg(1-p_bg)=19/400`,
  `p_def(1-p_def)=59/3600`; `E[Z(Z-1)]=Var(Z)+E[Z]^2-E[Z]`. Equality at `f=0`
  gives `L^2/400-L/400`. The difference `E[Z(Z-1)]-E[Z(Z-1)]|_{f=0}
  = f*(21L-217+196f)/225 >= 21f/225 >= 0` for all integers `L>=2, f>=0`, so the
  stated lower bound holds on the full stated domain (stronger than needed).

### 2. Epsilon=1/20 model/constants

PASS. Symmetric substitution on DNA (alphabet size 4), total substitution
probability `epsilon = 1/20`:
`p_bg = P(Y!=a | S=a) = epsilon = 1/20`;
`p_def = P(Y!=a | S=b!=a) = 1 - epsilon/3 = 59/60`.
Chi values: `A=57/56`, `B=-3/56`. Moments:
`E[chi|bg]= (1/20)(57/56)+(19/20)(-3/56)=0`;
`E[chi|def]=(59/60)(57/56)+(1/60)(-3/56)=1`;
`s0=E[chi^2|bg]=(1/20)(3249/3136)+(19/20)(9/3136)=171/3136`;
`s1=E[chi^2|def]=(59/60)(3249/3136)+(1/60)(9/3136)=3195/3136`.
All match the note and verifier.

### 3. Verifier

PASS (non-vacuous).

- `python3 -I docs/research/verify_506_spread_nearperiodic_correlation.py`
  exits 0 and prints `verify_506_spread_nearperiodic_correlation: OK`.
- Mutation spot-check:
  `python3 -I docs/research/verify_506_spread_nearperiodic_correlation.py --mutate`
  exits 1 (AssertionError) after flipping the key large-L obstruction
  assertion (`assert float(k_needed) < 1` at `L=10^7+19, C=15000, k_fixed=1`).
- The verifier is stdlib-only and runs under `python3 -I`.
- Non-vacuity: [A]/[B]/[E] use exhaustive enumeration over all binary mark
  vectors for the stated small L (including all 2^L channel outcomes in the
  exact probability sums), [C]/[D] check concrete obstruction arithmetic and
  identities, [F] checks the formula on a finite range and the closed-form
  equality at `f=0`.
- Evidence scope note: Lemma 4's universal quantifier (`every L>=2, f>=0`) is
  proved by the inline algebra (see checklist item 1), while the verifier
  spot-checks `2 <= L <= 40`, `0 <= f <= L//8+1`. This is acceptable because the
  formula itself is the proof; it should not be read as a finite exhaustive
  proof of the universal claim.

### 4. Scope/claims

PASS. The note states "research note; not audited; not Lean-checked"; "No leaf
label is changed and milestone 2 is not claimed"; "route obstruction, not a
word-RAM lower bound"; "Does not certify / open ... milestone 2 is not closed".
No other noise rates, no general lower bound, no completion claim.

### 5. Docs check

`python3 scripts/check-research-docs.py` passes (see Evidence).

## Repairs

- **R-SPCA-1 (minor, reference):** Corollary 2a cites "(the two-defect
  unique-difference case; Lemma 4)" but Lemma 4 is the noise-pair density
  lemma. Replace with "(the two-defect unique-difference case, e.g. Section 3
  counterexample)" or promote that fact to a named lemma.
- **R-SPCA-2 (minor, definition):** Proposition 3 uses parameter `u` in
  `n <= C L (u + ln L)` and compares `T(L,delta)/(u+ln L)` but never defines
  `u` or its relation to `delta`. Define `u` (e.g. a fixed confidence parameter
  with `u` on the `ln(1/delta)` scale, consistent with the #506 read-budget
  form) or rewrite the budget/threshold in one consistent parameterization.
- **R-SPCA-3 (minor, notation):** `D_all` is used in
  `W = L * sum_{d in D_all} r_d` but never defined. Define `D_all` as the set
  of candidate undirected nonzero lags (cardinality `m_u`).
- **R-SPCA-4 (minor, wording):** "exact threshold is smaller by the log ratio
  (u+ln L)/T(L,delta)" is ambiguous. Rephrase as "smaller by a factor
  `(u+ln L)/T(L,delta)` (about 1/2 for large L at fixed `u,delta`)".

## Evidence

- Source audited: `origin/research/506-s51-spreadperiodcorr-20261228` @
  `5d8070d00471e8ee5b50e538e8912a6ff2709870`.
- Verifier: `python3 -I docs/research/verify_506_spread_nearperiodic_correlation.py`
  -> `verify_506_spread_nearperiodic_correlation: OK` (exit 0).
- Mutation: same command with `--mutate` -> `AssertionError` (exit 1).
- Docs check: `python3 scripts/check-research-docs.py` -> `OK` (exit 0).
- Manual algebra recheck: chi moments and s0/s1; Lemma 2 pairing cases;
  Proposition 3 SNR/coverage algebra and crossover scale `C/s0^2 ~ 5.045e6`;
  Lemma 4 quadratic difference `f*(21L-217+196f)/225 >= 0` for `L>=2,f>=0`.

## Non-claims

This audit does not claim milestone 2 closure, no general lower bound, no
word-RAM lower bound beyond the stated direct-per-lag route obstruction, and no
other noise rate.
