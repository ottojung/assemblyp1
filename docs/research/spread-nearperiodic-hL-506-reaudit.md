# Re-audit: h=L spread near-periodic boundary/obstruction note (#506 M2)

Status: independent re-audit note. 2026-12-28.

Target (already pushed, not modified by this re-audit):
`origin/research/spread-nearperiodic-hL-506-repair` @
`81095122dd2169f2595214d9346b9d17ae547980` ("Repair h=L spread near-periodic
boundary note per R-SPCHL-1..R-SPCHL-3 (#506 M2)").

Prior audit:
`origin/research/audit-spread-nearperiodic-hL-506` @
`8b21827e2e66773a87c422f41664d10fd86b1b67`
(`docs/research/spread-nearperiodic-hL-506-audit.md` on `origin/research/audit-spread-nearperiodic-hL-506`),
verdict PASS with minor repairs R-SPCHL-1..R-SPCHL-3.

Audited files (repaired target):
- `docs/research/spread-nearperiodic-hL-506.md`
- `docs/research/verify_506_spread_nearperiodic_hL.py`

Scope lock (checked, unchanged): exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates. No milestone closure claim.

## Verdict

**PASS. R-SPCHL-1..R-SPCHL-3 are applied correctly. No remaining repairs.**

The repaired note still correctly isolates the h=L near-periodic
direct-correlation boundary left by the audited correlation note. The
boundary/obstruction math is unchanged and correct; the three prior repairs
are present in the note (and R-SPCHL-3 is also reflected in the verifier
comment). The verifier passes and is non-vacuous. No closure claim and no
scope drift.

## R-SPCHL-1..R-SPCHL-3 application check

- **R-SPCHL-1 (applied).** The "Explicit finite witness instances" section now
  distinguishes evidence modes: "exhaustive small-channel enumeration for
  `L in {7,11}` in the fixed-lag/mean checks; exact algebraic/profile checks
  for the unique-lag family over `L in {5,7,11,17,31,401}`; and
  exact/concrete arithmetic for the constant-certificate profile and
  direct-route cost/SNR formulas". The `L=17` line is marked
  "(algebraic/profile check; not channel-enumerated)". The `L=401` line is
  marked "(algebraic/profile and arithmetic checks only, not 2^401 channel
  enumeration; ... )". This matches the actual verifier structure:
  `check_unique_lag_profile` is algebraic for `L in {5,7,11,17,31,401}`,
  `check_fixed_lag_miss_family` exhaustively enumerates all `2^L` binary mark
  vectors only for `L in {7,11}`, and `check_direct_route_obstruction_arithmetic`
  uses formula arithmetic.
- **R-SPCHL-2 (applied).** The Evidence section now reads "stdlib-only; exact
  `Fraction` arithmetic and exhaustive small-channel enumeration for the
  channel/mean checks, plus `float`/`log` arithmetic for the SNR-threshold
  cost comparison; `--mutate` flips one assertion and exits 1)". This
  correctly qualifies the `float`/`math.log` use in
  `check_direct_route_obstruction_arithmetic` while preserving the exactness
  claim for the channel/mean checks.
- **R-SPCHL-3 (applied).** Corollary C2 now states
  ``E[X_d(Y) | R, S_{L,d0}] = 0 = E[X_d(Y) | R, a^L]`` "(same as the null
  expectation for this lag, at expectation level)". The verifier comment in
  `check_fixed_lag_miss_family` is also updated to "same as null expectation
  for this lag (expectation level)". The finite-sample caveat remains.

## Checklist

### 1. Boundary/obstruction math

- **Correlation-note summary (section A), PASS.** Items 1-6 remain consistent
  with the audited source (`spread-nearperiodic-correlation-506.md`, audited
  PASS with R-SPCA-1..R-SPCA-4): Lemma 1 unbiased per-lag `O(L)` statistic
  (`E[X_d|R]=c_P(d)`), Corollary 1a `O(kL)` k-lag vector, Lemma 2 exact null
  variance (`L*s0^2` non-half lag, `2L*s0^2` half lag), Proposition 3
  direct-route SNR/coverage obstruction (Gaussian-surrogate threshold, route
  obstruction only), the `L=11, P={0,3}` fixed-lag counterexample, and Lemma 4
  noise-pair density `E[Z(Z-1)] >= L^2/400-L/400`. The route-obstruction /
  no-word-RAM-lower-bound caveat is preserved.
- **`spread-shift-direct-506.md` absence claim, PASS.** Still absent on the
  target branch and on `origin/optimal-noisy` (checked by `git ls-tree` name
  search).
- **Boundary statement (section B), PASS.** Certified/obstructed/open split is
  unchanged and consistent: per-lag moment-level certificate certified; whole
  profile direct per-lag certification under #506 read budget obstructed by
  Proposition 3 (route only, Gaussian-surrogate threshold); non-enumerative
  all-lag `O(L)`-per-read statistic/certifier, finite-sample non-surrogate
  certificate, word-RAM lower bound, FFT/sub-quadratic method, and milestone 2
  remain open.
- **Lemma C1 (unique-lag profile), PASS.** For `P_{L,d0}={0,d0}`, `0+d=d0`
  gives `d=d0` and `d0+d==0 (mod L)` gives `d=-d0`; no other translate lands on
  a defect. Hence `c(d0)=c(L-d0)=1` and `c(d)=0` for other nonzero `d`.
- **Corollary C2 (fixed direct lag misses family), PASS.** By correlation-note
  Lemma 1, `E[X_d|R,S]=c_P(d)`; for `d0 notin {d,L-d}` this is 0 on both
  `S_{L,d0}` and `a^L`, while `E[X_{d0}|R,S_{L,d0}]=1`. Correctly restricted to
  expectation level.
- **Corollary C3 (restricted constant-certificate sufficient condition), PASS.**
  Labeled "proved at expectation/profile level; finite-sample certificate open".
  The hypothesis is explicit (constant-size `D` known a priori to contain the
  true unique lag `d0` up to sign), and the note disclaims supplying `D` from
  reads, giving a finite-sample decision rule, and closing the unrestricted
  h=L near-periodic case.
- **List-completeness-map consistency, PASS (context only).** The note's
  judgement that the correlation route addresses a spread near-constant defect
  profile, not the whole `R0` near-periodic class, remains consistent with the
  audited LC map.

### 2. Verifier

PASS (non-vacuous).

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL.py` -> `OK`
  (exit 0).
- Mutation: same command with `--mutate` -> `FAIL` / `AssertionError` (exit 1),
  after flipping the large-L direct-route obstruction assertion.
- The script is stdlib-only and runs under `python3 -I`.
- Non-vacuity/scope unchanged and correctly described by R-SPCHL-1/R-SPCHL-2:
  exact `Fraction` identities/constants; algebraic unique-lag profile check for
  `L in {5,7,11,17,31,401}`; exhaustive `2^L` channel enumeration for
  `L in {7,11}` in fixed-lag/mean checks; exact profile witness for the
  constant-certificate sufficient condition; `float`/`log` arithmetic for the
  SNR-threshold cost comparison.

### 3. Scope/claims

PASS. The note remains labeled "research note; not audited; not Lean-checked"
and states "No leaf label is changed and milestone 2 is not claimed". It keeps
source facts, proved algebra, surrogate-threshold reading, numerical
instances, and judgement separate. It does not claim a general lower bound,
does not claim a word-RAM lower bound, does not claim an `O(L)`-per-read
all-lag certificate, and does not consider other noise rates.

### 4. Docs check

`python3 scripts/check-research-docs.py` passes (see Evidence).

## Remaining repairs

None.

## Evidence

- Target audited: `origin/research/spread-nearperiodic-hL-506-repair` @
  `81095122dd2169f2595214d9346b9d17ae547980`.
- Prior audit: `origin/research/audit-spread-nearperiodic-hL-506` @
  `8b21827e2e66773a87c422f41664d10fd86b1b67`.
- Verifier: `python3 -I docs/research/verify_506_spread_nearperiodic_hL.py`
  -> `verify_506_spread_nearperiodic_hL: OK` (exit 0).
- Mutation: same command with `--mutate` -> `AssertionError` (exit 1).
- Docs check: `python3 scripts/check-research-docs.py` -> `OK`.
- Consistency cross-checks: correlation note and audit
  (R-SPCA-1..R-SPCA-4); LC map R0 near-periodic row; absence of
  `docs/research/spread-shift-direct-506.md` confirmed on target and
  `origin/optimal-noisy`.

## Non-claims

This re-audit does not claim milestone 2 closure, no general lower bound, no
word-RAM lower bound beyond the stated direct-per-lag route obstruction, no
finite-sample all-lag certificate, and no other noise rate.
