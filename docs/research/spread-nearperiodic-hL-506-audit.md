# Audit: h=L spread near-periodic boundary/obstruction note (#506 M2)

Status: independent audit note. 2026-12-28.

Target (already pushed, not modified by this audit):
`origin/research/spread-nearperiodic-hL-506` @
`5b7e31ab03dc6bf32109799c9a4f514a8158300a` ("Add h=L spread near-periodic
boundary note (#506 M2)").

Audited files:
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

**PASS (with minor repairs R-SPCHL-1..R-SPCHL-3).**

The note correctly isolates the h=L near-periodic direct-correlation
boundary left by the audited correlation note. Its boundary summary is
consistent with the existing correlation note and its audit; the explicit
two-defect unique-lag witness family and the restricted constant-certificate
sufficient condition are mathematically justified and clearly labeled. The
verifier passes and is non-vacuous. No closure claim and no scope drift.

## Checklist

### 1. h=L boundary/obstruction correctness and consistency

- **Correlation-note summary (section A), PASS.** Items 1-6 match the audited
  source (`spread-nearperiodic-correlation-506.md`, audited PASS with
  R-SPCA-1..R-SPCA-4): Lemma 1 unbiased per-lag `O(L)` statistic
  (`E[X_d|R]=c_P(d)`), Corollary 1a `O(kL)` k-lag vector, Lemma 2 exact null
  variance (`L*s0^2` non-half lag, `2L*s0^2` half lag), Proposition 3
  direct-route SNR/coverage obstruction (Gaussian-surrogate threshold, route
  obstruction only), the `L=11, P={0,3}` fixed-lag counterexample, and Lemma 4
  noise-pair density `E[Z(Z-1)] >= L^2/400-L/400`. The note correctly carries
  the route-obstruction / no-word-RAM-lower-bound caveat.
- **`spread-shift-direct-506.md` absence claim, PASS.** The note states this
  requested file was not present in the checkout and therefore builds on the
  correlation note and list-completeness map only. Confirmed absent from the
  target commit tree and from `origin/optimal-noisy` (`git ls-tree`/path
  search; no such file).
- **Boundary statement (section B), PASS.** The certified/obstructed/open split
  is consistent with correlation note section 5 and the correlation audit:
  per-lag moment-level certificate is certified; whole-profile direct per-lag
  certification under the #506 read budget is obstructed by Proposition 3 (route
  only, Gaussian-surrogate threshold); non-enumerative all-lag `O(L)`-per-read
  statistic/certifier, finite-sample non-surrogate certificate, word-RAM lower
  bound, FFT/sub-quadratic method, and milestone 2 remain open.
- **List-completeness-map consistency, PASS (context only).** The note's
  judgement that the correlation route addresses a spread near-constant defect
  profile, not the whole `R0` near-periodic class, is consistent with the
  audited LC map row `R0, L>=400, D(S) < tau_0(L)` (open near-periodic
  full-length truths). This is used as context, not as a closure claim.

### 2. Sufficient condition / finite witness family

- **Lemma C1 (unique-lag profile), PASS.** For `P_{L,d0}={0,d0}`, `0+d=d0`
  gives `d=d0` and `d0+d==0 (mod L)` gives `d=-d0`; no other translate lands on
  a defect. Hence `c(d0)=c(L-d0)=1` and `c(d)=0` for other nonzero `d`.
  Correct for odd `L>=5`, `d0 in D_u(L)={1,...,(L-1)/2}`.
- **Corollary C2 (fixed direct lag misses family), PASS.** By Lemma 1 of the
  correlation note, `E[X_d|R,S]=c_P(d)`. Therefore fixed `d` gives mean 0 on
  both `a^L` and `S_{L,d0}` when `d0 notin {d,L-d}`, while `X_{d0}` has mean 1
  on `S_{L,d0}`. The note correctly restricts this to an expectation-level
  obstruction and points to variance/SNR for finite-sample separation.
- **Corollary C3 (restricted constant-certificate sufficient condition), PASS
  with labeling.** Correctly labeled "proved at expectation/profile level;
  finite-sample certificate open". The hypothesis is explicit (constant-size
  `D` known a priori to contain the true unique lag `d0` up to sign), and the
  note explicitly disclaims supplying `D` from reads, giving a finite-sample
  decision rule, or closing the unrestricted h=L near-periodic case. This is a
  restricted sufficient condition, not a closure.
- **Family regime note, PASS.** `f=2 <= L/8` iff `L>=16`; the note states this
  conditionally ("lies in the spread near-periodic regime when..."). The
  smaller odd-L instances remain valid two-defect witnesses but are not claimed
  to satisfy the `f<=L/8` spread-regime condition.

### 3. Verifier

PASS (non-vacuous).

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL.py` -> `OK`
  (exit 0).
- Mutation: same command with `--mutate` -> `FAIL` / `AssertionError` (exit 1),
  after flipping the large-L direct-route obstruction assertion
  (`assert float(1) >= k_needed` at `L=10^7+19`).
- The script is stdlib-only and runs under `python3 -I`.
- Non-vacuity/scope:
  - `check_constants`: exact `Fraction` identities for `P_BG,P_DEF,A,B,S0,S1`.
  - `check_unique_lag_profile`: exact algebraic/profile check of Lemma C1 for
    `L in {5,7,11,17,31,401}` and all `d0 in D_u(L)`.
  - `check_fixed_lag_miss_family`: exhaustive channel enumeration over all
    `2^L` binary mark vectors for `L=11` and `L=7`, confirming
    `E[X_d]=c_P(d)` and the fixed-lag miss / null-mean equality.
  - `check_constant_certificate_sufficient_condition`: exact profile-level
    witness for `L=17, D={2,5,7}, d0=5`.
  - `check_direct_route_obstruction_arithmetic`: concrete arithmetic for the
    Proposition 3 formula at `L=401` (small-L non-active obstruction, but
    `m_u*L` vs `L` cost) and `L=10^7+19` (fixed `k=1` far below need). This
    check uses `float`/`log` for the threshold arithmetic.

### 4. Scope/claims

PASS. The note is labeled "research note; not audited; not Lean-checked" and
states "No leaf label is changed and milestone 2 is not claimed". It keeps
source facts, proved algebra, surrogate-threshold reading, numerical
instances, and judgement separate. It does not claim a general lower bound,
does not claim a word-RAM lower bound, does not claim an `O(L)`-per-read
all-lag certificate, and does not consider other noise rates.

### 5. Docs check

`python3 scripts/check-research-docs.py` passes on the target branch and on
this audit branch (see Evidence).

## Repairs

- **R-SPCHL-1 (minor, evidence wording):** The note says "The verifier checks
  the following instances exactly by exhaustive channel enumeration / exact
  arithmetic..." and includes `L=401, d0 in {1,2,200}` in that list. The
  L=401 case is not exhaustively channel-enumerated (2^401 outcomes); it is
  checked algebraically for the unique-lag profile and by cost/arithmetic for
  the obstruction formula. Reword to distinguish exhaustive small-channel
  enumeration (`L=7,11`) from exact algebraic/profile and arithmetic checks
  (`L=17,31,401` etc.).
- **R-SPCHL-2 (minor, evidence wording):** The blanket "exact `Fraction`
  arithmetic / exhaustive small-channel enumeration" claim is slightly
  overstated because `check_direct_route_obstruction_arithmetic` uses
  `float`/`math.log` for the SNR threshold/comparison. The relevant equalities
  are still exact and the numeric comparison is safe at the stated scale;
  qualify the wording.
- **R-SPCHL-3 (minor, clarity):** In Corollary C2, "same as null expectation
  for this lag" is correct at mean level; adding "at expectation level" in that
  sentence (in addition to the existing parenthetical) would prevent a
  finite-sample misreading.

## Evidence

- Source audited: `origin/research/spread-nearperiodic-hL-506` @
  `5b7e31ab03dc6bf32109799c9a4f514a8158300a`.
- Target-branch docs check: `python3 scripts/check-research-docs.py` -> `OK`
  (run in a detached temp worktree of the target commit).
- Verifier: `python3 -I docs/research/verify_506_spread_nearperiodic_hL.py`
  -> `verify_506_spread_nearperiodic_hL: OK` (exit 0).
- Mutation: same command with `--mutate` -> `AssertionError` (exit 1).
- Audit-branch docs check: `python3 scripts/check-research-docs.py` -> `OK`.
- Consistency cross-checks: correlation note Proposition 3/Lemma 1-2/Lemma 4
  and correlation audit R-SPCA-1..R-SPCA-4; LC map R0 near-periodic row;
  absence of `docs/research/spread-shift-direct-506.md` confirmed.

## Non-claims

This audit does not claim milestone 2 closure, no general lower bound, no
word-RAM lower bound beyond the stated direct-per-lag route obstruction, no
finite-sample all-lag certificate, and no other noise rate.
