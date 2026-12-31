# Audit: h=L spread near-periodic min-gap obstruction note (#506 M2)

Status: independent audit note. 2026-12-31.

Target (audited commit, not modified by this audit):
`spread_nearperiodic_followup3_506` @
`3f7ac7730b0f3e22000eff415da3b795be08e928` ("Add h=L min-gap obstruction
note/verifier for #506 M2").

Audited files:
- `docs/research/spread-nearperiodic-mingap-obstruction-506.md`
- `docs/research/verify_506_spread_nearperiodic_mingap_obstruction.py`

Scope lock (checked, unchanged): exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates. No milestone closure claim.

## Verdict

**PASS.**

The note's claims are mathematically defensible for the stated `h=L`
two-defect spread near-periodic boundary. The min-gap statistic is correctly
defined and O(L)-per-read; the noiseless two-defect identity is exact; the
adjacency expectation formula is correct; the d0-independence obstruction for
non-adjacent lags is correctly proved at the A_1 expectation level; the
reported L=9 exhaustive min-gap probabilities are exact; and the note keeps
the result scoped as an obstruction/boundary statement (no M2 closure, no
all-lag certifier, no exclusion of other non-quadratic O(L) statistics).

## Checklist

### 1. Setup / constants

- **PASS.** DNA alphabet size 4, symmetric substitution `epsilon=1/20`:
  `p_bg = P(mark|bg) = epsilon = 1/20`, `p_def = P(mark|def) = 1-epsilon/3 = 59/60`.
  Matches the correlation/hL notes (`1/20`, `59/60`).
- **PASS.** `A_1(z)=sum_{j in Z_L} z_j z_{j+1}` counts cyclic adjacent marked
  pairs. For `L>=2`, `g_min(z) <= 1` iff `A_1(z) >= 1` (the L=1 edge case is
  outside the note's `L>=5` scope and is not used).

### 2. Lemma 1 (cost / noiseless identity)

- **PASS.** One scan over the read gives `g_min` in O(L) word-RAM work with
  O(1) extra words beyond the mark/position scan (first/previous/current/min).
  This is a standard linear scan; no hidden quadratic step.
- **PASS.** For a noiseless read from `S_{L,d0}` (`z_0=z_{d0}=1`, others 0),
  the only two cyclic gaps are `d0` and `L-d0`, so `g_min=min(d0,L-d0)`.
  The note correctly states this is the undirected defect lag.

### 3. Lemma 2 (adjacency expectation / d0-independence)

- **PASS.** Conditional on genome/read placement, marks are independent across
  positions and `E[z_j z_{j+1}]=q_j q_{j+1}`, so `E[A_1]=sum_j q_j q_{j+1}`.
- **PASS (null).** `f=0 => E[A_1]=L*p_bg^2=L/400`.
- **PASS (non-adjacent two-defect).** For `P={0,d0}`, `d0 notin {1,L-1}`,
  exactly 4 cyclic adjacencies touch a defect (two at 0, two at d0), all
  bg-defect, and the remaining `L-4` are bg-bg. Hence
  `E[A_1]=(L-4)*p_bg^2 + 4*p_bg*p_def = L/400 + 14/75`, since
  `4*p_bg*(p_def-p_bg)=4*(1/20)*(14/15)=14/75`.
- **PASS (adjacent two-defect).** For `d0 in {1,L-1}`, adjacencies are one
  defect-defect, two defect-bg, `L-3` bg-bg, giving
  `E[A_1]=(L-3)*p_bg^2 + 2*p_bg*p_def + p_def^2`.
- **PASS (obstruction).** The non-adjacent shift `14/75` is independent of `L`
  and of `d0`; therefore `A_1` expectation cannot distinguish non-adjacent
  defect lags. The note correctly limits this claim to the `A_1` expectation
  level and treats min-gap probabilities as a finite exhaustive witness.

### 4. Lemma 3 / finite witness

- **PASS.** `E[A_1|null]=L/400` gives 1 at `L=400` and 10 at `L=4000`; the
  defect shift is constant `14/75 ~= 0.1867`, so defect-vs-null shift is O(1)
  while the null floor is Theta(L).
- **PASS (exact L=9 witness).** Independent exhaustive enumeration over all
  `2^9` mark vectors with exact `Fraction` channel probabilities confirms the
  note's values:
  - null `P(g_min<=1)=5446018289/256000000000 ~= 0.02127350894140625`;
  - `d0=2`: `113206779043/768000000000 ~= 0.14740466021223958`;
  - `d0=3`: `47773510881/256000000000 ~= 0.18661527687890625`;
  - `d0=4`: `425659633129/2304000000000 ~= 0.18474810465668404`.
  The note's qualitative reading is defensible: all three non-adjacent values
  are the same noise-floor order and far above null, while the noiseless
  min-gap would separate lags 2/3/4. The small L=9 differences are real (the
  min-gap event is nonlinear) and are not presented as a usable d0
  identification signal.

### 5. Scope / non-overclaim

- **PASS.** The note states "not audited; not Lean-checked" (self-status at
  authoring time), labels claims, and does not claim M2 closure, an all-lag
  certifier, a word-RAM lower bound, or exclusion of other non-quadratic O(L)
  statistics. It frames the result as a concrete cheap-statistic obstruction.

## Verifier audit

Original verifier:
`python3 -I docs/research/verify_506_spread_nearperiodic_mingap_obstruction.py`
passes (`verify_506_spread_nearperiodic_mingap_obstruction: OK`).
`--mutate` exits 1 (assertion failure on the synthetic d0-independence flip).

Audit notes on the original verifier:
- It checks min-gap computation, noiseless identity, the A_1 expectation
  formula, exhaustive small-L A_1 expectations/probability mass, d0
  independence, and noise-floor scaling. Core formula claims are covered.
- Minor gap: it does not pin the four exact L=9 `P(g_min<=1)` values reported
  in the note (it computes them but only asserts nonnegativity). This audit's
  independent verifier pins those exact fractions.
- The `--mutate` path is synthetic but functional (exits 1).

Independent audit verifier:
`python3 -I docs/research/verify_506_spread_nearperiodic_mingap_obstruction_audit.py`
passes (`verify_506_spread_nearperiodic_mingap_obstruction_audit: OK`).
`--mutate` exits 1.

## Evidence

- `cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/spread_nearperiodic_followup3_506 && python3 -I docs/research/verify_506_spread_nearperiodic_mingap_obstruction.py`
- `cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/spread_nearperiodic_followup3_506 && python3 -I docs/research/verify_506_spread_nearperiodic_mingap_obstruction.py --mutate` (exit 1)
- `python3 -I docs/research/verify_506_spread_nearperiodic_mingap_obstruction_audit.py`
- `python3 -I docs/research/verify_506_spread_nearperiodic_mingap_obstruction_audit.py --mutate` (exit 1)
- `python3 scripts/check-research-docs.py`

## Residual risk

- The obstruction is for the min-gap/adjacency (A_1) statistic only. It does
  not rule out other O(L)-per-read non-quadratic statistics, nor does it give
  a positive all-lag certifier.
- The finite-sample min-gap probability differences at small L are real but
  not analyzed as a usable signal; the proved obstruction is the A_1
  expectation identity across non-adjacent d0.
- No M2 closure.
