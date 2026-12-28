# Independent audit: spread-nearl2-506.md (#506, milestone 2)

Audit target: `docs/research/spread-nearl2-506.md`
Target verifier: `docs/research/verify_506_spread_nearl2.py`
Audit branch: `research/506-s51-m2spreadnearl2audit-20261228`
Base: `origin/optimal-noisy` at `8af1f3b8b1bc20ca8fa1015224b3ca69bf6da125`
Target commit brought in by cherry-pick: `03761b6778d93202637f66a1f1bbe52aaaec2947`
Scope lock: `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2,
exactly `epsilon = 1/20`).

This audit does not claim milestone 2 completion. Source facts, finite
computations, proofs and judgements are kept distinct.

## Per-item verdicts

### 1. Lemma SLV — PASS with repairs (R-SNL2-1)

The variance identity itself is correct: `Var(X_d) = L*s0^2` when
`2d != 0 mod L`, and `2*L*s0^2` when `2d = 0 mod L`. Independent
enumeration for `L in {5,6,7,8,9,10,11,12}` and all `1 <= d < L` gives zero
mismatches. The original Lemma SLV in `spread-nearl-506.md` has the same case
split.

The target note's wording was inaccurate: it said "for odd `L`" while retaining
the `2d = 0 mod L` case, which has no solution for odd `L`. The verifier covers
this correctly by an odd-`L` block plus a separate even half-lag block. The
claimed epistemic class `[proved]` for the checked ranges matches the
enumeration: odd `L in {5,7,9,11}` and even half-lags `L in {6,8,10,12}`.

Repair R-SNL2-1 corrects the note to the general `L` case split and notes that
odd `L` always has `L*s0^2`.

### 2. Lemma ALV — PASS with repairs (R-SNL2-2)

The formula `Var(sum_{d in D} X_d) = L*s0^2*(M + q + 2p)` and the bounds
`M <= M + q + 2p <= 2M` were verified by exhaustive subset enumeration for
`L in {5,6,7,8,9,10}` (up to `2^9 = 512` subsets per `L`), with zero
mismatches against a direct covariance expansion. The definitions are correct:
`p` counts unordered complementary pairs `{d,-d}` with `d != -d`, and `q` is
the self-paired half-lag indicator for even `L`.

The original verifier only exercised odd `L`, so `q` and the self-paired
`2*L*s0^2` diagonal were not covered. Repair R-SNL2-2 extends
`check_alv_exact` to `L in {5,6,7,8,9,10}`. The mutation branch for ALV was
vacuous as shipped (it selected a subset with `p = 0`); repair R-SNL2-3 selects
`D = {1, L-1}`, where `p = 1`.

### 3. Proposition CO — PASS

Independent recomputation confirms every numerical claim for
`L in {400, 401, 262147}` with `u = 3`:

- `snr = (u + ln L)/(2*L*s0^2) < 2*ln L = thr` for all three `L`;
- shortfall factor `L*ln L/(u + ln L) > 1`;
- ratio `thr/snr > 1`;
- union bound `L*P(N(0,1) > sqrt(2*ln L)) < 0.2`.

The work comparison at `L = 400` also holds:
`L^3 = 64,000,000 > 12,949,200 = (L*(u+ln L)+1)*L*ceil(log2 L)`.

The note does not enumerate the representative `L` values; the audit records
them as `{400, 401, 262147}`.

### 4. Constants — PASS

Exact arithmetic verified:

- `s0 = 171/3136`;
- `2/s0^2 = 19668992/29241 = 672.6511405218699`;
- `1/s0^2 = 9834496/29241 = 336.32557026093497`.

`s0` is the per-position variance (second moment) of `chi` on the background
letter, consistent with the channel moments in `spread-near-constant-proposer-506.md`.
No claim beyond these finite/exact constants is made.

### 5. Verifier — PASS with repairs (R-SNL2-3)

- `python3 -I docs/research/verify_506_spread_nearl2.py` prints
  `OK: spread-nearl2 exact checks passed` and exits 0.
- `python3 -I docs/research/verify_506_spread_nearl2.py --mutate` exits 1.
- Every check is non-vacuous and fatal: all five check functions fail when
  mutated individually. Eleven additional direct statement-level mutations
  (SLV even-lag theory and bound, ALV formula/p-bound/self-paired term, CO
  claim/factor/ratio/union bound, constant, work comparison) all exit nonzero.
- Checks use exact `Fraction` arithmetic for SLV/ALV/constants; CO and work
  checks use exact arithmetic where possible and fatal inequalities otherwise.
  No substring matching is used.

Repairs made the shipped mutation branches non-vacuous: odd SLV now flips
`L*s0^2` to `2*L*s0^2`; ALV now uses `D = {1, L-1}` with `p = 1`; constants
now compare against a wrong value.

### 6. Scope, ledger and documentation — PASS

- No closure, milestone-2 completion, or Lean claim appears in the note.
- Branch name is `research/506-s51-m2spreadnearl2audit-20261228`, based on
  `origin/optimal-noisy`.
- Local links in the note resolve (`spread-nearl-506.md`,
  `joint-input-linear-goal-506.md`, `verify_506_spread_nearl2.py`).
- `python3 scripts/check-research-docs.py` passes.
- `python3 -I docs/research/verify_506_m2_gap_map.py` passes (1844 checks).
- The target commit was brought in by a clean cherry-pick; only the two target
  files plus this audit note and the repaired target files are changed.

## Repairs applied

- **R-SNL2-1 (2026-12-28):** Lemma SLV wording corrected to the general `L`
  case split; odd `L` has no self-paired lag.
- **R-SNL2-2 (2026-12-28):** `check_alv_exact` extended to even
  `L in {6,8,10}` to exercise `q` and the self-paired term.
- **R-SNL2-3 (2026-12-28):** non-vacuous mutation branches and exact constant
  checks in `verify_506_spread_nearl2.py`.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearl2.py` -> `OK` (exit 0).
- `python3 -I docs/research/verify_506_spread_nearl2.py --mutate` -> exit 1.
- Independent enumerations: SLV `L = 5..12`; ALV exhaustive subsets
  `L = 5..10`; CO values above; constants exact.
- `python3 scripts/check-research-docs.py` -> pass.
- `python3 -I docs/research/verify_506_m2_gap_map.py` -> pass.

## Ledger

**Question.** Do the spread-nearl2 note's SLV/ALV statements, Proposition CO
constants, and verifier withstand independent audit, and can the verifier's
mutation mode genuinely detect statement-level errors?

**Result.** Yes after small repairs. Lemma SLV's identity is correct; the note's
odd-`L` wording was corrected. Lemma ALV's formula and bounds are correct and
are now checked for even `L` as well. Proposition CO's numerical claims and
constants pass independent recomputation. The verifier passes default and
mutation modes; its mutation branches were made non-vacuous and its constants
were made exact.

**Epistemic class.** `[proved]` finite exact checks for SLV and ALV in the
checked ranges; `[numerical]` Proposition CO representative constants and
shortfall factors. No general lower bound, closure claim, or Lean claim.

**Assumptions.** #506 scope lock; exactly `epsilon = 1/20`; primitive circular
singleton own-length `L`-spectrum fibre truths; `h = L`; `n` iid uniform-start
oriented reads of common length `L`; estimator receives neither `h` nor `B`;
worst-case word-RAM `O(nL)`.

**Evidence.** This audit; repaired `docs/research/spread-nearl2-506.md`;
`docs/research/verify_506_spread_nearl2.py`; `docs/research/spread-nearl-506.md`;
`docs/research/joint-input-linear-goal-506.md`.

**Failed approaches.** The shipped mutation mode was not a genuine
statement-level detector as written: the ALV mutation selected a subset with
`p = 0`, the odd SLV mutation was a no-op, and the constants mutation was too
tight but passed due to exact floating-point equality. These were repaired.

**Recommended next packet.** Either extend the structural near-L route with the
audited SLV/ALV constants, or record the obstruction; no milestone-2 completion
or Lean claim is justified by this packet.

**Branch and commit.** `research/506-s51-m2spreadnearl2audit-20261228`
(signed commit, pushed, `git ls-remote` to be verified).

Overall for merge into `optimal-noisy`: **PASS with repairs R-SNL2-1..R-SNL2-3 (applied)**
