# Independent audit: bal-two-meters-506.md (BAL pair meter and TWO weighted multi-run meter synthesis; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** `docs/research/bal-two-meters-506.md` and
`docs/research/verify_506_bal_two_meters.py` on `origin/optimal-noisy`
(at `1fe7df28`), independently audited in worktree
`baltwometers-audit` on branch
`research/506-s51-baltwometersaudit-20261225`.
Audited against `origin/optimal-noisy` and the imported, audited results it
cites: [bal-meter-506.md](bal-meter-506.md) (PASS with R-BALM-1; ledger
staleness R-BALM-2 corrected here),
[two-meter-506.md](two-meter-506.md) (PASS with R-2M-1, R-2M-2),
[highp-witness-506.md](highp-witness-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md) (PASS),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
(PASS with R-MD-1..R-MD-5),
[periodic-run-counts-506.md](periodic-run-counts-506.md) (PASS with
R-PR-1..R-PR-5), and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Verdict

**PASS with repairs R-BT-1 (applied) and R-BT-2 (applied to the imported
bal-meter source).** The synthesis note is correct and scoped: the residual
Boolean decomposition (Lemma RES) is verified; the BAL witness arithmetic,
pair counts, and `Bpair(AA) = 2,025,514,118,961` are verified; the TWO
witness arithmetic (`D_{C-G} = -20`, `D_{C-T} = -6`, `D_A = 8`,
`L' = 999`, `Nbad = 2296`, WM(5) for `v^(C-G)` and `v^(A)`) is verified;
the HIGH-P witness parameters (`h = 5100`, `|P| = 300`, `p_R = 249`,
`p_high = 499`, `dmin = 149`, `tau_LW = 223`, `tier = 289`,
`2L/5 - 1 = 399`, low-threshold `J = 0` with (R1) failing, high-threshold
member of `H_RR+` with (R7)) are verified; all local links resolve. The
note makes no closure, lower-bound, or milestone-2 claim. R-BT-1 qualifies
the epistemic status of Lemma WM (generic statistic model; the 5%
instantiation is open). R-BT-2 removes a stale Bernstein number from the
imported bal-meter ledger. Non-blocking inherited notes are listed in
§5.

## 1. Statement / proof / obstruction correct and scoped — PASS with repairs

*Scope.* The note is explicitly scoped to #506 / exactly `epsilon = 1/20`,
uses only the imported definitions of the cited audited notes, does not
consider other noise rates, does not add an `XREP-RM` branch or leaf
label, and does not claim a lower bound or milestone completion. In
scope.

*Lemma RES (§5, imported from
[xreprm-remaining-506.md](xreprm-remaining-506.md)).* The Boolean
decomposition `D_RM \ H_RM = R_struct ∪ R_meter` with
`R_meter = R_BAL ∪ R_TWO` under `Common` and `J >= 1, not (R4), not (L*)`
is verified by block [A] of the verifier (all 16 truth-table rows plus the
`J`/absent-letter split). The note's statement matches. Correct.

*Residual membership (§5).* `R_struct` contains `SHADOW` (fails (R3M) and
also (R1)), `SAMECTX` (fails (R1)), `HIGH-P` (fails (R1) at the low
threshold, period in `(p_R(L), L/2]`), and the open side conditions (R5),
(R6+); `MED` is correctly excluded because it is listed by the `s`/`m`
branches (medium-and-dominant-runs-506.md §6, Table). `R_BAL` and `R_TWO`
are correctly characterised. Correct.

*BAL block (§2).* Matches [bal-meter-506.md](bal-meter-506.md): `BAL =
(AC)^2475 + 25 A + 25 C` shuffled (`Random(50656)`), `L = 1000`,
`h = 5000`, `J = 1`, `P_1 = AC`, `Omega = 57.1 > 23`; single-letter
meters fail (`delta_A = delta_C = 0`); pair counts
`f_AA = f_CC = 13`, `f_AC = f_CA = 2487`, `n_AA = n_CC = 0`,
`delta_AA = delta_CC = 26 != 0`, so route A for pairs applies to `AA`/`CC`.
`Bpair(AA) = 2,025,514,118,961` (~`2.03 x 10^12`), far above the
`c_B h^4/L` budget. Proposition BAL-OB (pair-balance forces pure
alternation for `J = 1`, `p = 2`, alphabet `{a,b}`; BAL is not
pair-balanced) is correctly restated. Correct.

*TWO block (§3).* Matches [two-meter-506.md](two-meter-506.md): Lemma WM
winding-invariant decomposition, mean/variance, common-period cancellation,
reciprocal margin; Proposition WM-COST read-cost shape; Proposition TWO-WM
with winding-invariant equations `v_0 + v_A = 0`,
`3 v_0 + v_C + v_G + v_T = 0`, solution space
`{(a, -a, b, c, -3a-b-c)}`, concrete weights with
`D_{C-G} = -20`, `D_{C-T} = -6`, `D_A = 8`, `L' = 999`,
`Nbad = 2296`, WM(5) passing for `v^(C-G)` and `v^(A)`; obstructions
O-TWO-LCM (`lcm(101, 103) = 10403`) and O-TWO-BAL. Correct.

*HIGH-P block (§4).* Matches [highp-witness-506.md](highp-witness-506.md)
and [periodic-run-counts-506.md](periodic-run-counts-506.md) §8:
construction, `P` primitive, `S in C_506(1000)`, `p_R = 249`,
`p_high = 499`, period `300` in `(249, 499]`, `dmin = 149` at shift `300`,
`tau_LW = 223`, `tier = 289`, `2L/5 - 1 = 399`, hence outside
`H_LW`/`H_gamma3`/`W_band`; low threshold `J = 0` with (R1) failing;
high threshold member of `H_RR+` with (R7), `J = 1`, one class of period
`300`. Correct.

*R-BT-1 (moderate, applied).* The note listed Lemma WM among [proved]
results and quoted its mean/variance formulas without qualifying the
statistic model. The imported two-meter note has an open moderate repair
R-2M-1: its coefficients `q0 = 19/144`, `K - q0 = 17/36` describe a
raw-indicator model, not the project's 5% inverse-channel model (which has
`q0 = 0`, `K - q0 = 1` under Lemma S). The repair qualifies the
epistemic class and assumptions of bal-two-meters-506.md: Lemma WM is
proved for a generic bounded statistic with the stated moment form; the
winding-invariant identities, `D_v` values, lcm/Nbad facts, and the WM(5)
spatial condition are model-independent and are unaffected. Applied to
bal-two-meters-506.md (§"What this note does not claim" and the
Ledger/Assumptions).

*R-BT-2 (low, applied to imported source).* [bal-meter-506.md](bal-meter-506.md)'s
Ledger retained the pre-repair Bernstein number `688,763,581,569`
(~`6.89 x 10^11`) while its body §2(3) and verifier use the corrected
`2,025,514,118,961` (~`2.03 x 10^12`) after R-BALM-1.
bal-two-meters cites only the corrected number and is internally
consistent; the stale ledger line in the imported source is corrected to
the verified value. Applied to bal-meter-506.md.

*Non-claims (§6).* The note states no closure of BAL, TWO, SHADOW,
SAMECTX, (R5), (R6+), `h == L`, or high-period instances; no new
proposer, family-size count, or change to `c_RM`; no claim that the BAL
pair meter closes BAL at budget or yields an XREP-RM branch; no claim
that Lemma WM closes any `J >= 2` case beyond witness arithmetic; no Lean
proof; no milestone-2 completion claim. Correct.

## 2. Verifier rerun + `--mutate` — PASS

Reran from scratch in this worktree on the repaired note:

- `python3 -I docs/research/verify_506_bal_two_meters.py`
  -> `OK: 347 checks passed (blocks A B C H L)`, exit 0.
- `python3 -I docs/research/verify_506_bal_two_meters.py --mutate`
  -> `MUTATE: 5/5 mutations caught`, exit 1.

Block [A] checks the Boolean residual decomposition (all 16 truth-table
rows plus the `J`/absent-letter split). Block [B] checks the BAL witness
construction, letter counts, `delta_b == 0`, cyclic pair counts,
`delta_AA = 26`, route-A applicability, `k_S = 38`, `G = 4914`,
`D' = 86`, `Omega > 23` and its numeric value, and `Bpair`-related
identities. Block [C] checks the TWO witness construction, letter counts,
the winding-invariant solution space (200 random triples), the `D_v`
values, `lcm(1, 3)`, the `999` common multiple, good/bad window counts
(`3704`/`2296`), the Vsp/WM(5) inequalities, and `lcm(101, 103)`.
Block [H] checks the HIGH-P construction, primitivity, `p_R = 249`,
`p_high = 499`, period range, `k_S = 38`, `dmin = 149` at shift `300`,
low/high-threshold classification, `r7`, class count/period, and the
outside-row thresholds. Block [L] checks that every relative markdown link
in bal-two-meters-506.md resolves. Mutation coverage is 5/5 blocks. The
verifier is stdlib-only and reuses the audited periodic-run-counts and
highp-witness helpers.

## 3. Arithmetic checked — PASS

Independently recomputed (separate from the verifier code path where
noted):

- *BAL (seed 50656, `(AC)^2475 + 25 A + 25 C` shuffled):* `h = 5000`,
  `f_A = f_C = 2500`, `delta_A = delta_C = 0`; pair counts
  `AA = CC = 13`, `AC = CA = 2487` (sum 5000; row/column sums
  `2500`); `delta_AA = delta_CC = 26`, `delta_AC = delta_CA = -26`;
  `m = 2*floor((1000-1)/2) = 998`; precision
  `13/(3*5000^2) = 13/75,000,000`; `Bpair(AA) = 2,025,514,118,961`
  (leading term ~`2.01 x 10^12`), far above the
  `c_B h^4/L` budget. Verified by the bal-meter verifier
  (`OK: 1214 checks`).
- *TWO (seed 50657, `A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`):*
  `h = 6000`, counts `(4561, 471, 491, 477)`; `D_{C-G} = 471 - 491 =
  -20`, `D_{C-T} = 471 - 477 = -6`, `D_A = 6000 - 4561 - 3*477 = 8`;
  `L' = 999` (multiple of 1 and 3); good windows `3704`, bad `2296`;
  `L'*Vsp(C-G) ≈ 0.03214 <= 1600 = D_{C-G}^2*Vsig`,
  `L'*Vsp(A) ≈ 0.01457 <= 1024 = D_A^2*Vsig` (with
  `Vsig(C-G) = 4`, `Vsig(A) = 16`). `lcm(101, 103) = 10403 > 500`.
  Verified by the two-meter verifier (`OK: 1571 checks`).
  Independent check: `v^(C-T)` also satisfies the WM(5) sufficient
  condition (`L'*Vsp ≈ 0.00286 <= 144`), although neither the note nor
  its verifier claims this; recorded as a non-blocking observation (§5).
- *HIGH-P (seed 50642):* `h = 5100`, `|P| = 300`, `P` primitive,
  `p_R(1000) = 249`, `p_high(1000) = 499`, period `300` with
  `249 < 300 <= 499`, `dmin = 149` at shift `300`,
  `tau_LW(1000, 5100) = 223`, `tier(1000) = 289`,
  `2L/5 - 1 = 399`, so `149 < 223, 289, 399`; low threshold `J = 0`
  with (R1) failing; high threshold member of `H_RR+` with (R7), `J = 1`,
  one class of period `300`. Verified by the highp-witness verifier and
  block [H] of this verifier.
- *Links:* `python3 scripts/check-research-docs.py` reports
  "research documentation integrity checks passed" (no broken local links,
  no conflict markers).

## 4. No closure / milestone-2 claim — PASS

The note's status line states "Exact synthesis note (meter + high-period
case). No closure claim for milestone 2." and §6 lists explicit
non-claims. The Ledger states "No milestone-2 completion claim." No
overclaim, no new proposer, no family-size count, no change to `c_RM`,
and no Lean proof is asserted. The recommended next packet is three
sub-milestone items, each explicitly "below M2 closure." No closure or
milestone-2 claim found.

## 5. Inherited / non-blocking notes

- *R-2M-1 (moderate, inherited, partially qualified by R-BT-1):* the
  two-meter note's channel coefficients remain an open model question;
  bal-two-meters now states Lemma WM at the generic-statistic level. The
  winding-invariant identities, `D_v` values, lcm/Nbad facts, and WM(5)
  spatial condition are unaffected. Full resolution is a two-meter packet.
- *R-2M-2 (minor, inherited):* in two-meter-506.md, WM(5) ends with
  `< p/2 <= p_max/2` with undefined `p` (should be `p_max`), and the
  parenthetical "same coefficients as Lemma LM" was corrected to the
  notation's own coefficients. Not blocking.
- *R-BALM-note (minor, inherited):* PM defines `m` via a chosen period
  `p`; route A does not require `p | m`. Non-blocking clarification.
- *Verifier coverage gap (non-blocking):* the verifier checks WM(5) only
  for `v^(C-G)` and `v^(A)`; independent recomputation shows
  `v^(C-T)` also satisfies the sufficient condition. If the note or a
  later packet cites `v^(C-T)` as passing, it should add the check.
- *HIGH-P scope (non-blocking):* the note correctly states HIGH-P is a
  concrete witness, not a proof that all high-period truths are handled,
  and that periods above `L/2` are outside `D_RM(L)`'s run-window picture.
  No overclaim found.
- *Cosmetic (non-blocking):* `bal-meter-506.md`'s status line still reads
  "not audited" although an audit (`bal-meter-506-review.md`) exists and
  passed; cosmetic only.
- *Citation (non-blocking):* `bal-pair-witness2-506.md` (the follow-up
  run-rich combined-rarity witness) exists on its own branch and is not
  cited by the synthesis note; a future consolidated witness note may want
  to cite it. The synthesis note cites `bal-highp-synth-506.md` and
  `list-completeness-map-v2-506.md`, which are present on
  `origin/optimal-noisy`.

## Ledger

**Question.** HANDOVER priority 4 (small exact synthesis note for #506 M2):
audit the BAL pair meter and TWO weighted multi-run meter results as
synthesised in bal-two-meters-506.md (residual decomposition, BAL, TWO,
HIGH-P), verify all claims, check for errors, report PASS/FAIL with
repairs. No milestone-2 completion claim.

**Result.** PASS with repairs R-BT-1 (applied: Lemma WM epistemic
qualification) and R-BT-2 (applied to imported bal-meter ledger). All
numeric claims in bal-two-meters-506.md are verified by
verify_506_bal_two_meters.py (347 checks, 5/5 mutations caught) and by
independent recomputation; the residual decomposition, BAL/TWO/HIGH-P
witness arithmetic, and link targets all pass. No closure or
milestone-2 claim. Inherited non-blocking notes (R-2M-1, R-2M-2,
R-BALM-note, verifier coverage gap) are recorded in §5.

**Epistemic class.** [proved]: Lemma RES Boolean decomposition, Lemma
PM/BAL-OB, Lemma WM/O-TWO-LCM/O-TWO-BAL algebra (generic statistic
model), Proposition HI classification of HIGH-P. [numerical]: BAL/TWO/
HIGH-P witness arithmetic and finite checks. [judgement]: budget
interpretation, non-coverage remarks, inherited model qualification. No
closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited results of
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
[bal-meter-506.md](bal-meter-506.md), [two-meter-506.md](two-meter-506.md),
[highp-witness-506.md](highp-witness-506.md),
[periodic-run-counts-506.md](periodic-run-counts-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md); Lemma WM treated at
the generic-statistic level (R-2M-1 open).

**Evidence.** `python3 -I docs/research/verify_506_bal_two_meters.py`
(`OK: 347 checks passed (blocks A B C H L)`); `--mutate` catches 5/5;
`python3 -I docs/research/verify_506_bal_meter.py`
(`OK: 1214 checks`); `python3 -I docs/research/verify_506_two_meter.py`
(`OK: 1571 checks`); `python3 scripts/check-research-docs.py` passes;
independent recomputation of the C-T WM(5) condition.

**Failed approaches.** None (audit only); no new construction attempted.

**Recommended next packet.** (a) Resolve R-2M-1 by fixing the WM statistic
model for the #506 5% channel (inverse-channel `q0 = 0, K-q0 = 1` or a
justified raw-indicator variant) and re-running the TWO checks; (b) a
budget-feasible BAL pair/combined-pair statistic with explicit
certifiability; (c) a certifiable-`D_v`/Nbad-from-`G_S` criterion for
the TWO weighted meter. Each remains below M2 closure.

**Branch and commit.** `research/506-s51-baltwometersaudit-20261225`,
based on `origin/optimal-noisy`.