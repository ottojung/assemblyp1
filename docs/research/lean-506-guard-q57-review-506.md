# Review of q57: the gate from the read family, `Feasible5` and `n >= 2^200 N` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **independent review of the packet branch
`research/506-s50-leanq57-20261222` at `2dd1157f`** (base `295d2249`,
merged with `origin/optimal-noisy` `aaa2d3ed` in `2dd1157f`) on
`research/506-s50-leanq57chk-20261222`. It reviews
[Noisy5BLGuardGateFromSample.lean](../../AssemblyP1/Noisy5BLGuardGateFromSample.lean),
its eight registrations in [AssemblyP1.lean](../../AssemblyP1.lean), the note
[lean-506-guard-q57-506.md](lean-506-guard-q57-506.md), the verifier
[verify_506_guard_q57.py](verify_506_guard_q57.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md). q41-q56 and all earlier stages are
already reviewed and merged (the q56 review was merged as 420, PASS with
repairs R-Q56-1..4), and are not re-reviewed here except where q57 depends on
them. Exactly `epsilon = 1/20`; no other noise rate is considered. No
milestone completion, `(GUARD)`, Theorem SG/SP or general lower bound is
claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 3). This review changes no goal.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. The new module and registrations | **PASS** |
| 2. The gate derivation (sample bound to gate, `Nat.clog` minimality) | **PASS** |
| 3. The assumptions (`n >= 2^200 N`, `delta = 2^-u`, `u >= 3`, `B = L`) | **PASS with repairs** R-Q57-1 |
| 4. The lower bound and the obstruction witness | **PASS** |
| 5. What is not done (E43 not closed) | **PASS with repairs** R-Q57-1 |
| 6. The failed-approach record | **PASS** (the three records; one sentence repaired under R-Q57-1) |
| 7. The environment (root build) | **PASS** (root build does not complete from the prefix; module builds) |
| 8. Hypotheses, width and overflow | **PASS** (observations O1, O3) |
| 9. The note, gap map and verifier | **PASS with repairs** R-Q57-2..4 |

Repairs applied on this review branch:

* **R-Q57-1.** The packet said the general `B >= L` lower bound is "source
  import (I1) of the source note, not formalized" (module docstring, note
  Status, §0 rows (2)/(3), §3, `STATUS`, Ledger assumptions, failed
  approaches and next packet), and listed "the `B = L` case of the lower
  bound" as a remaining E43 input. This is false in the repository:
  `AssemblyP1.Noisy5LowerBoundAssembly.feasible5_NstarLB_le` proves
  `NstarLB B L delta <= n` for every `B >= L` and `Feasible5 B L n delta`
  (`0 < delta <= 1/8`), and `NstarLB`'s second component is exactly
  `10^-8 L (log2(1/delta) + ln L)`; `feasible5_mono` reduces any `B >= L` to
  `B = L`. Both were in the packet's stated base `295d2249` (the assembly was
  integrated by `5721380c`, its review by `1e903e53`). The claims now say
  this, in the note (all listed places), in the module docstring (a comment
  only: the declarations are unchanged) and in the E43 `STATUS`. I also
  checked the general-`B` step in Lean in a scratch file
  (`Feasible5 B L n (2^-u)` with `L ≤ B` gives
  `10^-8 L (u + ln L) ≤ n`); it is not added to the repository as a theorem.
* **R-Q57-2.** The E43 `AUDIT` still cited the q56 review and carried its
  `AUDIT-STATUS`. `AUDIT` now cites this review's Overall section and
  `AUDIT-STATUS` quotes its verdict; `NOTE` cites the q57 note §3 and
  `STATUS` is verbatim the (reviewed) q57 note `STATUS`.
  `verify_506_guard_q57.py` is re-pointed accordingly (`REVIEW`,
  `REVIEW_VERDICT`, the two check messages).
* **R-Q57-3.** Note repairs: the opening Status paragraph ended with
  `.****` (now `. **`); the base line now records `295d2249` at the packet
  commit and the merge to `aaa2d3ed`/`2dd1157f` (it said only `295d2249`);
  and the Ledger Assumptions now say plainly that the existence of a
  feasible `N` is not proved in the repository (`Nstar5` is defined
  conditionally, a uniform upper bound is milestone 2), so the gate
  theorems are conditional on `Feasible5`.
* **R-Q57-4.** Five prose facts that survived single-presence pins are now
  pinned: `kernel-checked two-defect lower bound`,
  `Build completed successfully (9373 jobs)`,
  `Noisy5LowerBoundAssembly.feasible5_NstarLB_le`, `` `feasible5_mono`
  reduces `` and `` `aaa2d3ed` in `2dd1157f` ``; and five phrases that occur
  more than once are pinned by exact multiplicity (`NOTE_COUNTS`), so a
  mutation of one occurrence is rejected. The packet verifier now prints
  `OK: 104 checks, 30 mutations rejected` (94/30 before).

No Lean statement was found wrong, so none was narrowed.

Observations, not repaired:

* **O1.** `hL : 2 ≤ L` and `hu : 3 ≤ u` in `gate_arg_le` and
  `gate_of_sample_bound_shift` are stronger than the arithmetic needs
  (`ceilLog2 L < 2 ln L + 1` holds for `L ≥ 1`, and the conversion holds for
  every `u` at `L ≥ 2`). They are the interface of the main theorem, where
  `hu` is needed for `delta ≤ 1/8`. Harmless.
* **O2.** "53 is the least shift" is exact for the constant-8 hypothesis
  `8 10^7 <= 2^c 10^-8` (`shift_fiftyTwo_not_enough` refutes `c = 52` for
  it). It is not the least `c` for the gate itself: `2^52 10^-8 L (u + ln L) <= n`
  still implies the gate, since `u + k + 3 <= 4.5 (u + ln L)` for `u >= 3`
  and `k < 2 ln L + 1`. The note's phrases are read as being about the
  sufficient condition.
* **O3.** The verifier pins statements, not proof terms (the build checks
  those); the declaration scan only sees declarations that start a line (the
  end-of-line case is caught by the keyword-completeness loop, a non-declaration
  insertion would not be); note prose is pinned by markers and multiplicity,
  not by hash.
* **O4.** `Feasible5 L L N (2^-u)` is not known to be inhabited in the
  repository, so `gate_of_feasible_sample` and `gateFacts_of_feasible_sample`
  are conditional (now stated in the note by R-Q57-3). The obstruction
  theorem, in contrast, is unconditional.

## 1. The new module and registrations

`Noisy5BLGuardGateFromSample` has 12 declarations: the eight registered
endpoints `ceilLog2_lt_two_log`, `gate_arg_le`, `gate_of_sample_bound`,
`gate_of_sample_bound_53`, `gate_of_feasible_sample`, `gate_of_nstar5`,
`gateFacts_of_feasible_sample`, `gate_not_implied_by_lower_alone`, and the
four helpers `eight_e15_le_two_pow`, `eight_e7_le`,
`shift_fiftyTwo_not_enough` and `gate_of_sample_bound_shift` (the last is the
core conversion; it is not registered, like the helper lemmas of q56). It is
imported by `AssemblyP1.lean` (line 87) and its eight `#print axioms` lines
are at `2483-2490`, in exactly the order of the note and of the verifier's
`REG_53`.

Each statement is the intended one, compared with the note's description
and with the source's use: `ceilLog2_lt_two_log` is `k < 2 ln L + 1`;
`gate_arg_le` is `u + k + 3 <= 8 (u + ln L)`; `gate_of_sample_bound[_53]`
converts `2^c 10^-8 L (u + ln L) <= n` into `gate L u n = true` for
`c = 200`/`53`; `gate_of_feasible_sample` derives the gate from
`Feasible5 L L N (2^-u)` and `2^200 N <= n`; `gate_of_nstar5` is the same at
`Nstar5` (with `hex` making the conditional existence visible);
`gateFacts_of_feasible_sample` adds `GateFacts n L u` through
`GateFacts.of_gate`; `gate_not_implied_by_lower_alone` is the existential
obstruction.

Rebuilt in this session against a `.lake` copied from
`/home/lubko/ap1-506/check` (config and build copied, read-only `packages`
symlinked), one Lake invocation with `LEAN_NUM_THREADS=1 LAKE_JOBS=1`, free
memory checked first (12.7 GB available): `Build completed successfully
(9373 jobs)` - the exact count the note reports. `lake env lean
-DwarningAsError=true AssemblyP1/Noisy5BLGuardGateFromSample.lean`
succeeds. `#print axioms` on the eight endpoints, with my own file and
`lake env lean`, prints for each of them exactly
`[propext, Classical.choice, Quot.sound]`; each list is a subset of the
three.

**Verdict: PASS.**

## 2. The gate derivation

Checked line by line with exact constants. The gate is
`10^7 L (u + ceilLog2 L + 3) <= n` (`gate` is `decide` of it,
`gate_eq_true_iff`).

* `ceilLog2_lt_two_log`: `k = Nat.clog 2 L`. By
  `Nat.pow_pred_clog_lt_self`, `2 ^ (k - 1) < L` (`k > 0` from `L > 1`).
  Taking `log`, `(k - 1) ln 2 < ln L`; with `ln 2 > 1/2`
  (`Real.log_two_gt_d9`), `(k - 1)/2 < ln L`, i.e. `k < 2 ln L + 1`.
* `gate_arg_le`: `u + k + 3 < u + 2 ln L + 4 <= 8 (u + ln L)` because
  `u >= 3` gives `4 <= 7u + 6 ln L` and `ln L >= 0` (`L >= 2`). This is the only
  use of `hL`, `hu`.
* `eight_e15_le_two_pow`/`eight_e7_le`: `8 10^15 <= 2^53` by `norm_num`,
  then monotone in `c`; dividing by `10^8` gives `8 10^7 <= 2^c 10^-8`.
  `shift_fiftyTwo_not_enough` shows the same inequality fails at `c = 52`
  (`2^52 < 8 10^15`).
* `gate_of_sample_bound_shift`: from `h` and `hc`,
  `10^7 L (u + k + 3) <= 10^7 L * 8 (u + ln L) = 8 10^7 L (u + ln L)
  <= 2^c 10^-8 L (u + ln L) <= n` (all factors nonnegative: `L >= 0`,
  `u + ln L >= 0`). The `Nat`-to-`Real` cast at the end is the only step
  that is not pure arithmetic; it is `exact_mod_cast` of the same inequality.
* `gate_of_feasible_sample`: `delta = (1/2)^u <= (1/2)^3 = 1/8` from
  `u >= 3`, so `feasible5_full_length_combined` applies and gives
  `10^-8 L (log2(1/delta) + ln L) <= N`; `log2(1/delta) = u` by
  `Real.log_inv`/`Real.log_pow`; then `2^200 N <= n` gives the hypothesis of
  `gate_of_sample_bound`.

No step is loose in a way that changes a constant: the `8` is the module's
own sufficient constant (the source note uses `3`), and `2^200` is far above
both. The `2^147..2^148` margin is exact:
`2^147 * 8 10^15 <= 2^200 < 2^148 * 8 10^15`.

**Verdict: PASS.**

## 3. The assumptions

Each is explicit in the statements:

* `n >= 2^200 N`: the hypothesis `hn` of `gate_of_feasible_sample`,
  `gate_of_nstar5`, `gateFacts_of_feasible_sample`, and as
  `2^200 10^-8 L (u + ln L) <= n` in `gate_of_sample_bound`.
* `delta = 2^-u`: the hypothesis `hN : Feasible5 L L N ((1 / 2 : ℝ) ^ u)`.
  This is a genuine restriction of the scope's `0 < delta <= 1/8` to powers of
  two; the general-`delta` (`2^205`) form is not covered and is named as
  future work.
* `u >= 3`: `hu`, used for `delta <= 1/8` and the conversion. `u >= 3` is
  equivalent to `delta <= 1/8`.
* `B = L`: `Feasible5 L L`. It is not a fundamental restriction (R-Q57-1):
  `feasible5_mono` reduces any `B >= L`, and
  `Noisy5LowerBoundAssembly.feasible5_NstarLB_le` already states the
  general-`B` lower bound. The packet's "general `B >= L` is import (I1)"
  label was wrong and is repaired.

**Verdict: PASS with repairs R-Q57-1.**

## 4. The lower bound

The statement used is
`AssemblyP1.Noisy5TwoDefectLower.feasible5_full_length_combined`:
for `L >= 2`, `n`, `delta` with `0 < delta <= 1/8` and
`Feasible5 L L n delta`,
`10^-8 L (log2(1/delta) + ln L) <= n`. It is exactly the note's
`10^-8 L (u + ln L) <= N` at `delta = 2^-u`, and it is the source's (I1)
item `N*(L,L,2^-u) >= 10^-8 L(u+lnL)` for `B = L`. The bound is not
strong enough by itself: `gate_not_implied_by_lower_alone` proves the
existential with witness `L = 2`, `u = 6`, `n = 1`, where
`10^-8 * 2 * (6 + ln 2) < 10^-8 * 14 <= 1` but
`gate 2 6 1 = false` (the gate needs `10^7 * 2 * 10 = 2 10^8`). The note
states this in the opposite direction from a claim that the lower bound
suffices ("The lower bound alone does not imply the gate"), and the module
`gate_of_sample_bound_shift` needs the extra `2^c` factor.

**Verdict: PASS.**

## 5. What is not done

E43 stays **OPEN**, stated in the note's opening Status, §3, the `STATUS`
line and the Ledger, and the gap-map label is `OPEN`. The remaining inputs
are exactly:

* the input layout `GuardIn20Pre50` (the guard's registers and low cells;
  prepared in the assembled runtime theorems);
* the sample-size choice `n >= 2^200 N` (an algorithm-design hypothesis,
  not a property of the read family);
* for the general real `delta`, the integer-exponent encoding
  `delta = 2^-u` (the `2^205` variant is not formalized).

After R-Q57-1 the lower bound is not in the list (it was wrongly listed).
No `(GUARD)`, Theorem SG/SP, general lower bound or milestone completion is
claimed.

**Verdict: PASS with repairs R-Q57-1.**

## 6. The failed-approach record

* The `L = 2`, `u = 6`, `n = 1` witness: accurate, it is the proof witness
  of `gate_not_implied_by_lower_alone` (`ceilLog2 2 = 1` is decided).
* The `ceilLog2 L <= L` non-uniformity: accurate. With only `k <= L` the
  conversion would need `L <= 7u + 8 ln L - 3`, false for large `L` (e.g.
  `L = 10^6`, `u = 3`: the gate side is about `10^6` against `8(3 + 13.8)`);
  the minimality `2^(k-1) < L` gives `k < 2 ln L + 1`, which is uniform.
* The apostrophe-named theorem: accurate. I reproduced the parser failure:
  with a `\b`-terminated regex, `theorem gate_of_sample_bound` matches
  `gate_of_sample_bound'` and extracts a signature starting at `'`, and the
  name `gate_of_sample_bound'` itself cannot be found; the verifier's
  `NAME_END` (`(?![A-Za-z0-9_'])`) fixes both. The theorem is
  `gate_of_sample_bound_shift`.
* One sentence in the same bullet ("The `B > L` lower bound and the `N*`
  definition for general `B` are not formalized") was inaccurate and is
  repaired under R-Q57-1.

**Verdict: PASS.**

## 7. The environment

The packet says the root `AssemblyP1.lean` cannot be built because the
prefix stops at `Noisy5BLGuardRAM21`. I checked: `Noisy5BLGuardRAM22.olean`
was indeed absent from the copied prefix (41 `Noisy5BLGuardRAM` oleans
present). I then tried `lake build AssemblyP1` once, in the foreground,
single-threaded (`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), free memory checked
first (12.7 GB available): it did **not complete in 20 minutes**; it was
rebuilding the missing `RAM22..` chain (41 to 97 `RAM` oleans and still
going) when I stopped it. No build process was left running. So the packet's
statement is confirmed in the practical sense: the root cannot be built here
without a long rebuild of the missing chain, which is far beyond this
packet. The module itself builds against the prefix (§1) and its endpoints'
axioms are checked.

**Verdict: PASS.**

## 8. Hypotheses, width and overflow

* Not stronger than needed: `gate_of_sample_bound_shift` takes `hc` as an
  explicit real inequality (not `c >= 53`), `gate_of_feasible_sample` takes
  exactly `Feasible5` plus the sample-size choice, and `gate_of_nstar5`
  takes `hex` explicitly. O1 records the mild redundancy of `hL`/`hu` in the
  conversion.
* Not vacuous: the implication `gate_of_sample_bound_shift` is real, and its
  hypotheses are jointly satisfiable (take `n` above the bound). The
  statistical hypothesis `Feasible5 L L N (2^-u)` is not known inhabited in
  the repository (O4), which is exactly why it stays an input. The
  obstruction theorem is unconditionally true.
* Width and overflow: the only machine-shaped intermediates are the gate's
  left side `10^7 * L * (u + ceilLog2 L + 3)` and the sample-size product
  `2^200 * N`, and both are bounded by `n`: the first by the gate, the second
  by `hn`; every prefix product is at most the final one because all factors
  are at least 1. GateFacts then gives `n <= Pw n L = 2 ^ (W n L)`
  (`W n L = Nat.log 2 (nL + L + 2) + 8 >= 35`, machine width
  `16 * W n L >= 560` bits). **The largest intermediate is
  `10^7 * L * (u + ceilLog2 L + 3)`, bounded by `n <= 2^(W n L)`**, so
  everything is below the machine width. The huge numerals `2^200`,
  `8 10^15`, `2^148` are mathematical constants of the `Nat`/`Real` proofs,
  not machine intermediates.

**Verdict: PASS.**

## 9. The note, gap map and verifier

The verifier pins by parsed statement, not by name or substring: it strips
comments, finds each declaration, extracts the binders-and-type part up to
the first top-level `:=`, normalizes whitespace and compares SHA-256 hashes;
it also runs a completeness scan over declaration keywords (so an
end-of-line declaration is caught), a duplicate-name check, exact
`EXPECT_SIG` statements for the eight endpoints, the ordered registration
list and the import, the E43 field structure and quotes, the exact note
constants and the line-by-line audit. The audit re-extracts the proof bodies
of `Noisy5BLGuardRAM50.e43_global_runsW1` and
`Noisy5BLGuardRAM52.e43_global_runsW52` and compares them after removing the
five documented blocks; I redid the comparison independently by token diff
and the only differences are exactly those five blocks (header `hfit` ->
`h18`; `b2Code_runs` -> `b2Code_runs_any`; the `hB2'` block; the `hSup4`
block; `e43_after_pre_runs` -> `e43_runsW52` with `Runs.seq hpre hguard`),
with every shared numeral unchanged.

Rerun here after the repairs: `OK: 104 checks, 30 mutations rejected`
(94 before). `python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 1522 gap-map checks passed` and
`python3 scripts/check-research-docs.py` prints
`research documentation integrity checks passed`.

Independent mutations
([verify_506_guard_q57_review.py](verify_506_guard_q57_review.py), a
separate harness importing the verifier and editing the real sources): 27
tried, 27 rejected after R-Q57-4 (21 statement, registration or gap-map
mutations and 6 note probes; 5 note probes survived before R-Q57-4). The
statement-level ones include: dropping `+ 1` from `ceilLog2 L < 2 ln L + 1`;
`8 10^15` to `7 10^15` and `53 <= c` to `52 <= c`; `2^52` to `2^53` in the
sharpness fact; `2^200` to `2^201` and `2^53` to `2^52` in the sample-bound
instances; `hn : 2^200 * N <= n` to `<= n + 1`; `N` to `N + 1` in
`Feasible5`; `Nstar5 L L` to `Nstar5 L (L + 1)`; `GateFacts n L u` to
`GateFacts n L (u + 1)`; `gate L u n = false` to `= true`; renaming
`gate_of_sample_bound_shift` to `gate_of_sample_bound'`; a registration
turned into `#check`; a duplicated registration; the E43 `STATUS` changed to
proved; the E43 `AUDIT` re-pointed; and a duplicate `STATUS` line.

The E43 entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and `STATUS`
line. After R-Q57-2, `AUDIT` cites this review and `AUDIT-STATUS` quotes its
verdict; `NOTE` cites the q57 note §3 and `STATUS` is verbatim the reviewed
q57 note `STATUS`. The label is `OPEN`.

**Verdict: PASS with repairs R-Q57-2..4.**

## Ledger

- **Question.** Is the q57 packet sound: is the guard's step-0 gate really
  derived from the read family (or the exact obstruction given), are the
  assumptions exact and honest, is the secondary audit of
  `e43_global_runsW52` against `e43_global_runsW1` correct, and are the
  module, registrations, note, verifier and E43 entry right?
- **Result.** Yes at the claimed scope, with four documentation and verifier
  repairs. Conditionally on `Feasible5 L L N (2^-u)` and the sample-size
  choice `n >= 2^200 N`, `gate L u n = true` and `GateFacts n L u` are
  proved; the conversion is kernel-checked with exact constants
  (`8 (u + ln L)`, `53` least for the constant-8 condition, margin
  `2^147..2^148` at `2^200`); the lower bound alone does not imply the gate
  (`L = 2`, `u = 6`, `n = 1`). E43 stays OPEN for the layout and the
  sample-size choice only: the lower bound is already general in `B`.
- **Epistemic class.** Independent review with an independent rebuild and
  kernel check, exact recomputation of every numeric claim, a redone
  line-by-line proof audit and a mutation search of the packet verifier. The
  cost arithmetic and the finite computations are evidence for the
  constants; the constants themselves are kernel-checked in the module.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; the q41-q56
  results as reviewed and merged; in the assembled statements
  `Feasible5 L L N (2^-u)` (whose existence is not proved here), the
  sample-size choice `n >= 2^200 N`, and the `GuardIn20Pre50` input layout.
- **Evidence.** [Noisy5BLGuardGateFromSample.lean](../../AssemblyP1/Noisy5BLGuardGateFromSample.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean) (lines
  2483-2490), [lean-506-guard-q57-506.md](lean-506-guard-q57-506.md),
  [verify_506_guard_q57.py](verify_506_guard_q57.py),
  [verify_506_guard_q57_review.py](verify_506_guard_q57_review.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  [Noisy5LowerBoundAssembly.lean](../../AssemblyP1/Noisy5LowerBoundAssembly.lean)
  (`feasible5_NstarLB_le`, `feasible5_mono`, `NstarLB`),
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`, and the module build
  (9373 jobs).
- **Failed approaches.** (a) The packet's general-`B` labelling was wrong
  (R-Q57-1): the general lower bound is already assembled in
  `Noisy5LowerBoundAssembly`, so "B = L remains an input" was not a real
  obstruction. (b) My first independent mutation of `eight_e15_le_two_pow`
  hit the proof body, not the statement, and survived - correctly, since the
  verifier checks statements and the build checks proofs; it was re-pointed
  to the statement. (c) Note prose survives single-presence pins when a
  phrase occurs twice; the multiplicity pins of R-Q57-4 close that for the
  five pinned phrases. Inherited from the packet: the `ceilLog2 L <= L`
  non-uniformity and the apostrophe name.
- **Recommended next packet.** Either formalize the layout `GuardIn20Pre50`
  construction (the last E43 input of the operational chain), or extend the
  two-defect lower bound itself to `B > L` and the general `delta` form
  (`2^205`) - the assembled statements already exist, so this strengthens
  the proof, not the interface.
- **Branch and commit.** `research/506-s50-leanq57chk-20261222`, based on
  `origin/research/506-s50-leanq57-20261222` (`2dd1157f`) merged with
  `origin/optimal-noisy` (`aaa2d3ed`). A `git merge-tree` of this branch
  into `origin/optimal-noisy` is clean.

## Overall

The q57 packet is sound and does what it targets. The gate is derived from
the read family with exact constants: from `Feasible5 L L N (2^-u)` the
kernel-checked two-defect bound gives `10^-8 L (u + ln L) <= N`, the
conversion `u + ceil(log2 L) + 3 <= 8 (u + ln L)` is proved by `Nat.clog`
minimality, `2^53 10^-8 >= 8 10^7 > 2^52 10^-8`, and with the sample-size
choice `n >= 2^200 N` the gate (and `GateFacts`) follows - while the lower
bound alone does not imply it (`L = 2`, `u = 6`, `n = 1`). The module builds
(9373 jobs), every endpoint's axioms are a subset of `[propext,
Classical.choice, Quot.sound]`, and the line-by-line audit of
`e43_global_runsW52` against `e43_global_runsW1` shows exactly the five
documented blocks and no numeral change. The one substantive repair is
R-Q57-1: the general `B >= L` lower bound is not a source import, it is
already proved in `Noisy5LowerBoundAssembly` (and `feasible5_mono` removes
the `B = L` restriction), so the remaining E43 inputs are only the layout
and the sample-size choice. The other repairs re-point the E43 audit pair,
fix two note slips and strengthen the verifier's prose pins. The root
`AssemblyP1.lean` still cannot be built here from the prefix (a 20-minute
foreground attempt was still rebuilding the `RAM22..` chain); the module
itself is built and checked.

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q57-1..4, E43 stays OPEN**
