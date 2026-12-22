# Independent review of q58: the `GuardIn20Pre50` construction and the general-`delta` gate

(#506 milestone 3, exactly `epsilon = 1/20`, gap-map E43)

Reviewer session: 58-independent-check, 2026-12-22.
Packet under review: branch `research/506-s50-leanq58-20261222` at
`7f7c74ad` (commits `ebc5f292`, `ea85f7a2`, `865bc1a0`, `7f7c74ad`), based
on `306f2de0` and merged with `6dd93537`.
This review branch: `research/506-s50-leanq58chk-20261222`, based on the
packet branch and merged with `origin/optimal-noisy` (`6dd93537`).
Scope: the new Lean module(s), their registrations, the q58 note, the q58
verifier and the updated E43 gap-map entry.  q41-q57 and all earlier stages
are already reviewed and merged; they are re-read only where q58 depends on
them (`Noisy5BLGuardRAM50`, `Noisy5BLGuardRAM52`,
`Noisy5BLGuardGateFromSample`, `Noisy5LowerBoundAssembly`).

Claim class of the packet: kernel-checked Lean theorems for the layout
construction, two runtime endpoints and two general-`delta` gate endpoints;
a finite verifier for the statement pins; a research assessment for E43.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. New module and registrations | **PASS** |
| 2. The main claim | **PASS** |
| 3. The exact arithmetic | **PASS** |
| 4. What is proved vs not | **PASS** |
| 5. Hypotheses, width and overflow | **PASS** |
| 6. The note, gap map and verifier | **PASS with repairs** R-Q58-2..4 |
| 7. The failed-approach record | **PASS** |
| 8. The root build | **PASS** |
| 9. Working tree and `.lake` cache | **PASS** (consistent; the working-tree part is not verifiable from a pushed branch) |

Documentation repair R-Q58-1 was also made (module docstrings and note
Section 3).  No Lean statement was wrong; no endpoint was narrowed.

## 1. The new module and registrations

**Verdict: PASS.**

The packet adds one module, `AssemblyP1/Noisy5BLGuardLayout.lean` (250
lines), importing `Noisy5BLGuardRAM52`, `Noisy5BLGuardGateFromSample` and
`Noisy5LowerBoundAssembly`, and registers six endpoints in
`AssemblyP1.lean` in this order:

`guardIn20Pre50_at`, `exists_guardIn20Pre50`,
`e43_global_runsW_all_layout`, `e43_global_runsW_all_from_sample`,
`gate_of_feasible_sample_general`, `gateFacts_of_feasible_sample_general`.

A seventh theorem, `gateFacts_witness`, is deliberately not registered; the
completeness check of the verifier pins it too.  The import is registered
once and the six `#print axioms` lines are pinned in order.

I rebuilt the module myself and checked the axioms independently:

* `lake build AssemblyP1.Noisy5BLGuardLayout` completes
  (`Build completed successfully (9431 jobs)`, the packet's job count);
* `lake build AssemblyP1` (the root) completes
  (`Build completed successfully (10105 jobs)`, again the packet's count);
* a separate `#print axioms` file importing only the new module reports
  `[propext, Classical.choice, Quot.sound]` (a subset of the allowed
  `[propext, Classical.choice, Quot.sound]`) for all six registered
  endpoints.  The root build prints the same six lines.

Each statement is the intended one:

* `guardIn20Pre50_at` concludes exactly the eight fields of
  `Noisy5BLGuardRAM50.GuardIn20Pre50` at the canonical `guardState`
  (`regVal 0 = n`, `regVal 1 = L`, `memVal 1 = u`, `memVal cellN = n`,
  `memVal cellRb = rbW`, `memVal cellGb = gbW`, `ReadsFlat`, `GenomeFlat`);
* `exists_guardIn20Pre50` bundles it with the state type `State (width n L)`;
* `e43_global_runsW_all_layout` is `e43_global_runsW_all` with its `hpre`
  argument discharged, and keeps the exact program
  `.seq setupCode49 (globalCode n L)`, the bound `803843 * (n * L + 1)` and
  the exact output bit;
* `e43_global_runsW_all_from_sample` derives the gate and `GateFacts`
  instead of assuming them;
* the two general-`delta` endpoints are the gate at
  `u = ceil(log2(1/delta)) + 2` and its `GateFacts` companion.

## 2. The main claim

**Verdict: PASS.**

The packet's target was to formalize the layout `GuardIn20Pre50`
construction **or** to extend the lower bound.  The first alternative is
really formalized:

* `guardIn20Pre50_at` is a genuine construction, not a repackaging.  It
  supplies all eight fields from the region lemmas `memVal_0`, `memVal_1`,
  `memVal_3`, `memVal_4`, `reads_at`, `genome_at` of
  `Noisy5BLGuardRAM32`, plus `guardState_reg_zero/one`.
* It is not circular.  The only "layout" input is
  `hLa : LayoutW n L u := layoutW_facts hF hL2`; `LayoutW`
  (`Noisy5BLGuardRAM30`) is an address-separation and word-fit bundle
  (`hSB17`, `hDisjG`, `hRbW`, ..., `hu2W`, 40-odd fields) that does not
  mention `GuardIn20Pre50`.  The region lemmas are parametric in `B2`, so
  they do not depend on the chosen `B2` either.
* It has no new hypothesis: `GateFacts n L u` and `2 <= L` are exactly the
  hypotheses of `layoutW_facts`, and `0 < L`, `0 < n * L` are derived from
  `hF.hn0` and `hL2`.

The second alternative was also partly addressed, but as a **gate**, not as
a new lower-bound proof: `gate_of_feasible_sample_general` uses the
already-assembled `Noisy5LowerBoundAssembly.feasible5_NstarLB_le`
(`NstarLB B L delta <= N` for every `B >= L`), which is a reviewed q57
result, and the `2^205` constant is the guard source's general-`delta`
constant.  The note says exactly this ("The `B >= L` half is the assembled
..."), so no new lower bound is claimed.

What remains as input (all explicit in the statements): the sample-size
choice `n >= 2^200 N` (integer form) or `n >= 2^205 N` (general `delta`);
the existence of a feasible sample size `N` (`Feasible5`, not proved in the
repository); for the runtime endpoints the arithmetic admissibility
`3 <= u`, `6 <= u` and the gate (or `Feasible5` at `delta = 2^-u` to derive
it).  The layout is no longer an input of the all-`L` runtime theorem.

## 3. The exact arithmetic

**Verdict: PASS.**

No new cell, offset, word length or instruction count is introduced: the
module only composes existing programs and theorems, and the cost bound
`803843 * (n * L + 1)` is inherited verbatim from
`Noisy5BLGuardRAM52.e43_global_runsW_all` (the q58 verifier now pins that
full statement exactly).  The q41-q57 counts behind it are not re-reviewed
here.

I recounted the new real-number chain in
`gate_of_feasible_sample_general` from its assumptions
`t = log2(1/delta)` (written `log(1/delta)/log 2`), `u = ceil(t) + 2`,
`L >= 2`, `0 < delta <= 1/8`, `Feasible5 B L N delta`, `n >= 2^205 N`:

1. `delta <= 1/8` gives `8 <= 1/delta`, hence `3 = log2 8 <= t`.
2. `ceil t < t + 1` gives `u = ceil t + 2 < t + 3`, hence `u <= t + 3`.
3. `ceilLog2 L < 2 ln L + 1` (`ceilLog2_lt_two_log`, from the minimality of
   `Nat.clog`; kernel-checked in q57).
4. Therefore `u + ceilLog2 L + 3 <= t + 2 ln L + 7`.
5. `t + 2 ln L + 7 <= 4 (t + ln L)` because it is equivalent to
   `7 <= 3t + 2 ln L` and `3t >= 9 > 7`.
6. `NstarLB B L delta <= N` and the second component of the `max` is
   `10^-8 L (t + ln L)`, so `10^-8 L (t + ln L) <= N`.
7. `4 * 10^7 <= 2^205 * 10^-8` holds with an enormous margin
   (`2^205 * 10^-8 = 5.142... * 10^53`; in fact `2^52 * 10^-8 =
   4.5035... * 10^7 >= 4 * 10^7` and `2^51 * 10^-8 = 2.2517... * 10^7 <
   4 * 10^7`, so `2^205` is sufficient but not minimal).
8. Multiplying: `10^7 L (u + ceilLog2 L + 3) <= 10^7 L * 4 (t + ln L) <=
   2^205 * 10^-8 L (t + ln L) <= 2^205 N <= n`, which is exactly
   `gate L u n = true`.

Each step is in the Lean proof, and each numeric fact is correct.

On the `2^205` constant: the module docstring says it is the
`25 * 2^200` budget.  I checked this against the established guard source:
`full-read-bl-guard-long-506.md` records the general-`delta` shift
`25*2^200 <= 2^205` (verifier `[H]` there), and `25 <= 32` makes it true.
It is an inequality, not an identity (`2^205 = 32 * 2^200`), and the q58
proof does not use the 25 factor at all; it proves
`4 * 10^7 <= 2^205 * 10^-8` directly.  So the constant is a sufficient
source constant, and the sentence is accurate as an inequality.  No repair
is needed; this review records the check.

The witness is exact: `gate 2 3 140000000` is
`10^7 * 2 * (3 + ceilLog2 2 + 3) = 10^7 * 2 * 7 = 140000000`.

## 4. What is proved vs not

**Verdict: PASS.**

Every endpoint named in the note builds (Section 1 above); none is claimed
beyond its kernel check.  The strongest claims are the layout construction
and the runtime application, and both are kernel-checked theorems with only
the standard axioms.

The note does not claim E43 is proved: the E43 gap-map entry keeps
`LABEL: OPEN` and both its quotes say "E43 stays OPEN"; the note's Status
paragraph says it explicitly, and no `(GUARD)`, Theorem SG/SP, general lower
bound or milestone completion is claimed.  The exact E43 theorem (a total
explicit `C` for the whole operational chain) is **not** proved here: three
inputs remain (sample-size choice, feasible-`N` existence, and the
arithmetic admissibility), so E43 stays OPEN.  The E43 status is a research
assessment, not a kernel result, and the note presents it as such.

The epistemic split is honest: kernel-checked Lean for the eight
declarations; the finite verifier as evidence for the statement pins, not a
proof; E43 as an assessment.

## 5. Hypotheses, width and overflow

**Verdict: PASS.**

Hypotheses:

* `guardIn20Pre50_at`: `GateFacts n L u` and `2 <= L` are exactly the ones
  `layoutW_facts` consumes; nothing stronger.  It is not vacuous:
  `gateFacts_witness : GateFacts 140000000 2 3` is kernel-checked (the gate
  is `10^7 * 2 * 7 <= 140000000`, an equality), so the layout exists for
  every genome read `g` and read family `rr`.
* `gate_of_feasible_sample_general`: `hL2 : 2 <= L` and `hBL : L <= B` are
  exactly the hypotheses of `feasible5_NstarLB_le`; `0 < delta` and
  `delta <= 1/8` are exactly the scope lock's range.  It is conditional on
  `Feasible5 B L N delta`, whose existence is open and not claimed; that is
  the same status as q57, not a new gap.

Width and overflow.  The machine width is `width n L = 16 * W n L`
(`CleanRAMArithmetic.width`, `CleanScoreWidth.W = wordBits n L`), and
`Pw n L = 2 ^ (W n L)`, so `Pw n L` is far below `2 ^ width n L` (a factor
`2 ^ (15 W)`).

* All addresses and region ends used by the construction are below
  `2 ^ width n L` by the `LayoutW` fields.  The largest is the genome
  region end `gbW n L u + L` (`LayoutW.hGbW`); the read region end
  `rbW n L u + n * L + L` is the same number (`gbW = rbW + n * L`,
  `LayoutW.hRbW`).  At the witness instance (`n = 140000000`, `L = 2`,
  `u = 3`, computed by `#eval` in the built environment): `W = 36`,
  `width = 576`, `gbW = 4722366482870205214221` (about `2^72`), so
  `gbW + L < 2^576`.  The other addresses at the witness are smaller
  (`rbW = 4722366482869925214221`, `bndBaseW = 4722366482869925214189`,
  `qBaseW = 280000016`, `gBaseW = 280000403`, `cbW = 17`).
* The `B2` argument is not read by any field of `GuardIn20Pre50`:
  `scratchVal` puts it at cell `2`, while the fields read cells `1`, `0`,
  `3`, `4` and the read/genome regions; `memVal_0/1/3/4`, `reads_at` and
  `genome_at` are all parametric in `B2`.  It is stored through `encode`,
  i.e. modulo the word.  For `L <= 17` the true value fits
  (`Noisy5BLGuardRAM15.b2_lt_width`) and is the one read on that branch;
  for `L >= 18` it need not fit (q56's `gate135_sharp` at `L = 136`) and is
  not read there (q56's `lGuard_runs_big`).  So no overflow is hidden in
  the construction; the exact `B2` is not claimed to be a word.
* The general-`delta` proof is pure `Nat`/`Real` arithmetic, with no
  machine state.  The largest `Nat` intermediate is `2 ^ 205 * N`, bounded
  by `n`; the largest real intermediate is
  `2 ^ 205 * 10^-8 * (t + ln L)`, bounded by `2 ^ 205 * N` and then by `n`.
  No truncating operation is applied to them.

## 6. The note, gap map and verifier

**Verdict: PASS with repairs R-Q58-2..4.**

I ran the verifier on the packet as received:
`python3 docs/research/verify_506_guard_q58.py` prints
`OK: 77 checks, 24 mutations rejected`.  It parses the declarations and
compares exact normalised statements; it does not identify them by name or
substring.  The mutations are real: each one changes a statement, a
registration, the gap map or the note, and each is rejected.

I then tried 18 further mutations (12 statement-level ones on the new
module): cost bound `+ 1`; output equality weakened to `<=`; output bit
flipped; `2^205` weakened to `2^200`; `delta <= 1/8` weakened to `1/4`;
`0 < delta` weakened to `0 <= delta`; the `hBL` binder dropped; the witness
strengthened with `∧ True`; the state width changed; the `Feasible5` delta
changed; `2^200` lowered to `2^199`; an extra `lemma`; the registration order
swapped; the E43 `STATUS` arithmetic narrowed; `AUDIT-STATUS` changed;
`LABEL: OPEN` changed; the note's `2^205 N` changed; a case change in the
note.  Two survived on the packet verifier:

* an added `lemma` (only `theorem` was parsed, so the completeness check did
  not see it);
* a changed `AUDIT-STATUS` (the E43 `AUDIT`/`AUDIT-STATUS` pair was not
  pinned; the q57 verifier pinned it, and repair R-Q57-2 was exactly about a
  stale `AUDIT`).

After the repairs all 18 are rejected.  The verifier now prints
`OK: 80 checks, 28 mutations rejected`.

Repairs made on this branch:

* **R-Q58-2.** `declarations` parses `lemma` as well as `theorem`, and a
  mutation that inserts an unpinned lemma is rejected.
* **R-Q58-3.** The E43 `AUDIT` is pinned to
  `[lean-506-guard-q58-review-506.md](lean-506-guard-q58-review-506.md) §Overall`
  and `AUDIT-STATUS` to this review's verdict; two mutations re-point the
  `AUDIT` and weaken the `AUDIT-STATUS`.
* **R-Q58-4.** The cross-reference to
  `Noisy5BLGuardRAM52.e43_global_runsW_all` is now the exact parsed
  statement (program, cost bound, `GuardIn20Pre50` input, output bit)
  instead of three substring checks; a mutation of its parameters is
  rejected.

Gap map.  The E43 entry has exactly one `AUDIT`, one `AUDIT-STATUS`, one
`NOTE` and one `STATUS` line.  The q58 `NOTE` cites the q58 note Section 3,
the `STATUS` quote is the note's `STATUS` verbatim, and the q58
`AUDIT`/`AUDIT-STATUS` pair now cites this review's verdict (R-Q58-3).
`python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 1529 gap-map checks passed` and `python3 scripts/check-research-docs.py`
prints `research documentation integrity checks passed`.

Note repair **R-Q58-1**: Section 3 said "no runtime theorem of this chain
has a layout hypothesis any more".  This is too strong.  The all-`L`
theorem is now stated at a constructed state, but the conditional q55
theorem `e43_global_runsW_cond` still takes the full layout `GuardIn20W1`;
`setup_runs50` produces it from `GuardIn20Pre50`, but the packet does not
formalize that composition (it is superseded for runtime by
`e43_global_runsW_all`).  Section 3 now says this precisely.  In the same
repair the module docstring and the `e43_global_runsW_all_from_sample`
docstring now list the existence of a feasible `N` among the remaining E43
inputs instead of saying the sample-size choice is the only one.

## 7. The failed-approach record

**Verdict: PASS.**

* (a) "The first `RAM22` build in this session was killed when the backend
  failed; the retry succeeded (6.6 GB peak)".  This is exactly what happened
  in my own session: my first `lake build AssemblyP1.Noisy5BLGuardRAM22` was
  killed with `SIGKILL`, and the retry completed in 7.0 s with ample free
  memory.  It was not an out-of-memory conclusion, and it is not a
  reproducible Lean failure.
* (b) "`lake build --wfail` cannot pass because a dependency
  (`Noisy5BLGuardRAM43`) has an unused-variable warning".  I read
  `Noisy5BLGuardRAM43.lean:1007`: `cb_le_qsum {n L u : ℕ} ...` never uses
  `u`, so the warning is real and pre-existing, and it is in a dependency,
  not in the new module.  I did not force a `--wfail` rebuild to avoid
  invalidating a built olean; the per-module check
  `lake env lean -DwarningAsError=true` is the right one for the new module.
* (c) "The q57 prefix stopped at `RAM21`".  Verified:
  `/home/lubko/ap1-506/check/.lake/build/lib/lean/AssemblyP1/` contains
  `Noisy5BLGuardRAM1..21` and no later `Noisy5BLGuardRAM` olean.

Nothing in the record is misleading; (a) is explicitly not a mathematical
failure.

## 8. The root build

**Verdict: PASS.**

Setup: `.lake/build` and the config copied from `/home/lubko/ap1-506/check`,
`.lake/packages` symlinked read-only to the same directory, `df -h
/workspace` checked first (11 GB free, above the 6 GB floor), `free -m`
before every build, `LEAN_NUM_THREADS=1 LAKE_JOBS=1`, foreground only.

The available prefix ended at `Noisy5BLGuardRAM21`, so I rebuilt the chain
`RAM22..RAM52`, then `Noisy5BLGuardGateFromSample` and the new
`Noisy5BLGuardLayout`, then the root.  `lake build AssemblyP1` completes:
`Build completed successfully (10105 jobs)`.  It can be built here.

Memory: no build came near an OOM in this session (the machine showed
12.5-13 GB available; the largest builds are the RAM chain modules).  I did
not measure a peak RSS, so the note's "about 7.5 GB" is not independently
confirmed, but nothing contradicts it.

## 9. Working tree and `.lake` cache

**Verdict: PASS, with the limit that the working-tree part is not
verifiable from a pushed branch.**

On `origin/research/506-s50-leanq58-20261222`,
`git ls-tree -r --name-only` contains no `.lake` path (0 entries), and the
repository `.gitignore` covers `.lake`.  The note says the copied `.lake`
files are removed when the packet is finished.  A pushed branch can only
show what was committed: the branch tree has no build cache or generated
junk, which is consistent with the claim, but whether the worker's working
tree was clean and the cache actually deleted cannot be checked from here.
I found nothing contradicting it.

## Ledger

* **Question.** Is the q58 packet (the layout `GuardIn20Pre50` construction
  and the general-`delta` gate at `2^205 N`) correct, kernel-checked,
  honestly scoped, and supported by its note, verifier and E43 entry?
* **Result.** Yes, with four repairs.  `guardIn20Pre50_at` and
  `exists_guardIn20Pre50` construct the layout at `guardState` from the
  region lemmas; `e43_global_runsW_all_layout` applies the all-`L` runtime
  theorem there (`K <= 803843 * (n L + 1)`, correct output);
  `e43_global_runsW_all_from_sample` derives the gate and `GateFacts` from
  `Feasible5 L L N (2^-u)` and `n >= 2^200 N`;
  `gate_of_feasible_sample_general` and
  `gateFacts_of_feasible_sample_general` do the same for general `delta`
  with `n >= 2^205 N` and `B >= L`.  All six endpoints build and have only
  `[propext, Classical.choice, Quot.sound]`.  E43 stays OPEN.
* **Epistemic class.** This review is a human/agent assessment of
  kernel-checked theorems plus finite checks; the axioms were re-run with
  the Lean kernel.  The verifier is finite evidence, not a proof.  E43 is
  an open research status.
* **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  `joint-input-linear-goal-506.md`; `GateFacts n L u` and `2 <= L` for the
  layout; `3 <= u`, `6 <= u` and the gate (or `Feasible5 L L N (2^-u)` plus
  `n >= 2^200 N`) for the runtime; `Feasible5 B L N delta`,
  `0 < delta <= 1/8`, `B >= L` and `n >= 2^205 N` for the general form.
* **Evidence.** The rebuilds above; `#print axioms` for the six endpoints;
  `python3 docs/research/verify_506_guard_q58.py` (80 checks, 28 mutations
  after repair) plus 18 reviewer mutations;
  `python3 docs/research/verify_506_m2_gap_map.py` (1529 checks);
  `python3 scripts/check-research-docs.py`;
  [Noisy5BLGuardLayout.lean](../../AssemblyP1/Noisy5BLGuardLayout.lean),
  [lean-506-guard-q58-506.md](lean-506-guard-q58-506.md) and entry E43 of
  [m2-gap-map-506.md](m2-gap-map-506.md).
* **Failed approaches.** None of mine were mathematical; the first `RAM22`
  build was killed by the backend and the retry succeeded (matching the
  packet's record).  The packet's own record is accepted in Section 7.
* **Recommended next packet.** Derive the sample-size choice from an
  algorithm-design constraint (the remaining E43 input) or prove the
  existence of a feasible `N`; alternatively compose the general-`delta`
  gate with the runtime chain into one capstone at `6 <= u` (automatic for
  `delta < 1/8`), as the packet's note suggests.
* **Branch and commit.** Review branch
  `research/506-s50-leanq58chk-20261222`, based on
  `origin/research/506-s50-leanq58-20261222` (`7f7c74ad`) merged with
  `origin/optimal-noisy` (`6dd93537`); review commit follows this file.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q58-1..4, E43 stays OPEN**
