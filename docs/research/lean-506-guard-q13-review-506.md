# Independent Lean review of the primitivity stage (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R4 (documentation only: R1-R3 in the
packet note, R4 in the note's review references; no Lean change; one new
evidence file,
[verify_506_guard_q13_review_instance.lean](verify_506_guard_q13_review_instance.lean)).**
Session 50, 2026-12-16, review branch
`research/506-s50-leanq13chk-20261216`, based on
`origin/research/506-s50-leanq13-20261216` (tip `a7155741`, which already
merges `origin/optimal-noisy` `314616f2`). Reviewed packet: the q13 diff
of that branch, commits `d4a40168` (border/failure theory and the decision),
`0a9ea48e` (`primCode` with its `Runs` derivation and cost) and
`3ed64fed` (note, verifier, registration and E43 gap-map update):
`AssemblyP1/Noisy5BLGuardRAM3.lean`, its registration in
`AssemblyP1.lean`, `docs/research/lean-506-guard-q13-506.md`,
`docs/research/verify_506_guard_q13.py` and the E43 gap-map entry.
Exactly `epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This review changes no goal.

Accepted predecessors read first:
[lean-506-guard-q12-506.md](lean-506-guard-q12-506.md) and its
[review](lean-506-guard-q12-review-506.md),
[lean-506-guard-q11-506.md](lean-506-guard-q11-506.md) and
[lean-506-guard-q10-506.md](lean-506-guard-q10-506.md) (the q10 input
layout: reads at `0`, counters at `n*L`, sums at `n*L+4`, square sums at
`n*L+8`).

## Verdicts

| Packet check | Verdict | Evidence |
|---|---|---|
| (1) `lake build --wfail` (module and `AssemblyP1`); no `sorry`/`admit`/new axiom; `#print axioms` of every new registered endpoint; proof-link and headline checkers | **PASS** | Section 1: `AssemblyP1.Noisy5BLGuardRAM3` built clean (9374 jobs, 50 s) and `AssemblyP1` built clean (10054 jobs), both `--wfail`, `LEAN_NUM_THREADS=2`, one build at a time; `lb_succ`, `isPrimitive_iff_lb`, `primOK_eq_decision` and `primCode_runs` all report `[propext, Classical.choice, Quot.sound]`; no forbidden construct; `paper/test-proof-links.py`, `scripts/check-headlines.py`, `scripts/check-research-docs.py`, `verify_506_guard_q13.py` and `verify_506_m2_gap_map.py` pass. |
| (2) Statements say what the note claims: real `Runs` of the stated `Code` with the stated cost; the cost really is `O(nL)`; `isPrimitive_iff_lb` is the guard's real predicate (including `L = 2` and `lb` edge cases); the memory layout hypotheses are satisfiable with the earlier stages' layout and gate, without overwriting `(V)`/`(UM)` memory | **PASS with repairs R3** | Section 2: `primCode` is the fixed 39-instruction tree; `primCode_runs` is `Runs.seq` of the setup, the outer loop and the final block, cost `K = 36 + K2` with `K2 <= 54 L`; `Runs` is the inductive operational relation, not a stub. `isPrimitive_iff_lb` is stated for `PopulationReduction.IsPrimitive`, and `primOK_eq_decision` composes it with `primOK_iff`. `gBase + 2L < 2^w` is proved satisfiable for all `n >= 1`, `L >= 2`; at `gBase = nL+12` the failure array lies above every `(V)`/`(UM)` cell, and the review instance kernel-checks `primCode_runs` and `vumCode_runs` on one shared memory. R3: the note did not discuss this coexistence; a paragraph was added. |
| (3) Note and gap map: E43 stays OPEN, remaining stages stated plainly, unproved-block costs labelled instruction-count arithmetic, no milestone claimed, verifier checks something real | **PASS with repairs R1, R2, R4** | Section 3: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; no milestone is claimed; `verify_506_guard_q13.py` parses the blocks and simulates the exact program on 1597 words. R1: "three `seq` dispatches add 36" is wrong (`15+19+3 != 36`; there are two dispatches). R2: §2 repeated `16u+64` and `64(nL)+64L^2+64` without the accounting-charge label. R4: the note's "no independent review yet" lines now cite this review. |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation only, applied on this review branch). `primCode_runs` is a genuine `Runs` derivation of the fixed 39-instruction `primCode` with cost at most `64 (n L) + 64` and output bit `primOK`, `isPrimitive_iff_lb`/`primOK_eq_decision` identify the decision with the guard's predicate, and a kernel-checked instance inhabits the layout hypotheses. E43 stays OPEN: `(Q)`, `(BND)`, `(S)`, the gate test and the assembly are still not refined.

## 1. Builds, axioms, forbidden constructs (check 1)

Independent rerun on `billy-dev` (Lean `v4.34.0` from `lean-toolchain`,
`LEAN_NUM_THREADS=2`, one Lean build at a time, everything in the
foreground; another unrelated `leanchecker` job was running on the host
and was left alone). `/workspace` had 16-17 GB free, above the 6 GB
floor. Per the packet, `.lake/build` and `.lake/config` were copied from
`/home/lubko/ap1-506/check` and `.lake/packages` was symlinked read-only
to that source; the source was not modified and Mathlib was not rebuilt.
The copied `.lake` is deleted after the review.

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM3` -- success,
  `Built AssemblyP1.Noisy5BLGuardRAM3 (50s)`, 9374 jobs, no `error:`
  line.
* `lake build --wfail AssemblyP1` -- `Build completed successfully
  (10054 jobs)`, no `error:` line.

The four registered `#print axioms` entries of this module
(`AssemblyP1.lean:2000-2003`) report exactly
`[propext, Classical.choice, Quot.sound]`: `lb_succ`,
`isPrimitive_iff_lb`, `primOK_eq_decision` and `primCode_runs`. A scan of
`AssemblyP1/Noisy5BLGuardRAM3.lean` finds no `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `extern`, `implemented_by` or
`opaque`, and its only `set_option` is the repository-required
`autoImplicit false`.

Checkers: `paper/test-proof-links.py` (12 tests, `OK`),
`scripts/check-headlines.py` (133 headline statements, 52 MainResults
signatures, pass), `scripts/check-research-docs.py` (pass),
`docs/research/verify_506_guard_q13.py` (`OK: 7221 checks passed
(simulated words: 1597, max steps 395)`) and
`docs/research/verify_506_m2_gap_map.py` (`OK: 951 gap-map checks
passed`). The review instance file is checked with
`lake env lean docs/research/verify_506_guard_q13_review_instance.lean`
and reports only the three standard axioms for its two theorems
(`prim_instance`, `vum_instance`).

## 2. Do the statements say what the note claims? (check 2)

**A real program and a real derivation.** `primCode` is
`.seq (block primSetup) (.seq primOuterCode (block primFinal))`, a term of
the inductive `Code`, with `primSetup` (7), `primPre` (8), `primInner`
(9), `primPost` (6) and `primFinal` (9) instructions: 39 instructions,
two `loop` nodes (`primInnerCode` on `rCont`, `primOuterCode` on `rRem`).
`Runs` is the inductive operational relation of
`AssemblyP1/CleanRAMMachine.lean:101`; `primCode_runs` is built from
`primSetup_runs` (15), `primOuterLoop_runs` (`K2`) and `primFinal_runs`
(19) by `Runs.seq`. Nothing about the step count is assumed: the cost is
`K = 1 + 15 + (1 + K2 + 19) = K2 + 36`.

**The cost is genuinely `O(nL)`.** `primInnerLoop_runs` proves the
walk potential `K + 20 m <= 20 k + 1` by strong induction on `k`,
because each walk step replaces `k` by `lb (take k) < k`; the walk is
amortized, not bounded per outer iteration. `primOuterLoop_runs` proves
`K2 + 20 lb w <= 20 lb (take i) + 54 (L - i) + 1`, and at `i = 1`
(`lb (take 1) = 0`) gives `K2 <= 54 L`. Hence `K <= 54 L + 36 <=
64 (n L) + 64` for `n >= 1`, `L >= 2`. There is no hidden `L^2` or
`L * d(L)` term: the trial-division plan is replaced by the border pass,
not charged alongside it, and every loop iteration is accounted in the
potential.

**The decision is the guard's predicate.** `PopulationReduction.IsPrimitive`
(`PopulationReduction.lean:1719`) is "not a nontrivial whole-genome
repetition" `exists H hH U q, 1 < q and H*q = G and g = U . i % H`.
`isPrimitive_iff_lb` proves
`IsPrimitive g <-> lb (List.ofFn g) = 0 or L % (L - lb (List.ofFn g)) != 0`
for `hL : 0 < L`; `primOK_iff` (`Noisy5BLGuardExact.lean:629`) proves
`primOK g = true <-> IsPrimitive g`, and `primOK_eq_decision` composes
the two. `primOK` is the trial-division test `psiOK` uses
(`Noisy5BLGuardExact.lean:625`, `psiOK` at 873-879).

Edge cases. `lb (List.ofFn g) <= L - 1` always (`lb_le`), so
`L - lb >= 1` and the modulus is defined. `L = 2`: for `"AB"` `lb = 0`
and the decision is true (primitive); for `"AA"` `lb = 1`, `2 % 1 = 0`
and the decision is false (a square), matching `IsPrimitive`. `lb = 0`
short-circuits the first disjunct; `lb = L-1` gives `L % 1 = 0`, i.e. a
period-1 word is rejected; `L = 1` is outside `primCode_runs`'s
`L >= 2` but the equivalence still holds (`lb = 0`). The proof of the
backward direction is a real Fine-Wilf argument (`List.HasPeriod.gcd`),
and the forward direction builds the repetition from a period that
divides `L` (`hasPeriod_rep_g` with `q > 1`).

**Layout: satisfiable and coexisting with `(V)`/`(UM)`.** The regions
`[gBase, gBase+L)` (candidate) and `[gBase+L, gBase+2L)` (failure array)
are inside the word by `gBase + 2L < 2^w`. This is satisfiable for every
`n >= 1`, `L >= 2`: `pow_W_gt` proves
`128 (nL+L+2) < 2^(W n L)` from the eight slack bits of
`wordBits = log2(nL+L+2) + 8`, hence `gBase + 2L < 2^(width n L)` at
`gBase = nL+12` (`gBase_add_two_mul_lt`). At that `gBase` the failure
array starts above everything the `(V)`/`(UM)` stage touches: reads
`[0, nL)`, counters `[cb, cb+4)`, sums `[nL+4, nL+8)`, square sums
`[nL+8, nL+12)`, all below `nL+12` when `cb + 4 <= nL`; the only stores
of `primCode` target `rF`/`rFi`, i.e. `[gBase+L, gBase+2L)`.
[verify_506_guard_q13_review_instance.lean](verify_506_guard_q13_review_instance.lean)
kernel-checks this at `n = 140000000`, `L = 2`, `u = 3`, `cb = 0`
(`gate 2 3 140000000 = true`, `10^7 * 2 * (3 + 1 + 3) = 140000000`): it
builds one memory carrying both layouts, applies `primCode_runs`
(`prim_instance`: `Runs primCode s t K`, the `primOK` bit and
`K <= 64 * (140000000 * 2) + 64`) and applies `vumCode_runs`
(`vum_instance`: `Runs vumCode s t 525`, the two conjunction bits and
`525 <= 256 * (140000000 * 2) + 64`) to two states sharing it.

Caveat, stated plainly: the stages reuse registers (`rG = rV = 2`,
`rI = rU = 3`, `rK = rNL = 4`, ...), so a single state cannot satisfy both
invariants at once and the stages must be sequenced with register
re-establishment; and whether the assembled guard actually places the
candidate at `gBase = nL+12` (or anywhere `>= nL+12`) is an
assembly-time check, not part of this packet. One concrete instance is
shown; it is not a general layout theorem.

## 3. Note, gap map, accounting, verifier (check 3)

**E43 stays OPEN.** Gap-map entry E43 is `LABEL: OPEN`; its quoted
`STATUS` begins "E43 stays OPEN" and occurs verbatim in note §2. The
note claims no milestone, and §0/§2 list `(Q)`, `(BND)`, the `(S)`
branch, the gate test and the assembly as not refined. The `(V)`/`(UM)`
stage and `(U')` are cited as already refined, consistent with the q12
review and `guardLetterUOK_runs`.

**R1: the `seq` dispatch count.** §2 said "setup `15`, final `19` and
the three `seq` dispatches add `36`". `15 + 19 + 3 = 37`, and the
`primCode_runs` proof has exactly two `Runs.seq` dispatches at that
level: `1 + 15 + (1 + K2 + 19) = K2 + 36`. Corrected to two.

**R2: charges, not costs.** §2 listed "`(Q)` at `16u+64`, `(BND)` at
`64(nL)+64L^2+64`" without saying what they are. As the q9 and q12 notes
state, these are accounting charges for uncovered stages, not proved
`Runs` costs. The sentence now says so; the §0 table already did.

**R3: layout discussion.** The note stated the layout hypothesis but did
not say whether it is satisfiable next to the earlier stages, nor whether
the failure array overwrites their memory. The paragraph in §1 above
(addresses, the kernel-checked instance, the register caveat and the
assembly-time caveat) was added.

**R4: review references.** The status block and the ledger
`Epistemic class` said "no independent review ... yet"; they now cite
this review.

**The verifier checks something real.** `verify_506_guard_q13.py`
(standard library, exact integers, no randomness) parses the five
instruction blocks from the module source, checks their lengths
(7, 8, 9, 6, 9), that every register index is a `Fin 32` register and
that only modelled instructions and operations appear; recomputes the
block costs (`2k+1`), the outer-iteration cost `34 + 20 m` and the
potential step; and simulates the whole `primCode` tree exactly
(registers, memory, control flow, dispatch and step count) on all 1597
words over `{0,1}` of length 2..8 and over `{0,1,2}` of length 2..6,
checking the failure array against brute force, the decision against
brute-force primitivity, `walk iterations <= L` and
`steps <= 64 L + 64` at `n = 1`. Its limits are honest: it reconstructs
the tree from the Lean definitions (it does not extract it), and it
checks no proof term -- the build does. It is not a proof of the general
theorem, which is `primCode_runs`.

Branch: based on `a7155741` (which contains `origin/optimal-noisy`
`314616f2`); `git merge-tree --write-tree origin/optimal-noisy HEAD` is
clean (no conflicts) for the review commit.

## Repairs applied

* R1: `docs/research/lean-506-guard-q13-506.md` §2 -- "three `seq`
  dispatches" corrected to "two `seq` dispatches" (`15+19+2 = 36`).
* R2: `docs/research/lean-506-guard-q13-506.md` §2 -- `(Q)` `16u+64` and
  `(BND)` `64(nL)+64L^2+64` labelled q9 accounting charges, not proved
  `Runs` costs.
* R3: `docs/research/lean-506-guard-q13-506.md` §1 -- layout
  satisfiability and `(V)`/`(UM)` coexistence paragraph, with the
  register-aliasing and assembly-time caveats; new evidence file
  `docs/research/verify_506_guard_q13_review_instance.lean`.
* R4: `docs/research/lean-506-guard-q13-506.md` status block and ledger
  `Epistemic class` -- "no independent review yet" replaced by a
  reference to this review.
* No Lean repair: the module and root needed none. No source line of
  `AssemblyP1/Noisy5BLGuardRAM3.lean` changed in this review, so the
  builds above are the evidence for the reviewed tree.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation only, applied on this review branch). `primCode_runs` is a genuine `Runs` derivation of the fixed 39-instruction `primCode` with cost at most `64 (n L) + 64` and output bit `primOK`, `isPrimitive_iff_lb`/`primOK_eq_decision` identify the decision with the guard's predicate, and a kernel-checked instance inhabits the layout hypotheses. E43 stays OPEN: `(Q)`, `(BND)`, `(S)`, the gate test and the assembly are still not refined.
