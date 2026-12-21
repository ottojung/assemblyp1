# Review of q51: the outer setup, part 1 (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **independent review of the packet branch
`research/506-s50-leanq51-20261221` at `d0c5e89e`** (based on `f999ccd5`,
merged with `394889fc`; re-merged here with the current
`origin/optimal-noisy` `aa8cfc02`).  It reviews
[Noisy5BLGuardRAM46.lean](../../AssemblyP1/Noisy5BLGuardRAM46.lean), its six
registrations in [AssemblyP1.lean](../../AssemblyP1.lean), the note
[lean-506-guard-q51-506.md](lean-506-guard-q51-506.md), the verifier
[verify_506_guard_q51.py](verify_506_guard_q51.py) and the updated E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q41-q50 are already reviewed and merged
(q50 review PASS, merged as 389) and are not re-reviewed here except where q51
depends on them.  Exactly `epsilon = 1/20`; no other noise rate is considered.
No milestone completion, `(GUARD)`, Theorem SG/SP or general lower bound is
claimed.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. The new module and registrations | **PASS** |
| 2. What is proved vs not | **PASS** |
| 3. Cost arithmetic | **PASS** |
| 4. Hypotheses | **PASS** (remark R-Q51-5, not applied) |
| 5. Width and overflow | **PASS** |
| 6. Note, gap map and verifier | **PASS with repairs** R-Q51-3, R-Q51-4 |
| 7. Failed-approach record | **PASS** (one item not verifiable, Section 7) |
| 8. Root build | **PASS** (built here, `10097` jobs) |

Repairs applied on this review branch:

* **R-Q51-1.** The q51 note claimed in Section 5 and in the Ledger that every
  registered endpoint reports *exactly*
  `[propext, Classical.choice, Quot.sound]`.  That is false for
  `b2_fit_fails` and `b2_fit_fails_gated`, which report exactly `[propext]`.
  Both sentences now say "only axioms among ..." and give the actual sets.
* **R-Q51-2.** The note (opening status, Section 0 row (1), STATUS) and the E43
  gap-map STATUS said "seventeen scratch cells"; `GuardIn20W0` has **sixteen**
  cells `SBw n L + k` (`k` in `{0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16}`), as
  the note's own Section 2 lists.  Corrected in all four places, and
  `nL+L+2` in the STATUS is written `n * L + L + 2` to match the Lean cost.
* **R-Q51-3.** `verify_506_guard_q51.py` collected the `RAM46` registrations
  from the raw `AssemblyP1.lean`, so a registration wrapped in a comment block
  still counted as registered.  It now strips comments first, and a regression
  mutation ("registration commented out") is part of its suite.
* **R-Q51-4.** The "opening status" check of the verifier was
  `"E43 stays OPEN" in note`, which the STATUS line alone satisfies, so
  changing only the opening paragraph was accepted.  It now checks the opening
  `Status:` paragraph specifically, with a regression mutation.

## 1. The new module and registrations

Rebuilt in this session against the `/home/lubko/ap1-506/check` prefix
(which stops at `Noisy5BLGuardRAM21`): `Noisy5BLGuardRAM22`..`45` in
dependency order and then `Noisy5BLGuardRAM46` (12 s), one Lake invocation at
a time, `LEAN_NUM_THREADS=1`, `LAKE_JOBS=1`.  `#print axioms` was re-run by
loading the module (`lake env lean` on a probe file) and again through the root
build:

| endpoint | axioms |
|---|---|
| `powLoop_runs` | `[propext, Classical.choice, Quot.sound]` |
| `powSetup_runs` | `[propext, Classical.choice, Quot.sound]` |
| `powFinish_runs` | `[propext, Classical.choice, Quot.sound]` |
| `powCode_runs` | `[propext, Classical.choice, Quot.sound]` |
| `b2_fit_fails` | `[propext]` |
| `b2_fit_fails_gated` | `[propext]` |

All are subsets of `[propext, Classical.choice, Quot.sound]`; there is no
`sorryAx`.  The six registrations in `AssemblyP1.lean` (lines 2429-2434) are
exactly these six endpoints in the same order as `REG_46`, the import is
present at line 80, and no other `RAM46` line is registered.  Each statement
matches what the note says it proves: `powLoop_runs` gives the `11 j + 10`
loop with `p = 2^(i+j)` and the flag cleared, `powSetup_runs` writes
`m = n*L+L+2`, `m+1`, `p = 1`, flag `1` in 17 steps, `powFinish_runs` writes
`Pw = 256 p` and `SBw = Pw * Pw` in 7 steps, `powCode_runs` is the assembled
`SBw` computation, and the two `B2` theorems are the stated counterexamples.

**Verdict: PASS.**

## 2. What is proved vs not

* **The outer setup program.**  Only partly proved: `powCode` computes the
  layout base `SBw n L = Pw n L ^ 2` from `n` and `L`.  The sixteen scratch
  cells `SBw n L + k` are not written by any program; there is no
  `GuardIn20W0`-layout construction from the raw input.  The note says so in
  its opening status, Section 0 row (1), Section 2 and the STATUS.
* **`hCnt`/`hGMem`.**  Not dropped.  `GuardIn20W0` in
  `Noisy5BLGuardRAM45` still has `hGMem : GMem ...` and
  `hCnt : CntMem ...`; the note's Section 2 says exactly that.  The STATUS's
  "GuardIn20W0 (no hAcc/hQTab)" is accurate: those two are gone, `hCnt` and
  `hGMem` are not.
* **The `B2` word fit.**  Not discharged in general; `b2_fit_fails` and
  `b2_fit_fails_gated` show it cannot be, even under `GateFacts`.  The only
  proved branch is `L <= 17` (`b2_lt_width`, `Noisy5BLGuardRAM15`), and
  `e43_global_runsW` still takes the fit as the hypothesis `hfit`.
* **E43 stays OPEN.**  `e43_global_runsW` has the explicit total constant
  `C = 803542` (`K <= 803542 * (n * L + 1)`) but is conditional on
  `GuardIn20W0` and the `B2` fit, i.e. on the prepared input layout; the
  exact E43 theorem for `Psi_U` on the real input model is not proved, so the
  gap-map label `OPEN` is correct.  No endpoint of this packet is claimed
  that does not build.

**Verdict: PASS.**

## 3. Cost arithmetic

Recounted from the `Runs` rules and `block_runs` (`block` of `k`
instructions costs `2k+1`; `seq` adds 1; a loop head adds 1; `done` costs 1):

* `powSetup`: 8 instructions -> `2*8+1 = 17`.  Matches `powSetup_runs`.
* one successful `powLoop` iteration: loop head 1 + `seq` 1 + `powBody`
  block `2*2+1 = 5` + branch-yes `1 + (2*1+1) = 4` -> `11`.
* the final iteration: 1 + 1 + 5 + branch-no `1 + 1 = 2` + `done` 1 -> `10`.
* `j` successful iterations and the final one: `11 j + 10`.  Matches
  `powLoop_runs` (and `j = 0` gives 10).
* `powFinish`: 3 instructions -> `2*3+1 = 7`.  Matches.
* `powCode = powSetup; powLoop; powFinish`: `1 + 17 + (1 + (11 j + 10) + 7) =
  11 j + 36` with `j = Nat.log 2 (n*L+L+2)`.  Matches `powCode_runs`.

The `j` count is also correct: from `p = 2^i <= m < 2^(i+1)` the loop performs
`j` doublings and then one observation `2p > m` that does not move `p`, so
`p = 2^(i+j)` is the largest power of two at most `m`.  With
`W n L = Nat.log 2 (n*L+L+2) + 8` (`wordBits`) this is `O(log(nL))`, hence
`O(nL)`.  The q50 costs repeated in the STATUS (`6L+11`,
`16(nL)+136n+105`, `(16L+136)n+96GQ u+55`, `C = 803542`) are the q50 note's
reviewed figures and are not re-reviewed here.

**Verdict: PASS.**

## 4. Hypotheses

Every hypothesis is explicit and the preconditions are inhabited
(`GateFacts` holds e.g. at the Section-1 witness of `b2_fit_fails_gated`, and
`State (width n L)` with `reg 0 = n`, `reg 1 = L` exists since
`n, L <= Pw < 2^width`).

* `powLoop_runs`: `hM1`, `hP`, `h2pW`, `h1w`, `hlo`, `hhi` are used and
  necessary for the proof as written.  `hC` is *derivable* from `hP` and
  `hlo` (`2^i <= 2^(i+j) <= m`), so it is redundant but consistent.
* `powSetup_runs`: `hMW : n*L+L+3 < 2^w` is exactly the bound needed for the
  last addition; smaller bounds would not suffice.
* `powFinish_runs`: `h256W`, `hpW`, `hqW`, `hpPw` are the three word bounds and
  the definition of `Pw`; all are satisfiable.
* `powCode_runs`: `GateFacts` is the shared guard bundle (only `hW`, `hLP`,
  `hnLP`, `h235` are used here), and `hL2 : 2 <= L` is **unused by the proof**.
  A copy of the module with `hL2` deleted elaborates cleanly (9.5 s), so the
  theorem holds for every `L`; the hypothesis is redundant, not wrong.
  (R-Q51-5, not applied: dropping it would change the reviewed statement and
  the verifier hashes; recommended for the next packet.)

**Verdict: PASS** with the remark above.

## 5. Width and overflow

The state width is `w = width n L = 16 * W n L`, so the word bound is
`2 ^ width n L`.  Under `GateFacts n L u` every value ever written is below
that bound:

* `m = n*L+L+2 <= Pw^2` (`m_le_pw_sq`), and `m+1 <= Pw^2+1 <= Pw^3`;
* `p <= m <= Pw^2` and `rT = 2p <= 2m <= Pw^3` (`2 Pw^2 <= Pw^3` for
  `Pw >= 2`, `pw_sq_add_sq_le_cube`);
* `rPw = p*256 = Pw n L`, and `rSB = Pw^2`;
* the small constants are `1`, `2`, `256`.

The **largest intermediate value** is `rT` (or `rSB`), at most
`2 * Pw n L ^ 2`; the **largest bound used in the proof** is
`Pw n L ^ 3 < 2 ^ width n L` (`pw_pow_lt_width` with `a = 3 < 16` and
`W >= 35`).  `pow_work_bounds` supplies exactly the four bounds the proof
needs: `n*L+L+3 < 2^width`, `2*(n*L+L+2) < 2^width`, `256 < 2^width` and
`Pw * Pw < 2^width`.  No overflow is possible.

**Verdict: PASS.**

## 6. Note, gap map and verifier

* **Verifier rerun:** `python3 docs/research/verify_506_guard_q51.py` gives
  `OK: 83 checks, 20 mutations rejected` after the repairs (81/18 before).
* **Mechanism:** it does not match by name or substring for the declarations.
  It parses each declaration (`signature` up to the proof, whole body for
  definitions), normalises whitespace and compares the SHA-256 of the
  normalised text against `WHOLE_46`; a completeness check requires the set of
  declarations to equal `WHOLE_46`, and duplicates are rejected.  The program
  bodies, the `Runs` costs, the registrations and the E43 `NOTE`/`STATUS`
  agreement are checked the same exact way.
* **Further mutations:** besides its own suite I tried 23 more mutations, all
  rejected: statement-level ones (`powLoop` cost `11j+10 -> 11j+11`, flag
  conclusion `0 -> 1`, `powBody` hypothesis `m+1 -> m+2`, `T = p+p -> p`,
  setup value `nL+L+2 -> nL+L+1`, setup word bound weakened, finish `Pw ->
  p*256`, `hL2 : 2 ≤ L -> 3 ≤ L`, an extended conclusion, `rL = L -> n`),
  definition-level ones (`rN := 0 -> 1`, setup constant `2 -> 3`, finish
  constant `256 -> 255`, loop register `rC -> rP`), declaration-set ones (a
  new unpinned theorem, a renamed declaration), registration order, removed
  import, and gap-map/note mutations (STATUS wording, note-only STATUS,
  "hCnt/hGMem dropped", NOTE section citation, STATUS upgraded to closed).
* **Gap map:** the E43 entry still has exactly one `AUDIT`, `AUDIT-STATUS`,
  `NOTE` and `STATUS`; the `NOTE` cites Section 3 of the q51 note, the
  `STATUS` is the note's STATUS and the label is `OPEN`.
  `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: 1418 gap-map checks passed`.
* **Repairs:** R-Q51-3 (commented-out registrations now rejected) and
  R-Q51-4 (the opening Status paragraph is checked specifically).  Both have
  regression mutations in the suite.  The verifier still checks no proof
  term; the build does that.

**Verdict: PASS with repairs** R-Q51-3, R-Q51-4.

## 7. Failed-approach record

* (a) "Stating `powCode_runs` for an arbitrary `State w` made elaboration time
  out": consistent with the final statement being at `State (width n L)`;
  not re-run here, plausible.
* (b) "Destructuring a seven-conjunct `Exists` timed out; helper theorems
  conclude about `execBlock` and are projected": the current `powSetup_runs`
  does conclude about `execBlock powSetup s` and is projected (`hset.2.1`,
  ...), so the record matches the code.
* (c) "`decide` on `CodeWritesOnly ∅ powCode` does not synthesize a
  `Decidable` instance and is too expensive": `CodeWritesOnly` exists
  (`Noisy5BLGuardRAM28`), and the module indeed replaces it by a `NoStore`
  predicate with an induction over `Runs`; plausible.
* (d) "The first `RAM22` build was killed by the shared machine's memory
  pressure": **not verifiable from the sources**.  In this review session two
  build attempts were killed after about ten minutes with a finite command
  timeout and no new cgroup OOM kill, and with the timeout disabled
  `RAM44` (40 s), `RAM45` (33 s) and `RAM46` (12 s) built.  That neither
  confirms nor refutes the author's memory-pressure report, which concerned a
  different session.

**Verdict: PASS** (with (d) unconfirmed).

## 8. Root build

`lake build` (the library root `AssemblyP1`, single-threaded, foreground,
memory checked before: about 5 GB free, 12.9 GB available) completed
successfully with `10097` jobs, matching the note's figure, and the root's
`#print axioms` output confirms the six `RAM46` axiom sets above.
`lake build AssemblyP1.Noisy5BLGuardRAM46 --wfail` fails only on the
pre-existing unused-variable warning of `Noisy5BLGuardRAM43`; `RAM46` itself
is warning-free.  The build **was** possible here, against the locally
rebuilt prefix.

**Verdict: PASS.**

## Overall

The q51 packet is sound: the six registered endpoints build against a locally
rebuilt prefix and report only axioms among
`[propext, Classical.choice, Quot.sound]`; the cost arithmetic is exact; all
intermediate values fit `width n L`; and nothing claims E43 closed - the
scratch layout, `hCnt`/`hGMem` and the `B2` fit remain open prepared inputs.
The repairs are documentation (the axiom summary, the scratch-cell count) and
verifier hardening (comment-stripped registrations, a specific opening-status
check); the only Lean remark is the unused `hL2`, not applied.

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q51-1..4, E43 stays OPEN**
