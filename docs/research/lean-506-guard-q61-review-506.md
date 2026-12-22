# Independent review of q61: the `(V)`/`(UM)` stage at every exponent, `3 <= u` through `RAM19`/`RAM21`

Review of the q61 packet (#506 milestone 3, exactly `epsilon = 1/20`, E43) on
branch `research/506-s50-leanq61-20261222` at `d6f12d96` (merged with
`origin/optimal-noisy` `204b1c00`), re-threaded on this review branch
`research/506-s50-leanq61chk-20261222`, which first merges the current
`origin/optimal-noisy` (`1d4ce216`; the E43 entry keeps the newer q61 lines).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
q41-q60 and all earlier stages are already reviewed and merged (q60 review:
PASS with repairs R-Q60-1..3); they are not re-reviewed except where q61
depends on them.

E43 stays **OPEN**. No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed or reviewed here.

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | New module and registrations; statements; axioms | **PASS** (repair R-Q61-1) |
| 2 | "Every exponent": no hidden `3 <= u` | **PASS** |
| 3 | Costs 41/115/115/465/53/525 and 519 | **PASS** |
| 4 | Re-threading through `RAM19`/`RAM21` and where it stops | **PASS** |
| 5 | What is proved vs not; E43 stays OPEN | **PASS** |
| 6 | Hypotheses, width and overflow | **PASS** |
| 7 | Note, gap map and verifier | **PASS with repairs** (R-Q61-2, R-Q61-3) |
| 8 | Failed-approach record | **PASS** |
| 9 | Root build | **PASS** |

## 1. The new module and its registrations -- PASS (repair R-Q61-1)

The packet adds three modules,
[Noisy5BLGuardVUM.lean](../../AssemblyP1/Noisy5BLGuardVUM.lean) (851 lines,
13 declarations), `Noisy5BLGuardVUMChain.lean` (2 declarations) and
`Noisy5BLGuardVUMChain21.lean` (2 declarations), and registers exactly these
13 theorems in `AssemblyP1.lean` (3 imports and 13 `#print axioms` lines).

*Statements.*  I extracted each new statement and its original from the
source and compared them as normalised text:
`umCode_runs_any`, `vumBody_runs_any`, `vumBody_inv_any`,
`vumLoop_runs_any`, `vumPre_runs_any`, `vumCode_runs_any` are exactly the
`Noisy5BLGuardRAM2` statements with the `(hu : 3 <= u)` binder dropped;
`umSmallStage_runs_any` is `Noisy5BLGuardRAM11.umSmallStage_runs` with
`6 <= u` weakened to `3 <= u`; `afterQ_runs_any`/`guardMid_runs_any`
(`Noisy5BLGuardRAM19`) and `tail_runs_any`/`bndGuard_runs_any`
(`Noisy5BLGuardRAM21`) are the originals with `6 <= u` weakened to
`3 <= u`.  Nothing else differs: same costs, same bounds, same output bits.

*Axioms.*  I rebuilt the three modules myself
(`lake build --wfail`, clean) and ran `#print axioms` on all thirteen: each
reports exactly `[propext, Classical.choice, Quot.sound]`, a subset of the
allowed axioms.  The registrations in `AssemblyP1.lean` are exactly the same
thirteen names.

*Repair R-Q61-1 (module docstring).*  The docstring of
`Noisy5BLGuardVUM` said that `vumFits_of_gate_any` is proved "for `u <= 3` by
monotonicity from exponent 3 (`VumFits_mono`), for `3 <= u` by
`vumFits_of_gate`".  The code does neither: it is one direct proof for all
`u`, `vumFits_of_gate`'s body with `gate_facts_any`.  The described route is
also impossible: `VumFits_mono` only lowers the exponent (`u' <= u`), and
the gate is antitone in the exponent, so there is no `VumFits` at `u < 3`
from exponent 3 (the note's failed-approach entry says exactly this).  The
docstring now describes the actual proof.

## 2. The "every exponent" claim -- PASS

The six stage theorems quantify over `{L n u : ℕ}` and carry no `u`
hypothesis at all (checked in the parsed statements, not by name).  The
`VumFits` bundle does not imply `3 <= u` (its `u`-dependent fields are
monotone in `u`), and the hypotheses are not vacuous at `u = 0`: in Lean I
checked `gate 2 0 80000000 = true` and hence
`VumFits 80000000 2 0 (fun _ _ => 0) (fun _ => 0)` by
`vumFits_of_gate_any`.  So the theorems really hold for every exponent, not
only `0,1,2`.  `umSmallStage_runs_any` still assumes `3 <= u`, and needs it:
it runs the stage at `u - 3` and rewrites `(u - 3) + 2 = u - 1`
(`umConjOK_sub_three` itself requires `3 <= u`).

## 3. The costs -- PASS

The note's table equals the kernel-checked `Runs` costs in the statements:
41 (`umCode`), 115 (`vumBody`, twice), 465 (`vumLoop`), 53 (`vumPre`),
525 (`vumCode`), 519 (small stage).  Recount from the components, using that
`Runs` counts every `seq`, `branch` and `loop` step exactly:
`115 = 1 + 15 + (1 + 57 + 41)` (`readCode` 15, `vCode` 57, `umCode` 41);
`465 = 1 + 4 * (115 + 1)` (four letters, four `more` steps, one `done`);
`525 = 1 + 53 + (1 + 465 + 5)` (`vumEpi` 5);
`519 = 1 + 53 + 465`.
The side claim `525 <= 256 * (n * L) + 64` is a loose arithmetic bound
(`n * L >= 2` gives `256 * 2 + 64 = 576`), not a tight statement about the
run; it is true, and the note does not present it as tight.

## 4. Re-threading through `RAM19`/`RAM21`, and where it stops -- PASS

From the original proofs: `afterQ_runs` uses `6 <= u` only to derive
`3 <= u` for `qCode_runs` (`Noisy5BLGuardRAM6`) and `afterVum_runs`
(`Noisy5BLGuardRAM19`, whose binder is already `3 <= u`);
`guardMid_runs` uses it only at `afterQ_runs`; `tail_runs` only at
`guardMid_runs`; `bndGuard_runs` only at `bndStage_runs_frame` (binder
already `3 <= u`) and `tail_runs`.  The four `_any` versions are exactly
those derivations, so goal (2) really is partial as the ledger says: the
re-thread stops at the next consumer, `Noisy5BLGuardRAM22` line 406, which
still calls `bndGuard_runs` under `hu6 : 6 <= u` (the `...W` variants in
`RAM33` also still carry `6 <= u`).

The remaining-site count is right: 59 occurrences of `6 <= u` in the 19
listed modules.  Precisely, 58 are theorem binders `(x : 6 <= u)` and one is
a derived `have hu6 : 6 <= u` in `Noisy5BLGuardSampleSize` line 306.  The two
in `Noisy5BLGuardRAM23` are indeed width diagnostics at exponent `u + 34`
(`gateSmall_facts_at_u34`, `vumFits_at_u34_of_gateSmall`), not chain
admissibility binders.  `Noisy5BLGuardCost` line 59 is a proof-internal
inequality, not a binder, and is correctly not listed.

## 5. What is proved vs not -- PASS

All thirteen endpoints build, and the root `AssemblyP1` builds (Section 9).
No endpoint is claimed that does not build.  E43 is correctly kept OPEN and
labelled OPEN: the exact E43 theorem is not proved -- the whole-guard
capstone still needs `6 <= u` (`e43_global_runsW_all_layout` takes both
`hu3` and `hu6`, and `e43_guardSample` assumes `6 <= u`), so the q61 work
strengthens the runtime chain without closing E43.  The note claims no
capstone.

## 6. Hypotheses, width and overflow -- PASS

*Hypotheses.*  Each `_any` statement has exactly the original hypotheses
minus (or weakened from `6 <= u` to `3 <= u`), so none is stronger than
needed relative to the original; none is vacuous (Section 2).

*Width.*  `width n L = 16 * W n L` with `W n L = log2(n L + L + 2) + 8`;
under the gate `W >= 35` (`gate_facts_any`), so `width >= 560`.  In
`vumFits_of_gate_any` every intermediate is bounded by a power `Pw n L ^ k`
with `k < 16`, so every intermediate is below `Pw^16 = 2^(16 W) = 2^width`.
The largest is the squared-difference-times-`5n` value `D * D * (5 * n)`
with `D <= Pw^6`: it is bounded by `Pw^14 = 2^(14 W n L)`, two `W`-bit
factors below the machine width `2^(16 W n L)` (`14 < 16` is the binding
constraint).  The largest value bounded by a `VumFits` field is
`hRHSv <= Pw^12`.

## 7. The note, the gap map and the verifier -- PASS with repairs (R-Q61-2, R-Q61-3)

*Verifier run.*  [verify_506_guard_q61.py](verify_506_guard_q61.py) prints
`OK: 93 checks, 36 mutations rejected` on the packet as received (94/42
after the repairs).  Its pins are by parsed declaration, not by name or
substring: comments are stripped, declarations are parsed, each normalised
statement is compared exactly, and completeness, duplicate-name, import and
banned-keyword checks are separate.  The gap-map entry is parsed into fields
and its `STATUS` must equal the note's; the registration list is exact.

*Extra mutations.*  I tried 22 further mutations of my own, including
statement-level ones: costs (`519->518`, `115->114`, `53->54`), a side bound
(`+64 -> +63`), a dropped hypothesis (`afterQ`'s `hu`), exponent changes
(`3 <= u` to `2 <= u` / `4 <= u`), a changed `gate_facts` conclusion
(`u <= Pw` to `u + 1 <= Pw`), a loop output register, changed `K` bounds,
a renamed registration, a removed import, the gap-map label and verdict, and
note text.  18 were rejected; 4 survived:

* a `private def` added to `Noisy5BLGuardVUM`;
* a `private theorem` added to `Noisy5BLGuardVUM`;
* a `local instance` added to `Noisy5BLGuardVUM`;
* `Cost `519`` changed to `Cost `520`` in the note (the number 519 occurs
  elsewhere in the note, and only the bare number was checked).

*Repair R-Q61-2 (verifier).*  The declaration scan only matched declarations
starting at column 0 with `theorem`/`lemma`/`def` (the extra-declaration scan
covered `private`/`protected`/`noncomputable` but not `local`/`scoped`), so
`private`, attributed or indented declarations escaped it.  `declarations`
now keeps attributes and modifiers in the pinned statement and finds
indented declarations, `definitions` accepts the modifiers, and the
extra-declaration scan accepts `local`/`scoped`.  The three surviving
mutations above are now rejected, and the packet verifier's own suite grows
by six mutations (42 total).

*Repair R-Q61-3 (verifier).*  The note check now pins `Cost `519`` exactly;
the fourth surviving mutation is now rejected.

[verify_506_guard_q61_review.py](verify_506_guard_q61_review.py) records the
18 new mutations of this review (all rejected).

*Gap map.*  Entry E43 has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
`STATUS` line.  The `AUDIT`/`AUDIT-STATUS` pair is replaced by this review's
(the q60 pair was there before); the q61 `NOTE`/`STATUS` are kept, since
they are accurate as reviewed (Section 4).  `python3
docs/research/verify_506_m2_gap_map.py` prints OK and `python3
scripts/check-research-docs.py` passes.

## 8. The failed-approach record -- PASS

"Reproving `VumFits` at a small exponent from the exponent-3 bundle by gate
monotonicity": `VumFits_mono` is downward (`u' <= u`), and `gate L u n`
implies `gate L u' n` only for `u' <= u`, so no `gate L 3 n` follows from
`gate L u n` at `u < 3`; `gate_facts_any` is needed instead.  This is
accurate as far as the sources show, and is exactly the route the repaired
docstring had wrongly attributed to the proof.

## Observations without repair

* The note says `vumCode_runs` passes `3 <= u` to `vumFits_of_gate`; the
  proof also passes it to `vumPre_runs` and `vumLoop_runs`.  These chain to
  the same `gate_facts hgate hL hu`, so the conclusion -- that the only
  mathematical content of `3 <= u` in the stage is the gate facts -- is
  unaffected.  The sentence is incomplete, not wrong.
* The note's header says the branch is based on `origin/optimal-noisy`
  (`6446757f`); at the reviewed tip the branch has merged `204b1c00`, and
  this review branch merges `1d4ce216`.  Stale, not false when written.

## Build and environment evidence

All builds single-threaded (`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), in the
foreground, with free memory checked first, against `.lake/build` and the
config copied from `/home/lubko/ap1-506/check` and its `.lake/packages`
symlinked read-only (that directory is not modified).

* `lake build --wfail AssemblyP1.Noisy5BLGuardVUM`: clean (77 s,
  9383 jobs); `...VUMChain` and `...VUMChain21`: clean (9394 jobs).
* `lake build AssemblyP1`: `Build completed successfully (10110 jobs)`.
  The root build is run without `--wfail` only because
  `Noisy5BLGuardRAM43` carries a pre-existing unused-variable warning
  unrelated to this packet; the three new modules are `--wfail` clean.
* Two earlier build attempts were killed by the environment (shared 16 GB
  host, no swap) with `SIGKILL` and no Lean or Lake diagnostic; the
  identical commands then succeeded.  No build error was ever reported by
  Lean or Lake itself.

## Repairs made on this branch

* **R-Q61-1**: `Noisy5BLGuardVUM` module docstring now describes the actual
  proof of `vumFits_of_gate_any` (direct, with `gate_facts_any`) instead of
  an impossible monotonicity split.  Comment only; no statement changed.
* **R-Q61-2**: `verify_506_guard_q61.py` now rejects `private`, attributed
  and indented declarations (and `local`/`scoped` instances), with six new
  mutations in its suite.
* **R-Q61-3**: `verify_506_guard_q61.py` now pins the small-stage cost
  `Cost `519`` exactly, with its mutation.
* The E43 `AUDIT`/`AUDIT-STATUS` pair now cites this review and its verdict;
  [verify_506_guard_q61_review.py](verify_506_guard_q61_review.py) is added.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q61-1..3, E43 stays OPEN**
