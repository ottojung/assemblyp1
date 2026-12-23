# Independent review of q62: `3 <= u` re-thread through `RAM18`/`RAM22`/`RAM24`

Review of the q62 packet (#506 milestone 3, exactly `epsilon = 1/20`, E43) on
branch `origin/research/506-s50-leanq62-20261223` at `9c834fc8` (merged with
`origin/optimal-noisy`), re-reviewed on this audit branch
`research/506-s50-leanq62chk-20261223`, which merges current
`origin/optimal-noisy` (`6eb9851b`) into that target.  Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).  q41-q61 and
all earlier stages are already reviewed and merged (q61 review: PASS with
repairs R-Q61-1..3); they are not re-reviewed except where q62 depends on
them.

E43 stays **OPEN**.  No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed or reviewed here.

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | New modules/registrations/statements/axioms | **PASS** |
| 2 | `3 <= u` re-threading and remaining `6 <= u` site list | **PASS** |
| 3 | Build evidence | **PASS** (with environment note) |
| 4 | Note/gap-map/verifier | **PASS with repair** (R-Q62-1) |
| 5 | Scope/hygiene | **PASS** |

## 1. New modules, registrations, statements, axioms -- PASS

The packet adds three modules,
[Noisy5BLGuardVUMChain18.lean](../../AssemblyP1/Noisy5BLGuardVUMChain18.lean)
(4 declarations), [Noisy5BLGuardVUMChain22.lean](../../AssemblyP1/Noisy5BLGuardVUMChain22.lean)
(2 declarations) and [Noisy5BLGuardVUMChain24.lean](../../AssemblyP1/Noisy5BLGuardVUMChain24.lean)
(2 declarations), and registers exactly these 8 theorems in
[AssemblyP1.lean](../../AssemblyP1.lean) (3 imports and 8 `#print axioms`
lines).

*Statements.* I compared the new statements against the originals by reading
the source. `sUMYes_runsW_any` / `sConj_runsW_any` / `sUMYes_runs_any` /
`sConj_runs_any` are the `Noisy5BLGuardRAM18` statements with
`(hu6 : 6 ≤ u)` replaced by `(hu : 3 ≤ u)` (and the gate wrapper uses
`GateFacts.of_gate ... hu` directly, which is valid because `GateFacts.of_gate`
takes `3 ≤ u`). `sBranch_runs_any` / `lGuard_runs_any` are the RAM22 statements
with `6 ≤ u` weakened to `3 ≤ u`. `sBranch_runsW_any` / `lGuard_runsW_any` are
the RAM24 statements with `6 ≤ u` weakened to `3 ≤ u`. No other hypothesis,
bound, output bit or conclusion changes.

*Costs.* The kernel-checked costs match the note and verifier pins:
`L * (974 * n + 7222) + 560` (`sUMYes_runsW_any`, `sUMYes_runs_any`),
`L * (974 * n + 7222) + 669` (`sConj_runsW_any`, `sConj_runs_any`),
`200000 * (n * L + 1)` (`sBranch_runs_any`, `sBranch_runsW_any`),
`400000 * (n * L + 1)` (`lGuard_runs_any`, `lGuard_runsW_any`).

*Axioms/banned tokens.* Each new module contains no `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `unsafe`, `opaque`, or `extern` (source
scan and verifier). `#print axioms` for all eight theorems reports exactly
`[propext, Classical.choice, Quot.sound]`.

## 2. Mathematical/proof content -- PASS

The re-threading is local and correct:

* `sUMYes_runsW_any` is the RAM18 proof with `umSmallStage_runs` replaced by
  `umSmallStage_runs_any` (`Noisy5BLGuardVUM`, takes `3 ≤ u`); this is the only
  use of the old `6 ≤ u` binder in the original. The rest of the proof body is
  unchanged (restore, `(S)` linear-test side already takes `3 ≤ u`, gate side
  exponent-free).
* `sConj_runsW_any` / `sUMYes_runs_any` / `sConj_runs_any` follow the same
  pattern: they pass `hu : 3 ≤ u` to `sUMYes_runsW_any` / `sConj_runsW_any` and
  to `GateFacts.of_gate` (which takes `3 ≤ u`).
* `sBranch_runs_any` uses `hu : 3 ≤ u` only for `sConj_runs_any` at the bumped
  exponent `u + 34`; the bump/gate/width arguments are unchanged. `vumFits_of_gate`
  is used as before and does not require a `u` lower bound beyond what
  `GateFacts`/gate provide.
* `lGuard_runs_any` uses `hu` only at `sBranch_runs_any` and
  `bndGuard_runs_any` (`Noisy5BLGuardVUMChain21`, takes `3 ≤ u`).
* `sBranch_runsW_any` replaces `vumFits_at_u34_of_gateSmall` (which required
  `6 ≤ u`) with `vumFits_at_u34_of_gateSmall_any` (`Noisy5BLGuardCapstone`, no
  `u` bound), and replaces `sConj_runsW` with `sConj_runsW_any`. No
  gate-monotonicity misuse: the `_any` capstone theorem supplies the width fit
  directly from `gateSmall` at `u + 34`.
* `lGuard_runsW_any` uses `hu` only at `sBranch_runsW_any` and
  `bndGuard_runs_any`.

The original theorems remain in RAM18/RAM22/RAM24 with their `6 ≤ u` binders;
the `_any` versions are added alongside, as claimed.

*Remaining `6 ≤ u` sites.* The note's list/count is accurate: 59 occurrences of
`6 ≤ u` in 19 modules, 58 theorem binders and 1 `have` in
`Noisy5BLGuardSampleSize`; RAM23 has 2 width-diagnostic sites at `u + 34`
(counted separately in the note's text). The 19 modules named in the note are
the ones carrying these sites (RAM18, RAM22, RAM24, RAM25, RAM26, RAM29, RAM31,
RAM33, RAM34, RAM35, RAM37, RAM40, RAM45, RAM49, RAM50, RAM51, RAM52, Layout,
SampleSize). The "chain above RAM21" phrasing is slightly informal (RAM18 is
not above RAM21) but the explicit module/count list is correct.

## 3. Build evidence -- PASS (with environment note)

Builds were single-threaded in the foreground (`LEAN_NUM_THREADS=1
LAKE_JOBS=1`) in this worktree, using a read-only symlink to
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages`
and hardlink-copied `.lake/build`/config from that check directory (not
modified). The packet requested `/home/lubko/ap1-506/check` and
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/repo/claudechk`;
neither exists on this machine; the session-51 check lake was used instead and
was not modified.

Memory before the first build: `Mem: 62Gi total, 34Gi used, 4.3Gi free, 27Gi
available` (so "free" was below the literal 6 GiB threshold but available
memory was ample; no OOM/SIGKILL occurred).

* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain18`: clean, `Build
  completed successfully (9391 jobs)`.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain22`: clean, `Build
  completed successfully (9398 jobs)`.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain24`: clean, `Build
  completed successfully (9445 jobs)`.
* `lake build AssemblyP1`: `Build completed successfully (10113 jobs)`.
* `#print axioms` for all eight theorems (via `lake env lean`): exactly
  `[propext, Classical.choice, Quot.sound]`.

## 4. Note/gap-map/verifier -- PASS with repair (R-Q62-1)

*Note.* The note's claims match the code: module names, theorem names, costs,
dependencies (`umSmallStage_runs_any`, `bndGuard_runs_any`,
`sConj_runs_any`/`sConj_runsW_any`, `vumFits_at_u34_of_gateSmall_any`), the
`6 ≤ u` site count/list, and the "E43 stays OPEN" conclusion are accurate.
It does not claim milestone completion, `(GUARD)`, Theorem SG/SP, or a general
lower bound.

*Gap map.* E43 remains `LABEL: OPEN`. The NOTE/STATUS cite the q62 note and
match the note's STATUS block exactly; no label upgrade. This review adds an
AUDIT/AUDIT-STATUS pair for q62 (repair R-Q62-1 context below).

*Verifier.* `python3 docs/research/verify_506_guard_q62.py` prints
`OK: 148 checks, 22 mutations rejected` on the original packet. It pins
declarations exactly (including modifier/attribute handling), rejects banned
tokens and non-theorem declarations, checks imports/registrations/cost
strings, compares the gap-map STATUS to the note STATUS, and runs a
statement-level mutation suite.

*Repair R-Q62-1 (verifier/gap-map audit pin).* The q62 verifier hardcoded the
E43 AUDIT/AUDIT-STATUS to the q61 review. After this audit, the gap-map AUDIT
should cite this review; leaving the stale q61 audit would hide the q62 audit.
I updated `verify_506_guard_q62.py` to require the q62 review AUDIT/AUDIT-STATUS
(and updated its mutation to target the q62 string), and updated the E43
AUDIT/AUDIT-STATUS lines accordingly. The NOTE/STATUS remain the q62 note's.

## 5. Scope/hygiene -- PASS

Exactly `epsilon = 1/20` is in scope; no other noise rate is introduced. No
new axiom/sorry/admit. No manuscript change. The packet does not claim
milestone completion or a general lower bound.

## Remaining checks / commands run

* `python3 docs/research/verify_506_guard_q62.py` -> `OK: 148 checks, 22 mutations rejected` (before R-Q62-1); re-run after R-Q62-1 -> `OK: 148 checks, 22 mutations rejected`.
* `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 564 gap-map checks passed`.
* `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
* `python3 docs/research/verify_506_guard_q62_review.py` -> `OK: 28 checks, 12 mutations rejected`.

## Repairs made

* **R-Q62-1.** Updated `docs/research/verify_506_guard_q62.py` and the E43
  gap-map AUDIT/AUDIT-STATUS to cite this q62 review (replacing the stale q61
  audit pin in the verifier/gap-map pair). No theorem statement changed.

## Evidence

- Target branch: `origin/research/506-s50-leanq62-20261223` @ `9c834fc8`.
- Audit branch: `research/506-s50-leanq62chk-20261223` (merges current
  `origin/optimal-noisy`).
- Build: `LEAN_NUM_THREADS=1 LAKE_JOBS=1`, lake `5.0.0-src+293d5d0` / Lean
  `4.34.0`, check lake symlinked read-only from
  `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check`.
- Axioms: `#print axioms` on all eight theorems -> `[propext, Classical.choice, Quot.sound]`.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q62-1, E43 stays OPEN**
