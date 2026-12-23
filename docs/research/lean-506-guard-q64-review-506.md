# Independent Lean review of q64: the `3 <= u` re-thread through `RAM29`-`RAM37` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Independent review of the q64 packet on branch
`origin/research/506-s50-leanq64-20261223` at `97983275`, reviewed on this
audit branch `research/506-s50-leanq64chk-20261223`, which merges
`origin/optimal-noisy` (`55a93efb`, then `8d000a9e`; final merge commit
`83a89a39`) into that target. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). I did not
write the target; every claim below is checked from the source.

E43 stays **OPEN**. No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed or reviewed here. Exactly
`epsilon = 1/20` is in scope; the new links are chain links of the existing
1/20 guard and introduce no other noise rate.

Audited artifacts: [Noisy5BLGuardVUMChain29.lean](../../AssemblyP1/Noisy5BLGuardVUMChain29.lean),
[Noisy5BLGuardVUMChain31.lean](../../AssemblyP1/Noisy5BLGuardVUMChain31.lean),
[Noisy5BLGuardVUMChain33.lean](../../AssemblyP1/Noisy5BLGuardVUMChain33.lean),
[Noisy5BLGuardVUMChain34.lean](../../AssemblyP1/Noisy5BLGuardVUMChain34.lean),
[Noisy5BLGuardVUMChain35.lean](../../AssemblyP1/Noisy5BLGuardVUMChain35.lean),
[Noisy5BLGuardVUMChain37.lean](../../AssemblyP1/Noisy5BLGuardVUMChain37.lean),
the registration in [AssemblyP1.lean](../../AssemblyP1.lean), the q64 note
[lean-506-guard-q64-506.md](lean-506-guard-q64-506.md), the q64 verifier
[verify_506_guard_q64.py](verify_506_guard_q64.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md). Predecessor context:
[lean-506-guard-q63-506.md](lean-506-guard-q63-506.md),
[lean-506-guard-q63-review-506.md](lean-506-guard-q63-review-506.md)
(R-Q63-1..3), [lean-506-guard-q62-506.md](lean-506-guard-q62-506.md) and
[lean-506-guard-q62-review-506.md](lean-506-guard-q62-review-506.md)
(R-Q62-1).

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | New modules/registrations/statements/axioms | **PASS** |
| 2 | `3 <= u` re-threading and remaining `6 <= u` site list | **PASS** |
| 3 | Build evidence | **PASS** |
| 4 | Note/gap-map/verifier | **PASS with repairs** (R-Q64-1..4) |
| 5 | Scope/hygiene | **PASS** |

## 1. New modules, registrations, statements, axioms -- PASS

The packet adds six modules and **28** theorems (not 21; R-Q64-1):

* [Noisy5BLGuardVUMChain29.lean](../../AssemblyP1/Noisy5BLGuardVUMChain29.lean):
  `restore_sBranch_runs_any`, `uThenS_runs_any`, `uSPrim_runs_any`,
  `vThen_runs_any`, `gThen_runs_any`, `smallCode_runs_any`;
* [Noisy5BLGuardVUMChain31.lean](../../AssemblyP1/Noisy5BLGuardVUMChain31.lean):
  `e43_runs_any`;
* [Noisy5BLGuardVUMChain33.lean](../../AssemblyP1/Noisy5BLGuardVUMChain33.lean):
  `afterQ_runsW_any`, `guardMid_runsW_any`, `tail_runsW_any`,
  `bndGuard_runsW_any`, `sBranch_runsW_any`, `lGuard_runsW_any`,
  `bigCode_runsW_any`;
* [Noisy5BLGuardVUMChain34.lean](../../AssemblyP1/Noisy5BLGuardVUMChain34.lean):
  `restore_sBranch_runsW_any`, `uThenS_runsW_any`, `uSPrim_runsW_any`,
  `vThen_runsW_any`, `gThen_runsW_any`, `smallCode_runsW_any`,
  `e43_runsW_any`, `e43_runsW_at_any`, `smallCode_runs_fixed_any`,
  `e43_runs_fixed_any`;
* [Noisy5BLGuardVUMChain35.lean](../../AssemblyP1/Noisy5BLGuardVUMChain35.lean):
  `e43_after_pre_runs_any`;
* [Noisy5BLGuardVUMChain37.lean](../../AssemblyP1/Noisy5BLGuardVUMChain37.lean):
  `e43_total_runsW_any`, `e43_total_boundW_any`, `e43_total_runsW_at_any`.

The modules contain only theorems: no `def`, `instance`, `structure`,
`axiom`, `constant`, `opaque` or `example`, and the only other commands are
`import`, `set_option`, `namespace`, `open` and `end`.

*Statements.* I extracted each of the 28 signatures and the corresponding
original signature from the source (comments stripped, whitespace
normalised) and compared them after the only allowed substitution: the
`(hu6 : 6 ≤ u)` binder dropped and, where the original had one, the
`(hu3 : 3 ≤ u)` binder kept (for `RAM33`'s four `hu : 6 ≤ u` binders,
`hu : 3 ≤ u`). All 28 are identical apart from the theorem-name suffix:
same binders, same `Runs` program, same `K ≤` cost, same output register and
conclusion.

*Costs.* Unchanged from the originals, and every one of the note's 28 cost
rows equals the code's bound (re-checked by the independent audit verifier).
`#print axioms` for all 28 in the root build reports exactly
`[propext, Classical.choice, Quot.sound]`; the comment-stripped scan of the
six modules finds no `sorry`, `admit`, `axiom`, `constant`,
`native_decide`, `implemented_by`, `unsafe`, `partial`, `opaque` or `extern`.

*Registration.* [AssemblyP1.lean](../../AssemblyP1.lean) imports the six
modules and carries exactly one `#print axioms` line per theorem (28
lines).

## 2. Mathematical/proof content -- PASS

*The re-threading is kernel-checked.* Every one of the 28 statements
carries `3 ≤ u` and none carries `6 ≤ u`; the proofs are checked by the
kernel in the root build (Section 3), so no `6 ≤ u` fact can be consumed
unnoticed. The external `_any` links consumed are all available at
`3 ≤ u` (or, for the Capstone diagnostic, with no `u` hypothesis):
`Noisy5BLGuardVUMChain24.sBranch_runsW_any` (`hu : 3 ≤ u`),
`Noisy5BLGuardVUMChain26.bigCode_runs_any` (`hu3 : 3 ≤ u`),
`Noisy5BLGuardVUMChain18.sConj_runsW_any` (`hu : 3 ≤ u`) and
`Noisy5BLGuardCapstone.vumFits_at_u34_of_gateSmall_any` (no `u` binder);
the rest are this packet's own earlier links, in the acyclic order
`VUMChain29` -> `31` -> `33` -> `34` -> `35` -> `37`.

*No gate-monotonicity misuse.* The gate facts used are
`uWordFits_of_gate`/`uStatFits_of_gate` at the same `u` as the hypothesis
`gate L u n = true`; `gateSmall_at_u34_of_gate`, which derives the weak gate
at `u + 34` from the strong gate at `u` (weakening the exponent, the valid
direction for an antitone gate); `GateFacts.of_gateSmall` and
`vumFits_at_u34_of_gateSmall_any` at the bumped exponent `u + 34`, after
`bumpUW_spec` has put `u + 34` in the register; and `gate_eq_true_iff` only
to extract numeric bounds. No lemma is used to raise an exponent (to pass
from `gate L u' n` to `gate L u n` with `u ≤ u'`), and the q61 standing
failure is not re-attempted.

Spot checks of the note's structural claims: `afterQ_runsW`'s `6 ≤ u`
binder is inert (its original body never mentions `hu`); `uThenS_runs` uses
`hu6` only at `restore_sBranch_runs`; `bndStage_runs_frame` already takes
`(hu : 3 ≤ u)` (RAM20, line 418); `sConj_runsW_any` and
`sBranch_runsW_any` take `(hu : 3 ≤ u)`.

*Remaining `6 <= u` sites.* My own census reproduces the note exactly: 67
occurrences in 24 modules, with matching per-module counts (`RAM34` 10,
`RAM33` 7, `RAM29` 6, `RAM52` 6, `RAM18` 4, `RAM51` 4, ...). The 22-in-9
aggregation is exact as "not covered by a chain `_any` link"; strictly,
`RAM23`'s `vumFits_at_u34_of_gateSmall` does have the non-chain diagnostic
`vumFits_at_u34_of_gateSmall_any` in `Noisy5BLGuardCapstone`, so the
no-`_any`-at-all count is 21. R-Q64-2 narrows the wording; the census
itself is correct. The originals are not replaced, and E43 stays OPEN.

## 3. Build evidence -- PASS

`/home/lubko/ap1-506/check` does not exist on this machine. I used the
session-51 check lake at
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake`
read-only: its `config` was copied, its `packages` symlinked, and its
`build` copied into this worktree. Neither that check directory nor any
other worktree was modified (the build copy on the ext3 volume is slow and
was resumed once; it does not touch the source).

Memory before the builds: `62Gi total, 34-35Gi used, 0-2Gi free,
26-28Gi available` -- above the 6 GiB available requirement (the literal
`free` figure is held down by the page cache). Builds were single-threaded
and in the foreground (`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), one at a time:

* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain29`: `Build completed successfully (9446 jobs)`.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain31`: `Build completed successfully (9448 jobs)`.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain33`: `Build completed successfully (9443 jobs)`.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain34`: `Build completed successfully (9450 jobs)`.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain35`: `Build completed successfully (9451 jobs)`.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain37`: `Build completed successfully (9452 jobs)`.
* `lake build --wfail AssemblyP1` (root, with the registrations): `Build completed successfully (10121 jobs)`.

No build was OOM-killed or SIGKILLed, so no identical re-run was needed.
The job counts reproduce the note's Section 7 exactly (the copied build was
from an older checkout, so the first build recompiled the dependency
closure; all of it single-threaded).

## 4. Note/gap-map/verifier -- PASS with repairs (R-Q64-1..4)

*Note.* The note's claims match the code (module and theorem names, costs,
consumed links, the `hu3`/`hu6` split, the census, the build job counts and
the axiom report), with three exceptions: the theorem count (28, not 21;
R-Q64-1), the `RAM23` site convention (R-Q64-2) and the gap-map check count
(`1671` is base-relative; the merged branch printed `1699` at `55a93efb` and
`1706` at `8d000a9e`; R-Q64-3).

*Gap map.* E43 keeps `LABEL: OPEN` and the tree label `[OPEN] (E43)`; its
`NOTE` cites the q64 note Section 6, its `STATUS` is verbatim the note's
`STATUS` and says "E43 stays OPEN", and its `AUDIT`/`AUDIT-STATUS` now cite
this review's Section Overall verdict (R-Q64-4). No label was upgraded.

*Verifier.* `python3 docs/research/verify_506_guard_q64.py` prints
`OK: 288 checks, 27 mutations rejected` (0.59 s, 19.6 MB peak RSS, standard
library only). It pins each of the 28 statements exactly (I re-derived the
pins from the source: they are the actual declarations), rejects
`private`/`protected`/`noncomputable`/`local`/`scoped` and attributed or
indented declarations, pins the costs through the statements, pins the
imports and registration lines, pins the census and the remaining-site
dict, and rejects all 27 broken variants. I probed it independently: an
extra `set_option`, `attribute`, `notation` or `#eval` line, and a
proof-body edit, survive -- residual coverage limits (the proof-body edits
are by design: the verifier checks no proof term, the build does).
Cosmetic only: `REG_LINES = REG_LINES` and a `... if False else ...`
expression.

*Independent audit verifier.*
[verify_506_guard_q64_review.py](verify_506_guard_q64_review.py) shares no
code with the q64 verifier and prints
`OK: 716 checks, 13 mutations rejected` (1.5 s, 18.4 MB peak RSS, standard
library only).

## 5. Scope/hygiene -- PASS

Exactly `epsilon = 1/20`: no new noise rate, model, goal or lower-bound
claim; the packet is a runtime-chain link of the existing guard. No new
axiom/`sorry`/`admit` (Section 1). No manuscript or slides change: the
three packet commits touch only `AssemblyP1.lean`, the six new Lean
modules, the q64 note, the E43 gap-map entry and the q64 verifier. E43
stays OPEN and no milestone is claimed; the note says no milestone
completion, `(GUARD)`, Theorem SG/SP or general lower bound.

## Repairs made

* **R-Q64-1 (note, gap map, verifier docstring).** The note said
  "Twenty-one theorems" and "All 21 theorems are registered": that is the
  count of the second Lean commit only (21 theorems in
  `VUMChain33`-`37`). The packet's first commit adds 7 more in
  `VUMChain29`/`31`, so the packet total is 28. Corrected in the note
  (header, Section 0 rows, Section 2, Section 6, `STATUS`, Section 7 axiom
  line, ledger), in the E43 `STATUS` quote and in the q64 verifier
  docstring. No Lean statement changed.
* **R-Q64-2 (note Section 6, `STATUS`, gap-map `STATUS`, verifier
  docstring).** "Sites without a `3 <= u` `_any` counterpart: 22 in 9
  modules (`RAM23` 2, ...)" is exact only under the convention "no chain
  `_any` link": `RAM23`'s `vumFits_at_u34_of_gateSmall` does have the
  non-chain diagnostic `vumFits_at_u34_of_gateSmall_any` (Capstone), so
  the strict no-`_any`-at-all count is 21. The wording now states the
  convention and both counts; the number 22 and the per-module counts are
  unchanged.
* **R-Q64-3 (note Section 7).** The note's `OK: 1671 gap-map checks
  passed` is base-relative. The note now says so; on the audit branch the
  figure grows with `optimal-noisy` (`1699` after the merge at `55a93efb`,
  `1706` after the merge at `8d000a9e`).
* **R-Q64-4 (gap map, q64 verifier).** E43's `AUDIT`/`AUDIT-STATUS` still
  cited the q63 review; they now cite this review's Section Overall verdict
  (`PASS with repairs R-Q64-1..4, E43 stays OPEN`), and the q64 verifier's
  `AUDIT`/`AUDIT-STATUS` pins were updated to match. `LABEL` stays OPEN.

## Evidence

- Target branch: `origin/research/506-s50-leanq64-20261223` @ `97983275`.
- Audit branch: `research/506-s50-leanq64chk-20261223`, merging
  `origin/optimal-noisy` @ `55a93efb` (merge `019ffbdc`) and @ `8d000a9e`
  (merge `83a89a39`); `git merge-tree --write-tree origin/optimal-noisy HEAD`
  is clean (tree `5713d5b6`).
- Build: `LEAN_NUM_THREADS=1 LAKE_JOBS=1`, single-threaded, foreground;
  `.lake` reused read-only from
  `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check`.
- Axioms: `#print axioms` on all 28 theorems ->
  `[propext, Classical.choice, Quot.sound]`.
- `python3 docs/research/verify_506_guard_q64.py` ->
  `OK: 288 checks, 27 mutations rejected`.
- `python3 docs/research/verify_506_guard_q64_review.py` ->
  `OK: 716 checks, 13 mutations rejected`.
- `python3 docs/research/verify_506_m2_gap_map.py` ->
  `OK: 1706 gap-map checks passed` (base-relative; `1671` at the packet base).
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q64-1..4, E43 stays OPEN**
