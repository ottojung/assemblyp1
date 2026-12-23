# Independent Lean review of q63: the `3 <= u` re-thread through `RAM25`/`RAM26` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Independent review of the q63 packet on branch
`origin/research/506-s50-leanq63-20261223` at `67c7c6de`, reviewed on this
audit branch `research/506-s50-leanq63chk-20261223`, which merges current
`origin/optimal-noisy` (`6d3a74d8`) into that target. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). I did not
write the target; every claim below is checked from the source.

E43 stays **OPEN**. No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed or reviewed here. Exactly
`epsilon = 1/20` is in scope; the new links are chain links of the existing
1/20 guard and introduce no other noise rate.

Audited artifacts: [Noisy5BLGuardVUMChain25.lean](../../AssemblyP1/Noisy5BLGuardVUMChain25.lean),
[Noisy5BLGuardVUMChain26.lean](../../AssemblyP1/Noisy5BLGuardVUMChain26.lean),
the registration in [AssemblyP1.lean](../../AssemblyP1.lean), the q63 note
[lean-506-guard-q63-506.md](lean-506-guard-q63-506.md), the q63 verifier
[verify_506_guard_q63.py](verify_506_guard_q63.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md). Predecessor context:
[lean-506-guard-q62-506.md](lean-506-guard-q62-506.md),
[lean-506-guard-q62-review-506.md](lean-506-guard-q62-review-506.md)
(R-Q62-1) and [lean-506-guard-q61-506.md](lean-506-guard-q61-506.md).

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | New modules/registrations/statements/axioms | **PASS** |
| 2 | `3 <= u` re-threading and remaining `6 <= u` site list | **PASS** |
| 3 | Build evidence | **PASS** (with environment note) |
| 4 | Note/gap-map/verifier | **PASS with repairs** (R-Q63-1..3) |
| 5 | Scope/hygiene | **PASS** |

## 1. New modules, registrations, statements, axioms -- PASS

The packet adds two modules and exactly three theorems:

* [Noisy5BLGuardVUMChain25.lean](../../AssemblyP1/Noisy5BLGuardVUMChain25.lean):
  `bndGuard_runsHigh_any`, `lGuard_runsWHigh_any`; imports
  `Noisy5BLGuardRAM25`, `Noisy5BLGuardVUMChain21`, `Noisy5BLGuardVUMChain24`.
* [Noisy5BLGuardVUMChain26.lean](../../AssemblyP1/Noisy5BLGuardVUMChain26.lean):
  `bigCode_runs_any`; imports `Noisy5BLGuardRAM26`,
  `Noisy5BLGuardVUMChain24`.

No other declaration (no `def`, `instance`, `structure`, ...) occurs in
either module.

*Statements.* I extracted each signature from the source and compared it to
the original's signature after the stated substitution:
`bndGuard_runsHigh` -> `bndGuard_runsHigh_any` with `(hu : 6 ≤ u)` replaced
by `(hu : 3 ≤ u)`; `lGuard_runsWHigh` -> `lGuard_runsWHigh_any` with
`(hu6 : 6 ≤ u)` replaced by `(hu : 3 ≤ u)`; `bigCode_runs` ->
`bigCode_runs_any` with the `(hu3 : 3 ≤ u) (hu6 : 6 ≤ u)` pair replaced by
`(hu3 : 3 ≤ u)`. The normalized signatures are identical apart from those
substitutions: same binders, same `Runs` program, same conclusion, same
output register.

*Costs.* Unchanged from the originals and as stated in the note:
`7000 * (n * L + 1)` (`bndGuard_runsHigh_any`),
`400000 * (n * L + 1)` (`lGuard_runsWHigh_any`),
`800000 * (n * L + 1)` (`bigCode_runs_any`).

*Registration.* [AssemblyP1.lean](../../AssemblyP1.lean) imports both modules
and carries exactly one `#print axioms` line per theorem (lines 2515-2517).

*Axioms/banned tokens.* My own comment-stripped scan of both modules finds
no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `implemented_by`,
`unsafe`, `partial`, `opaque` or `extern` in code (the words occur only in the
module docstrings, which say none is used). `#print axioms` for all three
theorems in the root build reports exactly
`[propext, Classical.choice, Quot.sound]`.

## 2. Mathematical/proof content -- PASS

*The re-threading is a faithful copy.* I extracted each original theorem and
its `_any` version and compared them line by line after normalizing
whitespace and applying only the substitutions above:

* `bndGuard_runsHigh_any` is identical to `bndGuard_runsHigh` except
  `hu : 6 ≤ u` -> `hu : 3 ≤ u` and `tail_runs` -> `tail_runs_any`.
* `lGuard_runsWHigh_any` is identical to `lGuard_runsWHigh` except
  `hu6` -> `hu` at the `sBranch_runsW_any` and `bndGuard_runsHigh_any` calls.
* `bigCode_runs_any` is identical to `bigCode_runs` except the `hu6` binder is
  dropped and `lGuard_runsW` -> `lGuard_runsW_any` (fed `hu3`).

Every consumed link really takes `3 ≤ u`:
`Noisy5BLGuardVUMChain21.tail_runs_any` (`hu : 3 ≤ u`),
`Noisy5BLGuardVUMChain24.sBranch_runsW_any` and
`Noisy5BLGuardVUMChain24.lGuard_runsW_any` (`hu : 3 ≤ u`). The frame lemma
`bndStage_runs_frame` already takes `(hu : 3 ≤ u)` (RAM20), so the unchanged
`by omega` at its call site still discharges it.

*No gate-monotonicity misuse.* Neither new theorem derives a `gate` or
`gateSmall` fact at a smaller exponent. `hgate` and `hgateS` are hypotheses
passed directly to the links; `bigCode_runs_any` retains the original
`gateSmall_at_u34_of_gate hgate hL2` step (a weakening in the exponent
direction, inherited unchanged from `bigCode_runs`, not introduced by this
packet). The q61 standing failure (gate is antitone in the exponent) is not
re-attempted.

*Remaining `6 <= u` sites.* My own census reproduces the note exactly: the 17
named modules (RAM18, RAM22, RAM24, RAM29, RAM31, RAM33, RAM34, RAM35, RAM37,
RAM40, RAM45, RAM49, RAM50, RAM51, RAM52, Layout, SampleSize) contain 56
occurrences of `6 ≤ u` -- 55 theorem binders plus the one
`have hu6 : 6 ≤ u` inside `e43_guardSample` -- and RAM23 has exactly two
(`gateSmall_facts_at_u34`, `vumFits_at_u34_of_gateSmall`, both at `u + 34`).
The list is a remaining-target list, not a full census: RAM11, RAM19 and
RAM21 still carry `6 ≤ u` originals whose `_any` counterparts exist in
`Noisy5BLGuardVUM`/`Noisy5BLGuardVUMChain`/`Noisy5BLGuardVUMChain21`, and
`Noisy5BLGuardCost` has one non-binder proof-term occurrence. The `_any`
versions are added alongside the originals; the originals are not replaced.

## 3. Build evidence -- PASS (with environment note)

`/home/lubko/ap1-506/check` does not exist on this machine. I used the
session-51 check lake at
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake`
read-only: its `config` was copied, its `packages` symlinked, and its `build`
copied into this worktree. Neither check directory nor any other worktree was
modified. Builds were single-threaded in the foreground
(`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), with `lake 5.0.0-src+293d5d0` / Lean
`4.34.0`.

Memory before the first build: `62Gi total, 35Gi used, 0Gi free, 33Gi
buff/cache, 26Gi available`. The literal `free` figure is below the 6 GiB
line because the page cache holds the rest, but available memory is ample;
no build was OOM-killed or SIGKILLed, so no re-run was needed.

* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain25`: clean,
  `Build completed successfully (9446 jobs)`.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain26`: clean,
  `Build completed successfully (9446 jobs)`.
* `lake build --wfail AssemblyP1` (root, with the registration): exit 0,
  `Build completed successfully (10115 jobs)`.
* `#print axioms` for the three theorems: exactly
  `[propext, Classical.choice, Quot.sound]`.

## 4. Note/gap-map/verifier -- PASS with repairs (R-Q63-1..3)

*Note.* The note's claims match the code: module and theorem names, costs,
the consumed links, the `hu3`/`hu6` usage split, the 56/17 site list, the
RAM23 remark, the build job counts and the axiom report. Its predecessors
sentence was ambiguous about which "originals" live in RAM25/RAM26; R-Q63-3
narrows it. The note's `1653` gap-map count is base-relative: after merging
current `origin/optimal-noisy` the verifier prints `1657` (four checks from
the O7 off entry).

*Gap map.* E43 keeps `LABEL: OPEN` and the tree label `[OPEN] (E43)`; its
`STATUS` is verbatim the note's `STATUS` and says "E43 stays OPEN". The
`NOTE` cites the q63 note Section 3. After R-Q63-1 the `AUDIT`/`AUDIT-STATUS`
cite this review; no label was upgraded.

*Verifier.* `python3 docs/research/verify_506_guard_q63.py` prints
`OK: 115 checks, 27 mutations rejected`. It parses declarations with comments
stripped, pins every theorem statement exactly (so the costs in the
conclusions are pinned), rejects `private`/attributed/indented/`local`/
`scoped` declarations, rejects the banned tokens and any `6 ≤ u` in the new
code, pins the two imports' presence and the three registration lines, checks
the E43 entry and the note, and rejects every one of its 27 mutations. I
confirmed independently that `noncomputable`, `scoped`, `private def`,
attributed and indented declarations are rejected and the cost mutations
fail. Residual coverage limits, recorded rather than repaired in code: an
extra `import` line (the docstring said imports were pinned exactly; R-Q63-2
narrows that claim), an `attribute ...` line and an added `set_option` line
are not rejected by this verifier. The independent
[verify_506_guard_q63_review.py](verify_506_guard_q63_review.py) pins the
import lists exactly. These are verifier coverage limits, not Lean
correctness defects: the kernel checks the proofs and the statements were
compared exactly.

## 5. Scope/hygiene -- PASS

Exactly `epsilon = 1/20`: no new noise rate, model, goal or lower-bound claim
is introduced; the packet is a runtime-chain link of the existing guard. No
new axiom/`sorry`/`admit` (Section 1). No manuscript or slides change: the
target's diff against its base touches only `AssemblyP1.lean`, the two new
Lean modules, the q63 note, the E43 gap map entry and the q63 verifier. E43
stays OPEN and no milestone is claimed.

## Repairs made

* **R-Q63-1 (gap map / verifier pin).** The E43 `AUDIT`/`AUDIT-STATUS` still
  cited the q62 review after the q63 audit. Updated them to cite this review
  and its overall verdict, and updated the q63 verifier's AUDIT pin and the
  two corresponding mutations (q63 review -> q62 review; old audit-status
  string -> new one). No Lean statement changed.
* **R-Q63-2 (verifier docstring).** The q63 verifier's docstring claimed the
  modules "import exactly their pinned sources", but the check only tests
  presence. Narrowed the docstring to say so; the review verifier pins the
  import lists exactly. No code changed.
* **R-Q63-3 (note).** The predecessors sentence said "the originals live in
  RAM25 and RAM26" after listing consumed links whose originals are in RAM21
  and RAM24. Narrowed it to say that RAM25/RAM26 hold the originals of the
  two re-proved RAM25 links and of `bigCode_runs`, and that the consumed
  links' originals are `tail_runs` (RAM21) and `sBranch_runsW`/`lGuard_runsW`
  (RAM24).

## Evidence

- Target branch: `origin/research/506-s50-leanq63-20261223` @ `67c7c6de`.
- Audit branch: `research/506-s50-leanq63chk-20261223`, merging
  `origin/optimal-noisy` @ `6d3a74d8`; `git merge-tree` into
  `origin/optimal-noisy` is clean.
- Build: `LEAN_NUM_THREADS=1 LAKE_JOBS=1`, single-threaded, foreground;
  `.lake` reused read-only from
  `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check`.
- Axioms: `#print axioms` on the three theorems ->
  `[propext, Classical.choice, Quot.sound]`.
- `python3 docs/research/verify_506_guard_q63.py` ->
  `OK: 115 checks, 27 mutations rejected`.
- `python3 docs/research/verify_506_m2_gap_map.py` ->
  `OK: 1657 gap-map checks passed`.
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.
- `python3 docs/research/verify_506_guard_q63_review.py` ->
  `OK: 149 checks, 13 mutations rejected`
  (standard library only, no code shared with the q63 verifier,
  `18 MB` peak memory).

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q63-1..3, E43 stays OPEN**
