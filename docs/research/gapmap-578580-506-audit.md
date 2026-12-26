# Audit: gap-map merges 577-580 / pending-row record (506 P5)

## Question

Is the gap-map update on `origin/research/506-s51-gapmapupdate578580-20261226`
(commit `0262a5ff7601a658eb205773e3bc361f38f00ee1`, "research: record merges
577-580 and pending audits in LC map (#506)") a factual, scope-safe bookkeeping
update against `origin/optimal-noisy`?

## Result

**PASS (factual / scope-safe). No repairs needed.**

The target branch is merge-clean on `origin/optimal-noisy` and changes only
`docs/research/list-completeness-map-506.md`. The added section records merged
commits 577-580 and two pending (not-merged) row notes; the claims checked are
factual, explicitly hedged where they are only packet-reported, and make no new
theorem/closure claim. Scope lock is intact.

## Scope-lock check (M2, #506)

Re-read controlling plan `docs/research/joint-input-linear-goal-506.md`
(2026-12-08, four milestones). The audited diff touches only the M2 working map
(`list-completeness-map-506.md`) and adds a bookkeeping record. It does not
change the goal, does not introduce other noise rates, does not claim a general
lower bound, and does not claim milestone completion. The added text explicitly
states "Factual bookkeeping only ... not a new proof, not an audit, not a
closure claim" and "do not by themselves close LC-O1..LC-O4/FC or milestone 2".

## Evidence (independent checks)

Base / merge-cleanliness:
- `git merge-base origin/optimal-noisy 0262a5ff` = `e57703ea87b4e08af575a2f5ba1212f0bd0d5877` = `origin/optimal-noisy` HEAD.
- `git diff --name-status origin/optimal-noisy..0262a5ff` = `M docs/research/list-completeness-map-506.md` only (no verifier changes).
- Target is one commit ahead of `origin/optimal-noisy`.

Merge 577-580 factual check (commit hashes/messages verified on
`origin/optimal-noisy`):
- Merge 577 is exactly four commits labeled `(merge 577)`: `4a64ae2545f06411267b1d7e655e817d8f90fa5c` ("Integrate Lemma PC merge-prep (042272dd) (merge 577)"), `5ba6fbddd39559c3ef4a359779a67bd3721c1072` ("Integrate Lemma UNIT Euler half fix merge-prep (31217548) (merge 577)"), `7e79ee4f4cf6416077e2e722b8aa84bdb057524f` ("Integrate BAL/TWO meters integration prep (02ce2a24) (merge 577)"), `f7a105a8c12eab383a7f187d1829dccf59740a1f` ("Integrate paper Section 8 part 3 integration prep (890e6976) (merge 577)"). All are ancestors of `origin/optimal-noisy`. The note's parenthetical summary is compressed but matches the commit subjects.
- Merge 578: `3c5ee40b4a22d966bfc3960481ca4928228f3054` "Integrate paper Section 8 part 4 + audit (8382f236,b3985eb4) (merge 578)" — matches.
- Merge 579: `550f8b71bbb6b69a3d0ae9b6f5dd39004ff3dfcc` "Integrate periodicrunh repair chain integration (89270bb7) (merge 579)" — matches.
- Merge 580: `e57703ea87b4e08af575a2f5ba1212f0bd0d5877` "Integrate periodicrunh chain integration audit PASS (8bf443ae) (merge 580)" — matches; this is `origin/optimal-noisy` HEAD at record time and at audit time.

Pending (not merged) factual check:
- `87d92331632b95a261ae8a6c0fbdd2e7043b02b9` (`research/506-s51-row29const-20261226`) subject "docs: explicit constants for session-44/45/46 rows and K_M (#506)" exists and is NOT an ancestor of `origin/optimal-noisy`. Source note `docs/research/row-constants-506.md` (on that commit) states `Status: **research note, proof-hygiene constant extraction; not audited; not Lean-checked.**` — matches the map's quoted status.
- `1fc2e68813438bff4e668ff8b1a73740b7397f23` (`research/506-s51-threeblocknext-20261226`) subject "research: 3-block row-inheritance Full_3 cost and DA obstruction (#506)" exists and is NOT an ancestor of `origin/optimal-noisy`. Source note `docs/research/three-block-next-506.md` (on that commit) states `Status: small exact note; not independently audited; not Lean-checked.` — matches the map's quoted status.
- The map labels both as "reported audit status, not re-verified here" with "packet-reported status: PASS with minor repairs"; this is an appropriately hedged record, not an independent audit claim.

No-new-claim / no-leaf-change check:
- New section is headed "Update: merge/pending record..." and labeled factual bookkeeping / no proof / no audit / no closure claim; "No leaf label is changed"; "do not by themselves close LC-O1..LC-O4/FC or milestone 2".
- The diff touches no leaf labels, no theorem statements, and no constants outside the appended record section.

Verifiers / doc checks (run on `origin/optimal-noisy` worktree; target diff is map-only and the gap-map verifier does not read the map):
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1844 gap-map checks passed`.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Epistemic class

Audit record (source-fact / repository-state verification). Not a mathematical
proof, not Lean-checked, not a closure claim.

## Assumptions / scope

- Audit is limited to the target diff (`docs/research/list-completeness-map-506.md`) against `origin/optimal-noisy` = `e57703ea`.
- "PASS with minor repairs" for the two pending branches is reported by the target note and was not re-verified here (the note states this explicitly).
- No Lean build was required (no `.lean` changes).

## Failed approaches / notes

- `grep` in this shell environment produced a floating-point exception on a piped `git log`; commit-presence checks were re-done with `python3` filtering and direct `git show`/`git merge-base --is-ancestor`. This is an environment artifact, not a repository issue.

## Recommended next packet

No repair packet needed for this map update. Next useful M2 bookkeeping step is
to refresh the pending-row entries only after the row29const/threeblocknext
branches (and their audit/repair status) are actually merged or independently
re-audited on `origin/optimal-noisy`.

## Verdict

**PASS.** (Factual map update; merge-clean; scope lock intact; no new theorem/closure claims; verifiers pass.)
