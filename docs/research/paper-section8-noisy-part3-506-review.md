# Paper Section 8 noisy draft part 3 (506) — independent audit

**Date:** 2026-12-26
**Reviewer packet:** `research/506-s51-papersec8part3audit-20261226` (own worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/papersec8part3audit`, base `origin/optimal-noisy` = `1fe7df289af01c2c2b0d46d46eebb945dc9a5028`).
**Target under audit (read-only):** sibling worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/papersec8-part3` on `research/506-s51-papersec8part3-20261225` at commit `54d3c4b5834364a6f4d61ae2f6947dbd3a601e32` (`54d3c4b5`), plus the uncommitted part-3 edits present there (not overwritten by this audit): `paper/sections/08-algorithmic-complexity.tex`, `paper/sections/b-epistemic-ledger.tex`, `docs/research/paper-section8-noisy-part3-506.md`, `scripts/verify_506_paper_section8_part3.py`.
**Scope lock (audited, not relaxed):** exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths, unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of length `L`, estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates; no general lower bound; no unproved milestone completion.

## Verdict

**PASS with repairs** (small hygiene/missing-input repairs; no mathematical/scope overclaim found).

## Evidence checked (independent)

- Target diff/ancestry: `git merge-base --is-ancestor 1fe7df28 54d3c4b5` = yes (target descends from optimal-noisy base). Target changes are the B=L formal-guard extension (subsection + theorem + ledger row + part-3 note/verifier).
- Lean declaration existence: every `\LeanProof{Module}{Decl}` reference in the target `paper/sections/08-algorithmic-complexity.tex` and `paper/sections/b-epistemic-ledger.tex` (431 unique refs) resolves to an existing declaration in the corresponding `AssemblyP1/*.lean` source module in this worktree (mechanical name scan).
- New part-3 Lean endpoints checked explicitly: `Noisy5BLGuardCapstone.e43_guardSampleSize_general`, `Noisy5BLGuardSampleSize.sampleSize_le_const_mul_Nstar5`, `Noisy5BLGuardSampleSize.guardSample_le_const_mul_Nstar5`, `Noisy5BLGuardSampleSize.exists_feasible5`, `Noisy5BLGuardSampleSize.feasible5_sampleSize` all exist.
- Paper build (sibling target, `cd paper && ./build.sh`): `generate-proof-links.py` reported `Lean source links: 431 exact declaration locations`; `latexmk` reported `Nothing to do for 'main.tex'. All targets (main.pdf) are up-to-date`. Existing `paper/main.log` contains 0 `LaTeX Warning` lines. PDF present (`paper/main.pdf`, 1,124,499 bytes).
- Verifiers (run separately, 300s timeout, sibling target): `python3 scripts/verify_506_paper_section8.py` -> `paper Section 8 noisy draft verification: OK`; `python3 scripts/verify_506_paper_section8_part2.py` -> `paper Section 8 part 2 noisy Lean endpoint index verification: OK`; `python3 scripts/verify_506_paper_section8_part3.py` -> `paper Section 8 part 3 noisy formal guard verification: OK`.
- `python3 scripts/check-research-docs.py` (standalone): `research documentation integrity checks passed`.
- Audit verifier (this packet): `python3 scripts/verify_506_paper_section8_part3_audit.py` -> `paper Section 8 part 3 audit verification: OK` (and `--mutate` fails as expected).

## Itemized findings

1. **Scope/honesty (OK).** The new subsection `Formalized word-RAM guard at $\varepsilon=1/20$, $B=L$` and theorem `thm:noisy-formal-guard` are explicitly B=L-only. The text states it is "a progress report on milestone~3, not its completion, and it does not remove the conditional status of Theorem~\ref{thm:noisy-linear-optimal-conditional}". The proof states "The capstone still requires $B=L$: for $B>L$ the existence of a feasible sample size remains the open milestone-2 upper bound." The closing paragraph states "They do not claim that milestone~3 is complete..." and "no general lower bound". No other noise rates are claimed. The open `U_a/U_b` sets remain unaffected. Scope lock is respected.
2. **Mathematical statement (OK, within stated B=L scope).** The theorem states the B=L guard capstone (`e43_guardSampleSize_general` at `B=L`) and the sample-competitiveness/feasible-5 conjuncts with hypotheses matching the cited Lean names (`0 < delta <= 1/8`, `L >= 2`, `n >= 2^{205}*sampleSize(L,delta)`, B=L). No B>L or completion claim is smuggled in.
3. **Lean link resolution (OK).** All cited `\LeanProof` names in the modified section/ledger resolve (431 exact declaration locations reported by `generate-proof-links.py`; mechanical source-name scan found no missing module/name).
4. **Section/ledger traceability (OK).** The section proof cites five B=L guard Lean endpoints (`e43_guardSampleSize_general`, `sampleSize_le_const_mul_Nstar5`, `guardSample_le_const_mul_Nstar5`, `exists_feasible5`, `feasible5_sampleSize`). The ledger row `thm-noisy-formal-guard` cites the same five and is marked `kernel` with an explicit B=L / no-milestones-2-4 / no-general-lower-bound note. No omission found.
5. **Draft-note hygiene (repair).** `docs/research/paper-section8-noisy-draft-506.md` ends with stray lines `EOF` and `echo done` (lines 116-117), which are accidental shell heredoc artifacts.
6. **Missing requested inputs (noted, limits audit).** `HANDOVER.md` and `docs/research/proofhygiene3-506.md` are not present in the target/own worktree context; they could not be audited. This does not invalidate the checked Section 8/ledger claims but means handover/proof-hygiene context was unavailable.
7. **Verifier coverage (minor).** `scripts/verify_506_paper_section8_part3.py` checks key strings/LeanProof names and runs `check-research-docs.py`, but it is string-presence based (it does not semantically prove the theorem). This is acceptable for a finite packet verifier; the substantive evidence is the Lean kernel-checked declarations.

## Exact required edits (repairs)

1. In `docs/research/paper-section8-noisy-draft-506.md`, delete the two stray trailing lines `EOF` and `echo done` (lines 116-117).
2. If `HANDOVER.md` / `docs/research/proofhygiene3-506.md` are intended inputs for this packet, add them or record their authoritative locations; otherwise record "not provided" explicitly in the packet note. (No invented content.)

No mathematical/scope edits required to the Section 8 theorem/ledger row.

## Finite audit verifier

`scripts/verify_506_paper_section8_part3_audit.py` (this packet) mechanically rechecks the new part-3 audit claims above: target theorem/label present, B=L-only/no-completion/no-B>L/no-general-lower-bound scope strings present, all five B=L LeanProof names present in section and ledger row, all cited LeanProof module/name pairs exist in `AssemblyP1/`, and forbidden overclaim strings absent. It reports the stray EOF/echo-done draft-note finding as a NOTE. It exits nonzero on failure and supports `--mutate` to confirm it fails on a broken mutant.

## Recommended next packet

Apply the small draft-note hygiene repair (remove stray `EOF`/`echo done`), record missing HANDOVER/proofhygiene inputs explicitly if they are expected, then continue M2/M3 residual work under the same scope lock while keeping the B=L-only/no-completion wording intact.
