# Merge prep: paper Section 8 part 6 primary-regime-next reference (#506, M4)

**Packet:** merge-prep for paper Section 8 part 6 reference (#506, milestone 4).
**Date:** 2026-12-27
**Merge-prep branch:** `research/506-s51-papersec8part6mergeprep-20261226`
**Base:** current `origin/optimal-noisy` at `192813b58f623789af0b5f3c386837e927d711b3`.

**Scope lock (unchanged, #506 milestone 2):** exactly `epsilon = 1/20`
symmetric substitution, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise
rates, no general lower bound, no milestone completion claimed.

## What this branch contains

This clean merge-prep branch is based on current `origin/optimal-noisy` and
carries, with no math changes, the repaired paper Section 8 part 6 reference
to the merged PASS-audited primary-regime O2/dominant single-right-shadow EA
narrowing note:

- `paper/sections/08-algorithmic-complexity.tex` — inserted paragraph in
  `\subsection{Merged M2 support notes and Lean support modules}`
  (`subsec:noisy-m2-support-notes`) referencing the primary-regime-next note,
  its PASS audit, and its verifier, with exact labels Lemma PR1 / Corollary PR2 /
  Corollary PR3 and the narrowing-only wording.
- `paper/sections/b-epistemic-ledger.tex` — inserted row
  `primary-regime-next-o2-dominant-ea` with the same note/audit/verifier paths
  and the same no-closure/no-lower-bound status.
- `docs/research/paper-section8-part6-primaryregimenext-506.md` — target note
  (documentation only, no theorem claim).
- `docs/research/paper-section8-part6-506-audit.md` — independent audit note
  (PASS with repairs).
- `scripts/verify_506_paper_section8_part6.py` — finite verifier for the
  reference.

Source target: `origin/research/506-s51-papersec8part6-20261226` at
`992e3df010fbb965aa37b9146a50c5912aca0fb3` (stale, based on `44be0e00`).
Source audit: `origin/research/506-s51-papersec8part6audit-20261226` at
`28c18e6df2009e5c5539397119466018a8786dae` (PASS with repairs, content-integrable).
Referenced note: `docs/research/primary-regime-next-506.md` (merged on
`origin/optimal-noisy`).

The two content conflicts with newer `origin/optimal-noisy` content (the
row-constants reference) were resolved mechanically by retaining both
additions, with the primary-regime-next addition placed before the
row-constants addition, matching the audit's resolution.

## Merge-prep confirmation

Commands (run in this worktree):

```sh
python3 scripts/verify_506_paper_section8_part6.py
python3 scripts/verify_506_paper_section8.py
python3 scripts/verify_506_paper_section8_part2.py
python3 scripts/verify_506_paper_section8_part3.py
python3 scripts/verify_506_paper_section8_part4.py
python3 scripts/verify_506_paper_section8_part5.py
python3 -I docs/research/verify_506_primary_regime_next.py
python3 scripts/check-research-docs.py
```

Observed:

- `paper Section 8 part 6 primary-regime-next refs verification: OK`
- `paper Section 8 noisy draft verification: OK`
- `paper Section 8 part 2 noisy Lean endpoint index verification: OK`
- `paper Section 8 part 3 noisy formal guard verification: OK`
- `paper Section 8 part 4 noisy M2 support refs verification: OK`
- `paper Section 8 part 5 three-block-next refs verification: OK`
- `[C] checked 7686 two-separator one-break heads` / `[D] synthetic multi-shadow anchor: cU=4 cR=4 (r=4 separators)` / `OK`
- `research documentation integrity checks passed`

## Verdict

**PASS (merge-ready).** Clean branch on current `origin/optimal-noisy` carrying
the repaired paper Section 8 part 6 reference (tex/ledger/verifier) plus the
target and audit notes; no math changes; no new theorem or closure claim;
verifier and research-doc checks pass.
