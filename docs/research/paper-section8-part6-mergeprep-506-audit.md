# Audit: paper Section 8 part 6 merge-prep (primary-regime-next reference) (#506, M4)

Status: independent audit note (PASS). 2026-12-27.
Auditor packet: `research/506-s51-papersec8part6mergeprepaudit-20261226`, based on `origin/optimal-noisy`.

## Target

- Branch: `origin/research/506-s51-papersec8part6mergeprep-20261226`
- Commit: `c82eb2f826b2be06b3b3b03006933a3e6b229cf1`
  ("docs: merge-prep paper Section 8 part 6 primary-regime-next reference onto
  optimal-noisy (#506)")
- Base: current `origin/optimal-noisy` at `192813b58f623789af0b5f3c386837e927d711b3`
- Audited target source: `origin/research/506-s51-papersec8part6-20261226` at
  `992e3df010fbb965aa37b9146a50c5912aca0fb3`
- Prior audit: `origin/research/506-s51-papersec8part6audit-20261226` at
  `28c18e6df2009e5c5539397119466018a8786dae` (PASS with repairs)

## Files audited

- `paper/sections/08-algorithmic-complexity.tex` (inserted primary-regime-next
  paragraph, placed before the row-constants paragraph)
- `paper/sections/b-epistemic-ledger.tex` (inserted row
  `primary-regime-next-o2-dominant-ea`, placed before the row-constants row)
- `scripts/verify_506_paper_section8_part6.py`
- `docs/research/paper-section8-part6-primaryregimenext-506.md`
- `docs/research/paper-section8-part6-506-audit.md`
- `docs/research/paper-section8-part6-merge-prep.md`
- Referenced note/audit/verifier:
  `docs/research/primary-regime-next-506.md`,
  `docs/research/primary-regime-next-506-audit.md`,
  `docs/research/verify_506_primary_regime_next.py`

## Scope-lock check

PASS. The merge-prep carries only the #506 milestone 4 paper/ledger reference
to the merged PASS-audited primary-regime O2/dominant single-right-shadow EA
narrowing note. It preserves exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N^*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)`. No other noise rate, no fixed-`L` extension, no
known-length-only algorithm, no heterogeneous read lengths, no general lower
bound, and no milestone completion claim appears in the carried text or verifier.

## Merge-cleanliness (vs `origin/optimal-noisy`)

PASS (clean / fast-forward). The merge-prep commit is a single commit on top of
the current `origin/optimal-noisy` (`192813b5`); `git merge --ff-only
origin/research/506-s51-papersec8part6mergeprep-20261226` succeeds with no
conflicts and no manual resolution. It is merge-clean against the current
`origin/optimal-noisy`.

## Content match to audited target

PASS. The carried inserted text is identical to the audited target
(`992e3df0`):

- The `08-algorithmic-complexity.tex` primary-regime-next paragraph matches the
  target's inserted paragraph byte-for-byte (Lemma PR1 / Corollary PR2 /
  Corollary PR3 labels and non-claims).
- The `b-epistemic-ledger.tex` `primary-regime-next-o2-dominant-ea` row matches
  the target's inserted row byte-for-byte.
- `scripts/verify_506_paper_section8_part6.py` and
  `docs/research/paper-section8-part6-primaryregimenext-506.md` are identical to
  the target's versions.
- The audit note `docs/research/paper-section8-part6-506-audit.md` is carried
  from the prior PASS-with-repairs audit (28c18e6d) and documents the earlier
  conflict resolution.

The only textual difference from the stale target is the mechanical retention
of the newer `origin/optimal-noisy` row-constants reference, which the
merge-prep places after the primary-regime-next reference.

## Repairs applied

PASS (inherited and verified). The two content conflicts with the newer
`origin/optimal-noisy` row-constants reference are resolved by retaining both
additions, with the primary-regime-next addition placed before the
row-constants addition, matching the prior audit's resolution:

- In `paper/sections/08-algorithmic-complexity.tex`, the primary-regime-next
  paragraph precedes the row-constants paragraph.
- In `paper/sections/b-epistemic-ledger.tex`, the
  `primary-regime-next-o2-dominant-ea` row precedes the `row-constants-km-hygiene`
  row.

No mathematical repair was required; the referenced labels and non-claims are
accurate.

## Verifier audit

Commands run in this worktree (on the merged merge-prep content):

- `python3 scripts/verify_506_paper_section8_part6.py` ->
  `paper Section 8 part 6 primary-regime-next refs verification: OK` (exit 0).
- `python3 scripts/verify_506_paper_section8.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part2.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part3.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part4.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part5.py` -> OK.
- `python3 -I docs/research/verify_506_primary_regime_next.py` -> `OK`
  (prints `[C] checked 7686 two-separator one-break heads` and
  `[D] synthetic multi-shadow anchor: cU=4 cR=4 (r=4 separators)`).
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed` (exit 0).

## Verdict

PASS. The merge-prep is clean on current `origin/optimal-noisy`, its content
matches the audited target, the inherited conflict repairs are applied in the
documented order, all relevant verifiers pass, and `check-research-docs.py`
passes. It is merge-ready with no new repairs.

## Ledger

- Question: Independent audit of
  `origin/research/506-s51-papersec8part6mergeprep-20261226` at `c82eb2f8`:
  clean merge-prep of the paper Section 8 / epistemic-ledger reference to the
  merged PASS-audited primary-regime O2/dominant single-right-shadow EA
  narrowing note onto current `origin/optimal-noisy`.
- Result: PASS. Clean fast-forward merge, content matches audited target,
  inherited repairs applied in documented order, all verifiers pass,
  `check-research-docs.py` passes.
- Epistemic class: [audit judgement] over an [imported] merged research note and
  its merge-prep; no new mathematical claim.
- Assumptions: #506 milestone 4 paper/ledger scope; merged note's own
  assumptions (`epsilon = 1/20`, band `L < h < 2L`, `L >= 400`, XREP-2/R3X
  candidate-head/run-exit form); `origin/optimal-noisy` at `192813b5`.
- Evidence: files listed above; verifier commands and outputs listed above;
  fast-forward merge demonstration.
- Failed approaches: none (audit packet). Did not claim EA completeness on all
  band candidate heads, did not claim band `L < h < 2L` closure, did not claim a
  multi-shadow obstruction exists, and did not promote the narrowing to
  milestone-2 closure.
- Recommended next packet: as in the merged note, construct a band candidate
  head with `c(U)=1`, `c(R(U)) >= 3` and a multi-shadow cover blocking all EA
  offsets, or prove no such cover is possible for XREP-2 candidate heads in the
  band; either outcome should be a small audited note with a finite verifier.
- Branch and commit: `research/506-s51-papersec8part6mergeprepaudit-20261226`
  (this audit commit).
