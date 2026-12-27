# Audit: paper Section 8 part 6 primary-regime-next reference (#506, M4)

Status: independent audit note (PASS with repairs). 2026-12-27.
Auditor packet: `research/506-s51-papersec8part6audit-20261226`, based on `origin/optimal-noisy`.

## Target

- Branch: `origin/research/506-s51-papersec8part6-20261226`
- Commit: `992e3df010fbb965aa37b9146a50c5912aca0fb3`
  ("research: reference primary-regime O2/dominant EA narrowing in Section 8 (#506)")
- Base (target): `44be0e00004b42b4ed7929ab7217c98001870e26`
  (merge-base with the `origin/optimal-noisy` current at audit time, `84fa07cd`)
- Current `origin/optimal-noisy`: `84fa07cd3637d4b86e0201d3c459847e4884bfac`
  (target branch is stale but content-integrable).

## Files audited

- `paper/sections/08-algorithmic-complexity.tex` (inserted paragraph)
- `paper/sections/b-epistemic-ledger.tex` (inserted row
  `primary-regime-next-o2-dominant-ea`)
- `scripts/verify_506_paper_section8_part6.py`
- `docs/research/paper-section8-part6-primaryregimenext-506.md`
- Referenced note/audit/verifier:
  `docs/research/primary-regime-next-506.md`,
  `docs/research/primary-regime-next-506-audit.md`,
  `docs/research/verify_506_primary_regime_next.py`

## Scope-lock check

PASS. The reference is scoped to #506 milestone 4 paper/ledger work and does not
change the research goal. It preserves exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre truths
of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N^*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)`. No other noise rate, no fixed-`L` extension, no
known-length-only algorithm, no heterogeneous read lengths, no general lower
bound, and no milestone completion claim appears in the inserted text or
verifier.

## Claim/step audit

1. **Factual reference to merged note.** `primary-regime-next-506.md` is merged
   on `origin/optimal-noisy` (merges 592/593) and PASS-audited
   (`primary-regime-next-506-audit.md`). The inserted text names the note,
   its PASS audit, and its verifier correctly. PASS.
2. **Exact labels.** The paragraph and ledger row record Lemma PR1, Corollary PR2,
   and Corollary PR3, matching the merged note exactly:
   - Lemma PR1: EA cover and single-right-shadow certification; for a unique
     candidate head `c(U)=1`, `c(R(U)) <= 2` implies an EA certificate.
   - Corollary PR2: every one-break dominant-run exit head in a two-separator
     band word is EA-certified.
   - Corollary PR3: numerical B2 consistency check, `c(R)=2`, EA certified,
     SA not.
   PASS.
3. **Narrowing wording.** The inserted text states only that the single-right-shadow
   / two-separator dominant one-break EA obstruction is eliminated and the
   remaining regime is narrowed to multi-shadow end anchors with
   `c(R(U)) >= 3` and a collective left-offset cover. It explicitly denies a
   completeness theorem for `EA_k` on all band candidate heads, closure of band
   `L < h < 2L`, a lower-bound claim, and any change to `U_a` or `U_b`. This
   matches the merged note's "Narrowing consequence" and its non-claims. PASS.
4. **No new theorem/closure claim.** The packet adds a paper/ledger reference
   only. No theorem, lemma, or closure statement is introduced. PASS.
5. **Ledger row.** The row `primary-regime-next-o2-dominant-ea` has status
   `partial`, audited PASS research note/verifier only, no milestone-2 closure
   and no lower-bound claim, and points to the note, audit, and verifier. PASS.
6. **Target note.** `paper-section8-part6-primaryregimenext-506.md` is a
   documentation note consistent with the inserted text and with
   `primary-regime-next-506.md`; it repeats the same non-claims and scope lock.
   PASS.

## Verifier audit

Commands run on the audit branch (after conflict resolution):

- `python3 scripts/verify_506_paper_section8_part6.py` ->
  `paper Section 8 part 6 primary-regime-next refs verification: OK` (exit 0).
- `python3 scripts/verify_506_paper_section8.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part2.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part3.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part4.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part5.py` -> OK.
- `python3 -I docs/research/verify_506_primary_regime_next.py` -> `OK` (exit 0);
  prints `[C] checked 7686 two-separator one-break heads` and
  `[D] synthetic multi-shadow anchor: cU=4 cR=4 (r=4 separators)`.
- `python3 -I docs/research/verify_506_primary_regime_next.py --mutate` ->
  `MUTATE/FAIL [A] cover failed lam=199 k=30 uncovered=[]` (exit 1), as expected.
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed` (exit 0).

Verifier notes (non-blocking, inherited from the target packet):
- The part-6 verifier checks required substrings in the section and ledger and
  then runs `check-research-docs.py`; it does not itself implement a mutation
  mode. Mutation coverage is inherited from the referenced primary-regime-next
  verifier, which exercises its first block only.
- The referenced verifier prints progress lines on normal runs.

## Merge-cleanliness

NOT auto-clean against `origin/optimal-noisy` (`84fa07cd`): the target branch
is based on `44be0e00` and both paper files changed in the same insertion
region as the newer row-constants reference, so Git reports content conflicts in
`paper/sections/08-algorithmic-complexity.tex` and
`paper/sections/b-epistemic-ledger.tex`. The conflicts are mechanical and were
resolved by retaining both additions (primary-regime-next paragraph/row and
row-constants paragraph/row), with the primary-regime-next addition placed
before the row-constants addition. After resolution, `git diff --name-status
origin/optimal-noisy` shows only the four intended files, with no regressions or
deleted files. The target's two new files were added unchanged.

## Repairs applied

- Resolved the two content conflicts manually, preserving both the
  primary-regime-next reference and the pre-existing row-constants reference.
- Re-merged after `origin/optimal-noisy` advanced to `84fa07cd`; no semantic
  change to the target's inserted text was needed.
- No mathematical repair was required; the referenced labels and non-claims are
  accurate.

## Verdict

PASS with repairs. The reference is factual and merged, uses the exact labels
Lemma PR1 / Corollary PR2 / Corollary PR3, introduces no theorem or closure
claim, and preserves the `epsilon = 1/20` scope lock. The only repairs are
mechanical merge-conflict resolutions and documentation of merge-cleanliness.

## Ledger

- Question: Independent audit of
  `origin/research/506-s51-papersec8part6-20261226` at `992e3df0`: paper
  Section 8 / epistemic-ledger reference to the merged PASS-audited
  primary-regime O2/dominant single-right-shadow EA narrowing note.
- Result: PASS with repairs. Reference is factual/merged, labels match, no new
  theorem or closure claim, scope lock intact, all relevant verifiers pass, merge
  conflicts resolved with both additions retained.
- Epistemic class: [audit judgement] over an [imported] merged research note;
  no new mathematical claim.
- Assumptions: #506 milestone 4 paper/ledger scope; merged note's own
  assumptions (`epsilon = 1/20`, band `L < h < 2L`, `L >= 400`, XREP-2/R3X
  candidate-head/run-exit form); origin/optimal-noisy at `84fa07cd`.
- Evidence: files listed above; verifier commands and outputs listed above;
  merge-cleanliness resolution documented.
- Failed approaches: none (audit packet). Did not claim EA completeness on all
  band candidate heads, did not claim band `L < h < 2L` closure, did not claim a
  multi-shadow obstruction exists, and did not promote the narrowing to
  milestone-2 closure.
- Recommended next packet: as in the merged note, construct a band candidate
  head with `c(U)=1`, `c(R(U)) >= 3` and a multi-shadow cover blocking all EA
  offsets, or prove no such cover is possible for XREP-2 candidate heads in the
  band; either outcome should be a small audited note with a finite verifier.
- Branch and commit: `research/506-s51-papersec8part6audit-20261226`
  (this audit commit).
