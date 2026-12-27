# Paper Section 8 part 6: primary-regime O2/dominant EA narrowing reference (#506, M4)

Status: small paper/ledger follow-up note; not a closure claim. 2026-12-26,
written against `origin/optimal-noisy`. It uses
[primary-regime-next-506.md](primary-regime-next-506.md) (PASS-audited;
[primary-regime-next-506-audit.md](primary-regime-next-506-audit.md)),
[paper-section8-noisy-draft-506.md](paper-section8-noisy-draft-506.md), and the
scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
No theorem claim is added. Milestones 2, 3 and 4 remain open.

## Question

Add a small honest paper Section 8 / epistemic-ledger reference to the merged
primary-regime O2/dominant single-right-shadow EA narrowing result
(PASS-audited) for the `epsilon = 1/20` route, with exact labels and no closure
claim.

## Result

- Added a short paragraph to
  `paper/sections/08-algorithmic-complexity.tex` in
  `\subsection{Merged M2 support notes and Lean support modules}`
  (`subsec:noisy-m2-support-notes`) referencing
  `docs/research/primary-regime-next-506.md`, its PASS audit, and its
  verifier.
- The paragraph records exact note labels: Lemma PR1 (EA cover and
  single-right-shadow certification: for a unique candidate head `c(U)=1`,
  `c(R(U)) <= 2` implies an EA certificate), Corollary PR2 (every one-break
  dominant-run exit head in a two-separator band word is EA-certified), and
  Corollary PR3 (numerical B2 consistency check, `c(R)=2`, EA certified, SA
  not).
- The paragraph records the narrowing only: eliminates the single-right-shadow /
  two-separator dominant one-break EA obstruction and narrows the remaining
  regime to multi-shadow end anchors with `c(R(U)) >= 3` and a collective
  left-offset cover. It gives no completeness theorem for `EA_k` on all band
  candidate heads, no closure of band `L < h < 2L`, no lower-bound claim, and
  no change to `U_a` or `U_b`.
- Added a matching epistemic-ledger row
  `primary-regime-next-o2-dominant-ea` in
  `paper/sections/b-epistemic-ledger.tex` with the same note/audit/verifier
  paths and the same no-closure/no-lower-bound status.
- No new theorem, no closure claim, no change to `U_a`/`U_b`, and no scope
  change.

## Scope lock confirmation

Exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N^*(B,L,delta)` uniformly
in `B >= L` and `0 < delta <= 1/8` for sufficiently large sample sizes;
worst-case word-RAM `O(nL)`. No other noise rates, no fixed-L extension, no
known-length-only algorithm, no heterogeneous read lengths, no practical
engineering, no performance benchmarks, no exact leading constants, no
general lower bound, and no milestone completion claim.

## Evidence

- Paper edit: `paper/sections/08-algorithmic-complexity.tex`
- Ledger edit: `paper/sections/b-epistemic-ledger.tex`
- Verifier: `python3 scripts/verify_506_paper_section8_part6.py` -> OK
- Existing section 8 verifiers:
  `python3 scripts/verify_506_paper_section8.py`,
  `python3 scripts/verify_506_paper_section8_part2.py`,
  `python3 scripts/verify_506_paper_section8_part3.py`,
  `python3 scripts/verify_506_paper_section8_part4.py`,
  `python3 scripts/verify_506_paper_section8_part5.py` -> OK
- Referenced note verifier:
  `python3 -I docs/research/verify_506_primary_regime_next.py` -> OK
- `python3 scripts/check-research-docs.py` -> pass

## Ledger

- Question: Add a small honest paper Section 8 / ledger reference to the
  merged PASS-audited primary-regime O2/dominant single-right-shadow EA
  narrowing result for #506 M2.
- Result: Added a small Section 8 paragraph and one epistemic-ledger row
  referencing the merged primary-regime-next note, its PASS audit, and its
  verifier with exact labels; no theorem/closure claim.
- Epistemic class: [imported] from the merged/audited primary-regime-next
  note and audit; [judgement] for the placement as a small paper/ledger
  reference. No new mathematical claim.
- Assumptions: Scope lock as above; the primary-regime-next note's own
  assumptions (`epsilon=1/20`, band `L < h < 2L`, `L >= 400` in that note's
  conventions, XREP-2/R3X candidate-head/run-exit form).
- Evidence: files and verifier commands listed above.
- Failed approaches: not applicable (documentation/reference packet). Did not
  claim EA completeness on all band candidate heads, did not claim band
  `L < h < 2L` closure, did not claim a multi-shadow obstruction exists, and
  did not promote the narrowing to milestone-2 closure.
- Recommended next packet: construct a band candidate head with `c(U)=1`,
  `c(R(U))>=3` and a multi-shadow cover blocking all EA offsets (a genuine EA
  obstruction), or prove that no multi-shadow cover is possible for XREP-2
  candidate heads in the band; either outcome should be a small audited note
  with a finite verifier.
- Branch and commit: `research/506-s51-papersec8part6-20261226` (this commit).
