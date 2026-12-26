# Paper Section 8 part 5: three-block-next O3 narrowing reference (#506, M4)

Status: small paper/ledger follow-up note; not a closure claim. 2026-12-26,
written against `origin/optimal-noisy`. It uses
[three-block-next-506.md](three-block-next-506.md) (PASS-audited repair audit
[three-block-next-506-repair-audit.md](three-block-next-506-repair-audit.md)),
[list-completeness-map-506.md](list-completeness-map-506.md),
[paper-section8-noisy-draft-506.md](paper-section8-noisy-draft-506.md), and the
scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
No theorem claim is added. Milestones 2, 3 and 4 remain open.

## Question

Add a small honest paper Section 8 / epistemic-ledger reference to the merged
three-block-next O3 narrowing result (PASS-audited) for the `epsilon = 1/20`
route, with exact labels and no closure claim.

## Result

- Added a short paragraph to
  `paper/sections/08-algorithmic-complexity.tex` in
  `\subsection{Merged M2 support notes and Lean support modules}`
  (`subsec:noisy-m2-support-notes`) referencing
  `docs/research/three-block-next-506.md`, its PASS-audited repair audit, and
  its verifier.
- The paragraph records exact note labels: Lemma 3 (3-block inherited-row count
  `C(N+2,2)=Theta(L^2)` new placements per vertex/head), Proposition 3C
  (`Full_3(H)` XREP-2 relay-accounting affordability obstruction, far above the
  2-block `Full(H)` regime), Lemma 4 (affordable `O(L)` doubly-anchored
  3-block subfamily), and Lemma 5 (obstruction of that doubly-anchored
  subfamily on O3-type windows whose extreme variant columns avoid the fixed
  end anchors; O3 checked exhaustively over all splits and positions).
- Added a matching epistemic-ledger row
  `three-block-next-o3-narrowing` in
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
- Verifier: `python3 scripts/verify_506_paper_section8_part5.py` -> OK
- Existing section 8 verifiers:
  `python3 scripts/verify_506_paper_section8.py`,
  `python3 scripts/verify_506_paper_section8_part2.py`,
  `python3 scripts/verify_506_paper_section8_part3.py`,
  `python3 scripts/verify_506_paper_section8_part4.py` -> OK
- Referenced note verifier:
  `python3 -I docs/research/verify_506_three_block_next.py` -> OK
- `python3 scripts/check-research-docs.py` -> pass

## Ledger

- Question: Add a small honest paper Section 8 / ledger reference to the
  merged PASS-audited three-block-next O3 narrowing result for #506 M2.
- Result: Added a small Section 8 paragraph and one epistemic-ledger row
  referencing the merged three-block-next note, its PASS repair audit, and its
  verifier with exact labels; no theorem/closure claim.
- Epistemic class: [imported] from the merged/audited three-block-next note
  and audit; [judgement] for the placement as a small paper/ledger reference.
  No new mathematical claim.
- Assumptions: Scope lock as above; the three-block-next note's own
  assumptions (`epsilon=1/20`, `L>=400` in that note's conventions, XREP-2
  relay accounting for Proposition 3C affordability interpretation).
- Evidence: files and verifier commands listed above.
- Failed approaches: not applicable (documentation/reference packet). Did not
  claim a data-chosen `O(L)` 3-block family, did not claim `Full_3(H)` is a
  general lower bound, and did not promote the narrowing to milestone-2
  closure.
- Recommended next packet: a data-chosen 3-block placement rule for O3-type
  candidate heads/windows with a proved fixed-family/sample-union event, or a
  proof/obstruction that no `O(L)`-candidate 3-block family is complete for
  all O3-type truths in `C_506(L)`.
- Branch and commit: `research/506-s51-papersec8part5-20261226` (this commit).
