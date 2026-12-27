# Paper Section 8 part 8: band-end-anchor next multi-shadow EA obstruction reference (#506, M4)

Status: small paper/ledger follow-up note; not a closure claim. 2026-12-26,
written against `origin/optimal-noisy`. It uses
[band-end-anchor-next-506.md](band-end-anchor-next-506.md) (PASS-audited;
[band-end-anchor-next-506-audit.md](band-end-anchor-next-506-audit.md)),
[paper-section8-noisy-draft-506.md](paper-section8-noisy-draft-506.md), and the
scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
No theorem claim is added. Milestones 2, 3 and 4 remain open.

## Question

Add a small honest paper Section 8 / epistemic-ledger reference to the merged
band-end-anchor next multi-shadow EA obstruction result (PASS-audited) for the
`epsilon = 1/20` route, with exact labels and no closure claim.

## Result

- Added a short paragraph to
  `paper/sections/08-algorithmic-complexity.tex` in
  `\subsection{Merged M2 support notes and Lean support modules}`
  (`subsec:noisy-m2-support-notes`) referencing
  `docs/research/band-end-anchor-next-506.md`, its PASS audit, and its
  verifier.
- The paragraph records exact note labels: Witness BEA-OBS
  ($S = A^{1000} C A^{300} C A^{200} C$, $L=1000$, $h=1503$),
  Proposition BEA-OBS (multi-shadow EA obstruction: the unique run-exit
  candidate head $U = A^{998} C$ has $c(U)=1$ and $c(R(U))=3$, and
  $\mathrm{EA}_k(U)$ has zero certificates, all $966$ offsets occurring at
  least twice), and the Corollary (narrowing): single-shadow /
  two-separator dominant-run obstructions are eliminated, while three
  right-end shadows can collectively cover every left offset.
- The paragraph records the narrowing only: exhibits a primitive band word and
  candidate head for which $\mathrm{EA}_k$ gives no certificate, and narrows
  the remaining regime to multi-shadow end anchors with $c(R(U))\ge 3$ and a
  collective left-offset cover. It gives no completeness theorem for
  $\mathrm{EA}_k$ on all band candidate heads, no closure of band
  $L < h < 2L$, no lower-bound claim, and no change to $\mathcal U_a$ or
  $\mathcal U_b$.
- Added a matching epistemic-ledger row
  `band-end-anchor-next-o2-multi-shadow-ea` in
  `paper/sections/b-epistemic-ledger.tex` with the same note/audit/verifier
  paths and the same no-closure/no-lower-bound status.
- No new theorem, no closure claim, no change to $\mathcal U_a$/$\mathcal U_b$,
  and no scope change.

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
- Verifier: `python3 scripts/verify_506_paper_section8_part8.py` -> OK
- Referenced note verifier:
  `python3 -I docs/research/verify_506_band_end_anchor_next.py` -> OK
- `python3 scripts/check-research-docs.py` -> pass

## Ledger

- Question: Add a small honest paper Section 8 / ledger reference to the
  merged PASS-audited band-end-anchor next multi-shadow EA obstruction result
  for #506 M2.
- Result: Added a small Section 8 paragraph and one epistemic-ledger row
  referencing the merged band-end-anchor-next note, its PASS audit, and its
  verifier with exact labels; no theorem/closure claim.
- Epistemic class: [imported] from the merged/audited band-end-anchor-next
  note and audit; [judgement] for the placement as a small paper/ledger
  reference. No new mathematical claim.
- Assumptions: Scope lock as above; the band-end-anchor-next note's own
  assumptions (`epsilon=1/20`, band `L < h < 2L`, `L=1000` witness,
  XREP-2/R3X candidate-head/run-exit form).
- Evidence: files and verifier commands listed above.
- Failed approaches: not applicable (documentation/reference packet). Did not
  claim EA completeness on all band candidate heads, did not claim band
  `L < h < 2L` closure, did not claim a lower bound, and did not promote the
  narrowing to milestone-2 closure.
- Recommended next packet: prove or refute that an alternative affordable test
  (or a different proposer row) handles the multi-shadow cover for XREP-2
  candidate heads in the band, or settle `C_506(L)` membership for BEA-OBS;
  either outcome should be a small audited note with a finite verifier.
- Branch and commit: `research/506-s51-papersec8part8-20261226` (this commit).
PYEOF
echo created