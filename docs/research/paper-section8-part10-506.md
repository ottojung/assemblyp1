# Paper Section 8 part 10: pending full-profile polarization pointer (#506, M4)

Status: small paper/ledger follow-up note; not a closure claim. 2026-12-29,
written against `origin/optimal-noisy`. It uses
[bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
([bl-balanced-d2-orbit-506-audit.md](bl-balanced-d2-orbit-506-audit.md)),
[bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
([bl-neartwin-g01-generalk-506-audit.md](bl-neartwin-g01-generalk-506-audit.md)),
[logdet-crosslength-506.md](logdet-crosslength-506.md)
([logdet-crosslength-506-audit.md](logdet-crosslength-506-audit.md)),
[logdet-equalL-506.md](logdet-equalL-506.md)
([logdet-equalL-506-reaudit.md](logdet-equalL-506-reaudit.md)),
[paper-section8-part9-506.md](paper-section8-part9-506.md), and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No theorem
claim is added. Milestones 2, 3 and 4 remain open. The full-profile
polarization note is referenced as pending (not merged); it is not a merged
source.

## Question

Add a small honest paper Section 8 pointer to the pending (not merged)
`B=L` balanced full-profile polarization note, alongside the four merged
notes already referenced in part 9, with exact labels and no closure claim.

## Result

- Added a short paragraph to
  `paper/sections/08-algorithmic-complexity.tex` in
  `\subsection{Merged M2 support notes and Lean support modules}`
  (`subsec:noisy-m2-support-notes`) referencing the pending full-profile
  polarization note, its audit (R-BBFP-1--R-BBFP-5), and its pending status.
- The pointer records:
  - Pending note: `bl-balanced-fullprofile-polar-506.md` (branch
    `packet-506-bl-balanced-fullprofile-polar-s51`; repair branch
    `packet-506-bl-balanced-fullprofile-polar-repair-s51`), proposing the
    full-profile polarization sandwich (upper bound via polarized maximum
    $\Phi(L,e_1,e_2)$, lower bound via Jensen) using the balanced sum
    identity $\sum_\rho e_\rho = 3L^2/4$.
  - Audit R-BBFP-1: the $e_1=1$ regime is infeasible for balanced
    equal-composition pairs (a single Hamming mismatch cannot preserve
    character counts), so the consequence table overcounts.
  - Audit R-BBFP-2: the $(1,1)$ ``forced non-SEP*'' claim is vacuous.
  - Audit R-BBFP-3: corrected feasible table (no uncertified feasible pairs
    for $L\le 16$; $(2,2)$ remains for $L\ge 20$, etc.).
  - Status: repair pending; not merged into `origin/optimal-noisy`; no
    C-e2, no BAL-BL-SEP, no closure, no change to $\mathcal U_a$ or
    $\mathcal U_b$.
- The four merged notes (bl-balanced-d2-orbit, bl-neartwin-g01-generalk,
  logdet-crosslength, logdet-equalL repair) remain referenced in the part 9
  paragraph above; this part adds only the pending pointer.
- No new theorem, no closure claim, no change to $\mathcal U_a$/$\mathcal U_b$,
  and no scope change.

## Scope lock confirmation

Exactly $\varepsilon=1/20$ symmetric substitution; primitive circular singleton
own-length $L$-spectrum fibre truths of unknown length $h \ge L \ge 2$;
branching allowed; $n$ iid uniform-start oriented reads of common length $L$;
estimator gets neither $h$ nor $B$; target $N_A \le C N^*(B,L,\delta)$ uniformly
in $B \ge L$ and $0 < \delta \le 1/8$ for sufficiently large sample sizes;
worst-case word-RAM $O(nL)$. No other noise rates, no fixed-L extension, no
known-length-only algorithm, no heterogeneous read lengths, no practical
engineering, no performance benchmarks, no exact leading constants, no
general lower bound, and no milestone completion claim.

## Evidence

- Paper edit: `paper/sections/08-algorithmic-complexity.tex`
- Verifier: `python3 scripts/verify_506_paper_section8_part10.py` -> OK
- `python3 scripts/check-research-docs.py` -> pass
- Referenced (merged) note verifiers (already passing on `origin/optimal-noisy`):
  - `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` -> OK
  - `python3 -I docs/research/verify_506_bl_neartwin_g01_generalk.py` -> OK
  - `python3 -I docs/research/verify_506_logdet_crosslength.py` -> OK
  - `python3 -I docs/research/verify_506_logdet_equalL.py` -> OK
- Pending note verifier (on pending branch only, not present on
  `origin/optimal-noisy`): `verify_506_bl_balanced_fullprofile_polar.py`.

## Ledger

- Question: Add a small honest paper Section 8 pointer to the pending
  full-profile polarization note, with exact labels and no closure claim.
- Result: Added a small Section 8 paragraph referencing the pending note, its
  audit R-BBFP-1--R-BBFP-5, and its pending (not merged) status; no
  theorem/closure claim.
- Epistemic class: [imported] from the merged/audited notes and the pending
  audit; [judgement] for the placement as a small paper reference. No new
  mathematical claim.
- Assumptions: Scope lock as above; each referenced note's own assumptions.
- Evidence: files and verifier commands listed above.
- Failed approaches: not applicable (documentation/reference packet). Did not
  claim the pending note is merged, did not claim closure of BAL-BL-SEP,
  Family I, C-e2, or milestone 2/3/4, and did not promote any narrowing to a
  closure claim.
- Recommended next packet: apply R-BBFP-1--R-BBFP-4 to the pending note, then
  focus on the first genuinely feasible remaining case $(2,2)$; continue M2
  residual work and M3/M4 obligations per the scope lock.
- Branch and commit: `research/506-s51-papersec8part10-20261229` (this commit).
