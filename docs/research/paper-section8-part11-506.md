# Paper Section 8 part 11: merged-note references (full-profile polarization and balanced orbit-polarization repair) (#506, M4)

Status: small paper/ledger follow-up note; not a closure claim. 2026-12-29,
written against `origin/optimal-noisy`. It uses
[bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
([bl-balanced-d2-orbit-506-audit.md](bl-balanced-d2-orbit-506-audit.md),
[bl-balanced-d2-orbit-506-reaudit.md](bl-balanced-d2-orbit-506-reaudit.md)),
[bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
([bl-neartwin-g01-generalk-506-audit.md](bl-neartwin-g01-generalk-506-audit.md)),
[logdet-crosslength-506.md](logdet-crosslength-506.md)
([logdet-crosslength-506-audit.md](logdet-crosslength-506-audit.md)),
[logdet-equalL-506.md](logdet-equalL-506.md)
([logdet-equalL-506-reaudit.md](logdet-equalL-506-reaudit.md)),
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
([bl-balanced-fullprofile-polar-506-reaudit.md](bl-balanced-fullprofile-polar-506-reaudit.md)),
[bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md)
([bl-balanced-orbit-polar-506-reaudit.md](bl-balanced-orbit-polar-506-reaudit.md);
audit `bl-balanced-orbit-polar-506-audit.md` on prior branch
`research/506-s51-audit-bl-balanced-orbit-polar` @ `93771a11`),
[paper-section8-part9-506.md](paper-section8-part9-506.md),
[paper-section8-part10-506.md](paper-section8-part10-506.md), and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No theorem
claim is added. Milestones 2, 3 and 4 remain open.

## Question

Add small honest paper Section 8 pointers to the two recently merged
$\varepsilon=1/20$ research notes named in this packet
(`bl-balanced-fullprofile-polar` and `bl-balanced-orbit-polar` repair), while
keeping the four part-9 notes referenced and updating the full-profile pointer
from pending to merged/repaired. Include exact labels and no closure claim.

## Result

- Added a short paragraph to
  `paper/sections/08-algorithmic-complexity.tex` in
  `\subsection{Merged M2 support notes and Lean support modules}`
  (`subsec:noisy-m2-support-notes`) referencing the merged full-profile
  polarization note, its repair/re-audit R-BBFP-1--R-BBFP-5, and its verifier.
- Added a short paragraph in the same subsection referencing the merged
  balanced orbit-polarization deficit note, its audit/re-audit
  R-BBOP-1--R-BBOP-4, and its verifier.
- The full-profile pointer is now recorded as merged/repaired rather than
  pending: it gives the polarization sandwich
  (upper bound via polarized maximum $\Phi(L,e_1,e_2)$, lower bound via
  Jensen) using $\sum_\rho e_\rho=3L^2/4$; R-BBFP-1 ($e_1\ge2$ for balanced
  pairs, so $(1,*)$ profiles are infeasible); R-BBFP-2 (no feasible balanced
  profile is forced non-SEP* by the lower bound); and the corrected feasible
  consequence table ($(2,2)$ from $L\ge20$, $(2,3)$ from $L\ge60$,
  $(3,3)$ from $L\ge80$, and a few larger-$L$ small pairs).
- The orbit-polar pointer records the balanced orbit-Lipschitz/polarization
  deficit $R_{\mathrm{ub}}(m,D,e_1)\le L^2/4+a-2L$ and its full-orbit
  specialization $R_{\mathrm{full}}(D,e_1)$, with $D\ge2$ as the first real
  case. The algebraic $D=1$ corner is vacuous for primitive pairs
  (primitivity already forces $D\ge2$) and does not add a C-e2 exclusion;
  the real $D\ge2$ regime remains open.
- Each pointer states its boundary: no C-e2, no BAL-BL-SEP, no closure of the
  balanced $B=L$ residual or Family I, and no change to
  $\mathcal U_a$ or $\mathcal U_b$.
- The four part-9 notes (bl-balanced-d2-orbit, bl-neartwin-g01-generalk,
  logdet-crosslength, logdet-equalL repair) remain referenced above; this
  part adds the two merged pointers and updates the full-profile status.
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
- Verifier: `python3 scripts/verify_506_paper_section8_part11.py` -> OK
- Referenced note verifiers:
  - `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` -> OK
  - `python3 -I docs/research/verify_506_bl_neartwin_g01_generalk.py` -> OK
  - `python3 -I docs/research/verify_506_logdet_crosslength.py` -> OK
  - `python3 -I docs/research/verify_506_logdet_equalL.py` -> OK
  - `python3 -I docs/research/verify_506_bl_balanced_fullprofile_polar.py` -> OK
  - `python3 -I docs/research/verify_506_bl_balanced_orbit_polar.py` -> OK
- `python3 scripts/check-research-docs.py` -> pass

## Ledger

- Question: Add small honest paper Section 8 pointers to the two recently
  merged notes (full-profile polarization and balanced orbit-polarization
  repair), with exact labels and no closure claim.
- Result: Added two Section 8 paragraphs referencing the merged notes, their
  audits/reaudits, verifiers, and their conservative boundaries; updated the
  full-profile pointer from pending to merged/repaired. No theorem or closure
  claim.
- Epistemic class: [imported] from the merged/audited/re-audited notes;
  [judgement] for placement as a small paper reference. No new mathematical
  claim.
- Assumptions: Scope lock as above; each referenced note's own assumptions.
- Evidence: files and verifier commands listed above.
- Failed approaches: not applicable (documentation/reference packet). Did not
  claim closure of C-e2, BAL-BL-SEP, Family I, the balanced residual, or
  milestones 2/3/4; did not claim the full-profile note is pending; did not
  promote any narrowing to a closure claim.
- Recommended next packet: continue M2 residual work on the first feasible
  remaining case $(2,2)$ and the real $D\ge2$ orbit regime; continue M3/M4
  obligations per the scope lock.
- Branch and commit: `research/506-s51-papersec8part11-20261229` (this commit).
