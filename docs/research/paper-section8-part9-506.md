# Paper Section 8 part 9: merged-note references (bl-balanced-d2-orbit, bl-neartwin-g01-generalk, logdet-crosslength, logdet-equalL repair) (#506, M4)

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
[paper-section8-noisy-draft-506.md](paper-section8-noisy-draft-506.md), and the
scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
No theorem claim is added. Milestones 2, 3 and 4 remain open.

## Question

Add a small honest paper Section 8 reference to four recently merged
$\varepsilon=1/20$ research notes (bl-balanced-d2-orbit, bl-neartwin-g01-generalk,
logdet-crosslength, logdet-equalL repair), with exact labels and no closure claim.

## Result

- Added a short paragraph to
  `paper/sections/08-algorithmic-complexity.tex` in
  `\subsection{Merged M2 support notes and Lean support modules}`
  (`subsec:noisy-m2-support-notes`) referencing the four notes, their
  PASS audits/reaudit, and their verifiers.
- The paragraph records exact note labels:
  - bl-balanced-d2-orbit: Lemma 1 (closed form for $R_{\mathrm{full}}(D,e_1)$),
    Proposition 2 ($D=2$ deficit with $B_2(L,1)=4$, i.e. $e_2\ge 3$ when
    $e_1=1$), Corollary 3 ($D=2$ does not force certificate C-e2).
  - bl-neartwin-g01-generalk: general-$k$ Cauchy-Schwarz drift bound
    $\beta_T(f_*)\le \mathrm{Drift}_{T,J,\mathrm{Sel}}(L)$, the
    $B^4$/two-point sufficient conditions, and the obstruction
    $g_0=1\Rightarrow k(S,g)=1$.
  - logdet-crosslength: Lemma Q (quantization on the
    $1/\mathrm{lcm}(h,h')$ lattice), Proposition X
    ($\mathrm{KL}(q_S\|q_g)\ge \tfrac12(4\lambda^2)^{m(D)}/\mathrm{lcm}(h,h')^2$),
    Proposition O (coprime blow-up $\mathrm{lcm}=hh'$, witness family
    $A^{h-1}C$ vs. $A^hC$).
  - logdet-equalL (repaired/reaudited): Lemma G (equal-length geometric
    separation) and Proposition B ($\mathrm{TV}(q_S,q_g)\ge \lambda/L$,
    $\mathrm{D}_{\mathrm{Bh}}(q_S,q_g)\ge \lambda^2/(2L^2)=98/225/L^2$,
    and the KL forms), with Corollary N that no same-length $B=L$ pair is a
    near-twin.
- Each pointer states the corresponding boundary: no closure of the balanced
  $B=L$ residual or Family I; no two-point target and no closure of the
  $B>L$ residual; obstruction only, not closure; pairwise separation bound
  only, not extending to cross-length pairs. No leaf label is changed.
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
- Verifier: `python3 scripts/verify_506_paper_section8_part9.py` -> OK
- Referenced note verifiers:
  - `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` -> OK
  - `python3 -I docs/research/verify_506_bl_neartwin_g01_generalk.py` -> OK
  - `python3 -I docs/research/verify_506_logdet_crosslength.py` -> OK
  - `python3 -I docs/research/verify_506_logdet_equalL.py` -> OK
- `python3 scripts/check-research-docs.py` -> pass

## Ledger

- Question: Add a small honest paper Section 8 reference to four recently
  merged $\varepsilon=1/20$ research notes, with exact labels and no closure
  claim.
- Result: Added a small Section 8 paragraph referencing the four merged notes,
  their PASS audits/reaudit, and their verifiers with exact labels; no
  theorem/closure claim.
- Epistemic class: [imported] from the merged/audited notes and reaudit;
  [judgement] for the placement as a small paper reference. No new
  mathematical claim.
- Assumptions: Scope lock as above; each referenced note's own assumptions.
- Evidence: files and verifier commands listed above.
- Failed approaches: not applicable (documentation/reference packet). Did not
  claim closure of the balanced residual, Family I, the $B>L$ residual, the
  cross-length obstruction, or the equal-length separation; did not promote
  any narrowing to milestone-2 closure.
- Recommended next packet: continue M2 residual work and M3/M4 obligations per
  the scope lock; treat this only as a paper-reference health check.
- Branch and commit: `research/506-s51-papersec8part9-20261229` (this commit).
