**Question:** Is there an explicit `O(L)`-per-read all-lag correlation statistic/
certifier for the spread near-periodic `h = L` class, or does every such
statistic require `omega(L)` work per read?

**Result:** [proved] Per-lag `X_d` is `O(L)`-per-read certified (Corollary 1a of
  correlation note). [obstructed] Direct per-lag evaluation of the full candidate
  profile costs `Theta(L^2)` work/read; pair enumeration is also `Theta(L^2)`
  expected. [open] No non-enumerative all-lag `O(L)`-per-read statistic/certifier
  is exhibited or proved impossible. The two-defect unique-lag family (Lemma C1/C2)
  confirms the direct-fixed-lag gap concretely. Milestone 2 not claimed.

**Epistemic class:** proved per-lag certification + obstructed direct-route +
  finite witness family + open all-lag gap. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `h=L` spread near-periodic; branching allowed; estimator blind
to `h,B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L, 0<delta<=1/8`;
word-RAM `O(nL)` including preprocessing and output.

**Evidence:** `verify_506_bl_balanced_spread_nearperiodic_audit.py` (`OK ...`);
`--mutate` fails. `check-research-docs.py` passes.

**Failed approaches / judgement:** direct per-lag evaluation requires
  Theta(L) lag checks per read; pair enumeration is Theta(L^2) expected; no
  FFT/sub-quadratic all-lag certifier found. The two-defect unique-lag family
  (Lemma C1/C2) makes the direct-route gap concrete. No general lower bound.

**Recommended next packet:** [judgement] design and exhibits an explicit
  `O(L)`-per-read all-lag correlation statistic with certification for the
  h=L near-periodic class, or prove a word-RAM lower bound showing any such
  statistic requires `omega(L)` work. Alternatively, prove a way to extract a
  constant-size true-candidate lag set from reads within the #506 budget.

**Branch:** `research/506-s51-balanced-spread-nearperiodic-audit-20261229`
**Commit:** 316c36e974d729d7b61567f089b53f8e438f4ec4