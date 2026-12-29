# Audit: paper Section 8 part 11 merged-note references (#506, M4)

Status: independent audit note. 2026-12-29, audited against
`origin/research/506-s51-papersec8part11-20261229` at `42006a20`
(single commit `docs: add paper Section 8 part 11 merged-note references
(#506, M4)` over `6f089bb1`, the current `origin/optimal-noisy`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit
does not change the goal, does not consider other noise rates, and does not
claim general lower bounds or milestone completion.

## Audited artifact

- `paper/sections/08-algorithmic-complexity.tex` (Section 8,
  `\subsection{Merged M2 support notes and Lean support modules}`,
  `subsec:noisy-m2-support-notes`; two new paragraphs referencing the merged
  `B=L` balanced full-profile polarization note and the merged balanced
  orbit-polarization deficit note, plus a short header line)
- `docs/research/paper-section8-part11-506.md` (new follow-up note on the
  target branch)
- `scripts/verify_506_paper_section8_part11.py` (new finite verifier on the
  target branch)

## Verdict

**PASS with repair R-P8P11-1 applied.** One factual link repair was required and
has been applied (see Repairs). After the repair the pointers are factual and
conservative, no closure claim is made, no scope drift occurs, the cited merged
filenames resolve on `origin/optimal-noisy` (with the single audit file that
lives on a prior branch now correctly qualified), and both
`python3 scripts/check-research-docs.py` and
`python3 scripts/verify_506_paper_section8_part11.py` pass.

## Checks performed

### 1. Pointers factual and conservative (no closure claim, no scope drift)

- The paper pointer and the follow-up note both label the two referenced notes
  as merged (repaired and re-audited), not pending. This matches the actual
  state on `origin/optimal-noisy`:
  - `docs/research/bl-balanced-fullprofile-polar-506.md` is present with
    `docs/research/bl-balanced-fullprofile-polar-506-reaudit.md` (verdict
    PASS R-BBFP-1--R-BBFP-5).
  - `docs/research/bl-balanced-orbit-polar-506.md` is present with
    `docs/research/bl-balanced-orbit-polar-506-reaudit.md` (verdict
    PASS R-BBOP-1--R-BBOP-4).
- Full-profile pointer content matches the merged note:
  - full-profile polarization sandwich for balanced equal-composition pairs
    (upper bound via polarized maximum `\Phi(L,e_1,e_2)`, lower bound via
    Jensen) using the balanced sum identity
    `\sum_\rho e_\rho = 3L^2/4`.
  - R-BBFP-1 (`e_1 \ge 2` for balanced pairs, so the `(1,*)` profiles are
    infeasible), R-BBFP-2 (no feasible balanced profile is forced non-SEP* by
    the lower bound), and the corrected feasible consequence table
    (`(2,2)` from `L \ge 20`, `(2,3)` from `L \ge 60`, `(3,3)` from
    `L \ge 80`, and a few larger-`L` small pairs).
  - "It proves no C-e2, no BAL-BL-SEP, and no closure; no change to
    `\mathcal U_a` or `\mathcal U_b`."
- Orbit-polar pointer content matches the merged (repaired) note:
  - balanced orbit-Lipschitz/polarization deficit
    `R_{\mathrm{ub}}(m,D,e_1) \le L^2/4 + a - 2L` and its full-orbit
    specialization `R_{\mathrm{full}}(D,e_1)`, with `D \ge 2` as the first
    real case.
  - The algebraic `D=1` corner is vacuous for primitive pairs (primitivity
    already forces `D \ge 2`) and does not add a C-e2 exclusion; the real
    `D \ge 2` regime remains open.
  - "It proves no C-e2 and no closure; no change to `\mathcal U_a` or
    `\mathcal U_b`."
- The four part-9 notes (bl-balanced-d2-orbit, bl-neartwin-g01-generalk,
  logdet-crosslength, logdet-equalL repair) remain referenced in the
  paragraph above; this part adds only the two merged pointers and updates
  the full-profile status from pending to merged/repaired. No new theorem,
  no leaf-label change, no scope change.
- Scope lock confirmation present in the note (epsilon=1/20 only; no other
  noise rates; no milestone completion claim).

### 2. Cited note filenames exist on `origin/optimal-noisy`

Cited merged notes and their audits/verifiers (all present on
`origin/optimal-noisy`):

- `docs/research/bl-balanced-d2-orbit-506.md`
- `docs/research/bl-balanced-d2-orbit-506-audit.md` (verdict PASS)
- `docs/research/bl-balanced-d2-orbit-506-reaudit.md`
- `docs/research/verify_506_bl_balanced_d2_orbit.py` (prints OK)
- `docs/research/bl-neartwin-g01-generalk-506.md`
- `docs/research/bl-neartwin-g01-generalk-506-audit.md` (verdict PASS)
- `docs/research/verify_506_bl_neartwin_g01_generalk.py` (prints OK)
- `docs/research/logdet-crosslength-506.md`
- `docs/research/logdet-crosslength-506-audit.md` (verdict PASS with repairs)
- `docs/research/verify_506_logdet_crosslength.py` (prints OK)
- `docs/research/logdet-equalL-506.md`
- `docs/research/logdet-equalL-506-reaudit.md` (verdict PASS)
- `docs/research/verify_506_logdet_equalL.py` (prints OK)
- `docs/research/bl-balanced-fullprofile-polar-506.md`
- `docs/research/bl-balanced-fullprofile-polar-506-reaudit.md` (verdict
  PASS R-BBFP-1--R-BBFP-5)
- `docs/research/verify_506_bl_balanced_fullprofile_polar.py` (prints
  `OK: 22909 checks`; `--mutate` prints `MUTATION FAIL`)
- `docs/research/bl-balanced-orbit-polar-506.md`
- `docs/research/bl-balanced-orbit-polar-506-reaudit.md` (verdict
  PASS R-BBOP-1--R-BBOP-4)
- `docs/research/verify_506_bl_balanced_orbit_polar.py` (prints
  `OK: 261581 checks`; `--mutate` prints `MUTATION FAIL`)
- `docs/research/paper-section8-part9-506.md`
- `docs/research/paper-section8-part10-506.md`
- `docs/research/joint-input-linear-goal-506.md`

One cited audit file is NOT on `origin/optimal-noisy` and was therefore
qualified (repair R-P8P11-1):

- `docs/research/bl-balanced-orbit-polar-506-audit.md` is MISSING on
  `origin/optimal-noisy`; it exists only on prior branch
  `research/506-s51-audit-bl-balanced-orbit-polar` @ `93771a11`. The
  follow-up note already stated "audit on prior branch"; the paper pointer
  now states the same. Its re-audit
  `docs/research/bl-balanced-orbit-polar-506-reaudit.md` IS on
  `origin/optimal-noisy` and is cited as merged/repaired.

All other `.md`/`.py` filenames referenced by the paper pointer and the
follow-up note resolve on `origin/optimal-noisy`.

### 3. `python3 scripts/check-research-docs.py` passes

Run on the audited (and repaired) branch:
`research documentation integrity checks passed` (exit 0).

### 4. `python3 scripts/verify_506_paper_section8_part11.py` passes

Run on the audited (and repaired) branch:
`paper Section 8 part 11 merged-note refs verification: OK` (exit 0). The
verifier also re-runs the six cited note verifiers
(`verify_506_bl_balanced_d2_orbit.py`,
`verify_506_bl_neartwin_g01_generalk.py`,
`verify_506_logdet_crosslength.py`,
`verify_506_logdet_equalL.py`,
`verify_506_bl_balanced_fullprofile_polar.py`,
`verify_506_bl_balanced_orbit_polar.py`), all of which print OK.

### Independent merged-artifact checks

- Re-read `bl-balanced-fullprofile-polar-506.md` and its re-audit on
  `origin/optimal-noisy`: the pointer's R-BBFP-1/R-BBFP-2/table summary
  matches the repaired note and the re-audit verdict (PASS
  R-BBFP-1--R-BBFP-5). The core sandwich and the mutation check are
  unchanged (R-BBFP-5).
- Re-read `bl-balanced-orbit-polar-506.md` and its re-audit on
  `origin/optimal-noisy`: the pointer's deficit formula, `D \ge 2` first real
  case, vacuous `D=1` corner, and R-BBOP-1--R-BBOP-4 summary match the
  repaired note and the re-audit verdict (PASS R-BBOP-1--R-BBOP-4). The
  verifier is non-vacuous (`OK: 261581 checks`; `--mutate` fails).
- Re-read the orbit-polar audit on prior branch
  `research/506-s51-audit-bl-balanced-orbit-polar` @ `93771a11`: it is a
  FAIL (repairable) audit with repairs R-BBOP-1--R-BBOP-4, all of which the
  repaired note and re-audit confirm are applied. This supports citing it as
  an audited (repaired) source, but only as living on that prior branch.

## Repairs

- **R-P8P11-1 (applied):** The paper pointer cited
  `docs/research/bl-balanced-orbit-polar-506-audit.md` as though it existed on
  `origin/optimal-noisy`, but it exists only on prior branch
  `research/506-s51-audit-bl-balanced-orbit-polar`. Qualified the citation in
  `paper/sections/08-algorithmic-complexity.tex` to read
  `\texttt{docs/research/bl-balanced-orbit-polar-506-audit.md} on prior branch
  \texttt{research/506-s51-audit-bl-balanced-orbit-polar}`, and added the same
  qualification to the follow-up note's Status line. No change to the
  verifier (it only requires the filename substring, which is retained). No
  theorem, leaf label, or scope change.

## Inherited (non-blocking) observations

- R-BBFP-6 (from the full-profile re-audit): the full-profile consequence
  table uses `L \ge 80` for `(3,3)` and `L \ge 200` for `(2,4)`, which are
  true but not minimal (first appearance `L = 72` and `L = 196`). The
  part 11 pointer faithfully reproduces the note's conservative bounds; this
  is a precision refinement inherited from the full-profile note, not a part 11
  error. It does not affect the verifier (which does not assert the `L`
  thresholds) and is recorded here for completeness. No repair applied.
- The full-profile note itself is not Lean-checked and makes no closure claim;
  the part 11 pointer correctly states this boundary.

## Ledger

- Question: Is the paper Section 8 part 11 reference packet (merged-note
  references for full-profile polarization and balanced orbit-polarization
  repair) factual, conservative, correctly scoped, and verified?
- Result: PASS with repair R-P8P11-1 applied. Pointers are factual and
  conservative; no closure claim; no scope drift; cited merged filenames
  resolve on `origin/optimal-noisy` (the single audit file on a prior branch
  is now correctly qualified); `check-research-docs.py` and
  `verify_506_paper_section8_part11.py` pass; all six cited note verifiers
  pass.
- Epistemic class: audit (factual/consistency verification + verifier rerun +
  independent merged-artifact check). Not Lean-checked. No new mathematical
  claim.
- Assumptions: scope lock
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  (epsilon=1/20 only); each referenced note's own assumptions; the
  orbit-polar audit is read from its prior branch and treated as cited
  (audited/repaired) evidence, not as a file on `origin/optimal-noisy`.
- Evidence: files and verifier commands listed above; six note verifiers OK;
  `OK: 22909 checks` / `MUTATION FAIL` for full-profile;
  `OK: 261581 checks` / `MUTATION FAIL` for orbit-polar.
- Failed approaches: not applicable (audit only). Repaired one broken
  relative link (R-P8P11-1); did not claim the orbit-polar audit file exists
  on `origin/optimal-noisy`, did not claim closure of C-e2, BAL-BL-SEP,
  Family I, the balanced residual, or milestones 2/3/4, and did not promote
  any narrowing to a closure claim.
- Recommended next packet: apply R-BBFP-6 (minimal `L` thresholds) to the
  full-profile note if desired; continue M2 residual work on the first
  feasible remaining case `(2,2)` and the real `D \ge 2` orbit regime;
  continue M3/M4 obligations per the scope lock.
- Branch and commit: `research/506-s51-papersec8part11audit-20261229` (this
  commit).