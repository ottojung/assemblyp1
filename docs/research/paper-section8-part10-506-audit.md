# Audit: paper Section 8 part 10 pending full-profile polarization pointer (#506, M4)

Status: independent audit note. 2026-12-29, audited against
`origin/research/506-s51-papersec8part10-20261229` at `3da5eb58`
(single commit `Add paper Section 8 part 10 pending full-profile polarization
pointer (#506, M4)` over `b5f11816`, an ancestor of current
`origin/optimal-noisy`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit
does not change the goal, does not consider other noise rates, and does not
claim general lower bounds or milestone completion.

## Audited artifact

- `paper/sections/08-algorithmic-complexity.tex` (Section 8,
  `\subsection{Merged M2 support notes and Lean support modules}`,
  `subsec:noisy-m2-support-notes`; appended paragraph referencing the pending
  (not merged) `B=L` balanced full-profile polarization note)
- `docs/research/paper-section8-part10-506.md` (new follow-up note on the
  target branch)
- `scripts/verify_506_paper_section8_part10.py` (new finite verifier on the
  target branch)

## Verdict

**PASS (no repairs).** No R-P8P10-* repair is required.

The paper/ledger-style reference is factual and conservative: it points at a
pending (not merged) research note, records its audit repairs
R-BBFP-1--R-BBFP-5, and makes no new theorem or closure claim. It keeps the
scope lock intact, makes no change to `\mathcal U_a` or `\mathcal U_b`, and
does not promote the pending note to merged status. The finite verifier and
research-doc integrity checks pass on the audited state, and all cited merged
note verifiers pass.

## Checks performed

### 1. Pointers factual and conservative (no closure claim, no scope drift)

- The paper pointer and the follow-up note both label the referenced note as
  pending / not merged into `origin/optimal-noisy`. The paper text states
  "It proves no C-e2, no BAL-BL-SEP, and no closure; no change to
  \mathcal U_a or \mathcal U_b", and the note states "no C-e2, no
  BAL-BL-SEP, no closure, no change to \mathcal U_a or \mathcal U_b".
- The pointer's content matches the pending note
  `bl-balanced-fullprofile-polar-506.md` (branch
  `packet-506-bl-balanced-fullprofile-polar-s51`; repair branch
  `packet-506-bl-balanced-fullprofile-polar-repair-s51`): full-profile
  polarization sandwich (upper bound via polarized maximum
  `\Phi(L,e_1,e_2)`, lower bound via Jensen) using the balanced sum identity
  `\sum_\rho e_\rho = 3L^2/4`.
- The pointer's audit summary matches the pending audit
  `bl-balanced-fullprofile-polar-506-audit.md` (verdict FAIL, repairable;
  repairs R-BBFP-1--R-BBFP-5):
  - R-BBFP-1: the `e_1=1` regime is infeasible for balanced
    equal-composition pairs (a single Hamming mismatch cannot preserve
    character counts), so the consequence table overcounts.
  - R-BBFP-2: the `(1,1)` "forced non-SEP*" claim is vacuous.
  - R-BBFP-3: corrected feasible table (no uncertified feasible pairs for
    `L \le 16`; `(2,2)` remains for `L \ge 20`, etc.).
  - R-BBFP-4/R-BBFP-5: minor verifier/table hygiene; core sandwich and
    mutation check unchanged.
- The four merged notes (bl-balanced-d2-orbit, bl-neartwin-g01-generalk,
  logdet-crosslength, logdet-equalL repair) remain referenced in the part 9
  paragraph above; this part adds only the pending pointer. No new theorem,
  no leaf-label change, no scope change. Scope lock confirmation present in
  the note (epsilon=1/20 only; no other noise rates; no milestone completion
  claim).

### 2. Cited note filenames exist on `origin/optimal-noisy`

Cited merged notes and their audits/verifiers (all present on
`origin/optimal-noisy`):

- `docs/research/bl-balanced-d2-orbit-506.md` (present; PASS-audited by
  `docs/research/bl-balanced-d2-orbit-506-audit.md`)
- `docs/research/bl-balanced-d2-orbit-506-audit.md` (present; verdict PASS)
- `docs/research/verify_506_bl_balanced_d2_orbit.py` (present; prints OK)
- `docs/research/bl-neartwin-g01-generalk-506.md` (present; PASS-audited
  with repair R-BLNTGK-1 applied)
- `docs/research/bl-neartwin-g01-generalk-506-audit.md` (present; verdict
  PASS)
- `docs/research/verify_506_bl_neartwin_g01_generalk.py` (present; prints OK)
- `docs/research/logdet-crosslength-506.md` (present; PASS-audited with
  repairs R-LDCL-1, R-LDCL-2 applied)
- `docs/research/logdet-crosslength-506-audit.md` (present; verdict PASS with
  repairs)
- `docs/research/verify_506_logdet_crosslength.py` (present; prints OK)
- `docs/research/logdet-equalL-506.md` (present; repaired and re-audited)
- `docs/research/logdet-equalL-506-reaudit.md` (present; verdict PASS)
- `docs/research/verify_506_logdet_equalL.py` (present; prints OK)
- `docs/research/joint-input-linear-goal-506.md` (present)
- `docs/research/paper-section8-part9-506.md` (present)

Pending (intentionally not on `origin/optimal-noisy`; exists only on the
pending branch, as documented):

- `docs/research/bl-balanced-fullprofile-polar-506.md` (MISSING on
  `origin/optimal-noisy`, present on
  `packet-506-bl-balanced-fullprofile-polar-s51`)
- `docs/research/verify_506_bl_balanced_fullprofile_polar.py` (MISSING on
  `origin/optimal-noisy`, present on the pending branch)

All other `.md`/`.py` filenames referenced by the paper pointer and the
follow-up note resolve on `origin/optimal-noisy` except the two pending
artifacts above, which the note and pointer explicitly mark as pending.

### 3. `python3 scripts/check-research-docs.py` passes

Run on the audited branch: `research documentation integrity checks passed`
(exit 0).

### 4. `python3 scripts/verify_506_paper_section8_part10.py` passes

Run on the audited branch:
`paper Section 8 part 10 pending full-profile pointer verification: OK`
(exit 0). The verifier also re-runs the four cited merged-note verifiers
(`verify_506_bl_balanced_d2_orbit.py`, `verify_506_bl_neartwin_g01_generalk.py`,
`verify_506_logdet_crosslength.py`, `verify_506_logdet_equalL.py`), all of
which print OK on `origin/optimal-noisy`.

### Independent pending-artifact check

Fetched `verify_506_bl_balanced_fullprofile_polar.py` from the pending branch
and ran it: `OK: 22912 checks`; `--mutate` prints `MUTATION FAIL` and exits 1.
The pending verifier's `[D]` table indeed lists infeasible `(1,*)` rows and a
forced non-SEP* `(1,1)` entry, confirming R-BBFP-1/R-BBFP-2; the core
sandwich checks `[A]`-`[C]` are non-vacuous and pass. This matches the
part 10 pointer's audit summary. No repair to the part 10 packet is needed:
the pointer already records the pending status and the R-BBFP repairs.

## Repairs

None. No R-P8P10-* repair is required.

## Ledger

- Question: Is the paper Section 8 part 10 reference packet (pending
  full-profile polarization pointer) factual, conservative, correctly scoped,
  and verified?
- Result: PASS (no repairs). Pointers are factual and conservative; no
  closure claim; no scope drift; cited merged filenames exist on
  `origin/optimal-noisy`; pending artifacts correctly marked as not merged;
  `check-research-docs.py` and `verify_506_paper_section8_part10.py` pass;
  all four cited merged-note verifiers pass; pending verifier independently
  confirms R-BBFP-1/R-BBFP-2.
- Epistemic class: audit (factual/consistency verification + verifier rerun +
  independent pending-artifact check). Not Lean-checked. No new mathematical
  claim.
- Assumptions: scope lock
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  (epsilon=1/20 only); each referenced note's own assumptions; pending note
  and its audit are read from the pending branch and treated as cited
  (not-yet-merged) evidence, not as merged facts.
- Evidence: files and verifier commands listed above; pending verifier
  `OK: 22912 checks` / `--mutate` fail.
- Failed approaches: not applicable (audit only). No repair was required; in
  particular, did not claim the pending note is merged, did not claim closure
  of BAL-BL-SEP, Family I, C-e2, or milestones 2/3/4, and did not promote any
  narrowing to a closure claim.
- Recommended next packet: apply R-BBFP-1--R-BBFP-4 to the pending note, then
  focus on the first genuinely feasible remaining case `(2,2)` (first appears
  at `L=20`); continue M2 residual work and M3/M4 obligations per the scope
  lock.
- Branch and commit: `research/506-s51-papersec8part10audit-20261229` (this
  commit).
