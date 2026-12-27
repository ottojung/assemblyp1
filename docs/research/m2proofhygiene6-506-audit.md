# Audit: BALC Q=2 (row 19) explicit-constants hygiene note (#506)

Status: independent audit note (not Lean-checked). 2026-12-27.
Packet: `m2proofhygiene6audit` (audit of `origin/research/506-s51-m2proofhygiene6-20261226`).

## Target

- Branch/commit audited: `origin/research/506-s51-m2proofhygiene6-20261226` @ `724a6b61c3e1e5b82974555c3c8818423b05e9db` ("research: make BALC Q=2 (row 19) constants explicit (#506)").
- Base: `43f383a0` (`origin/optimal-noisy` at authoring time), recorded in the note.
- Files: `docs/research/balcq-explicit-constants-506.md`, `docs/research/verify_506_balcq_explicit_constants.py`.
- Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (M2, exactly `epsilon=1/20`).

## Checks performed

- Read target note and verifier on the target commit.
- Read scope lock and required context: `docs/research/joint-input-linear-goal-506.md`; `HANDOVER.md` absent in this worktree (`sed` reported missing). Read merged proof-hygiene / BALC sources on `origin/optimal-noisy`: `bounded-ambiguity-length-certificate-506.md`, `partial-rotation-ambiguity-506.md`, `bounded-rotation-ambiguity-506.md`, `list-completeness-map-v2-506.md` (row 19), `const-rows-44-46-506.md`, `monotone-lap-cq-506.md`.
- Verified extracted constants against source formulas:
  - BALC §2-§4: `C_Q^thresh=2^28 (Q+1)^2`, `m=C_Q^thresh*L^3`, `g=t+2`, `(m+1)g` certification count, anchor/frequency/per-group/vote failures, threshold grid `T_j=p0 L+(8j+4)a` (`p0=29/300`, `a=ceil(sqrt(16 L b))`), endpoint margin `|z-c_j/h|<=8e`, `e=1/(256 L^2)`, separation `>1/(4L^2)` and `16e<1/(4L^2)` all match source.
  - Q=2 arithmetic: `2^28*9 = 2,415,919,104`; `2^17*9/2^28*9 = 1/2048 <= 1/64`; `2^g*(1/16)^(g/2)=2^-g <= delta/4`; `16e=1/(16L^2) < 1/(4L^2)`; `8e=1/(32L^2)`. Correct.
  - Near-full generator (partial-rotation-ambiguity §0): `r_2=2, R_2=24, C_2=460,800, C'_2=460,801, A_2=51` matches formula and source.
  - Full-length generator (bounded-rotation-ambiguity §0): `R_2=16, C_2=237,568, C'_2=237,569, A_2=34` matches formula and source.
  - End-to-end composition: `n >= 2*(C_thresh+1)*L^3*(t+2)` is a sufficient certification-half condition for `(m+1)g <= n/2` (since `(m+1)g <= (C_thresh+1)*L^3*(t+2)`). Q=2 value `4,831,838,210` correct. Conservative packaged `C_2^{end}=10*(C_thresh+1)=24,159,191,050` is sufficient for `t>=3` because `2*(t+2) <= 10t/3 <= 10t`; correctly labeled crude/conservative. Generator-half guard lower order than `L^3` certification term under cited source guard; correctly qualified.
- Ran verifier on target commit in a detached temp worktree:
  - `python3 -I docs/research/verify_506_balcq_explicit_constants.py` -> `OK` (exit 0).
  - `python3 -I docs/research/verify_506_balcq_explicit_constants.py --mutate` -> `MUTATION FAIL` (exit 1, `A: C_thresh(2) == 2^28*9`, `A: C_thresh(2) == 2_415_919_104`).
  - `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0).
- Commit/signature check (target): signed `gpg: Good signature ... Otto Jung <otto.jung@vauplace.com>`, EDDSA key `08AF2726387BD4A4C87DF1821BEDDF96D7B1BA2B`; author/committer Otto Jung; `Co-authored-by` trailer present.
- Merge-clean check vs current `origin/optimal-noisy` (`e11309c8`): target is based on `43f383a0` (ancestor of `origin/optimal-noisy`), not rebased on tip; `git merge-tree` shows no textual conflict. Content is merge-clean; branch base is stale.

## Findings

1. **Minor prose repair (non-blocking).** Section 5 says "the explicit end-to-end bound `2*(C_thresh(2)+1)*L^3*(t+2) >= (m+1)*g`..." but the actual certification guard is `(m+1)*g <= n/2`; the stated `n` bound is `2*(C_thresh(2)+1)*L^3*(t+2) >= 2*(m+1)*g` (factor 2 on the right). The verifier checks the correct stronger condition (`sufficient >= 2*cert_reads` and `(m+1)*g <= sufficient//2`), and Section 4 states the condition correctly. Suggested repair: change Section 5 to `2*(C_thresh(2)+1)*L^3*(t+2) >= 2*(m+1)*g` or phrase as "suffices for `(m+1)*g <= n/2`".
2. **No other mathematical/accounting defect found.** Constants, formulas, Q=2 arithmetic, generator values, and cited source anchors match.

## Non-claims / scope

- No new theorem, no milestone-2 closure claim, no general lower bound, no selector claim.
- Scope lock intact (`epsilon=1/20`, M2 only).
- Proved-vs-imported distinction is explicit in the note.
- The note does not change `bounded-ambiguity-length-certificate-506.md` or the map.

## Verdict

**PASS with minor repair (non-blocking).** Core constants/claims are precise and correctly derived/checked; verifier and docs check pass; scope/epistemic labeling is intact. One small Section 5 wording repair is recommended (factor-2 on the right-hand side of the displayed guard); it does not affect the verified formulas or the code.
