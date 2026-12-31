# Audit: `bl-neartwin-g01-extreme-twoblock-cert-506` (EBTB g0=1,k=1 drift-certificate boundary)

Status: **independent audit note (PASS, one factual defect recorded); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31. Audited commit: `7ac8fb6914a8cd92a2b7d8e65cdae721c4960a8d` on branch `research/506-s51-bl-neartwin-residual3-20261231` (worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_neartwin_residual3_506`), based on `origin/optimal-noisy`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audits #506 M2 (exactly `epsilon = 1/20`) only.

## Audited artifacts

- `docs/research/bl-neartwin-g01-extreme-twoblock-cert-506.md`
- `docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift.py`

## What was checked

1. **Scope/claim hygiene.** The note is explicitly scoped as a small exact research note on an explicit named EBTB subclass. It states: not Lean-checked; no milestone 2 closure claim; no proof/refutation of the near-twin inequality for any EBTB pair; no confirmed residual member; `C_B`/near-twin-ness treated as hypotheses where invoked; no general lower bound. This matches #506 M2 discipline.

2. **Constants.** `epsilon=1/20`, `lambda=14/15`, `C=3*10^14`, `Q_B=2.1*10^7`, `Q_LC=4.2*10^-4*C=1.26*10^11` are consistent with the note and verifier.

3. **EBTB drift specialization (proved claim).** For `T=A^L C^{h-L}` (`p=L,q=h-L,h=p+q>=2L`), substitution into the imported two-block drift formula gives
   `Drift_T(L)=2L^2*(h-L)/h^2 - 2*(L^2-1)/(3*h)`, and block swap gives the same value. Independently rechecked by direct cyclic-window enumeration for small/random cases and by exact rational identity in the audit verifier.

4. **Bounds (proved claim).** For fixed `h`, `p*q` is minimized at `p=L` (or `q=L`) and maximized at `p~h/2`, so drift is minimized at the extreme block and maximized at the balanced block. Extreme-block drift is nonnegative and `<= L/2` (equality only degenerate `L=1,h=2`). The real maximizer over `h>=2L` is at `h = 6L^3/(2L^2+1) = 3L - 3L/(2L^2+1)`, i.e. within distance <=2 of `3L`, with value `(2L^2+2)/(9L) ~ 2L/9`; it tends to `0` as `h -> infinity`. This supports the note's qualitative bound statement.

5. **B^4 drift-certificate boundary (proved specialization claim, imported certificate).** The note correctly states the specialization of the imported drift-note Corollary (a): under g0=1,k=1 hypotheses, `1 + Dmax <= Q_B * B^4 / lcm(h,h')^2` certifies and excludes the pair from `R_{B>L}`. The audit treats the certificate as an imported consequence (not re-derived here) and checks its arithmetic on named witnesses.

6. **Witnesses.**
   - `L=3,h=6,h'=7,B=7`: `gcd=1`, extreme blocks, `Dmax=104/147`, certificate holds (checked).
   - `L=100,h=201,h'=202,B=202`: `gcd=1`, extreme blocks, `Dmax < L/2` (exact rational, ~25.17), certificate holds (checked).
   - Large-`L` tight-`B`: `L=10^9,h=2L+1,h'=2L+3,B=h'`: `Dmax ~ 1.667e8 > L/7`, threshold `Q_B*B^4/lcm^2 ~ 2.100000042e7` (i.e. ~`Q_B`), so certificate fails by a large factor (~8). The certificate becomes satisfied when `B` is very large relative to `lcm` (e.g. `B=10^15`, threshold astronomically large). Checked.
   - Balanced-window contrast: imported spreadnext obstruction is numerically consistent (`Dmax ~ L/2`, threshold ~`Q_B`, fails) as checked.

7. **Verifiers / mutation.** Original verifier: `python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift.py` -> `OK`; `--mutate` -> `MUTATION FAIL`, exit 1. Independent audit verifier: `python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift_audit.py` -> `OK`; `--mutate` -> `MUTATION FAIL`, exit 1. `python3 scripts/check-research-docs.py` passes.

## Defect found (non-blocking for the audited claim)

- **Witness-threshold typo in text:** in §4/ledger the large-`L` tight-`B` non-certified witness states `Q_B*B^4/lcm^2 < Q_B/10`, but the actual value is `Q_B * h'^2 / h^2 ~ Q_B` (about `2.100000042e7`, not `<2.1e6`). The core claim remains defensible and is verified: the certificate fails by a large factor because `Dmax ~ 1.67e8 >> ~2.1e7`. The original verifier does not assert this threshold text.

Minor hygiene note (not a mathematical defect): the note cites `bl-neartwin-g01-twoblock-drift-506.md` and `bl-balanced-neartwin-contest-residual-506.md` as "(merged)" but those filenames are not present in this worktree/origin snapshot; the intended merged references should be named/linked to existing docs.

## Verdict

**PASS (defensible with one recorded factual defect).** The mathematical specialization, bounds, certificate boundary, and witness classification are correct and independently reproducible; scope is properly limited (no M2 closure, no general lower bound, no Lean claim). The recorded threshold typo should be corrected in a follow-up edit but does not invalidate the audited boundary claim.

## Audit artifacts

- `docs/research/bl-neartwin-g01-extreme-twoblock-cert-506-audit.md` (this note)
- `docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift_audit.py`

## Reproduction

- `python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift.py` (original, in source worktree)
- `python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift.py --mutate` (original, expected exit 1)
- `python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift_audit.py`
- `python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift_audit.py --mutate` (expected exit 1)
- `python3 scripts/check-research-docs.py`
