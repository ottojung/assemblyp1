# Independent audit: two-weighted-multirun-meter-candidate-506.md (#506 M2)

**Date:** 2026-12-30
**Audit target:** commit `e2a58abf4` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_506`
(`docs/research/two-weighted-multirun-meter-candidate-506.md` and
`docs/research/verify_506_two_weighted_multirun_meter_candidate.py`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No closure claim, no leaf-label change, no theorem, no paper/note edits.

## 0. Verdict

**PASS with repairs R-TWMC-1..R-TWMC-2 (recorded; no M2 closure).** The
candidate note is defensible as a small conditional candidate/witness note:
scope is stated, the WM(1) winding identity and mean formula are algebraically
correct, the reciprocal estimator algebra is correct, the TWO witness numbers
are exact (`f_b=(4561,471,491,477)`, `A_{v*,1}=A_{v*,2}=0`, `D_{v*}=-20`,
`Vsig(v*)=4`, `Nbad_geom=Nbad_pattern=2295`, `L'*Vsp=963223/29970000 <= 1600`),
the verifier passes and `--mutate` exits 1, and no M2/XREP-RM closure is
claimed. Two repairs are needed in the candidate note/proof text.

## 1. Checks performed

- Confirmed audit worktree clean and based on `origin/optimal-noisy`; confirmed
  target commit `e2a58abf4` exists in
  `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_506`
  and changes only the two target files.
- Ran the target verifier from the source worktree:
  `python3 -I docs/research/verify_506_two_weighted_multirun_meter_candidate.py`
  -> PASS (`OK: 328 checks passed`).
- Ran mutation mode:
  `python3 -I docs/research/verify_506_two_weighted_multirun_meter_candidate.py --mutate`
  -> exit 1 (`FAILED: WM(1) winding identity`), as required.
- Independently recomputed the TWO witness from the note's construction
  (`Random(50657)`, `S = A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`,
  `h=6000`, `L'=999`): letter counts `(4561,471,491,477)`, `Nbad` geometric and
  pattern both 2295, `Vsp = 963223/(999*6000*4995) = 963223/29970000`.
- Independently checked WM(1): `v_0*h + sum_b v_b*f_b = D_v + sum_j A_{v,j}*w_j`
  by substitution (`h=C+sum_j p_j*w_j`, `f_b=F_b^{all}+sum_j n_{j,b}*w_j`).
- Independently checked the mean formula:
  `E Z_v = q0*sum_b v_b + (K-q0)*sum_b v_b*f_b/h`, and under `A_{v,j}=0` this is
  `q0*sum_b v_b + (K-q0)*(D_v-v_0*h)/h` with `q0=1/60`, `K-q0=14/15`.
- Independently checked the reciprocal algebra:
  `h = D_v / (((Z_v-EZ_v)/ (K-q0)) + v_0)` when `D_v!=0` and denominator nonzero.
- Independently checked the margin/concentration implication (see R-TWMC-1).
- Checked scope/cost claims against
  [two-meter-506.md](two-meter-506.md),
  [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md),
  [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
  [xreprm-remaining-506.md](xreprm-remaining-506.md),
  [bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md), and
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
- Ran `python3 scripts/check-research-docs.py` (PASS).

## 2. Claim audit (summary)

| Claim | Result | Notes |
| --- | --- | --- |
| Scope lock | PASS | Matches #506 M2 scope exactly; no B/h input; O(nL) target stated. |
| WM(1) winding identity / invariant form | PASS | Algebraically correct; finite random checks in target verifier. |
| Mean formula | PASS | Uniform-start + symmetric-channel indicator identity gives stated formula. |
| Reciprocal estimator formula | PASS | Algebraically correct when `D_v!=0` and denominator nonzero. |
| TWO witness numbers | PASS | `f_b`, `A_{v*,j}`, `D_{v*}`, `Vsig`, `Nbad=2295`, `L'*Vsp=963223/29970000`, WM(5) inequality all recomputed exactly. |
| Verifier pass / mutate exit 1 | PASS | 328 checks pass; `--mutate` exits 1 on first injected failure. |
| Cost shape | PASS (minor caveat) | Per-read O(L), n-read O(nL) are justified for fixed known `v,L'`; Bernstein read-count shape O(Vsig*H^4/L) matches source but hides D_v dependence and is explicitly non-certified as a constant. |
| Margin / recovery statement | FAIL -> repair recorded (R-TWMC-1) | The stated concentration event gives `|u|<=1/(3h)<=1/6` and `|h^-h|<=2/5<1/2`, so nearest-integer rounding recovers `h`; it does **not** imply `h^(v*)=h` on the event for `v0=0`. The copied `4*|v_0|*p_max/11` bound is not implied by the stated event as written. |
| Cost-shape D_v dependence | Minor repair recorded (R-TWMC-2) | The `O(Vsig*H^4/L)` shape suppresses `D_v`; acceptable only as a non-constant shape, which the note partly caveats. |
| M2 closure / XREP-RM branch claim | PASS (none made) | Note explicitly lists lcm/certification/balanced-invariant/layout obstructions and makes no closure claim. |

## 3. Repairs recorded

- **R-TWMC-1 (note, margin):** replace "gives `h^(v*) = h` on that event" with a
  rounding statement. Under the stated concentration event,
  `u := h*(Z_v^-EZ_v)/((K-q0)*D_v)` satisfies `|u| <= 1/(3h) <= 1/6` (for
  `h>=2`), hence `|h^(v)-h| = h*|u|/|1+u| <= 2/5 < 1/2`; therefore rounding the
  real estimator to the nearest integer recovers `h`. The extra
  `4*|v_0|*p_max/11` / `|v_0|*p_max < h/4` clause is not derived from the stated
  event (it is a muddled step also present in
  [two-meter-506.md](two-meter-506.md) WM(5)) and should not be used as the
  justification.
- **R-TWMC-2 (note, cost shape):** either make the `D_v` dependence explicit in
  the Bernstein sample-size shape or label the displayed `O(Vsig*H^4/L)` as a
  fixed-`D_v`/non-constant shape. This is minor because the note already says
  "no concrete certified constant is claimed here for M2".

No closure claim added. No leaf-label changed. No theorem added.

## 4. Evidence

- `cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_506 && python3 -I docs/research/verify_506_two_weighted_multirun_meter_candidate.py` -> PASS (`328 checks passed`).
- `cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_506 && python3 -I docs/research/verify_506_two_weighted_multirun_meter_candidate.py --mutate` -> exit 1 (expected failure).
- `python3 -I docs/research/verify_506_two_weighted_multirun_meter_candidate_audit.py` -> PASS.
- `python3 -I docs/research/verify_506_two_weighted_multirun_meter_candidate_audit.py --mutate` -> exit 1 (expected failure).
- `python3 scripts/check-research-docs.py` -> PASS.

## 5. Residual risks / non-claims

- This is an audit of a conditional candidate note only. It does not certify
  `D_v!=0`, `Nbad/Vsp`, lcm choice, or balanced-invariant handling for the
  XREP-RM / BL-balanced residual family.
- The candidate does not provide a `G_S`-computable algorithm for choosing
  `v,L'` over the relevant family; the note states this obstruction.
- No M2 closure claim is made or supported.
