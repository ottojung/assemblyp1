# Audit: `B > L` near-twin contest residual followup (#506, M2, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS).** Session 51, 2026-12-31, branch `audit/506-s51-neartwin-contest-residual-followup-20261231`, based on `origin/optimal-noisy` (tip `6950bc2d8`, which is after `733e913d05`). Audited packet: `research/506-s51-neartwin-contest-residual-followup-20261231` at commit `ec4476b283c2788cda6ac6269e27ac37b9e73dc4` (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Scope-lock check

The packet states milestone-2 scope explicitly (`epsilon = 1/20` only; primitive circular DNA genomes in `C_506(L)`, singleton own-length `L`-spectrum fibre, branching permitted; unknown true length `h >= L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n>=1`). It does not introduce other noise rates, does not claim a general lower bound, and does not claim milestone-2 closure. **Scope-lock: PASS.**

## 1. Constants and witness checks

Constants were independently recomputed and match the packet and scope lock:
`lambda = 14/15`, `C = 3 x 10^14`, `v5 = 45472/855`, `c_B = ln 2/(684*v5) ~ 1.9052467e-5`, `C*c_B ~ 5.715740e9`, `kappa = 18.08/(C*c_B) ~ 3.163023e-9` (in `(3.162e-9, 3.164e-9)`), `G0 = 0.0111*C = 3.33e12`, `Q_LC = 4.2e-4*C = 1.26e11`, `Q_B = 2.1e7`, `R2` threshold `5.5e8`.

Explicit witness family checked:
`S_{B,L} = A^p C^q`, `p=B/2`, `q=B/2-1`, `|S|=h=B-1`; `g_{B,L}=A^{p'}C^{q'}`, `p'=B/2-1`, `q'=B/2-2`, `|g|=h'=B-3`; `g0=gcd(B-1,B-3)=1` for odd `B-1`; `k=1` (letter compositions differ). The note's structural claims (membership/singleton-fibre/R2/R3-spread/R1/target-B4 context) are explicitly marked as imported from audited witness4/spreadnext notes, not reproved here; this is correctly scoped.

## 2. Formula / computation checks (independent)

Independent verifier [verify_506_neartwin_contest_residual_followup_audit.py](verify_506_neartwin_contest_residual_followup_audit.py) rechecked:

- **D formula:** for the two-block family, exact algebraic identity
  `D = p_S-p_g = (1/lcm)((2L-3) delta_{A^L} + (2L-1) delta_{C^L} - 2*sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`, with `TV=(4L-4)/lcm`, by direct cyclic-window enumeration on multiple `(B,L)` instances. PASS.
- **Clean D_B asymptotic:** exact Decimal computation gives `D_B(p_S,p_g) * B^3 / L -> (L-1)/L` (L=3 -> 2/3, L=5 -> 4/5, L=8 -> 7/8) and `L=10,B=10^6` ratio `0.9000...`. This confirms the packet's small correction of spreadnext's `~L/B^3` coefficient to `(L-1)/B^3`; the conclusion is unchanged as the packet states. PASS.
- **Noisy D_B (30 instances):** independent exhaustive read-enumeration recomputation (rational channel matrix, float accumulation over all `4^L` reads, as disclosed) for `L=2..6`, `B` in the stated range (30 rows total). Every row has `BC in (0,1)`, satisfies data-processing sanity `D_B(q_S,q_g) <= D_B(p_S,p_g)+1e-9`, satisfies A-count TV^2/2 lower-bound sanity, and is above the near-twin threshold `kappa*L/B^3`. Minimum ratio `D_B(q_S,q_g)/(kappa*L/B^3) = 1.897477e8` (at `L=2,B=18`), matching the packet's `>= 1.89e8` claim. Spot-checked the six table rows printed in the note. PASS.

## 3. Overclaim / closure check

The packet labels the result as "fail-closed obstruction with explicit witness; finite exact/noisy computation; not Lean-checked; no milestone 2 closure claim." Section 5 explicitly disclaims: no proof/refutation of near-twin-ness for the large-$B$ candidate, no confirmed $R_{B>L}$ member, no proof of the two-point target in the $g0=1,k=1$ subcase, no closure of the $B>L$ residual / milestone 2, no general lower bound, no Lean-checked statement. The asymptotic gap is stated both ways (clean upper bound above threshold by ~$1/\kappa$; best lower bound far below). **No closure/overclaim: PASS.**

Small notes (non-blocking): the noisy computation is float-accumulated over $4^L$ reads (disclosed as "exact-enough float computation"); for $L<=6$ this is numerically safe and the sanity checks pass. The packet's "Commit: (this commit)" placeholder is harmless. The correction to spreadnext's asymptotic coefficient is accurate and properly scoped.

## 4. Verifier runs

From worktree root (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/near_twin_contest_residual_audit_506`):

- Packet verifier (extracted from audited commit): `python3 -I /tmp/opencode/verify_506_neartwin_contest_residual_followup.py` -> `OK: 447 checks passed`, `noisy rows: 30`.
- Packet verifier mutation: `python3 -I /tmp/opencode/verify_506_neartwin_contest_residual_followup.py --mutate` -> `MUTATION FAIL` (exit 1).
- Independent audit verifier: `python3 -I docs/research/verify_506_neartwin_contest_residual_followup_audit.py` -> `OK: 426 checks passed`, `noisy rows: 30`, `min ratio: 1.897477e+08`.
- Independent audit verifier mutation: `python3 -I docs/research/verify_506_neartwin_contest_residual_followup_audit.py --mutate` -> `MUTATION FAIL` (exit 1).

## Verdict

**PASS (audit).** The packet is within #506 M2 scope, uses explicit constants/witnesses, its D formula / clean asymptotic / 30-row noisy computation are independently reproduced, and it makes no closure or overclaim. The near-twin decision for the large-$B$ candidate remains open (fail-closed), as stated.

## Ledger

- Question: Independent audit of `research/506-s51-neartwin-contest-residual-followup-20261231` (ec4476b28) for #506 M2 only.
- Result: PASS. Constants/scope/explicit witness/fail-closed framing verified; D formula, clean asymptotic `(L-1)/B^3`, and 30 noisy instances independently reproduced (min ratio 1.897e8 > 1).
- Epistemic class: audit of a finite exact/algebraic + small exact-enough numeric computation note; no new theorem, no closure.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; imported witness4/spreadnext/residual facts as cited by the packet.
- Evidence: packet verifier (`OK: 447 checks passed`, `--mutate` MUTATION FAIL); independent [verify_506_neartwin_contest_residual_followup_audit.py](verify_506_neartwin_contest_residual_followup_audit.py) (`OK: 426 checks passed`, `--mutate` MUTATION FAIL); `python3 scripts/check-research-docs.py` passes.
- Failed approaches: none (audit only).
- Recommended next packet: per packet recommendation - prove a channel-aware lower bound `D_B(q_S,q_g) >= c*L/B^3` with `c>kappa` for this two-block family (or larger subclass), or find a different explicit family whose noisy $D_B$ can be upper-bounded below `kappa*L/B^3`.
- Branch: `audit/506-s51-neartwin-contest-residual-followup-20261231`
- Commit: (this commit)
