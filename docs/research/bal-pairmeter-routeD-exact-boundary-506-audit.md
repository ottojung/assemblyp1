# Independent audit: BAL pair-meter route-D exact Bernstein boundary (#506 M2, epsilon=1/20)

**Date:** 2026-12-31
**Audit target:** `docs/research/bal-pairmeter-routeD-exact-boundary-506.md` and
`docs/research/verify_506_bal_pairmeter_routeD_exact_boundary.py` (source commit:
`8b92cfe2181bcfe5578b35615225d2e90e50bfb7`, branch
`research/506-s51-bl-balanced-bal-followup12-20261231`).
**Audit branch:** `research/506-s51-bl-balanced-bal-followup12-audit-20261231`
(based on `origin/optimal-noisy`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator receives neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No milestone-2 closure claim.

## 0. Verdict

**PASS (no repairs needed).** The route-D note is materially accurate on its
core claims: constants, floor `H_D = H_floor/4`, exact quadratic boundary,
boundary-tight witness `t=3007/3008` at `(h,L)=(10^7,1000)`, just-above-floor
emptiness at `h=2,133,096`, and the certified subclass statement. The verifier
passes and its `--mutate` exits 1. No XREP-RM/M2 closure claim is supported or
made. The cost claim is an asymptotic argument consistent with the scope lock.

## 1. Checks performed

- Confirmed audit branch based on `origin/optimal-noisy`; copied the source
  note and verifier from commit `8b92cfe21` into this worktree.
- Read the target note and verifier; independently recomputed all constants and
  boundary values with a separate implementation (see audit verifier).
- Verified the route-A comparison target (threshold `13927`, floor `H_floor`)
  against the separate packet `f84601b2b` (`bal-pairmeter-aa-exact-boundary`),
  whose verifier passes: `t_star(10^7,1000)=13927`, `3008 = 13927/4.63`.
- Ran the source verifier:
  `python3 -I docs/research/verify_506_bal_pairmeter_routeD_exact_boundary.py`
  -> exit 0 (`[ok] A/B/C/D/L`).
- Ran `--mutate` -> exit 1 (`OK: mutation checks caught (A,B,C,D,L)`).
- Ran `python3 scripts/check-research-docs.py` -> passed.

## 2. Mathematical correctness

**Constants and floors.** `rho=3307/3136`, `R=59/56`, `c_B=1/52500`,
`ln8192=ln(8192)`, `p=2`, `L=1000`, `m=p*floor((L-1)/p)=998`.
`H_floor=18*ln8192*L/(m*c_B)`; `H_D=H_floor/4=9*L*ln8192/(2*m*c_B)`.
Numerically `H_D≈2,133,094.467`. `D_D(h)=c_B*h^4/(L*ln8192)-(9/2)*h^3/m`
vanishes exactly at `h=H_D`: `D_D(2,133,094) <= 0`, `D_D(2,133,096) > 0`.
Confirmed.

**Spatial condition.** On BAL-AC, `f_AA=t`, `delta_AA=2t`, and the universal
bound `V_AA <= t^2/(h*m)` makes `m*V_AA <= t^2/h <= 4*t^2` for `h>=1/4`,
so the route-D spatial condition is automatic. Confirmed algebraically.

**Exact boundary.** For `D_D>0`, the certificate is equivalent to
`D_D*t^2 - B_D*t - A_D >= 0` with
`A_D=(27/2)*rho^2*h^4/m`, `B_D=(R^2+1)*h^2`, giving unique positive root
`t_star_D=ceil((B_D+sqrt(B_D^2+4*A_D*D_D))/(2*D_D))`.
At `h=10^7`: `t_star_D=3008`; `t=3007` fails and `t=3008` passes both the
original inequality and the quadratic form. Confirmed.
At `h=2,133,096` (just above floor): `t_star_D=3,147,107 > w-1=1,066,547`,
so the BAL-AC range is empty. Confirmed.
At `h=4,266,190` (>= 2*H_D): `t_star_D <= h/2-1`, nonempty. Confirmed.

**Family identities.** For `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}` with
`w>=2, 1<=t<=w-1`, `h=2w`: length `h`, primitive circular, letter counts
`(w,w)`, pair counts `(t,t,w-t,w-t)` for `(AA,CC,AC,CA)`. Verified for
`(w,t)` in `{(2,1),(5,2),(100,37),(2500,13),(5000000,13927)}`. Confirmed.

**Comparison with route A.** Route A uses precision `t/(3h^2)` and recovers `h`
directly with floor `H_floor=4*H_D` and threshold `13927` at `(10^7,1000)`.
Route D uses precision `2t/(3h^2)` and recovers the winding count, cutting the
floor by 4 and the threshold by `13927/3008≈4.63`. Confirmed against the
route-A packet. The note states this is a sharper parameterization of the same
pair, not a closure of BAL; consistent.

**BAL witness status.** At the actual BAL witness `(h,L)=(5000,1000)`,
`h << H_D`, so the floor obstruction still applies; no change to
`c_RM`/open labels. Confirmed.

## 3. Scope and claims

- No closure claim for XREP-RM or M2: stated in status, body, and ledger.
  PASS.
- No other noise rates: only `epsilon=1/20`. PASS.
- No Lean/axiom/sorry/admit: none present. PASS.
- Single `AA` route-D channel only; combined channels stated as separate
  packet. PASS.
- Nonempty/nonempty boundary characterized only for displayed instantiations;
  note says so. PASS.

## 4. Cost

Per read: `O(m)=O(L)` positions, each `O(1)` table lookups/arithmetic; over
`n` reads `O(nL)` total, `O(1)` working memory beyond the current read. The
note labels this as an argument, not a measurement; consistent with neighboring
packet notes and the scope lock. No `h`, `B`, or graph structure stored.

## 5. Verifier

- `python3 -I docs/research/verify_506_bal_pairmeter_routeD_exact_boundary.py`
  -> exit 0.
- `... --mutate` -> exit 1.
- Coverage: blocks A (constants/floor), B (family identities), C (boundary
  arithmetic), D (quadratic equivalence), L (local links). Non-vacuous:
  below-root `t=3007` fails, root `3008` passes, just-above-floor empty.
- Non-blocking verifier notes: block L checks only a fixed list of references
  and does not check the prose-only reference to the route-A note; block D
  checks equivalence on sampled cases only (finite sampling, not a proof for
  all `h,t`, but the algebra is checked at the boundary and sampled points).

## 6. Non-blocking notes

- The note calls the route-A note "merged" (`bal-pairmeter-aa-exact-boundary-506.md`);
  that file is not an ancestor of `origin/optimal-noisy` (it lives on packet
  branch `f84601b2b`). The comparison values were verified against that packet
  directly. No mathematical claim is affected.
- No Lean proof is claimed or present.

## 7. Evidence

- Source verifier exit 0; `--mutate` exit 1.
- Audit verifier: `docs/research/verify_506_bal_pairmeter_routeD_exact_boundary_audit.py`.
- `python3 scripts/check-research-docs.py` -> passed.