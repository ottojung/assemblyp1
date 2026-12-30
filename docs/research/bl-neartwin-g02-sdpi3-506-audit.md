# Independent audit: `B > L` near-twin g0=2 third SDPI/Hellinger note (A-count / Bhattacharyya) (506, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS on BC/data-processing direction and lower-bound packaging; FAIL on scaling identification, table/verifier reproducibility, and mutation; no uniform constant-factor D_B lower bound; no closure claim).** Session 51, 2026-12-30, branch `research/506-s51-bl-neartwin-g02-sdpi3-audit-20261230`, based on `origin/optimal-noisy`. Audited artifact: `docs/research/bl-neartwin-g02-sdpi3-506.md` and `docs/research/verify_506_bl_neartwin_g02_sdpi3.py` from branch `research/506-s51-bl-neartwin-g02-sdpi3-20261229` (commit `d35d69547`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope

Independent audit only. Checks the A-count conditional Bhattacharyya bound, the data-processing / BC_AC argument direction, the scaling claim (`L^2/B^4` vs `L/B^3`), and verifier/mutation behavior. No milestone-2 completion, no general lower bound, no near-twin decision.

## 2. Reproduced checks

Commands run in this worktree (branch above, imports resolved against `origin/optimal-noisy` `docs/research/verify_506_bl_neartwin_g02_sdpi.py`):

- `python3 -I /tmp/opencode/sdpi3_audit/verify_506_bl_neartwin_g02_sdpi3.py` -> `OK` (but see F4/F5).
- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi.py` -> `OK` (cited SDPI baseline; reproduces the table including TV columns).
- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3_audit.py` -> `AUDIT OK`.
- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3_audit.py --mutate` -> `MUTATION FAIL` (caught).

The original sdpi3 verifier's `--mutate` was not practically runnable: it computed `noisy_A_count_dist` at `L=1000,B=2010` (O(L^3) pure-Python binomial convolutions) and was manually terminated after >120s with no output (SIGTERM). See F5.

## 3. Findings

### F1 (PASS): BC data-processing direction / lower-bound packaging

The A-count map `T(y)=#{i : y_i = A}` is a deterministic coarsening of the full 4^L noisy output. Bhattacharyya coefficient is monotone under channels/coarsenings: `BC(TP,TQ) >= BC(P,Q)` (equivalently Hellinger squared distance `H^2=1-BC` satisfies DPI: `H^2(TP,TQ) <= H^2(P,Q)`). Therefore

`BC(q_S,q_g) <= BC_AC := BC(T q_S, T q_G)`,
`D_B(q_S,q_g) = -ln BC(q_S,q_g) >= -ln BC_AC =: D_AC`.

The note's direction is correct. The independent verifier also cross-checks that `noisy_A_count_dist` agrees with the direct pushforward of the full noisy law on small L (exact to floating precision).

### F2 (FAIL): scaling is misidentified (TV^2/2 lower bound conflated with D_AC)

The note states "D_AC ~ 6.1952 * L^2 / B^4 (asymptotically, from [bl-neartwin-g02-channel-506.md])" and uses this as the scaling of D_AC. This conflates two objects:

- `TV_ac^2/2 = TV(q_S^{(A)},q_g^{(A)})^2/2 >= (3.52L-29)^2/(2*prod^2) ~ 6.1952*L^2/B^4` (large-L asymptotic of the Hoeffding/TV lower bound from the channel note). This is a lower bound on D_AC.
- `D_AC = D_B(q_S^{(A)},q_g^{(A)}) = -ln BC_AC`, the actual A-count Bhattacharyya distance. It satisfies `D_AC >= TV_ac^2/2` but is not asymptotically equal to that lower bound.

Exact small/medium-L computation (audit verifier) shows D_AC strictly above TV_ac^2/2, with ratio D_AC/(TV_ac^2/2) growing in the tested range (e.g. L=5: 1.42 at B=40 up to 13.87 at B=10240). Moreover `D_AC * B^4 / L^2` is not stabilizing at the 6.1952 constant (L=3 stabilizes near ~44.2; L=4,5 grow through 91,214 in the tested range), so the note's asymptotic equality for D_AC is not supported.

Repair R1: restate as "D_AC >= TV_ac^2/2 and, for large L, TV_ac^2/2 >= (3.52L-29)^2/(2*prod^2) ~ 6.1952*L^2/B^4 (lower bound on D_AC, not D_AC itself)".

### F3 (PASS on qualitative obstruction, with rate caveat): A-count ratio to clean D_B vanishes

Although the exact decay rate of D_AC is not the TV^2/2 rate, the actual obstruction needed by the note holds numerically for fixed L: `D_AC / D_B(p_S,p_g)` decreases monotonically over tested B and is < 0.10 at B=5120 for L=3,4,5, while `D_B(p_S,p_g) ~ 4L/B^3`. Equivalently `D_AC * B^3 / L -> 0` in the tested range (L=3: 5.68 down to 0.026; L=4: 7.44 down to 0.036; L=5: 9.67 down to 0.105 for B up to 10240). Thus the A-count lower bound cannot provide a uniform constant-factor lower bound on D_B(q) relative to clean D_B in this family; the qualitative obstruction stands. The note should not claim the specific L^2/B^4 rate for D_AC itself without proof.

Repair R2: separate (a) proved lower bound D_AC >= TV_ac^2/2 (and its large-L asymptotic) from (b) observed vanishing of D_AC/D_B(clean) for fixed L.

### F4 (FAIL): table / verifier mismatch

The note's table reports `TV_clean` and `TV_noisy` values identical to the sdpi baseline, but `verify_506_bl_neartwin_g02_sdpi3.py` prints those columns as `0.000000e+00` (hardcoded). The verifier therefore does not reproduce the table it cites. The TV values themselves are correct (confirmed by `verify_506_bl_neartwin_g02_sdpi.py` and the audit verifier).

Repair R3: either compute/print TV columns in the verifier or remove them from the claimed verifier output.

### F5 (FAIL): mutation is broken / misdescribed

Two problems:

- The note says "Mutation (`--mutate`) asserts the false claim `D_B/TV^2 ~ 1` (or equivalently that the A-count route gives a uniform lower bound) and is caught." The code instead computes D_AC at `L=1000,B=2010` and asserts `db_ac < 1e-6` with comment "mutation should have been caught". This does not encode `D_B/TV^2 ~ 1`; it is also logically inconsistent (real D_AC is ~3.8e-7, so `db_ac < 1e-6` is true and the test would report "mutation should have been caught" rather than catching the intended mutation).
- The mutation is computationally infeasible as written: `noisy_A_count_dist` at L=1000 performs O(L^3) pure-Python binomial convolutions; the run was manually terminated after >120s with no output.

Repair R4: replace with a fast mutation that flips the BC DPI direction (`BC(q) >= BC_AC`) or asserts `D_AC >= D_B(q)`; run in milliseconds.

### F6 (PASS): scope lock

The note makes no closure/near-twin/general-lower-bound claim and keeps the M2 scope lock. This audit adds no such claim.

## 4. Verdict

| Check | Verdict |
|---|---|
| BC data-processing direction (BC(q)<=BC_AC, D_B(q)>=D_AC) | PASS |
| A-count pmf cross-check against direct noisy pushforward | PASS |
| Scaling claim D_AC ~ 6.1952*L^2/B^4 | FAIL (lower bound conflated with D_AC) |
| Qualitative obstruction D_AC/D_B(clean) vanishes (fixed L, tested) | PASS (rate caveat) |
| Verifier reproduces claimed table (TV columns) | FAIL |
| Mutation runnable and catches intended false claim | FAIL |
| Scope lock / no closure claim | PASS |

## 5. Evidence

- Audited source: `research/506-s51-bl-neartwin-g02-sdpi3-20261229` commit `d35d69547` (`docs/research/bl-neartwin-g02-sdpi3-506.md`, `docs/research/verify_506_bl_neartwin_g02_sdpi3.py`).
- Independent verifier: [verify_506_bl_neartwin_g02_sdpi3_audit.py](verify_506_bl_neartwin_g02_sdpi3_audit.py) (`AUDIT OK`, `--mutate` -> `MUTATION FAIL`).
- Baseline: [verify_506_bl_neartwin_g02_sdpi.py](verify_506_bl_neartwin_g02_sdpi.py) (`OK`).

## 6. Recommended next packet

If this note is retained, apply R1-R4: restate D_AC scaling as a TV-lower-bound (not equality), report the observed D_AC/D_B(clean) decay separately, print TV columns in the verifier, and replace the mutation with a fast DPI-direction flip. Do not upgrade the note to a near-twin/refutation/closure claim.
