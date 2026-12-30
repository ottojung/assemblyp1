# Repair audit: `B > L` near-twin g0=2 third SDPI/Hellinger note (A-count / Bhattacharyya) (506, exactly `epsilon = 1/20`)

Status: **repair audit note (PASS after R1-R4 repairs; no uniform constant-factor D_B lower bound; no closure claim).** Session 51, 2026-12-30, branch `research/506-s51-bl-neartwin-g02-sdpi3-repair-20261230`, based on `origin/optimal-noisy`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope

Repair/audit pass over the unmerged sdpi3 note/verifier from commit `d35d69547` (`research/506-s51-bl-neartwin-g02-sdpi3-20261229`):

- `docs/research/bl-neartwin-g02-sdpi3-506.md`
- `docs/research/verify_506_bl_neartwin_g02_sdpi3.py`

This pass applies the independent audit findings R1-R4 (audit2 worktree `blneartwin_g02_sdpi3_audit2_506`, note `docs/research/bl-neartwin-g02-sdpi3-506-audit.md`). No milestone-2 completion, no general lower bound, no closure claim.

## 2. R1-R4 findings and repairs

### R1 (FAIL in original): scaling identification conflated TV^2/2 lower bound with D_AC

**Finding:** the original note stated `D_AC ~ 6.1952 * L^2 / B^4` as an asymptotic for `D_AC` itself. The `6.1952*L^2/B^4` expression is the large-L asymptotic of the TV_Acount lower bound `TV_ac^2/2 >= (3.52L-29)^2/(2*prod^2)` (channel note), which is a lower bound on `D_AC`, not `D_AC` itself. Audit computation showed `D_AC` strictly above `TV_ac^2/2`, with ratio `D_AC/(TV_ac^2/2)` growing in the tested range.

**Repair:** Section 3 now separates (a) the proved lower bound `D_AC >= TV_ac^2/2` and the large-L TV asymptotic as a lower bound on `D_AC`, from (b) the observed vanishing of `D_AC/D_B(clean)` for fixed `L`. The note no longer claims `D_AC ~ 6.1952*L^2/B^4` as equality for `D_AC`; it explicitly states this is not an asymptotic equality for `D_AC`.

### R2 (FAIL in original): need to separate proved lower bound from observed decay

**Finding:** the original note mixed the proved TV lower-bound packaging with an unsupported exact scaling claim for `D_AC`.

**Repair:** Section 3a states the proved lower bound; Section 3b states the observed fixed-`L` vanishing of `D_AC/D_B(clean)` (tested range, verifier-checked up to `B=5120` for `L=3,4,5`) and gives the TV-only sufficient obstruction argument separately. Section 4 marks direction as proved and scaling obstruction as proved lower bound + exact tested-range computation.

### R3 (FAIL in original): table/verifier TV-column mismatch

**Finding:** the original note table included `TV clean`/`TV noisy` values, but the verifier printed `0.000000e+00` for those columns.

**Repair:** the verifier now computes and prints `TV_clean` and `TV_noisy` (using the same exact clean/4^L noisy distributions already constructed) and checks them against the table values. The reproduced table matches the note.

### R4 (FAIL in original): broken/slow mutation

**Finding:** the original mutation computed `noisy_A_count_dist` at `L=1000,B=2010` (O(L^3) pure-Python work, impractically slow) and asserted `db_ac < 1e-6` with a confusing message; it did not encode the intended false claim and was not runnable in practice.

**Repair:** mutation is now fast (small `L,B` cases, milliseconds) and meaningful: it asserts the false reversed DPI claim `BC(q_S,q_g) >= BC_AC` (wrong direction; correct is `BC(q_S,q_g) <= BC_AC`). The normal run passes; `--mutate` prints `MUTATION FAIL` and exits 1.

## 3. Preserved correct content

The repair preserves the original correct content:

- BC data-processing direction: `BC(q_S,q_g) <= BC_AC`, hence `D_B(q_S,q_g) >= D_AC`.
- A-count pmf construction via `noisy_A_count_dist` (`Bin(r,57/60)+Bin(L-r,1/60)` convolution), now also cross-checked against direct noisy pushforward.
- Qualitative obstruction: A-count coarse-graining loses G/T pattern and per-coordinate A/C identities; the route cannot certify a uniform constant-factor lower bound for this family.
- Ordering `D_B_Acount <= D_B_noisy <= D_B_clean` on checked cases.
- Scope lock (`epsilon=1/20`, M2 only), no closure/near-twin/general-lower-bound claim.

## 4. Post-repair verification

Commands run:

- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3.py` -> `OK` (table reproduced, TV columns present).
- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3.py --mutate` -> `MUTATION FAIL`, exit 1 (fast).
- `python3 scripts/check-research-docs.py` -> `OK`.

## 5. Verdict

| Check | Verdict |
|---|---|
| R1 scaling identification repaired (no D_AC equality claim) | PASS |
| R2 proved lower bound separated from observed decay | PASS |
| R3 table/verifier TV columns reproduced | PASS |
| R4 mutation fast and meaningful | PASS |
| BC data-processing direction preserved | PASS |
| Qualitative obstruction preserved (no closure claim) | PASS |
| Scope lock / no closure claim | PASS |

**Overall verdict: PASS after repairs.**

## 6. Evidence

- Repaired note: [bl-neartwin-g02-sdpi3-506.md](bl-neartwin-g02-sdpi3-506.md)
- Repaired verifier: [verify_506_bl_neartwin_g02_sdpi3.py](verify_506_bl_neartwin_g02_sdpi3.py)
- Source draft: commit `d35d69547` (`research/506-s51-bl-neartwin-g02-sdpi3-20261229`)
- Audit findings source: `blneartwin_g02_sdpi3_audit2_506/docs/research/bl-neartwin-g02-sdpi3-506-audit.md`

## 7. Remaining limitations (not repaired into claims)

- No signal-specific lower bound on `D_B(q_S,q_g)` for the g0=2 family.
- No proof that no such bound exists.
- No near-twin refutation/certificate for this family above the crossing.
- No milestone-2 closure, no general lower bound.
