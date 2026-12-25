# Independent audit of the d1=1 near-twin boundary witness note (#506)

Status: **independent audit research note; verdict PASS per item; no repairs applied; not Lean-checked.** Session 51, 2026-12-25, branch `research/506-s51-d1boundaryaudit-20261225`, based on `origin/research/506-s51-d1boundary-20261225` at `1b046fa0` merged with `origin/optimal-noisy` (`faa843a0`, ancestor). Audit target: [d1-boundary-506.md](d1-boundary-506.md) and [verify_506_d1_boundary.py](verify_506_d1_boundary.py). Exactly `epsilon = 1/20` symmetric substitution; scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No milestone 2 closure claim.

## 0. Verdicts

| Item | Claim re-checked | Verdict |
|---|---|---|
| 1 | witness/obstruction statement correct and scoped | **PASS** |
| 2 | rerun verifier + `--mutate` | **PASS** |
| 3 | arithmetic (v5, kappa, D vector, chi-square bound, sufficient condition, table) | **PASS** |
| 4 | no closure/milestone-2 claim | **PASS** |

No repairs were needed (R-D1B-0). The target verifier passes as written.

## 1. Setting and what was audited

The note gives one explicit `d1 = 1`, `g0 = 1` cross-length near-twin boundary witness for the `B > L` residual: `S_h = A^{h-1} C`, `G_h = A^{h-2} C`, `B = h`, `g0 = gcd(h,h-1) = 1`, with `k(S_h,G_h) = 1`. It proves (Proposition W) membership in `C_506(L)`, the exact `D = p_{S_h}-p_{G_h}` vector, a chi-square upper bound, a large-`h` sufficient near-twin condition, a small-`h` non-near-twin table, and the obstruction that the pair is menu-resolved by Corollary F' of [near-twin-residual-506.md](near-twin-residual-506.md), not an unresolved residual witness. Re-audited: the algebra of (1)-(3), the exact table of (4), the large-`h` sufficient condition, the membership/`d1=1` argument, and the imported Corollary F' applicability. Not re-audited: the imported Theorem R/Corollary F' proofs themselves (separate audited notes).

## 2. Item 1 - witness/obstruction statement correct and scoped

**PASS.** Checks performed:

- **Membership / d1=1.** For `h-1 >= L` (the note uses `h >= L+2`), `S_h` and `G_h` each contain exactly one `C`. Summing `C`-incidences over the `h` (resp. `h-1`) cyclic `L`-windows gives `L * (#C) = L`, so `#C = 1`; hence both are primitive and have singleton own-length `L`-spectrum fibres (the same counting argument applies to `G_h` with `h` replaced by `h-1`). The level-1 laws are `(h-1)/h` vs `(h-2)/(h-1)`, which differ for all `h`, so `k = 1`. `g0 = gcd(h,h-1) = 1`. The verifier's brute-force check [A] confirms the singleton fibre on the stated small grid (`m = 2..5`, `L = 2..4`, including the `m-1` cases) with no non-rotation in any fibre.
- **Exact difference.** For `h-1 >= L+1`, `D(A^L) = L/(h(h-1))` and `D(A^j C A^{L-1-j}) = -1/(h(h-1))` for `j = 0,...,L-1`, zero elsewhere; `lcm(h,h-1) D` has support `L+1` with entries `(+L, -1, ..., -1)`. Verified in exact `Fraction` arithmetic in [B] (grid `L = 2..5`, `h = L+2..L+7`) and by direct computation above.
- **Distance upper bound.** `v5 = chi^2(K(.|C)||K(.|A)) = (14/15)^2(20/19 + 60) = 227360/4275 = 53.1842...`; `q_{G_h}(y) >= ((h-1-L)/(h-1)) K^{⊗L} e_{A^L}(y)`; Cauchy-Schwarz gives `chi^2(q_{S_h}||q_{G_h}) <= L^2 v5/(h^2 (h-1)(h-1-L))`, and `D_B <= chi^2/2` holds on every tested instance (including `L = 2,3,5` up to `h = 100`; see Section 3). The sufficient condition `h >= 2L+4` and `h > L v5/kappa` implies `L^2 v5/(2 h^2 (h-1)(h-1-L)) < kappa L/h^3`; checked exactly in [D] for `L = 2,3,4,10`.
- **Obstruction.** The pair is a one-`C` pair with lengths `h >= L+2` and `h-1 >= L+1`, so Corollary F' of [near-twin-residual-506.md](near-twin-residual-506.md) applies: its separating marginal has exponent `e >= 0.205 L/lcm^2`, and under the promise `n_2 e >= 0.1 C c_B t - 1 >> 2.08 t`, so it is menu-resolved, not an unresolved residual witness. This is consistent with Theorem R (necessary condition `g0 = 1`, `k = 1` for `L < 2.2 x 10^9`) but does not claim residual membership. The note explicitly states no closure claim and no classification of all `d1 = 1` near-twins.

## 3. Item 2 - rerun verifier + `--mutate`

**PASS.** Run from the repository root:

```
python3 -I docs/research/verify_506_d1_boundary.py          -> OK (A=10 membership cases, B D-vector grid, C chi2 bound, D boundary, E gcd/level)
python3 -I docs/research/verify_506_d1_boundary.py --mutate -> MUTATION FAIL, exit 1
```

All five built-in mutations (wrong `D` magnitude, dropped `v5`, reversed boundary direction, inflated `kappa`, missing `L` in the sufficient-condition target) are detected. `python3 scripts/check-research-docs.py` passes.

## 4. Item 3 - arithmetic checked

**PASS.** Independent checks performed:

- `V5 = 227360/4275 = 53.1842...`; `KAPPA = 18.08 / 5.716 x 10^9 = 3.1630... x 10^-9`, within the verifier's bracket `3.162 x 10^-9 < KAPPA < 3.164 x 10^-9`.
- `D_B <= chi^2/2` holds on all tested instances (`L = 2,3,5`; `h` up to 100), and the chi-square upper bound `chi^2/2 <= L^2 v5/(2 h^2 (h-1)(h-1-L))` holds with slack on the checked grid (`L = 2,3`; `h = L+3..L+14`).
- The concrete table (L=2: h=5,10,100; L=3: h=10,100) reproduces exactly: e.g. `L=2,h=5`: `D_B = 4.3564 x 10^-3`, `D_B lcm^2 = 1.7426`, threshold `5.0609 x 10^-11`. All five rows are far above their thresholds.
- Sufficient-condition algebra: for `L = 2,3,4,10`, `h = ceil(L v5/kappa)+2` gives `h >= 2L+4`, `h > L v5/kappa`, `h^2 <= 2(h-1)(h-1-L)`, and the resulting bound is below `kappa L/h^3`.
- `g0 = gcd(h,h-1) = 1` and the level-1 difference `(h-1)/h != (h-2)/(h-1)` for `h = 3..49`.

## 5. Item 4 - no closure/milestone-2 claim

**PASS.** The note's status line says "small exact research note ... not Lean-checked; no milestone 2 closure claim"; Section 3 says "No closure claim"; the ledger records "Not Lean-checked" and "no milestone 2 closure claim". No leaf label is changed and no general lower bound is claimed. The obstruction statement is scoped to the one-`C` family and does not assert emptiness of the `B > L` residual.

## 6. Ledger

**Question.** What is an explicit `d1 = 1`, `g0 = 1` witness at the near-twin boundary (E.2) for `B > L`, and is it an unresolved residual pair?

**Result.** The consecutive-length one-`C` pair `S_h = A^{h-1} C`, `G_h = A^{h-2} C` has `g0 = 1`, `k = 1`, exact difference `(+L, -1, ..., -1)/(h(h-1))`, and satisfies `D_B <= L^2 v5/(2 h^2 (h-1)(h-1-L))`; it is not a near-twin at small `h` and is a near-twin for all `h >= 2L+4` with `h > L v5/kappa` (e.g. `h > 3.363 x 10^10` at `L = 2`), explicitly crossing the distance threshold. It is nevertheless menu-resolved by Corollary F' of [near-twin-residual-506.md](near-twin-residual-506.md), so it is not an unresolved residual witness.

**Epistemic class.** Proved by algebra (Proposition W(1)-(3),(5)); exact rational read-law evaluations for the finite table in (4); imported Corollary F' for (5). Finite checks in [verify_506_d1_boundary.py](verify_506_d1_boundary.py) (`OK`; `--mutate` fails). Not Lean-checked.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; `B > L >= 2`; near-twin threshold `kappa = 18.08/(C c_B)` with `C = 3 x 10^14`, `C c_B = 5.716 x 10^9`; scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No milestone 2 closure claim.

**Evidence.** The proof in Section 2 of the target note; finite verifier [verify_506_d1_boundary.py](verify_506_d1_boundary.py); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Using the one-`C` consecutive pair as an unresolved `B > L` residual witness fails because Corollary F' resolves every one-`C` pair via its separating marginal; `g0 = 1`, `k = 1` is necessary (Theorem R) but not sufficient.

**Recommended next packet.** Search for a `d1 = 1` family with `g0 = 1` whose separating marginal is not certified (or prove a structural theorem excluding all such families), to decide whether the `B > L` residual can be witnessed at `k = 1`.

**Branch and commit.** `research/506-s51-d1boundaryaudit-20261225` at `a650877f139478da9b18f87045f69a016082f707`.

Overall for merge into `optimal-noisy`: **PASS**