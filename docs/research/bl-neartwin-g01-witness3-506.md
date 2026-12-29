# `B > L` near-twin g0=1, k=1 witness search 3 (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (constant-bound obstruction retracted after independent audit; no new obstruction, no witness found; not Lean-checked; no milestone 2 closure claim).** Session 51, 2026-12-29, originally branch `research/506-s51-bl-neartwin-g01-witness3-20261229` @ `d278f3667647428ad7fc9caca4bedd2d578f5619`; corrected on the audit branch `research/506-s51-bl-neartwin-g01-witness3-audit-20261229` (see [bl-neartwin-g01-witness3-506-audit.md](bl-neartwin-g01-witness3-506-audit.md)). Extends [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md) and [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, the standard constants, and the g0=1,k=1 near-twin subcase of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5 / [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §6:
- `B > L >= 2`, `L < 2.2 x 10^9` (so R2 forces `g0 = gcd(|S|,|g|) = 1`; R2 also forces `L > 5.5 x 10^8`);
- `S,g in C_B` (primitive circular DNA genomes, singleton own-length `L`-spectrum fibre, unknown true lengths `h=|S|`, `h'=|g|` with `L <= h,h' <= B`);
- `g` is a near-twin of `S` (`D_B(q_S,q_g) < kappa L/B^3`, not a rotation, `|g| != |S|`);
- `k := k(S,g) = 1` (different letter compositions; forced by `g0=1` and Lemma K), so `N = L`, `J` is a singleton, `f_* = lcm D_1`.

## 2. Prior results

- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md): proved obstruction in sub-regime `B <= Q_LC/(kappa*(L+1))`; every such pair is discharged by near-twin sufficient condition (C).
- [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md): proved new obstruction `B > G0/(kappa*L)` derived from R1 + near-twin upper bound; this discharges the band `Q_LC/(kappa*(L+1)) < B <= G0/(kappa*L)`, leaving only `B > G0/(kappa*L)` as the possible residual regime.

## 3. Correction: no constant-bound obstruction (retraction of the original §3)

The original version of this note claimed a proposition (OBSTR):
if `B <= G0/(kappa*5.5*10^8)` then R1, R2 and the near-twin upper bound
cannot be simultaneously satisfied, so no witness exists in that band.
That proposition is **false** and its proof used a reversed inequality.

The original argument combined
`D_B < kappa L/B^3` (near-twin), `lcm^2 > 5.5*10^8*B^4/L` (R2),
claiming
`Gamma = D_B * lcm^2 < (kappa*L/B^3) * (5.5*10^8*B^4/L)`.
This is invalid: R2 gives a **lower** bound on `lcm^2`, while upper-bounding
the product `D_B * lcm^2` requires an **upper** bound on `lcm^2`.
Using the correct trivial upper bound `lcm^2 <= B^4` gives only

> `Gamma = D_B * lcm^2 < (kappa*L/B^3) * B^4 = kappa*L*B`,

so R1 (`Gamma > G0`) yields only `B > G0/(kappa*L)`, which is exactly the
prior [witness2 obstruction](bl-neartwin-g01-witness2-506-audit.md), not a
constant-bound strengthening.

Moreover, the three conditions R1, R2 and the near-twin upper bound are
**not** incompatible in the originally claimed band. Explicit arithmetic
parameters (not a genomic or read-law witness) are:

- `L = 10^9`, `B = 1.5*10^12` (so `L < 2.2*10^9` and `B <= G0/(kappa*5.5*10^8) ~ 1.914*10^12`);
- `h = B`, `h' = B-1`, so `g0 = gcd(h,h') = 1` and `lcm = B(B-1)`;
- `D_B = 7.9746698212*10^-37`, which lies between
  `G0/lcm^2 ~ 6.578*10^-37` and `kappa*L/B^3 ~ 9.372*10^-37`.

Then `L*lcm^2/B^4 ~ 10^9 > 5.5*10^8` (R2),
`Gamma = D_B*lcm^2 ~ 4.037*10^12 > G0 = 3.33*10^12` (R1), and
`D_B < kappa*L/B^3` (near-twin). This refutes the claimed implication;
it does not claim a genuine DNA witness satisfying all of §4 of
[bl-neartwin-residual-506.md](bl-neartwin-residual-506.md), including (R3-spread)
and the singleton-fibre constraints. The repaired verifier checks this
countermodel directly.

**Corrected consequence.** There is no new constant-bound reduction from
this packet. The only possible `g0=1,k=1` residual regime after the prior
notes remains

> `B > G0/(kappa*L)`, `5.5*10^8 < L < 2.2*10^9`,

as already recorded in [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md).

## 4. What remains open

- No proof of witness existence for the remaining `g0=1,k=1` regime `B > G0/(kappa*L)`.
- No explicit witness/counterexample satisfying all §4 necessary conditions of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) in that regime (or any `B>L` residual regime).
- No closure of the `B > L` residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

The verifier's sanity search only samples tiny coprime binary length pairs (`h,h' <= 9`) and finds no B^4 sufficient-condition violation; this is a bounded sanity check only, astronomically below the residual regime, and is not evidence of completeness.

## 5. Verifier

[verify_506_bl_neartwin_g01_witness3.py](verify_506_bl_neartwin_g01_witness3.py) (stdlib only, deterministic) checks:
- Constants (`C`, `kappa`, `Q_LC`, `Q_B`, `G0`);
- The g0=1 forcing for `L < 2.2*10^9` and the `k=1` instantiation `N=L`;
- The prior witness sub-regime obstruction arithmetic and the prior witness2 obstruction `B > G0/(kappa*L)` on sampled cases;
- The corrected chain from R1 + near-twin + `lcm^2 <= B^4` (and the arithmetic countermodel showing R1+R2+near-twin are compatible inside the retracted band `B <= G0/(kappa*5.5*10^8)`);
- The trivial bounds `lcm^2 <= B^4`, `Drift_T(L) <= L`, and the Cauchy-Schwarz drift bound `beta_T(f) <= Drift_T(L)` on sampled finite words/contrasts;
- The B^4/two-point sufficient-condition algebra and `Q_LC/kappa` threshold;
- The small-range B^4 sanity search (no violation);
- Mutation: `--mutate` breaks a constant and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness3.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness3.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md)
- [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md)
- [bl-neartwin-g01-witness3-506-audit.md](bl-neartwin-g01-witness3-506-audit.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [gcd1-neartwin-marginal-obstruction-506.md](gcd1-neartwin-marginal-obstruction-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** In the g0=1,k=1 subcase after prior witness searches (witness and witness2), prove a concrete obstruction ruling out witnesses in a sub-regime.

**Result:** The originally claimed constant-bound obstruction `B <= G0/(kappa*5.5*10^8)` is false (reversed inequality using the R2 lower bound on `lcm^2`); an explicit arithmetic parameter triple in that band satisfies R1, R2 and the near-twin upper bound. Correcting the argument recovers only the prior witness2 bound `B > G0/(kappa*L)`. No new obstruction. The remaining `g0=1,k=1` residual regime is unchanged; no closure claim.

**Epistemic class:** corrected note = refutation by elementary inequality direction and explicit finite arithmetic countermodel + bounded sanity check. Not a proof of the target; not a witness; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; `5.5e8 < L < 2.2e9`; g0=1,k=1; near-twin hypothesis where used; R1, R2, near-twin conditions from [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md). Original saved target branch was audited FAIL; corrected on audit branch.

**Evidence:** [verify_506_bl_neartwin_g01_witness3.py](verify_506_bl_neartwin_g01_witness3.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes; audit countermodel in §3.

**Failed approaches:** the original R2-lower-bound argument cannot upper-bound `Gamma`; no explicit witness satisfying all §4 necessary conditions was constructed; no constant bound follows from the three stated necessary conditions.

**Recommended next packet:** attack the remaining g0=1,k=1 pairs with `B > G0/(kappa*L)` (construct a witness or prove a stronger obstruction using (R3-spread), the spread-out difference condition, or singleton-fibre constraints); separately handle `g0 >= 2` (requires `L >= 2.2e9`) using the general-k drift formula.

**Branch:** `research/506-s51-bl-neartwin-g01-witness3-audit-20261229` (repair on audit branch; original target `research/506-s51-bl-neartwin-g01-witness3-20261229` @ `d278f366`)
**Commit:** (this commit)
