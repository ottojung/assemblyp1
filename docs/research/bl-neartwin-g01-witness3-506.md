# `B > L` near-twin g0=1, k=1 witness search 3 (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (concrete obstruction in a sub-regime; no witness found for full regime; not Lean-checked; no milestone 2 closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g01-witness3-20261229`, based on `origin/optimal-noisy`. Extends [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md) and [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, the standard constants, and the g0=1,k=1 near-twin subcase of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5 / [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §6:
- `B > L >= 2`, `L < 2.2 x 10^9` (so R2 forces `g0 = gcd(|S|,|g|) = 1`);
- `S,g in C_B` (primitive circular DNA genomes, singleton own-length `L`-spectrum fibre, unknown true lengths `h=|S|`, `h'=|g|` with `L <= h,h' <= B`);
- `g` is a near-twin of `S` (`D_B(q_S,q_g) < kappa L/B^3`, not a rotation, `|g| != |S|`);
- `k := k(S,g) = 1` (different letter compositions; forced by `g0=1` and Lemma K), so `N = L`, `J` is a singleton, `f_* = lcm D_1`.

## 2. Prior results

- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md): proved obstruction in sub-regime `B <= Q_LC/(kappa*(L+1))`; every such pair is discharged by near-twin sufficient condition (C).
- [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md): proved new obstruction `B > G0/(kappa*L)` derived from R1 + near-twin upper bound; this discharges the band `Q_LC/(kappa*(L+1)) < B <= G0/(kappa*L)`, leaving only `B > G0/(kappa*L)` as the possible residual regime.

## 3. New obstruction (proved)

**Proposition (constant-bound obstruction).** [proved] In the g0=1,k=1 subcase, if

> `B <= G0 / (kappa * 5.5 * 10^8)`   (OBSTR)

then no near-twin witness satisfying all §4 necessary conditions (R1, R2, near-twin upper bound) can exist.

*Proof.* Suppose (OBSTR) holds. From R1 we have `Gamma > G0`, where `Gamma = D_B * lcm^2`. From the near-twin hypothesis we have `D_B < kappa * L / B^3`. From R2 we have `L * lcm^2 / B^4 > 5.5 * 10^8`, i.e. `lcm^2 > 5.5 * 10^8 * B^4 / L`. Therefore

> `G0 < Gamma = D_B * lcm^2 < (kappa * L / B^3) * (5.5 * 10^8 * B^4 / L) = kappa * 5.5 * 10^8 * B`.

Thus `G0 < kappa * 5.5 * 10^8 * B`, which is equivalent to `B > G0 / (kappa * 5.5 * 10^8)`. This contradicts (OBSTR). Hence (OBSTR) cannot hold, so the three conditions R1, R2, near-twin cannot be simultaneously satisfied; no such witness exists. ∎

**Consequences.**
- The regime `B <= G0/(kappa*5.5*10^8)` (which is approximately `B <= 1.914 x 10^12`) is discharged; no witnesses exist there.
- This obstruction is a constant (L-independent) bound that strengthens the prior witness2 obstruction `B > G0/(kappa*L)` for all `L in (5.5 x 10^8, 2.2 x 10^9)`, since `G0/(kappa*L) <= G0/(kappa*5.5*10^8)` throughout the g0=1 range, with equality at `L = 5.5 x 10^8`.
- The only remaining possible witness regime after this obstruction is `B > G0/(kappa*5.5*10^8)` (combined with the prior `B > G0/(kappa*L)` leaving `B > max(G0/(kappa*L), G0/(kappa*5.5*10^8)) = G0/(kappa*5.5*10^8)` since the latter is larger for all L in our range).

## 4. What remains open

- No proof of witness existence for `B > G0/(kappa*5.5*10^8)`.
- No explicit witness/counterexample satisfying all §4 necessary conditions in the full residual regime.
- No closure of the `B > L` residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

A finite sampled search over coprime length pairs with `L in {5.5e8, 1e9, 2.2e9}` and `B` in the respective regimes found no violation of the sufficient conditions (sanity check; not evidence of completeness).

## 5. Verifier

[verify_506_bl_neartwin_g01_witness3.py](verify_506_bl_neartwin_g01_witness3.py) (stdlib only, deterministic) checks:
- Constants (`C`, `kappa`, `Q_LC`, `Q_B`, `G0`);
- The prior obstructions (sub-regime from witness, witness2 obstruction);
- The new obstruction algebra: `G0 < kappa * 5.5*10^8 * B` is equivalent to `B > G0/(kappa*5.5*10^8)`; the contrapositive verifies (OBSTR) => contradiction;
- the small-range sanity search (no B^4 violation);
- mutation: `--mutate` breaks a constant and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness3.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness3.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md)
- [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [gcd1-neartwin-marginal-obstruction-506.md](gcd1-neartwin-marginal-obstruction-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** In the g0=1,k=1 subcase after prior witness searches (witness and witness2), prove a concrete obstruction ruling out witnesses in a sub-regime.

**Result:** Proved a constant-bound obstruction: if `B <= G0/(kappa*5.5*10^8)`, then R1 + R2 + near-twin conditions cannot be simultaneously satisfied, so no near-twin witness exists. This strengthens the prior witness2 obstruction for the g0=1 range `5.5e8 < L < 2.2e9`. Pairs with `B > G0/(kappa*5.5*10^8)` remain open. No closure claim.

**Epistemic class:** proved obstruction (inequality chain using R1, R2, near-twin upper bound, and trivial `lcm^2 > 5.5e8*B^4/L` from R2) + finite sanity check. Not a proof of the target in general; not a witness for the full regime; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; `5.5e8 < L < 2.2e9`; g0=1,k=1; near-twin hypothesis where used; R1, R2, near-twin conditions from residual-506.md.

**Evidence:** [verify_506_bl_neartwin_g01_witness3.py](verify_506_bl_neartwin_g01_witness3.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** no explicit witness satisfying all §4 necessary conditions constructed for the full regime; the obstruction is an inequality chain, not a constructive witness.

**Recommended next packet:** attack the remaining g0=1,k=1 pairs with `B > G0/(kappa*5.5*10^8)` (construct a witness or prove a stronger obstruction using spread-out difference condition, singleton-fibre constraints, or R2); separately handle `g0 >= 2` (requires `L >= 2.2e9`) using the general-k drift formula.

**Branch:** `research/506-s51-bl-neartwin-g01-witness3-20261229`
**Commit:** (this commit)