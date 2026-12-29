# `B > L` near-twin g0=1 witness search follow-up (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (concrete obstruction in a sub-regime; no witness found; not Lean-checked; no milestone 2 closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g01-witness2-20261229`, based on `origin/optimal-noisy`. It attacks the open target in the `g0=1, k=1, L < 2.2e9` single-letter-contrast subcase of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5 / [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §6, building on [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda)Pi`, `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`.

Subcase (as in [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §1):
- `B > L >= 2`, `L < 2.2 x 10^9` (so R2 forces `g0 = gcd(|S|,|g|) = 1`);
- `S,g in C_B` (primitive circular DNA genomes, singleton own-length `L`-spectrum fibre, unknown true lengths `h=|S|`, `h'=|g|` with `L <= h,h' <= B`);
- `g` is a near-twin of `S` (`D_B(q_S,q_g) < kappa L/B^3`, not a rotation, `|g| != |S|`);
- `k := k(S,g) = 1` (different letter compositions; forced by `g0=1` and Lemma K), so `N = L`, `J` is a singleton, `f_* = lcm D_1`.

## 2. Imported facts used

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (audited): R1 `Gamma > G0`; R2 `L*lcm^2/B^4 > 5.5 x 10^8` (so `g0=1` for `L < 2.2e9`); R3-spread `beta(f_*) > 2.09 x 10^7`; spread-out difference condition.
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) (audited): single-letter reduction `f_* = lcm D_1`, Cauchy-Schwarz drift bound `beta_T(f_*) <= Drift_T(L)`, sufficient conditions (a)-(c) of §5 there.
- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md) (audited): obstruction in sub-regime `B <= Q_LC/(kappa*(L+1))`.
- [gcd1-neartwin-marginal-obstruction-506.md](gcd1-neartwin-marginal-obstruction-506.md) (audited): 1-marginal floor `D_B >= (98/225)/lcm^2`.
- Trivial bound `lcm(|S|,|g|) <= |S| |g| <= B^2` (since `|S|,|g| <= B` and `g0=1`), hence `lcm^2 <= B^4`.
- Near-twin upper bound `D_B(q_S,q_g) < kappa L/B^3`.

## 3. New obstruction (proved): residual pairs require `B > G0/(kappa L)`

**Proposition (R1/trivial-lcm obstruction).** [proved] Let `(S,g)` be in the g0=1,k=1 subcase of §1 and assume it is a residual pair, so in particular R1 holds: `Gamma(S,g) = D_B(q_S,q_g) * lcm(|S|,|g|)^2 > G0`. Then

> `B > G0 / (kappa * L)`.   (NEW)

*Proof.* Since `g` is a near-twin, `D_B(q_S,q_g) < kappa L / B^3`. Since `g0 = 1`, `lcm = |S| |g| <= B^2` (because `|S|, |g| <= B`), so `lcm^2 <= B^4`. Therefore

`Gamma = D_B * lcm^2 < (kappa L / B^3) * B^4 = kappa L B`.

R1 gives `G0 < Gamma < kappa L B`, hence `B > G0/(kappa L)`. ∎

**Consequences.**
- The band `Q_LC/(kappa*(L+1)) < B <= G0/(kappa*L)` is now discharged: no residual pair can lie there. Combined with [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md) (which discharged `B <= Q_LC/(kappa*(L+1))`), the only remaining possible residual regime is

> `B > G0/(kappa*L)` (with `B > L`, `5.5 x 10^8 < L < 2.2 x 10^9`).

- The new bound dominates the prior one: `G0/(kappa*L) > Q_LC/(kappa*(L+1))` for every `L > 0` (since `G0*(L+1) > Q_LC*L`, i.e. `0.0111*(L+1) > 4.2e-4*L`, which holds as `0.01068*L > -0.0111`).
- The new bound also exceeds `L` throughout the g0=1 range: `G0/(kappa*L) > L` because `G0 > kappa*L^2` (e.g. at `L = 2.2 x 10^9`, `kappa*L^2 ~ 1.53 x 10^10 < G0 = 3.33 x 10^12`), so the surviving regime is nonempty above `L`.
- Numerically, `G0/(kappa*L)` ranges from roughly `4.8 x 10^11` (at `L ~ 2.2 x 10^9`) to `1.9 x 10^12` (at `L ~ 5.5 x 10^8`).

**What this does not discharge.**
- Pairs with `B > G0/(kappa*L)` remain possible witnesses. The R1-based bound is necessary but not sufficient; it does not prove the spread condition (R3) or construct a witness.
- No proof that `R_{B>L}` is empty, no closure of milestone 2, no general lower bound.

## 4. What remains open

- No proof of `(1 + beta_{lcm D_1}) * Gamma <= Q_LC * L` for g0=1,k=1 pairs with `B > G0/(kappa*L)`.
- No explicit witness/counterexample satisfying all §4 necessary conditions of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (in any `B`-regime).
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

## 5. Verifier

[verify_506_bl_neartwin_g01_witness2.py](verify_506_bl_neartwin_g01_witness2.py) (stdlib only, deterministic) checks:
- constants (`C`, `kappa`, `Q_LC`, `Q_B`, `G0`);
- the g0=1,k=1 instantiation (`N=L`);
- trivial bounds `lcm^2 <= B^4` and `Drift_T(L) <= L` / `Dmax <= L` on sampled words;
- the Cauchy-Schwarz drift bound `beta_T(f) <= Drift_T(L)` on random finite words/contrasts;
- the B^4/two-point sufficient-condition algebra;
- the new obstruction chain `Gamma < kappa*L*B` (from near-twin + `lcm^2 <= B^4`) and hence `B > G0/(kappa*L)`, on finite samples;
- ordering `G0/(kappa*L) > Q_LC/(kappa*(L+1))` and `G0/(kappa*L) > L` in the g0=1 range;
- the prior sub-regime obstruction chain (reprise);
- the `g0=1 => k=1` obstruction arithmetic (`sqrt(L/5.5e8) < 2` for `L < 2.2e9`);
- the small-range sanity search (no B^4 violation);
- mutation: `--mutate` breaks `G0` and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness2.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness2.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md)
- [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [gcd1-neartwin-marginal-obstruction-506.md](gcd1-neartwin-marginal-obstruction-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** In the `g0=1, k=1, L < 2.2e9` single-letter-contrast subcase, construct an explicit witness satisfying all bl-neartwin-residual §4 necessary conditions, or prove a concrete obstruction ruling out such a witness in a sub-regime.

**Result:** No witness constructed. Proved a concrete obstruction: any residual pair must satisfy `B > G0/(kappa*L)` (from R1 `Gamma > G0`, near-twin-ness `D_B < kappa*L/B^3`, and the trivial `lcm^2 <= B^4` for `g0=1`). This discharges the band `Q_LC/(kappa*(L+1)) < B <= G0/(kappa*L)` (combined with the prior witness, which discharged `B <= Q_LC/(kappa*(L+1))`). The surviving possible regime is `B > G0/(kappa*L)`.

**Epistemic class:** proved obstruction (inequality chain using imported audited bounds R1, near-twin upper bound, and trivial `lcm^2 <= B^4`) + finite sanity check. Not a proof of the target in general; not a witness; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; `5.5e8 < L < 2.2e9`; g0=1,k=1; near-twin hypothesis where used; imported audited lemmas cited in §2.

**Evidence:** [verify_506_bl_neartwin_g01_witness2.py](verify_506_bl_neartwin_g01_witness2.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` (to be run).

**Failed approaches:** no explicit witness/counterexample satisfying all §4 necessary conditions was constructed; the surviving regime `B > G0/(kappa*L)` remains open.

**Recommended next packet:** attack residual pairs with `B > G0/(kappa*L)` (construct a witness or prove a stronger obstruction, e.g. using the spread-out difference condition or singleton-fibre constraints); separately handle `g0 >= 2` (requires `L >= 2.2e9`) using the general-k drift formula.

**Branch:** `research/506-s51-bl-neartwin-g01-witness2-20261229`
**Commit:** (this commit)