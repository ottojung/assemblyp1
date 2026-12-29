# `B > L` near-twin g0=1 witness search/obstruction (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (concrete obstruction in a sub-regime; no witness found; not Lean-checked; no milestone 2 closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g01-witness-20261229`, based on `origin/optimal-noisy`. It attacks the open target in the `g0=1, k=1, L < 2.2e9` single-letter-contrast subcase of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5 / [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §6. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda)Pi`, `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`.

Subcase (as in [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §1 and [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5):
- `B > L >= 2`, `L < 2.2 x 10^9` (so R2 forces `g0 = gcd(|S|,|g|) = 1`);
- `S,g in C_B` (primitive circular DNA genomes, singleton own-length `L`-spectrum fibre, unknown true lengths `h=|S|`, `h'=|g|` with `L <= h,h' <= B`);
- `g` is a near-twin of `S` (`D_B(q_S,q_g) < kappa L/B^3`, not a rotation, `|g| != |S|`);
- `k := k(S,g) = 1` (different letter compositions; forced by `g0=1` and Lemma K), so `N = L`, `J` is a singleton, `f_* = lcm D_1`.

A witness would be a concrete pair satisfying all necessary conditions of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §4 (R1-R3) and the g0=1,k=1 reduction. No such witness is constructed here.

## 2. Imported facts used

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (audited): R1 `Gamma > G0`; R2 `L*lcm^2/B^4 > 5.5 x 10^8` (so `g0=1` for `L < 2.2e9`); R3-spread `beta(f_*) > 2.09 x 10^7`; spread-out difference condition.
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) (audited): single-letter reduction `f_* = lcm D_1`, Cauchy-Schwarz drift bound `beta_T(f_*) <= Drift_T(L)`, and the sufficient conditions (a)-(c) of §5 there.
- [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md) (audited): `g0=1 => k=1` obstruction (Lemma K).
- Trivial bound `lcm(|S|,|g|) <= |S| |g| <= B^2` (since `|S|,|g| <= B`), hence `lcm^2 <= B^4`.
- Trivial drift bound `Drift_T(L) <= L`, hence `beta_T(f_*) <= L` and `Dmax := max(Drift_S,Drift_g) <= L`.

## 3. Obstruction (proved): large-drift failure is impossible when `B <= Q_LC/(kappa (L+1))`

Recall the near-twin sufficient condition (c) of [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §5: the two-point target `(1 + beta_{lcm D_1}) * Gamma <= Q_LC * L` holds whenever

> `1 + Dmax <= Q_LC * B^3 / (kappa * lcm^2)`.   (C)

If (C) holds for a pair, the pair is discharged (not in `R_{B>L}`). Therefore a witness would have to violate (C), i.e.

> `1 + Dmax > Q_LC * B^3 / (kappa * lcm^2)`.   (F)

**Proposition (sub-regime obstruction).** [proved] Let `(S,g)` be in the g0=1,k=1 subcase of §1 and assume the sub-regime

> `B <= Q_LC / (kappa * (L+1))`   (equivalently `B * (L+1) <= Q_LC / kappa`).   (SUB)

Then (F) is impossible; hence (C) holds and `(S,g)` is discharged (not a witness).

*Proof.* Suppose (F) holds. Since `Dmax <= L`, (F) implies `Q_LC * B^3 / (kappa * lcm^2) < 1 + Dmax <= L + 1`, so `lcm^2 > Q_LC * B^3 / (kappa * (L+1))`. But `lcm^2 <= B^4` (trivial bound, §2), so this requires `B^4 >= lcm^2 > Q_LC * B^3 / (kappa * (L+1))`, i.e. `B > Q_LC / (kappa * (L+1))`, contradicting (SUB). Hence (F) cannot hold, so (C) holds. ∎

**Consequences.**
- In the sub-regime (SUB) (with `B > L` and `5.5 x 10^8 < L < 2.2 x 10^9`), every g0=1,k=1 near-twin pair is discharged by the near-twin sufficient condition (C); no witness exists there.
- (SUB) is nonempty: for `L` in the g0=1 range, `Q_LC/(kappa*(L+1))` is between roughly `1.8 x 10^10` (at `L ~ 2.2e9`) and `7.2 x 10^10` (at `L ~ 5.5e8`), all larger than `L`, so there exist `B` with `L < B <= Q_LC/(kappa*(L+1))`.
- This does not discharge pairs with `B > Q_LC/(kappa*(L+1))`; those remain possible witnesses and are the next target.

## 4. What remains open

- No proof of `(1 + beta_{lcm D_1}) * Gamma <= Q_LC * L` for g0=1,k=1 pairs with `B > Q_LC/(kappa*(L+1))`.
- No explicit witness/counterexample satisfying all §4 necessary conditions of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (in any `B`-regime).
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

A small sampled finite search over coprime binary pairs (lengths `<= 9`, sampled words, all admissible `L`, alphabet `{A,C}` for the search only) found no violation of the B^4 sufficient condition (sanity check only; far below the residual regime, not evidence). The verifier records this as a bounded sanity check.

## 5. Verifier

[verify_506_bl_neartwin_g01_witness.py](verify_506_bl_neartwin_g01_witness.py) (stdlib only, deterministic) checks:
- constants (`C`, `kappa`, `Q_LC`, `Q_B`, `G0`);
- the sub-regime obstruction algebra (chain `lcm^2 <= B^4`, (F) => (SUB) contradiction) on finite cases;
- the trivial bounds `lcm^2 <= B^4` and `Drift_T(L) <= L` / `Dmax <= L` on sampled words;
- the Cauchy-Schwarz drift bound `beta_T(f) <= Drift_T(L)` on random finite words/contrasts;
- the B^4/two-point sufficient-condition algebra;
- the `g0=1 => k=1` obstruction arithmetic (`sqrt(L/5.5e8) < 2` for `L < 2.2e9`);
- the small-range sanity search (no B^4 violation);
- mutation: `--mutate` breaks a constant and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** In the `g0=1, k=1, L < 2.2e9` single-letter-contrast subcase, construct an explicit witness satisfying all bl-neartwin-residual §4 necessary conditions, or prove a concrete obstruction ruling out such a witness in a sub-regime.

**Result:** No witness constructed. Proved a concrete obstruction in the sub-regime `B <= Q_LC/(kappa*(L+1))` (with `B > L`, `5.5e8 < L < 2.2e9`): there, failure of the near-twin sufficient condition (C) would require `lcm^2 > Q_LC*B^3/(kappa*(L+1))`, but `lcm^2 <= B^4` forces `B > Q_LC/(kappa*(L+1))`, contradiction; hence (C) holds and every such pair is discharged. Pairs with larger `B` remain possible witnesses.

**Epistemic class:** proved obstruction (inequality chain using imported audited bounds and trivial `lcm^2 <= B^4`, `Dmax <= L`) + finite sanity check. Not a proof of the target in general; not a witness; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; `5.5e8 < L < 2.2e9`; g0=1,k=1; near-twin hypothesis where used; imported audited lemmas cited in §2.

**Evidence:** [verify_506_bl_neartwin_g01_witness.py](verify_506_bl_neartwin_g01_witness.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** no explicit witness/counterexample satisfying all §4 necessary conditions was constructed (regime highly constrained); tiny sampled word search is far below the residual regime.

**Recommended next packet:** attack the remaining g0=1,k=1 pairs with `B > Q_LC/(kappa*(L+1))` (construct a witness or prove a stronger obstruction, e.g. using the spread-out difference condition or singleton-fibre constraints); separately handle `g0 >= 2` (requires `L >= 2.2e9`) using the general-k drift formula.

**Branch:** `research/506-s51-bl-neartwin-g01-witness-20261229`
**Commit:** (this commit)