# `gcd = 1` near-twin marginal obstruction: noisy letter composition must be `sqrt(kappa * L / B^3)`-close (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-27, branch `research/506-s51-contestresiduals4-20261226`, based on `origin/optimal-noisy`. It sharpens the `gcd = 1` branch of [near-twin-residual-506.md](near-twin-residual-506.md) Theorem R (the whole residual for `L < 2.2 * 10^9`) by a one-marginal data-processing obstruction. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

As in [near-twin-residual-506.md](near-twin-residual-506.md) and [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md): `epsilon = 1/20`, `lambda = 14/15`, channel `K = lambda I + (1-lambda) Pi` on `{A,C,G,T}`. For primitive circular words `S,g` of lengths `h,h' >= L`, `g0 = gcd(h,h')`, `lcm = h h' / g0`, `p_w^{(1)}` is the letter-composition law of `w`, `q_w^{(1)} = K p_w^{(1)}` is its noisy 1-marginal, and `D_1 = p_S^{(1)} - p_g^{(1)}`. `D_B` is the Bhattacharyya distance on read laws (`D_B = -ln BC`, as in [cross-length-near-twin-506.md](cross-length-near-twin-506.md) §1 / Lemma S of [near-twin-narrow-506.md](near-twin-narrow-506.md)); data processing gives `D_B(q_S,q_g) >= D_B(q_S^{(1)}, q_g^{(1)})`, and Le Cam gives `D_B >= TV^2/2` (as used in [cross-length-near-twin-506.md](cross-length-near-twin-506.md), Lemma J proof). A near-twin in the residual class has `D_B(q_S,q_g) < kappa L/B^3`, `kappa = 3.163 * 10^-9` (Theorem 5 / (R1)-(R3) setup).

## 2. Exact 1-marginal obstruction

**Proposition (gcd=1 noisy-composition obstruction).** [proved] Let `S,g` be a near-twin pair in the residual class of Theorem R with `g0 = 1` (in particular, any residual pair with `L < 2.2 * 10^9`). Then `k(S,g)=1` and `D_1 != 0`, and:

1. (*Noisy 1-marginal identity.*) `q_S^{(1)} - q_g^{(1)} = lambda * D_1`, hence `TV(q_S^{(1)}, q_g^{(1)}) = (lambda/2) * ||D_1||_1`.
2. (*Integer-difference floor.*) `lcm * D_1(x) = h' c_S^{(1)}(x) - h c_g^{(1)}(x) in Z` for every letter `x`, not all zero, with zero sum; therefore `||D_1||_1 >= 2/lcm` and `TV(q_S^{(1)}, q_g^{(1)}) >= lambda / lcm`.
3. (*Full-read lower bound.*) `D_B(q_S,q_g) >= D_B(q_S^{(1)}, q_g^{(1)}) >= lambda^2/(2 lcm^2) = (98/225)/lcm^2`.
4. (*Near-twin composition obstruction.*) Since `g` is a near-twin, `D_B(q_S,q_g) < kappa L/B^3`, hence
   - `||D_1||_1 < (2/lambda) * sqrt(2 kappa L / B^3)`, and
   - `lcm = h h' > lambda * B^{3/2} / sqrt(2 kappa L)`.
5. (*Gamma floor is weaker than the spread obstruction.*) `Gamma(S,g) := D_B(q_S,q_g) * lcm^2 >= 98/225 = 0.43555...`, which is far below `G0 = 0.0111 * C`; the unresolved condition is therefore not the 1-marginal floor but the spread/background condition (R3), while (4) is an independent necessary condition on letter composition and length product.

*Proof.* `g0 = 1` and Lemma K give `k(S,g) <= 1`, and `p_S != p_g` (distinct near-twins in the residual class have different read laws, Lemma D of [near-twin-narrow-506.md](near-twin-narrow-506.md) / the imported near-twin setup) gives `k >= 1`, so `k = 1` and `D_1 != 0`. (1) `K = lambda I + (1-lambda)Pi` and `Pi D_1 = 0` (zero sum) give `K D_1 = lambda D_1`; `q_w^{(1)} = K p_w^{(1)}`. (2) `g0 = 1` gives `lcm = h h'` and the displayed integer numerator; nonzero integer zero-sum vector has L1 norm at least 2. (3) Data processing for the 1-marginal, Le Cam `D_B >= TV^2/2`, and (1)-(2); note `lambda^2/2 = 98/225`. (4) Combine (3) with the near-twin upper bound and solve for `||D_1||_1` and `lcm`. (5) Immediate from (3) and the Theorem R / Theorem G constants.  QED.

## 3. Quantitative reading (exact formulas)

For `lambda=14/15`, `kappa=3.163*10^-9`:

- `||D_1||_1 < (15/7) * sqrt(2*kappa*L/B^3) = (15/7)*sqrt(6.326e-9 * L/B^3)`.
- `h*h' > (14/15) * B^{3/2} / sqrt(6.326e-9 * L)`.

The right side scales as `~11734 * B^{3/2}/sqrt(L)`.  It contradicts the trivial `h*h' <= B^2` only in regimes with `L` small relative to `B^2` (e.g. `L=100, B=10^6`); for `B ~ L` it is weaker than the trivial product bound.  The obstruction is therefore **not** a closure of the `gcd=1` residual: its content is the exact composition-closeness condition (4a) and the certified 1-marginal floor (3), which are independent of the spread condition (R3).

## 4. Evidence / verifier

Finite verifier: [verify_506_gcd1_neartwin_marginal.py](verify_506_gcd1_neartwin_marginal.py).
It checks:
- [A] algebraic identities (`lambda^2/2 = 98/225`, zero-sum K action, integer-difference formula);
- [B] the 1-marginal Le Cam/data-processing floor on sampled/exhaustive small word pairs (`g0=1`);
- [C] the obstruction inequalities (4) as algebraic consistency checks on sampled parameter points (hypothetical `(B,L,h,h')` values; not actual near-twin pairs);
- [D] a mutation (wrongly strengthening the integer floor to `||D_1||_1 == 2/lcm` for every nonzero integer zero-sum difference) is detected.

Run: `python3 -I docs/research/verify_506_gcd1_neartwin_marginal.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_gcd1_neartwin_marginal.py --mutate` (prints `MUTATION FAIL`, exit 1).

## 5. What this does not claim

- No claim that `gcd=1` residual pairs are empty.
- No closure of the spread/background case (R3).
- No general lower bound and no milestone 2 completion.
- No Lean-checked statement.

## References

- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [cross-length-near-twin-506.md](cross-length-near-twin-506.md)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one fresh small exact obstruction for the `B > L` near-twin residual beyond `C/R(k)`, specifically the `gcd=1` regime (the whole residual when `L < 2.2 * 10^9`), with no closure claim.

**Result:** For any residual `gcd=1` near-twin pair, `k=1`, `q_S^{(1)}-q_g^{(1)} = lambda D_1`, and the integer zero-sum difference forces `D_B(q_S,q_g) >= lambda^2/(2*lcm^2) = (98/225)/lcm^2`; combining with near-twin-ness yields the necessary conditions `||D_1||_1 < (2/lambda)*sqrt(2*kappa*L/B^3)` and `lcm > lambda*B^{3/2}/sqrt(2*kappa*L)`. This is an independent composition/length-product obstruction; the spread obstruction (R3) remains open.

**Epistemic class:** proved in this note by composition of imported audited definitions/lemmas (Lemma K, data processing, Le Cam, K zero-sum action) and elementary arithmetic; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `lambda=14/15`; `kappa=3.163*10^-9`; residual-class assumptions of Theorem R; `g0=1`.

**Evidence:** [verify_506_gcd1_neartwin_marginal.py](verify_506_gcd1_neartwin_marginal.py) (`OK`); `--mutate` fails.

**Failed approaches:** none (this is a small obstruction extraction, not a closure attempt).

**Recommended next packet:** combine this 1-marginal floor with the spread condition (R3): for `gcd=1`, prove either a composition-vs-spread incompatibility for single-letter contrasts with `beta(f_*) > 2.09*10^7`, or construct an explicit two-region near-twin with `gcd=1` satisfying both (4) and (R3).

**Branch:** `research/506-s51-contestresiduals4-20261226`
**Commit:** (this commit)
