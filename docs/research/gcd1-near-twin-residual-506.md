# The `gcd = 1` near-twin residual: `m = 1` constant sharpening and an explicit single-letter spread obstruction (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (narrowing bound); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-27, branch `research/506-s51-m2neartwinbl-20261226`, based on `origin/optimal-noisy`. It sharpens the `B > L` near-twin residual of [near-twin-residual-506.md](near-twin-residual-506.md) in the dominant `gcd(|S|,|g|)=1` case (the only case for `L < 2.2 x 10^9`, Theorem R(1)). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim is [proved] (from the cited audited lemmas and rational arithmetic) unless marked [numerical].

## 1. Setting (imported)

As in [near-twin-residual-506.md](near-twin-residual-506.md) and [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md): circular words over `{A,C,G,T}`; truths in `C_B`; `lambda = 14/15`; promise `n >= C N*`, `C = 3 x 10^14`, `C c_B = 5.716 x 10^9`, `t = log2(1/delta) >= 3`, `k <= 16`; near-twin `D_B(q_S,q_g) < kappa L/B^3`, `kappa = 18.08/(C c_B)`; `g0 = gcd(|S|,|g|)`, `a=|S|/g0`, `b=|g|/g0`, `lcm = a b g0`; `kdiff = k(S,g)` the first differing level. Residual class (R1)-(R3) and Theorem R are imported from [near-twin-residual-506.md](near-twin-residual-506.md). Lemma J/GJ, Lemma 3.3, Theorem A, Corollary A and the two-point floor (Lemma LC) are imported from [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md).

## 2. The `gcd = 1` specialization

**Lemma G1 (`gcd = 1` forces a single-letter marginal).** [proved] Let `S,g` be a residual pair (R1)-(R3) with `g0 = 1`. Then:

1. `kdiff = 1` (the two letter-composition laws differ).
2. Lemma J's greedy set is `J = {L}` (a singleton), `m = |J| = 1`, `d = 0`, `N = L`.
3. `f_* = lcm * D_J = b c_S^{(1)} - a c_g^{(1)}` is a non-zero integer 4-vector with `sum_a f_*(a)=0`.
4. The aggregated statistic is the whole-read letter-count contrast `F(Y) = sum_{i=1}^{L} f_*(Y_i)` (`Sel = {0,...,L-1}`, `nu = L`), and `W(X) = sum_{i=1}^{L} f_*(X_i)`.

*Proof.* (1) Lemma K gives `kdiff <= g0 = 1`, and `kdiff >= 1` since `p_S != p_g` (Lemma D). (2) Lemma GJ gives `J subseteq {L-kdiff+1, ..., L} = {L}` and contains `L`, so `J={L}`; `d = max J - min J = 0`, `N = L-d = L`. (3) `D_J = p_S^{(1)} - p_g^{(1)}` is non-zero by (1), integral after multiplying by `lcm = |S||g|` (since `g0=1`), and has total mass zero. (4) Definition of `Sel` with `m=1` gives every shift `0 <= s <= L-1`; `F,W` are the definitions. ∎

This is the regime relevant whenever `L < 2.2 x 10^9` (Theorem R(1): `g0 < sqrt(L/5.5e8) < 2`).

## 3. The `m = 1` constant sharpening

Theorem A of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) uses `c_A = min_{m>=1} (2 lambda^2)^m/(8m(1+m^2)) = 0.015434...` (minimum at `m=5`). For a residual pair with `g0=1`, `m` is fixed to 1, so the same proof gives a 7.055x larger constant.

**Lemma C1 (`m=1` Theorem A constant).** [proved] Let `c_{A,1} := lambda^2/8 = 49/450 = 0.108888...`  Then for every pair with `D != 0` and an inclusion-minimal singleton separating set (`m=1`, `N=L`),

```
e(f_*) >= c_{A,1} * L / ((1 + beta(f_*)) * lcm^2),
```

where `e(f_*)` is the Lemma 3.3 exponent for `f_* = lcm D_J`.

*Proof.* Exactly Theorem A's proof with `m=1`, `nu=N=L`, `Phi >= 2^m = 2`: `<f_*,D_J>=Phi/lcm`, `Delta = L lambda Phi/lcm`, `sigma_T^2 <= L Phi (lambda^2 beta + 1)`, `R Delta <= 2L sqrt(Phi) Delta`, and `lambda ||D_J||_2 <= 2 sqrt(2 D_B) <= 2 sqrt(2 kappa L/H^3) <= 2 sqrt(2 kappa) <= 0.00502`, so the last Theorem A denominator term is at most `(8/3)*nu*lambda^m*||D_J||_2 <= (16/3)*L*sqrt(2*kappa*L/H^3) <= (16/3)*sqrt(2*kappa) < 0.00043`, which is absorbed exactly as in Theorem A (the same `kappa' <= 1` branch gives denominator factor `8*(lambda^2 beta + 1 + 1) <= 8*(1+beta)(2)`). Concretely:

`e(f_*) >= L lambda^2 Phi / (lcm^2 (8(lambda^2 beta + 1) + (16/3) sqrt(2 kappa))) >= (2 lambda^2)/(8*1*2) * L / ((1+beta) lcm^2) = c_{A,1} * L / ((1+beta) lcm^2)`.
∎

The constant is the `m=1` term of the same formula: `(2 lambda^2)^1/(8*1*(1+1^2)) = lambda^2/8`.

**Corollary C2 (sharpened residual for `gcd = 1`).** [proved] Let `S,g` be a near-twin residual pair (R1)-(R3) with `g0=1`, `n >= C N*`, `C = 3 x 10^14`. Then the Lemma 3.3 contest with the single-letter contrast `f_*` fails to be certified (by the B^4 form and by the two-point form) only if

```
(B^4 form, m=1)        (1 + beta(f_*)) * (lcm/B^2)^2 > Q_{B,1}   := C c_B c_{A,1} / (2*2.07945) = 1.49657 x 10^8,
(two-point form, m=1)  (1 + beta(f_*)) * Gamma(S,g) / L > Q_{LC,1} := C * (1/3) * ln2 * c_{A,1} / (4*2.07945) = 9.07404 x 10^11.
```

Equivalently, the `gcd=1` residual requires

```
beta(f_*) > Q_{B,1} * B^4 / lcm^2 - 1,          and also
beta(f_*) > Q_{LC,1} * L / Gamma(S,g) - 1.
```

*Proof.* Identical to Corollary A with `c_A` replaced by `c_{A,1}` and `N=L` (Lemma G1): B^4 form needs `n_2 e >= 2.07945*t`, `n_2 >= (C c_B B^4 t/L - 1)/2`, so threshold `C c_B c_{A,1}/(2*2.07945) = 5.716e9 * (49/450) / 4.1589 = 1.4965709415684167e8`. Two-point form uses Lemma LC and is worst at `t=3`, giving `C*(1/3)*ln2*c_{A,1}/(4*2.07945) = 9.074037164591417e11` (rational/arithmetic checks in the verifier). ∎

## 4. Explicit obstruction (gcd=1 residual)

**Corollary C3 (gcd=1 near-twin obstruction).** [proved, composition] A truth `S` can remain unresolved by the cheap phase and the single-letter menu item only through a near-twin `g` with `g0=1` (in particular whenever `L < 2.2 x 10^9`) if and only if all hold:

- (R1') `Gamma(S,g) > G0 = 0.0111 C` (whole-read gain large);
- (R2') `L * lcm^2 / B^4 > 5.5 x 10^8` (large-lcm / coprime-like lengths; implies `a,b > 5.5 x 10^8`);
- (R3'-m1) `beta(f_*) > Q_{B,1} * B^4/lcm^2 - 1` and `beta(f_*) > Q_{LC,1} * L/Gamma(S,g) - 1` (single-letter spread huge relative to the m=1 certificate);
- (R4') `D^{(1)} = p_S^{(1)} - p_g^{(1)} != 0` but `D_B(q_S,q_g) < kappa L/B^3` (different letter compositions yet near-twin read laws).

Moreover `N=L` and the separating contrast is the single-letter count contrast `f_* = b c_S^{(1)} - a c_g^{(1)}`. No other shift position is needed (`m=1`); the only possible obstruction for this contrast is the background spread `beta(f_*)` of the letter-composition walk of the genome windows.

*Proof.* (R1')-(R2') are Theorem R(1),(3) specialized to `g0=1`. (R3'-m1) is Corollary C2. (R4') is Lemma G1(1) plus near-twin-ness. ∎

This narrows the `gcd=1` residual to a single concrete obstruction: **a near-twin pair with different letter compositions whose single-letter count contrast has spread > ~1.5 x 10^8 * B^4/lcm^2**. It does not assert such a pair exists.

## 5. What this does not claim

- No claim that the `gcd=1` residual is empty.
- No claim that a large single-letter spread is compatible with near-twin-ness.
- No closure of (R3) for `g0>1`.
- No milestone 2 completion, no general lower bound, no Lean formalization.

## 6. Verifier and evidence

Verifier: [verify_506_gcd1_near_twin_residual.py](verify_506_gcd1_near_twin_residual.py).

Checks:
- [A] rational/float constants: `lambda^2/8`, `c_{A,1}`, `Q_{B,1}`, `Q_{LC,1}`, ratio 7.055... over global `c_A`.
- [B] Theorem A formula specialization at `m=1` equals `c_{A,1}` and is above global `c_A`.
- [C] Corollary A algebra for `m=1` (both forms) by direct rational arithmetic.
- [D] Lemma G1 consequences on exhaustive small pairs: for all primitive-word pairs over `AC` up to length 9 and `ACG` up to length 6 with `g0=1` and `p_S != p_g`, first differing level is 1, greedy `J=={L}`, `N==L`.
- [E] sanity: for sampled residual-shaped parameters the m=1 threshold is stricter (larger) than global threshold.
- [F] mutation: replacing `c_{A,1}` by global `c_A` weakens the threshold (detected).

Run: `python3 -I docs/research/verify_506_gcd1_near_twin_residual.py` (prints `OK`). Mutation: `python3 -I docs/research/verify_506_gcd1_near_twin_residual.py --mutate` (prints `MUTATION FAIL`, exit 1).

## 7. Recommended next packet

Target (R3'-m1): either prove a spread-vs-near-twin inequality for single-letter contrasts when `g0=1` (showing `beta(f_*)` cannot be as large as `Q_{B,1}*B^4/lcm^2` under `D_B(q_S,q_g) < kappa L/B^3`), or construct an explicit coprime-length near-twin pair with a large letter-composition drift. A natural first calculation is the two-region/two-composition model with the exact single-letter `W` variance.

## References

- [near-twin-residual-506.md](near-twin-residual-506.md), [near-twin-residual-506-review.md](near-twin-residual-506-review.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md), [uniform-near-twin-contest-506-review.md](uniform-near-twin-contest-506-review.md)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)
- [cross-length-near-twin-506.md](cross-length-near-twin-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
