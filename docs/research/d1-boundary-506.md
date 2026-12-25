# d1=1 near-twin boundary witness (E.2): the one-C consecutive pair crosses the near-twin distance but is menu-resolved (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (explicit witness + obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-25, branch `research/506-s51-d1boundary-20261225`, based on `origin/optimal-noisy` at `faa843a0`. It gives one explicit `d1 = 1` near-twin boundary witness for the `B > L` cross-length residual, with exact parameters and a finite verifier. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting and the d1=1 case

[imported: near-twin-narrow-506.md §1; cross-length-near-twin-506.md §1; near-twin-residual-506.md §1] `B > L >= 2`, `t = log2(1/delta) >= 3`, `C = 3 x 10^14`, `C c_B = 5.716 x 10^9`, `kappa = 18.08/(C c_B) = 3.163 x 10^-9` (rounded; the exact rational used by the verifier is `18.08/5.716e9`). A cross-length pair `S, g in C_506(L)` is a **near-twin** when `D_B(q_S,q_g) < kappa L/B^3` and `g` is not a rotation of `S`. Write `g0 = gcd(|S|,|g|)` and `k(S,g)` for the first differing level (least `n` with `p_S^{(n)} != p_g^{(n)}`).

**d1=1 boundary case (this note's meaning).** `k(S,g)=1` and `g0=1`: the two words have different letter compositions and coprime lengths. This is the smallest possible first-differing level and the smallest possible common divisor; it lies on the boundary singled out by Theorem R of [near-twin-residual-506.md](near-twin-residual-506.md) (R2 forces `g0 < sqrt(L/5.5e8)`, hence `g0=1` for `L < 2.2e9`, and then `k(S,g) <= g0` forces `k=1`).

## 2. Explicit witness family

For integers `L >= 2` and `h >= L+2`, define

```
S_h := A^{h-1} C   (length h)
G_h := A^{h-2} C   (length h-1),   B := h,   g0 = gcd(h,h-1) = 1.
```

**Proposition W (explicit d1=1 near-twin boundary witness).** [proved by algebra; finite membership/values checked by verifier]

1. **Membership / d1=1.** `S_h, G_h` are primitive. For every `h-1 >= L`, both `S_h, G_h in C_506(L)`: in any circular word `w` of length `h` with the same cyclic `L`-spectrum as `S_h`, summing the number of `C`s over all `h` cyclic `L`-windows gives `L * (#C in w) = L` (the spectrum of `S_h` has exactly `L` windows containing one `C` and `h-L` windows `A^L`), so `w` has one `C` and `h-1` `A`s, hence is a rotation of `S_h`; the same argument applies to `G_h` with `h` replaced by `h-1` (as `G_h` has length `h-1` and `(h-1)-L` windows `A^L`). The level-1 laws differ (`(h-1)/h != (h-2)/(h-1)`), so `k(S_h,G_h)=1`, and `g0=1`. The finite verifier also confirms the brute-force singleton fibres on a grid of small cases.

2. **Exact difference.** For `h-1 >= L+1` the cyclic `L`-window law difference is

   ```
   D := p_{S_h} - p_{G_h},   D(A^L) = L/(h(h-1)),   D(A^j C A^{L-1-j}) = -1/(h(h-1))  (j=0,...,L-1),
   ```

   and `D=0` elsewhere. Hence `lcm(h,h-1) D` has support `L+1` with entries `(+L, -1, ..., -1)`.

3. **Distance upper bound (near-twin side).** Let `v5 = chi^2(K(.|C)||K(.|A)) = (14/15)^2 (20/19 + 60) = 227360/4275 = 53.1842...`. Then

   ```
   D_B(q_{S_h}, q_{G_h}) <= (1/2) chi^2(q_{S_h} || q_{G_h}) <= L^2 v5 / (2 * h^2 * (h-1) * (h-1-L)).
   ```

   Consequently (using the note's rounded `kappa`) a sufficient condition for `S_h, G_h` to be a near-twin is

   ```
   L^2 v5 / (2 * h^2 * (h-1) * (h-1-L)) < kappa * L / h^3,
   ```

   which holds for every `h >= 2L+4` with `h > L*v5/kappa` (since then `h/((h-1)(h-1-L)) <= 2/h`). For `L=2` this means `h > 3.363 x 10^10` is sufficient (using `v5/kappa = 1.6814 x 10^10`).

4. **Concrete non-near-twin side (same d1=1 family, small B).** Exact values (verifier, floating evaluation of the exact rational read laws) show `D_B(q_{S_h},q_{G_h})` is far above the near-twin threshold at small `h`:

   | L | h=B | h-1 | `D_B` | `D_B*lcm^2` | near-twin threshold `kappa*L/h^3` | near-twin? |
   |---|---:|---:|---:|---:|---:|---|
   | 2 | 5 | 4 | 4.3564e-03 | 1.7426 | 5.0609e-11 | no |
   | 2 | 10 | 9 | 2.9833e-04 | 2.4165 | 6.3261e-12 | no |
   | 2 | 100 | 99 | 8.8267e-08 | 8.6510 | 6.3261e-15 | no |
   | 3 | 10 | 9 | 5.1180e-04 | 4.1456 | 9.4892e-12 | no |
   | 3 | 100 | 99 | 1.3331e-07 | 13.0658 | 9.4892e-15 | no |

   Thus the same explicit `d1=1` family is outside the near-twin distance regime at small `B` and inside it for all sufficiently large `B`: this is the boundary witness.

5. **Obstruction / residual status.** [imported: near-twin-residual-506.md Corollary F'; cross-length-near-twin-506.md Theorem M] Although this pair crosses the near-twin distance threshold for large `h`, it is **not** in the unresolved `TOUR5_B` residual: Corollary F' of [near-twin-residual-506.md](near-twin-residual-506.md) proves every one-`C` pair (any two lengths `>= L+1`) is menu-resolved (the singleton separating marginal has exponent `e >= 0.205 L/lcm^2`, and under the promise `n_2 e >= 0.1 C c_B t - 1 >> 2.08 t`). Therefore this witness is an obstruction to the naive "d1=1 near-twin => unresolved" intuition, not an unresolved-residual witness.

*Proof.* (1) Primitivity: `S_h` contains exactly one `C`. The level-1 count is `h-1` A's and 1 C. (2) For `h-1 >= L+1`, `A^L` occurs `h-L` times in `S_h` and `h-1-L` in `G_h`; each `A^j C A^{L-1-j}` occurs once in both; no other `L`-window contains `C` in a length-`>=L+1` one-`C` word. Subtraction gives the formula. (3) `q_{S_h}-q_{G_h} = K^{⊗L}D = (1/(h(h-1))) V`, `V = L K^{⊗L}e_{A^L} - sum_j K^{⊗L}e_{A^j C A^{L-1-j}} = sum_j (K^{⊗L}e_{A^L}-K^{⊗L}e_{A^j C A^{L-1-j}})`. Also `q_{G_h}(y) >= ((h-1-L)/(h-1)) K^{⊗L}e_{A^L}(y)`. Cauchy-Schwarz gives `sum_y V(y)^2/K^{⊗L}e_{A^L}(y) <= L sum_j chi^2(K^{⊗L}e_{A^j C A^{L-1-j}}||K^{⊗L}e_{A^L}) = L^2 v5` (one-position chi-square identity, Lemma P(3) style). Hence `chi^2(q_{S_h}||q_{G_h}) <= L^2 v5/(h^2 (h-1)(h-1-L))` and `D_B <= chi^2/2`. The sufficient-condition algebra is `h*v5/(2*(h-1)*(h-1-L)) < kappa/L` and `h/((h-1)(h-1-L)) <= 2/h` for `h>=2L+4`. (4) Direct evaluation of the exact rational read laws. (5) Imported as cited.  QED.

## 3. What this means for the d1=1 / E.2 boundary

- **Witness (distance boundary):** the explicit d1=1, g0=1 pair `(A^{h-1}C, A^{h-2}C)` crosses the near-twin distance threshold at a computable large-`h` boundary (`h` of order `L*v5/kappa ~ 1.68e10*L` by the sufficient bound; actual crossing is lower but same scale up to the slowly growing factor `D_B*lcm^2`).
- **Obstruction (not a residual witness):** this d1=1 pair is menu-resolved (Corollary F'), so the unresolved `B>L` residual cannot be witnessed by one-`C` d1=1 pairs. Any unresolved d1=1 residual witness would need a different d1=1 family whose separating marginal is not already certified.
- **No closure claim:** this does not classify all d1=1 near-twins and does not close the `B>L` near-twin residual.

## 4. Verifier

[verify_506_d1_boundary.py](verify_506_d1_boundary.py) checks (finite/exact):

- [A] singleton-fibre membership (brute force) for the one-C family in small cases; primitivity; g0=1 and level-1 difference.
- [B] exact `D = p_{S_h}-p_{G_h}` formula and `lcm*D` support/entries on a grid.
- [C] the chi-square upper bound `D_B <= chi^2/2 <= L^2*v5/(2*h^2*(h-1)*(h-1-L))` and the exact `v5` identity.
- [D] concrete small-`h` non-near-twin values and the large-`h` sufficient-condition algebra (`h > L*v5/kappa`, `h>=2L+4 => bound < kappa*L/h^3`).
- [E] g0=1 / level-1 difference sanity.

Run: `python3 -I docs/research/verify_506_d1_boundary.py` (prints `OK`). Mutation: `python3 -I docs/research/verify_506_d1_boundary.py --mutate` (prints `MUTATION FAIL`, exit 1).

## Ledger

**Question:** what is an explicit `d1=1`, `g0=1` witness at the near-twin boundary (E.2) for `B>L`, and is it an unresolved residual pair?

**Result:** the explicit consecutive-length one-`C` pair `S_h=A^{h-1}C`, `G_h=A^{h-2}C` has `g0=1`, `k=1`, exact difference `(+L,-1,...,-1)/(h(h-1))`, and satisfies `D_B <= L^2 v5/(2 h^2 (h-1)(h-1-L))`; it is not a near-twin at small `h` and is a near-twin for all `h>=2L+4` with `h > L v5/kappa` (e.g. `h>3.363e10` at `L=2`), explicitly crossing the distance threshold. It is nevertheless menu-resolved by Corollary F' of near-twin-residual-506.md, so it is not an unresolved residual witness.

**Epistemic class:** proved by algebra (Proposition W(1)-(3),(5)); exact rational read-law evaluations for the finite table in (4); imported Corollary F' for (5). Not Lean-checked.

**Assumptions:** exactly `epsilon=1/20` symmetric substitution; `B>L>=2`, near-twin threshold `kappa=18.08/(C c_B)` with `C=3x10^14`, `C c_B=5.716e9`; scope lock of joint-input-linear-goal-506.md. No milestone 2 closure claim.

**Evidence:** the proof in §2; finite verifier `verify_506_d1_boundary.py` (prints `OK`, `--mutate` fails); `python3 scripts/check-research-docs.py` passes.

**Failed approaches:** trying to use the one-`C` consecutive pair as an unresolved `B>L` residual witness fails because the one-marginal/separating marginal certificate of Corollary F' resolves every one-`C` pair; naive `g0=1, k=1` is necessary (Theorem R) but not sufficient.

**Recommended next packet:** search for a `d1=1` family with `g0=1` whose separating marginal is not certified (or prove a structural theorem excluding all such families), to decide whether the `B>L` residual can be witnessed at `k=1`.

## References

- [near-twin-narrow-506.md](near-twin-narrow-506.md) (near-twin definition, Lemma S)
- [cross-length-near-twin-506.md](cross-length-near-twin-506.md) (one-C pair, Theorem M / marginal contest)
- [near-twin-residual-506.md](near-twin-residual-506.md) (Theorem R, Corollary F')
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (menu / R1-R3 residual)
- [blgt-contest-residual-506.md](blgt-contest-residual-506.md) (B>L residual summary)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock)
