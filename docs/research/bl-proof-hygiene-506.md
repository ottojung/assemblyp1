# Proof Hygiene Note M2 #506, epsilon=1/20

**Scope**: joint-input-linear-goal-506.md (exactly epsilon=1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL) for n>=1). No other noise rates. No milestone closure claim.

---

## R-SEPG-4: Per-comparison bound

For every L >= 2, the per-comparison error probability satisfies

```
p_cmp <= 1 / (1000 * L)
```

*Exhaustive check*: L = 31 .. 50000 with D = tau_0(L); analytic tail for L >= 50000; vacuous for L <= 30 (tau_0(L) > 3L^2/(4(L-1))).

The worst ratio p_cmp * L over L = 31..50000 is at L = 35, with value < 0.001.

---

## Row 44: Separated length certificate (class A, h > L)

- c_B = ln(2) / (684 * v5), where v5 = 45472/855
- c_q^row44 = 873814
- Budget bound: n >= 873814 * L^3 * u

Verified: c_q^row44 / c_B < 4.590 × 10^10

---

## Row 45: Bounded-ambiguity length certificate (Q <= 6)

- C_Q(Q) = 2^28 * (Q + 1)^2  (Q-dependent)
- C_alg(Q) = 2 * (C_Q + 1/8) * (5/3) * L^3 * u

Per-Q bounds on c_q/c_B:

| Q | c_q/c_B bound |
|---|---|
| 1 | < 1.881 × 10^14 |
| 2 | < 4.230 × 10^14 |
| 3 | < 7.520 × 10^14 |
| 4 | < 1.175 × 10^15 |
| 5 | < 1.692 × 10^15 |
| 6 | < 2.302 × 10^15 |

---

## Row 46: Gap-elimination markers

- c_q^row46 = 225869826
- Budget bound: n >= 225869826 * L^3 * u

Verified: c_q^row46 / c_B < 1.187 × 10^13

---

## Row 29: Explicit constant

- C_Q(Q) = 160000 * (8 * Q^2 * 16^Q + 2)

Q-dependent row-29 constant, source now explicit (replacing prior judgement wording).

---

## K_M Quantification

- K_M^res(h) <= 20 * h^4 for all h >= 2
- Finite check: h = 2 .. 20000 verified (max T/h^4 < threshold)
- Asymptotic: P(h)/h <= 15 under RS envelope

---

## B-independence and word-RAM

- B-independence: estimator receives neither h nor B
- Worst-case word-RAM: O(nL) for n >= 1 (including preprocessing and output)
- n iid uniform-start oriented reads of common length L

---

## No closure claim

This note gives explicit per-comparison bounds, row constants, and K_M quantification without claiming milestone completion.