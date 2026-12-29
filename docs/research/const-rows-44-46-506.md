# Row Constants 44/45/46 (M2 #506, epsilon=1/20)

## Row 44: Separated length certificate (class A, h > L)

- c_B = ln(2) / (684 * v5), v5 = 45472/855
- c_q^row44 = 873814
- Bound: c_q/c_B < 4.590 × 10^10
- Algorithmic budget: n >= 873814 * L^3 * u

## Row 45: Bounded-ambiguity length certificate (Q <= 6)

- C_Q(Q) = 2^28 * (Q + 1)^2
- C_alg(Q) = 2 * (C_Q + 1/8) * (5/3) * L^3 * u
- Bounds on c_q/c_B:
  - Q=1: < 1.881 × 10^14
  - Q=2: < 4.230 × 10^14
  - Q=3: < 7.520 × 10^14
  - Q=4: < 1.175 × 10^15
  - Q=5: < 1.692 × 10^15
  - Q=6: < 2.302 × 10^15

## Row 46: Gap-elimination markers

- c_q^row46 = 225869826
- Bound: c_q/c_B < 1.187 × 10^13
- Algorithmic budget: n >= 225869826 * L^3 * u

## Row 29: Explicit constant

- C_Q(Q) = 160000 * (8 * Q^2 * 16^Q + 2)