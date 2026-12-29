# R-SEPG-4: Explicit per-comparison bounds (rows 29-32 audit, #506)

## Closure properties

- Per-comparison bound: p_cmp <= 1/(1000 L) for every L >= 2
  - Exhaustive: L = 31 .. 50000 with D = tau_0(L)
  - Analytic tail: L >= 50000
  - Vacuous: L <= 30 (tau_0(L) > 3L^2/(4(L-1)))

- Worst ratio p_cmp * L at L = 35, value < 0.001

- No closure claim.