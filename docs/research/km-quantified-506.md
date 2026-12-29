# K_M Quantification (M2 #506, epsilon=1/20)

## Finite bound

- K_M^res(h) <= 20 * h^4 for all h >= 2
- Finite check: h = 2 .. 20000 verified (max T/h^4 under threshold)
- Asymptotic: P(h)/h <= 15 under RS envelope

## B-independence

- Estimator gets neither h nor B
- n iid uniform-start oriented reads of common length L
- Worst-case word-RAM: O(nL) for n >= 1