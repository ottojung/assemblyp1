# The full-read minimax sample size at 5% noise: $N^*(L,L)=\Theta(L(t+\log L))$ (#506)

Status: **research note in progress**, session 49, branch
`research/506-s49-blnstar-20261211`. This note settles only the
computationally unrestricted sample threshold at $B=L$. It does not give
an $O(nL)$ algorithm, does not solve milestone 2, and does not claim a
length-blind decoder.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly $\varepsilon=1/20$ symmetric
substitution).

## 0. Claim to be proved (draft skeleton)

Uniformly in $L\ge2$ and $0<\delta\le1/8$, for primitive circular
singleton-own-length-fibre truths of length $L$ (the promise is automatic
at $h=L$), with $t=\log_2(1/\delta)$,

$$
c\,L(t+\log L)\ \le\ N^*(L,L,\delta)\ \le\ C\,L(t+\log L)
$$

for absolute explicit $c,C>0$. Lower bound: two-point (one-defect) for
the $t$ term, Fano over two-defect spacings for the $\log L$ term.
Upper bound: exact recovery of all one-hot pattern counts of order
$\le 9$ at $n=O(L(t+\log L))$, then unrestricted search; uniqueness of
cyclic moments of order $\le9$ up to rotation is proved via Fourier
products, unit-sum representations, cocycles and CRT alignment.

Finite verifier: `verify_506_s49_blnstar.py` (to be added).
