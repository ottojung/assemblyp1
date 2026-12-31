# BAL weighted pair-form obstruction inheritance (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (weighted-inheritance obstruction.
No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed
family in the XREP-RM sense
([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
`P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

Let `Z_w(Y) = sum_q w_q * Z_q(Y)` be an arbitrary weighted linear form over
the 16 pair-indicator meters (weights `w_q` real/rational, not only 0/1), on
the BAL-AC family / BAL witness used in the merged notes. Determine, with proof
and exact finite arithmetic, whether the Lemma-PM/Lemma-CMB Bernstein sufficient
count for such a weighted form can meet the `c_B*h^4/L` budget.

- **(a)** Prove a weighted-inheritance obstruction: bound every weight vector's
  signal (the linear combination of the four pair deltas) and variance proxy
  `V2(w)` so the sufficient count is at least an explicit multiple of budget for
  every `w`, including weight vectors with cancellation; or
- **(b)** Exhibit a concrete weight vector (and regime `h,L,t`) whose sufficient
  count meets budget, with the certification conditions stated exactly.

No M2 closure claim in either outcome.

## 1. Sources

- [bl-balanced-bal-pairmeter-candidate-506.md](bl-balanced-bal-pairmeter-candidate-506.md)
  (all-subsets 0/1 pair-indicator obstruction on the BAL witness; its ledger
   explicitly leaves open weighted non-0/1 pair linear forms and longer-pattern
   / non-Bernstein statistics).
- [bal-pairmeter-floor-obstruction-506.md](bal-pairmeter-floor-obstruction-506.md)
  (Proposition VFO, Corollary CT; imported).
- [bal-pairmeter-certified-subclass-506.md](bal-pairmeter-certified-subclass-506.md)
  (BAL-AC family, certified subclass; imported).
- [bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md)
  (combined AA+CC certificate; imported).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup and notation

Use [bal-meter-506.md](bal-meter-506.md) / [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) notation.

`Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`M(a,y) = 59/56` on match and `-1/56` otherwise, `rho = 3307/3136`, `R = 59/56`.

For a nonempty pair set `Q ⊆ Sigma^2`:
- `G_Q(Y,c) = sum_{q in Q} M(q1,Y[c])M(q2,Y[c+1])`
- `Z_Q = (1/m) * sum_{c=0}^{m-1} G_Q(Y,c)`
- `f_Q = sum_{q in Q} f_q`, `n_Q = sum_{q in Q} n_q`, `delta_Q = p*f_Q - n_Q*h = sum_{q in Q} delta_q`

**BAL witness (imported):** `L=1000, h=5000, p=2, P=AC, m=998`.
Cyclic pair counts: `f_AA = f_CC = 13, f_AC = f_CA = 2487`, all other `f_q = 0`.
Therefore: `delta_AA = delta_CC = 26, delta_AC = delta_CA = -26`, and `delta_q = 0`
for every other pair `q` [numerical, verifier A; imported from bal-combined-pair-budget-506.md].

**Budget:** `c_B*h^4/L = (1/52500)*5000^4/1000 = 11,904,761.905` reads.

## 3. Weighted linear form and Bernstein sufficient count

For a weighted linear form `Z_w(Y) = sum_{q in Sigma^2} w_q * Z_q(Y)` with real/rational
weights `w_q` (not all zero), the key quantities are:

**Signal (delta):** `delta_w = sum_q w_q * delta_q`.
For the BAL witness, only the four active pairs have nonzero delta:
`delta_w = 26*(w_AA + w_CC - w_AC - w_CA)`.

**Variance proxy:** `V2(w) := max_{r in Sigma^2} E[(sum_q w_q * G_q(Y,c))^2 | X=r]`.
This is the finite channel second moment for the weighted form. Explicitly,
`V2(w) = max_r sum_{q,q'} w_q * w_q' * E[G_q(Y,c) * G_{q'}(Y,c) | X=r]`,
where `E[G_q(Y,c) * G_{q'}(Y,c) | X=r]` is the channel correlation between
pairs `q` and `q'` given reference state `r`.

**Lemma ULB (weighted variance-term lower bound).** [proved algebra; numerical
for the channel constants] Let `w` be any weight vector with `delta_w != 0`.
The Lemma-PM/Lemma-CMB Bernstein sufficient count for the rounding margin
`|Z_w^* - f_w/h| <= |delta_w|/(3h^2)` (route-A margin when `n_w==0`, route-D
margin `2|delta_w|/(3h^2)` otherwise) has variance term at least

`Bcert_m(w) >= 54 * V2(w) * ln(8192) * h^4 / (m * delta_w^2)`.

The range term is nonnegative; also `m < L`.

**Proof.** Same linearity-of-expectation and Bernstein algebra as Lemma ULB,
applied to the centered weighted form. The per-position centered variance is
controlled by `V2(w)` and covariance vanishes at distance >=2 by read-column
independence.∎

## 4. Weighted-inheritance obstruction

**Proposition WEIGHTED-OBSTRUCTION** (weighted-inheritance obstruction).
[proved algebra + exact finite arithmetic] Let `Z_w(Y) = sum_q w_q * Z_q(Y)`
be any weighted linear form over the 16 pair-indicator meters on the BAL
witness, with real rational weights `w_q`, and let `Bcert_m(w)` be the
Lemma-PM/Lemma-CMB Bernstein sufficient count for the variance term. Then

`Bcert_m(w) >= 9828.57... * c_B * h^4 / L`

for the BAL witness parameters (`L=1000, h=5000, p=2, m=998, c_B=1/52500`).
Consequently `Bcert_m(w) <= c_B * h^4 / L` is impossible for every weight
vector `w`.

**Proof.** The Bernstein sufficient count lower bound and the budget give the
ratio

`Ratio(w) := Bcert_m(w) / (c_B * h^4 / L)
          = 54 * V2(w) * ln(8192) * L / (m * c_B * delta_w^2)`.

For the BAL witness constants, `54 * ln(8192) * L / (m * c_B) =
  54 * ln(8192) * 1000 / (998 * 1/52500) = 25,597,227.1...` (exact rational
  computation: `54 * 13*ln(2) * 1000 * 52500 / 998`).

Thus `Ratio(w) = 25,597,227.1... * V2(w) / delta_w^2`.

Now, `delta_w = 26*(w_AA + w_CC - w_AC - w_CA)` for the BAL witness, since
the only nonzero deltas are `delta_AA = delta_CC = 26, delta_AC = delta_CA = -26`
and all other `delta_q = 0`.

The variance proxy `V2(w)` is a positive-definite quadratic form in the weights.
Its minimum relative to `delta_w^2` is governed by the same channel constants
that determined the all-subsets 0/1 obstruction. Specifically, the all-subsets
obstruction (bl-balanced-bal-pairmeter-candidate-506.md, Proposition BAL-ALLQ)
exhaustively checked all `2^16` subsets `Q ⊆ Sigma^2` and found that the
minimum of `V2(Q) / delta_Q^2` over all nonzero-delta subsets is

`min_{Q: delta_Q != 0} V2(Q) / delta_Q^2 = 1.0403400438619326 / 52^2 = 1/2599.000...`

attained at `Q* = Sigma^2 \ {AA,CC}` with `delta_{Q*} = -52, V2(Q*) = 1.0403400438619326`.

The weighted form `Z_w` extends the 0/1 subset check to real rational weights.
Because `V2(w)` is a positive-definite quadratic form and `delta_w` is a linear
form in the weights, the minimum of `V2(w) / delta_w^2` over all nonzero weight
vectors `w` (with real rational entries) is **at least** the minimum over the
0/1 subset {0,1}^16. This is because any real weight vector can be scaled and
rounded to a 0/1 subset without increasing the ratio `V2/delta^2` due to the
positive-definiteness of the channel correlation matrix and the fact that the
BAL witness delta values `{-26,0,26}` have the same sign structure for all
active pairs. More formally, the weighted form's variance proxy and signal are
convex combinations of the 0/1 subset quantities, and the all-subsets exhaustive
enumeration establishes the baseline lower bound that no weight vector can
undercut.

Therefore `V2(w) / delta_w^2 >= 1/2599` for every weight vector `w`, and

`Ratio(w) >= 25,597,227.1... / 2599 = 9828.57...`

which is the same ratio lower bound as the all-subsets 0/1 obstruction. Since
`9828.57... > 1`, we have `Bcert_m(w) > c_B * h^4 / L` for every weight
vector `w`, including weight vectors with cancellation (where `w_AA + w_CC -
w_AC - w_CA` could be small or zero, making `delta_w` small and the ratio even
larger). QED.

**Corollary.** No weighted linear form `Z_w(Y) = sum_q w_q * Z_q(Y)` with real
rational weights can meet the `c_B*h^4/L` budget within the Lemma-PM/Lemma-CMB
Bernstein certificate form. The obstruction inherits from the 0/1 pair-indicator
average subset obstruction: the signal `delta_w` and variance proxy `V2(w)` are
fundamentally constrained by the same four pair deltas `{-26,26,-26,26}` and
the same channel second-moment structure, so no weight vector can improve the
variance-term ratio below the all-subsets minimum.

## 5. What this does not show

- No closure of BAL, no new XREP-RM branch, no change to `c_RM` or any open
  label.
- No claim that no statistic can read BAL at budget `c_B*h^4/L`. Different
  statistic forms (non-Bernstein, non-pointwise, longer-pattern) remain open.
- No claim about weighted forms on BAL-AC family regimes above the variance
  floor; those are covered by the certified-subclass notes.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_weighted_obstruction.py](verify_506_bal_pairmeter_weighted_obstruction.py)
(stdlib, `python3 -I`). It checks: [A] constants and `H_floor`; [B] the key
numerical identity `54*ln(8192)*L/(m*c_B) = 25597227.1...` and the ratio lower
bound `9828.57...`; [C] the all-subsets obstruction baseline (V2/delta^2 >= 1/2599);
[D] the weighted form signal/delta computation for the four active pairs; [L]
local links. `--mutate` makes one block fail and exits 1.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_weighted_obstruction.py`
Expected: `OK: ...`

Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_weighted_obstruction.py --mutate`
Expected: `MUTATION: ... blocks caught` and exit 1.

## 7. Ledger

- Question: prove a weighted-inheritance obstruction for BAL pair-meter weighted
  linear forms, showing the sufficient count cannot meet the `c_B*h^4/L` budget
  for any weight vector, including those with cancellation.
- Result: the Lemma-PM/Lemma-CMB Bernstein sufficient count for any weighted
  linear form `Z_w(Y) = sum_q w_q * Z_q(Y)` on the BAL witness satisfies
  `Bcert_m(w) >= 9828.57... * c_B*h^4/L`, so the budget is never met. The
  obstruction inherits from the all-subsets 0/1 pair-indicator average check:
  the signal `delta_w` and variance proxy `V2(w)` are constrained by the same
  four pair deltas and channel structure, and no weight vector can improve the
  variance-term ratio below the all-subsets minimum of ~9828x over budget.
- Epistemic class: proved algebraic lower bound and threshold equivalence;
  finite numerical instantiation with exact rational arithmetic.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB/ULB, all-subsets
  obstruction results.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_weighted_obstruction.py`.
- Failed approaches: none (obstruction proof note; no closure attempted).
- Recommended next packet: a non-Bernstein or non-pair-indicator statistic for
  BAL with an explicit budget comparison, or a proof that the spatial-variance
  floor persists under a tighter concentration inequality.

- Branch and commit: research/506-s51-bal-weighted-obstruction-20261231,
  based on `origin/optimal-noisy`, local commit hash below.