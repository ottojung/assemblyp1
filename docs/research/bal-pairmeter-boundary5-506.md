# BAL pair-meter boundary 5: full pair-indicator family exhaustion (M2)

**Status.** Exact small checked boundary step (finite exhaustion + formula
clarification). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter boundary below is in scope.

## 0. Question

[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) evaluated
six natural Lemma-PM pair-meter candidates on BAL and proved a route-A
leading-term lower bound (`f_Q >= 5055` needed). It left open (i) the full
Lemma-CMB pair-indicator-average family over all pair-sets
`Q subseteq {A,C,G,T}^2`, including the actual Lemma-CPU complement indicator
`1 - G_{AA} - G_{CC}` (a 14-pair indicator, not the same as `G_{AC}+G_{CA}`),
and (ii) the route-D/mixed precision form for route-A sets.

This note gives that boundary: a PM(6)-uniform Bernstein sufficient count is
defined for every `Q` with `delta_Q != 0`, and a finite exhaustion over all
`2^16 - 1 = 65535` nonempty pair-sets on the BAL witness certifies that every
nonzero-delta set fails the `c_B*h^4/L` budget. This is a fail-closed
obstruction for the Lemma-CMB pair-indicator-average family on BAL, not a
general lower bound and not a closure claim.

## 1. Sources

- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (six
  candidates, route-A lower bound).
- [bal-meter-506.md](bal-meter-506.md), [bal-meter-506-review.md](bal-meter-506-review.md)
  (Lemma PM/Proposition BAL-PM; audit PASS with R-BALM-1).
- [bal-meter-pair-506.md](bal-meter-pair-506.md) (pair-meter mean/cost form).
- [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md)
  (balanced-pair algebraic obstruction; different mechanism).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 2. Setup

Use BAL (`L=1000, h=5000, p=2, P=AC, m=998`) as in
[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) §2:
`S=(AC)^2475 + tail`, `tail` 25 `A`s and 25 `C`s shuffled by
`Random(50656)`, `f_AA=f_CC=13`, `f_AC=f_CA=2487`, others 0,
`delta_AA=delta_CC=26`, `delta_AC=delta_CA=-26`, others 0. [numerical, A]

For a pair-set `Q`, let `G_Q = sum_{q in Q} G_q`, `f_Q=sum_{q in Q}f_q`,
`n_Q=sum_{q in Q}n_q`, `delta_Q = p*f_Q - n_Q*h = sum_{q in Q}delta_q`.
Lemma CPU gives `G_Q + G_{Q^c}=1` and `delta_{Q^c}=-delta_Q` for the actual
complement `Q^c={A,C,G,T}^2 \ Q`. [proved]

## 3. PM(6)-uniform precision (small clarification)

Lemma PM(6) (bal-meter-506.md) applies whenever `J=1`, `delta_q != 0`,
`p <= h/4`, and `m*V_q <= delta_q^2`: it gives `|h_hat-h| <= 4p/11 < p/2` when
`|z_hat - f_q/h| <= |delta_q|/(3h^2)`, using
`h_hat := delta_q/(p*z_hat-n_q)`. For a route-A pair (`n_q=0`,
`delta_q=p*f_q`) this is the same estimator `h_hat=f_q/z_hat` as PM(5), but
with the looser (hence sufficient) precision `|delta_q|/(3h^2)=p*f_q/(3h^2)`
rather than PM(5)'s `f_q/(3h^2)`. Therefore the PM(6) precision is uniform for
every `Q` with `delta_Q != 0` (route A or route D or mixed), after checking
the route-D spatial condition `m*V_sp(Q) <= delta_Q^2`. [proved algebraically;
this is a specialization of audited Lemma PM, not a new statistic]

*Consequence for prior route-A numbers.* The conservative PM(5) route-A
Bernstein count is `p^2 = 4` times the PM(6)-uniform count for BAL (`p=2`),
because `e` enters as `1/e^2`. For AA this is
`2,025,514,118,961` (PM5, as in bal-meter-506/bal-combined-pair-budget-506)
versus `505,355,862,361` (PM6-uniform). The boundary below uses the less
conservative PM(6)-uniform form.

## 4. PM(6)-uniform Bernstein sufficient count

For `delta_Q != 0`, `e := |delta_Q|/(3*h^2)`,
`V2(Q) := max_{r in {A,C,G,T}^2} E[G_Q(Y,c)^2 | S[s+c,s+c+2)=r]`,
`V_sp(Q) := (1/h) sum_s (cnt_Q(s,m)/m - f_Q/h)^2`,
`sigma2(Q) := 3*V2(Q)/m + V_sp(Q)`, and centered range
`Rrange(Q) := |Q|*R^2+1` (`R=59/56`), Bernstein gives
`Bpair(Q) := ceil((2*sigma2(Q) + 2*Rrange(Q)*e/3) / e^2 * ln(8192))`
as sufficient for `|Z_Q^ - E Z_Q| <= e` with failure probability `<=2^{-12}`.
[proved by the same argument as Lemma PM/CMB]

**Leading-term lower bound (route-A or route-D).** Dropping the nonnegative
`V_sp` and range terms and using `m < L`,
`Bpair(Q) >= 54 * V2(Q) * ln(8192) * h^4 / (L * delta_Q^2)` for every
`Q` with `delta_Q != 0`. [proved algebra]

## 5. BAL finite exhaustion (all pair-sets)

On BAL, `delta_Q in {-52,-26,0,26,52}` for all `2^16` subsets (only
AA,CC,AC,CA carry nonzero delta). The spatial variance depends only on the
signal-pair subset `Q ∩ {AA,CC,AC,CA}` because the other 12 pairs never occur
in BAL (`cnt_q(s,m)=0`). [numerical/finite]

Finite exhaustion over all `65535` nonempty pair-sets gives [numerical,
verifier D]:

| class | count | min PM(6)-uniform `Bpair` | minimizer | `delta` | `V2` | `V_sp` |
|---|---:|---:|---|---:|---:|---:|
| `|delta|=26` | 20480 | 464,013,454,274 | complement of `{CC}` (15 pairs) | -26 | 1.019840 | 2.65640e-5 |
| `|delta|=52` | 20480 | 121,379,440,402 | complement of `{AC,CA}` (14 pairs) | +52 | 1.040340 | 1.065571e-4 |
| `delta=0` | 24575 | no signal | -- | 0 | -- | -- |

Global nonzero-delta minimum: `121,379,440,402` (ratio `10,195.87` over
`c_B*h^4/L = 11,904,761.905`). The symmetric complement of `{AA,CC}` attains
the same minimum (`delta=-52`, same `V2/V_sp`, larger range but range term is
negligible).

Actual CPU complement indicator `Qcomp = {A,C,G,T}^2 \\ {AA,CC}` (14 pairs,
indicator `1-G_AA-G_CC`): `delta=-52`, `V2=1.040340`, `V_sp=1.065571e-4`,
`Bpair = 121,379,440,402`. It has the same signal and spatial variance as the
run-word set `{AC,CA}` but a smaller `V2` (1.040340 vs 1.113044) and a larger
range term; the `V2` improvement dominates, making it slightly better than
`AC+CA` (`129,457,430,021`) and much better than `AA+CC`
(`129,457,430,021` under PM6-uniform; `522,109,840,041` under conservative
PM5 route-A form). It is still `10,196` times the budget. [numerical, B/D]

Selected PM(6)-uniform values: `AA 505,355,862,361`; `AC 505,311,898,441`;
`AA+CC 129,457,430,021`; `AC+CA 129,457,430,021`; `comp(AA,CC) 121,379,440,402`.

## 6. Boundary statement

**Proposition BAL-B5 (BAL pair-indicator family boundary).** [finite-checked on
BAL; algebraic lower-bound form proved]

On the BAL witness, for every pair-set `Q subseteq {A,C,G,T}^2` either
`delta_Q = 0` (no PM(6)-uniform length signal) or the PM(6)-uniform Bernstein
sufficient count satisfies
`Bpair(Q) >= 121,379,440,402 > 10,195 * c_B*h^4/L`.
Equivalently, no Lemma-CMB/PM(6)-uniform pair-indicator-average certificate
meets the `c_B*h^4/L` budget on BAL.

*Scope.* This rules out the full pair-indicator-average family on BAL under
the PM(6)-uniform Bernstein certificate (including all route-A, route-D, mixed
and actual CPU-complement indicators). It does **not** rule out a different
statistic, a different variance/range bound, a non-Bernstein argument, a
different precision target, a longer-pattern meter, or any non-pair-indicator
method. It is one-witness finite evidence, not a general theorem.

## 7. Verifier

[verify_506_bal_pairmeter_boundary5.py](verify_506_bal_pairmeter_boundary5.py)
(stdlib, `python3 -I`). Blocks: [A] BAL/counts/deltas; [B] partition/complement
identity (`1-G_AA-G_CC`); [C] PM(6)-uniform lower-bound formula and delta range;
[D] full exhaustion over 65535 sets with selected candidates; [E] budget
boundary; [L] local links. `--mutate` catches five mutations.

## 8. Ledger

- Question: is there any Lemma-CMB pair-indicator-average certificate on BAL
  (including the actual CPU complement indicator and PM(6)-uniform route-A
  precision) that meets `c_B*h^4/L`?
- Result: no. Finite exhaustion over all 65535 nonempty pair-sets gives global
  nonzero-delta min `Bpair = 121,379,440,402` at the 14-pair complement of
  `{AC,CA}` (delta 52), ratio `10,196` over budget; delta-0 sets give no PM(6)
  signal. PM(6) gives a uniform precision for route-A/route-D/mixed sets and
  makes route-A counts 4x less conservative than the PM(5) route-A formula.
- Epistemic class: proved algebraic identities/lower-bound form; numerical
  finite witness arithmetic and exhaustive search over 65535 pair-sets.
- Assumptions: scope lock of #506 M2; imported Lemma PM/BAL witness; BAL is the
  single checked witness.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary5.py`.
- Failed approaches: all 40960 nonzero-delta pair-indicator-average candidates
  on BAL (PM6-uniform Bernstein) are budget-obstructed.
- Recommended next packet: a non-pair-indicator or non-Bernstein statistic for
  BAL with an explicit budget comparison (or a general proof that pair-indicator
  averages are budget-obstructed beyond this witness).
- Branch/commit: see final ledger.
