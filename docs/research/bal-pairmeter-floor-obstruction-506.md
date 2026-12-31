# BAL pair-meter Bernstein certificate: variance-floor obstruction and threshold (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (sharp obstruction + certified threshold
condition). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the XREP-RM balanced-letter dominant-run witness family
([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)),
not the B=L balanced-equal-composition residual of
[bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md).

## 0. Question

[bal-meter-506.md](bal-meter-506.md) certifies BAL in principle by the
route-A pair `AA` but records an explicit Bernstein count far above the
`c_B h^4/L` budget. [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md)
drops the nonnegative variance-floor and range terms and gives the
signal-side lower bound `Bpair(Q) >= 54*V2(Q)*ln(8192)*h^4/(L*f_Q^2)`.
This note isolates the dropped **variance-floor term**: it is independent of
the pair signal and already makes the Lemma-PM/Lemma-CMB Bernstein certificate
infeasible on an explicit parameter range. The complement is an explicit
certified threshold condition (a certified subclass condition, not a closure).

## 1. Sources

- [bal-meter-506.md](bal-meter-506.md) / [bal-meter-506-review.md](bal-meter-506-review.md)
  (Lemma PM, Proposition BAL-PM/BAL-OB; audit PASS with repair R-BALM-1).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CPU/CMB, Proposition BLB, combined-pair budget comparison).
- [bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md)
  (BAL/TWO/HIGH-P residual synthesis).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM / Lemma CMB notation [imported]. Fix
`rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `p>=1`,
`m = p*floor((L-1)/p)`, and `L>=2`, `h>L`. For a route-A pair set `Q`
(`n_{j,q}=0` on every run class, `f_Q>=1`), Lemma CMB gives the Bernstein
sufficient count
`Bpair(Q) := ceil((54*V2(Q)*h^4/(m*f_Q^2) + 18*h^3/m + 2*(|Q|*R^2+1)*h^2/f_Q) * ln(8192))`
for `|Z_Q^ - f_Q/h| <= f_Q/(3h^2)` at failure probability `<=2^{-12}`.
The three terms are, in order: the channel-variance term, the spatial-variance
term (`V_Q <= f_Q^2/(h*m)`, whose `f_Q^2` cancels), and the range term.
[proved by Lemma CMB / Bernstein algebra; imported]

## 3. Variance-floor obstruction

**Proposition VFO (variance-floor obstruction).** [proved algebra + finite
arithmetic] Let `Q` be any route-A pair set with `f_Q>=1`, and let `Bpair(Q)`
be the Lemma-CMB Bernstein sufficient count. Then
`Bpair(Q) >= 18*ln(8192) * h^3 / m`.
Consequently `Bpair(Q) <= c_B*h^4/L` is impossible whenever
`18*ln(8192) * h^3 / m > c_B*h^4/L`, equivalently
`h < H_floor(L,p) := 18*ln(8192) * L / (m * c_B)`.
Since `m <= L-1 < L`, a sufficient simpler condition is
`h <= 18*ln(8192) / c_B = 8,515,313.11...`.

*Proof.* Drop the two nonnegative terms `54*V2(Q)*h^4/(m*f_Q^2)` and
`2*(|Q|*R^2+1)*h^2/f_Q` from `Bpair(Q)`. The remaining floor term is
independent of `Q` and `f_Q`. Compare with `c_B*h^4/L` and rearrange (all
factors positive). The simplified bound uses `L/m > 1`. QED.

**Numeric instantiation (BAL witness parameters).** [numerical] For
`L=1000, p=2, m=998, h=5000, c_B=1/52500`:
`H_floor(1000,2) = 18*ln(8192)*1000/(998*1/52500) = 8,532,377.87...`,
so the floor condition fails by the factor
`H_floor/h = 1,706.48...` (equivalently the floor term alone is
`18*ln(8192)*h^3/m = 20,315,185,402` reads, `1,706.48...` times the budget
`c_B*h^4/L = 11,904,761.90...`). This is independent of `f_Q` and therefore
applies to every route-A pair or combined pair set, including
`AA`, `CC`, `AA+CC`, and the whole BAL absent-pair family. [finite arithmetic,
verifier A-C]

## 4. Certified threshold condition (subclass, not closure)

**Corollary CT (certified pair-meter subclass condition).** [proved algebraic
condition; not an existence claim] Fix `L,p,h` and a route-A pair set `Q` with
`f_Q>=1`. The Lemma-CMB Bernstein certificate proves `|Z_Q^ - f_Q/h| <= f_Q/(3h^2)`
within budget `c_B*h^4/L` at failure probability `<=2^{-12}` if and only if
both
(i) the floor condition `h >= H_floor(L,p)` holds (equivalently
`18*ln(8192)*h^3/m <= c_B*h^4/L`), and
(ii) the signal/range condition
`54*V2(Q)*h^4/(m*f_Q^2) + 2*(|Q|*R^2+1)*h^2/f_Q <= c_B*h^4/(L*ln(8192)) - 18*h^3/m`
holds.
In particular, for a singleton route-A pair and using `V2({q})=rho^2`, (ii)
requires `f_q` large enough to satisfy the resulting quadratic-in-`1/f_q`
inequality. This certifies exactly those route-A instances satisfying (i)-(ii);
it does not certify any instance failing (i) or (ii), and it does not close
BAL, R_BAL, XREP-RM, or M2.

For the BAL witness (`h=5000 < H_floor(1000,2)`), condition (i) fails, so no
route-A Lemma-CMB Bernstein certificate exists regardless of which absent pair
set is used. [numerical]

## 5. What this does not show

- No closure of BAL, no new XREP-RM branch, no change to `c_RM` or any open
  label.
- No claim that no statistic can read BAL at budget `c_B*h^4/L`.
- No claim that the Bernstein bound is tight for the actual random variable;
  the obstruction is for the Lemma-CMB Bernstein certificate form.
- No claim about route-D floor terms beyond the same Bernstein algebra (route D
  has the same variance decomposition shape; this note states the route-A form
  only).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_floor_obstruction.py](verify_506_bal_pairmeter_floor_obstruction.py)
(stdlib, `python3 -I`). It checks: [A] constants and `H_floor`; [B] floor-term
dominance for BAL parameters; [C] the combined lower bound implies budget
failure for BAL route-A candidates; [D] the certified-threshold algebra
(positive synthetic case where (i)-(ii) hold, negative case where (i) fails);
[L] local links. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one explicit certified BAL subclass/family or sharp
  obstruction for the BAL pair meter in XREP-RM / BL-balanced residual (#506
  M2).
- Result: the Lemma-CMB Bernstein certificate has a signal-independent
  variance-floor term `18*ln(8192)*h^3/m`, so it is infeasible whenever
  `h < H_floor(L,p)=18*ln(8192)*L/(m*c_B)` (about `8.53 x 10^6` for
  `L=1000,p=2`); for BAL (`h=5000`) this is `1706.48x` over budget before
  signal. The complement gives an explicit certified threshold condition
  (i)-(ii) for route-A instances; no such BAL-parameter instance satisfies (i).
- Epistemic class: proved algebraic lower bound and threshold equivalence;
  finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_floor_obstruction.py`.
- Failed approaches: none (obstruction/certification-threshold note; no
  closure attempted).
- Recommended next packet: a non-Bernstein or non-pair-indicator statistic for
  BAL with an explicit budget comparison, or a proof that the spatial-variance
  floor persists under a tighter concentration inequality.
