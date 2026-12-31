# BAL pair-meter boundary4: exhaustive pair-set Bernstein budget boundary on BAL (#506, M2)

**Status.** Exact small checked step (exhaustive finite boundary / fail-closed
obstruction). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter gap below is in scope.

## 0. Question

[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) gives a
leading-term budget obstruction for BAL route-A pair combinations and checks
named route-A/route-D candidates (AA, CC, AA+CC, AC, CA, AC+CA). It leaves open
the full pair-set boundary: is there any nonempty contiguous-pair set
`Q ⊆ {A,C,G,T}^2` for which the Lemma-PM / Lemma-CMB Bernstein certificate
meets the `c_B*h^4/L` budget on the BAL witness?

This note gives the exhaustive fail-closed boundary. It does not give a new
statistic and does not close BAL.

## 1. Sources

- [bal-meter-506.md](bal-meter-506.md) and
  [bal-meter-506-review.md](bal-meter-506-review.md) (Lemma PM; Proposition
  BAL-PM/BAL-OB; audit PASS with repair R-BALM-1).
- [bal-meter-pair-506.md](bal-meter-pair-506.md) (pair meter mean/variance/cost
  specialization).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (named
  candidate comparison and route-A leading-term bound).
- [bal-two-meters-506.md](bal-two-meters-506.md) (BAL/TWO residual synthesis).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM / Lemma CMB notation [imported, audited at stated scope]. For the
BAL witness (`L=1000, h=5000, p=2, P=AC, m=998`, tail 25 A + 25 C shuffled by
`Random(50656)`) the cyclic pair counts are `f_AA=f_CC=13, f_AC=f_CA=2487`,
others 0, and run-word phase counts are `n_AC=n_CA=1`, others 0. For a nonempty
pair set `Q` define

`f_Q := sum_{q in Q} f_q`, `n_Q := sum_{q in Q} n_q`,
`delta_Q := p*f_Q - n_Q*h = 2*f_Q - 5000*n_Q`,
`G_Q(Y,c) := sum_{q in Q} M(q1,Y[c])M(q2,Y[c+1])`,
`Z_Q := (1/m) sum_{c=0}^{m-1} G_Q(Y,c)`.

Constants: `rho=3307/3136`, `R=59/56`, `c_B=1/52500`,
`budget = c_B*h^4/L = 11,904,761.904...`.

The centered Bernoulli/read range bound is
`|G_Q - E G_Q| <= |Q|*R^2 + 1` (triangle inequality, since
`|M| <= R` and `|E G_Q| <= 1`). The channel second moment is
`V2(Q) := max_{r in {A,C,G,T}^2} E[G_Q(Y,c)^2 | S[s+c,s+c+2)=r]`, a finite
exact channel calculation.

## 3. Exhaustive boundary (BAL witness)

**Proposition BAL-PB4 (exhaustive pair-set Bernstein boundary on BAL).**
[finite-checked / proved algebraic form]

Let `Q ⊆ {A,C,G,T}^2` be nonempty. On the BAL witness above:

1. *(Balanced fail-closed.)* If `delta_Q == 0`, then `p*E Z_Q - n_Q = delta_Q/h = 0`
   and the Lemma-PM/CMB pair-indicator-average length signal is zero for this
   `Q`; route D is inapplicable and route A is inapplicable unless `n_Q==0` and
   `f_Q==0` (impossible for nonzero count on this witness except empty effect).
   Exhaustively, 24575 of the 65535 nonempty pair sets are balanced
   (`delta_Q==0`).

2. *(Unbalanced route-D Bernstein lower bound.)* If `delta_Q != 0`, then the
   route-D precision target `|z_hat - f_Q/h| <= |delta_Q|/(3h^2)` has Bernstein
   lower bound (dropping the nonnegative spatial-variance term `V_Q >= 0`)
   `B_D^lb(Q) = (54*V2(Q)*h^4/(m*delta_Q^2) + 2*(|Q|*R^2+1)*h^2/|delta_Q|) * ln(8192)`.
   This is a lower bound on the Lemma-PM/CMB Bernstein sufficient count for that
   precision target (the actual sufficient count is larger by the omitted
   `V_Q`/range refinement). Any route-D certificate also requires the spatial
   condition `m*V_Q <= delta_Q^2`; failure of that condition is a separate
   fail-closed obstruction. Exhaustively, all 40960 unbalanced nonempty sets
   satisfy `B_D^lb(Q) >= 117,384,623,737.72` and
   `B_D^lb(Q) / budget >= 9,860.31`.

3. *(Global minimizer in this boundary.)* The minimum of `B_D^lb(Q)` over all
   unbalanced `Q` is attained at `Q* = {AC,AG,AT,CA,CG,CT,GA,GC,GG,GT,TA,TC,TG,TT}`
   (all pairs except `AA,CC`), with
   `|Q*|=14, f_{Q*}=4974, n_{Q*}=2, delta_{Q*}=-52, V2(Q*)=1.040340043862`,
   `B_D^lb(Q*) = 117,384,623,737.72`, ratio `9,860.31` to budget.
   The complementary run-word set `{AC,CA}` has the same delta magnitude
   (`delta=-52`) but larger V2/range in this lower bound:
   `B_D^lb({AC,CA}) = 125,462,613,357.14` (ratio `10,538.89`), below the full
   sufficient count `129,457,430,021` recorded in
   [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) because
   `V_{AC,CA}` is omitted here.

4. *(Route-A certified counts for route-A-eligible sets.)* For the 16383
   nonempty sets with `n_Q==0` (subsets of the 14 run-word-absent pairs),
   route A applies with the proved spatial bound `V_Q <= f_Q^2/(h*m)`; the
   Lemma-CMB route-A sufficient count is
   `B_A(Q) = ceil((54*V2(Q)*h^4/(m*f_Q^2) + 18*h^3/m + 2*(|Q|*R^2+1)*h^2/f_Q) * ln(8192))`.
   Exhaustively, `min_{n_Q==0,f_Q>0} B_A(Q) = 489,567,060,899.47` at
   `Q = {AA,AG,AT,CC,CG,CT,GA,GC,GG,GT,TA,TC,TG,TT}` (`f_Q=26, delta_Q=52,
   V2=1.040340043862`), ratio `41,123.64` to budget. The named candidates are
   consistent: `B_A(AA)=B_A(CC)=2,025,514,118,961`,
   `B_A(AA+CC)=522,109,840,041`.

*Proof/verification status.* Items (1)-(4) are finite exhaustive computations
on the fixed BAL witness (65535 pair sets) together with the proved Lemma-PM
mean identity, Lemma-CMB variance/range form, and the route-A spatial bound.
The V2(Q) values are exact finite channel expectations (16 true-pair x 16
read-pair sums). The lower bound in (2) is algebraic (drops `V_Q>=0`). No
asymptotic estimate is used. [finite-checked + proved algebraic form]

## 4. Meaning / fail-closed boundary

This is a fail-closed obstruction for the **Lemma-PM / Lemma-CMB
pair-indicator-average certificate family** on BAL:

- balanced pair sets: no length signal;
- unbalanced pair sets: every Bernstein certificate of this form is at least
  9860x over the `c_B*h^4/L` budget even before adding spatial variance.

It does **not** rule out a different statistic (non-pair-indicator, nonlinear,
multi-read, graph-certificate, or using the full read string), a different
variance argument, or a different proof target. It is specific to the BAL
witness parameters and this certificate family.

## 5. Verifier

[verify_506_bal_pairmeter_boundary4.py](verify_506_bal_pairmeter_boundary4.py)
(stdlib, `python3 -I`). It checks: [A] BAL construction/pair counts/deltas,
[B] inverse-channel/partition identities, [C] exhaustive classification of all
65535 nonempty pair sets (delta, V2, route-D lower bound, route-A sufficient
count where applicable), [D] boundary minima and named-candidate consistency
with [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md),
[E] local links. `--mutate` makes one block fail and exits 1.

Run:
`python3 -I docs/research/verify_506_bal_pairmeter_boundary4.py`

## 6. Ledger

- Question: is there any contiguous-pair set Q for which the Lemma-PM/CMB
  Bernstein certificate meets the `c_B*h^4/L` budget on BAL?
- Result: exhaustive fail-closed boundary on BAL (65535 nonempty Q). Balanced:
  24575 sets, no signal. Unbalanced: 40960 sets, every route-D Bernstein lower
  bound is >= 117,384,623,737.72 (>= 9860.31 x budget), minimum at the 14-pair
  complement of {AA,CC} (delta -52). Route-A-eligible minimum sufficient count
  is 489,567,060,899.47. Named candidates match the previous note.
- Epistemic class: finite-checked exhaustive witness computation + proved
  algebraic lower-bound form.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB; BAL witness
  construction as in existing notes.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary4.py`
  (OK, `--mutate` catches all 5 blocks).
- Failed approaches: no closure attempt; no new statistic.
- Recommended next packet: a non-pair-indicator-average statistic for BAL (or a
  proof that a broader natural class has the same leading obstruction), with an
  explicit budget comparison; keep separate from TWO/SHADOW/HIGH-P.
- Branch and commit: see final response (this packet).
