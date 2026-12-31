# BAL pair-indicator-average all-subsets budget obstruction on the BAL witness (#506 M2)

**Status.** Exact small checked obstruction/witness note. No closure claim for
milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter candidate question below is in scope.

## 0. Question

[bal-meter-pair-506.md](bal-meter-pair-506.md) gives the observed/read pair
meter `Z_q` (pair `q`, [proved] mean `E Z_q = f_q/h`, `O(L)` per read).
[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) compares the
natural Lemma-PM pair-meter candidates on the BAL witness and proves a
route-A leading-term Bernstein-certificate lower bound
`Bpair(Q) >= 54*V2(Q)*ln(8192)*h^4/(L*f_Q^2)` for route-A pair sets, with
best natural candidate `AC+CA` still 10,874 times the `c_B*h^4/L` budget.

This note extends that candidate check to **every** pair-indicator-average
subset `Q ⊆ Sigma^2` (all 2^16 subsets, including mixed route-A/route-D
subsets and subsets containing zero-signal pairs). It gives an explicit
all-subsets obstruction/witness: no Lemma-PM/Lemma-CMB Bernstein certificate
of this pair-indicator-average form meets the `c_B*h^4/L` budget on the BAL
witness. This is an obstruction to this certificate family only.

## 1. Sources

- [bal-meter-pair-506.md](bal-meter-pair-506.md) (pair meter, mean identity,
  balanced/unbalanced condition, cost).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (BAL
  combined-pair budget obstruction, route-A lower bound).
- [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md)
  (simple-cycle/balanced-pair algebraic obstruction; different mechanism).
- [bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md)
  (meters synthesis).
- [bl-balanced-mapv3-status-506.md](bl-balanced-mapv3-status-506.md) (status;
  BAL remains open).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM / Proposition BAL-PM/BAL-OB;
  imported).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use [bal-meter-pair-506.md](bal-meter-pair-506.md) / [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) notation.
`Sigma={A,C,G,T}`, `epsilon=1/20`,
`M(w,y)=59/56` on match and `-1/56` otherwise, `rho=3307/3136`, `R=59/56`.
For a nonempty pair set `Q ⊆ Sigma^2`,
`G_Q(Y,c)=sum_{q in Q} M(q1,Y[c])M(q2,Y[c+1])`,
`Z_Q=(1/m)sum_{c=0}^{m-1} G_Q(Y,c)`,
`f_Q=sum_{q in Q} f_q`, `n_Q=sum_{q in Q} n_q`,
`delta_Q=p*f_Q-n_Q*h=sum_{q in Q} delta_q`.

BAL witness (imported): `L=1000, h=5000, p=2, P=AC, m=998`,
`S=(AC)^2475 + tail` where tail is 25 `A`s and 25 `C`s shuffled by
`Random(50656)`. Cyclic pair counts are
`f_AA=f_CC=13`, `f_AC=f_CA=2487`, others 0; run-word counts are
`n_AC=n_CA=1`, others 0. Therefore
`delta_AA=delta_CC=26`, `delta_AC=delta_CA=-26`, and `delta_q=0` for every
other pair `q` [numerical, verifier A; imported from bal-combined-pair-budget-506.md].

Budget: `c_B*h^4/L = (1/52500)*5000^4/1000 = 11,904,761.905` reads.

## 3. Unified Bernstein-certificate lower bound

**Lemma CPU (partition of unity).** [proved] For every symbol pair `(y1,y2)`,
`sum_{a,b in Sigma} M(a,y1)M(b,y2)=1`; hence `G_Q + G_{Q^c}=1`,
`Z_Q+Z_{Q^c}=1`, `delta_Q=-delta_{Q^c}`. (Same as
[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) Lemma CPU.)

**Lemma ULB (unified route-A/route-D variance-term lower bound).** [proved
algebra; numerical for the channel constants] Let `Q ⊆ Sigma^2` with
`delta_Q != 0` and let `V2(Q):=max_{r in Sigma^2} E[G_Q(Y,c)^2 | X=r]` be the
finite channel second moment. The Lemma-PM/Lemma-CMB Bernstein sufficient
count for the rounding margin `|Z_Q^ - f_Q/h| <= |delta_Q|/(3h^2)` (the
route-D margin of Lemma PM(6), which specializes to the route-A margin
`p*f_Q/(3h^2)` when `n_Q==0` because `delta_Q=p*f_Q`) is at least its
variance term
`Bcert(Q) >= 54 * V2(Q) * ln(8192) * h^4 / (m * delta_Q^2)
          >= 54 * V2(Q) * ln(8192) * h^4 / (L * delta_Q^2)`.

*Proof.* The mean identity `E Z_Q=f_Q/h` is the same linearity-of-expectation
argument as Lemma PM(1)/Lemma CMB. The per-position centered variance is
controlled by `V2(Q)` and the covariance is zero at distance >=2 by read-column
independence (Lemma PM / Lemma CMB). Bernstein's inequality therefore gives a
sufficient count whose variance term is
`2 * (3*V2(Q)/m) * (3h^2/|delta_Q|)^2 * ln(8192)
 = 54*V2(Q)*ln(8192)*h^4/(m*delta_Q^2)`.
The range term is nonnegative; also `m < L`. The estimator margin is the
same algebra as Lemma PM(6): for `delta_Q != 0`,
`h = delta_Q/(p*f_Q/h - n_Q)` and `h_hat = delta_Q/(p*z-n_Q)` gives
`|h_hat-h| < p/2` whenever `|z-f_Q/h| <= |delta_Q|/(3h^2)` and `p <= h/4`.
When `n_Q==0` (route A), `delta_Q=p*f_Q` and this is exactly the route-A
margin `p*f_Q/(3h^2)`. ∎

**Lemma BLIND (zero-delta blindness).** [proved] If `delta_Q==0`, then
`p*f_Q=n_Q*h` and `E Z_Q=f_Q/h=n_Q/p`, which is the run-word proportion and is
independent of the winding/length `h` on the same graph data. In particular a
zero-delta pair-indicator average carries no length signal for the BAL/`J=1`
run decomposition. [finite-checked on all 2^16 BAL subsets, verifier E]

## 4. BAL all-subsets obstruction

**Proposition BAL-ALLQ (all-subsets pair-indicator budget obstruction).**
[finite-checked exhaustive on the BAL witness; algebraic reduction by Lemma ULB]

For the BAL witness, over all `2^16` subsets `Q ⊆ Sigma^2`:

1. `delta_Q in {-52,-26,0,26,52}` and `max_{Q} |delta_Q| = 52`.
2. The zero-delta subsets are exactly those with `p*f_Q=n_Q*h` (blind by
   Lemma BLIND); the all-four set `{AA,CC,AC,CA}` is zero-delta.
3. For every subset with `delta_Q != 0`, the Lemma-ULB variance-term lower
   bound satisfies
   `Bcert_m(Q) := 54*V2(Q)*ln(8192)*h^4/(m*delta_Q^2) >= 117,241,314,011`
   reads (and `Bcert_L(Q) := 54*V2(Q)*ln(8192)*h^4/(L*delta_Q^2) >= 117,006,831,383`),
   i.e. at least `9,848.27` times the `c_B*h^4/L` budget.
4. The minimum (best/closest) ratio over all `delta_Q != 0` subsets is
   attained at `Q* = Sigma^2 \ {AA,CC}` (the 14-pair complement of the two
   route-A absent pairs), with
   `delta_{Q*}=-52`, `V2(Q*)=1.0403400438619326`,
   `Bcert_m(Q*)=117,241,314,011` (using `m`) and
   `Bcert_L(Q*)=117,006,831,383` (using `L`), i.e. ratios
   `9,848.27` and `9,828.57` to budget respectively.
5. The previously best natural candidate `AC+CA` has ratio `10,536.52`
   (`V2=1.1130441254945858`, `delta=-52`), which is worse (larger) than
   `Q*` because `Q*` has the same `delta` magnitude but smaller `V2`.

*Witness/check.* Exhaustive enumeration over all 65536 subsets (verifier D,F)
computes `delta_Q`, `V2(Q)`, and the bound. The best subset is exactly the
14-pair complement; all other nonzero-delta subsets have larger ratio.

## 5. Meaning and remaining gap

This extends the BAL pair-meter candidate by closing the "try another pair
subset / combined pair-indicator average" branch of the Lemma-PM/Lemma-CMB
Bernstein-certificate family on the BAL witness: no subset `Q` makes the
pair-indicator-average certificate budget-feasible. The obstruction is a
signal-size + certificate-form obstruction:
`|delta_Q| <= 52` on BAL while the variance-term budget threshold requires
`|delta_Q| >= sqrt(54*V2(Q)*ln(8192)/c_B) >= 5104.2` in the smallest-`V2`
nonzero-delta case (`V2 >= 1.01984` over all nonzero-delta subsets, verifier D);
equivalently the best ratio over all nonzero-delta subsets is `9,848.27`
(attained at `Q*`, `V2(Q*)=1.04034`, `|delta_{Q*}|=52`; threshold `5155.2`
at `Q*`).

The remaining gap is therefore not "which pair subset?" but "which different
statistic/certificate?": a budget-feasible BAL route would need either a
different signal shape not proportional to pair-count delta, or a non-Bernstein
/ non-pointwise certificate, or a statistic using more than one-position-pair
information in a way not captured by this average. A weighted linear form over
pair indicators is not ruled out by this subset check (weights other than 0/1
change the signal/variance tradeoff) except through the same delta-magnitude
issue when the signal remains a linear combination of the same four deltas.

## 6. What this does not show

- No closure of BAL, no new XREP-RM branch, no change to `c_RM`.
- No claim that no statistic can read BAL at budget `c_B*h^4/L`.
- No claim about other BAL-like witnesses except through the same formula.
- No claim about weighted non-0/1 pair linear forms, longer-`r` meters, or
  non-Bernstein certificates.
- No Lean proof. No milestone-2 completion claim.

## 7. Verifier

[verify_506_bl_balanced_bal_pairmeter_candidate.py](verify_506_bl_balanced_bal_pairmeter_candidate.py)
(stdlib, `python3 -I`). It checks: [A] BAL pair counts/deltas/budget; [B]
partition-of-unity identity and complement delta; [C] unified formula sanity
(route-A/route-D singleton agreement); [D] exhaustive 2^16-subset obstruction
and best-candidate identification; [E] zero-delta blindness identity; [F]
max |delta_Q| = 52; [L] local links. `--mutate` flips one checked claim per
block and expects every block to catch it.

## 8. Ledger

- Question: can any pair-indicator-average subset `Q ⊆ Sigma^2` give a
  budget-feasible Lemma-PM/Lemma-CMB Bernstein certificate on the BAL witness?
- Result: no. Over all 2^16 subsets, `max |delta_Q|=52`; every nonzero-delta
  subset has Bernstein variance-term lower bound at least 9,848 times
  `c_B*h^4/L` (best: the 14-pair complement of `{AA,CC}`, ratio 9,848.27,
  `delta=-52`, `V2=1.04034`). Zero-delta subsets are blind (`E Z_Q=n_Q/p`).
- Epistemic class: proved algebraic identities/lower-bound form; finite
  exhaustive numerical witness arithmetic on the BAL instance and all 2^16
  subsets.
- Assumptions: scope lock of #506 M2; imported Lemma PM/BAL witness.
- Evidence: this note,
  `python3 -I docs/research/verify_506_bl_balanced_bal_pairmeter_candidate.py`.
- Failed approaches (extended): every 0/1 pair-indicator-average subset on
  BAL, including route-A, route-D, mixed, and complement candidates, is
  budget-obstructed by the Lemma-CMB Bernstein variance term.
- Recommended next packet: a non-pair-indicator-average BAL statistic (or a
  weighted/longer-pattern statistic) with an explicit budget comparison; or a
  proof that weighted linear pair forms inherit the same delta-magnitude
  obstruction on BAL.
- Branch and commit: see git log (this packet), based on `origin/optimal-noisy`.
