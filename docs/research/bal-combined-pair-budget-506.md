# BAL combined-pair budget obstruction in XREP-RM (M2)

**Status.** Exact small checked step (budget obstruction). No closure claim for
milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter budget question below is in scope.

## 0. Question

[bal-meter-506.md](bal-meter-506.md) certifies the BAL witness in principle by
the route-A pair `AA` but records the explicit Bernstein read count
`Bpair(AA)=2,025,514,118,961`, far above the `c_B h^4/L` budget. The note and
its review ask for a sharper parameterization (common pair with route D, or a
combination of several absent pairs) with an explicit budget comparison.

This note gives that comparison on the BAL witness: it evaluates the natural
Lemma-PM pair-meter candidates (AA, CC, AA+CC, AC route D, CA route D, and the
complement AC+CA) and proves a leading-term lower bound showing why the
route-A Bernstein certificate cannot meet the `c_B h^4/L` budget when the
absent-pair signal is small. This is an obstruction to the Lemma-PM certificate
form, not a general lower bound.

## 1. Sources

- [bal-meter-506.md](bal-meter-506.md) and
  [bal-meter-506-review.md](bal-meter-506-review.md) (Lemma PM, Proposition
  BAL-PM/BAL-OB; audit PASS with repair R-BALM-1).
- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (BAL
  witness, Lemma S/M, XREP-RM).
- [xreprm-remaining-506.md](xreprm-remaining-506.md) (residual).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use the notation of [bal-meter-506.md](bal-meter-506.md) §0-§1. Fix
`rho = 3307/3136`, `R = 59/56`, `m = p*floor((L-1)/p)`. The BAL witness is
`S = (AC)^2475 + tail`, where `tail` is 25 `A`s and 25 `C`s shuffled by
`Random(50656)`, with `L=1000`, `h=5000`, `p=2`, `P=AC`, `m=998`. The cyclic
pair counts are `f_AA=f_CC=13`, `f_AC=2487`, `f_CA=2487`, others 0, and the
deltas are `delta_AA=delta_CC=26`, `delta_AC=delta_CA=-26` [numerical, verifier
A].

For a set `Q` of contiguous pairs, define the combined indicator and meter
`G_Q(Y,c) := sum_{q in Q} G_q(Y,c)`, `Z_Q := (1/m) sum_{c=0}^{m-1} G_Q(Y,c)`.
Write `f_Q := sum_{q in Q} f_q`, `n_Q := sum_{q in Q} n_q`,
`delta_Q := p*f_Q - n_Q*h = sum_{q in Q} delta_q`.

## 3. Partition of unity and combined meter

**Lemma CPU (pair partition of unity).** [proved] For every read symbol pair
`(y1,y2)` over `{A,C,G,T}`,
`sum_{a,b in {A,C,G,T}} M(a,y1) M(b,y2) = 1`.
Consequently, for complementary pair sets `Q, Q^c`,
`G_Q(Y,c) + G_{Q^c}(Y,c) = 1`, `Z_Q + Z_{Q^c} = 1`, and
`delta_Q = -delta_{Q^c}`.

*Proof.* By Lemma S, `sum_{a} M(a,y)=59/56 + 3*(-1/56)=1` for every symbol `y`.
Factor the double sum as `(sum_a M(a,y1))(sum_b M(b,y2))=1`. The complement
identities follow by linearity and `f_{Q^c}=h-f_Q`, `n_{Q^c}=p-n_Q`. ∎

*Remark (scope of the complement identity).* Lemma CPU partitions all 16 pairs.
In BAL the twelve pairs outside `{A,C}` have cyclic count 0, so the run-word set
`{AC,CA}` has the same cyclic count and `delta` as the Lemma-CPU complement of
`{AA,CC}`; it is not, however, the complement indicator `1-G_{AA}-G_{CC}`, and
its channel variance is the `Q={AC,CA}` value computed in block D.

**Lemma CMB (combined route-A/range bound).** [proved by the same argument as
Lemma PM] Let `Q` be a set of pairs with `n_{j,q}=0` for every run class `j`
and every `q in Q` (route A), and let `f_Q >= 1`. Then `E Z_Q = f_Q/h`,
`V_Q := (1/h) sum_s (cnt_Q(s,m)/m - f_Q/h)^2 <= f_Q^2/(h m)`, and
`Var(Z_Q | S) <= 3 * V2(Q) / m + V_Q`, where
`V2(Q) := max_{r in {A,C,G,T}^2} E[G_Q(Y,c)^2 | S[s+c,s+c+2)=r]`.
Moreover `V2({q}) <= rho^2` and `V2(Q) <= |Q|^2 R^4` in general; the exact
`V2(Q)` is a finite channel calculation. The Bernstein sufficient count for
`|Z_Q^ - f_Q/h| <= f_Q/(3h^2)` at failure probability `<=2^{-12}` is
`Bpair(Q) := ceil((54*V2(Q)*h^4/(m*f_Q^2) + 18*h^3/m + 2*(|Q|*R^2+1)*h^2/f_Q) * ln(8192))`.

*Proof.* Mean and spatial-variance bounds are identical to Lemma PM(1),(5)
with the 0/1 indicator `1[S[s+c,s+c+2) in Q]`. The per-position second moment
is `E[G_Q^2|r] <= V2(Q)`, and covariance is zero for distance >=2 by the same
column-independence argument, giving the `3*V2(Q)/m` term. The centered range
is `|G_Q - E G_Q| <= |Q|*R^2 + 1`. The Bernstein algebra is identical to
Proposition BAL-PM(3). ∎

## 4. BAL candidate comparison

All numbers are for the BAL witness (`L=1000,h=5000,p=2,m=998`) [numerical,
verifier B-D].

| Candidate | type | signal | `V2` (or `rho^2`) / `V_sp` | Bernstein sufficient count | ratio to `c_B h^4/L` |
|---|---|---:|---:|---:|---:|
| `AA` | route A | `f=13` | `V2=1.112029432`, `V_sp<=f^2/(h m)` | `2,025,514,118,961` | `170,143` |
| `CC` | route A | `f=13` | `V2=1.112029432`, `V_sp<=f^2/(h m)` | `2,025,514,118,961` | `170,143` |
| `AA+CC` | route A, combined | `f_Q=26` | `V2=1.113044125`, `V_sp<=f_Q^2/(h m)` | `522,109,840,041` | `43,857` |
| `AC` | route D | `delta=-26` | `rho^2=1.112029432`, `V_sp=2.66330e-5` | `505,311,898,441` | `42,446` |
| `CA` | route D | `delta=-26` | `rho^2=1.112029432`, `V_sp=2.66515e-5` | `505,314,668,770` | `42,446` |
| `AC+CA` | route D, combined (run-word pairs) | `delta=-52` | `V2=1.113044125`, `V_sp=1.06557e-4` | `129,457,430,021` | `10,874` |

Here `c_B=1/52500` and `c_B*h^4/L = 11,904,761.905` reads. For route-D rows the
variance is `3*V2(Q)/m + V_sp` (with `V2({q})=rho^2` for a single pair) and the
spatial condition `m*V_sp <= delta^2` holds (`0.02658 <= 676` for AC;
`0.02660 <= 676` for CA; `0.10634 <= 2704` for AC+CA). For the route-A rows the
spatial condition is the exact `V_Q <= f_Q^2/(h m)` bound.

The best candidate in this family is the combined run-word pair `AC+CA`
(delta magnitude 52), still `10,874` times the budget.  Its cyclic count and
`delta` coincide with those of the Lemma-CPU complement of `{AA,CC}` because
the other twelve pairs never occur in BAL, but its channel variance is the
`Q={AC,CA}` value in the table, not the complement indicator's. The
route-D common-pair candidates are comparable to `AA+CC` and much better than a
single absent pair, but they remain far above budget.

## 5. Leading-term obstruction

**Proposition BLB (route-A leading-term budget lower bound).** [proved
algebra; numerical for the channel constant] Let `Q` be any route-A pair set
with `f_Q >= 1`, and let `Bpair(Q)` be the Lemma-CMB Bernstein sufficient
count. Then
`Bpair(Q) >= 54 * V2(Q) * ln(8192) * h^4 / (L * f_Q^2)`.
For a singleton route-A pair, `V2({q}) = rho^2` (finite channel calculation:
Lemma CMB), so
`Bpair({q}) >= 54 * rho^2 * ln(8192) * h^4 / (L * f_q^2) = 541.1016... * h^4/(L*f_q^2)`,
and such a single-pair certificate can meet the budget `c_B*h^4/L` only if
`f_q >= sqrt(54*rho^2*ln(8192)/c_B) = 5,329.90...`.

For a combined route-A set, `V2(Q)` is the finite channel calculation of
Lemma CMB and can be smaller than `rho^2` (for example the fourteen absent
BAL pairs together have `V2 = 1.04034...`). A finite check over the
nonempty route-A subsets of the BAL absent pairs gives
`V2(Q) >= 1.03699... >= 1` (verifier block E). Hence, universally for this
family,
`Bpair(Q) >= 54 * ln(8192) * h^4 / (L * f_Q^2) = 486.5893... * h^4/(L*f_Q^2)`,
so any route-A combined-pair certificate can meet the budget only if
`f_Q >= sqrt(54*ln(8192)/c_B) = 5,054.30...`.

For BAL, the total absent-from-run pair mass is `f_{AA}+f_{CC}=26` (all other
absent-from-`AC` pairs have count 0 in BAL), so every route-A combined-pair
certificate of this form misses the leading-term budget by a factor at least
`54*ln(8192)/(c_B * 26^2) = 37,789.9...` (and the full Bernstein count is
larger; the single-pair bound gives a factor at least `42,026.7...`).

*Proof.* Drop the nonnegative `18*h^3/m` and range terms from Lemma CMB, use
`m < L`, and compare to `c_B*h^4/L`. The BAL count `f_{AA}+f_{CC}=26` is the
total number of non-`AC`/non-`CA` cyclic pair occurrences in the witness
(verifier A). ∎

**Scope of the obstruction.** [judgement] This rules out the Lemma-PM/Lemma-CMB
Bernstein certificate for BAL absent-pair combinations, including the common-pair
complement. It does not rule out a different statistic, a different variance
bound, a different precision target, or a non-Bernstein argument. It also does
not address run-rich families except through the same formula when `f_Q` is
small (the run-rich note gives an explicit $f_Q=1$ case).

## 6. What this does not show

- No closure of BAL, no new XREP-RM branch, no change to `c_RM`.
- No claim that no statistic can read BAL at budget `c_B*h^4/L`.
- No claim about other noise rates, `h==L`, or non-BAL witnesses except the
  explicit formula.
- No Lean proof.

## 7. Verifier

[verify_506_bal_combined_pair_budget.py](verify_506_bal_combined_pair_budget.py)
(stdlib, `python3 -I`). It checks: [A] BAL construction and pair/delta counts;
[B] pair partition-of-unity identity; [C] route-A Bernstein counts including
exact `V2(Q)` for `AA,CC,AA+CC`; [D] route-D spatial variances and Bernstein
counts for `AC,CA,AC+CA`, and the `m*V_sp <= delta^2` condition; [E] budget
lower bound / threshold; [L] local links. `--mutate` makes one block fail and
exits 1.

## 8. Ledger

- Question: can a sharper BAL pair-meter parameterization (common pair route D
  or combined absent pairs) meet the `c_B*h^4/L` budget under the Lemma-PM
  Bernstein certificate?
- Result: on the BAL witness the best natural candidate is the combined/complement
  pair `AC+CA` (delta magnitude 52), with Bernstein sufficient count
  `129,457,430,021`, still `10,874` times `c_B*h^4/L`; single absent pairs need
  `2,025,514,118,961`. A proved leading-term lower bound gives
  `Bpair(Q) >= C0*h^4/(L*f_Q^2)`, `C0=54*rho^2*ln(8192)=541.10...`, so a
  route-A combined certificate needs `f_Q >= 5055` (or `5330` for a single
  pair), while BAL has total absent-from-run pair mass 26.
- Epistemic class: proved algebraic bounds/identities and finite numerical
  witness arithmetic.
- Assumptions: scope lock of #506 M2; imported Lemma PM/BAL witness.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_combined_pair_budget.py`.
- Failed approaches: single absent pair and naive combined absent-pair
  route-A/route-D Lemma-PM certificates (budget-obstructed by the h^4/signal^2
  leading term).
- Recommended next packet: a non-Lemma-PM statistic for BAL (e.g. a statistic
  whose signal is not proportional to a rare pair count, or a certificate using
  the full read string rather than a pair indicator average) with an explicit
  budget comparison; or a proof that any pair-indicator-average certificate has
  the same leading obstruction.
