# BAL pair-meter boundary 16: p=6 all-short-r-blind witness, r=p delta certificate (#506, M2)

**Status.** Small exact checked boundary note (research note, not audited, not Lean-checked). 2027-01-01, packet `research/506-bal-pairmeter-boundary16-20270101` based on `origin/optimal-noisy`. Extends the r<p fail-closed / r=p delta boundary of [bal-pairmeter-boundary3-506.md](bal-pairmeter-boundary3-506.md) (p=4, Lemma B3) and [bal-pairmeter-boundary15-506.md](bal-pairmeter-boundary15-506.md) (p=5 witness) by one explicit p=6 instance. Builds on [bal-meter-506.md](bal-meter-506.md) (Lemma PM), [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem beyond citing Lemma B3. No closure claim for milestone 2. No Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/`R_meter`.

## 0. Question

HANDOVER priority 4 (BAL pair-meter followup): pick one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy`, and give an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

Boundary3 gave a p=4 primitive run word `P=AAAC` and a non-pure witness (`h=12`) fail-closed for r=2,3 and delta-nonzero at r=4=p. Boundary15 gave a p=5 witness (`P=AAAAC`, `h=10`) fail-closed for r=2,3,4 and delta-nonzero at r=5=p. The concrete gap certified here is the next period case: an explicit p=6 witness that is fail-closed for every contiguous r-gram meter with `r<=5` and has explicit nonzero r=6=p route-A/route-D 6-gram deltas. This confirms the Lemma-B3 threshold at a new period; it is a boundary/obstruction instance, not a closure claim.

## 1. Setup / notation

[imported, scope lock] Exactly `epsilon=1/20` symmetric substitution on `Sigma={A,C,G,T}`; inverse channel `M(w,y)=59/56` if `w==y` else `-1/56`; unbiasedness/second moment as in [bal-meter-506.md](bal-meter-506.md). Primitive circular singleton own-length-`L`-spectrum fibre truth `S` of unknown length `h>=L>=2`, branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`.

For a J=1 period-`p` run word `P` and contiguous `r`-gram `q`, write `f_q := c_S(q)`, `n_q := c_{P^inf}(q)` (phase count mod `p`), and `delta_q^(r) := p*f_q - n_q*h`. The contiguous-r meter is the Lemma-PM specialization with `m_r := p*floor((L-r+1)/p)` and mean `E[Z_q^(r)] = f_q/h` [imported, Lemma PM / boundary3].

## 2. Imported boundary (Lemma B3)

[imported from [bal-pairmeter-boundary3-506.md](bal-pairmeter-boundary3-506.md)] For primitive period `p>=1`, `h` a multiple of `p`, and circular word `S` of length `h`: `delta_q^(r)==0` for all `r`-grams iff `S` has the same cyclic `r`-gram profile as `P^(h/p)`. If `r>=p` and `P` is primitive, this forces `S` to be a rotation of `P^(h/p)`. Therefore a non-pure J=1 witness cannot be all-delta-zero at `r>=p`, while `r<p` may still be all-delta-zero.

This is a delta/profile boundary only. It does **not** give a route margin, variance bound, sample-budget bound, `c_B h^4/L` comparison, or M2 certificate.

## 3. Explicit p=6 witness: r<=5 blind, r=6 nonzero

[finite-checked] Witness (small-`L` boundary witness, not an `L>=400` main-regime instance):

| `S` | `P` | `h` | `p` | `h/p` |
|---|---|---:|---:|---:|
| `AAAAAACAAAAC` | `AAAAAC` | 12 | 6 | 2 |

Properties: `S` is primitive, `P` is primitive, `S` is not a rotation of `P^2 = AAAAACAAAAAC`, and `S` has the same cyclic `r`-gram profile as `P^2` for `r=2,3,4,5` but not for `r=6` (finite check). This is a non-letter-balanced witness (`A` count 10, `C` count 2), so it is a pair-meter fail-closed boundary instance, not a balanced-letter/C_506 witness claim.

### r=2,3,4,5 (all fail-closed)

[finite-checked] For every contiguous `r`-gram `q` over `{A,C}` (`4^r` values checked for `r=2,3,4,5`), `delta_q^(r) = p*f_q - n_q*h == 0`. The occurring profiles are:

| `r` | occurring `q` | `f_q` | `n_q` | `delta_q^(r)` |
|---:|---|---:|---:|---:|
| 2 | `AA` | 8 | 4 | 0 |
| 2 | `AC` | 2 | 1 | 0 |
| 2 | `CA` | 2 | 1 | 0 |
| 3 | `AAA` | 6 | 3 | 0 |
| 3 | `AAC` | 2 | 1 | 0 |
| 3 | `ACA` | 2 | 1 | 0 |
| 3 | `CAA` | 2 | 1 | 0 |
| 4 | `AAAA` | 4 | 2 | 0 |
| 4 | `AAAC` | 2 | 1 | 0 |
| 4 | `AACA` | 2 | 1 | 0 |
| 4 | `ACAA` | 2 | 1 | 0 |
| 4 | `CAAA` | 2 | 1 | 0 |
| 5 | `AAAAA` | 2 | 1 | 0 |
| 5 | `AAAAC` | 2 | 1 | 0 |
| 5 | `AAACA` | 2 | 1 | 0 |
| 5 | `AACAA` | 2 | 1 | 0 |
| 5 | `ACAAA` | 2 | 1 | 0 |
| 5 | `CAAAA` | 2 | 1 | 0 |

Consequently no contiguous-pair, triple, 4-gram, or 5-gram route-A and no route-D certificate exists for this witness (`delta_q==0` for all q, and no present q has `n_q==0`). This is a fail-closed obstruction for these short-r meters on this explicit witness.

### r=6 (=p): not blind (delta-level route conditions)

[finite-checked] At `r=6=p`, Lemma B3(2) forces some nonzero 6-gram delta because `S` is non-pure. Explicitly (`L=11`, `m_6 = p*floor((L-r+1)/p)=6`):

| 6-gram `q` | `f_q` | `n_q` | `delta_q^(6)` | `V_q` (L=11) | `m_6*V_q` | route status |
|---|---:|---:|---:|---:|---:|---|
| `AAAAAA` | 1 | 0 | 6 | 0.006944444444444447 | 0.04166666666666668 | route A (`n_q==0,f_q>=1`), `V_q <= f_q^2/(h*m_6)` |
| `AAAAAC` | 1 | 1 | -6 | 0.006944444444444447 | 0.04166666666666668 | route D (`m_6*V_q <= 36`) |
| `AAAACA` | 2 | 1 | 0 | 0.004629629629629629 | 0.027777777777777776 | blind (balanced) |
| `AAACAA` | 2 | 1 | 0 | 0.004629629629629629 | 0.027777777777777776 | blind (balanced) |
| `AACAAA` | 2 | 1 | 0 | 0.004629629629629629 | 0.027777777777777776 | blind (balanced) |
| `ACAAAA` | 2 | 1 | 0 | 0.004629629629629629 | 0.027777777777777776 | blind (balanced) |
| `CAAAAA` | 1 | 1 | -6 | 0.006944444444444447 | 0.04166666666666668 | route D |
| `CAAAAC` | 1 | 0 | 6 | 0.006944444444444447 | 0.04166666666666668 | route A |
| all other 56 over `{A,C}` | 0 | 0 | 0 | 0 | 0 | absent / no delta |

The route-A/route-D margin conditions are the same algebraic/variance conditions used in Lemma PM / boundary3 (not sample-concentration/budget certificates).

## 4. Mean-identity check

[finite-checked] For `S=AAAAAACAAAAC`, `P=AAAAAC`, the mean identity `E[Z_q^(r)] = f_q/h` was checked in two complementary exhaustive finite ways (together giving the Lemma-PM channel mean identity; the proof is Lemma PM). (i) Exhaustive channel/start/read enumeration over all starts and all `4^L` observed reads under the exact `epsilon=1/20` symmetric-substitution channel (inverse `M`) for selected small-`L` cases: `r=2,L=7` (`AA`,`AC`,`CC`), `r=3,L=8` (`AAA`,`AAC`), `r=4,L=9` (`AAAA`). (ii) Exhaustive symbol-pair unbiasedness identity `sum_{y in Sigma} K(y|x) M(q|y) = 1[q==x]` for all `x,q in Sigma` under `epsilon=1/20`, plus exhaustive combinatorial start-window identity `(1/h) sum_s (1/m_r) sum_{c<m_r} 1[(S^inf)[s+c,s+c+r)==q] = f_q/h` for `r=5,L=10` (`AAAAA`,`AAACA`) and `r=6,L=11` (`AAAAAA`,`AAAACA`,`CAAAAC`). This is a finite exhaustive check, not a proof by itself; the proof is the Lemma-PM argument.

## 5. What this does not show

- No general theorem that every balanced or C_506 witness is certified at `r=p` with a budget-feasible sample count.
- No C_506/H_RR+ membership claim for this witness (not checked).
- No route-margin/sample-concentration/budget certificate for the `L>=400` main regime.
- No `c_B h^4/L` comparison.
- No claim that `r=p` is the smallest certifying `r` for this witness except by the checked `r=2,3,4,5,6` values.
- No closure of BAL, TWO, SHADOW, SAMECTX, XREP-RM, or milestone 2.
- No Lean proof.

## 6. Evidence / verifier

[verify_506_bal_pairmeter_boundary16.py](verify_506_bal_pairmeter_boundary16.py) (standard library only, `python3 -I`) checks:
- **[A]** witness structure, primitivity, non-purity, and same/different r-gram profile for `r<=5` / `r=6`.
- **[B]** all `4^r` pair/triple/4-gram/5-gram deltas are zero (fail-closed for r=2,3,4,5).
- **[C]** pinned r=6 delta values, route-A/route-D/balanced classification, and margin conditions.
- **[D]** exhaustive channel/start/read mean identity for selected r=2,3,4 cases, plus exhaustive unbiasedness + combinatorial identity for r=5,6.
- **[E]** local link targets resolve and no-closure markers are present.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary16.py`.
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary16.py --mutate`.

## Ledger

**Question.** Give one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy` (M2, epsilon=1/20): either an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** Fail-closed obstruction + delta-level r=p certificate on an explicit p=6 witness. For `S=AAAAAACAAAAC`, `P=AAAAAC` (`p=6,h=12`, primitive, non-pure, not a rotation of `P^2`), all contiguous r-gram deltas are zero for `r=2,3,4,5` (`4^r` r-grams checked for each), so the contiguous-r pair-meter routes are fail-closed for every `r<p`. At `r=p=6`, the same witness has explicit route-A (`AAAAAA`,`CAAAAC`, delta 6) and route-D (`AAAAAC`,`CAAAAA`, delta -6) 6-grams with algebraic/variance margin conditions satisfied at `L=11,m_6=6`, while `AAAACA,AAACAA,AACAAA,ACAAAA` remain balanced. This is the p=6 instance of the Lemma-B3 profile/delta boundary (imported from boundary3), not a budget-feasible M2 certificate.

**Epistemic class.** [proved]: Lemma B3 profile identity / `r>=p` purity implication imported from boundary3; route/delta algebra imported from Lemma PM. [finite-checked]: witness primitivity/non-purity, same/different profile, all `r=2,3,4,5` deltas zero, all `r=6` delta/margin values, and exhaustive channel/unbiasedness+combinatorial mean identities.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited Lemma PM / boundary3 / bal-meter facts as cited; `epsilon=1/20` exact channel.

**Evidence.** [verify_506_bal_pairmeter_boundary16.py](verify_506_bal_pairmeter_boundary16.py) (`--mutate` catches all 5 blocks).

**Failed approaches.** None (boundary/obstruction note; no closure attempted).

**Recommended next packet.** A budget-feasible `r=p` (or combined short-r) meter for an explicit small-`p` mixed regime with explicit `c_B h^4/L` comparison, or an explicit obstruction showing the `r>=p` delta certificate cannot be made budget-feasible in that regime. Both remain below M2 closure.

**Branch and commit.** `research/506-bal-pairmeter-boundary16-20270101` (this packet), based on `origin/optimal-noisy`.
