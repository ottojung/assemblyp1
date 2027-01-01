# BAL pair-meter boundary 22: p=12 all-short-r-blind witness, r=p delta certificate (#506, M2)

**Status.** Small exact checked boundary note (research note, not audited, not Lean-checked). 2027-01-01, packet `bal-pairmeter-boundary22-506` based on `origin/optimal-noisy`. Extends the r<p fail-closed / r=p delta boundary of [bal-pairmeter-boundary3-506.md](bal-pairmeter-boundary3-506.md) (p=4, Lemma B3), [bal-pairmeter-boundary15-506.md](bal-pairmeter-boundary15-506.md) (p=5), [bal-pairmeter-boundary16-506.md](bal-pairmeter-boundary16-506.md) (p=6), [bal-pairmeter-boundary17-506.md](bal-pairmeter-boundary17-506.md) (p=7), [bal-pairmeter-boundary18-506.md](bal-pairmeter-boundary18-506.md) (p=8), [bal-pairmeter-boundary19-506.md](bal-pairmeter-boundary19-506.md) (p=9), [bal-pairmeter-boundary20-506.md](bal-pairmeter-boundary20-506.md) (p=10) and [bal-pairmeter-boundary21-506.md](bal-pairmeter-boundary21-506.md) (p=11) by one explicit p=12 instance. Builds on [bal-meter-506.md](bal-meter-506.md) (Lemma PM), [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem beyond citing Lemma B3. No closure claim for milestone 2. No Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/`R_meter`.

## 0. Question

HANDOVER priority 4 (BAL pair-meter followup): pick one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy`, and give an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

Boundary3 gave a p=4 primitive run word `P=AAAC` and a non-pure witness (`h=12`) fail-closed for r=2,3 and delta-nonzero at r=4=p. Boundary15-21 gave the p=5..11 instances with the same threshold shape. The concrete gap certified here is the next period case: an explicit p=12 witness that is fail-closed for every contiguous r-gram meter with `r<=11` and has explicit nonzero r=12=p route-A/route-D 12-gram deltas. This confirms the Lemma-B3 threshold at a new period; it is a boundary/obstruction instance, not a closure claim.

## 1. Setup / notation

[imported, scope lock] Exactly `epsilon=1/20` symmetric substitution on `Sigma={A,C,G,T}`; inverse channel `M(w,y)=59/56` if `w==y` else `-1/56`; unbiasedness/second moment as in [bal-meter-506.md](bal-meter-506.md). Primitive circular singleton own-length-`L`-spectrum fibre truth `S` of unknown length `h>=L>=2`, branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`.

For a J=1 period-`p` run word `P` and contiguous `r`-gram `q`, write `f_q := c_S(q)`, `n_q := c_{P^inf}(q)` (phase count mod `p`), and `delta_q^(r) := p*f_q - n_q*h`. The contiguous-r meter is the Lemma-PM specialization with `m_r := p*floor((L-r+1)/p)` and mean `E[Z_q^(r)] = f_q/h` [imported, Lemma PM / boundary3].

## 2. Imported boundary (Lemma B3)

[imported from [bal-pairmeter-boundary3-506.md](bal-pairmeter-boundary3-506.md)] For primitive period `p>=1`, `h` a multiple of `p`, and circular word `S` of length `h`: `delta_q^(r)==0` for all `r`-grams iff `S` has the same cyclic `r`-gram profile as `P^(h/p)`. If `r>=p` and `P` is primitive, this forces `S` to be a rotation of `P^(h/p)`. Therefore a non-pure J=1 witness cannot be all-delta-zero at `r>=p`, while `r<p` may still be all-delta-zero.

This is a delta/profile boundary only. It does **not** give a route margin, variance bound, sample-budget bound, `c_B h^4/L` comparison, or M2 certificate.

## 3. Explicit p=12 witness: r<=11 blind, r=12 nonzero

[finite-checked] Witness (small-`L` boundary witness, not an `L>=400` main-regime instance):

| `S` | `P` | `h` | `p` | `h/p` |
|---|---|---:|---:|---:|
| `AAAAAAAAAAAACAAAAAAAAAAC` | `AAAAAAAAAAAC` | 24 | 12 | 2 |

Properties: `S` is primitive, `P` is primitive, `S` is not a rotation of `P^2 = AAAAAAAAAAACAAAAAAAAAAAC`, and `S` has the same cyclic `r`-gram profile as `P^2` for `r=2,3,4,5,6,7,8,9,10,11` but not for `r=12` (finite check). This is a non-letter-balanced witness (`A` count 22, `C` count 2), so it is a pair-meter fail-closed boundary instance, not a balanced-letter/C_506 witness claim.

### r=2,3,4,5,6,7,8,9,10,11 (all fail-closed)

[finite-checked] For every contiguous `r`-gram `q` over `{A,C}` (`4^r` values checked for `r=2,3,4,5,6,7,8,9,10,11`), `delta_q^(r) = p*f_q - n_q*h == 0`. The occurring profiles are:

| `r` | occurring `q` | `f_q` | `n_q` | `delta_q^(r)` |
|---:|---|---:|---:|---:|
| 2 | `AA` | 20 | 10 | 0 |
| 2 | `AC` | 2 | 1 | 0 |
| 2 | `CA` | 2 | 1 | 0 |
| 3 | `AAA` | 18 | 9 | 0 |
| 3 | `AAC` | 2 | 1 | 0 |
| 3 | `ACA` | 2 | 1 | 0 |
| 3 | `CAA` | 2 | 1 | 0 |
| 4 | `AAAA` | 16 | 8 | 0 |
| 4 | `AAAC` | 2 | 1 | 0 |
| 4 | `AACA` | 2 | 1 | 0 |
| 4 | `ACAA` | 2 | 1 | 0 |
| 4 | `CAAA` | 2 | 1 | 0 |
| 5 | `AAAAA` | 14 | 7 | 0 |
| 5 | `AAAAC` | 2 | 1 | 0 |
| 5 | `AAACA` | 2 | 1 | 0 |
| 5 | `AACAA` | 2 | 1 | 0 |
| 5 | `ACAAA` | 2 | 1 | 0 |
| 5 | `CAAAA` | 2 | 1 | 0 |
| 6 | `AAAAAA` | 12 | 6 | 0 |
| 6 | `AAAAAC` | 2 | 1 | 0 |
| 6 | `AAAACA` | 2 | 1 | 0 |
| 6 | `AAACAA` | 2 | 1 | 0 |
| 6 | `AACAAA` | 2 | 1 | 0 |
| 6 | `ACAAAA` | 2 | 1 | 0 |
| 6 | `CAAAAA` | 2 | 1 | 0 |
| 7 | `AAAAAAA` | 10 | 5 | 0 |
| 7 | `AAAAAAC` | 2 | 1 | 0 |
| 7 | `AAAAACA` | 2 | 1 | 0 |
| 7 | `AAAACAA` | 2 | 1 | 0 |
| 7 | `AAACAAA` | 2 | 1 | 0 |
| 7 | `AACAAAA` | 2 | 1 | 0 |
| 7 | `ACAAAAA` | 2 | 1 | 0 |
| 7 | `CAAAAAA` | 2 | 1 | 0 |
| 8 | `AAAAAAAA` | 8 | 4 | 0 |
| 8 | `AAAAAAAC` | 2 | 1 | 0 |
| 8 | `AAAAAACA` | 2 | 1 | 0 |
| 8 | `AAAAACAA` | 2 | 1 | 0 |
| 8 | `AAAACAAA` | 2 | 1 | 0 |
| 8 | `AAACAAAA` | 2 | 1 | 0 |
| 8 | `AACAAAAA` | 2 | 1 | 0 |
| 8 | `ACAAAAAA` | 2 | 1 | 0 |
| 8 | `CAAAAAAA` | 2 | 1 | 0 |
| 9 | `AAAAAAAAA` | 6 | 3 | 0 |
| 9 | `AAAAAAAAC` | 2 | 1 | 0 |
| 9 | `AAAAAAACA` | 2 | 1 | 0 |
| 9 | `AAAAAACAA` | 2 | 1 | 0 |
| 9 | `AAAAACAAA` | 2 | 1 | 0 |
| 9 | `AAAACAAAA` | 2 | 1 | 0 |
| 9 | `AAACAAAAA` | 2 | 1 | 0 |
| 9 | `AACAAAAAA` | 2 | 1 | 0 |
| 9 | `ACAAAAAAA` | 2 | 1 | 0 |
| 9 | `CAAAAAAAA` | 2 | 1 | 0 |
| 10 | `AAAAAAAAAA` | 4 | 2 | 0 |
| 10 | `AAAAAAAAAC` | 2 | 1 | 0 |
| 10 | `AAAAAAAACA` | 2 | 1 | 0 |
| 10 | `AAAAAAACAA` | 2 | 1 | 0 |
| 10 | `AAAAAACAAA` | 2 | 1 | 0 |
| 10 | `AAAAACAAAA` | 2 | 1 | 0 |
| 10 | `AAAACAAAAA` | 2 | 1 | 0 |
| 10 | `AAACAAAAAA` | 2 | 1 | 0 |
| 10 | `AACAAAAAAA` | 2 | 1 | 0 |
| 10 | `ACAAAAAAAA` | 2 | 1 | 0 |
| 10 | `CAAAAAAAAA` | 2 | 1 | 0 |
| 11 | `AAAAAAAAAAA` | 2 | 1 | 0 |
| 11 | `AAAAAAAAAAC` | 2 | 1 | 0 |
| 11 | `AAAAAAAAACA` | 2 | 1 | 0 |
| 11 | `AAAAAAAACAA` | 2 | 1 | 0 |
| 11 | `AAAAAAACAAA` | 2 | 1 | 0 |
| 11 | `AAAAAACAAAA` | 2 | 1 | 0 |
| 11 | `AAAAACAAAAA` | 2 | 1 | 0 |
| 11 | `AAAACAAAAAA` | 2 | 1 | 0 |
| 11 | `AAACAAAAAAA` | 2 | 1 | 0 |
| 11 | `AACAAAAAAAA` | 2 | 1 | 0 |
| 11 | `ACAAAAAAAAA` | 2 | 1 | 0 |
| 11 | `CAAAAAAAAAA` | 2 | 1 | 0 |

Consequently no contiguous-pair, triple, 4-gram, 5-gram, 6-gram, 7-gram, 8-gram, 9-gram, 10-gram, or 11-gram route-A and no route-D certificate exists for this witness (`delta_q==0` for all q, and no present q has `n_q==0`). This is a fail-closed obstruction for these short-r meters on this explicit witness.

### r=12 (=p): not blind (delta-level route conditions)

[finite-checked] At `r=12=p`, Lemma B3(2) forces some nonzero 12-gram delta because `S` is non-pure. Explicitly (`L=23`, `m_12 = p*floor((L-r+1)/p)=12`):

| 12-gram `q` | `f_q` | `n_q` | `delta_q^(12)` | `V_q` (L=23) | `m_12*V_q` | route status |
|---|---:|---:|---:|---:|---:|---|
| `AAAAAAAAAAAA` | 1 | 0 | 12 | 0.001736111111111111 | 0.020833333333333332 | route A (`n_q==0,f_q>=1`), `V_q <= f_q^2/(h*m_12)` |
| `AAAAAAAAAAAC` | 1 | 1 | -12 | 0.001736111111111111 | 0.020833333333333332 | route D (`m_12*V_q <= 144`) |
| `AAAAAAAAAACA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `AAAAAAAAACAA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `AAAAAAAACAAA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `AAAAAAACAAAA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `AAAAAACAAAAA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `AAAAACAAAAAA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `AAAACAAAAAAA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `AAACAAAAAAAA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `AACAAAAAAAAA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `ACAAAAAAAAAA` | 2 | 1 | 0 | 0.0005787037037037037 | 0.006944444444444444 | blind (balanced) |
| `CAAAAAAAAAAA` | 1 | 1 | -12 | 0.001736111111111111 | 0.020833333333333332 | route D |
| `CAAAAAAAAAAC` | 1 | 0 | 12 | 0.001736111111111111 | 0.020833333333333332 | route A |
| all other 4082 over `{A,C}` | 0 | 0 | 0 | 0 | 0 | absent / no delta |

The route-A/route-D margin conditions are the same algebraic/variance conditions used in Lemma PM / boundary3 (not sample-concentration/budget certificates).

## 4. Mean-identity check

[finite-checked] For `S=AAAAAAAAAAAACAAAAAAAAAAC`, `P=AAAAAAAAAAAC`, the mean identity `E[Z_q^(r)] = f_q/h` was checked in two complementary exhaustive finite ways (together giving the Lemma-PM channel mean identity; the proof is Lemma PM). (i) Exhaustive symbol-pair unbiasedness identity `sum_{y in Sigma} K(y|x) M(q|y) = 1[q==x]` for all `x,q in Sigma` under `epsilon=1/20`. (ii) Exhaustive combinatorial start-window identity `(1/h) sum_s (1/m_r) sum_{c<m_r} 1[(S^inf)[s+c,s+c+r)==q] = f_q/h` for `r=2,L=13`, `r=3,L=14`, `r=4,L=15`, `r=5,L=16`, `r=6,L=17`, `r=7,L=18`, `r=8,L=19`, `r=9,L=20`, `r=10,L=21`, `r=11,L=22`, and `r=12,L=23` (selected occurring/absent q). For `p=12` the smallest valid `L` gives `4^L >= 4^13`, so direct channel/start/read enumeration is omitted for all `r>=2` and covered by the unbiasedness+combinatorial identity instead (same reasoning as boundary18 for `r>=3`). This is a finite exhaustive check, not a proof by itself; the proof is the Lemma-PM argument.

## 5. What this does not show

- No general theorem that every balanced or C_506 witness is certified at `r=p` with a budget-feasible sample count.
- No C_506/H_RR+ membership claim for this witness (not checked).
- No route-margin/sample-concentration/budget certificate for the `L>=400` main regime.
- No `c_B h^4/L` comparison.
- No claim that `r=p` is the smallest certifying `r` for this witness except by the checked `r=2,3,4,5,6,7,8,9,10,11,12` values.
- No closure of BAL, TWO, SHADOW, SAMECTX, XREP-RM, or milestone 2.
- No Lean proof.

## 6. Evidence / verifier

[verify_506_bal_pairmeter_boundary22.py](verify_506_bal_pairmeter_boundary22.py) (standard library only, `python3 -I`) checks:
- **[A]** witness structure, primitivity, non-purity, and same/different r-gram profile for `r<=11` / `r=12`.
- **[B]** all `2^r` pair/triple/4-gram/5-gram/6-gram/7-gram/8-gram/9-gram/10-gram/11-gram deltas over `{A,C}` are zero (fail-closed for r=2..11).
- **[C]** pinned r=12 delta values, route-A/route-D/balanced classification, and margin conditions.
- **[D]** exhaustive unbiasedness + combinatorial identity for r=2,3,4,5,6,7,8,9,10,11,12.
- **[E]** local link targets resolve and no-closure markers are present.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary22.py`.
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary22.py --mutate`.

## Ledger

**Question.** Give one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy` (M2, epsilon=1/20): either an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** Fail-closed obstruction + delta-level r=p certificate on an explicit p=12 witness. For `S=AAAAAAAAAAAACAAAAAAAAAAC`, `P=AAAAAAAAAAAC` (`p=12,h=24`, primitive, non-pure, not a rotation of `P^2`), all contiguous r-gram deltas are zero for `r=2,3,4,5,6,7,8,9,10,11` (`2^r` r-grams over `{A,C}` checked for each), so the contiguous-r pair-meter routes are fail-closed for every `r<p`. At `r=p=12`, the same witness has explicit route-A (`AAAAAAAAAAAA`,`CAAAAAAAAAAC`, delta 12) and route-D (`AAAAAAAAAAAC`,`CAAAAAAAAAAA`, delta -12) 12-grams with algebraic/variance margin conditions satisfied at `L=23,m_12=12`, while `AAAAAAAAAACA,AAAAAAAAACAA,AAAAAAAACAAA,AAAAAAACAAAA,AAAAAACAAAAA,AAAAACAAAAAA,AAAACAAAAAAA,AAACAAAAAAAA,AACAAAAAAAAA,ACAAAAAAAAAA` remain balanced. This is the p=12 instance of the Lemma-B3 profile/delta boundary (imported from boundary3), not a budget-feasible M2 certificate.

**Epistemic class.** [proved]: Lemma B3 profile identity / `r>=p` purity implication imported from boundary3; route/delta algebra imported from Lemma PM. [finite-checked]: witness primitivity/non-purity, same/different profile, all `r=2,3,4,5,6,7,8,9,10,11` deltas zero, all `r=12` delta/margin values, and exhaustive unbiasedness+combinatorial mean identities.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited Lemma PM / boundary3 / bal-meter facts as cited; `epsilon=1/20` exact channel.

**Evidence.** [verify_506_bal_pairmeter_boundary22.py](verify_506_bal_pairmeter_boundary22.py) (`--mutate` triggers failures in blocks A-E and exits 1).

**Failed approaches.** None (boundary/obstruction note; no closure attempted).

**Recommended next packet.** A budget-feasible `r=p` (or combined short-r) meter for an explicit small-`p` mixed regime with explicit `c_B h^4/L` comparison, or an explicit obstruction showing the `r>=p` delta certificate cannot be made budget-feasible in that regime. Both remain below M2 closure.

**Branch and commit.** `bal-pairmeter-boundary22-506` (this packet), based on `origin/optimal-noisy`.
