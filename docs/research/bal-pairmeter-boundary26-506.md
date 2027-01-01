# BAL pair-meter boundary 26: p=16 all-short-r-blind witness, r=p delta certificate (#506, M2)

**Status.** Small exact checked boundary note (research note, not audited, not Lean-checked). 2027-01-01, packet `bal-pairmeter-boundary26-506` based on `origin/optimal-noisy`. Extends the r<p fail-closed / r=p delta boundary of [bal-pairmeter-boundary3-506.md](bal-pairmeter-boundary3-506.md) (p=4, Lemma B3), [bal-pairmeter-boundary15-506.md](bal-pairmeter-boundary15-506.md) (p=5), [bal-pairmeter-boundary16-506.md](bal-pairmeter-boundary16-506.md) (p=6), [bal-pairmeter-boundary17-506.md](bal-pairmeter-boundary17-506.md) (p=7), [bal-pairmeter-boundary18-506.md](bal-pairmeter-boundary18-506.md) (p=8), [bal-pairmeter-boundary19-506.md](bal-pairmeter-boundary19-506.md) (p=9), [bal-pairmeter-boundary20-506.md](bal-pairmeter-boundary20-506.md) (p=10), [bal-pairmeter-boundary21-506.md](bal-pairmeter-boundary21-506.md) (p=11), [bal-pairmeter-boundary22-506.md](bal-pairmeter-boundary22-506.md) (p=12), [bal-pairmeter-boundary23-506.md](bal-pairmeter-boundary23-506.md) (p=13), [bal-pairmeter-boundary24-506.md](bal-pairmeter-boundary24-506.md) (p=14) and [bal-pairmeter-boundary25-506.md](bal-pairmeter-boundary25-506.md) (p=15) by one explicit p=16 instance. Builds on [bal-meter-506.md](bal-meter-506.md) (Lemma PM), [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem beyond citing Lemma B3. No closure claim for milestone 2. No Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/`R_meter`.

## 0. Question

HANDOVER priority 4 (BAL pair-meter followup): pick one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy`, and give an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

Boundary3 gave a p=4 primitive run word `P=AAAC` and a non-pure witness (`h=12`) fail-closed for r=2,3 and delta-nonzero at r=4=p. Boundary15-25 gave the p=5..15 instances with the same threshold shape. The concrete gap certified here is the next period case: an explicit p=16 witness that is fail-closed for every contiguous r-gram meter with `r<=15` and has explicit nonzero r=16=p route-A/route-D 16-gram deltas. This confirms the Lemma-B3 threshold at a new period; it is a boundary/obstruction instance, not a closure claim.

## 1. Setup / notation

[imported, scope lock] Exactly `epsilon=1/20` symmetric substitution on `Sigma={A,C,G,T}`; inverse channel `M(w,y)=59/56` if `w==y` else `-1/56`; unbiasedness/second moment as in [bal-meter-506.md](bal-meter-506.md). Primitive circular singleton own-length-`L`-spectrum fibre truth `S` of unknown length `h>=L>=2`, branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`.

For a J=1 period-`p` run word `P` and contiguous `r`-gram `q`, write `f_q := c_S(q)`, `n_q := c_{P^inf}(q)` (phase count mod `p`), and `delta_q^(r) := p*f_q - n_q*h`. The contiguous-r meter is the Lemma-PM specialization with `m_r := p*floor((L-r+1)/p)` and mean `E[Z_q^(r)] = f_q/h` [imported, Lemma PM / boundary3].

## 2. Imported boundary (Lemma B3)

[imported from [bal-pairmeter-boundary3-506.md](bal-pairmeter-boundary3-506.md)] For primitive period `p>=1`, `h` a multiple of `p`, and circular word `S` of length `h`: `delta_q^(r)==0` for all `r`-grams iff `S` has the same cyclic `r`-gram profile as `P^(h/p)`. If `r>=p` and `P` is primitive, this forces `S` to be a rotation of `P^(h/p)`. Therefore a non-pure J=1 witness cannot be all-delta-zero at `r>=p`, while `r<p` may still be all-delta-zero.

This is a delta/profile boundary only. It does **not** give a route margin, variance bound, sample-budget bound, `c_B h^4/L` comparison, or M2 certificate.

## 3. Explicit p=16 witness: r<=15 blind, r=16 nonzero

[finite-checked] Witness (small-`L` boundary witness, not an `L>=400` main-regime instance):

| `S` | `P` | `h` | `p` | `h/p` |
|---|---|---:|---:|---:|
| `AAAAAAAAAAAAAAAACAAAAAAAAAAAAAAC` | `AAAAAAAAAAAAAAAC` | 32 | 16 | 2 |

Properties: `S` is primitive, `P` is primitive, `S` is not a rotation of `P^2 = AAAAAAAAAAAAAAACAAAAAAAAAAAAAAAC`, and `S` has the same cyclic `r`-gram profile as `P^2` for `r=2,3,4,5,6,7,8,9,10,11,12,13,14,15` but not for `r=16` (finite check). This is a non-letter-balanced witness (`A` count 30, `C` count 2), so it is a pair-meter fail-closed boundary instance, not a balanced-letter/C_506 witness claim.

### r=2,3,4,5,6,7,8,9,10,11,12,13,14,15 (all fail-closed)

[finite-checked] For every contiguous `r`-gram `q` over `{A,C}` (`2^r` values checked for `r=2,3,4,5,6,7,8,9,10,11,12,13,14,15`), `delta_q^(r) = p*f_q - n_q*h == 0`. The occurring profiles are:

| `r` | occurring `q` | `f_q` | `n_q` | `delta_q^(r)` |
|---:|---|---:|---:|---:|
| 2 | `AA` | 28 | 14 | 0 |
| 2 | `AC` | 2 | 1 | 0 |
| 2 | `CA` | 2 | 1 | 0 |
| 3 | `AAA` | 26 | 13 | 0 |
| 3 | `AAC` | 2 | 1 | 0 |
| 3 | `ACA` | 2 | 1 | 0 |
| 3 | `CAA` | 2 | 1 | 0 |
| 4 | `AAAA` | 24 | 12 | 0 |
| 4 | `AAAC` | 2 | 1 | 0 |
| 4 | `AACA` | 2 | 1 | 0 |
| 4 | `ACAA` | 2 | 1 | 0 |
| 4 | `CAAA` | 2 | 1 | 0 |
| 5 | `AAAAA` | 22 | 11 | 0 |
| 5 | `AAAAC` | 2 | 1 | 0 |
| 5 | `AAACA` | 2 | 1 | 0 |
| 5 | `AACAA` | 2 | 1 | 0 |
| 5 | `ACAAA` | 2 | 1 | 0 |
| 5 | `CAAAA` | 2 | 1 | 0 |
| 6 | `AAAAAA` | 20 | 10 | 0 |
| 6 | `AAAAAC` | 2 | 1 | 0 |
| 6 | `AAAACA` | 2 | 1 | 0 |
| 6 | `AAACAA` | 2 | 1 | 0 |
| 6 | `AACAAA` | 2 | 1 | 0 |
| 6 | `ACAAAA` | 2 | 1 | 0 |
| 6 | `CAAAAA` | 2 | 1 | 0 |
| 7 | `AAAAAAA` | 18 | 9 | 0 |
| 7 | `AAAAAAC` | 2 | 1 | 0 |
| 7 | `AAAAACA` | 2 | 1 | 0 |
| 7 | `AAAACAA` | 2 | 1 | 0 |
| 7 | `AAACAAA` | 2 | 1 | 0 |
| 7 | `AACAAAA` | 2 | 1 | 0 |
| 7 | `ACAAAAA` | 2 | 1 | 0 |
| 7 | `CAAAAAA` | 2 | 1 | 0 |
| 8 | `AAAAAAAA` | 16 | 8 | 0 |
| 8 | `AAAAAAAC` | 2 | 1 | 0 |
| 8 | `AAAAAACA` | 2 | 1 | 0 |
| 8 | `AAAAACAA` | 2 | 1 | 0 |
| 8 | `AAAACAAA` | 2 | 1 | 0 |
| 8 | `AAACAAAA` | 2 | 1 | 0 |
| 8 | `AACAAAAA` | 2 | 1 | 0 |
| 8 | `ACAAAAAA` | 2 | 1 | 0 |
| 8 | `CAAAAAAA` | 2 | 1 | 0 |
| 9 | `AAAAAAAAA` | 14 | 7 | 0 |
| 9 | `AAAAAAAAC` | 2 | 1 | 0 |
| 9 | `AAAAAAACA` | 2 | 1 | 0 |
| 9 | `AAAAAACAA` | 2 | 1 | 0 |
| 9 | `AAAAACAAA` | 2 | 1 | 0 |
| 9 | `AAAACAAAA` | 2 | 1 | 0 |
| 9 | `AAACAAAAA` | 2 | 1 | 0 |
| 9 | `AACAAAAAA` | 2 | 1 | 0 |
| 9 | `ACAAAAAAA` | 2 | 1 | 0 |
| 9 | `CAAAAAAAA` | 2 | 1 | 0 |
| 10 | `AAAAAAAAAA` | 12 | 6 | 0 |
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
| 11 | `AAAAAAAAAAA` | 10 | 5 | 0 |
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
| 12 | `AAAAAAAAAAAA` | 8 | 4 | 0 |
| 12 | `AAAAAAAAAAAC` | 2 | 1 | 0 |
| 12 | `AAAAAAAAAACA` | 2 | 1 | 0 |
| 12 | `AAAAAAAAACAA` | 2 | 1 | 0 |
| 12 | `AAAAAAAACAAA` | 2 | 1 | 0 |
| 12 | `AAAAAAACAAAA` | 2 | 1 | 0 |
| 12 | `AAAAAACAAAAA` | 2 | 1 | 0 |
| 12 | `AAAAACAAAAAA` | 2 | 1 | 0 |
| 12 | `AAAACAAAAAAA` | 2 | 1 | 0 |
| 12 | `AAACAAAAAAAA` | 2 | 1 | 0 |
| 12 | `AACAAAAAAAAA` | 2 | 1 | 0 |
| 12 | `ACAAAAAAAAAA` | 2 | 1 | 0 |
| 12 | `CAAAAAAAAAAA` | 2 | 1 | 0 |
| 13 | `AAAAAAAAAAAAA` | 6 | 3 | 0 |
| 13 | `AAAAAAAAAAAAC` | 2 | 1 | 0 |
| 13 | `AAAAAAAAAAACA` | 2 | 1 | 0 |
| 13 | `AAAAAAAAAACAA` | 2 | 1 | 0 |
| 13 | `AAAAAAAAACAAA` | 2 | 1 | 0 |
| 13 | `AAAAAAAACAAAA` | 2 | 1 | 0 |
| 13 | `AAAAAAACAAAAA` | 2 | 1 | 0 |
| 13 | `AAAAAACAAAAAA` | 2 | 1 | 0 |
| 13 | `AAAAACAAAAAAA` | 2 | 1 | 0 |
| 13 | `AAAACAAAAAAAA` | 2 | 1 | 0 |
| 13 | `AAACAAAAAAAAA` | 2 | 1 | 0 |
| 13 | `AACAAAAAAAAAA` | 2 | 1 | 0 |
| 13 | `ACAAAAAAAAAAA` | 2 | 1 | 0 |
| 13 | `CAAAAAAAAAAAA` | 2 | 1 | 0 |
| 14 | `AAAAAAAAAAAAAA` | 4 | 2 | 0 |
| 14 | `AAAAAAAAAAAAAC` | 2 | 1 | 0 |
| 14 | `AAAAAAAAAAAACA` | 2 | 1 | 0 |
| 14 | `AAAAAAAAAAACAA` | 2 | 1 | 0 |
| 14 | `AAAAAAAAAACAAA` | 2 | 1 | 0 |
| 14 | `AAAAAAAAACAAAA` | 2 | 1 | 0 |
| 14 | `AAAAAAAACAAAAA` | 2 | 1 | 0 |
| 14 | `AAAAAAACAAAAAA` | 2 | 1 | 0 |
| 14 | `AAAAAACAAAAAAA` | 2 | 1 | 0 |
| 14 | `AAAAACAAAAAAAA` | 2 | 1 | 0 |
| 14 | `AAAACAAAAAAAAA` | 2 | 1 | 0 |
| 14 | `AAACAAAAAAAAAA` | 2 | 1 | 0 |
| 14 | `AACAAAAAAAAAAA` | 2 | 1 | 0 |
| 14 | `ACAAAAAAAAAAAA` | 2 | 1 | 0 |
| 14 | `CAAAAAAAAAAAAA` | 2 | 1 | 0 |
| 15 | `AAAAAAAAAAAAAAA` | 2 | 1 | 0 |
| 15 | `AAAAAAAAAAAAAAC` | 2 | 1 | 0 |
| 15 | `AAAAAAAAAAAAACA` | 2 | 1 | 0 |
| 15 | `AAAAAAAAAAAACAA` | 2 | 1 | 0 |
| 15 | `AAAAAAAAAAACAAA` | 2 | 1 | 0 |
| 15 | `AAAAAAAAAACAAAA` | 2 | 1 | 0 |
| 15 | `AAAAAAAAACAAAAA` | 2 | 1 | 0 |
| 15 | `AAAAAAAACAAAAAA` | 2 | 1 | 0 |
| 15 | `AAAAAAACAAAAAAA` | 2 | 1 | 0 |
| 15 | `AAAAAACAAAAAAAA` | 2 | 1 | 0 |
| 15 | `AAAAACAAAAAAAAA` | 2 | 1 | 0 |
| 15 | `AAAACAAAAAAAAAA` | 2 | 1 | 0 |
| 15 | `AAACAAAAAAAAAAA` | 2 | 1 | 0 |
| 15 | `AACAAAAAAAAAAAA` | 2 | 1 | 0 |
| 15 | `ACAAAAAAAAAAAAA` | 2 | 1 | 0 |
| 15 | `CAAAAAAAAAAAAAA` | 2 | 1 | 0 |

Consequently no contiguous-pair, triple, 4-gram, 5-gram, 6-gram, 7-gram, 8-gram, 9-gram, 10-gram, 11-gram, 12-gram, 13-gram, 14-gram, or 15-gram route-A and no route-D certificate exists for this witness (`delta_q==0` for all q, and no present q has `n_q==0`). This is a fail-closed obstruction for these short-r meters on this explicit witness.

### r=16 (=p): not blind (delta-level route conditions)

[finite-checked] At `r=16=p`, Lemma B3(2) forces some nonzero 16-gram delta because `S` is non-pure. Explicitly (`L=31`, `m_16 = p*floor((L-r+1)/p)=16`):

| 16-gram `q` | `f_q` | `n_q` | `delta_q^(16)` | `V_q` (L=31) | `m_16*V_q` | route status |
|---|---:|---:|---:|---:|---:|---|
| `AAAAAAAAAAAAAAAA` | 1 | 0 | 16 | 0.0009765625 | 0.015625 | route A (`n_q==0,f_q>=1`), `V_q <= f_q^2/(h*m_16)` |
| `AAAAAAAAAAAAAAAC` | 1 | 1 | -16 | 0.0009765625 | 0.015625 | route D (`m_16*V_q <= 256`) |
| `AAAAAAAAAAAAAACA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAAAAAAAAAAACAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAAAAAAAAAACAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAAAAAAAAACAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAAAAAAAACAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAAAAAAACAAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAAAAAACAAAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAAAAACAAAAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAAAACAAAAAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAAACAAAAAAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAAACAAAAAAAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AAACAAAAAAAAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `AACAAAAAAAAAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `ACAAAAAAAAAAAAAA` | 2 | 1 | 0 | 0.000244140625 | 0.00390625 | blind (balanced) |
| `CAAAAAAAAAAAAAAA` | 1 | 1 | -16 | 0.0009765625 | 0.015625 | route D (`m_16*V_q <= 256`) |
| `CAAAAAAAAAAAAAAC` | 1 | 0 | 16 | 0.0009765625 | 0.015625 | route A (`n_q==0,f_q>=1`), `V_q <= f_q^2/(h*m_16)` |
| all other 65518 over `{A,C}` | 0 | 0 | 0 | 0 | 0 | absent / no delta |

The route-A/route-D margin conditions are the same algebraic/variance conditions used in Lemma PM / boundary3 (not sample-concentration/budget certificates).

## 4. Mean-identity check

[finite-checked] For `S=AAAAAAAAAAAAAAAACAAAAAAAAAAAAAAC`, `P=AAAAAAAAAAAAAAAC`, the mean identity `E[Z_q^(r)] = f_q/h` was checked in two complementary exhaustive finite ways (together giving the Lemma-PM channel mean identity; the proof is Lemma PM). (i) Exhaustive symbol-pair unbiasedness identity `sum_{y in Sigma} K(y|x) M(q|y) = 1[q==x]` for all `x,q in Sigma` under `epsilon=1/20`. (ii) Exhaustive combinatorial start-window identity `(1/h) sum_s (1/m_r) sum_{c<m_r} 1[(S^inf)[s+c,s+c+r)==q] = f_q/h` for `r=2,L=17`, `r=3,L=18`, `r=4,L=19`, `r=5,L=20`, `r=6,L=21`, `r=7,L=22`, `r=8,L=23`, `r=9,L=24`, `r=10,L=25`, `r=11,L=26`, `r=12,L=27`, `r=13,L=28`, `r=14,L=29`, `r=15,L=30`, and `r=16,L=31` (selected occurring/absent q). For `p=16` the smallest valid `L` gives `4^L >= 4^17`, so direct channel/start/read enumeration is omitted for all `r>=2` and covered by the unbiasedness+combinatorial identity instead (same reasoning as boundary18 for `r>=3`). This is a finite exhaustive check, not a proof by itself; the proof is the Lemma-PM argument.

## 5. What this does not show

- No general theorem that every balanced or C_506 witness is certified at `r=p` with a budget-feasible sample count.
- No C_506/H_RR+ membership claim for this witness (not checked).
- No route-margin/sample-concentration/budget certificate for the `L>=400` main regime.
- No `c_B h^4/L` comparison.
- No claim that `r=p` is the smallest certifying `r` for this witness except by the checked `r=2,3,4,5,6,7,8,9,10,11,12,13,14,15,16` values.
- No closure of BAL, TWO, SHADOW, SAMECTX, XREP-RM, or milestone 2.
- No Lean proof.

## 6. Evidence / verifier

[verify_506_bal_pairmeter_boundary26.py](verify_506_bal_pairmeter_boundary26.py) (standard library only, `python3 -I`) checks:
- **[A]** witness structure, primitivity, non-purity, and same/different r-gram profile for `r<=15` / `r=16`.
- **[B]** all `2^r` pair/triple/4-gram/5-gram/6-gram/7-gram/8-gram/9-gram/10-gram/11-gram/12-gram/13-gram/14-gram/15-gram deltas over `{A,C}` are zero (fail-closed for r=2..15).
- **[C]** pinned r=16 delta values, route-A/route-D/balanced classification, and margin conditions.
- **[D]** exhaustive unbiasedness + combinatorial identity for r=2,3,4,5,6,7,8,9,10,11,12,13,14,15,16.
- **[E]** local link targets resolve and no-closure markers are present.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary26.py`.
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary26.py --mutate`.

## Ledger

**Question.** Give one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy` (M2, epsilon=1/20): either an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** Fail-closed obstruction + delta-level r=p certificate on an explicit p=16 witness. For `S=AAAAAAAAAAAAAAAACAAAAAAAAAAAAAAC`, `P=AAAAAAAAAAAAAAAC` (`p=16,h=32`, primitive, non-pure, not a rotation of `P^2`), all contiguous r-gram deltas are zero for `r=2,3,4,5,6,7,8,9,10,11,12,13,14,15` (`2^r` r-grams over `{A,C}` checked for each), so the contiguous-r pair-meter routes are fail-closed for every `r<p`. At `r=p=16`, the same witness has explicit route-A (`AAAAAAAAAAAAAAAA`,`CAAAAAAAAAAAAAAC`, delta 16) and route-D (`AAAAAAAAAAAAAAAC`,`CAAAAAAAAAAAAAAA`, delta -16) 16-grams with algebraic/variance margin conditions satisfied at `L=31,m_16=16`, while `AAAAAAAAAAAAAACA,AAAAAAAAAAAAACAA,AAAAAAAAAAAACAAA,AAAAAAAAAAACAAAA,AAAAAAAAAACAAAAA,AAAAAAAAACAAAAAA,AAAAAAAACAAAAAAA,AAAAAAACAAAAAAAA,AAAAAACAAAAAAAAA,AAAAACAAAAAAAAAA,AAAACAAAAAAAAAAA,AAACAAAAAAAAAAAA,AACAAAAAAAAAAAAA,ACAAAAAAAAAAAAAA` remain balanced. This is the p=16 instance of the Lemma-B3 profile/delta boundary (imported from boundary3), not a budget-feasible M2 certificate.

**Epistemic class.** [proved]: Lemma B3 profile identity / `r>=p` purity implication imported from boundary3; route/delta algebra imported from Lemma PM. [finite-checked]: witness primitivity/non-purity, same/different profile, all `r=2,3,4,5,6,7,8,9,10,11,12,13,14,15` deltas zero, all `r=16` delta/margin values, and exhaustive unbiasedness+combinatorial mean identities.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited Lemma PM / boundary3 / bal-meter facts as cited; `epsilon=1/20` exact channel.

**Evidence.** [verify_506_bal_pairmeter_boundary26.py](verify_506_bal_pairmeter_boundary26.py) (`--mutate` triggers failures in blocks A-E and exits 1).

**Failed approaches.** None (boundary/obstruction note; no closure attempted).

**Recommended next packet.** A budget-feasible `r=p` (or combined short-r) meter for an explicit small-`p` mixed regime with explicit `c_B h^4/L` comparison, or an explicit obstruction showing the `r>=p` delta certificate cannot be made budget-feasible in that regime. Both remain below M2 closure.

**Branch and commit.** `bal-pairmeter-boundary26-506` (this packet), based on `origin/optimal-noisy`.
