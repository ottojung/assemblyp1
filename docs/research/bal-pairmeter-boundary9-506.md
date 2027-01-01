# BAL pair-meter boundary 9: non-simple balanced witness ABAAAB certified at r=p (#506, M2, epsilon=1/20)

**Status.** Small exact checked boundary step (research note, not audited, not Lean-checked). 2027-01-01, written on `research/506-s51-bal-pairmeter-boundary9-20270101` based on `origin/optimal-noisy`. Builds on [bal-meter-506.md](bal-meter-506.md) (Lemma PM, Proposition BAL-PM/BAL-OB; audited PASS with repair R-BALM-1), [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md) (Lemma SC-PB; simple-cycle pair-balance, non-simple gap), and [bal-pairmeter-boundary7-audit-506.md](bal-pairmeter-boundary7-audit-506.md) (audit of the fail-closed witness `S=ABAAAB`, `P=ABA`, with no `r>=3` claim). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem beyond the small structural observation recorded here, no milestone claim, no Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/`R_meter`.

## 0. Question

HANDOVER priority 4 (BAL pair-meter followup): pick one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy`, and give an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

Boundary7 left the `r >= 3` gram-meter question for its non-simple balanced witness `S = ABAAAB`, `P = ABA` (`p = 3`, `h = 6`) explicitly open ("no claim about `r >= 3` gram meters"). Boundary8 then certified a different non-simple witness at `r = p`. The remaining gap taken here is: on Boundary7's witness, does the contiguous `r`-gram meter certify at `r = p = 3`, and do the route-A/route-D margin conditions hold? (This is a separate boundary from Boundary8's witness; it is not a general theorem.)

## 1. Setup / notation

Exactly `epsilon = 1/20` symmetric substitution on `Sigma = {A,C,G,T}`; inverse channel `M(w,y) = 59/56` if `w == y` else `-1/56`; unbiasedness and second moment as in [bal-meter-506.md](bal-meter-506.md). The witness uses two distinct nucleotides `A,B` (no `C,G` occur in `S` or `P`); all other symbols are unused but the four-letter channel is retained. Primitive circular singleton own-length-`L`-spectrum fibre truth `S` of unknown length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`.

For a `J=1` period-`p` run word `P` and contiguous `r`-gram `q in Sigma^r`, write `f_q := c_S(q)`, `n_q := c_{P^inf}(q)` (phases `phi mod p`), and `delta_q^(r) := p*f_q - n_q*h`. The contiguous-`r` meter is the Lemma-PM specialization `Z_q^(r)(Y) := (1/m_r) sum_{c=0}^{m_r-1} prod_{i=0}^{r-1} M(q_i, Y[c+i])`, `m_r := p*floor((L-r+1)/p)`, with mean `E[Z_q^(r)] = f_q/h` [imported, Lemma PM]. Route A applies when `n_q == 0` and `f_q >= 1`; route D applies when `delta_q != 0` (plus the spatial-variance condition).

## 2. Witness (Boundary7-W, unchanged)

**Witness B9-W.** [finite-checked]

| quantity | value |
|---|---|
| truth `S` | `ABAAAB` |
| run word `P` | `ABA` |
| length `h` | 6 |
| period `p` | 3 |
| `h/p` | 2 |
| read length used for checks | `L = 5` |

`S` is primitive and is not a rotation of `P^2 = ABAABA`; `P` is non-simple (letter `A` repeats, so `P` is not a simple cycle). The cyclic pair counts are `f_AA = f_AB = f_BA = 2` and all other `f_q = 0`; the phase counts of `P` are `n_AA = n_AB = n_BA = 1` and all other `n_q = 0`. Consequently

`delta_q^(2) = 3*f_q - n_q*6 = 0` for every pair `q in Sigma^2`.

So:

1. **Route A inapplicable at r=2:** every pair with `f_q >= 1` has `n_q = 1`; there is no absent pair.
2. **Route D inapplicable at r=2:** every `delta_q^(2) = 0`, so there is no nonzero winding-free signal.

Thus the BAL pair meter is fail-closed on this witness at `r=2` (all 16 pair deltas zero, no route-A pair). This is the non-simple analogue of the simple-cycle obstruction gap: Lemma SC-PB's simple-cycle hypothesis is necessary.

## 3. Certified at r = p = 3

By the purity boundary (Lemma PM / structural profile identity), for a non-pure `J=1` truth with period `p`, all `delta_q^(r)` can vanish only when `r < p`; at `r >= p` some `r`-gram must have nonzero delta. Here `p = 3`, so `r = 3` is the first certifying gram length. With `L = 5`, `m_3 = p*floor((L-3+1)/p) = 3*floor(3/3) = 3`:

| triple `q` | `f_q` | `n_q` | `delta_q^(3)` | `V_q` | `m_3*V_q` | route status |
|---|---:|---:|---:|---:|---:|---|
| `AAA` | 1 | 0 | +3 | 1/36 | 1/12 | route A (`n_q==0, f_q>=1`), `V_q <= f_q^2/(h*m_3)` |
| `BAB` | 1 | 0 | +3 | 1/36 | 1/12 | route A |
| `BAA` | 1 | 1 | -3 | 1/36 | 1/12 | route D (`m_3*V_q <= delta_q^2`) |
| `AAB` | 1 | 1 | -3 | 1/36 | 1/12 | route D |
| `ABA` | 2 | 1 | 0 | 1/27 | 1/9 | balanced (blind) |

All other 59 triples over `Sigma` have `f_q = n_q = 0` and `delta = 0`. The route-A variance condition holds: `1/36 <= 1/(6*3) = 1/18`. The route-D variance condition holds: `1/12 <= 9`. The balanced triple `ABA` shows the boundary is local to the statistic, not a whole-word obstruction, exactly as in the simple-cycle and Boundary8 cases.

## 4. Mean-identity check

For `S = ABAAAB`, `P = ABA`, `L = 5`, the mean identity `E[Z_q^(r)] = f_q/h` was checked by exhaustive enumeration over all 6 starts and all `4^5 = 1024` observed reads under the exact `epsilon = 1/20` symmetric-substitution channel (weights `K(y|x)`, inverse `M(w,y)`) for selected `r=2` patterns (`AA`, `AB`, `BA`) and `r=3` patterns (`AAA`, `BAB`, `BAA`, `AAB`, `ABA`). This is a finite exhaustive check, not a proof by itself; the proof is the Lemma-PM argument.

## 5. What this does not show

- No general theorem that every non-simple balanced witness is certified at `r = p`; only this explicit witness.
- No claim about `L >= 400` main-regime instances or `C_506` membership.
- No budget comparison against `c_B*h^4/L` (this is a small-`L` boundary witness).
- No new XREP-RM branch, no change to `c_RM`, `R_struct`, or `R_meter`, no closure of BAL, TWO, SHADOW, SAMECTX, XREP-RM, or milestone 2.
- No Lean proof.

## 6. Evidence / verifier

[verify_506_bal_pairmeter_boundary9.py](verify_506_bal_pairmeter_boundary9.py) (standard library, `python3 -I`) checks:

- **[A]** witness is primitive, non-pure, non-simple, with all 16 pair deltas zero and no route-A pair.
- **[B]** contiguous-triple meter has explicit route-A (`AAA`, `BAB`) and route-D (`BAA`, `AAB`) certificates with margin conditions; `ABA` remains balanced.
- **[C]** boundary: `r=2 < p` all-zero is possible (fail-closed); `r=3 >= p` has nonzero delta.
- **[D]** exhaustive channel/start/read mean identity for selected `r=2,3` cases.
- **[E]** local link targets resolve.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary9.py`.
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary9.py --mutate`.

## Ledger

**Question.** Give one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy` (M2, epsilon=1/20): either an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** On the non-simple balanced witness `S = ABAAAB`, `P = ABA` (`p=3, h=6, L=5`), the contiguous-pair meter is fail-closed (all 16 pair deltas zero, no route-A pair, no route-D signal). At `r = p = 3` the contiguous-triple meter is not blind: route-A triples `AAA`, `BAB` (`f=1, n=0, delta=+3`, `V=1/36 <= 1/18`) and route-D triples `BAA`, `AAB` (`f=1, n=1, delta=-3`, `m_3*V=1/12 <= 9`), while `ABA` remains balanced (`delta=0`). The mean identity was exhaustively checked over all 6 starts and all `4^5` reads. This is a small-`L` non-simple boundary witness (fail-closed at r=2, certified at r=3), not a general or main-regime closure claim.

**Epistemic class.** [proved]: delta/route algebra, margin inequalities, and the r>=p purity consequence as a structural observation. [finite-checked]: witness membership, all pair/triple delta values, margin conditions, and exhaustive channel mean identity.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited Lemma PM and Lemma SC-PB; `epsilon=1/20` exact channel; `L=5, h=6`.

**Evidence.** [verify_506_bal_pairmeter_boundary9.py](verify_506_bal_pairmeter_boundary9.py) (`OK`, `--mutate` catches all 5 blocks).

**Failed approaches.** None (boundary/obstruction note; no closure attempted).

**Recommended next packet.** Either (a) lift this boundary to a larger/high-period non-simple balanced family (construct or rule out a non-simple balanced `C_506` member and test `r>=p` meters), or (b) give a budget-feasible `r>=p`/combined meter for non-simple balanced witnesses with explicit `c_B*h^4/L` comparison. Both remain below M2 closure.

**Branch and commit.** `research/506-s51-bal-pairmeter-boundary9-20270101` (this packet), based on `origin/optimal-noisy`.