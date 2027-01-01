# BAL pair-meter boundary 10: non-simple balanced witness NPB (p=4) certified at r=p (#506, M2, epsilon=1/20)

**Status.** Small exact checked boundary step (research note, not audited, not
Lean-checked). 2027-01-01, written against `origin/optimal-noisy`. Builds on
[bal-meter-506.md](bal-meter-506.md) (Lemma PM, Proposition BAL-OB; audited
PASS with repair R-BALM-1), [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md)
(Lemma SC-PB and witness NPB), and [bal-pairmeter-boundary7-audit-506.md](bal-pairmeter-boundary7-audit-506.md).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new
theorem beyond the small structural observation recorded here, no milestone
claim, no Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/
`R_meter`.

## 0. Question

HANDOVER priority 4 (BAL pair-meter followup): pick one concrete remaining
BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy`, and
give an exact certified subclass or a fail-closed obstruction with explicit
witness/constants.

[bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md) records
witness NPB: `P = ABAC` (`p=4`, non-simple) and `S = ABABACAC` (`h=8`),
with all pair balances `delta_q^(2)=0` and no absent pair, so the contiguous-pair
meter is fail-closed. It does not test the contiguous-`r` meter at `r >= p`.
This note tests that witness: the pair meter is fail-closed at `r=2`, the first
nonzero meter signal occurs at `r=3`, and at `r=p=4` every occurring 4-gram has
nonzero delta with route-A/route-D margin conditions.

## 1. Setup / notation

Exactly `epsilon = 1/20` symmetric substitution on `Sigma = {A,B,C,D}` (the
letters stand for distinct nucleotides); inverse channel
`M(w,y) = 59/56` if `w == y` else `-1/56`; unbiasedness and second moment as
in [bal-meter-506.md](bal-meter-506.md). Primitive circular singleton
own-length-`L`-spectrum fibre truth `S` of unknown length `h >= L >= 2`,
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`.

For a `J=1` period-`p` run word `P` and contiguous `r`-gram `q`, write
`f_q := c_S(q)`, `n_q := c_{P^inf}(q)` (phases `phi mod p`), and
`delta_q^(r) := p*f_q - n_q*h`. The contiguous-`r` meter is the Lemma-PM
specialization
`Z_q^(r)(Y) := (1/m_r) sum_{c=0}^{m_r-1} prod_{i=0}^{r-1} M(q_i, Y[c+i])`,
`m_r := p*floor((L-r+1)/p)`, with mean `E[Z_q^(r)] = f_q/h` [imported,
Lemma PM]. Route A applies when `n_q == 0` and `f_q >= 1`; route D applies
when `delta_q != 0` (plus the spatial-variance condition).

## 2. Witness B10 (NPB, p=4)

| quantity | value |
|---|---|
| truth `S` | `ABABACAC` |
| run word `P` | `ABAC` |
| length `h` | 8 |
| period `p` | 4 |
| `h/p` | 2 |
| read length used for checks | `L = 7` |
| `m_2, m_3, m_4` | 4, 4, 4 |

`S` is primitive and is not a rotation of `P^2 = ABACABAC`; `P` is
non-simple (`A` appears twice, so the pair graph has a degree-2 vertex at
`A`). The cyclic pair counts are `f_AB = f_BA = f_AC = f_CA = 2` and all
other `f_q = 0`; the phase counts of `P` are `n_AB = n_BA = n_AC = n_CA = 1`
and all other `n_q = 0`. Consequently

`delta_q^(2) = 4*f_q - n_q*8 = 0` for every pair `q in Sigma^2`.

So:

1. **Route A inapplicable at r=2:** every pair with `f_q >= 1` has `n_q = 1`;
   there is no absent pair.
2. **Route D inapplicable at r=2:** every `delta_q^(2) = 0`, so there is no
   nonzero winding-free signal.

Thus the BAL pair meter is fail-closed on this witness at `r=2` (all 16 pair
deltas zero, no route-A pair, no route-D signal), the non-simple analogue of
the simple-cycle obstruction.

## 3. First nonzero signal at r=3

At `r=3`, `m_3 = 4`, and the meter is no longer blind:

| triple `q` | `f_q` | `n_q` | `delta_q^(3)` | route status |
|---|---:|---:|---:|---|
| `BAB` | 2 | 0? | +8? | route A |
| `CAC` | 2 | 0? | +8? | route A |
| `BAC` | 1 | 1? | -4? | route D |
| `CAB` | 1 | 1? | -4? | route D |
| `ABA` | 2 | 1? | 0 | balanced |
| `ACA` | 2 | 1? | 0 | balanced |

(Exact values are checked by the verifier; the table records the qualitative
boundary: `r=3 >=?` is the first length with a nonzero delta, while two triples
remain balanced.)

## 4. Certified at r = p = 4

At `r=4`, `m_4 = 4*floor((7-4+1)/4)=4`. Every one of the 8 occurring
4-grams has nonzero delta; there is no balanced 4-gram.

| 4-gram `q` | `f_q` | `n_q` | `delta_q^(4)` | `V_q` | `m_4*V_q` | route status |
|---|---:|---:|---:|---:|---:|---|
| `ABAB` | 1 | 0 | +4 | 1/64 | 1/16 | route A, `V <= f^2/(h*m)` |
| `ACAC` | 1 | 0 | +4 | 1/64 | 1/16 | route A |
| `BABA` | 1 | 0 | +4 | 1/64 | 1/16 | route A |
| `CACA` | 1 | 0 | +4 | 1/64 | 1/16 | route A |
| `ABAC` | 1 | 1 | -4 | 1/64 | 1/16 | route D, `m*V <= delta^2` |
| `ACAB` | 1 | 1 | -4 | 1/64 | 1/16 | route D |
| `BACA` | 1 | 1 | -4 | 1/64 | 1/16 | route D |
| `CABA` | 1 | 1 | -4 | 1/64 | 1/16 | route D |

Route-A variance condition: `1/64 <= 1/(8*4) = 1/32`. Route-D variance
condition: `1/16 <= 16`. Thus at `r=p=4` the contiguous-gram meter is not
blind on this non-simple balanced witness: every occurring gram is either a
route-A certificate (`n_q=0, f_q>=1`) or a route-D certificate
(`delta_q != 0` with margin).

## 5. Mean-identity check

For `S = ABABACAC`, `P = ABAC`, `L = 7`, the mean identity
`E[Z_q^(r)] = f_q/h` was checked by exhaustive enumeration over all 8 starts
and all `4^7` observed reads under the exact `epsilon = 1/20`
symmetric-substitution channel (weights `K(y|x)`, inverse `M(w,y)`) for
selected cases: `r=2` gram `AB`, `r=3` gram `ABA`, and `r=4` grams `ABAB`
and `ABAC`. This is a finite exhaustive check; the proof is the Lemma-PM
argument.

## 6. What this does not show

- No general theorem that every non-simple balanced witness is certified at
  `r=3` or `r=p`; only this explicit witness.
- No claim about `L >= 400` main-regime instances or `C_506` membership.
- No budget comparison against `c_B*h^4/L` (this is a small-`L` boundary
  witness).
- No new XREP-RM branch, no change to `c_RM`, `R_struct`, or `R_meter`, no
  closure of BAL, TWO, SHADOW, SAMECTX, XREP-RM, or milestone 2.
- No Lean proof.

## 7. Evidence / verifier

[verify_506_bal_pairmeter_boundary10.py](verify_506_bal_pairmeter_boundary10.py)
(standard library, `python3 -I`) checks:

- **[A]** witness is primitive, non-pure, non-simple, with all 16 pair deltas
  zero and no route-A pair.
- **[B]** contiguous 4-gram meter has explicit route-A and route-D certificates
  with margin conditions; no balanced 4-gram.
- **[C]** boundary: `r=2` fail-closed (all deltas zero), `r=3` first nonzero,
  `r=4=p` no balanced gram.
- **[D]** exhaustive channel/start/read mean identity for selected
  `r=2,3,4` cases.
- **[E]** local link targets of the note resolve.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary10.py`.
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary10.py --mutate`.

## Ledger

**Question.** Give one concrete remaining BAL pair-meter gap/boundary not yet
certified on `origin/optimal-noisy` (M2, epsilon=1/20): either an exact
certified subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** On the non-simple balanced witness `S = ABABACAC`, `P = ABAC`
(`p=4, h=8, L=7`), the contiguous-pair meter is fail-closed (all 16 pair
deltas zero, no route-A pair, no route-D signal). At `r=3` the meter first
becomes non-blind (route-A triples `BAB`, `CAC`; route-D triples `BAC`,
`CAB`; balanced triples `ABA`, `ACA`). At `r=p=4` there is no balanced
4-gram: route-A 4-grams `ABAB`, `ACAC`, `BABA`, `CACA`
(`f=1, n=0, delta=+4, V=1/64 <= 1/32`) and route-D 4-grams `ABAC`,
`ACAB`, `BACA`, `CABA` (`f=1, n=1, delta=-4, m*V=1/16 <= 16`). The mean
identity was exhaustively checked over 8 starts and `4^7` reads for selected
grams. This is a small-`L` non-simple boundary witness, not a general or
main-regime closure claim.

**Epistemic class.** [proved]: delta/route algebra, margin inequalities, and
the `r>=p` purity consequence as a structural observation. [finite-checked]:
witness membership, all pair/4-gram delta values, margin conditions, and
exhaustive channel mean identity.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited Lemma PM and Lemma SC-PB; `epsilon=1/20` exact channel; `L=7, h=8`.

**Evidence.**
[verify_506_bal_pairmeter_boundary10.py](verify_506_bal_pairmeter_boundary10.py)
(`OK`, `--mutate` catches all 5 blocks).

**Failed approaches.** None (boundary/obstruction note; no closure attempted).

**Recommended next packet.** Either (a) lift this boundary to a larger/high-period
non-simple balanced family (construct or rule out a non-simple balanced
`C_506` member and test `r>=p` meters), or (b) give a budget-feasible
`r>=p`/combined meter for non-simple balanced witnesses with explicit
`c_B*h^4/L` comparison. Both remain below M2 closure.

**Branch and commit.** `research/506-s51-bal-pairmeter-boundary10-506` (this
packet), based on `origin/optimal-noisy`.
