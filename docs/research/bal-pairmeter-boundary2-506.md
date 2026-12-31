# BAL pair-meter boundary 2: balanced C_506 witnesses are pair-blind, triple-certified (#506, M2)

**Status.** Small exact checked boundary note (research note, not audited, not Lean-checked). 2026-12-31, written on `research/506-s51-bal-pairmeter-boundary2-20261231` based on `origin/optimal-noisy`. Builds on [bal-meter-506.md](bal-meter-506.md) (Lemma PM, pair meter), [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md) (SC-PB / NPB algebraic obstruction), [balanced-highp-period2-506.md](balanced-highp-period2-506.md) (small balanced C_506/H_RR+ analogs), [balanced-highp-witness-506.md](balanced-highp-witness-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem, no milestone claim, no Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/`R_meter`.

## 0. Question

HANDOVER priority 4 (BAL pair-meter followup): pick one concrete BAL pair-meter boundary/gap not yet certified on `optimal-noisy` and give either an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

The contiguous-pair meter (Lemma PM, r=2) is blind when all pair deltas are zero (`delta_q = p f_q - n_q h = 0` for every pair `q`). [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md) gives an algebraic non-pure balanced witness outside the `C_506` membership check, and [balanced-highp-period2-506.md](balanced-highp-period2-506.md) gives small balanced primitive non-pure `C_506`/`H_RR+` members at `p=3,h=12`. The boundary/gap left explicit here is: on such a certified balanced `C_506` member, is the contiguous-pair meter fail-closed, and does a contiguous-triple (`r=3`) meter certify?

## 1. Witness family (small mixed balanced regime)

[finite-checked] The three witnesses below are the verified `p=3,h=12` balanced `H_RR+` members from [balanced-highp-period2-506.md](balanced-highp-period2-506.md) (independent finite check repeated here). They are small-`L` boundary witnesses (`L=7` or `8`, `h=12`), not `L>=400` main-regime instances.

| `S` | `P` | `h` | `p` | `L` checked | rr_analysis |
|---|---|---:|---:|---:|---|
| `ACAACAAACAAC` | `AAC` | 12 | 3 | 7,8 | member True, J=1, gap/dom/r1/r2/r5/r6/r7/c506 True, gcd_nc=1 |
| `GCGCCGCCCGCC` | `CCG` | 12 | 3 | 7 | member True, J=1, gap/dom/r1/r2/r5/r6/r7/c506 True, gcd_nc=1 |
| `AATATAATAAAT` | `AAT` | 12 | 3 | 7 | member True, J=1, gap/dom/r1/r2/r5/r6/r7/c506 True, gcd_nc=1 |

For each: `S` is primitive, not a rotation of `P^(h/p)`, and the period-`p` run of `P` has length >= `L-1` (main witness: max run 7 at `L=7`).

## 2. Pair-meter fail-closed boundary (r=2)

[proved algebra + finite-checked on witnesses] For a contiguous pair `q`, `delta_q := p*f_q - n_q*h`, where `f_q=c_S(q)` and `n_q=c_P(q)` are cyclic pair counts. Lemma PM (route D) requires `delta_q != 0`; route A requires `n_q==0` and `f_q>=1`, which implies `delta_q = p*f_q != 0`.

For every witness above and every one of the 16 DNA pairs `q`, `delta_q == 0` (equivalently `f_q = (h/p)*n_q = 4*n_q`). Concretely for the main witness `S=ACAACAAACAAC`, `P=AAC`:

| pair `q` | `f_q` | `n_q` | `delta_q` |
|---|---:|---:|---:|
| `AA` | 4 | 1 | 0 |
| `AC` | 4 | 1 | 0 |
| `CA` | 4 | 1 | 0 |
| all others | 0 | 0 | 0 |

Therefore no contiguous-pair route-A and no contiguous-pair route-D certificate exists for these witnesses. The contiguous-pair meter is **fail-closed/blind** on this explicit balanced `C_506` witness family. This is a boundary/gap instance for the pair meter, not a general impossibility claim.

## 3. Triple-meter certificate (r=3, same witnesses)

[proved by the same argument as Lemma PM's general-r remark; finite-checked on witnesses] For a contiguous triple `q=q1q2q3` and `m_r := p*floor((L-r+1)/p)`, define
`G_q^(3)(Y,c) := M(q1,Y[c]) M(q2,Y[c+1]) M(q3,Y[c+2])`, `Z_q^(3)(Y) := (1/m_r) sum_{c=0}^{m_r-1} G_q^(3)(Y,c)`.
The same independence/unbiasedness argument as Lemma PM gives `E[Z_q^(3)] = f_q/h` and `Var(Z_q^(3) | S) <= 5*rho^3/m_r + V_q` (distance-<3 covariance terms), with `V_q := (1/h) sum_s (cnt_q(s,m_r)/m_r - f_q/h)^2`. The route-A/route-D rounding identities are unchanged: `delta_q^(3)=p*f_q-n_q*h` is winding-free (J=1), route A applies when `n_q==0,f_q>=1`, route D when `delta_q!=0` and `m_r*V_q <= delta_q^2`.

For the main witness (`S=ACAACAAACAAC`, `P=AAC`, `L=7`, `h=12`, `p=3`, `m_3=3`):

| triple `q` | `f_q` | `n_q` | `delta_q` | `V_q` | `m_3*V_q` | certificate |
|---|---:|---:|---:|---:|---:|---|
| `AAA` | 1 | 0 | 3 | 1/48 | 0.0625 | route A (`n_q==0,f_q>=1`), `V_q <= f_q^2/(h*m_3)` |
| `CAC` | 1 | 0 | 3 | 1/48 | 0.0625 | route A |
| `AAC` | 3 | 1 | -3 | 1/48 | 0.0625 | route D (`m_3*V_q <= 9`) |
| `CAA` | 3 | 1 | -3 | 1/48 | 0.0625 | route D |
| `ACA` | 4 | 1 | 0 | 1/54 | 0.0556 | blind (balanced) |

Thus r=3 is **not** blind on this witness: `AAA` gives a route-A certificate and `AAC` gives a route-D certificate. The balanced triple `ACA` shows the boundary is local to the statistic, not a whole-word obstruction.

The other two witnesses have the same boundary pattern (all r=2 deltas zero; some r=3 route-A and route-D deltas nonzero; some r=3 delta zero). Explicit nonzero r=3 examples: `GCGCCGCCCGCC` has `CCC` (1,0,3) and `CCG` (3,1,-3); `AATATAATAAAT` has `AAA` (1,0,3) and `AAT` (3,1,-3).

## 4. Exact finite mean check

[finite-checked] For the main witness and selected r=2/r=3 patterns, the mean identity `E[Z_q^(r)] = f_q/h` was checked by exhaustive enumeration over all 12 starts and all `4^7` observed reads of length `L=7` under the exact `epsilon=1/20` symmetric-substitution channel (weights `K(y|x)` and inverse `M(w,y)`). The same exhaustive mean check was run for `CCC` and `CCG` on `GCGCCGCCCGCC`. This is a finite exhaustive check, not a proof by itself; the proof is the Lemma-PM argument.

## 5. What this does not show

- No general theorem that every balanced C_506 pair-meter failure is triple-certified.
- No HIGH-P-parameter (`p=300,h=5100,L=1000`) balanced C_506 construction or obstruction.
- No claim about the `L>=400` main regime beyond these small-`L` boundary witnesses.
- No new XREP-RM branch, no `c_RM/R_struct/R_meter` change, no budget-feasible M2 certificate for the main regime.
- No closure of BAL, TWO, SHADOW, SAMECTX, XREP-RM, or milestone 2.
- No Lean proof.

## 6. Evidence / verifier

[verify_506_bal_pairmeter_boundary2.py](verify_506_bal_pairmeter_boundary2.py) (standard library, `python3 -I`) checks:
- **[A]** the three balanced witnesses are primitive non-pure C_506/H_RR+ members with all pair deltas zero.
- **[B]** contiguous-pair meter is fail-closed on all 16 pairs for all witnesses (all `delta_q==0`, no route-A pair).
- **[C]** contiguous-triple meter has explicit route-A and route-D certificates and satisfies margin conditions; main-witness triple values are pinned.
- **[D]** exhaustive channel/start/read mean identity for selected r=2 and r=3 cases.
- **[E]** local link targets resolve.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary2.py`.
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary2.py --mutate`.

## Ledger

**Question.** Give one concrete BAL pair-meter boundary/gap not yet certified on `optimal-noisy` (M2, epsilon=1/20): either an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** On three explicit balanced primitive non-pure C_506/H_RR+ witnesses (`ACAACAAACAAC/AAC`, `GCGCCGCCCGCC/CCG`, `AATATAATAAAT/AAT`; `p=3,h=12`, `L=7/8`, rr_analysis member True), the contiguous-pair meter is fail-closed: all 16 pair deltas are zero (`delta_q = p*f_q-n_q*h = 0`), so no pair route-A and no pair route-D certificate exists. On the same witnesses the contiguous-triple (`r=3`) meter is not blind: the main witness has route-A triples `AAA,CAC` (`f=1,n=0,delta=3`) and route-D triples `AAC,CAA` (`f=3,n=1,delta=-3`, `m_3*V_q=0.0625 <= 9`), while `ACA` remains balanced (`delta=0`). The mean identity was exhaustively checked over all starts and all `4^L` reads for selected r=2,3 cases. This is a small-L mixed balanced boundary witness (fail-closed at r=2, certified at r=3), not a general or main-regime closure claim.

**Epistemic class.** [proved]: delta/route algebra and the r=3 mean/variance/margin form by the same argument as Lemma PM (general-r remark). [finite-checked]: witness membership, all pair/triple delta values, margin inequalities, and exhaustive channel mean identity.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited Lemma PM / balanced-highp small-analog facts; `epsilon=1/20` exact channel.

**Evidence.** [verify_506_bal_pairmeter_boundary2.py](verify_506_bal_pairmeter_boundary2.py) (`OK`, `--mutate` catches all 5 blocks); [verify_506_balanced_highp_period2.py](verify_506_balanced_highp_period2.py); [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py).

**Failed approaches.** None (boundary/obstruction note; no closure attempted).

**Recommended next packet.** Either (a) lift this boundary to a larger/high-period balanced C_506 family (construct or rule out a balanced HIGH-P-parameter member and test r>=3 meters), or (b) give a budget-feasible r>=3/combined meter for the balanced small-p mixed regime with explicit `c_B h^4/L` comparison. Both remain below M2 closure.

**Branch and commit.** `research/506-s51-bal-pairmeter-boundary2-20261231` (this packet), based on `origin/optimal-noisy`.
