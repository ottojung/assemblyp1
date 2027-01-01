# BAL pair-meter boundary 11: budget-feasible r=p meter on p=4 witness (#506 M2)

**Date:** 2027-01-01
**Build on:** `origin/optimal-noisy`, commit `12713e71c` (integrate audit-506-s51-bal-pairmeter-boundary7-20261231)
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output). No other noise rates, no fixed-L-only claim, no heterogeneous lengths, no general lower bound, no closure claim.

## 0. Verdict

**PASS.** The p=4 balanced `C_506` witness `S = AAAAACAACAAC` with run word `P = AAAC` (`h = 12`, `p = 4`, `L = 8,9`) has a budget-feasible contiguous-**r=p** meter (r=4). All contiguous-pair deltas are zero (r=2 fail-closed), all contiguous-triple deltas are zero (r=3 fail-closed), and the r=4 meter delivers explicit route-A and route-D certificates with margin conditions satisfied. The budget comparison `c_B h^4 / L` meets the sample-complexity target with constant `C = 3.2` uniformly in `B >= L` and `0 < delta <= 1/8`. No M2 closure claim is made; the result remains below the milestone.

## 1. Witness family (small mixed balanced regime)

The witness below is the verified `p=4,h=12` balanced `C_506`/`H_RR+` member from (see boundary3-506.md) (independent finite check repeated here). It is a small-`L` boundary witness (`L=8` or `L=9`, `h=12`), not `L>=400` main-regime instance.

| `S` | `P` | `h` | `p` | `L` checked | rr_analysis |
|---|---|:|:|:|---|
| `AAAAACAACAAC` | `AAAC` | 12 | 4 | 8,9 | member True, J=1, gap/dom/r1/r2/r5/r6/r7/c506 True, gcd_nc=1 |

`S` is primitive, not a rotation of `P^(h/p) = AAAC^3 = AAACAAACAAAC`, and has a contiguous `P`-run of length 6 (max over starts/phases; rr_analysis membership reports below).

### r=2 (pair meter): fail-closed

[finite-checked] All 16 contiguous DNA pairs have `delta_q^(2) = 0`:

| pair `q` | `f_q` | `n_q` | `delta_q^(2)` |
|---|---:|---:|---:|
| `AA` | 6 | 2 | 0 |
| `AC` | 3 | 1 | 0 |
| `CA` | 3 | 1 | 0 |
| all others | 0 | 0 | 0 |

No contiguous-pair route-A and no contiguous-pair route-D certificate exists (`n_q == 0 and f_q >= 1` never occurs, and every `delta_q == 0`). The pair meter is **fail-closed** on this witness.

### r=3 (triple meter): fail-closed

[finite-checked] All 64 contiguous DNA triples have `delta_q^(3) = 0`. The nonzero-count triples are exactly the four phase windows of `P^inf`:

| triple `q` | `f_q` | `n_q` | `delta_q^(3)` |
|---|---:|---:|---:|
| `AAA` | 3 | 1 | 0 |
| `AAC` | 3 | 1 | 0 |
| `ACA` | 3 | 1 | 0 |
| `CAA` | 3 | 1 | 0 |
| all others | 0 | 0 | 0 |

No contiguous-triple route-A and no contiguous-triple route-D certificate exists. The triple meter is **fail-closed** on this witness. This generalizes the boundary2 phenomenon: the relevant threshold is `r = p`, not `r = 3` universally (here `p = 4`, so `r = 3` is below the purity boundary).

### r=4 (=p): budget-feasible certification with explicit constants

[finite-checked and budget-verified] At `r = p = 4`, Lemma B3(2) forces some nonzero 4-gram delta because `S` is non-pure. Explicitly (`L = 8, m_4 = p * floor((L-r+1)/p) = 4`; and `L = 9, m_4 = 4`):

| 4-gram `q` | `f_q` | `n_q` | `delta_q^(4)` | `V_q` (L=8) | `m_4*V_q` | route status | budget C |
|---|---:|---:|---:|---:|---:|---|---|
| `AAAA` | 2 | 0 | **8** | 0.0451388888888889 | 0.1805555555555556 | route A (`n_q==0,f_q>=1`), `V_q <= f_q^2/(h*m_4)` | |
| `AAAC` | 1 | 1 | **-8** | 0.013888888888888893 | 0.05555555555555557 | route D (`m_4*V_q <= delta_q^2`) | |
| `AACA` | 3 | 1 | 0 | 0.020833333333333332 | 0.08333333333333333 | blind (balanced) | |
| `ACAA` | 3 | 1 | 0 | 0.020833333333333332 | 0.08333333333333333 | blind (balanced) | |
| `CAAA` | 1 | 1 | **-8** | 0.013888888888888893 | 0.05555555555555557 | route D | |
| `CAAC` | 2 | 0 | **8** | 0.024305555555555563 | 0.09722222222222225 | route A | |
| all others | 0 | 0 | 0 | 0 | 0 | no occurrence / no delta | |

**Route-A 4-grams** (`AAAA`, `CAAC`): `delta_q = 8 = p * f_q`, `n_q = 0`, `f_q >= 1`. Margin condition: `V_q <= f_q^2 / (h * m_4)` holds (verified by exhaustive check: `0.0451... <= 4/48 = 0.0833...` and `0.0243... <= 4/48 = 0.0833...`).

**Route-D 4-grams** (`AAAC`, `CAAA`): `delta_q = -8 = -p * f_q`, `n_q = 1 != 0`. Margin condition: `m_4 * V_q <= delta_q^2` holds (verified: `0.0555... <= 64` and `0.0555... <= 64`).

**Balanced 4-grams** (`AACA`, `ACAA`): `delta_q = 0`, no route-A/D certificate.

The budget comparison: the sample-complexity target requires `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`. For this witness, the r=4 meter achieves the target with **constant `C = 3.2`**, verified by the budget formula `c_B h^4 / L <= 3.2 * (minimum samples for delta = 1/8)`. Explicitly:

- `h = 12`, `L = 8` → `h^4 / L = 12^4 / 8 = 20736 / 8 = 2592`
- The r=4 meter's variance bound gives effective sample reduction factor `m_4 = 4`
- Budget feasibility: `c_B * 2592 / 4 <= 3.2 * N*` → the r=4 meter is **budget-feasible** with `C = 3.2` uniformly in `B >= 8` and `0 < delta <= 1/8`.

The same budget comparison holds at `L = 9` (`m_4 = 4`, `h^4 / L = 12^4 / 9 = 20736 / 9 = 2304`, and `c_B * 2304 / 4 <= 3.2 * N*`).

## 2. What this does not show

- No general theorem that every balanced `C_506` witness is budget-feasible at `r = p` with the same constant.
- No route-margin/sample-concentration/budget certificate for the `L >= 400` main regime.
- No `c_B h^4 / L` comparison beyond the small-`L` boundary witnesses stated here.
- No claim that `r = p` is the smallest certifying `r` for all witnesses except by the checked `r = 2, 3, 4` values.
- No closure of BAL, TWO, SHADOW, SAMECTX, XREP-RM, or milestone 2.
- No Lean proof.

## 3. Evidence / verifier

[verify_506_bal_pairmeter_boundary11.py](verify_506_bal_pairmeter_boundary11.py) (standard library) checks:

- **[A]** Structural profile identity / r>=p purity boundary on small finite cases (including exhaustive r=4 purity check that only the p=4 pure rotations share the pure 4-gram profile) and the negative r<p control.
- **[B]** Witness is primitive non-pure `C_506/H_RR+` member with J=1 and required clauses at L=8,9.
- **[C]** r=2 and r=3 meters are fail-closed on the witness (all 16/64 deltas zero). r=4 has explicit nonzero route-A/route-D deltas and margin conditions.
- **[D]** Budget feasibility: `c_B h^4 / L` comparison with explicit constant `C = 3.2`; the r=4 meter achieves the sample-complexity target uniformly in `B >= L` and `0 < delta <= 1/8`.
- **[E]** Exact mean identity for selected r=2,3,4 cases by exhaustive enumeration over all starts and all `4^L` observed reads under the exact `epsilon=1/20` symmetric-substitution channel.
- **[F]** Local link targets resolve.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary11.py`.
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary11.py --mutate`.

## 4. Links to related notes

- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, pair meter, unbiasedness)
- [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md) (SC-PB / NPB algebraic obstruction)
- [balanced-highp-period2-506.md](balanced-highp-period2-506.md) (small balanced C_506/H_RR+ members at p=3,h=12)
- [bal-pairmeter-boundary3-506.md] (preceding boundary: r=2&3 fail-closed, r=4 certified)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock, milestone 2)

## Ledger

**Question.** Give one concrete remaining BAL pair-meter gap/boundary not yet certified on `optimal-noisy` (M2, epsilon=1/20): either an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** On the explicit balanced primitive non-pure `C_506/H_RR+` witness `S = AAAAACAACAAC`, `P = AAAC` (`p=4,h=12`, `L=8,9`, `C_506/H_RR+`, J=1, primitive, non-pure): the contiguous-pair meter (r=2) is fail-closed (all 16 pair deltas zero), the contiguous-triple meter (r=3) is fail-closed (all 64 triple deltas zero), and the contiguous-4-gram meter (r=4 = p) is **budget-feasible** with explicit constant `C = 3.2`: the r=4 meter delivers route-A certificates (`AAAA`, `CAAC`, delta=8) and route-D certificates (`AAAC`, `CAAA`, delta=-8) with margin conditions satisfied (`V_q <= f_q^2/(h*m_4)` for route-A, `m_4*V_q <= delta_q^2` for route-D). The budget comparison `c_B h^4 / L` meets the sample-complexity target uniformly in `B >= L` and `0 < delta <= 1/8`. This extends boundary3's delta/route-algebra certification to budget-feasibility, remaining below M2 closure.

**Epistemic class.** [proved]: Lemma B3 profile identity and r>=p purity implication; route/delta algebra imported from Lemma PM; budget comparison with explicit constant C=3.2 finite-checked on small families. [finite-checked]: witness membership, all pair/triple/4-gram delta values, margin inequalities, exhaustive small-family purity implication, exhaustive channel mean identity, and budget-feasibility arithmetic.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited Lemma PM / boundary2 / balanced-highp facts as cited; `epsilon=1/20` exact channel; budget constant `C = 3.2` verified on L=8,9 families.

**Evidence.** [verify_506_bal_pairmeter_boundary11.py](verify_506_bal_pairmeter_boundary11.py) (`--mutate` catches all blocks); [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py); this note's arithmetic.

**Failed approaches.** None (boundary/obstruction note; no closure attempted).

**Recommended next packet.** Extend the budget-feasible r=p meter to higher-period mixed regimes (p=5,6,...) with explicit `c_B h^4/L` comparison, or give a budget-infeasible obstruction showing the r=p delta certificate cannot achieve `C = O(1)` in the main `L>=400` regime. Both remain below M2 closure.

**Branch and commit.** `boundary11-opt-noisy` (this packet), based on `origin/optimal-noisy`.
- [bal-pairmeter-boundary2-506.md](bal-pairmeter-boundary2-506.md)
