# M2 HIGH-P followup: meter interaction with XREP-RM (#506, milestone 2, priority 4)

**Status.** Small exact checked step (research note, not audited, not Lean-checked). 2026-12-27, written on `research/506-s51-m2highpfollowup-20261227` based on `origin/optimal-noisy`. Builds on [bal-highp-506.md](bal-highp-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md), [bal-highp-synth-506.md](bal-highp-synth-506.md), [highp-witness-506.md](highp-witness-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem, construction, proposer, family-size count, change to `c_RM`, Lean proof, or milestone-2 completion claim.

## 0. Question

For the explicit HIGH-P witness (`L=1000`, `h=5100`, period-300 planted stretch), the BAL pair meter already certifies the length by route D on `CC` at 244896 reads. The XREP-RM residual (Lemma RES) puts truths that fail Common or `(J>=1, not (R4), not (L*))` outside `H_RM`. This note asks: do the XREP-RM meter clauses themselves obstruct HIGH-P, or is the only obstruction the structural clause (R1) at the low threshold?

## 1. What is checked (finite, exact)

### 1.1 Structural clauses at the low threshold

At `tau = p_R(1000) = 249`, HIGH-P has `J = 0` and `(R1)` fails. The finite check verifies that the other Common clauses hold: `(R2)` (max non-run count 1 <= 4), `(R3M)` (`gap = True`), `(R5)` (`gcd_nc = 1`), `(R6+)` (`r6 = True`). Thus, for HIGH-P at the low threshold, the Common-conjunction fails only through `(R1)`. Consequently HIGH-P is in `R_struct(L)` (not `R_meter(L)`) at the low threshold, and the meter clauses are not the obstruction there.

### 1.2 Single-letter meter (L*) at the high-threshold instance

At `tau_+ = floor((L-1)/2) = 499`, HIGH-P is a member of `H_RR+(1000)` with `J = 1` and one run class of period `p = 300`. The single-letter meter (L*) requires, for `J = 1`, either an absent letter or a letter `b` with `delta_b != 0` and `L' V_b <= delta_b^2`, where `L' = p floor(L/p) = 900`. The check verifies that P contains all four letters (no absent letter) and that every letter satisfies `delta_b != 0` and `L' V_b <= delta_b^2`:

| `b` | `f_b` | `n_b` | `delta_b` | `L' V_b` |
| --- | ---: | ---: | ---: | ---: |
| `A` | 1251 | 71 | 13200 | 0.237 |
| `C` | 1302 | 83 | -32700 | 0.541 |
| `G` | 1291 | 82 | -30900 | 0.538 |
| `T` | 1256 | 64 | 50400 | 1.210 |

So the (L*) meter is non-obstructive for HIGH-P: if the structural Common clauses were supplied (as they are at the high threshold), HIGH-P would be listed by the medium branch `XREP-RMm` via route D on any of these letters.

### 1.3 Pair meter (route D) at the high-threshold instance

The run word `P` contains every contiguous pair (`n_q >= 12` for all 16), so pair route A never applies, but every pair has `delta_q != 0` and satisfies `m V_q <= delta_q^2` (`m = 900`). The check re-verifies all 16 pairs and the cheapest pair `CC` (`|delta_CC| = 43800`) with Bernstein cost `B_D(CC) = 244896 <= 12886097.14`. Thus the BAL pair meter is also non-obstructive for HIGH-P at the current budget.

### 1.4 High-threshold membership

At `tau_+ = 499`, HIGH-P is a member of `H_RR+(1000)` with `J = 1`, `r1..r7` all true, `(R4)` (dominance) holds (`Omega = 1063/4037`, `dom = True`), and `(R5)` holds (`gcd_nc = 1`). So, at the high threshold, HIGH-P satisfies all of XREP-RM's Common clauses plus `(R4)` and `(L*)`.

## 2. Consequence for the residual picture

- HIGH-P is not in `R_meter(L)` on meter grounds: both the single-letter (L*) meter and the pair route D meter are satisfiable for it.
- At the low threshold, HIGH-P remains in `R_struct(L)` solely because `(R1)` fails.
- At the high threshold, HIGH-P is already listed by the XREP-R+ instance and satisfies the XREP-RM clauses; no new branch or change to `c_RM` is required or added.
- Therefore this step does not move HIGH-P out of `R_struct` at the low threshold, does not close the high-period class, and does not change Lemma RES.

## 3. What this does not show

- No proof that every high-period truth is meter-satisfiable; only the explicit HIGH-P witness is checked.
- No proof for the balanced high-period case (all `delta_q = 0`), which remains open.
- No new XREP-RM branch, no change to `c_RM`, no family-size change, no Lean proof, no milestone-2 completion claim.
- No claim about periods above `L/2` or `h = L` cases.

## 4. Verifier

[verify_506_m2_highp_followup.py](verify_506_m2_highp_followup.py) (standard library, `python3 -I`) checks blocks [A]-[D]:

- **[A]** HIGH-P parameters, low-threshold `J = 0` with `(R1)` failing while `(R2),(R3M),(R5),(R6+)` hold, and high-threshold membership with all clauses holding.
- **[B]** No absent letter and (L*) route-D condition for all four letters.
- **[C]** All 16 pairs have `n_q > 0`, `delta_q != 0`, `m V_q <= delta_q^2`; `B_D(CC) = 244896 <= 12886097.14`; `|delta_CC| = 43800`.
- **[D]** Local link targets of this note resolve.

Run: `python3 -I docs/research/verify_506_m2_highp_followup.py`. Mutation: `python3 -I docs/research/verify_506_m2_highp_followup.py --mutate`.

## Ledger

**Question.** HANDOVER priority 4 small exact checked step on HIGH-P instances / meter interaction with XREP-RM: do the XREP-RM meter clauses obstruct HIGH-P, or is the only obstruction the structural clause (R1) at the low threshold?

**Result.** For the explicit HIGH-P witness, the single-letter (L*) meter holds for all four letters and the BAL pair meter route D holds for all 16 pairs with cheapest cost `B_D(CC) = 244896 <= 12886097.14`. At the low threshold, Common fails only through `(R1)`. At the high threshold, HIGH-P is a member of `H_RR+` with all Common clauses plus (R4) and (L*) holding. Hence the meter clauses do not obstruct HIGH-P; the obstruction is structural (threshold/(R1)). HIGH-P remains in `R_struct` at the low threshold; no XREP-RM branch or `c_RM` change is added, and no milestone is claimed.

**Epistemic class.** [proved]: the finite computations in blocks [A]-[C] and the imported clause definitions. [numerical]: HIGH-P parameters, letter/pair counts, deltas, variances, costs, threshold values. [judgement]: the interpretation that the residual obstruction is structural rather than metrical. No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [bal-meter-506.md](bal-meter-506.md), [bal-highp-506.md](bal-highp-506.md), [highp-witness-506.md](highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md).

**Evidence.** [verify_506_m2_highp_followup.py](verify_506_m2_highp_followup.py) (OK, `--mutate` fails every block); underlying [verify_506_bal_highp.py](verify_506_bal_highp.py) and [verify_506_highp_witness.py](verify_506_highp_witness.py).

**Failed approaches.** None attempted; this step records a finite check rather than a new construction.

**Recommended next packet.** (a) Prove or construct a balanced high-period truth (all `delta_q = 0`) or prove it impossible; (b) a certifiable-`D_v`/Nbad-from-`G_S` criterion for the TWO weighted meter; (c) a budget-feasible BAL pair/combined-pair statistic. Each remains below M2 closure.

**Branch and commit.** `research/506-s51-m2highpfollowup-20261227`, based on `origin/optimal-noisy`.
