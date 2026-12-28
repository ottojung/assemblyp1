# M2 HIGH-P followup 506 audit (#506, milestone 2, priority 4)

**Status.** Independent audit note. 2026-12-28, written on
`research/506-s51-m2highpfollowupaudit-20261228` based on
`origin/optimal-noisy` at `8af1f3b8`. Audit target:
`origin/research/506-s51-m2highpfollowup-20261227` at
`8e4562dbae548c6651ca7b16d27cd3179818e2d4`, files
[docs/research/m2-highp-followup-506.md](m2-highp-followup-506.md) and
[docs/research/verify_506_m2_highp_followup.py](verify_506_m2_highp_followup.py).
The target files were brought in by cherry-pick `-S` of `8e4562db` onto
`origin/optimal-noisy`; no old base was merged. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Question

Does [m2-highp-followup-506.md](m2-highp-followup-506.md) correctly show,
for the explicit HIGH-P witness, that the XREP-RM meter clauses do not
obstruct HIGH-P, and that the only obstruction is the structural clause
`(R1)` at the low threshold? Audit every claim in its Result, tables, and
verifier blocks.

## 1. Verdict summary

| Item | Verdict |
| --- | --- |
| 1. HIGH-P parameters and low threshold | PASS |
| 2. High-threshold instance (`tau_+`, `H_RR+`, clauses) | PASS |
| 3. (L*) single-letter meter table | PASS |
| 4. Pair meter route D (16 pairs, cheapest CC) | PASS |
| 5. Scope/conclusion | PASS |
| 6. Verifier (blocks, mutations, links) | PASS with repairs (R-HPF-1) |
| 7. Docs, ledger, branch naming, merge cleanliness | PASS |

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-HPF-1 applied).

## 2. Item 1 — HIGH-P parameters and low threshold

Independently recomputed from [verify_506_highp_witness.py](verify_506_highp_witness.py)
and [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py):

- `L = 1000`, `h = 5100`, `|P| = 300`, `P` primitive.
- `p_R(1000) = 249`, `p_high(1000) = 499`, so `249 < 300 <= 499`.
- Low threshold `tau = 249`: `J = 0`, `(R1)` fails.
- `(R2)` holds (`maxnr = 1 <= 4`), `(R3M)` holds (`gap = True`),
  `(R5)` holds (`gcd_nc = 1`), `(R6+)` holds (`r6 = True`).

Thus Common fails only through `(R1)`; HIGH-P is in `R_struct(L)`, not
`R_meter(L)`, at the low threshold. The note's claim is accurate.

**Verdict: PASS.**

## 3. Item 2 — High-threshold instance

At `tau_+ = floor((L-1)/2) = 499`, independently verified:

- `J = 1`, one run class of period `p = 300`.
- `member = True` of `H_RR+(1000)`; `(R1),(R2),(R3M),(R6+)` all true;
  `(R4)` holds with `Omega = 1063/4037`, `dom = True`;
  `(R5)` holds (`gcd_nc = 1`); `(R7)` holds (`r7 = True`).
- `D' = 4037`, `P = 300`.

All clauses of the note's §1.2 and §1.4 hold, including the stated
`Omega = 1063/4037`.

**Verdict: PASS.**

## 4. Item 3 — (L*) single-letter meter table

`P` contains all four letters (`A71,C83,G82,T64`), so no absent letter.
With `L' = p floor(L/p) = 300*3 = 900`, independently recomputed:

| `b` | `f_b` | `n_b` | `delta_b` | `L' V_b` |
| --- | ---: | ---: | ---: | ---: |
| `A` | 1251 | 71 | 13200 | 0.237 |
| `C` | 1302 | 83 | -32700 | 0.541 |
| `G` | 1291 | 82 | -30900 | 0.538 |
| `T` | 1256 | 64 | 50400 | 1.210 |

Every `delta_b != 0` and `L' V_b <= delta_b^2`. Hence (L*) holds and the
medium branch `XREP-RMm` would list HIGH-P at the high threshold if the
Common clauses are supplied (they are, per Item 2).

**Verdict: PASS.**

## 5. Item 4 — Pair meter route D

Independently recomputed all 16 pairs:

- `n_q > 0` for all 16 (minimum `n_q = 12`).
- `delta_q != 0` for all 16.
- `m V_q <= delta_q^2` for all 16 (`m = 900`).
- Cheapest pair is `CC`: `f_CC = 347`, `n_CC = 29`,
  `|delta_CC| = 43800`, `B_D(CC) = 244896 <= 12886097.14`.

The note's pair table and cost claim are accurate.

**Verdict: PASS.**

## 6. Item 5 — Scope/conclusion

The note states no new XREP-RM branch, no change to `c_RM`, no family-size
change, no Lean proof, no milestone-2 completion claim, and no claim for all
high-period truths or the balanced case. It correctly records that HIGH-P
remains in `R_struct` at the low threshold and that Lemma RES is unchanged.
No overclaim found.

**Verdict: PASS.**

## 7. Item 6 — Verifier

Original verifier: `python3 -I ... --mutate` reports `MUTATION: 4/4 blocks
caught` and `OK: 29 checks`. After repair R-HPF-1: `OK: 42 checks passed`,
`--mutate` still `4/4 blocks caught`.

Repair R-HPF-1 (2026-12-28): the original block [A] only checked
`hi["member"]` and `hi["r5"]`, leaving the note's explicit claims
`(R1)..(R7)`, `Omega = 1063/4037`, and the low-threshold individual
clauses implicitly verified. Repaired to check each clause explicitly, pin
the letter table `(f_b,n_b,delta_b)`, and pin the cheapest pair. This makes
the blocks non-vacuous for the stated claims.

Mutation testing (2026-12-28): 19 statement-level mutations were applied
to copies of the verifier (18 condition flips + 1 missing-link injection).
All were caught except one deliberately weaker condition
(`n_q > 0` mutated to `n_q > 1`) that still holds because every
`n_q >= 12`; this is a data-strength effect, not a verifier defect. The
link block [D] catches a missing local link. Blocks are pinned by exact
file existence, not substring matching.

**Verdict: PASS with repairs (R-HPF-1).**

## 8. Item 7 — Docs, ledger, branch naming, merge cleanliness

- Branch: `research/506-s51-m2highpfollowupaudit-20261228`, based on
  `origin/optimal-noisy` at `8af1f3b8`; target brought in by cherry-pick
  `-S` of `8e4562db`; no old base merged.
- Changes are additions only: the audit note and the verifier repair; no
  unrelated file edits.
- `python3 scripts/check-research-docs.py` passes.
- Gap map not changed; labels unchanged.

**Verdict: PASS.**

## Repairs

- **R-HPF-1 (2026-12-28).** Verifier
  [verify_506_m2_highp_followup.py](verify_506_m2_highp_followup.py):
  split the aggregate low-threshold clause check into individual checks;
  add explicit high-threshold checks for `(R1),(R2),(R3M),(R6+)`,
  `(R4)`/`dom`, `Omega = 1063/4037`, `(R7)`, and `gcd_nc = 1`;
  pin letter parameters `(f_b,n_b,delta_b)`; pin the cheapest pair as `CC`.
  No change to the note's claims. All checks pass after repair.

No repair to [m2-highp-followup-506.md](m2-highp-followup-506.md) was needed.

## Ledger

**Question.** Independent audit of the M2 HIGH-P followup note: do its
meter-clause claims, tables, verifier blocks, scope claims, and merge
cleanliness hold?

**Result.** Items 1–5 and 7 PASS; item 6 PASS with repair R-HPF-1. The
HIGH-P witness parameters, low/high threshold classifications, (L*) table,
and pair-meter route D costs are independently recomputed and match the
note. The meter clauses do not obstruct HIGH-P; the obstruction remains
structural `(R1)` at the low threshold. No XREP-RM branch or `c_RM`
change is warranted. Verifier repaired to pin all stated clauses.

**Epistemic class.** [proved]: the finite recomputations in items 1–4 and
the imported clause definitions. [numerical]: HIGH-P parameters, letter/pair
counts, deltas, variances, costs, threshold values, `Omega`. [judgement]:
the interpretation that the residual obstruction is structural rather than
metrical. No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited results of [bal-highp-506.md](bal-highp-506.md),
[bal-meter-506.md](bal-meter-506.md), [highp-witness-506.md](highp-witness-506.md),
[periodic-run-counts-506.md](periodic-run-counts-506.md), and
[xreprm-remaining-506.md](xreprm-remaining-506.md).

**Evidence.** Repaired
[verify_506_m2_highp_followup.py](verify_506_m2_highp_followup.py)
(`OK: 42 checks`, `--mutate` 4/4 caught); 19 statement-level mutations
tested; [scripts/check-research-docs.py](../../scripts/check-research-docs.py) passes.

**Failed approaches.** None; this is an audit/repair step.

**Recommended next packet.** (a) Prove or construct a balanced high-period
truth (all `delta_q = 0`) or prove it impossible; (b) a
certifiable-`D_v`/Nbad-from-`G_S` criterion for the TWO weighted meter;
(c) a budget-feasible BAL pair/combined-pair statistic. Each remains below
M2 closure.

**Branch and commit.** `research/506-s51-m2highpfollowupaudit-20261228`,
based on `origin/optimal-noisy` (repair commit `3ba8c372`).
