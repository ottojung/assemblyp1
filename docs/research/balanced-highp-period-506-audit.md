# M2 balanced high-period period 506 audit (#506, milestone 2)

**Status.** Independent audit note. 2026-12-28, written on
`research/506-s51-m2highpbalancedaudit-20261228` based on
`origin/optimal-noisy` at `f6e70287`. Audit target:
`origin/research/506-s51-m2highpbalanced-20261228` at
`4de580276694c55186f18eda18c8e9d2cff265c5`, files
[docs/research/balanced-highp-period-506.md](balanced-highp-period-506.md) and
[docs/research/verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py).
The target files were brought in by cherry-pick `-S` of `4de58027` onto
`origin/optimal-noisy` (modify/delete conflict resolved by keeping the
target versions; no stale base merged). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Question

Does [balanced-highp-period-506.md](balanced-highp-period-506.md) correctly
establish, at the pair-count level, that the balanced target `f_q = 17 n_q`
is realizable for HIGH-P parameters; and does its small primitive balanced
analog genuinely have a period-`p` run class meeting the XREP-RM
high-period clauses? Audit every claim in its Result and ledger, rerun and
stress-test the verifier, and check scope, honesty, docs integrity, and
merge cleanliness.

## 1. Verdict summary

| Item | Verdict |
| --- | --- |
| 1. Pair-count realizability (Eulerian, in/out, connectivity, primitivity) | PASS with repair R-BHPP-2 (wording) |
| 2. Run-class / high-period membership (small analog, clauses and numbers) | PASS |
| 3. Exact computations (verifier, --mutate, independent recompute) | PASS |
| 4. Scope / honesty (no new theorem, no milestone/Lean/label upgrades, open residue) | PASS |
| 5. Verifier quality (pins, fatal blocks, exact parsing, non-vacuous, mutations) | PASS with repairs R-BHPP-1, R-BHPP-3 |
| 6. Docs integrity, local links, merge cleanliness, no unrelated files | PASS |

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-BHPP-1,
R-BHPP-2, R-BHPP-3 applied).

## 2. Item 1 — Pair-count realizability

Independently recomputed the Eulerian conditions.

Small witness `P = AAC` (`p = 3`, `k = h/p = 4`, `h = 12`):
- Cyclic pair counts of `P`: `n_AA = n_AC = n_CA = 1`, others 0.
- In/out balance: `A` 2/2, `C` 1/1 (Eulerian). Verified.
- Balanced target `4*n`: `f_AA = f_AC = f_CA = 4`, sum 12 = h. Eulerian and
  weakly connected on `{A,C}`. Verified.

HIGH-P witness `P` (`p = 300`, `k = 17`, `h = 5100`):
- Independently rebuilt `P` via `verify_506_highp_witness.make_highp()` and
  recomputed cyclic pair counts `n_q`. In/out balance per letter:
  `A 71/71`, `C 83/83`, `G 82/82`, `T 64/64` (sum 300 = p). Eulerian.
  Verified.
- All 16 pairs have `n_q > 0` (minimum `n_q = 12`), so the support is the
  complete directed graph on four letters; weakly connected. Verified.
- Balanced target `17*n_q` sums to `17*300 = 5100 = h`. Eulerian. Verified.

Primitivity: pure repetition `P^17` is non-primitive (Lemma BHP-2);
a primitive Eulerian circuit exists for the complete four-letter target, as
the small analog demonstrates. The note's original wording "exists iff
Eulerian and connected, and the resulting circuit is not a repetition"
conflated count-level realizability with circuit-level primitivity.
Primitivity is not determined by bigram counts alone (e.g. the two-vertex
two-edge-each multigraph admits only repetitive circuits). Repaired
(R-BHPP-2) to state the count-level "iff" separately from the
circuit-level primitivity condition. The conclusion (realizability at the
pair-count level, with primitivity arrangeable) is unchanged and correct
for the rich targets considered.

Characterization: the note does **not** claim to characterize all balanced
words with `17*n_q` transition counts; it establishes realizability only.
This is honest and within scope. The full set of such words is not
characterized here (nor claimed to be).

**Verdict: PASS with repair R-BHPP-2.**

## 3. Item 2 — Run-class / high-period membership

Small analog `S = ACAACAAACAAC` (`h = 12`), `P = AAC` (`p = 3`):
- Independently verified `S` primitive and not a rotation of `P^4`
  (non-pure-periodic). Verified.
- Balanced: recomputed all 16 `delta_q = p*f_q - n_q*h`; all zero. Verified.
- Long run: max run length of `P` in `S` is 7, satisfying `>= L-1` for
  `L = 7` (6) and `L = 8` (7). Verified.
- High-period range: `p_R(7) = 1 < 3 <= floor(6/2) = 3` and
  `p_R(8) = 1 < 3 <= floor(7/2) = 3`. Verified.

Independent `rr_analysis` recomputation (full info dict, not just the
note's listed clauses):

| `L` | thr | `J` | member | r1 | r2 (maxnr) | gap | dom (Omega) | r5 (gcd) | r6 | r7 | c506 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 7 | 3 | 1 | True | True | True (1) | True | True (5) | True (1) | True | True | True |
| 8 | 3 | 1 | True | True | True (1) | True | True (2) | True (1) | True | True | True |

All clauses the note asserts (`member, J=1, gap, dom, r1, r2, r5, r6,
c506 != False`) hold at both `L = 7` and `L = 8`; `r7` also holds (not
asserted by the note but verified). The note's numbers are accurate.

The small analog therefore genuinely demonstrates that a primitive,
non-pure-periodic, balanced word can have a period-`p` run class meeting
every tested `H_RR+` membership clause. The note's conclusion that balance
is not automatically incompatible with the high-period clauses is supported.
The note correctly states that this does not transfer to `L >= 400`.

**Verdict: PASS.**

## 4. Item 3 — Exact computations

- Original verifier: `python3 -I docs/research/verify_506_balanced_highp_period.py`
  prints `OK: 58 checks passed (4 blocks: A B C D)`; `--mutate` prints
  `MUTATION: 4/4 blocks caught` and exits 1.
- After repairs R-BHPP-1/R-BHPP-3: `OK: 62 checks passed`; `--mutate`
  still `4/4 blocks caught`.
- Independent recomputation: Eulerian balances, connectivity, balanced
  deltas, primitivity, and the `rr_analysis` clause table above were all
  recomputed from scratch with separate code (not by editing the verifier),
  matching the note and verifier.
- Representative parameters checked: `p_low(1000) = 249`,
  `p_high(1000) = 499`, `300` in range; run length `1100 >= 999`;
  `k = 17`, `h = 5100`; `P^17` non-primitive; `P` primitive.

**Verdict: PASS.**

## 5. Item 4 — Scope / honesty

- No new theorem beyond the stated scope: the note imports Lemma BHP-1 and
  Lemma BHP-2 from [balanced-highp-witness-506.md](balanced-highp-witness-506.md)
  and adds only finite realizability checks and an open-residue label.
- No milestone claim, no Lean claim, no label upgrades: labels are
  [proved]/[numerical]/[judgement] and consistent with the computations.
- No change to `c_RM`, `R_struct`, `R_meter`, `H_RM`, the family size, or
  the list-completeness map. The balanced case is explicitly left open
  ("no balanced HIGH-P `C_506` instance constructed", "no obstruction
  proved"). The open residue is clearly labelled in §3 and §4.
- No XREP-RM branch added. No general lower bound claimed.

**Verdict: PASS.**

## 6. Item 5 — Verifier quality

Original verifier blocks: [A] pair-count realizability, [B] small analog,
[C] HIGH-P parameters, [D] local links. All blocks fatal (exit 1 on any
failure). Link check uses exact file existence via `os.path.exists`, not
substring matching.

Weaknesses found and repaired:
- R-BHPP-1 (2026-12-28): block [A] did not pin `k_small = 4` or
  `h_small = 12` for the small witness; a uniformly scaled `k` preserved
  internal consistency and passed. Added explicit pins
  `k_small == 4` and `h_small == 12`.
- R-BHPP-3 (2026-12-28): block [B] did not check `r7` for the small
  analog (though it holds). Added `r7 == True` at both `L = 7` and
  `L = 8`.

Mutation testing (32 statement-level mutations applied to copies of the
verifier, including 14 in a first batch, 15 in a second batch, 2 pinning
mutations after repair, and one missing-link injection in the note):
- 30 mutations were caught (non-zero exit).
- 1 mutation (`n_q > 0` relaxed to `n_q > 1`) was not caught because every
  `n_q >= 12`; this is a data-strength effect, not a verifier defect.
- 1 mutation (dead `else` branch `ok(True, "note not present yet ...")`)
  was not caught because the note exists and that branch never executes.
- The missing-link injection was caught by block [D].
- After repair, the pinning mutations (`k_small 4 -> 5`,
  `h_small` shifted) are caught.

Blocks are pinned by exact file existence, not substring matching. No
vacuous block remains except the documented dead `else` branch, which is
harmless in the present environment.

**Verdict: PASS with repairs R-BHPP-1, R-BHPP-3.**

## 7. Item 6 — Docs integrity, links, merge cleanliness

- `python3 scripts/check-research-docs.py` passes (no conflict markers,
  no broken local links, required files present).
- `python3 -I docs/research/verify_506_m2_gap_map.py` passes
  (`OK: 1844 gap-map checks`); gap map untouched, labels unchanged.
- Branch `research/506-s51-m2highpbalancedaudit-20261228` is based on
  `origin/optimal-noisy` at `f6e70287`; target brought in by cherry-pick
  `-S` of `4de58027` (modify/delete conflict resolved by keeping target
  versions). No old base merged, no merge of `main`.
- Changes are additions plus the three small repairs above: the audit note,
  the verifier pins/r7 checks, and the note's Eulerian wording qualification.
  No unrelated files edited.

**Verdict: PASS.**

## Repairs

- **R-BHPP-1 (2026-12-28).** Verifier
  [verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py)
  block [A]: pin the small witness parameters `k_small == 4` and
  `h_small == 12` so a uniformly scaled `k` cannot pass silently.
- **R-BHPP-2 (2026-12-28).** Note
  [balanced-highp-period-506.md](balanced-highp-period-506.md) §1: separate
  the count-level Eulerian "iff" from the circuit-level primitivity
  condition; state that primitivity is not determined by bigram counts alone
  and can fail for degenerate multigraphs. No change to the conclusion.
- **R-BHPP-3 (2026-12-28).** Verifier block [B]: add `r7 == True` checks
  at `L = 7` and `L = 8` for the small analog. Note §2/§5 updated to
  record the extra clause.

No change to the note's claims, labels, `c_RM`, `R_struct`, `R_meter`,
the gap map, or the open-residue status. The balanced high-period existence
question remains open.

## Ledger

**Question.** Independent audit of the M2 balanced high-period note: do its
pair-count realizability, run-class membership, exact computations, scope,
verifier, and docs claims hold?

**Result.** Items 1 and 5 PASS with repairs (R-BHPP-1, R-BHPP-2,
R-BHPP-3); items 2, 3, 4, 6 PASS. The balanced target `f_q = 17 n_q` is
realizable at the pair-count level (Eulerian, in/out balanced, weakly
connected) for both the small and HIGH-P witnesses; pure repetition is
non-primitive; a primitive non-pure-periodic balanced small analog exists
with a period-3 run class meeting every tested `H_RR+` clause. The HIGH-P
parameters are in the high-period range and the run-length threshold is
compatible. The balanced HIGH-P-parameter existence question remains an
explicitly labelled open residue; no `XREP-RM` branch, `c_RM`,
`R_struct`, or `R_meter` change is made. Verifier repaired to pin
`k`/`h` and `r7`; 62 checks pass, `--mutate` 4/4 caught.

**Epistemic class.** [proved]: the finite recomputations (Eulerian
balances, connectivity, balanced deltas, primitivity, `rr_analysis` clause
table) and the imported clause definitions. [numerical]: HIGH-P parameters,
letter in/out counts, thresholds, run length, small-analog counts. [judgement]:
the interpretation that realizability at the pair-count level plus the small
analog's clause satisfaction indicates balance is not automatically
incompatible with the high-period clauses; the open-residue labelling.
No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited results of [bal-highp-506.md](bal-highp-506.md),
[balanced-highp-witness-506.md](balanced-highp-witness-506.md),
[highp-witness-506.md](highp-witness-506.md),
[bal-meter-506.md](bal-meter-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), and
[m2-highp-followup-506.md](m2-highp-followup-506.md).

**Evidence.** Repaired
[verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py)
(`OK: 62 checks`, `--mutate` 4/4 caught); 32 statement-level mutations
tested; [scripts/check-research-docs.py](../../scripts/check-research-docs.py)
passes; `verify_506_m2_gap_map.py` passes (1844 checks, unchanged labels).

**Failed approaches.** None; this is an audit/repair step. The pinning
weakness R-BHPP-1 and the missing `r7` check R-BHPP-3 were repaired rather
than left open.

**Recommended next packet.** Construct a primitive balanced HIGH-P-parameter
word (design a base whose pair counts cancel the run contribution to exactly
`17 n_q`) and test its `H_RR+` membership, or prove an obstruction from
the gcd/dominance/gap conditions. Either remains below M2 closure.

**Branch and commit.** `research/506-s51-m2highpbalancedaudit-20261228`,
based on `origin/optimal-noisy`.

Overall for merge into optimal-noisy: **PASS with repairs**.