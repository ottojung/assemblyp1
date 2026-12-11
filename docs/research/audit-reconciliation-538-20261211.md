# Audit reconciliation for PR #538 (#506 milestone 2)

Date: 2026-12-11. PR #538, reviewed SHA
`e6a6f1901994c29c7f955573fbc7b896ea438009`. The independent audit is
`/workspace/assemblyp1-session45-20261211/review538-report.md` (external,
not in this repository). Verdict: approved as a draft analytical partial
result within its stated scope; no mathematical or accounting defect found.
This record reconciles the audit's non-blocking observations N1-N6. It does
not promote the result to a uniform 5% theorem, a minimax-competitiveness
claim, or a Lean result.

The plan is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
the two notes are
[separated-length-certificate-506.md](separated-length-certificate-506.md)
and
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md).

## Dependency check (N1)

PR #536 is merged at `bbd6359`. Comparing the SHA examined by the audit
(`ec6682b`) with the merged SHA shows that the diff touches only
`bounded-rotation-ambiguity-506.md` and `partial-rotation-ambiguity-506.md`.
The changes are status, audit, provenance and terminology wording. Both
shipped #536 verifier files are byte-identical, and the constant definitions
are unchanged, including

    A_Q(near-full) = 47,51,53,56,56,57  for Q = 1..6,
    A_Q(full)      = 26,34,46,61,80,103  for Q = 1..6.

Thus the dependency is unchanged mathematically. Its near-full and
full-length components are now recorded as independently reviewed in the
merged notes.

## N1-N6

| ID | Audit observation | Reconciliation |
|---|---|---|
| N1 | #536 near-full generator unmerged and unreviewed | Now merged at `bbd6359` and independently reviewed; the bounded note's status and dependency bullet are updated. |
| N2 | Bounded note's word-RAM argument abbreviated | An explicit bit-width paragraph is added to bounded note §5 (counts, cross-products, thresholds, fallback). |
| N3 | Mixed near-full/full-length `A_Q` origins not stated | The implication `12(Q+1) a_h > 5 a_full` is proved in bounded note §5 from `A_Q(near-full) >= 32` and `A_Q(full) <= 103` for `Q <= 6`. |
| N4 | Implicit `h <= Q` case | Bounded note §3 now states that if `h <= Q` the bound holds trivially since `Q/h >= 1` (at most `h <= Q` starts exist), and `c_j <= h <= Q`. |
| N5 | Imported lower-bound provenance | "Established" is changed to "cited"; the separated note §1 and bounded note §1/§6 now state that the full-read and adjacent-length bounds are imported and not re-proved, with the review status of their source notes. |
| N6 | Shipped verifier coverage is finite | The shipped bounded verifier now also checks `eta <= 1/h` and `a_h >= a`. The structured pigeonhole geometry with the anchor inside the `H0` coset remains covered only by the session-45 independent audit script; both notes state the finite coverage explicitly. |

## Verification

From the repository root after these edits:

```
$ python3 docs/research/verify_506_bounded_ambiguity_length.py
rational recovery=10680; guard/constants=1068; stable endpoint implications=72000; Q=7 collision verified

$ python3 docs/research/verify_506_separated_length.py
channel moments=16; premise implications=1029; window inequalities=222327; reciprocal cases=3087; guard cases=5145; budget cases=5145; majority bounds=5145; conditional means=4096

$ python3 scripts/check-research-docs.py
research documentation integrity checks passed
```

The bounded verifier's printed counts are unchanged because the added
assertions are inside existing loops. These are finite checks, not a proof
and not a substitute for the analytical argument.

## Epistemic status

| Claim | Status |
|---|---|
| The two notes' arguments | independently audited; no defect found |
| #536 generator dependency | merged and independently reviewed; mathematical constants unchanged |
| Sample budgets as multiples of N* | depends on imported lower bounds |
| Uniform 5% solution / minimax optimality | not claimed |
| Lean formalization | none; no axiom/sorry/admit introduced |
