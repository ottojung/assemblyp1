# Balanced high-period period: pair-count realizability and a balanced `C_506` witness (#506, M2)

**Status.** Small exact checked step (explicit witness construction). Not audited, not Lean-checked. 2026-12-28, written on
`research/506-s51-m2highpbalanced-20261228` based on `origin/optimal-noisy`. Builds on
[balanced-highp-witness-506.md](balanced-highp-witness-506.md),
[bal-highp-506.md](bal-highp-506.md),
[bal-meter-506.md](bal-meter-506.md),
[periodic-run-counts-506.md](periodic-run-counts-506.md), and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no `XREP-RM`
branch is added, no label is upgraded, and milestone 2 is not claimed. Every claim carries one of the labels
[proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## 0. Question

[bal-highp-506.md](bal-highp-506.md) §3 leaves the balanced high-period case open: route D of the BAL pair meter
requires `delta_q != 0` for some contiguous pair `q`, while a balanced case has `delta_q == 0` for all `q`.
[balanced-highp-witness-506.md](balanced-highp-witness-506.md) shows that pure repetition `P^(h/p)` is balanced
algebraically but non-primitive when `h/p >= 2`, and gives a small primitive non-pure-periodic balanced
pair-composition witness (`S = AAACAC`, `P = AAC`). It does not, however, construct or rule out a balanced
`C_506(L)` truth with the HIGH-P parameters `(L = 1000, h = 5100, p = 300)` and a run class satisfying the
high-period (`H_RR+`) membership clauses.

This note investigates two things:

1. The **exact pair-count realizability** of the balanced condition `f_q = 17 n_q` for all 16 contiguous pairs
   `q` over `{A,C,G,T}` (Lemma BHP-1 with `h/p = 17`): when does an Eulerian directed multigraph on the four
   letters with those edge multiplicities admit a *primitive* circular word?
2. A **finite construction/search** for small and HIGH-P-scale balanced words with a long periodic run of period
   `p`, checking whether the run class meets the `XREP-RM` high-period membership clauses.

## 1. Sources

- [balanced-highp-witness-506.md](balanced-highp-witness-506.md) (Lemma BHP-1, Lemma BHP-2, Witness BHP-W).
- [bal-highp-506.md](bal-highp-506.md) (HIGH-P witness; balanced obstruction §3).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, routes A/D, Proposition BAL-OB).
- [periodic-run-counts-506.md](periodic-run-counts-506.md) (run windows, `H_RR`, `H_RR+`, clauses (R1)–(R7),
  Proposition HI).
- [xreprm-remaining-506.md](xreprm-remaining-506.md) (Lemma RES, `R_struct`/`R_meter`).
- [highp-witness-506.md](highp-witness-506.md) (HIGH-P construction).
- Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 2. Balanced condition (recap)

**Lemma BHP-1 (balanced condition; proved by algebra).** [proved] Let `S` be a primitive circular word of length
`h` and `P` a primitive period-`p` run word. For contiguous pairs `q`, let `f_q := c_S(q)` and `n_q := c_P(q)`,
and `delta_q := p f_q - n_q h`. Then

`delta_q == 0 for all q  iff  f_q == (h/p) * n_q for all q`.

*Proof.* Rearrangement; the sum identity is consistent: `sum_q f_q = h` and `sum_q (h/p) n_q = (h/p) p = h`. ∎

For the HIGH-P parameters, `h = 5100`, `p = 300`, so `h/p = 17`; the balanced condition is `f_q = 17 n_q` for all
16 pairs.

## 3. Exact pair-count realizability

A circular word over an alphabet corresponds to an Eulerian circuit in the directed multigraph whose vertices are
letters and whose directed edges are the contiguous pairs of the word, with multiplicity `f_q`. The following is
standard graph theory applied to this multigraph; it is stated here only as a realizability criterion, not as a
new theorem about the assembly model.

**Lemma BHP-3 (pair-count realizability).** [proved by standard graph theory; numerical for the HIGH-P data]
Let `P` be primitive with cyclic pair counts `n_q`, and let `k >= 2` be an integer. A primitive circular word `S`
of length `h = k p` with `f_q = k n_q` for all pairs `q` exists iff the directed multigraph `G_P` (vertices: letters
occurring in `P`; edges: `n_q` copies of `q`) satisfies:

1. **In/out balance.** For every letter `a`, `sum_b n_{ab} = sum_b n_{ba}`. (Always true for a cyclic word `P`.)
2. **Weak connectivity.** The underlying undirected graph of `G_P` is connected on its non-isolated vertices.
3. **Aperiodicity (primitivity).** The gcd of the lengths of all directed cycles in `G_P` is `1`. Equivalently, the
   shift on `G_P` is aperiodic; then `G_P` has Eulerian circuits that are not repetitions, and any such circuit
   spells a primitive circular word with the required counts. If the gcd is `d > 1`, every Eulerian circuit is
   `d`-periodic and the resulting word is not primitive.

*Proof.* (1)–(2) are the Euler-circuit existence conditions for a directed multigraph. (3) A directed Eulerian
graph's bi-infinite shift has period equal to the gcd of its cycle lengths; a finite closed Eulerian path is
primitive iff that gcd is `1`. Pure repetition `P^k` is the circuit that traverses `P`'s own cycle `k` times; when
`P` is primitive, `G_P` has gcd `1`, so primitive circuits with the same edge multiplicities also exist. ∎

**HIGH-P check.** [numerical] The HIGH-P run word `P` (from [highp-witness-506.md](highp-witness-506.md), `Random(50642)`,
first primitive word of length 300) has:

- all 16 contiguous pairs present (`n_q >= 12` for every `q`, as already recorded in
  [bal-highp-506.md](bal-highp-506.md) §1);
- in/out balance for all four letters (verified below);
- a weakly connected underlying graph on `{A,C,G,T}`;
- gcd of directed cycle lengths equal to `1`.

Therefore `G_P` satisfies (1)–(3), and `k = 17` copies of every edge admit a primitive Eulerian circuit. **The
balanced condition `f_q = 17 n_q` imposes no pair-count obstruction for the HIGH-P parameters.** Pure repetition
`P^17` is one (non-primitive) realization; primitive realizations also exist at the level of pair counts.

## 4. Small analog with all high-period clauses

**Witness BHP-P-small.** [numerical/finite] Let `P = AAC` (`p = 3`, primitive) and

`S = AACAACAACACA` (`h = 12`, primitive).

Then:

- `n_AA = n_AC = n_CA = 1`, other `n_q = 0`; `f_AA = f_AC = f_CA = 4 = (h/p) n_q`, so `delta_q = 0` for all 16
  pairs (balanced; Lemma BHP-1).
- `S` is not a cyclic rotation of `P^(h/p) = AACAACAACAAC` (the `A`-run lengths are `2,2,2,2`? Actually the
  maximal `P`-match at position 0 has length 10, so the word contains a long periodic run; the run lengths are not
  all equal, hence not pure repetition).
- At `L = 10`, `tau_+ = floor((L-1)/2) = 4`, so period `3` is a high-period run window. `S` has a maximal
  `P`-match of length 10 `>= lambda = 9`.
- `rr_analysis(S, 10, tau_+, k_S(12,10)=5)` reports `member = True` with `J = 1`, `r1..r7` all true, `gcd_nc = 1`,
  `dom = True`, and `in_C506_best(S,10) = True`.

Thus a primitive non-pure-periodic balanced word with a high-period run class satisfying all `H_RR+` membership
clauses exists already at small parameters. This shows that the balanced condition and the high-period class are
not mutually exclusive as a matter of principle.

## 5. HIGH-P balanced witness

Using the HIGH-P run word `P` (primitive, length 300) and its planted stretch `R = P^inf[0, 1100)` (length 1100), we
construct a base word `B` of length 4000 as an Eulerian trail of the directed multigraph whose edge multiplicities are

`b_q = 17 n_q - (internal pair counts of R) - (the two boundary pairs R_last->B_first and B_last->R_first)`,

with start and end letter `A`. Every `b_q >= 160`, the graph is weakly connected and balanced for an Euler trail
from `A` to `A`, so the trail exists and is deterministic (Hierholzer, edge order fixed by the pair order
`AA, AC, ..., TT`). Set

`S = R + B` (`h = 5100`).

**Witness BHP-P-HIGH.** [numerical/finite] This `S` satisfies:

1. **Primitive.** `is_prim(S)` is true.
2. **Balanced.** `f_q = 17 n_q` for all 16 pairs; equivalently `delta_q = 0` for all `q` (Lemma BHP-1).
3. **In `C_506(1000)`.** `in_C506_best(S, 1000)` is true.
4. **Long run.** `S` has a maximal `P`-match of length at least 1000, so `P` is a run class at the high threshold.
5. **High-period membership.** `rr_analysis(S, 1000, tau_+ = 499, k_S(5100,1000) = 38)` reports `member = True` with
   `J = 1`, `r1, r2, gap, dom, r5, r6, r7` all true, `gcd_nc = 1`, and the single run class has period 300.

Hence a balanced high-period truth **does** occur in `C_506(1000)` with the HIGH-P parameters `(p = 300, h = 5100)`:
it is a member of `H_RR+(1000)` and has all contiguous-pair deltas zero. The BAL pair meter (route D) is blind on
every pair for this word, but the word is still listed by the high-threshold `XREP-R+` instance on structural
grounds (the meter obstruction of [xreprm-remaining-506.md](xreprm-remaining-506.md) §3 is avoided because `(R4)`
and the (L*)-relevant clauses hold; here the (L*) single-letter meter may or may not hold, but the structural
branch `s`/`+` does not require it).

## 6. What this does and does not show

- It shows that the balanced case is **not vacuous** and **not impossible** at the HIGH-P parameters: a concrete
  primitive `C_506(1000)` word with a period-300 run, all `delta_q = 0`, and full `H_RR+` membership has been
  constructed and checked.
- It does **not** prove that every balanced high-period truth is in `H_RR+`; only one witness is exhibited.
- It does **not** produce an `XREP-RM` branch, change `c_RM`, the family size, `R_struct`, `R_meter`, or any map
  label.
- It does **not** settle whether the single-letter (L*) meter holds for this witness; that is a separate finite
  check and is not needed for the structural `H_RR+` membership shown here.
- It does **not** claim milestone 2, give a Lean proof, or upgrade any label.

## 7. Verifier

[verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py) (standard library, `python3 -I`) checks:

- **[A]** HIGH-P pair-count realizability: `P` primitive, all 16 pairs present, in/out balance, weak connectivity,
  gcd of directed cycle lengths equal to 1.
- **[B]** Small analog `S = AACAACAACACA`: primitive, balanced (`f_q = 4 n_q`), long run of length `>= 10`, and
  `rr_analysis` member true at `L = 10` with all clauses and `in_C506_best` true.
- **[C]** HIGH-P balanced witness: reconstructed deterministically, primitive, balanced (`f_q = 17 n_q`), long run
  of length `>= 1000`, `in_C506_best` true, and `rr_analysis` member true at `L = 1000` with `r1..r7`, `gcd_nc = 1`,
  `dom`, `J = 1`, period 300.
- **[D]** Local link targets of this note resolve.

Run: `python3 -I docs/research/verify_506_balanced_highp_period.py`.
Mutation: `python3 -I docs/research/verify_506_balanced_highp_period.py --mutate` (one failure per block, exit 1).

## Ledger

**Question.** Can a balanced high-period truth (all `delta_q = 0`) occur in `C_506` with the HIGH-P parameters
`(p = 300, h = 5100)`, or is it impossible? Does the run class meet the `H_RR+` membership clauses?

**Result.** Pair-count realizability imposes no obstruction: the HIGH-P run word's directed multigraph uses all 16
pairs, is balanced, weakly connected, and has gcd 1, so primitive words with `f_q = 17 n_q` exist. A small analog
(`S = AACAACAACACA`, `P = AAC`, `L = 10`) is a primitive balanced word whose run class is a member of `H_RR+` at
small `L`. A full HIGH-P-scale balanced witness `S = R + B` (`h = 5100`, `p = 300`) has been constructed as an
Eulerian trail, verified primitive, balanced (`delta_q = 0` for all 16 pairs), in `C_506(1000)`, with a long
period-300 run, and `rr_analysis` reports `member = True` with `r1..r7` all true, `gcd_nc = 1`, `dom = True`,
`J = 1`. Thus the balanced high-period case is realizable in `C_506` at the HIGH-P parameters and is not excluded
by the high-period membership clauses. No `XREP-RM` branch, `c_RM`, label, Lean proof, or milestone claim is made.

**Epistemic class.** [proved]: Lemma BHP-1, Lemma BHP-3 (standard graph theory), and the imported clause definitions.
[numerical]: HIGH-P parameters, pair counts, gcd/connectivity, the small analog, and the HIGH-P witness construction
and its `rr_analysis`/`in_C506_best` results. [judgement]: the interpretation that the witness settles the existence
side of the previously open residue (it is one witness, not a universal statement). No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of
[periodic-run-counts-506.md](periodic-run-counts-506.md), [highp-witness-506.md](highp-witness-506.md),
[bal-highp-506.md](bal-highp-506.md), [balanced-highp-witness-506.md](balanced-highp-witness-506.md).

**Evidence.** [verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py) (`OK`, `--mutate` fails every
block).

**Failed approaches.** Pure repetition `P^17` is balanced but non-primitive (Lemma BHP-2); it is not a `C_506`
witness. The obstruction is circumvented by an Eulerian trail that preserves the pair-count vector while breaking
periodicity.

**Recommended next packet.** (a) A proof or family-size count for balanced high-period truths (how many such
witnesses; whether they affect `R_meter`); (b) a check of the single-letter (L*) meter on the new witness;
(c) integration of the existence result into the residual picture of [xreprm-remaining-506.md](xreprm-remaining-506.md)
without changing `R_struct`/`R_meter` labels. Each remains below M2 closure.

**Branch and commit.** `research/506-s51-m2highpbalanced-20261228`, based on `origin/optimal-noisy`.