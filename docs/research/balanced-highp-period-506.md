# Balanced high-period truths: pair-count realizability and run-class obstruction (#506, M2)

**Status.** Small exact checked step (research note, not audited, not Lean-checked). 2026-12-28, written on `research/506-s51-m2highpbalanced-20261228` based on `origin/optimal-noisy`. Builds on [bal-highp-506.md](bal-highp-506.md), [balanced-highp-witness-506.md](balanced-highp-witness-506.md), [highp-witness-506.md](highp-witness-506.md), [bal-meter-506.md](bal-meter-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem, no milestone claim, no Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/`R_meter`.

## 0. Question

The HIGH-P followup note leaves open whether a balanced high-period truth (all contiguous-pair deltas `delta_q = 0`) can occur in `C_506` with HIGH-P parameters (`p=300`, `h=5100`), or be proved impossible. Lemma BHP-1 reduces balance to `f_q = 17 n_q` for all 16 pairs. Balanced pair-composition witnesses exist at small parameters (Witness BHP-W), but a primitive non-pure-periodic word with the same transition counts may or may not also have a period-`p` run class satisfying the HIGH-P / `H_RR+` conditions. This note investigates the exact pair-count realizability and the run-class obstruction, with finite checks.

## 1. Pair-count realizability (Eulerian directed multigraph)

**Lemma BHP-1 (imported).** For `J=1`, `delta_q = 0` for all pairs iff `f_q = (h/p) n_q` for all pairs. For HIGH-P parameters `h/p = 5100/300 = 17`, so the balanced target is `f_q = 17 n_q`.

Given target counts `F_q` on the four letters, a circular word `S` of length `h` with those cyclic pair counts exists iff the directed multigraph with vertices `{A,C,G,T}` and `F_q` parallel edges `q` is Eulerian and its support is weakly connected; the word is primitive iff at least one Eulerian circuit of that multigraph is not a repetition of a shorter word. Primitivity is therefore not determined by the counts alone. It can fail for degenerate multigraphs (for example the two-vertex two-edge-each multigraph, whose only Eulerian circuits are repetitions), and it can be arranged for sufficiently rich multigraphs such as the complete four-letter graph of the HIGH-P target or the small analog below.

**Check (finite, verifier [A]).**
- For `P = AAC` (`p=3`, `k=h/p=4` for `h=12`): `n` is Eulerian (`A`/`C` in=out), the balanced target `4*n` is Eulerian and connected, and `sum = 12`.
- For the HIGH-P witness word `P` (`p=300`): every letter has `in = out` in `n` (e.g. `A: 71/71`, `C: 83/83`, `G: 82/82`, `T: 64/64`), so `17*n` is also Eulerian; all 16 pairs have `n_q > 0`, so the support is the complete directed graph on four letters, hence weakly connected; `sum 17*n_q = 17*300 = 5100 = h`.

Conclusion: at the pair-count level, the balanced target for HIGH-P parameters is realizable: there exist (non-unique) circular words of length 5100 whose pair counts are `17 n_q`. Primitivity is not forced; it can be arranged by choosing a non-repetitive Eulerian circuit, as the small analog below demonstrates.

## 2. Small analog: primitive balanced word with an `H_RR+` run class

**Witness BHP-P (finite).** Let `P = AAC` (`p=3`, primitive) and `S = ACAACAAACAAC` (`h=12`, primitive).

- `n_AA = n_AC = n_CA = 1`, `n_q = 0` otherwise.
- `f_AA = f_AC = f_CA = 4`, `f_q = 0` otherwise.
- `f_q = (h/p) n_q = 4 n_q` for all 16 pairs, so `delta_q = p f_q - n_q h = 0` for all pairs (balanced).
- `S` is primitive and is not a rotation of `P^4 = AACAACAACAAC`, so it is non-pure-periodic.
- `S` contains a contiguous run of `P` of length `7 >= L-1` (for `L=7/8`).
- At `L=7` (high threshold `tau_+ = 3`) and `L=8` (`tau_+ = 3`), `rr_analysis` reports `member = True` with `J=1`, `gap=True`, `dom=True`, `r1=True`, `r2=True`, `r5=True`, `r6=True`, `c506 != False`.

Thus a primitive non-pure-periodic balanced word whose pair counts are proportional to a period-`p` word can also have a period-`p` run class meeting every `H_RR+` membership clause tested by `rr_analysis` at small `L`. The balanced obstruction is therefore not vacuous and does not, by itself, conflict with the high-period run-class clauses. The mechanism is the self-loop `AA` in `P=AAC`: it allows variable-length `A`-runs, which break pure periodicity while preserving the pair-count proportion.

Verifier: [verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py) block [B] (also checks `r7` at both `L=7` and `L=8`).

## 3. HIGH-P parameters (`p=300`, `h=5100`, `L=1000`)

What is settled:
- The balanced target `17*n_q` is realizable at the pair-count level (Section 1): Eulerian and connected.
- Pure repetition `P^17` is non-primitive (Lemma BHP-2), so it is not a `C_506` witness; a non-pure representative must be used.
- The run-length threshold is compatible: the planted run length `1100 >= L-1 = 999`, and `p=300` lies in the high-period range `p_R(1000)=249 < 300 <= floor((L-1)/2)=499`.

What is not settled (open residue):
- No primitive balanced word `S` of length 5100 containing a period-300 run of length at least 999 and satisfying all `H_RR+` clauses (`r1..r7`, `gap`, `dom`, `r5`, `r6`, `c506`) is constructed here. The small analog shows the construction pattern (variable runs around a self-loop-like flexibility), but HIGH-P's `P` contains all 16 pairs, so the defect/base part must be chosen to cancel counts to exactly `17 n_q` while keeping a long `P`-run and primitivity; this is a combinatorial design not carried out in this packet.
- No obstruction is proved. In particular, no argument shows that the gcd condition (`r5`, `gcd_nc = 1`), the dominance condition (`dom`, `Omega + Ptot/(2Dp) <= 23`), or the gap condition (`gap`, no medium-length matches) must fail for every balanced HIGH-P-parameter word. The small analog satisfies all of them, so none of these clauses is an automatic consequence of balance.
- Therefore the question "can a balanced high-period truth occur in `C_506` with HIGH-P parameters" remains a clearly labelled open residue. This note does not close it, does not add an `XREP-RM` branch, and does not change `c_RM`, `R_struct`, or `R_meter`.

## 4. What this does not show

- No balanced HIGH-P-parameter `C_506(1000)` instance is constructed.
- No impossibility proof for balanced HIGH-P-parameter instances.
- No change to `H_RM`, `R_struct`, `R_meter`, `c_RM`, or the list-completeness map.
- No XREP-RM branch is added; no Lean proof; no milestone-2 completion claim.
- No claim that the small analog transfers to `L >= 400` (it is a structural small-`L` test only).

## 5. Verifier

[verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py) (standard library, `python3 -I`) checks:

- **[A]** Pair-count realizability: Eulerian in/out balance and weak connectivity for the balanced target `k*n_q`, for `P=AAC` (`k=4`, pinned) and the HIGH-P `P` (`k=17`); sum identities; all 16 pairs present for HIGH-P; `k` and `h` pinned for the small witness.
- **[B]** Small primitive balanced analog `S=ACAACAAACAAC`: balanced (`delta_q=0` all pairs), primitive, non-pure-periodic, long period-3 run `>= L-1`, and `rr_analysis` member=True with all clauses (including `r7`) at `L=7` and `L=8`.
- **[C]** HIGH-P parameters: pure repetition `P^17` non-primitive; period in high-period range; run length `1100 >= 999`; balanced target connected; open residue labelled.
- **[D]** Local link targets resolve.

Run: `python3 -I docs/research/verify_506_balanced_highp_period.py`. Mutation: `python3 -I docs/research/verify_506_balanced_highp_period.py --mutate`.

## Ledger

**Question.** Can a balanced high-period truth (all `delta_q = 0`) occur in `C_506` with HIGH-P parameters (`p=300`, `h=5100`), or be proved impossible? Investigate exact pair-count realizability and run-class obstruction with finite checks.

**Result.** At the pair-count level, the balanced target `f_q = 17 n_q` is realizable for HIGH-P parameters: the directed multigraph on four letters with multiplicities `17 n_q` is Eulerian (in=out per letter) and weakly connected (all 16 pairs present). Pure repetition `P^17` is non-primitive, so a non-pure representative is needed. A small primitive non-pure-periodic balanced analog exists (`S=ACAACAAACAAC`, `P=AAC`, `h=12`, `p=3`) with all `delta_q=0` and a period-`p` run class meeting every tested `H_RR+` membership clause (`member=True` at `L=7/8`). Hence balance is not automatically incompatible with the high-period run-class clauses. For the HIGH-P parameters themselves, no balanced instance is constructed and no obstruction is proved; the existence question remains a clearly labelled open residue. No `XREP-RM` branch, `c_RM`, `R_struct`, or `R_meter` change is made.

**Epistemic class.** [proved]: Eulerian in/out identities, sum identities, primitivity of the small analog and non-primitivity of pure repetition (finite computations via the audited helpers). [numerical]: HIGH-P letter in/out counts, thresholds, run length. [judgement]: the interpretation that the small analog's mechanism (self-loop flexibility) is indicative but does not construct a HIGH-P instance; the open-residue labelling. No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of [bal-highp-506.md](bal-highp-506.md), [balanced-highp-witness-506.md](balanced-highp-witness-506.md), [highp-witness-506.md](highp-witness-506.md), [bal-meter-506.md](bal-meter-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md).

**Evidence.** [verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py) (`OK`, `--mutate` fails every block); underlying [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py), [verify_506_highp_witness.py](verify_506_highp_witness.py).

**Failed approaches.** None attempted beyond the small-analog search; the HIGH-P parameter construction is not carried out and remains open rather than claimed.

**Recommended next packet.** Construct a primitive balanced HIGH-P-parameter word (e.g. by designing a base whose pair counts cancel the run contribution to exactly `17 n_q`) and test its `H_RR+` membership, or prove an obstruction from the gcd/dominance/gap conditions. Either remains below M2 closure.

**Branch and commit.** `research/506-s51-m2highpbalanced-20261228`, based on `origin/optimal-noisy`.

Overall for merge into optimal-noisy: **unaudited research**.
