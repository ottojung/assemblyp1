# #506 milestone 3: independent review of the statistical Fano layer

Status: **PASS**, with non-blocking observations only. I did not write the
module under review.

Subject: `research/506-s49-leanfano-20261211` at `035e880` (second commit
`035e880` drops an unused `0 ≤ K` hypothesis; first commit `0a0ba98` adds the
module, note and verifier):

- `AssemblyP1/StatisticalFano.lean` (789 lines);
- `docs/research/noisy5-statistical-fano-506.md`;
- `docs/research/verify_506_statistical_fano.py`.

Reviewed against the plan in `docs/research/noisy5-full-length-lower-506.md`
§4 items 1-4 and the source note `docs/research/full-read-nstar-sharp-506.md`
§3.3. Scope lock unchanged
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)): exactly
`eps = 1/20` symmetric substitution, primitive circular singleton own-length
`L`-spectrum fibre truths, `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)`.

## 1. Build, placeholders, axioms

- Disk check before any build: `df -h /home/lubko` reported 6.5 GB free
  (above the 3 GB stop floor).
- Targeted build only, in a worktree at `035e880` against the shared build
  directory: `lake build AssemblyP1.StatisticalFano` →
  `Build completed successfully (9120 jobs)` (all cached; no full project
  build).
- `grep -nE "\bsorry\b|\badmit\b|^axiom |\baxiom\b" AssemblyP1/StatisticalFano.lean`
  finds nothing: no `sorry`, `admit` or new `axiom`.
- The module ends with exactly seven `#print axioms` reports. The build
  output lists, for every one of
  `divergence_tupleLikelihood`, `divergence_le_average`,
  `mutualInformation_le_average_pairwise_kl`, `fano_uniform`,
  `fano_mutualInformation`, `fano_average_pairwise_kl`,
  `fano_of_pairwise_kl`, only `propext`, `Classical.choice`, `Quot.sound`.
- `python3 docs/research/verify_506_statistical_fano.py` → `OK: 426 checks
  passed` (exact rational Fano-layer identities, numeric checks on small
  distributions, and the exact `8^8 < 14^7` arithmetic).

Verdict: **PASS** on build, placeholders and axioms.

## 2. Statement audit (does each theorem say what the note claims?)

| Note claim | Lean theorem | Verdict |
|---|---|---|
| Entropy conventions and `H(p) <= log card` | `entropy`, `entropy_eq_neg_sum_mul_log`, `entropy_nonneg`, `entropy_le_log_card` | **MATCH**. `entropy` is `∑ negMulLog (p i)` in nats; `0 log 0 = 0` comes from `Real.negMulLog`. |
| Divergence tensorization: `D(p^n‖q^n) = n D(p‖q)` | `divergence_tupleLikelihood` | **MATCH**. Hypotheses `IsPmf p`, `IsPmf q`, `∀ w, 0 < q w`, `n : ℕ`; conclusion exactly `n * divergence p q`. |
| KL to a mixture: `D(p‖∑ π_j q_j) <= ∑ π_j D(p‖q_j)` | `divergence_le_average` | **MATCH**. Adds `hqpos : ∀ j w, 0 < q j w`, which the note's prose also assumes ("positive pmfs `q_j`"); needed for `log`. |
| Mutual-information bound by average pairwise KL | `mutualInformation`, `mutualInformation_le_average_pairwise_kl` | **MATCH**. `MI <= n * ∑_d ∑_e π_d π_e D(q_d‖q_e)`. |
| Fano for a uniform finite hypothesis | `mixture`, `posterior`, `klMixture`, `conditionalEntropy`, `errorProb`, `fano_uniform` | **MATCH** with the note's own §2 table: `log M <= I(D;Y) + h(P_e) + P_e log M`. (The earlier plan in `noisy5-full-length-lower-506.md` §4 item 4 wrote the sharper `P_e log (M-1)`; see §4 below.) |
| `P_e <= 1/8 ⇒ (7/8) log M - h(1/8) <= I(D;Y)` | `fano_mutualInformation` | **MATCH**. |
| Same with pairwise-KL input | `fano_average_pairwise_kl`, `fano_of_pairwise_kl` | **MATCH**. `fano_of_pairwise_kl` assumes `∀ d e, D(q_d‖q_e) <= K` and concludes `(7/8) log M - h(1/8) <= n K`. |

Internal support lemmas (`tupleLikelihood_cons`, `sum_fin_succ`,
`sum_tuple_mul_sum`, `sum_tuple_mul_single`, `mixture_*`, `posterior_*`,
`conditionalEntropy_eq_sum_entropy`,
`klMixture_eq_log_sub_conditionalEntropy`, `entropy_eq_binEntropy_add`,
`entropy_le_binEntropy_add`, `errorProb_eq`) are used by the audited
statements and are consistent with them; none is an unproved assumption.

## 3. Vacuity audit

I looked for hypotheses that are unsatisfiable, or that reduce a claimed
theorem to a triviality:

- `hqpos` / `hQpos` (strict positivity everywhere) is satisfiable: e.g. the
  uniform pmf, and in the intended #506 application the 5% noisy laws on
  `DNARead L` are strictly positive (`Noisy5AdjacentLower.noisy5Law_pos`).
  It is a genuine assumption, not a hidden `False`.
- `fano_uniform` and `fano_mutualInformation` assume a decoder `hat` and a
  finite observation space `Ω`; `hM : 0 < M` is explicit. The conclusion is
  nontrivial: for `M = 2`, `hPe = 0` one gets `(7/8) log 2 <= I`, and the
  proof derives it from the joint law, not from `P_e` alone.
- `fano_of_pairwise_kl` no longer assumes `0 <= K` (commit `035e880`); it
  does not need it, because the only use of `K` is `mul_le_mul_of_nonneg_left`
  with `hKL d e` and `(1/M)^2 >= 0`. Dropping the hypothesis strengthens the
  theorem. `K` could in principle be negative only if some divergence were,
  which is not needed for the statement's validity.
- `entropy_le_log_card` includes the empty type; there both sides are `0`
  (Lean's `Real.log 0 = 0`). This is a harmless boundary case, not a vacuous
  main claim.
- The mutual-information and Fano theorems require positivity of the tuple
  laws; the tuple law of a positive one-read law is positive
  (`Finset.prod_pos`), so the hypotheses compose as intended.

No hypothesis was found that makes an audited theorem vacuous.

## 4. Non-blocking observations

1. `fano_uniform` proves the `P_e log M` form, not the sharper
   `P_e log (M - 1)` sketched in `noisy5-full-length-lower-506.md` §4 item 4.
   The statistical Fano note records the `log M` form, and the packaged
   `(7/8) log M - h(1/8)` bound follows from it, so nothing downstream is
   weakened relative to what is claimed.
2. `fano_average_pairwise_kl` and `fano_of_pairwise_kl` require full
   support of every one-read hypothesis law. This is stronger than strictly
   necessary for some sources, but it is exactly what the 5% noisy laws
   provide, so it does not restrict the planned application.
3. `divergence_le_average` takes the mixture as an explicit finite sum; this
   matches the note's `∑ π_j q_j` and avoids measure-theoretic machinery
   (Mathlib's `klDiv` is not used, as the note explains).

## 5. Verdict

**PASS.** The generic Fano layer at `035e880` is kernel-checked, has no
placeholders or new axioms, depends only on `propext`, `Classical.choice` and
`Quot.sound`, and each audited theorem states the claim recorded in
`noisy5-statistical-fano-506.md` with satisfiable, non-vacuous hypotheses.
The two-defect KL computation and the combined `B = L` bound remain open, as
the note itself says; this review does not claim them.
