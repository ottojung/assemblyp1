# Clean all-lengths structural formalization (Milestone 1, #506)

2026-12-08. Lean module: `AssemblyP1/CleanAllLengthsStructure.lean`.
Scope: the clean model only, structural obligations of
[clean-sharp-all-lengths-506.md](clean-sharp-all-lengths-506.md) §§1,3,4 and
[clean-linear-all-lengths-506.md](clean-linear-all-lengths-506.md) §§3–5.
No noisy extension, no runtime or concentration claim.

## Kernel-checked

All statements use actual DNA genomes (`DNAGenome`) and the existing
spectrum/BEST machinery; every `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

| Lean name | Note obligation |
|---|---|
| `excess_identity` | `G - |E| = ∑_{e∈E}(c_e - 1)` on the true support |
| `excess_cap_of_card_lower` | excess `≤ r - 1` from `|E| ≥ L + 1` |
| `outTypeDeg_le_two` | at most two positive out-types per vertex |
| `abstract_out_junction_bound` | out-junctions `≤ |E| - |V|` |
| `unique_inout_counts_eq` | balance forces equal counts at a nonbranching vertex (chain constancy, one step) |
| `rep_sum_le_of_chain_sums` | `∑ reps ≤ N + (G - E)` from `G = ∑ aᵢℓᵢ`, `∑ℓᵢ = E` |
| `rep_sum_le_nine_mul` | `9r` corollary with `N ≤ 8r` and excess `≤ r - 1` |
| `count_one_rep_of_cover` | a count-one representative exists (uses `exists_count_one`) |
| `grouped_hellinger_lower` | grouping cannot increase `H²` |
| `grouped_separation_explicit` | explicit-constant `Δ/(G r)` lower bound on `(1/2)(√qK - √pK)²` |
| `same_support_separation_of_group` | `(1/500) Δ / F(G,L) ≤ 1 - hellinger`, `F = G²r/L` |

The last two are conditional on the §4 grouping data (`pK`, `qK`, `M`,
coordinate-closeness windows `0.89G ≤ g ≤ 1.12G`, `h ≤ 1.12G`).

## Remaining gaps (not yet formalized)

1. **Window growth** `P(k) ≥ min (k+1) G` for primitive circular words, hence
   `|E| ≥ L+1` and `|V| ≥ L`. This is the only missing input for the
   unconditional excess cap; `excess_cap_of_card_lower` already consumes it.
2. **In-degree mirror** of `not_three_out` / heavy uniqueness for
   `winSuffix` (needed for the `2r` in-junction cap and total junction count
   `≤ 8r`).
3. **Chain partition** of `E` between junctions (existence, covering,
   partition), which together with `unique_inout_counts_eq` yields the
   `hcover` hypothesis of `count_one_rep_of_cover` and the `l`, `a` data of
   `rep_sum_le_nine_mul`.
4. **Statistical concentration** (Bernstein on representatives with
   `∑ 1/x_e ≤ 1`, coupon collector, global sup-norm via bounded
   differences) and the **runtime guards** of the input-linear algorithm.

Items 1–3 are structural and belong to the next formalization pass;
item 4 is the statistical layer.
