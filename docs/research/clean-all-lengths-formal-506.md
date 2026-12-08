# Clean all-lengths structural formalization (Milestone 1, #506)

2026-12-08. Lean modules: `AssemblyP1/CleanAllLengthsStructure.lean`,
`AssemblyP1/PrimitiveWindowGrowth.lean`,
`AssemblyP1/CleanJunctionRepresentatives.lean`.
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

## New in this pass (simplified junction-tail scheme)

`AssemblyP1/PrimitiveWindowGrowth.lean` proves `P(k) ≥ min (k+1) G` for
primitive circular words (`primitive_card_support_ge`), closing gap 1
below: `|E| ≥ L+1` (`card_edges_ge`) and `|V| ≥ L` (`card_verts_ge`
via `L ≥ 1`) now hold unconditionally on a primitive genome.

`AssemblyP1/CleanJunctionRepresentatives.lean` supersedes gaps 2–3 with
the simpler scheme: representatives are all edges whose tail is a
junction (in- or out-degree `≠ 1`), or one arbitrary edge when there
is no junction. Key results, all on actual `DNAGenome`s with existing
balance machinery:

| Lean name | Note obligation |
|---|---|
| `card_junctions_le` | junctions `≤ 2(E-V)` from both degree sums |
| `card_jReps_le` | junction-tail edges `≤ 3(E-V)` |
| `walk_step_count` | backward step across a non-junction tail preserves counts |
| `jrep_cover` | every edge shares its count with a representative |
| `sum_jReps_le` | total representative multiplicity `≤ 4r` (hence `≤ 9r`) |
| `jrep_count_one` | a count-one representative exists |
| `unchanged_mass_ge` | unchanged mass `≥ L+1-Δ` from support size and changed-type cap, no periodicity input |

No degree-`≤2` bound, no in-degree mirror, and no chain partition are
needed. Every `#print axioms` shows only `propext`,
`Classical.choice`, `Quot.sound`.

## New in this pass (common support-only family and map)

`AssemblyP1/CleanSupportRepresentatives.lean` promotes the construction
to functions of the edge set `E` alone — no genome or count input:

| Lean name | Note obligation |
|---|---|
| `RepFamily E` | junction-tail edges of `E`, plus fixed support-only fallback `supFallback E` |
| `RepMap E w` | first junction-tail iterate of the support-only backward step (fallback if none) |
| `RepMap_cover` / `RepMap_cover'` | `∀ D w ∈ supportEdges D L`, with `E = supportEdges D L`: `rep E w ∈ R E ∧ readCount D L w = readCount D L (rep E w)` |
| `supJunctions_card_le` | junctions `≤ 2(E-V)` |
| `RepFamily_card_le` | representatives `≤ 3(E-V)` |
| `RepFamily_sum_le` | total representative multiplicity `≤ 4(G-L)` |
| `RepMap_count_one` | a count-one common representative exists |

The proof follows the backward unique-in/out walk in any witness genome
`D` with `supportEdges D L = E` and shows the support-only graph steps
mirror it (uniqueness is support-determined; count equality is balance
in `D`), so the same `rep` works for all genomes sharing the support.
Axioms are again only `propext`, `Classical.choice`, `Quot.sound`.

## New in this pass (linear traversal over indexed edges)

`AssemblyP1/CleanLinearTraversal.lean` implements the forward traversal:
`succ E w` is the unique edge starting at `winSuffix w` when that vertex is
not a junction, `pred` its inverse, seeds are the junction-tail edges
`seedF E`. Chains propagate forward from seeds and never revisit an edge.

| Lean name | Note obligation |
|---|---|
| `pred_succ` / `succ_pred` | the indexed steps are inverse |
| `predIt_succIt` / `succIt_predIt` | iterated round trips |
| `chain_inj` | two chain points with the same edge agree on seed and depth |
| `chain_hits_none` | every chain terminates (finite edge set) |
| `segLen` / `segSet` | segment length and the set of chain points |
| `visits_eq_card` | `∑_s segLen s = E.card`: exactly `|E|` edge visits |
| `succ_count` / `succIt_count` | representatives preserve counts for all genomes on the same support |
| `repAssign` / `repAssign_mem` / `repAssign_count` | common map into `RepFamily E` with the count contract |

The visit bound is the segment bijection `(seed, depth) ↦ succIt depth seed`
onto `E` (injectivity by `chain_inj`, surjectivity by the backward walk to a
seed), so no edge is visited twice. This is an explicit executable
indexed-graph contract; it does not claim a complete primitive-string
verification on its own. All axiom prints are again only `propext`,
`Classical.choice`, `Quot.sound`.

## Remaining gaps (not yet formalized)

1. **Statistical concentration** (Bernstein on representatives with
   `∑ 1/x_e ≤ 1`, coupon collector, global sup-norm via bounded
   differences) and the **runtime guards** of the input-linear algorithm.
2. **Grouped separation inputs**: the §4 grouping data (`pK`, `qK`, `M`,
   coordinate-closeness) that `same_support_separation_of_group`
   consumes remain analytical; `unchanged_mass_ge` now supplies the
   `M ≥ L+1-Δ` piece, and `sum_jReps_le` supplies the `≤ 4r`
   representative-count piece.

The superseded gaps — window growth (now `primitive_card_support_ge`),
in-degree mirror, and chain partition — are preserved in git history;
the junction-tail scheme above replaces them.
