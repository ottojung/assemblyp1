# Public theorem interface audit, 2026-12-05

## Acceptance criteria

The owner requests explicit, readable theorem types in Headlines.lean,
with the four-nucleotide model implicit and no concrete witness declarations.
The principal propositions are written in full, including their quantifiers,
domain restrictions, hypotheses and conclusion. Mathematical vocabulary
(read laws, bridging, rotation equivalence, and candidate classes) is named
and documented. No whole-proposition aliases are used as headline types.
The supporting general-alphabet proofs remain available; the public
DNA-specific results do not replace or weaken them.

The finite-read refutations use actual generated observations, exact
multinomial or separately named product-binomial likelihood, and explicit
candidate restrictions. The canonical molecule encoding is proved faithful
at every read length. Its finite circuit certificates are checked using the
same four-nucleotide model, not a reader-supplied encoding.

## Principal claims and proof entry points

| Claim family | Public declaration(s) |
|---|---|
| Historical bridging, unrestricted and known length | original_conjecture_false, known_length_conjecture_false |
| Complete/partial observed support, raw overlap, surrogate score | complete_support_conjecture_false, partial_support_conjecture_false, raw_overlap_conjecture_false, known_length_binomial_conjecture_false |
| Actual placements and relation to historical bridging | placement_known_length_conjecture_false, placement_binomial_conjecture_false, bridging_predicates_incomparable |
| Infinite variable-length reversal | infinite_variable_length_failure |
| Positive restricted oriented recovery | observed_only_recovery, historical_connected_support_complete, oriented_circuit_recovery, same_length_spectrum_realization, same_length_short_repeat_rigidity |
| Conditional reconstruction certificate uniqueness | historical_certificate_class_unique (external decoder-correctness premise) |
| Physical-molecule circuit refutations | molecule_conjecture_false, molecule_per_occurrence_conjecture_false, molecule_binomial_conjecture_false, molecule_per_occurrence_binomial_conjecture_false, variable_length_molecule_conjecture_false, variable_length_molecule_binomial_conjecture_false |
| Population maximality and identifiability | population_truth_maximizes, population_tie_iff_same_read_law, primitive_p2_population_theorem, primitive_p2_complete_spectrum_uniqueness, primitive_p2_equal_laws_equal_spectra, primitive_p2_spectrum_gcd_one |
| Length window and its sharp boundary | one_sided_length_theorem, doubled_length_nonidentifiability |
| Strand-collapsed ambiguity, all read lengths | primitive_p2_strand_collapsed_nonidentifiability |
| Raw full-overlap physical molecule flows and exact likelihood | physical_full_overlap_image_iff, physical_full_overlap_optimality, molecule_likelihood_is_count_probability, molecule_population_maximality |
| Spelling-reduced variable-overlap physical flow realization | physical_reduced_flow_realization, physical_reduced_flow_exact_likelihood |
| Primitive population identifiability and separation sharpness | primitive_population_identifiable_iff_nonbranching, primitive_p2_linear_gap_sharpness |
| Unrestricted ML supremum, attainment and certificates | unrestricted_likelihood_supremum, unrestricted_ml_attainment_iff, unrestricted_ml_potential_iff, balanced_sample_ml_attainment_iff, unrestricted_ml_not_always_attained |
| Historical bridging error | historical_fixed_length_error_bound, conditional_fixed_length_error_bound |
| Unrestricted length failure and nonbranching recovery | unrestricted_ml_dichotomy, unrestricted_branching_ml_rate, unrestricted_branching_ml_sharp_multiples, unrestricted_ml_arithmetic_admissibility, unrestricted_branching_ml_sharp_admissible, unrestricted_nonbranching_ml_bound, joint_bridging_and_unrestricted_failure, joint_bridging_and_unrestricted_failure_rate |
| Complete-spectrum fibre count and singleton | spectrum_fibre_count, spectrum_gcd_one_primitive, spectrum_fibre_singleton, spectrum_fibre_graph_count, spectrum_fibre_graph_singleton, primitive_spectrum_orbit_count, spectrum_fibre_primitive_sum |
| Finite-family probability and almost-sure recovery | finite_family_error_bound, finite_family_uniform_error_bound, finite_family_sample_size, finite_family_consistency, finite_family_strong_consistency |
| One-sided moment refinement | finite_family_one_sided_bound, one_sided_base_le_hellinger, one_sided_base_eq_restricted, one_sided_base_can_strictly_improve, pairwise_exact_error_rate, finite_family_exact_error_rate |
| Primitive-P2 quantitative recovery | primitive_p2_length_bound, primitive_p2_linear_gap, primitive_p2_linear_error_bound, primitive_p2_linear_confidence, primitive_p2_uniform_error_bound, primitive_p2_finite_family_recovery, primitive_p2_ML_confidence |
| Approximate likelihood and nonmonotonicity | approximate_read_law_consistency, finite_read_success_not_monotone |
| Bounded-length and geometric-prior recovery | bounded_length_ml_exists, bounded_length_ml_error, bounded_length_ml_consistency, geometric_map_consistency |

The paper's epistemic ledger links to these explicit results; it also retains
general-alphabet endpoints and witness certificates where the paper itself
states the more general theorem or discusses a particular construction.

## Remaining manuscript-level limitations

The headline interface is not an assertion that every mathematical claim
in the paper has a complete independent Lean proof. In particular:

- Not-So-Greedy's published reconstruction guarantee is an external
  premise, as are decoder-correctness assumptions in the conditional
  prior-average/conditional-posterior comparisons.
- The exact rotation-class spectrum fibre count with normalized spelling
  counts, graph-factorial BEST evaluation, weighted tree count and singleton
  criterion are kernel-checked, including the gcd-one primitive case and
  equivalence of primitivity with a trivial rotation stabilizer. The intermediate
  Möbius terms and their sum over actual primitive rotation classes are
  kernel-checked at every compatible divisor level.
- The finite one-sided Chernoff bound, support restriction and strict support-
  mismatch example are kernel-checked. The exact pairwise and finite-family
  exponential-base limits are also kernel-checked, including zero bases.
- The matching unrestricted branching lower bound for every fixed branching
  truth along all sample sizes n=Gt, t>=2, is kernel-checked via a rooted
  potential box, exact count-event probabilities and Stirling estimates.
  Eventual arithmetic admissibility is also kernel-checked by the signed
  stationary-total subgroup. Supermultiplicativity then yields matching
  rates on all sufficiently large admissible sizes. Leading constants
  and finite-size exceptions remain open.
- The exact canonical molecule experiment and connected integral raw
  full-overlap physical flows now have a proved length-spectrum and
  objective correspondence. This is not asserted to cover all historical
  MB09 flow domains, especially the general converse for reduced variable overlaps, historical
  reduction fidelity, disconnected solutions, terminal variables, or
  half-integral relaxation. The implemented spelling-reduced graph has
  one-way connected integral realization with exact observed counts and
  exact multinomial likelihood; no equality of the larger domains is claimed.

The all-M oriented variable-length construction is now entirely kernel-checked
using actual samples and genomes, including all three likelihood ratios,
spanning full-overlap circuits, global empirical-law attainment, and the
zero-excess nonunique maximizer.

The strand-collapsed ambiguity entry is no longer paper-only: a symbolic
proof for every L>=2 is integrated. The nonmonotonicity statement no longer
requires a binary alphabet restriction, and the bounded-length theorem
uses the actual DNA genome likelihood and probability experiment.

The CI source check is a mechanical readability regression check, not a
replacement for semantic review. The full Lean build, declaration axiom
checks and exact PDF proof-link verification are separate checks.

## Milestone scope (owner clarification, 2026-12-05 UTC)

Finalize the end-to-end results already in progress and the manuscript's
public proof entry points. Do not treat every open research question as a
release blocker. Remaining genuinely open directions are recorded as such.
Concrete examples (including the former one-direction branching sharpness
example) remain in their supporting modules, not in the headline interface.

The final ledger audit covers every numbered theorem, proposition, lemma and
corollary, and CI enforces this in addition to linking every headline. The
explicit finite-family sample threshold handles zero affinity separately.
The certificate singleton conclusion is kernel-checked only conditional on
the external reconstruction guarantee. The manuscript distinguishes these
from open directions that are not milestone blockers.
