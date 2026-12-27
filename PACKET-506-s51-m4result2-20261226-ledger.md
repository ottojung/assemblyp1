PACKET-506-s51-m4result2-20261226-ledger
===========================================

M4: paper Section 8 epsilon=1/20 result with Lean links and paper builds (#506 M4)

Scope lock intact: no new theorem or closure claims.

Verification status:
- check-research-docs.py: passed
- epsilon=1/20 subsection in Section 8 verified with Lean endpoints
- Lean endpoints verified: LengthOrderedRule, LengthOrderedErrorBound, LikelihoodRatioMarkov, MainResults noisy ML optimality, CleanRAMResults baseline
- Formalized word-RAM guard at epsilon=1/20, B=L (Noisy5BLGuardCapstone) verified
- Lean endpoint index subsection (part 2 of M4) verified

Lean endpoint table (from Section 8.4):

Module          Declaration                         Role                          Status
LengthOrderedRule  shortest_unbeaten_eq_truth          truth recovery                kernel-checked
LengthOrderedRule  equiv_of_unbeaten_minimal          equivalence                   kernel-checked
LengthOrderedErrorBound good_imp_truth                    truth recovery                kernel-checked
LengthOrderedErrorBound error_le_sum                        union-bound error shape       kernel-checked
LikelihoodRatioMarkov lr_markov                          finite likelihood-ratio bound   kernel-checked
MainResults         noisy_maximum_likelihood_optimal    finite-sample average ML optimality  kernel-checked
MainResults         noisy_maximum_likelihood_optimal_randomized  randomized variant  kernel-checked
Headlines         noisy_maximum_likelihood_optimal    headline form                   kernel-checked
Headlines         noisy_maximum_likelihood_optimal_randomized  headline randomized form  kernel-checked
CleanRAMResults   clean_length_blind_linear_competitive  clean length-blind linear baseline  kernel-checked
CleanRAMResults   clean_minimax_sample_bounds         clean minimax sample bounds     kernel-checked
CleanRAMMinimax   threshold_eq                        clean threshold equality        kernel-checked
CleanRAMMinimax   boundary_one                        clean boundary value            kernel-checked
CleanRAMMinimax   minimax_bounds                      clean minimax bounds            kernel-checked
CleanRAMMinimax   competitive_minimum                 clean competitive minimum       kernel-checked
CleanRAMMinimax   uniform_clean_machine               uniform clean word-RAM machine  kernel-checked

No general lower bound claimed. No milestone 2--3 closure claimed. Exact leading constants not required by scope lock.
