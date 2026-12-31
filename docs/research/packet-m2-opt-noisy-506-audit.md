# Audit: packet-m2-opt-noisy (tip 83174f456, #506 M2)

Question: Independent audit of branch `packet-m2-opt-noisy` (tip `83174f45633efc9454e0950dc5c13660bc476e15`, commit "Add M2 optimal-noisy packet note and verifier (#506)", base `176526b029` = `origin/optimal-noisy` at packet time) for #506 milestone 2 only (epsilon=1/20). Scope lock respected? No M2 closure claim? No overclaim? File references resolve? Packet verifier passes?

Result: **PASS (packet note/verifier acceptable as a scoped M2 status/lower-bound packet; M2 remains open).** The audited branch tip is a single commit on top of `176526b029` adding only `docs/research/packet-m2-opt-noisy-506.md` and `docs/research/verify_packet_m2_opt_noisy.py` (identical content is present on current `origin/optimal-noisy` as `15aa0a047`). The packet is scope-locked to epsilon=1/20 and makes no M2 closure/algorithm/upper-bound claim. Referenced files resolve. Both referenced verifiers pass.

Epistemic class: [audit-check] + [numerical reproduction]. This audit reproduces the two referenced Python verifiers and performs source/text checks against the named Lean modules; it does not prove M2, does not construct a 5% algorithm/upper bound, and does not run a Lean build.

## Scope lock / non-closure

- Scope is exactly epsilon=1/20 symmetric substitution noise only, as required by `docs/research/joint-input-linear-goal-506.md` (milestone 2). The note states the M2 model: primitive circular DNA genomes of unknown length `h >= L >= 2`, singleton own-length spectrum fibre, branching permitted, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C * N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`.
- No other noise rates, fixed-L extension, known-length-only algorithm, heterogeneous read lengths, performance benchmark, exact leading constant, or general lower-bound completion is claimed.
- No M2 closure claim. The note states "No closure claim for milestone 2", "Milestone 2 remains open — algorithm and upper bound not yet discovered", and "No 5% noise upper bound or algorithm (Feasible5 feasibility or minimax sample complexity) is claimed here".

## Claims checked against sources

- `AssemblyP1/Noisy5ChannelAlgebra.lean`: defines `K5` (`19/20` diagonal, `1/60` off-diagonal), `M5` (`59/56` diagonal, `-1/56` off-diagonal), `chanExp5`/`debias5`/`readK5`; 16 theorems including `K5_mul_M5`, `M5_mul_K5`, `read_debias_unbiased`, `read_debias_second_moment` (gives `3307/3136` equal, `59/3136` different), `chanExp5_debias_sq`. No `sorry`/`admit`/`axiom` tokens.
- `AssemblyP1/Noisy5AdjacentLower.lean`: defines `v5 = 45472/855`, `noisy5Law`/`base5`/`ratio5`/`inc5`/`Z5`/`Feasible5`/`Nstar5`; 25 theorems including `v5_pos`, `Z5_second_moment`, `one_add_Z5_div_ge`, `noisy5_adjacent_chiSq_le`, `noisy5_adjacent_kl`, `noisy5_randomized_testing_lower`, `noisy5_randomized_minimax_lower`, `Nstar5_lower`. No `sorry`/`admit`/`axiom` tokens.
- `AssemblyP1.lean` imports both modules and prints axioms for the named Noisy5 endpoints.
- The note's numeric/structural claims (16/25 theorems, K5/M5 values, V=3307/3136, U=59/3136, v5=45472/855, chi-square/KL bound form `57*L*v5/(g^2*(g+1)^2)`, adjacent lower bound `N* >= c * B^4 * log(1/delta) / (v5 * L)` with `B=g+1>L`) match the verifier checks and the inspected Lean source.

## Reference / file resolution

Resolved:
- `docs/research/packet-m2-opt-noisy-506.md` (audited packet note).
- `docs/research/verify_packet_m2_opt_noisy.py` (packet structural verifier, 50 checks).
- `docs/research/verify_506_noisy5_review.py` (exact-rational recomputation verifier, 1495 checks).
- `docs/research/joint-input-linear-goal-506.md` (scope lock).
- `AssemblyP1/Noisy5ChannelAlgebra.lean`, `AssemblyP1/Noisy5AdjacentLower.lean`, `AssemblyP1.lean`.

## Reproduced commands

Run from the repository root on `origin/optimal-noisy`-based worktree (packet files present):
- `python3 -I docs/research/verify_packet_m2_opt_noisy.py` -> `OK: 50 checks passed`
- `python3 -I docs/research/verify_506_noisy5_review.py` -> `OK: 1495 checks passed`
- `python3 -I docs/research/verify_packet_m2_opt_noisy_506_audit.py` -> PASS

Not run: `lake build` (not requested; no Lean rebuild performed in this audit). The packet's "Lean build..." evidence line is therefore not independently reproduced here; source-level no-sorry/admit and root axiom-print checks were reproduced.

## Caveats (non-blocking)

- The packet note's Evidence line includes "Lean build of Noisy5 files typechecks without sorry/admit" but this audit did not rerun `lake build`; the structural/source checks and axiom-print lines were reproduced.
- The packet note base metadata (`origin/optimal-noisy at 176526b02`) is historically accurate for branch `packet-m2-opt-noisy` tip 83174f456 but `origin/optimal-noisy` has since advanced; the packet content is identical on current `origin/optimal-noisy` (`15aa0a047`).
- M2 remains open: no 5% algorithm/upper bound/Feasible5 feasibility claim is made or verified here.

Verdict: **PASS** (scoped, non-closing M2 packet; verifiers reproduced; references resolved; no overclaim beyond unreproduced Lean-build phrasing noted above).
