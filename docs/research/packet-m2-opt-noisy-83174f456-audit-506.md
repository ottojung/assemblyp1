# Audit: packet-m2-opt-noisy source 83174f456 (#506 M2)

Question: Independent audit of source branch `packet-m2-opt-noisy` tip
`83174f45633efc9454e0950dc5c13660bc476e15` ("Add M2 optimal-noisy packet note
and verifier (#506)") against `origin/optimal-noisy`, for #506 milestone 2
only (epsilon=1/20). Is the source content already present on optimal-noisy,
and is 83174f456 merge-needed? Scope lock respected? No closure claim? No
overclaim? References resolve?

Result: **PASS (audit). 83174f456 is NOT merge-needed; its packet content is
already covered on `origin/optimal-noisy`.** The two files added by 83174f456
(`docs/research/packet-m2-opt-noisy-506.md`,
`docs/research/verify_packet_m2_opt_noisy.py`) are byte-identical to the files
already present on `origin/optimal-noisy` (audited at tip `6950bc2d8d`; same
content verified by SHA-256). No file present on `origin/optimal-noisy` is
missing from the 83174f456 delta except by virtue of 83174f456 being an older
divergent branch: `git diff --stat origin/optimal-noisy..83174f456` shows 71
files changed, 82 insertions(+), 16195 deletions(-), meaning merging 83174f456
into optimal-noisy would be the wrong direction and would delete current
optimal-noisy content. Conversely, optimal-noisy already contains the 83174f456
packet content. Therefore 83174f456 is already covered and must not be merged
into optimal-noisy.

Epistemic class: [audit-check] + [numerical reproduction]. This audit compares
source-vs-target file content, reproduces the named Python verifiers, and checks
scope/closure markers in the packet note. It does not prove M2, does not
construct a 5% algorithm/upper bound, and does not run a Lean build.

## Source / target relation

- Source commit: `83174f45633efc9454e0950dc5c13660bc476e15` (2026-12-30,
  "Add M2 optimal-noisy packet note and verifier (#506)", Otto Jung author/
  committer, co-author Antonina Agent Ukz65rhE452Me5bQa2S6g5-planting).
- Source base (merge-base with optimal-noisy): `176526b02`.
- Target audited: `origin/optimal-noisy` tip `6950bc2d8d` (local worktree).
- Ancestry: 83174f456 is neither ancestor nor descendant of
  `origin/optimal-noisy` (divergent branch).
- Content delta relevant to M2 packet: only the two packet files; both are
  byte-identical on source and optimal-noisy. No other 83174f456-only content
  needs merging into optimal-noisy.

## Scope lock / non-closure

- Scope is exactly epsilon=1/20 symmetric substitution noise only, per
  `docs/research/joint-input-linear-goal-506.md` (milestone 2). The packet note
  states the locked model: primitive circular DNA genomes of unknown length
  `h >= L >= 2`, singleton own-length spectrum fibre, branching permitted, `n`
  iid uniform-start oriented reads of common length `L`, estimator receives
  neither `h` nor `B`, target `N_A <= C * N*(B,L,delta)` uniformly in
  `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`.
- No other noise rates, fixed-L extension, known-length-only algorithm,
  heterogeneous read lengths, performance benchmark, exact leading constant, or
  general lower-bound completion is claimed.
- No closure claim. The packet note states "No closure claim for milestone 2",
  "Milestone 2 remains open — algorithm and upper bound not yet discovered",
  and "No 5% noise upper bound or algorithm (Feasible5 feasibility or minimax
  sample complexity) is claimed here".

## Claims / references checked

- `docs/research/packet-m2-opt-noisy-506.md` exists on optimal-noisy and is
  identical to the 83174f456 source version.
- `docs/research/verify_packet_m2_opt_noisy.py` exists on optimal-noisy and is
  identical to the 83174f456 source version.
- `docs/research/verify_506_noisy5_review.py` exists and passes.
- `docs/research/joint-input-linear-goal-506.md` exists (scope lock).
- `AssemblyP1/Noisy5ChannelAlgebra.lean` and
  `AssemblyP1/Noisy5AdjacentLower.lean` exist; no `sorry`/`admit` tokens found
  by text check. `AssemblyP1.lean` imports both modules.
- The packet note's M2-open/lower-bound-only status is consistent with the
  scope lock: adjacent lower bound infrastructure is present; no 5% algorithm,
  upper bound, or Feasible5 feasibility claim is made.

## Reproduced commands

Run from the repository root on `origin/optimal-noisy` worktree:
- `python3 -I docs/research/verify_packet_m2_opt_noisy.py` -> `OK: 50 checks passed`
- `python3 -I docs/research/verify_506_noisy5_review.py` -> `OK: 1495 checks passed`
- `python3 -I docs/research/verify_506_packet_m2_opt_noisy_83174f456_audit.py` -> PASS

Not run: `lake build` (not requested; no Lean rebuild performed). The packet
note's "Lean build..." evidence line is not independently reproduced here;
source-level no-sorry/admit and root import/pointer checks were reproduced.

## Caveats (non-blocking)

- This is an audit of an already-covered source commit, not a merge. Merging
  83174f456 into optimal-noisy would be directionally wrong (old divergent
  branch missing current optimal-noisy content).
- The packet's Lean-build evidence is not re-run here; the Lean source files
  were checked only for `sorry`/`admit` absence and root import presence.
- M2 remains open: no 5% algorithm/upper bound/Feasible5 feasibility claim is
  made or verified here.

Verdict: **PASS**. 83174f456 is already covered on `origin/optimal-noisy`
(identical packet note + verifier); it is **NOT merge-needed**.
