# Issue #506 historical research notes (archived 2026-12-10)

Historical material; may be superseded. These are records of the
investigation, not the current answer. See the
[problem and answer](../../../../docs/open-problem.md),
[verification index](../../../../docs/verification.md), and the controlling
plan `docs/research/joint-input-linear-goal-506.md` on `main` for current
statements. Parent index: [../README.md](../README.md).

## Provenance (pinned originals)

All files in this directory are byte-identical snapshots of the originals
at the pinned commits below (verified by blob hash). Original locations
are preserved in the pinned commits; contents were not edited.

- PR #507 head: `78a81831415ed3a4021d0148a54d0d577c13a56f`
  (merge base `49adde2ea16797c37398cd0d9d48798f124da1b3`), 38 notes from
  `docs/research/`.
- PR #518 tip: `e947f36b1fdd67405b15623cac59282962c6fa55`
  (stacked on #507 head), 2 incremental notes from `docs/research/`.

Every source commit on `49adde2..e947f36` (40 commits) is authored and
committed by Otto Jung `<otto.jung@vauplace.com>`. Two of those commits
also carry the existing trailer
`Co-authored-by: SubQ Savant 1.4 Free <subq-savant@opencode.local>`, and
both touch an archived note path, so that attribution is preserved here:
`28a340daa3f3f48ccd8ff6220d4aaff46f02f014` added
`docs/research/research-shell-count.md`, and
`a0fd8f6119ebf6e9e8cec768a5aca26537135090` added
`docs/research/research-heavy-rank.md`. No other source commit in the
range carries a co-author trailer (checked with `git log` trailers and
note-path diffs). All 40 notes were absent from `main`
at `1745f374357c4d965c10b1e14403d93ebd9b6ecd` when archived.

## Epistemic labels

These notes are **historical analytical candidates and bounded
computational results**. Many are proof candidates pending audit, not
kernel-checked results; some are obsolete. Merging them preserves the
record and the stated evidence level; it does not promote any claim.
They are **not** current approved scope and **not** solved milestones:
the current four-milestone plan in `docs/research/joint-input-linear-goal-506.md`
controls. In particular, no note here establishes the 5%-noise milestone
or uniform minimax competitiveness unless it says so itself.

### A. Fixed-L preservation core (owner-requested durable preservation)

- [fixed-L-computational-milestone-506.md](fixed-L-computational-milestone-506.md)
- [fixed-L-confidence-free-impossibility-506.md](fixed-L-confidence-free-impossibility-506.md)
- [fixed-L-exact-minimax-506.md](fixed-L-exact-minimax-506.md)
- [fixed-L-finite-sample-certificate-506.md](fixed-L-finite-sample-certificate-506.md)
- [fixed-L-information-examples-506.md](fixed-L-information-examples-506.md)
- [fixed-L-joint-high-confidence-506.md](fixed-L-joint-high-confidence-506.md)
- [fixed-L-maximal-noise-506.md](fixed-L-maximal-noise-506.md)
- [fixed-L-pointwise-reliability-506.md](fixed-L-pointwise-reliability-506.md)
- [fixed-L-unified-estimator-506.md](fixed-L-unified-estimator-506.md)
- [fixed-L-independent-audit-round9.md](fixed-L-independent-audit-round9.md)
  (originally `docs/research/audits/fixed-L-independent-audit-round9.md`;
  flattened into this directory, content unchanged)
- [research-heavy-rank.md](research-heavy-rank.md)
  (source commit `a0fd8f6119ebf6e9e8cec768a5aca26537135090` carrying
  `Co-authored-by: SubQ Savant 1.4 Free <subq-savant@opencode.local>`;
  see Provenance)
- [research-shell-count.md](research-shell-count.md)
  (source commit `28a340daa3f3f48ccd8ff6220d4aaff46f02f014` carrying
  `Co-authored-by: SubQ Savant 1.4 Free <subq-savant@opencode.local>`;
  see Provenance)

### B. Clean all-lengths notes — historical; clean formalization is in open PR #531, not on `main`

These notes are historical analytical candidates. Related clean
formalization work is in PR #531, which is still open and not merged to
`main` as of this archival snapshot; do not read this grouping as
superseded-by-`main` or as a solved milestone on `main`.

- [clean-all-lengths-competitiveness-506.md](clean-all-lengths-competitiveness-506.md)
- [clean-linear-all-lengths-506.md](clean-linear-all-lengths-506.md)
- [clean-sharp-all-lengths-506.md](clean-sharp-all-lengths-506.md)

### C. Noisy / unknown-length analytical candidates (historical, partly obsolete)

- [annihilating-recurrence-noisy-506.md](annihilating-recurrence-noisy-506.md)
- [audit-and-noisy-rate-frontier-506.md](audit-and-noisy-rate-frontier-506.md)
- [branch-compressed-singleton-506.md](branch-compressed-singleton-506.md)
- [branch-packing-506.md](branch-packing-506.md)
- [cross-validated-periodic-test-506.md](cross-validated-periodic-test-506.md)
- [faster-prefix-selector-506.md](faster-prefix-selector-506.md)
- [full-length-noisy-sharp-506.md](full-length-noisy-sharp-506.md)
- [heavy-cycle-runs-506.md](heavy-cycle-runs-506.md)
- [high-noise-second-interval-506.md](high-noise-second-interval-506.md)
- [maximal-noise-endpoint-506.md](maximal-noise-endpoint-506.md)
- [near-full-noisy-competitiveness-506.md](near-full-noisy-competitiveness-506.md)
- [odd-four-moment-reconstruction-506.md](odd-four-moment-reconstruction-506.md)
- [parity-padding-stretch-506.md](parity-padding-stretch-506.md)
- [partial-periodic-mixture-filter-506.md](partial-periodic-mixture-filter-506.md)
- [periodic-mixture-generator-506.md](periodic-mixture-generator-506.md)
- [rational-six-moment-reconstruction-506.md](rational-six-moment-reconstruction-506.md)
- [relative-risk-selector-506.md](relative-risk-selector-506.md)
- [short-read-noisy-competitiveness-506.md](short-read-noisy-competitiveness-506.md)
- [singular-ray-exponent-506.md](singular-ray-exponent-506.md)
- [six-moment-near-full-506.md](six-moment-near-full-506.md)
- [unknown-length-competitiveness-506.md](unknown-length-competitiveness-506.md)
- [unknown-length-minimax-506.md](unknown-length-minimax-506.md)
- [variance-guided-peeling-506.md](variance-guided-peeling-506.md)

### D. Incremental #518 notes (on top of #507 head)

- [joint-budgeted-tensor-506.md](joint-budgeted-tensor-506.md) —
  partial 5% research (uniform-runtime budgeted tensor estimator);
  explicitly **not** a uniform minimax-competitiveness claim.
- [joint-exclusion-quartic-lower-506.md](joint-exclusion-quartic-lower-506.md) —
  exclusion endpoint at ε = 1; outside the 5% scope lock. Preserved for
  completeness; tracked separately from the 5% milestone.

## Dependency pointers (not in this PR)

This is a docs-only archival PR. Each note's verifiers, algorithms, and
Lean modules remain at their original immutable paths in the pinned
commits above and need separate salvage PRs:

- Verify scripts (#507): `78a8183:docs/research/verify_506_*.py`,
  `78a8183:docs/research/verify_unknown_length_structure.py` (23 scripts;
  `verify_506_clean_sharp.py` is a shared dependency of four of them).
- Verify scripts (#518): `e947f36:docs/research/verify_506_joint_budgeted_tensor.py`,
  `e947f36:docs/research/verify_506_joint_exclusion_quartic.py`.
- Algorithms: `78a8183:algorithms/length_blind_fixed_L.py`,
  `e947f36:algorithms/length_blind_budgeted_tensor.py`.
- Lean modules (#507 absent from `main`): `78a8183:AssemblyP1/*.lean`
  (11 modules); (#518): `e947f36:AssemblyP1/JointNoisySecondMoment.lean`,
  `e947f36:AssemblyP1/JointExclusionBackground.lean`.

PRs #507 and #518 are not replaced or closed by this archival PR; their
Lean/code salvage still needs separate PRs against current `main`.
