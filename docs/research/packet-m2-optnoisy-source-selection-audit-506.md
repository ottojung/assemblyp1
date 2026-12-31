# Audit/selection: packet-m2-opt-noisy source branches (#506 M2)

Question: For #506 milestone 2 only (epsilon=1/20), which of the two
packet-m2-opt-noisy source branches is merge-ready against
`origin/optimal-noisy`? Selection only; no merge, no M2 closure claim.

Scope lock (re-stated, not widened): `docs/research/joint-input-linear-goal-506.md`
milestone 2 only. Exactly epsilon=1/20 symmetric substitution noise;
primitive circular DNA genomes of unknown length `h >= L >= 2`; singleton
own-length L-spectrum fibre; branching permitted; `n` iid uniform-start
oriented reads of common length `L`; estimator receives neither `h` nor
`B`; target `N_A <= C * N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`. No other noise rates, no
fixed-L extension, no known-length-only algorithm, no heterogeneous read
lengths, no performance benchmark, no exact leading constant, no general
lower-bound completion claim.

Base for this audit: `origin/optimal-noisy` = `6950bc2d8330e6d2e8afdcc24540fa6d97369f6a`
(local worktree detached at this tip; `git ls-remote origin refs/heads/optimal-noisy`
confirmed the same hash on 2026-12-31).

## Source branches compared

| Source | Tip | Base | Files touched vs base | Net diff vs origin/optimal-noisy (merge-tree) |
|---|---|---:|---|---|
| `packet-m2-opt-noisy` | `83174f45633efc9454e0950dc5c13660bc476e15` | `176526b02` | `docs/research/packet-m2-opt-noisy-506.md`, `docs/research/verify_packet_m2_opt_noisy.py` | empty (no changes) |
| `packet-506-m2-opt-noisy-s51` | `50a9839181670307dedb096767ff589f9d54344d` (3-commit stack: `9192d76f1`, `8050d8737`, `50a983918` over `8915e1e12`) | `8915e1e12` | `docs/research/packet-m2-opt-noisy-506.md`, `LEDGER` | `LEDGER` + 2-line correction in `docs/research/packet-m2-opt-noisy-506.md` |

## Evidence / checks

- Both source commits exist locally and are on origin (`refs/heads/packet-m2-opt-noisy`,
  `refs/heads/packet-506-m2-opt-noisy-s51`).
- `83174f456` content is already incorporated on `origin/optimal-noisy` as
  `15aa0a047f7` (`Add M2 optimal-noisy packet note and verifier (#506)`):
  `git diff origin/optimal-noisy..83174f456 -- <files>` is empty and
  `git merge-tree --write-tree origin/optimal-noisy 83174f456` produces a
  tree identical to `origin/optimal-noisy`.
- `50a983918` merges cleanly against `origin/optimal-noisy`
  (`git merge-tree --write-tree origin/optimal-noisy 50a983918` succeeds;
  no conflict). Its net effect is only the note correction plus a `LEDGER`
  file; it does not revert unrelated optimal-noisy content.
- Audit for `83174f456`: `1ff113a0ab4001f35a486f22c2b09ca3673569d5`
  (`audit: packet m2 optimal-noisy (#506 M2)`) on
  `origin/audit/506-s51-packet-m2-opt-noisy-83174f456`; verdict PASS
  (scoped, non-closing). Audit verifier `verify_packet_m2_opt_noisy_506_audit.py`
  reproduced: 78 checks passed (run against this worktree with the audit
  note read from the audit commit).
- Audit for `50a983918`: `20ddfc3075206bb1d9f429343528fcd199aa5ec4`
  (`audit: packet m2 optimal-noisy s51 correction (#506 M2)`) on
  `origin/audit-506-m2-opt-noisy-s51`; verdict PASS (correction accurate;
  M2 remains open). Audit verifier `verify_packet_m2_opt_noisy_audit.py`
  reproduced: 54 checks passed.
- Packet verifiers on origin/optimal-noisy base pass:
  `python3 -I docs/research/verify_packet_m2_opt_noisy.py` -> `OK: 50 checks passed`;
  `python3 -I docs/research/verify_506_noisy5_review.py` -> `OK: 1495 checks passed`.
- `scripts/check-research-docs.py` passes (see verifier run).

## Selection / merge-readiness

- `packet-m2-opt-noisy` (`83174f456`): **NOT merge-ready / not needed**.
  PASS audit exists and verifiers pass, but the source content is already
  present on `origin/optimal-noisy` (incorporated as `15aa0a047`); merge
  would be empty/redundant. No conflict, but no new content to integrate.
- `packet-506-m2-opt-noisy-s51` (`50a983918`): **merge-ready in the narrow
  audit sense** (PASS audit exists, referenced verifiers pass, merge-tree
  conflict-free against origin/optimal-noisy). Caveats: the audit commit
  `20ddfc307` is not on `origin/optimal-noisy` (it is on
  `origin/audit-506-m2-opt-noisy-s51` and on the local integration repo's
  `optimal-noisy` branch only); the source is a stale 3-commit stack whose
  net effect is only the note correction + `LEDGER`; integration should
  preserve the correction and avoid duplicating/conflicting audit-note
  filenames. This does not close M2.

## Non-closure / caveats

- This is a source-selection audit only. Milestone 2 remains open.
- No 5% algorithm, no 5% upper bound, no Feasible5 feasibility claim, no
  general lower-bound completion claim, and no closure claim are made.
- No Lean build was run in this audit; source/verifier checks only.
- The two existing audit notes share the filename
  `docs/research/packet-m2-opt-noisy-506-audit.md` on different audit
  branches; an integrator must avoid filename collision.

Recommended next packet: integrate only the net s51 correction
(note correction + LEDGER) through the normal reviewed integration path if
desired; do not merge the redundant 83174f456 source. Continue M2 work on
an actual 5% algorithm/upper-bound/Feasible5 packet; this audit adds no
such result.
