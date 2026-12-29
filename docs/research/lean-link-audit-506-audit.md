# Audit: Lean link audit for Section 8 (D29) (`m4sec8leanlinkaudit`, #506, M3/M4 support)

**Audit target:** `origin/research/506-s51-m4sec8leanlinkaudit-20261229` at commit
`5af117fc9141eaeee236ad2742ec8867435ef083` ("docs: phrase D29 Lean check note as
factual verification note (#506)").
**Target files (at 5af117fc):** `docs/research/m4-sec8-leanlinkaudit-506.md`,
`paper/sections/08-algorithmic-complexity.tex`,
`scripts/verify_506_paper_section8_leanlinkaudit.py`.
**Prior related audit:** `docs/research/m4sec8leanlinks-506-audit.md` on
`origin/research/506-s51-m4sec8leanlinksaudit-20261226` at commit `b1ec0e52`
(table-link fix; PASS).
**Named optimal-noisy base at audit time:** `d98b3f27` (merge 691,
"Integrate B=L balanced D>=2 orbit re-audit PASS").
**This audit branch:** `research/506-s51-m4sec8leanlinkaudit-audit-20261229`
(based on `origin/optimal-noisy`).

Scope: independent audit of the Lean link audit packet (D29 full Lean check
reference in Section 8). No target files fixed in place; this note records
findings. No merge performed. No milestone-2/3/4 closure claim. Scope lock:
[docs/research/joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20` symmetric substitution).

## What changed (target)

Two commits on top of `b5f11816` (merge 690), three files, 94 insertions:

1. `dccaeb5f` "docs: reference D29 full Lean check result in Section 8 (#506)" -
   adds a 9-line verification note to the Lean-endpoints subsection of
   `paper/sections/08-algorithmic-complexity.tex` (after the
   "No claim of closure of milestones 2--4..." caveat) and the packet ledger.
2. `5af117fc` "docs: phrase D29 Lean check note as factual verification note (#506)" -
   rephrases the note as "Verification note (factual, no closure claim): ..."
   and adds `docs/research/m4-sec8-leanlinkaudit-506.md` plus
   `scripts/verify_506_paper_section8_leanlinkaudit.py`.

Net paper change: a factual verification note only. No Lean source changed.
No new theorem. No change to `\mathcal U_a` or `\mathcal U_b`. The conditional
status of `thm:noisy-linear-optimal-conditional` is unchanged.

## Checks

### 1. Lean link audit factual and conservative (PASS)

- The note is confined to the Lean-endpoints subsection of Section 8 and
  states only that the full Lean check of this manuscript's proof links,
  recorded as D29 `checklean.out`, completed with BUILD-OK, PROOFLINKS-OK,
  LEANCHECKER-OK, and AXIOMS-OK (all lean checks done), with axioms only
  `propext`, `Classical.choice`, and `Quot.sound`.
- It is explicitly framed as a "factual verification note", "not a
  milestone-2/3/4 closure claim", not changing the conditional status of
  Theorem `thm:noisy-linear-optimal-conditional`, and not asserting any
  general lower bound.
- It sits after the existing caveat ("No claim of closure of milestones 2--4
  is made, and no general lower bound is claimed"), so it cannot be read as
  upgrading the conditional statement.
- No new theorem, axiom, or Lean declaration is introduced; no Lean source
  changed. The table `tab:noisy-lean-endpoints` and its "kernel-checked"
  rows are untouched by this packet.
- Scope lock intact: epsilon = 1/20, B = L noisy-guard bookkeeping only;
  no other noise rate, no general lower bound, no milestone completion.

### 2. D29 reference correctness (PASS)

Required D29 tokens all present in `paper/sections/08-algorithmic-complexity.tex`
and checked by `scripts/verify_506_paper_section8_leanlinkaudit.py`:

- "Verification note (factual, no closure claim)" - present.
- "D29" and "checklean.out" - present.
- "BUILD-OK", "PROOFLINKS-OK", "LEANCHECKER-OK", "AXIOMS-OK" - present.
- "all lean" / "checks done" - present (as "all lean checks done").
- "propext", "Classical.choice", "Quot.sound" - present.

The four check statuses and the three-axiom list match the D29 result as
stated in the checklist. The target verifier
(`scripts/verify_506_paper_section8_leanlinkaudit.py`) exits 0 on the target
worktree, and `python3 scripts/check-research-docs.py` passes there.

Caveat (non-blocking): D29 `checklean.out` is not stored in this repository,
so the D29 result tokens are reported as the original author's recorded
verification result; no independent kernel reproduction was performed in
this audit. The note is phrased as a factual verification note rather than
a fresh kernel-check claim, which is consistent with this limit.

### 3. `python3 scripts/check-research-docs.py` (PASS)

- On this audit branch base (`origin/optimal-noisy` at `d98b3f27`):
  `research documentation integrity checks passed`.
- On the target worktree (`origin/research/506-s51-m4sec8leanlinkaudit-20261229`
  at `5af117fc`): `research documentation integrity checks passed`.
- The target verifier also runs `check-research-docs.py` internally and
  passes.

### 4. Merge-clean vs `origin/optimal-noisy` (PASS, content merge-clean)

- Target parent is `b5f11816` (merge 690), which was `origin/optimal-noisy`
  at the time of the first target commit; current tip is `d98b3f27`
  (merge 691), so the target is one merge behind current tip.
- `git merge-tree --write-tree origin/optimal-noisy origin/research/506-s51-m4sec8leanlinkaudit-20261229`
  succeeds and returns tree `46b39ede3a95eddf177b97a0d36ec4199b01af85`
  with no conflicts: content is merge-clean against current
  `origin/optimal-noisy`.
- The target's own diff is docs/paper/script only; no Lean source, so no
  Lean build regression is introduced.

### 5. Commit metadata (PASS)

Target commit `5af117fc`:
- Author/committer: `Otto Jung <otto.jung@vauplace.com>`.
- PGP signature present (`gpgsig` in commit object; key `1BEDDF96D7B1BA2B`).
- Co-author trailer present:
  `Co-authored-by: Beam Contributor (OpenCode) <noreply@opencode.ai>`.
- Cryptographic validity reported as unknown trust by this environment (U),
  consistent with other audits; structural presence confirmed.

## Repairs / issues

None required. Minor (non-blocking) notes:

- The target branch is based on an older `origin/optimal-noisy` tip (merge 690,
  `b5f11816`) rather than the current tip (merge 691, `d98b3f27`), but it is
  content-merge-clean against the current tip (see check 4). Rebase on tip before
  integration is recommended but not required for correctness.
- D29 `checklean.out` is not stored in this repository, so the D29 result
  tokens are taken as the original author's recorded report; no independent
  kernel reproduction was performed here. The note is already phrased as a
  factual verification note, so no rewording repair is required.
- The target packet ledger (`docs/research/m4-sec8-leanlinkaudit-506.md`)
  leaves "Branch/commit" as a branch name without a concrete hash; minor.
- `HANDOVER.md` is not present on `origin/optimal-noisy` in this worktree
  (consistent with prior audits); no HANDOVER claim was audited.

## Verdict

**PASS.**

The Lean link audit packet is factual and conservative: it adds only a
verification note referencing the D29 full Lean check result with the correct
status tokens and axiom list, makes no new theorem/closure claim, leaves the
conditional status of `thm:noisy-linear-optimal-conditional` unchanged, and
passes `scripts/check-research-docs.py` and the packet's own verifier. No
R-LLA-* repairs are required.

## Evidence

- Target commit: `5af117fc9141eaeee236ad2742ec8867435ef083`
- Target branch: `origin/research/506-s51-m4sec8leanlinkaudit-20261229`
- Base checked: `origin/optimal-noisy` (`d98b3f27`, merge 691)
- Target diff stat: 3 files, 94 insertions
  (`docs/research/m4-sec8-leanlinkaudit-506.md`,
  `paper/sections/08-algorithmic-complexity.tex`,
  `scripts/verify_506_paper_section8_leanlinkaudit.py`)
- Verifier outputs:
  - target: `python3 scripts/verify_506_paper_section8_leanlinkaudit.py` -> `paper Section 8 Lean link audit verification: OK`
  - target: `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`
  - base: `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`
- Merge check: `git merge-tree --write-tree origin/optimal-noisy origin/research/506-s51-m4sec8leanlinkaudit-20261229`
  -> tree `46b39ede3a95eddf177b97a0d36ec4199b01af85` (no conflicts)
- Commit metadata: `git log --format=... -1 5af117fc` -> author/committer
  Otto Jung, signed (key `1BEDDF96D7B1BA2B`), co-author trailer present.
- Source checks: `git diff --name-only b5f11816..5af117fc` (no Lean files).

## Audit ledger

- Question: Independently audit the Lean link audit packet on
  `origin/research/506-s51-m4sec8leanlinkaudit-20261229` at `5af117fc`
  (#506, M3/M4 support): is the Lean link audit factual and conservative;
  does it correctly reference D29 results (BUILD-OK, PROOFLINKS-OK,
  LEANCHECKER-OK, AXIOMS-OK, all lean checks done; axioms only
  [propext, Classical.choice, Quot.sound]); does
  `python3 scripts/check-research-docs.py` pass?
- Result: PASS. The packet adds only a factual verification note referencing
  the D29 full Lean check result with the correct status tokens and axiom
  list; it makes no new theorem or closure claim, leaves the conditional
  status of `thm:noisy-linear-optimal-conditional` unchanged, passes
  `check-research-docs.py` and its own verifier, and is content-merge-clean
  against current `origin/optimal-noisy`. No R-LLA-* repairs required.
- Epistemic class: source-text/static audit of paper and research-note claims
  plus commit-graph, metadata, and merge-cleanliness verification. No fresh
  Lean kernel elaboration/build was run (D29 `checklean.out` is not present
  in the repository; the D29 result is reported as the original author's
  recorded verification result).
- Assumptions: Audit read target files from `5af117fc`, compared against base
  `b5f11816`/`d98b3f27`; current `origin/optimal-noisy` was `d98b3f27` at
  audit time. Scope lock from
  [docs/research/joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  applies (exactly epsilon = 1/20, primitive circular singleton own-length
  L-spectrum fibre truths of unknown length h >= L >= 2, branching allowed,
  n iid uniform-start oriented reads of common length L, estimator gets
  neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B >= L and
  0 < delta <= 1/8, worst-case word-RAM O(nL)).
- Evidence: commands listed above (git show/log/merge-base/rev-list/diff,
  merge-tree, target verifier, check-research-docs on base and target,
  commit signature metadata, paper token inspection).
- Failed approaches: None.
- Recommended next packet: No repair needed for this packet. Optional
  follow-ups (non-blocking): rebase the target on current
  `origin/optimal-noisy` tip before integration; store or cite the D29
  `checklean.out` artifact for independent reproducibility if desired.
- Branch/commit: `research/506-s51-m4sec8leanlinkaudit-audit-20261229` /
  (this audit commit; see git log).