# Audit: 506-s51-m4sec8leanlinks-20261226 (b1ec0e52)

## Question
Independent audit of `origin/research/506-s51-m4sec8leanlinks-20261226` at
`b1ec0e52d2b55fb7415f7f69ff90fe68c84b36a0` ("Add noisy B=L guard Lean endpoints
to Section 8.4 table", #506 M4).

## Scope checked
- `HANDOVER.md` (absent on `origin/optimal-noisy` / this worktree; not present to read).
- `docs/research/joint-input-linear-goal-506.md` (scope lock).
- Target branch diff/commits against `origin/optimal-noisy`.
- `paper/sections/08-algorithmic-complexity.tex` (target and base).
- Appendix-B ledger links (`paper/sections/b-epistemic-ledger.tex`).
- Merged M4/support context on `origin/optimal-noisy` (`docs/research/*-506.md`
  inspected selectively; no conflicting M4 note for this exact table-link fix).
- Claimed verifiers / relevant paper scripts.

## What changed
Two files, 52 insertions:
- `paper/sections/08-algorithmic-complexity.tex`: adds 5 rows to
  `tab:noisy-lean-endpoints` for `Noisy5BLGuardCapstone` /
  `Noisy5BLGuardSampleSize` endpoints already cited in Section 8.5 text.
- `PACKET-506-s51-m4sec8leanlinks-20261226-ledger.md`: root packet ledger.

## Checks

### 1. Change precise and correct
PASS.
- The five declarations exist in Lean source on the base/target:
  `AssemblyP1/Noisy5BLGuardCapstone.lean` (`e43_guardSampleSize_general`,
  theorem at line 61) and `AssemblyP1/Noisy5BLGuardSampleSize.lean`
  (`feasible5_sampleSize`, `exists_feasible5`,
  `sampleSize_le_const_mul_Nstar5`, `guardSample_le_const_mul_Nstar5`).
- Names/signatures match the table rows. Row descriptions are compact but
  consistent with the actual theorem statements and with Section 8.5 text.
- Section 8.5 already cited all five endpoints in prose/proof text; the
  "table omitted them" claim is accurate.
- Appendix B already contains the same five `\LeanProof` links
  (`paper/sections/b-epistemic-ledger.tex` lines 1054-1058), so the
  "already linked in appendix B" claim is accurate.
- No Lean source changed. No new theorem/closure claim. Table caption and
  surrounding caveats ("No claim of closure of milestones~2--4..." / "not its
  completion" in 8.5) remain intact.

### 2. Scope lock intact
PASS.
- Change is epsilon=1/20, B=L noisy-guard bookkeeping only, matching the #506
  scope-lock milestone context. No other noise rates, no general lower bound,
  no milestone-completion claim, no change to `\mathcal U_a`/`\mathcal U_b`,
  no unrelated research.

### 3. Paper build/verifiers pass as claimed
PASS (claimed scripts reproduced).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
- `python3 paper/test-proof-links.py` -> `Ran 12 tests ... OK`.
- `python3 paper/generate-proof-links.py --output /tmp/opencode/lean-proof-links-test.tex`
  -> `Lean source links: 432 exact declaration locations` (matches ledger).

Not run / not claimed: `paper/verify-proof-links.py` requires a built PDF
(`source pdf` args) and no PDF/TeX build was produced here; ledger did not
claim it. No `.lean` changes, so no Lean build was required/run.

### 4. Merge-clean vs `origin/optimal-noisy`
PASS WITH NOTE (content merge-clean; branch behind tip).
- Target commit parent is `e5f46f94` (merge 618), which was `origin/optimal-noisy`
  at the time. Current `origin/optimal-noisy` tip is `b92adf71` (merge 619),
  so the branch is one merge behind current tip (not rebased on tip).
- `git merge-tree --write-tree origin/optimal-noisy origin/research/506-s51-m4sec8leanlinks-20261226`
  succeeds and returns a tree (`ac660c5a...`) with no conflicts: content is
  merge-clean against current `origin/optimal-noisy`.

### 5. Commit metadata
PASS.
- Author/committer: `Otto Jung <otto.jung@vauplace.com>`.
- PGP signature present (`git cat-file -p b1ec0e52` shows `gpgsig`).
- Co-author trailers present: `Iceman Free (OpenCode) <noreply@opencode.ai>`
  and `Antonina Agent PQpPCyvWAD8Bdol2Dcs5Lg-flowed <PQpPCyvWAD8Bdol2Dcs5Lg-flowed@antonina.local>`.
- Signature cryptographic validity was not re-verified here (no local key
  trust check performed); structural presence confirmed.

## Repairs / issues
- Minor (non-blocking): worker added a root `PACKET-...ledger.md` but no
  `docs/research/*` note as the packet template requested; the root ledger also
  leaves `Commit: (see git log on this branch)` unfilled. No paper/claim impact.
- Minor (non-blocking): branch is based on older optimal-noisy tip (merge 618),
  though merge-clean against current tip.

## Verdict
PASS / PASS (with minor non-blocking repairs noted).

The paper change is precise, correctly linked, scope-locked, and the claimed
verifiers pass. No theorem/closure claim added. Branch is content-merge-clean
against current `origin/optimal-noisy` but should be rebased on tip before
integration.

## Evidence
- Target commit: `b1ec0e52d2b55fb7415f7f69ff90fe68c84b36a0`
- Target branch: `origin/research/506-s51-m4sec8leanlinks-20261226`
- Base checked: `origin/optimal-noisy` (`b92adf71`, merge 619)
- Verifier outputs (reproduced in temp worktree of b1ec0e52):
  - `python3 scripts/check-research-docs.py` PASS
  - `python3 paper/test-proof-links.py` PASS (12 tests)
  - `python3 paper/generate-proof-links.py --output /tmp/opencode/lean-proof-links-test.tex` PASS (432 exact declaration locations)
- Merge check: `git merge-tree --write-tree origin/optimal-noisy origin/research/506-s51-m4sec8leanlinks-20261226` -> tree `ac660c5a62d18aacc679332c81fa0304759276f2` (no conflicts)
