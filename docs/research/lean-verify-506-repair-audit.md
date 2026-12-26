# Audit: repaired Lean verification note/ledger (`lean-verify-506-review.md`, #506 S51)

**Audit target:** repaired note/ledger on branch
`origin/research/506-s51-leanverifyrepair-20261226` at commit
`011eb91cbef0aa9452a6b3980b442f48065a0784` ("Repair lean-verify note/ledger per independent audit (#506)").
**Target files (at 011eb91c):** `docs/research/lean-verify-506-review.md`,
`PACKET-506-s51-leanverify-20261225-ledger.md`.
**Original verified note/ledger commit:** `a632a2ef195d21cfacb06aef5b2f092a601548f8`
(`research/506-s51-leanverify-20261225`, "Verify #print axioms for optimal-noisy: LengthOrderedRule and Noisy5 modules, add review and ledger").
**Prior audit:** `docs/research/lean-verify-506-audit.md` on
`research/506-s51-leanverifyaudit-20261226` at commit `30ecbbdd` (PASS with repairs, reporting/reproducibility).
**Named optimal-noisy base at audit time:** `472819d8f7...` ("Integrate contest-residuals-beyond audit PASS (2ca53181) (merge 574)").
**This audit branch:** `research/506-s51-leanverifyrepairaudit-20261226` (based on `origin/optimal-noisy`).

Scope: audit the repaired note/ledger claims only. No target files fixed in place;
this note records findings. No merge performed. No milestone-3 completion claim.

## Verdict

**PASS.**

The repaired note/ledger apply the five repairs requested by the prior audit
(30ecbbdd): note/base commit distinction, behind-current-base / unchanged-source
merge-cleanliness status, qualified non-reproduced kernel/build claims with
clean-worktree reproduction-attempt evidence, tightened root Noisy5
`#print axioms` wording (lines 1512-1515 named), and retained "No milestone 3
completion claimed". Independently reproduced source-level checks support the
repaired claims. No overstated kernel-check/axiom/milestone-completion claim
remains.

## 1. Merge-cleanliness / branch shape (PASS)

Commands:
- `git log --oneline --max-count=5 011eb91c` → `011eb91c Repair lean-verify note/ledger per independent audit (#506)`; `a632a2ef Verify #print axioms ...`; `1fe7df28 Integrate contest residuals audit PASS` ...
- `git merge-base 011eb91c a632a2ef` → `a632a2ef195d21cfacb06aef5b2f092a601548f8` (repair is directly on top of original target).
- `git merge-base 011eb91c origin/optimal-noisy` → `1fe7df289af01c2c2b0d46d46eebb945dc9a5028`.
- `git rev-parse --short origin/optimal-noisy a632a2ef 011eb91c` → `472819d8`, `a632a2ef`, `011eb91c`.
- `git rev-list --count 1fe7df28..origin/optimal-noisy` → `14`; `git rev-list --count 1fe7df28..a632a2ef` → `1`; `git rev-list --count a632a2ef..origin/optimal-noisy` → `14`.
- `git diff --name-only a632a2ef..011eb91c` → only `PACKET-506-s51-leanverify-20261225-ledger.md`, `docs/research/lean-verify-506-review.md`.
- `git diff --name-only origin/optimal-noisy..a632a2ef -- AssemblyP1/Noisy5ChannelAlgebra.lean AssemblyP1/Noisy5AdjacentLower.lean AssemblyP1/LengthOrderedRule.lean AssemblyP1.lean` → no output.

Conclusion: repair branch is based on `a632a2ef` (not on current optimal-noisy tip) and is behind current `origin/optimal-noisy` by 14 commits through merge base `1fe7df28`; the two repaired files are the only changes in the repair commit; the three audited Lean modules and checked `AssemblyP1.lean` lines are identical on `a632a2ef` and current `origin/optimal-noisy`. This matches the repaired note/ledger.

## 2. Prior-audit repairs applied (PASS)

Prior audit (30ecbbdd) required five repairs:

1. **Distinguish note commit from base commit.** Applied. Note header gives `Note commit: a632a2ef...` and `Named base (merge base): 1fe7df289...`; ledger gives both and the merge-base. No "Commit: 1fe7df28" metadata confusion remains.
2. **Update behind-current-base / unchanged-source merge-cleanliness.** Applied. Note states "1 commit ahead of the merge base and 14 commits behind current `origin/optimal-noisy` (`472819d8f7...`) at audit time; no merge performed" and records the unchanged-source `git diff --name-only ...` check. Ledger matches. Counts verified independently.
3. **Qualify kernel/build claims as not reproducible in clean worktree; include reproduction-attempt evidence.** Applied. Note labels original author report vs not reproduced, gives clean-worktree evidence (`.lake/` absent; module oleans absent; `lake exe cache get` timed out after 120s, exit 143, no output captured before timeout; no conflicting Lean/lake process; no `lake build --no-build` / `lake env lean` / scratch sweep run). Ledger gives same qualification. The repair does not fabricate kernel-check output.
4. **Tighten root Noisy5 `#print axioms` wording.** Applied. Note names root lines 1512-1515 and the four names (`K5_mul_M5`, `chanExp5_debias_sq`, `noisy5_adjacent_kl`, `Nstar5_lower`) and states "AssemblyP1.lean also contains other Noisy5 `#print axioms` lines for later modules".
5. **Keep no milestone-3 completion claim.** Present in note ("No milestone 3 completion claimed" appears in body and footer) and ledger.

## 3. Independent source-level verification (PASS, source/static only)

Commands run in this clean worktree (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanverifyrepairaudit`, branch `research/506-s51-leanverifyrepairaudit-20261226` at `472819d8`, no `.lake/`, no Lean/lake processes running):

- `rg -n "sorry|admit|\baxiom\b" AssemblyP1/Noisy5ChannelAlgebra.lean AssemblyP1/Noisy5AdjacentLower.lean AssemblyP1/LengthOrderedRule.lean` → no output (exit 1 / no matches).
- `rg -n "#\[|sorryAx|native_decide|implemented_by|extern\b|unsafe\b" AssemblyP1/Noisy5ChannelAlgebra.lean AssemblyP1/Noisy5AdjacentLower.lean AssemblyP1/LengthOrderedRule.lean` → no output (exit 1 / no matches).
- `rg -n "^(theorem|lemma|def|axiom|#print axioms)"` on the three files:
  - `AssemblyP1/Noisy5ChannelAlgebra.lean`: 16 theorems + 5 defs (`K5`, `M5`, `chanExp5`, `debias5`, `readK5`) + 6 `#print axioms` (`K5_mul_M5`, `M5_mul_K5`, `chanExp5_debias`, `chanExp5_debias_sq`, `read_debias_unbiased`, `read_debias_second_moment`).
  - `AssemblyP1/Noisy5AdjacentLower.lean`: 25 theorems + 1 def (`Feasible5`) + 4 `#print axioms` (`noisy5_adjacent_kl`, `testing_lower_of_divergence_le`, `noisy5_randomized_minimax_lower`, `Nstar5_lower`).
  - `AssemblyP1/LengthOrderedRule.lean`: 2 theorems + 1 def (`unbeaten`) + 2 `#print axioms` (`shortest_unbeaten_eq_truth`, `equiv_of_unbeaten_minimal`, fully qualified).
- `sed -n '1,10p' AssemblyP1.lean` → lines 1-3 are `import AssemblyP1.CleanRAMResults`, `import AssemblyP1.Noisy5ChannelAlgebra`, `import AssemblyP1.Noisy5AdjacentLower`.
- `sed -n '1508,1520p' AssemblyP1.lean` → lines 1512-1515 are the four named Noisy5 root `#print axioms` for the two modules; lines 1516+ contain other Noisy5 `#print axioms` (later modules), confirming the note's qualification.
- `ls -la .lake/` → absent. `ps -ef | grep -i '[l]ake\|[l]ean'` → no running Lean/lake processes.

All reproduced source-level claims in the repaired note/ledger match.

## 4. Commit/signature metadata check (PASS)

Command: `git log --format="author=%an <%ae>%ncommitter=%cn <%ce>%nsigner=%GS%nkey=%GK%n%B---END---" -1 011eb91c`

Observed:
- author = `Otto Jung <otto.jung@vauplace.com>`
- committer = `Otto Jung <otto.jung@vauplace.com>`
- signer = `Otto Jung <otto.jung@vauplace.com>`
- key = `1BEDDF96D7B1BA2B`
- co-author trailer present: `Co-authored-by: Iceman Free (OpenCode agent) <noreply@opencode.ai>`

This is consistent with AGENTS.md commit attribution/signing rules (Otto Jung author/committer, signed commit, explicit co-author trailer).

## 5. Scope/claim discipline (PASS)

- No milestone-3 completion claim in repaired note or ledger.
- Kernel/build claims are explicitly labeled as original author report and "not reproduced in this clean worktree"; no fresh kernel-check claim is made.
- The note/ledger limit supported evidence to source-text/static checks plus the original un-reproduced report.
- Scope lock respected: discussion remains within #506 / 5% (`ε=1/20`) noisy modules and the named combinatorics module; no other noise rates, no general lower-bound/milestone-completion claim.

## 6. Minor notes (non-blocking)

- The repaired ledger ends with `Commit: (this repair commit)` (a placeholder rather than the concrete hash `011eb91c`). This is not misleading in the way the prior `Commit: 1fe7df28` base-commit label was, but a concrete hash would be cleaner. Non-blocking.
- The repaired note retains the carried-over context sentence "A complete `lake build` (CI `--wfail`) of the root file remains outstanding due to 29 direct root imports lacking oleans..." which was not independently verified here; it is clearly labeled as outstanding/not reproduced.
- `HANDOVER.md` was requested by the packet but is not present in this worktree (`find . -maxdepth 3 -name 'HANDOVER*'` -> none; not on `origin/optimal-noisy`). No HANDOVER claim was audited.

## Evidence summary

- Target diff/identity: `git show --name-only 011eb91c`; `git diff --name-only a632a2ef..011eb91c`; `git merge-base ...`; `git rev-list --count ...`; `git diff --name-only origin/optimal-noisy..a632a2ef -- <four files>`.
- Prior audit: `docs/research/lean-verify-506-audit.md` at `30ecbbdd` (`research/506-s51-leanverifyaudit-20261226`).
- Original target: `git show a632a2ef:docs/research/lean-verify-506-review.md`.
- Source checks: `rg` sorry/admit/axiom/unsafe scans; theorem/def/#print-axioms enumeration; `AssemblyP1.lean` import/root-axiom lines.
- Environment: `ls -la .lake/` absent; `ps -ef | grep -i '[l]ake\|[l]ean'` no running Lean/lake processes.
- Signature: `git log --format=... -1 011eb91c`.

## Audit ledger

- Question: Independently audit the repaired lean-verify note/ledger on `origin/research/506-s51-leanverifyrepair-20261226` at `011eb91c` (#506, HANDOVER priority 7 / M3 support audit-first): were the prior audit's reporting/reproducibility repairs applied correctly; are metadata/commit/base claims accurate; is there any overstated kernel-check/axiom/milestone-completion claim; is merge-cleanliness reported clearly?
- Result: PASS. The five prior-audit repairs are applied correctly; metadata/commit/base/behind-current counts and unchanged-source claims are accurate; kernel/build claims are explicitly qualified as original-author/unreproduced with clean-worktree evidence; no overstated kernel-check/axiom/milestone-completion claim found; merge-cleanliness is clearly reported (repair branch based on `a632a2ef`, 1 commit ahead of merge base `1fe7df28`, 14 commits behind current `origin/optimal-noisy` `472819d8`, no merge).
- Epistemic class: source-text/static audit of note/ledger claims plus commit-graph/metadata verification. No fresh Lean kernel elaboration/build was run (no `.lake/`, no oleans, no lake command run in this audit).
- Assumptions: Audit read target files from `011eb91c`, compared against original `a632a2ef` and prior audit `30ecbbdd`; current optimal-noisy was `472819d8` at audit time. `HANDOVER.md` requested by packet was not present in this worktree. Scope lock from `docs/research/joint-input-linear-goal-506.md` applies (exactly ε=1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL)).
- Evidence: commands listed above (git show/log/merge-base/rev-list/diff/rev-parse, rg source scans/counts, AssemblyP1.lean line inspection, .lake/absence, no running Lean/lake processes, commit signature metadata). `python3 scripts/check-research-docs.py` passes.
- Failed approaches: None. No Lean kernel/build reproduction attempted because this is a source-level audit and the repaired note already qualifies those claims as not reproduced.
- Recommended next packet: No note/ledger repair needed. For actual kernel-checked confirmation, rerun the two Noisy5 module build/`#print axioms` checks in a worktree with Mathlib cache/oleans available and capture outputs; keep #506 milestone-2/milestone-4 work scoped to the plan.
- Branch/commit: `research/506-s51-leanverifyrepairaudit-20261226` / (this audit commit; see git log).
