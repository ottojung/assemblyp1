# Independent audit: Lemma M need-bound corrected packet (#506 M2)

**Date:** 2026-12-30
**Audit target:** commit `a6a4a5fe974604c376517d7021b0ea988fa8163a` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemma_m_lean_fix_506`
(branch `research/506-s51-lemma-m-lean-fix-20261230`, based on
`origin/optimal-noisy` history). Audited in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemma_m_lean_fix_audit_506`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; no
closure claim). No theorem, no leaf-label change, no Lean file, no paper edit.

## 0. Verdict

**PASS (defensible).** The commit adds only
`docs/research/506-lemma-m-need-bound-lean-ready-506-fix.md` and
`docs/research/verify_506_lemma_m_need_bound_fix.py` (no `.lean` file). The
arithmetic claim is a local Lemma M support fact: `need(h) = 2*h + h*ceil(log2 h) + 1`
and `4^h * h! < 2^need(h)` for `h >= 2`, matching Lemma M in
[tournament-bgl-506.md](tournament-bgl-506.md) (header: independently audited,
PASS). The verifier passes and its mutation mode detects the two named
mutations. The note and commit message contain no Lean-compile claim and no M2
closure claim. Minor provenance/packaging caveats are recorded below; none
invalidate the scoped arithmetic claim.

## 1. Checks performed

- Confirmed commit metadata/content:
  `git show --name-only a6a4a5fe9` lists only the note and verifier; no `.lean`
  file added. Author/committer `Otto Jung <otto.jung@vauplace.com>`; trailer
  `Co-authored-by: Iceman Free (OpenCode) <noreply@opencode.ai>`.
- Confirmed target worktree state: branch tip is `a6a4a5fe9`; no
  `FormalProofs/LemmaMNeedBound506.lean` present.
- Confirmed superseded context: `ace0ec731` (different branch) added
  `FormalProofs/LemmaMNeedBound506.lean` plus note/verifier and stated the Lean
  file was not compiled because mathlib oleans were unavailable. The audited
  commit is a replacement packet that does not add that Lean file.
- Source cross-check: `tournament-bgl-506.md` Lemma M defines
  `need = 2h + h ceil(log2 h) + 1` and uses `0 <= Delta < 4^h h! < 2^need`
  via `h! <= h^h <= 2^(h ceil(log2 h))` and `4^h = 2^(2*h)`. This matches the
  note's formula and proof sketch.
- Math spot-check: `ceil_log2(h) = (h-1).bit_length()` is equivalent to
  `Nat.log 2 (h-1) + 1` for `h >= 2`; boundary values h=2,3,4,5 match.
- Lean-candidate sanity: recorded as an uncompiled code block only (not a file,
  not claimed compiled). Minor: the block uses `ring_nf`/`omega`/named lemmas
  without showing Mathlib tactic imports or pinned-name confirmation; this is a
  packaging risk for a future compile attempt, not a present false claim.
- No-closure/no-Lean check: note states "no M2 closure claim", "No `.lean` file
  added", "Lean compile: **not possible in this environment**", and
  "Lean candidate, not compiled".
- Ran verifiers (see Evidence).

## 2. Claim audit

| Claim | Result | Notes |
| --- | --- | --- |
| Commit adds only note + verifier, no `.lean` | PASS | `git show --name-only` confirms exactly 2 files. |
| Arithmetic fact matches Lemma M source | PASS | `need` formula and inequality chain match `tournament-bgl-506.md` Lemma M. |
| Ceil-log2 convention | PASS | `(h-1).bit_length()` = `Nat.log 2 (h-1)+1` for `h>=2`; verifier checks the characterization. |
| No Lean compile claim | PASS | Explicitly marked uncompiled/unavailable; no .lean file added. |
| No M2 closure claim | PASS | Repeated in status/body/evidence/epistemic-status. |
| Verifier checks main inequality | PASS | Exact integer check for h=2..20000; symbolic/log2 bound for larger spot values. |
| Mutation detection | PASS | Missing `2*h` and floor-log mutation both detected (exit 1). |
| Supersedes failed Lean-ready packet | PASS (scoped) | ace0ec731 added uncompiled Lean file; this packet adds no Lean file. Wording "replace" is accurate as packet supersession; old files are not on this branch. |

## 3. Minor caveats (non-blocking)

- **C1 (provenance pointer):** the note cites audit note
  `docs/research/506-lemma-m-need-bound-lean-ready-506-audit.md` (commit
  `8c0e335bf`) "in the audit worktree". That file is not present in this audit
  worktree; the pointer may be valid in another audit worktree. It does not
  affect the arithmetic claim.
- **C2 (uncompiled candidate hygiene):** the Lean candidate code block may need
  tactic imports / pinned lemma-name adjustments before compilation. This is
  explicitly out of scope because the candidate is not compiled and no .lean
  file is added.
- **C3 (mutation exit wording):** verifier prints `MUTATION FAIL` and exits 1
  when mutations are detected. Functionally correct for repo convention; wording
  could be read as confusing, but behavior is unambiguous.

## 4. Evidence

- `cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemma_m_lean_fix_506 && python3 -I docs/research/verify_506_lemma_m_need_bound_fix.py` -> `OK`.
- `cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemma_m_lean_fix_506 && python3 -I docs/research/verify_506_lemma_m_need_bound_fix.py --mutate` -> exit 1 with
  `MUTATION FAIL: missing 2*h breaks at h=2 ...` and
  `MUTATION FAIL: floor-log step breaks at h=3 ...` (detected).
- `python3 scripts/check-research-docs.py` (this worktree) -> `research documentation integrity checks passed`.
- `git show --name-only a6a4a5fe9` -> only the note and verifier.
