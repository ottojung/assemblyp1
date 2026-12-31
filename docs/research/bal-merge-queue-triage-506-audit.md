# BAL merge queue triage audit (#506 M2)

**Date.** 2026-12-31
**Packet.** Audit/triage only (no merge, no M2 closure claim).
Base: `origin/optimal-noisy` (`6950bc2d8`, verified at audit time).

## Scope lock

[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output). No other noise rates; no general lower bound; no milestone completion claim.

## Method

1. Listed remote branches matching `origin/research/506-s51-*bal*` not ancestors of `origin/optimal-noisy` (181 total).
2. Ignored pre-2026-12-31 queue except where clearly merge-ready/audited; focused on 2026-12-30 undated/recent BAL branches and meter-named BAL branches.
3. For audit-named/review-named recent branches, inspected audit verdicts and compared branch file contents against current `origin/optimal-noisy`.
4. Ran verifiers for 2 promising meter-named PASS-audited candidates (max 2, per packet).
5. No merge performed. No GitHub posting.

## Branch triage (promising / PASS-audited candidates)

| Branch | Tip | Files (vs optimal-noisy) | Verifier result | Audit status | Recommendation |
|---|---|---|---|---|---|
| `origin/research/506-s51-baltwometersaudit-20261225` | `bc0dcfd52` | `docs/research/bal-two-meters-506.md`, `docs/research/verify_506_bal_two_meters.py`, `docs/research/bal-two-meters-506-review.md`, `docs/research/bal-meter-506.md`, `docs/research/two-meter-506.md` | `python3 -I docs/research/verify_506_bal_two_meters.py` -> `OK: 347 checks passed (blocks A B C H L)` (run on branch worktree) | PASS with repairs R-BT-1/R-BT-2 applied (`bal-two-meters-506-review.md` on branch) | **Hold (not merge-ready as unmerged packet).** Content is already on `origin/optimal-noisy` byte-identically (`bal-two-meters-506.md`, verifier, review all identical). Branch is not an ancestor of current optimal-noisy and is based on old `1fe7df28`; no missing content to merge. |
| `origin/research/506-s51-m2balmeter-20261226` (content) / `origin/research/506-s51-m2balmeteraudit-20261226` (audit note) | `4fd9fca95` / `86443951e` | content: `docs/research/bal-pair-balance-obstruction-506.md`, `docs/research/verify_506_bal_pair_balance_obstruction.py`; audit-only branch adds `docs/research/m2balmeter-506-audit.md` | `python3 -I docs/research/verify_506_bal_pair_balance_obstruction.py` -> `OK: 82 checks passed (5 blocks: A B C D E)` (run on content branch worktree) | PASS, no repairs needed (`m2balmeter-506-audit.md` on audit branch) | **Hold (not merge-ready as unmerged packet).** Content is already on `origin/optimal-noisy` byte-identically. Audit-note-only branch (`m2balmeteraudit-20261226`) is not based on current optimal-noisy and would add only an audit note; not a missing merge-ready research packet. |
| `origin/research/506-s51-baltwometersmergeaudit-20261226` | `c84265035` | `docs/research/bal-two-meters-506-merge-audit.md` only | No own verifier (merge-audit note only); underlying bal-two-meters verifier passes on optimal-noisy/content branch (see row 1). | PASS merge-readiness audit at time of old base `96b0e97d` | **Hold.** Audit note is not on optimal-noisy, but branch is old-base merge-audit only; underlying content already on optimal-noisy. Not a current merge-ready content packet. |
| `origin/research/506-s51-baltwometersintegrateaudit-20261226` | `e11956e87` | `docs/research/bal-two-meters-506-integrate-audit.md` only | No own verifier (integration-audit note only). | PASS (integration-prep audit) | **Hold.** Audit-note-only, old base (`96b0e97d`), underlying content already on optimal-noisy. |
| `origin/research/506-s51-bl-balanced-band-endpattern-audit-20261230` | `71f3c9c9b` | `docs/research/bl-balanced-band-endpattern-506-audit.md`, `docs/research/bl-balanced-band-endpattern-506.md`, `docs/research/verify_506_bl_balanced_band_endpattern.py` | Not rerun in this packet (max 2 verifier runs used on meter-named candidates); audit note claims verifier rerun PASS. | PASS with repairs R-1..R-3 | **Hold.** Content note+verifier already on optimal-noisy; only audit note missing on optimal-noisy. Not a missing merge-ready content packet. |
| `origin/research/506-s51-bl-balanced-logclose-contest-residual-audit-20261230` | `eb2461ec8` | audit files (`*-audit.md`, audit verifier) | Not rerun (max 2). | PASS with repairs R-1..R-3 | **Hold.** Files already present on optimal-noisy (byte-existence check). Not missing content. |
| `origin/research/506-s51-bl-balanced-mapv3-status-audit-20261230` | `f2eda82fd` | audit+note+verifier | Not rerun (max 2). | PASS with repairs R-MAPV3-1..3 applied | **Hold.** Files already present on optimal-noisy. |
| `origin/research/506-s51-bl-balanced-neartwin-contest-residual-audit-20261230` | `a45652f42` | audit+note+verifier+audit verifier | Not rerun (max 2). | PASS with repairs R-BLNTA-1..4 | **Hold.** Files already present on optimal-noisy. |
| `origin/research/506-s51-bl-balanced-spread-nearperiodic-alllag-audit-20261230` | `7f9dcd8ae` | audit+note+verifier+audit verifier | Not rerun (max 2). | PASS with minor repairs R-ALLLAG-1..2 | **Hold.** Files already present on optimal-noisy. |
| `origin/research/506-s51-reaudit-bl-balanced-fullprofile-polar` | `1d4aff066` | reaudit+note+verifier | Not rerun (max 2). | PASS R-BBFP-1..5 (minor R-BBFP-6 non-blocking) | **Hold.** Files already present on optimal-noisy. Not meter-named; not a missing merge-ready content packet. |

## Verifier runs (this packet)

Commands run in throwaway worktrees detached at the named branch tips (under `/tmp/opencode/baltriage/`, removed after run):

- `origin/research/506-s51-baltwometersaudit-20261225` (`bc0dcfd52`): `python3 -I docs/research/verify_506_bal_two_meters.py` -> `OK: 347 checks passed (blocks A B C H L)` (exit 0).
- `origin/research/506-s51-m2balmeter-20261226` (`4fd9fca95`): `python3 -I docs/research/verify_506_bal_pair_balance_obstruction.py` -> `OK: 82 checks passed (5 blocks: A B C D E)` (exit 0).

## Conclusion

No unmerged BAL research branch was found that is a PASS-audited, merge-ready packet whose content is not yet on `origin/optimal-noisy`. The two meter-named PASS-audited candidates checked in depth have byte-identical content already on optimal-noisy; remaining recent PASS-audited BAL branches are either audit-note-only or have their files already present on optimal-noisy. No merge performed. No M2 closure claim.

## Ledger

**Question.** Are there unmerged `research/506-s51-*bal*` BAL-meter-followup (or BAL) branches that are PASS-audited, merge-ready packets not yet on `origin/optimal-noisy` (M2, epsilon=1/20 only)?
**Result.** None found. Two meter-named PASS-audited candidates were verifier-checked; their content is already on optimal-noisy byte-identically. Recent 2026-12-30 PASS-audited BAL branches also have content/audit files already present on optimal-noisy (or are audit-note-only old-base branches).
**Epistemic class.** Operational triage/audit (git ancestry/file presence checks + two verifier runs). No mathematical closure claim.
**Assumptions.** Scope lock in `docs/research/joint-input-linear-goal-506.md`; "merge-ready packet not yet on optimal-noisy" interpreted as content-bearing PASS-audited packet whose relevant files are missing from current optimal-noisy.
**Evidence.** `git branch -r --list`, `git merge-base --is-ancestor`, `git diff --name-only`, file presence/byte comparison against optimal-noisy, audit-note verdict inspection, verifier command outputs recorded above.
**Failed approaches.** None (triage only).
**Recommended next packet.** If desired, a separate hygiene packet may decide whether to integrate orphan audit-note-only branches (`m2balmeteraudit-20261226`, `baltwometersmergeaudit-20261226`, `band-endpattern-audit-20261230` missing audit note) after rebasing on current optimal-noisy; this is bookkeeping, not M2 progress.
**Branch and commit.** `research/506-s51-bal-mergequeue-triage-audit-20261231` (this packet), based on `origin/optimal-noisy` (`6950bc2d8`).
