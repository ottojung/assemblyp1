# Audit: repair of `bl-logclose-profile-506` / `verify_506_bl_logclose_profile.py` (f5ef6428)

**Audit result:** PASS. R1-R2 from `contestresiduals5-506-audit.md` (on `origin/research/506-s51-contestresiduals5audit-20261226`) (a3d45628) are applied correctly; no new repairs required.

**Target:** `origin/research/506-s51-contestresiduals5repair-20261226` at
`f5ef6428d7e52034bbd4c2f1300592db7ebd0f24` ("Repair B=L log-close profile note R1-R2 (#506)"),
repairing `ccffb21a1fc95ec265d9c850d663099e3ac88191`.
**Audit branch:** `research/506-s51-contestresiduals5repairaudit-20261226`, based on
`origin/optimal-noisy` (`5e923b13`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2, exactly `epsilon=1/20`, `B=L` Family I).

## Checks performed

- Read HANDOVER.md (not present in worktree), scope-lock note
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), target note
  `bl-logclose-profile-506.md` and verifier
  `verify_506_bl_logclose_profile.py` (from
  f5ef6428), prior audit `contestresiduals5-506-audit.md` (on `origin/research/506-s51-contestresiduals5audit-20261226`)
  (from `origin/research/506-s51-contestresiduals5audit-20261226`, a3d45628), and
  merged context notes on `origin/optimal-noisy`:
  [bl-contest-residual-506.md](bl-contest-residual-506.md),
  [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md),
  [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md).
- Diff inspected: `git show --unified=20 f5ef6428` touches only
  `docs/research/bl-logclose-profile-506.md` and
  `docs/research/verify_506_bl_logclose_profile.py` (the two R1-R2 edits).
- Commit/signature: `git verify-commit f5ef6428` reports a good Otto Jung
  EdDSA signature (`08AF2726387BD4A4C87DF1821BEDDF96D7B1BA2B`); author/committer
  Otto Jung <otto.jung@vauplace.com>; co-author trailer
  `Iceman Free (OpenCode) <noreply@opencode.ai>`.
- Merge-clean vs current `origin/optimal-noisy`: `git merge-base --is-ancestor
  origin/optimal-noisy f5ef6428` is false (target is based on older
  `origin/optimal-noisy` ancestor `bea80ec2`, merge 622; current is
  `5e923b13`, merge 626), but `git merge-tree $(git merge-base
  origin/optimal-noisy f5ef6428) origin/optimal-noisy f5ef6428` shows no
  conflicts and `git diff --name-only origin/optimal-noisy...f5ef6428` is only
  the two new files. Merge-clean.
- Verifier (run from a detached temp worktree at f5ef6428, `python3 -I`):
  `python3 -I docs/research/verify_506_bl_logclose_profile.py` ->
  `OK: 2147508 checks`.
- Mutation: `python3 -I docs/research/verify_506_bl_logclose_profile.py --mutate`
  -> `MUTATION FAIL` (first failures `E contrapositive beta<=0.40 L=2`,
  `B e2 L=2`), exit 1.
- `python3 scripts/check-research-docs.py` passes on the target commit
  (detached temp worktree at f5ef6428) and passes on this audit branch after
  adding this note.

## R1-R2 repair audit

**R1 (section 3 contrapositive) — applied correctly.** Section 3 now states that
bound (4)'s coarse upper endpoint is weak: at `D = floor(d2_log(L))` it gives
`beta <= m(D) + (L-m(D)) f^{D+1} <= 1 + (L-1) f^{D+1} < 1.115`, not `<= 0.40`.
It then gives the correct direct Lemma-S/(3) contrapositive (using `e_(1) >= 1`
since `S,g` are not rotations): if `e_(2) >= d2_log(L)`, then
`beta <= f^{e_(1)} + (L-1) f^{e_(2)} < f + (L-1)*0.115/(L-1) < 0.285 + 0.115 = 0.40`.
This matches the proof logic in Proposition (3) and Lemma S: `f^{d2_log(L)} = 0.115/(L-1)`
by definition, `e_(1)>=1 => f^{e_(1)} <= f < 0.285`, and the remaining `L-1`
terms are each `<= f^{e_(2)} <= f^{d2_log(L)}`. The incorrect routing through
bound (4) is removed.

**R2 (verifier [E] docstring/check) — applied correctly.** The verifier
docstring now describes [E] as the direct contrapositive sanity (Lemma S/(3)):
if `e_(2) >= d2_log(L)` then `beta <= 0.40`, checked on all sampled
pairs/profiles; plus the algebraic threshold identity
`f^{d2_log(L)} = 0.115/(L-1)`. The code matches: for every sampled pair/profile
it computes the sorted profile and checks
`es[1] >= d2_log(L) => b <= 0.40 + 1e-9` (before the non-SEP* branch, so it
covers all sampled pairs). The algebraic [E] block checks `F < 0.285`, the
identity `|f^{d2_log(L)} - 0.115/(L-1)| < 1e-9`, the direct algebraic endpoint
`F + (L-1)*f^{d2_log(L)} < 0.40 + 1e-9`, and retains the weaker coarse
bound-(4) endpoint as a regression check. The mutation mode lowers `d2_bound`
by 1, which makes both the sampled contrapositive and the B `e_(2)` bound fail
as observed.

## Claim/scope audit

- No new theorem/closure claim added; status remains "small exact research note
  (obstruction statement); not Lean-checked; no milestone 2 closure claim."
- Scope lock intact (`epsilon=1/20`, `B=L`, Family I, no other rates).
- The proved Proposition (1)-(5) is unchanged by the repair; R1 only corrects
  the quantitative-reading prose around its contrapositive use.

## Non-blocking notes

- The note's "The two shifts may differ" (Proposition 3 / ledger) remains
  overly cautious but not false (symmetric profile gives a common shift up to
  sign); carried over from prior audit, non-blocking.
- The "non-SEP* ... equivalently no certified `beta^ <= 0.405`" wording remains
  slightly loose but the mathematical hypothesis used is the clean
  `beta(g,S) > 0.40`; carried over, non-blocking.

## Verdict

PASS. R1-R2 are applied correctly, the verifier passes (`OK: 2147508 checks`)
with a working mutation check (exit 1), check-research-docs passes, and the
target is merge-clean against current `origin/optimal-noisy` (two new files
only). No closure claim and scope lock intact.
