# Audit: `bl-logclose-profile-506` / `verify_506_bl_logclose_profile.py` (ccffb21a)

**Audit result:** PASS with repairs (R1-R2).

**Target:** `origin/research/506-s51-contestresiduals5-20261226` at
`ccffb21a1fc95ec265d9c850d663099e3ac88191` ("Add B=L log-close profile
obstruction note/verifier (#506)").
**Audit branch:** `research/506-s51-contestresiduals5audit-20261226`, based on
`origin/optimal-noisy` (`329c25f7`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2, exactly `epsilon=1/20`, `B=L` Family I).

## Checks performed

- Read HANDOVER.md (not present at target or in worktree), scope-lock note,
  target note/verifier, and merged context notes on `origin/optimal-noisy`:
  [bl-contest-residual-506.md](bl-contest-residual-506.md),
  [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md),
  [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md).
- Commit/signature: `git verify-commit ccffb21a` reports a good Otto Jung
  EdDSA signature (`08AF2726387BD4A4C87DF1821BEDDF96D7B1BA2B`); author/committer
  Otto Jung; co-author trailer
  `Iceman Free (OpenCode) <noreply@opencode.ai>`.
- Merge-clean vs current `origin/optimal-noisy`: `git merge-base --is-ancestor
  origin/optimal-noisy ccffb21a` is false (target is based on older
  `origin/optimal-noisy` ancestor `bea80ec2`, merge 622; current is
  `329c25f7`, merge 625), but `git merge-tree $(git merge-base
  origin/optimal-noisy ccffb21a) origin/optimal-noisy ccffb21a` shows no
  conflicts and `git diff --name-only origin/optimal-noisy...ccffb21a` is only
  the two new files. Merge-clean.
- Verifier (extracted from ccffb21a, run with `python3 -I`):
  `python3 -I docs/research/verify_506_bl_logclose_profile.py` ->
  `OK: 2089628 checks`.
- Mutation: `python3 -I docs/research/verify_506_bl_logclose_profile.py --mutate`
  -> `MUTATION FAIL` (first failures `B e2 L=2 ...`), exit 1.
- `python3 scripts/check-research-docs.py` passes on the target commit
  (checked in a detached temp worktree at ccffb21a) and passes on this audit
  branch after adding this note.

## Claim audit

- Status/epistemic labels are clear: "small exact research note (obstruction
  statement); not Lean-checked; no milestone 2 closure claim." Ledger says
  "proved in this note by elementary counting/triangle inequality and the
  imported Lemma S proof; not Lean-checked." No closure/lower-bound claim.
- Scope lock is intact (`epsilon=1/20`, `B=L`, Family I, no other rates).
- Imported definitions match the cited notes: `f=(sqrt(57)+1)/30`,
  `ln(1/f)>=1.255`, `beta=sum f^{e_rho}`, `d_log`, `d2_log`, `tau_*`, and the
  Lemma S threshold logic are consistent with
  [bl-contest-residual-506.md](bl-contest-residual-506.md) and
  [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md).
- Proposition (1) profile-sum identity: correct. Expanding
  `e_rho=sum_j 1[g_{j+rho}!=S_j]`, swapping sums, and using
  `sum_rho 1[g_{j+rho}=a]=n_a(g)` gives
  `sum_rho e_rho = L^2 - sum_a n_a(S)n_a(g)`.
- Proposition (2): correct. `beta>0.40` and `beta <= L f^{e_(1)}}` give
  `e_(1) < ln(L/0.40)/ln(1/f) <= ln(L/0.40)/1.255`.
- Proposition (3): correct. With `rho1` attaining `e_(1)>=1`,
  `f^{e_(1)}<=f<0.285`, so `sum_{rho!=rho1} f^{e_rho}>0.115` and
  `f^{e_(2)} > 0.115/(L-1)`, hence `e_(2) < d2_log(L)`. Triangle inequality
  gives `D_g(rho2-rho1) <= e_(1)+e_(2) < d_log(L)+d2_log(L) <= tau_*(L)`.
  The symmetric-profile argument for `S` is valid because
  `e'_rho = mm(rot_rho S,g) = e_{-rho}` is the same multiset.
- Proposition (4): correct. The pointwise bounds `f^{e_rho}>=f^D` for
  `e_rho<=D` and `f^{e_rho}<=f^{D+1}` for `e_rho>=D+1` yield
  `m(D) <= beta/f^D` and `beta <= m(D) + (L-m(D)) f^{D+1}`; rearrangement is
  valid since `1-f^{D+1}>0`.
- Proposition (5): correct algebraic consequence of (1)-(3).
- The "same near-period shift for S and g" is in fact true (stronger than the
  proposition states): with `s=rho2-rho1`, `D_g(s)<=e_(1)+e_(2)` and
  `D_S(-s)<=e_(1)+e_(2)` by the symmetric profile, while `D_S(-s)=D_S(s)`.
  The proposition's "(The two shifts may differ.)" is overly cautious but not
  false; the ledger's common-shift formula is consistent with the stronger
  fact.

## Repairs

**R1 (small mathematical/prose error, section 3 and [E] description).**
Section 3 claims: "if a pair has no two alignments within `d2_log(L)`, then
`m(d2_log(L)-1) <= 1` and (4) gives
`beta <= 1 + (L-1) f^{ceil(d2_log(L))} <= 0.40` in the intended range (the
Lemma S threshold)". The algebraic bound from (4) is only
`beta <= 1 + (L-1)*f^{D+1} <= 1 + (L-1)*0.115/(L-1) = 1.115` (for
`D=floor(d2_log(L))`), not `<= 0.40`. The correct <=0.40 contrapositive is the
direct Lemma-S/(3) argument: if `e_(2) >= d2_log(L)` then
`beta <= f^{e_(1)} + (L-1) f^{e_(2)} < f + (L-1)*0.115/(L-1) < 0.285 + 0.115 = 0.40`.
The note should not route this through (4)'s coarse upper bound. The note's
section 4 [E] text also says "beta <= 1 + (L-1)*f^{ceil(d2_log(L))}`" (weak,
but not wrong) while omitting the actual <=0.40 conclusion and using an
ambiguous `d2_log(L)-1` count threshold.

**R2 (verifier/docstring mismatch, minor).** The verifier docstring states
"[E] Contrapositive sanity: m(d2_log(L)-1) <= 1 implies beta <= 0.40 (via
bound 4)". The code instead checks `f^{D+1} < 0.115/(L-1)` and
`1 + (L-1)*f^{D+1} < 1.116` (a tautological algebraic identity from the
definition of `D=floor(d2_log(L))`), not the stated beta<=0.40 consequence and
not a sampled-pair contrapositive. The docstring/comment should match the
actual check, or the check should be strengthened to the direct beta<=0.40
contrapositive on sampled pairs/profiles.

## Non-blocking notes

- The note's "non-SEP* when `beta(g,S) > 0.40` ... equivalently no certified
  `beta^ <= 0.405`" is slightly loose (the 0.40-0.41/certification gap), but
  the mathematical hypothesis used throughout is the clean condition
  `beta(g,S) > 0.40`.
- The proposition could optionally note the common-shift corollary
  `D_S(s)=D_S(-s)` explicitly, since the ledger states the common shift.

## Verdict

PASS with repairs R1-R2. The core obstruction proposition is mathematically
correct, scope lock is intact, claims are mostly well distinguished, and the
verifier passes (`OK: 2089628 checks`) with a working mutation check. R1 is a
prose/arithmetic error in the quantitative-reading contrapositive and should be
repaired before relying on that sentence; it does not affect the main proved
proposition or create a closure claim.
