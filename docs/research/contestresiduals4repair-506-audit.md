# Audit: `contestresiduals4repair` (gcd=1 near-twin marginal obstruction, #506)

Status: **independent audit note (PASS).** 2026-12-27. Audits `origin/research/506-s51-contestresiduals4repair-20261226` at `5b7bc78b714a2e20d218f16d9a11af2d4f8258db` ("Repair contestresiduals4 audit R1-R3 (#506)"), which repairs `ffb45b69c570660a864147992d2b1c03fa63ff76` ("Add gcd=1 near-twin marginal obstruction note (#506)"). Prior audit: `contestresiduals4-506-audit.md` on `origin/research/506-s51-contestresiduals4audit-20261226` (`ed6b5e66b3527bf548d908761d72c4bee00fc515`, PASS with minor repairs R1-R3). No theorem/closure claim is added or endorsed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (M2, exactly `epsilon=1/20`).

## Scope

Audited branch commits (over `origin/optimal-noisy`, merge-base `b92adf71`):
- `ffb45b69` adds `docs/research/gcd1-neartwin-marginal-obstruction-506.md` and `docs/research/verify_506_gcd1_neartwin_marginal.py`.
- `5b7bc78b` modifies only `docs/research/gcd1-neartwin-marginal-obstruction-506.md` (R1-R3 repair).

Read against: `HANDOVER.md` (absent in this worktree/repo state), `docs/research/joint-input-linear-goal-506.md`, the target-branch note/verifier (extracted read-only from the target branch), and the prior audit note on `origin/research/506-s51-contestresiduals4audit-20261226`.

## R1-R3 repair check

- **R1 (doc/verifier mismatch) — resolved.** Prior audit flagged that the note described a mutation "(`||D_1||_1 >= 1/lcm` instead of `2/lcm`, or dropped lambda) is detected" while the verifier actually asserts `l1(D1) == Fr(2,lcm)` (a wrong strengthening) inside section [A]. The repair changes the note to: "a mutation (wrongly strengthening the integer floor to `||D_1||_1 == 2/lcm` for every nonzero integer zero-sum difference) is detected." This matches the code exactly (`check(l1(D1) == Fr(2, lcm), "A mutation: wrongly force exact minimal L1")` under `--mutate` in the [A] integer-difference loop). The actual mutation run fails as expected.
- **R2 (wording precision) — resolved.** Prior audit flagged "[C] sampled near-twin-candidate parameter points" as overstating what the code checks. The repair rewords [C] to "algebraic consistency checks on sampled parameter points (hypothetical `(B,L,h,h')` values; not actual near-twin pairs)". This matches the code: [C] checks formula equivalence/bound scales on hypothetical `(B,L,h,h')` values and does not construct actual near-twin pairs satisfying `D_B < kappa L/B^3`.
- **R3 (citation nicety) — resolved.** Prior audit asked for an explicit citation for the `p_S != p_g` step. The repair adds "(distinct near-twins in the residual class have different read laws, Lemma D of [near-twin-narrow-506.md](near-twin-narrow-506.md) / the imported near-twin setup)". Lemma D of `near-twin-narrow-506.md` ("members have distinct window laws") indeed proves `p_S != p_g` for non-rotation members of `C_506(L)`, which is the needed fact.

## Independent checks

1. **Diff scope.** Repair commit touches only `docs/research/gcd1-neartwin-marginal-obstruction-506.md` (+2/-2 lines); no verifier/code change, no other files.
2. **Math/proof spot-check (manual).** Proposition (1): `K=lambda I+(1-lambda)Pi`, `Pi D_1=0` gives `q_S^{(1)}-q_g^{(1)}=lambda D_1`, `TV=(lambda/2)||D_1||_1`. Correct. (2): `g0=1 => lcm=h h'`, `lcm*D_1(x)=h'c_S^{(1)}(x)-h c_g^{(1)}(x) in Z`, zero-sum, not all zero when `D_1!=0`; nonzero integer zero-sum vector has L1 >= 2, so `||D_1||_1>=2/lcm`. Correct. (3): data processing + Le Cam `D_B >= TV^2/2` gives `D_B(q_S,q_g) >= D_B(q_S^{(1)},q_g^{(1)}) >= lambda^2/(2*lcm^2)=98/225/lcm^2`; `lambda^2/2=(14/15)^2/2=196/450=98/225`. Correct. (4): combine (3) with near-twin `D_B < kappa L/B^3` to get `||D_1||_1 < (2/lambda)sqrt(2*kappa*L/B^3)` and `lcm > lambda*B^{3/2}/sqrt(2*kappa*L)`; coefficients `(2/lambda)=15/7`, `2*kappa=6.326e-9`, `~11734*B^{3/2}/sqrt(L)` match. Correct. (5): `Gamma=D_B*lcm^2>=98/225` is far below `G0=3.33e12`; labelled obstruction/floor, not closure. Correct.
3. **Hypothesis use.** `g0=1` plus Lemma K gives `k(S,g)<=1`; `p_S!=p_g` (Lemma D / imported setup) gives `k>=1`; hence `k=1`, `D_1!=0`. Correct.
4. **Verifier (target-branch file, extracted read-only).** `python3 -I /tmp/opencode/verify_506_gcd1_neartwin_marginal_repair.py` -> `OK: 5160 checks` (exit 0).
5. **Mutation.** `python3 -I /tmp/opencode/verify_506_gcd1_neartwin_marginal_repair.py --mutate` -> `MUTATION FAIL / FAILURES: 500 ... checks=5660` (exit 1), as advertised.
6. **Scope/epistemic.** Status line remains "small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim." Section 5 rules out gcd=1 residual emptiness, (R3) closure, general lower bound, milestone 2 completion, Lean check. No new closure/theorem-overclaim found.
7. **Scope lock.** `epsilon=1/20`, `lambda=14/15`, `kappa=3.163e-9`, residual class (R1)-(R3), Theorem R threshold `L<2.2e9` match the M2 scope lock and merged notes. No other noise rates, no fixed-L extension, no general-lower-bound claim.
8. **Merge cleanliness.** `git merge-tree $(git merge-base origin/optimal-noisy origin/research/506-s51-contestresiduals4repair-20261226) origin/optimal-noisy origin/research/506-s51-contestresiduals4repair-20261226` shows only the two target files added (note + verifier); no conflict with `origin/optimal-noisy`.
9. **Commit/signature.** Target repair commit `5b7bc78b` is GPG-signed (`gpg: Good signature from "Otto Jung (C4C6F4F2AD4DCDF5AD6A68D11BEDDF96D7B1BA2B) <otto.jung@vauplace.com>"`, trust ultimate), author/committer Otto Jung, trailer `Co-authored-by: Iceman Free (OpenCode) <noreply@opencode.ai>`. Original `ffb45b69` is also GPG-signed by the same key with the same author/committer and co-author trailer.

## Non-blocking observations

- **N1 (label nit, non-blocking).** The note's bullet labels the mutation as "[D]" while the actual mutated assertion is inside code section [A] (code section [D] is a no-op placeholder). The mutation description is now correct (R1 fixed); only the section-label cross-reference is slightly informal.
- **N2 (terminology nit, non-blocking).** R3's parenthetical says "different read laws, Lemma D..." while Lemma D states distinct window laws (`p_S != p_g`). The cited lemma and the mathematical fact used (`p_S != p_g`) are correct; "window laws" would be the tighter term.

## Verdict

**PASS.** R1-R3 from the prior audit are applied correctly. The obstruction is mathematically sound and scoped as an obstruction (not closure). The finite verifier passes (`OK: 5160 checks`) and the mutation fails as advertised. No new theorem/closure/milestone-2 claim is made, scope lock is intact, the branch is merge-clean on top of `origin/optimal-noisy`, and the target commits are signed with the expected Otto Jung key and co-author trailer.

## Ledger

- **Question:** Are the R1-R3 repairs to `contestresiduals4` (`gcd1-neartwin-marginal-obstruction-506`, #506) correctly applied, and does the repaired branch pass independent audit?
- **Result:** PASS. R1-R3 resolved (mutation description matches verifier; [C] wording now states hypothetical parameter-point algebraic checks; Lemma D citation added for `p_S != p_g`). Verifier `OK: 5160 checks`; `--mutate` fails (`MUTATION FAIL / FAILURES: 500`, `checks=5660`). Merge-clean vs `origin/optimal-noisy`. No theorem/closure/milestone-2 claim.
- **Epistemic class:** independent audit record (source inspection + target-branch verifier/mutation run + merge/signature check). The audited note itself remains a proved-in-note obstruction, not Lean-checked.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; target branch is `origin/research/506-s51-contestresiduals4repair-20261226` at `5b7bc78b`; prior audit is `origin/research/506-s51-contestresiduals4audit-20261226` at `ed6b5e66`; `HANDOVER.md` absent in this worktree.
- **Evidence:** `git diff 5b7bc78b^..5b7bc78b`; `git merge-tree` against `origin/optimal-noisy`; `python3 -I /tmp/opencode/verify_506_gcd1_neartwin_marginal_repair.py` (`OK: 5160 checks`, exit 0); `--mutate` (`MUTATION FAIL / FAILURES: 500`, exit 1); `git verify-commit 5b7bc78b` / `ffb45b69` (good Otto Jung GPG signature).
- **Failed approaches:** none (audit/verification packet).
- **Recommended next packet:** integrate the repaired branch into `origin/optimal-noisy` after normal orchestrator review; then continue the actual M2 residual work (composition-vs-spread incompatibility for `gcd=1`, per the audited note's next-packet suggestion) rather than more audit-only churn.
- **Branch:** `research/506-s51-contestresiduals4repairaudit-20261226`
- **Commit:** (this commit)
