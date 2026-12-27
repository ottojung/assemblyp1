# Audit: `gcd1-neartwin-marginal-obstruction-506` (contestresiduals4, #506)

Status: **independent audit note (PASS with minor repairs).** 2026-12-27. Audits `origin/research/506-s51-contestresiduals4-20261226` at `ffb45b69c570660a864147992d2b1c03fa63ff76` ("Add gcd=1 near-twin marginal obstruction note (#506)"), based on `origin/optimal-noisy`. No theorem/closure claim is added or endorsed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (M2, exactly `epsilon=1/20`).

## Scope

Audited files (only files in the target commit):
- `docs/research/gcd1-neartwin-marginal-obstruction-506.md`
- `docs/research/verify_506_gcd1_neartwin_marginal.py`

Read against: `HANDOVER.md` (absent in this worktree/repo state), `docs/research/joint-input-linear-goal-506.md`, the target note/verifier, and merged contest-residual notes on `origin/optimal-noisy` (notably [near-twin-residual-506.md](near-twin-residual-506.md), [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md), [cross-length-near-twin-506.md](cross-length-near-twin-506.md), [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)).

## Checks performed

1. **Math/proof check (manual).** Proposition (1): `K=lambda I+(1-lambda)Pi`, `Pi D_1=0` (zero sum) gives `q_S^{(1)}-q_g^{(1)}=K D_1=lambda D_1`, hence `TV=(lambda/2)||D_1||_1`. Correct.
2. Proposition (2): `g0=1 => lcm=h h'` and `lcm*D_1(x)=h'c_S^{(1)}(x)-h c_g^{(1)}(x) in Z`, zero-sum, not all zero when `D_1!=0`; a nonzero integer zero-sum vector has L1 >= 2, so `||D_1||_1>=2/lcm` and `TV>=lambda/lcm`. Correct/tight.
3. Proposition (3): data processing to the 1-marginal plus Le Cam `D_B >= TV^2/2` (as used in cross-length Lemma J / Lemma S chain) gives `D_B(q_S,q_g) >= D_B(q_S^{(1)},q_g^{(1)}) >= lambda^2/(2*lcm^2)=98/225`. Algebra `lambda^2/2=(14/15)^2/2=196/450=98/225` confirmed. Correct.
4. Proposition (4): combining (3) with near-twin `D_B < kappa L/B^3` yields `||D_1||_1 < (2/lambda)sqrt(2*kappa*L/B^3)` and `lcm > lambda*B^{3/2}/sqrt(2*kappa*L)`. Equivalent algebra confirmed; coefficients `(2/lambda)=15/7`, `2*kappa=6.326e-9`, `~11735*B^{3/2}/sqrt(L)` match the note's `~11734`. Correct.
5. Proposition (5): `Gamma=D_B*lcm^2>=98/225=0.43555...` is far below `G0=0.0111*C=3.33e12` (`C=3e14`); labelled as an obstruction/floor, not closure. Correct.
6. Hypothesis use: `g0=1` plus Lemma K gives `k(S,g)<=1`, and `p_S!=p_g` (Lemma D / differing laws for a non-rotation near-twin in `C_B`) gives `k>=1`, hence `k=1`, `D_1!=0`. Correct; Lemma D citation is implicit but the imported setting supports it.
7. Scope/epistemic: status says "small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim". "What this does not claim" rules out gcd=1 residual emptiness, (R3) closure, general lower bound, milestone 2 completion, Lean check. No new closure/theorem-overclaim found.
8. Constants/setting match merged notes: `epsilon=1/20`, `lambda=14/15`, `kappa=3.163e-9`, `D_B=-ln BC`, residual class (R1)-(R3), Theorem R `g0 < sqrt(L/5.5e8)` => `g0=1` for `L<2.2e9`. Consistent.
9. **Verifier run (target-branch files extracted read-only):** `python3 -I /tmp/opencode/verify_506_gcd1_neartwin_marginal.py` -> `OK: 5160 checks` (exit 0).
10. **Mutation:** `python3 -I /tmp/opencode/verify_506_gcd1_neartwin_marginal.py --mutate` -> `MUTATION FAIL / FAILURES: 500 ... checks=5660` (exit 1), as advertised.
11. **Merge cleanliness:** `git merge-tree $(git merge-base origin/optimal-noisy origin/research/506-s51-contestresiduals4-20261226) origin/optimal-noisy origin/research/506-s51-contestresiduals4-20261226` shows only the two new files added; no conflict. Branch is one commit ahead of `origin/optimal-noisy`.
12. **Commit/signature:** target commit is GPG-signed (`U`, key `1BEDDF96D7B1BA2B`, Otto Jung) with author/committer Otto Jung and `Co-authored-by: Iceman Free (OpenCode) <noreply@opencode.ai>` trailer.

## Repairs needed (minor, non-blocking)

- **R1 (doc/verifier mismatch):** the note states `[D] a mutation (||D_1||_1 >= 1/lcm instead of 2/lcm, or dropped lambda) is detected`, but the verifier's actual mutation asserts `l1(D1) == Fr(2,lcm)` (a wrong strengthening) inside section [A]; there is no dropped-lambda / `1/lcm`-floor mutation. The mutation does fail as run, but the description should be made to match the code (or the code extended to cover the described cases).
- **R2 (small wording precision):** the note says "sampled near-twin-candidate parameter points" in [C]; the code checks algebraic/scale formulas and hypothetical parameter points, not actual near-twin pairs satisfying `D_B < kappa L/B^3`. Reword to "sampled parameter points / algebraic consistency checks".
- **R3 (citation nicety):** the proof uses `p_S != p_g` (Lemma D for distinct non-rotation members/near-twins) without naming Lemma D; adding the citation would make the imported-lemma chain explicit.

## Verdict

**PASS with minor repairs (R1-R3).** The obstruction is precise and mathematically sound, proved/conjectured/open boundaries are clear, no new theorem/closure/milestone-2 claim is made, scope lock is intact, the finite verifier passes and its mutation fails, and the branch is merge-clean on top of `origin/optimal-noisy`.
