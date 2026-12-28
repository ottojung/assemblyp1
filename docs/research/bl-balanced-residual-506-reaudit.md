# Re-audit: `B = L` balanced residual boundary note (repairs R-BLBRA-1..4)

**Audit verdict: PASS.**

**Status.** Independent re-audit note (research note, not Lean-checked). Session 52, 2026-12-28. Audited target: `origin/packet-506-bl-balanced-residual-s51-s52repair` @ `50be34ab910bafeb02b45978e2e7325a4e4ae135` (repair commit on top of original `5da6e14d`), files `docs/research/bl-balanced-residual-506.md` and `docs/research/verify_506_bl_balanced_residual.py`. Prior audit: `docs/research/bl-balanced-residual-506-audit.md` on `origin/research/506-s51-audit-bl-balanced-residual-20261228` @ `cab7fffa` (PASS with repairs R-BLBRA-1..R-BLBRA-4). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20`, `B = L`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`). No other noise rates. No milestone-2 closure claim.

## 1. R-BLBRA-1..4 application check

- **R-BLBRA-1 (applied).** E4 is now qualified: "For any non-rotation pair (so $e_(1)>=1$; balanced or not), $e_(2) >= d2_{log}(L)$ implies $\beta <= f^{e_(1)} + (L-1)f^{e_(2)} <= f + 0.115 < 0.40$..." and explicitly notes the rotation case $e_(1)=0 => 1+0.115$. §3 C-e2 is likewise qualified: "sufficient for a non-rotation pair, so $e_(1)>=1$...". The verifier guards the contrapositive implication with `not is_rot` and checks the strong upper bound only when `e[0] >= 1` in the synthetic [C] section. This matches the requested repair.
- **R-BLBRA-2 (applied).** E5 names orbitnext Lemma 3's hypothesis: "under its hypothesis $u_2 < L$, $u_2 := e_1+2D$" and states the trigger is unavailable here regardless of $u_2$ (Q inequality false), keeping the conclusion safe while making citation fidelity explicit. This matches [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md) Lemma 3 (`u_2 := e1 + 2D`, hypothesis `u_2 < L`).
- **R-BLBRA-3 (applied).** E7 now reports the actual check regime: $L=4$ exhaustive over all balanced-word pairs (24 words, all pairs); $L=8$ exhaustive over all 2520 balanced words against 40 representatives plus 5000 random balanced pairs; $L=12$ and $L=20$ sampled random balanced pairs (4000 and 2000 respectively). This matches the verifier code exactly.
- **R-BLBRA-4 (applied).** A balanced non-SEP* non-rotation witness now appends `B FOUND ...` to `FAILS` and prints a `WITNESS:` line; the final FAILS handler exits 1 with `FOUND-WITNESS` when such an entry is present. Therefore a real witness cannot pass as `OK`. The previous dead `found` filter is replaced by an effective failure path.

## 2. Math / certificate / scope re-check

- The balanced-case definition ($S,g \in P_L$ non-rotations, $n_a(S)=n_a(g)=L/4$, $4|L$), $Q=L^2/4$, and $\sum_\rho e_\rho = L^2-Q = 3L^2/4$ remain consistent with [bl-logclose-profile-506.md](bl-logclose-profile-506.md). The distinction from bal-meter pair-balance $\delta_q = p f_q - n_q h = 0$ ([bal-meter-506.md](bal-meter-506.md), [balanced-highp-period2-506.md](balanced-highp-period2-506.md)) remains explicit.
- E1-E3/E6 imported boundary remains consistent with the cited [bl-contest-residual-506.md](bl-contest-residual-506.md), [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md), [bl-logclose-profile-506.md](bl-logclose-profile-506.md), [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md), [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md), and [near-twin-narrow-506.md](near-twin-narrow-506.md) Cor. 1.
- E5 arithmetic is correct: $Q=L^2/4 < 3L - 4\tau_*(L)+4$ is false for $L=4$ ($4 < -4$), $L=8$ ($16 < 4$), $L=12$ ($36 < 12$ under $\tau_*(12)=7$), and for larger $L$ the quadratic dominates the $O(\log L)$ term; verifier [A] covers $L>=8$ in `range(4,401,4)`.
- BAL-BL-SEP / C-beta / C-e2 / C-SEP* remain sufficient certificates only, correctly scoped to non-rotation balanced pairs; no closure claim is made.
- No new scope drift: exactly $\epsilon=1/20$, $B=L$, unknown $h>=L>=2$, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$. No other noise rates, no general lower bound, no Family-I / B=L residual / milestone-2 closure.

## 3. Verifier / docs-check evidence

- `python3 -I docs/research/verify_506_bl_balanced_residual.py` on target branch: `OK: 789753 checks` (exit 0).
- `python3 -I docs/research/verify_506_bl_balanced_residual.py --mutate`: `MUTATION FAIL` after `C C-e2 implies beta<=0.40` failures (exit 1). Mutation is non-vacuous for the C-e2 implication path.
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

## 4. Remaining repairs

None. R-BLBRA-1..R-BLBRA-4 are applied correctly; no new mathematical, scope, or verifier issue found.

## 5. Ledger

**Question.** Were R-BLBRA-1..R-BLBRA-4 applied correctly to the B=L balanced residual boundary packet, and does the repaired packet remain mathematically/scope correct with a non-vacuous verifier?

**Result.** PASS. All four repairs are applied as specified; the repaired note/verifier are consistent with the cited B=L residual sources and the scope lock; verifier and mutation behave as required.

**Epistemic class.** Independent re-audit of a proved-by-composition/elementary-arithmetic + finite-sanity research note; not Lean-checked.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); $\epsilon=1/20$; $B=L>=4$, $4\mid L$; imported audited notes cited by the target.

**Evidence.** Target `origin/packet-506-bl-balanced-residual-s51-s52repair` @ `50be34ab910bafeb02b45978e2e7325a4e4ae135`; prior audit `origin/research/506-s51-audit-bl-balanced-residual-20261228` @ `cab7fffa`; verifier `OK: 789753 checks`; `--mutate` -> `MUTATION FAIL`; `python3 scripts/check-research-docs.py` -> pass.

**Failed approaches.** None (audit).

**Recommended next packet.** Continue with the source note's recommended next packet: attempt certificate C-e2 for balanced equal-composition primitive pairs via orbit Lipschitz + $Q=L^2/4$ polarization, or search for an explicit balanced non-SEP* witness.
