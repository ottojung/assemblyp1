# Audit: `B = L` balanced residual boundary note (#506, exactly `epsilon = 1/20`)

**Audit verdict: PASS with repairs R-BLBRA-1..R-BLBRA-4.**

**Status.** Independent audit note (research note, not Lean-checked). Session 51, 2026-12-28. Audited target: `origin/packet-506-bl-balanced-residual-s51` @ `5da6e14de98e70406f8968255ebe3404873cf44d` (`docs/research/bl-balanced-residual-506.md`, `docs/research/verify_506_bl_balanced_residual.py`), based on `origin/optimal-noisy` at `6c0ab9be` (parent of target). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No milestone-2 closure claim.

## 1. What was audited

The note states the `B=L` balanced equal-composition residual after existing merged/audited notes: assumptions/exclusions/open items and one explicit sufficient certificate (BAL-BL-SEP / C-e2 / C-SEP*). The verifier is stdlib-only and deterministic.

## 2. Checklist

1. **Residual boundary/certificate consistency.** The balanced-case definition (`S,g in P_L` not rotations, `n_a(S)=n_a(g)=L/4`, `4|L`) implies `Q=L^2/4` and `sum_rho e_rho = L^2-Q = 3L^2/4` (profile-sum identity), matching [bl-logclose-profile-506.md](bl-logclose-profile-506.md) (1). The distinction from the bal-meter pair-balance condition `delta_q = p f_q - n_q h = 0` (a single-word run/pair-count object in [bal-meter-506.md](bal-meter-506.md) / [balanced-highp-period2-506.md](balanced-highp-period2-506.md)) is stated explicitly and is correct. The imported E1-E3/E6 boundary matches [bl-contest-residual-506.md](bl-contest-residual-506.md), [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md), [bl-logclose-profile-506.md](bl-logclose-profile-506.md), [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md), [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md), and [near-twin-narrow-506.md](near-twin-narrow-506.md) (same-length never near-twin, Corollary 1). E5 arithmetic is correct: `Q=L^2/4 < 3L - 4*tau_*(L)+4` is false for every checked/relevant `L>=4` (L=4 gives `4 < -4`, L=8 gives `16 < 4`, and for larger `L` the quadratic dominates), so the orbitnext Lemma-3 `m=2` trigger does not apply to balanced pairs in the relevant range.
2. **Proved/excluded/open separation.** The note separates imported/proved exclusions (E1-E6), finite sanity (E7), and open items (O1-O3). The certificate is explicitly labelled sufficient/open, not a closure claim. No milestone-2 / Family-I / general-lower-bound closure claim is made.
3. **Verifier run / non-vacuity.** `python3 -I docs/research/verify_506_bl_balanced_residual.py` (target commit blob, stdlib only) prints `OK: 789753 checks`. Mutation `--mutate` prints `MUTATION FAIL` and exits 1 (it loosens the `d2_log` bound by 1 in the C-e2 implication check, causing the `C-e2 implies beta<=0.40` assertion to fail on synthetic profiles). The mutation is non-vacuous for the certificate-logic path it targets.
4. **Scope.** Exactly `epsilon=1/20`, `B=L`, primitive circular singleton own-length L-spectrum fibre truths of unknown length, n iid uniform-start oriented reads, estimator gets neither h nor B. No other noise rates, no general lower bound, no closure claim.
5. **Docs check.** `python3 scripts/check-research-docs.py` passes on the audit branch.

## 3. Repairs

- **R-BLBRA-1 (small, mathematical precision).** E4 states: "For any pair (balanced or not), $e_(2) >= d2_{log}(L)$ implies $\beta <= f^{e_(1)} + (L-1) f^{e_(2)} < 0.285 + 0.115 = 0.40$." This uses `f^{e_(1)} <= f < 0.285`, which requires `e_(1) >= 1` (non-rotation pair). For a rotation, `e_(1)=0` and the bound becomes `1+0.115`. The certificate C-e2 and the residual context are correctly restricted to non-rotations, and the verifier guards with `e[0] >= 1`; but E4 as written is over-broad. Repair: qualify E4 (and the same implication in §3 "Why this closes...") as "for any non-rotation pair (so $e_(1)>=1$) ...".
- **R-BLBRA-2 (small, citation precision).** E5 invokes orbitnext Lemma 3's small-Q trigger but omits its hypothesis `u_2 < L` (`u_2 = e1+2D`). The conclusion is still safe here because the Q inequality is false regardless of `u_2`; but the citation should name the hypothesis (as orbitnext does) to avoid reading Lemma 3 as unconditional.
- **R-BLBRA-3 (small, evidence reporting).** E7 says "exhaustive checks over balanced equal-composition pairs for small $L \in \{4,8,12\}$...". The verifier is exhaustive all-pairs only for `L=4` (24 balanced words, all pairs). For `L=8` it checks all 2520 balanced words against 40 representatives plus 5000 random balanced pairs; for `L=12` and `L=20` it checks random balanced pairs only. Repair: state L=4 exhaustive, L=8 exhaustive-word/representative-plus-random-pairs, L=12/20 sampled.
- **R-BLBRA-4 (small, verifier robustness).** The verifier prints a `WITNESS` line when a balanced non-SEP* non-rotation pair is found but does not record a failure (`FAILS` is not appended); the final `found` filter looks for prefix `B FOUND` which is never produced. Consequently a real witness would print "WITNESS..." but still end with `OK`. Repair: on a witness, append a `B FOUND ...` failure (or exit nonzero with a clear `WITNESS FAIL` status) so a counterexample cannot pass as OK.

## 4. Non-issues / consistency notes

- The task asked for consistency with `balanced-highp-period2-506`, `balanced-nongeom-spectrum-506`, and `bl-contest-residual-logclose-506`. `balanced-highp-period2-506.md` exists and is consistent (the note correctly distinguishes its run/pair-count balance object). Files named `balanced-nongeom-spectrum-506.md` and `bl-contest-residual-logclose-506.md` are not present in this worktree/repo state; the note instead cites the existing equivalent/related `B=L` residual sources (`bl-contest-residual-506.md`, `bl-logclose-profile-506.md`, `bl-logclose-orbit-506.md`, `bl-logclose-orbitnext-506.md`), which are consistent with the stated boundary.
- The verifier's synthetic profile generator in [C] is allowed to produce `e1=0` cases and correctly handles them (`upper` bound checked; C-e2 implication only asserted when `e1>=1`), which matches R-BLBRA-1.
- No scope drift, no new closure claim, no label upgrade.

## 5. Evidence

- Audited target: `origin/packet-506-bl-balanced-residual-s51` @ `5da6e14de98e70406f8968255ebe3404873cf44d`.
- Verifier (target blob): `python3 -I docs/research/verify_506_bl_balanced_residual.py` -> `OK: 789753 checks`.
- Mutation: `python3 -I docs/research/verify_506_bl_balanced_residual.py --mutate` -> `MUTATION FAIL` (exit 1).
- Docs check: `python3 scripts/check-research-docs.py` -> `OK`.

## 6. Ledger

**Question.** Is the B=L balanced residual boundary/certificate note mathematically correct, scope-locked, and supported by a non-vacuous verifier?

**Result.** PASS with small repairs. The balanced-case definition/Q identity, the exclusion/open split, and the BAL-BL-SEP / C-e2 sufficient-certificate composition are consistent with the cited B=L residual notes. The arithmetic/trigger exclusion for balanced Q is correct. Verifier passes and mutation is caught. Repairs: qualify E4/C-e2 implication by non-rotation `e_(1)>=1` (R-BLBRA-1), cite Lemma 3 `u_2<L` hypothesis (R-BLBRA-2), correct E7 exhaustiveness wording (R-BLBRA-3), and make a witness fail the verifier instead of printing OK (R-BLBRA-4).

**Epistemic class.** Independent audit of a proved-by-composition/elementary-arithmetic + finite-sanity research note; not Lean-checked.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B=L>=4`, `4|L`; imported audited notes cited by the target.

**Evidence.** Target commit `5da6e14de98e70406f8968255ebe3404873cf44d`; verifier `OK: 789753 checks`; `--mutate` -> `MUTATION FAIL`.

**Failed approaches.** None (audit).

**Recommended next packet.** Apply R-BLBRA-1..R-BLBRA-4 to the source note/verifier on a follow-up packet branch (or in integration), then continue with the recommended next packet from the source note: attempt C-e2 for balanced equal-composition primitive pairs via orbit Lipschitz + `Q=L^2/4` polarization, or search for an explicit balanced non-SEP* witness.
