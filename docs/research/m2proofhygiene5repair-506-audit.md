# Audit: 506 M2 proof-hygiene K_M Lemma M repair (R1-R5)

**Date:** 2026-12-27  
**Audit target:** `origin/research/506-s51-m2proofhygiene5repair-20261226` at `9dd2f4466511ce7a3ec2d8c524eaff2f61e72f77` ("Repair #506 M2 K_M hygiene verifier and asymptotic bounds"), repairing `f3a2f415e73bec7f935015fe93309f04ca50f874` per prior audit `docs/research/m2proofhygiene5-506-audit.md` (on `origin/research/506-s51-m2proofhygiene5audit-20261226`, `61d79b56`, PASS with repairs R1-R5).  
**Context read:** `HANDOVER.md` (absent in this worktree), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock), target note `docs/research/506-proof-hygiene-km-lemma-m-506.md` (target branch), target verifier `docs/research/verify_506_proof_hygiene_km_lemma_m.py` (target branch), prior audit `docs/research/m2proofhygiene5-506-audit.md` (audit branch), merged Lemma M source [tournament-bgl-506.md](tournament-bgl-506.md) / [tournament-bgl-506-review.md](tournament-bgl-506-review.md), and [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (K_M / R-V2-5 context).  
**Auditor:** independent session (read-only inspection of target + local verifier runs on extracted target files). No GitHub posts.

## Scope-lock check

The repair is M2 proof-hygiene only (explicit quantification of Lemma M's `K_M`). It does not change Lemma M, Theorem TOUR2, Guard M's logical role, or any algorithm. The note states "No closure claim for milestone 2. No mathematical claim is changed by this note." Scope lock ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly `epsilon=1/20`, M2) is intact. No new theorem/closure claim.

## Merge-cleanliness

`git merge-base origin/optimal-noisy 9dd2f446` is `bea80ec25144a9f7ac61ed6c952f88ff5c3e1017` (ancestor of current `origin/optimal-noisy` `329c25f7`). The target is content-merge-clean against `origin/optimal-noisy`: `git diff --name-only origin/optimal-noisy...9dd2f446` lists only
`docs/research/506-proof-hygiene-km-lemma-m-506.md` and
`docs/research/verify_506_proof_hygiene_km_lemma_m.py`.

## Repair check (R1-R5)

Prior audit required repairs before promotion (issues 1-4) and noted minor issue 5:

- **R1 (blocking, fixed): verifier crash.** Prior run crashed with `OverflowError: int too large to convert to float` in the asymptotic large-`h` spot checks (`10**1000` scale). The repaired verifier uses log-domain arithmetic for the large-`h` spot checks (`ln_x_lower = log(0.682) + exp*log(10) + log(l2+2)`; ratio computed without constructing `10**1000` as float). Local run on extracted target file: `python3 -I /tmp/opencode/m2proofhygiene5repair/verify_506_proof_hygiene_km_lemma_m.py` exits 0 and prints `OK: K_M Lemma M hygiene verified (h<=20000 finite: max T/h^4=11.875000 at h=2, X=11, P=5; max P/h=2.500000; max asymptotic P/h grid=13.506728; K_M_res factor 20)`.
- **R2 (fixed): asymptotic parameter text.** The bad snapshot-as-general-bounds text (`P(h)<=12*h`, `X(h)<=131*h`, `bitlen(X(h))<=21` for all `h>=20000`) is gone (confirmed by content search). The note now states the correct imported-RS envelope: `P(h) <= 15*h` for all `h >= 20000` (hence all `h>=2`) via RS (3.6),(3.15), `X(h) <= h*(8*log2(h)+17)`, sound lower bound `X(h) >= max(X(20000), 0.682*h*(log2(h)+2))`, grid to `10^9` plus analytic limit `1.25506*8/ln(2) ~ 14.485 < 15`; total `<= 16*h^4 < 20*h^4` for `h>=20000`. Docstring matches.
- **R3 (fixed): dead `p_linear`.** No `p_linear` symbol exists in the repaired verifier (confirmed by source inspection). The asymptotic mutation is wired through `asym_p_limit = 13.0 if mutate_asymptotic else 15.0`, which is actually asserted.
- **R4 (fixed): mutation covers asymptotic path.** `python3 -I /tmp/opencode/m2proofhygiene5repair/verify_506_proof_hygiene_km_lemma_m.py --mutate` exits 1 and prints both `MUTATION FAIL finite (expected): (2, 190, 80)` and `MUTATION FAIL asymptotic (expected): (20000, 13.28366571512777, 2626033.9807279115, 244159)`. The asymptotic mutation runs after the finite mutation is caught, so both paths are exercised.
- **R5 (minor metadata, not applied):** the note still says "written against `origin/optimal-noisy`" (same as before). This was listed as minor/non-required in the prior audit's required-repairs list; content is merge-clean and the statement remains true in intent. No mathematical effect.

## Mathematical/content check

- **Finite bound (reproduced by verifier).** For `h=2..20000`: `need(h)` formula, `X(h)` prime-sum stopping rule, `X(h) <= 8*(h*log2(h)+2*h)+64`, `P(h) <= 3*h+20`, and `K_M^{res}(h) <= 20*h^4` all pass. Reported max `T/h^4 = 11.875` at `(h,X,P)=(2,11,5)`, max `P/h = 2.5` — matches prior audit's independent reproduction.
- **Asymptotic bound (sound arithmetic).** The derivation is: `need(h) >= h*(log2(h)+2)`; RS (3.15) gives `theta(x) < 1.01624*x` so `sum_{p<=X} floor(log2 p) <= theta(X)/ln 2 < 1.01624*X/ln 2`, hence `X(h) > need(h)*ln(2)/1.01624 >= 0.682*h*(log2(h)+2)`; monotonicity gives `X(h) >= X(20000)`; cited Lemma-M envelope gives `X(h) <= h*(8*log2(h)+17)` for `h>=20000`. RS (3.6) gives `P(h)=pi(X(h)) < 1.25506*X(h)/ln(X(h))`, so `P(h)/h < 1.25506*(8*log2(h)+17)/ln(max(X(20000),0.682*h*(log2(h)+2)))`. The analytic limit is `1.25506*8/ln(2) = 14.485... < 15`, and the verifier grid-checks the envelope to `10^9` (step +10%) and spot-checks representative large `h` totals. This supports the claimed `P(h)/h <= 15` and total `<= 16*h^4 < 20*h^4` as an arithmetic implication of the imported RS bounds (not a first-principles RS proof). The note's epistemic labels (`[proved]` for finite/counting checks, `[imported/cited]` / `imported RS` for asymptotic envelope) are appropriate.
- **R-BG-1 / model dependence preserved.** `K_M := 20*C_word(c0)` and residue-op normalization remain explicit.
- **Source alignment.** Lemma M in [tournament-bgl-506.md](tournament-bgl-506.md) states "absolute `K_M`" and `O(h^4)` cost with the same `need`/stopping/X structure; the hygiene note does not alter it.
- **No closure claim.** Explicitly stated; no milestone-2 closure claimed.

## Docs hygiene

`python3 scripts/check-research-docs.py` passes on current `origin/optimal-noisy` worktree (`research documentation integrity checks passed`, exit 0). The target note's structure/front-of-note status line is consistent with repository conventions.

## Verdict

**PASS.**

R1-R4 are applied and verified (normal run exits 0 with OK; mutation fails after exercising both finite and asymptotic paths; bad asymptotic snapshot text removed; no dead `p_linear`). R5 (minor stale-base metadata line) remains but was not a required repair and has no mathematical/content effect. Math remains correct as a quantified hygiene bound (`K_M^{res}(h) <= 20*h^4`, finite+imported-RS asymptotic envelope), no new closure claim, scope lock intact, merge-clean against `origin/optimal-noisy`.

## Evidence

- `git merge-base origin/optimal-noisy 9dd2f446` = `bea80ec25144a9f7ac61ed6c952f88ff5c3e1017`.
- `git diff --name-only origin/optimal-noisy...9dd2f446` = only the two target files.
- `python3 -I /tmp/opencode/m2proofhygiene5repair/verify_506_proof_hygiene_km_lemma_m.py` (target-branch file) -> `OK: K_M Lemma M hygiene verified (h<=20000 finite: max T/h^4=11.875000 at h=2, X=11, P=5; max P/h=2.500000; max asymptotic P/h grid=13.506728; K_M_res factor 20)`, exit 0.
- `python3 -I /tmp/opencode/m2proofhygiene5repair/verify_506_proof_hygiene_km_lemma_m.py --mutate` (target-branch file) -> `MUTATION FAIL finite (expected): (2, 190, 80)` then `MUTATION FAIL asymptotic (expected): (20000, 13.28366571512777, 2626033.9807279115, 244159)`, exit 1.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`, exit 0.
- Source inspection: no `p_linear`; no `P(h)<=12*h`/`X(h)<=131*h`/`bitlen(X(h))<=21` snapshot-as-general text.
