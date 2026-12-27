# Audit: 506 M2 proof-hygiene explicit quantified `K_M` for Lemma M

**Date:** 2026-12-27  
**Audit target:** `origin/research/506-s51-m2proofhygiene5-20261226` at `f3a2f415e73bec7f935015fe93309f04ca50f874` ("Add #506 M2 proof-hygiene: explicit quantified K_M for Lemma M")  
**Context read:** `HANDOVER.md` (absent in this worktree), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), target note `docs/research/506-proof-hygiene-km-lemma-m-506.md` (on target branch), target verifier `docs/research/verify_506_proof_hygiene_km_lemma_m.py` (on target branch), merged Lemma M source [tournament-bgl-506.md](tournament-bgl-506.md), its audit [tournament-bgl-506-review.md](tournament-bgl-506-review.md), and [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (K_M / R-V2-5 context).  
**Auditor:** independent session (clean read-only inspection + local verifier runs). No GitHub posts.

## Scope-lock check

The target is M2 proof-hygiene only (explicit quantification of Lemma M's `K_M`). It does not change Lemma M, Theorem TOUR2, Guard M's logical role, or any algorithm. It states "No closure claim for milestone 2. No mathematical claim is changed by this note." Scope lock ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly `epsilon=1/20`, M2) is intact. No new theorem/closure claim.

## Merge-cleanliness

`git merge-base origin/optimal-noisy f3a2f415` is `bea80ec2` (optimal-noisy at the time of the target commit); the target is 3 merges behind current `origin/optimal-noisy` (`329c25f7`) but content-merge-clean: the diff is only the two new files
`docs/research/506-proof-hygiene-km-lemma-m-506.md` and
`docs/research/verify_506_proof_hygiene_km_lemma_m.py` (331 insertions, no conflicts with current optimal-noisy).

## Verifier

Command: `python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py`

Result: **FAIL (crash, not a reported assertion).**

```
Traceback (most recent call last):
  File ".../verify_506_proof_hygiene_km_lemma_m.py", line 194, in <module>
    main()
  File ".../verify_506_proof_hygiene_km_lemma_m.py", line 181, in main
    run(mutate=args.mutate)
  File ".../verify_506_proof_hygiene_km_lemma_m.py", line 142, in run
    x_lower = 8 * hv * l2
              ~~~~~~~^~~~
OverflowError: int too large to convert to float
EXIT:1
```

The crash is in the asymptotic "formula spot-checks at very large h" block: for `hv = 10**1000`, `8 * hv` is an integer too large to convert to float when multiplied by float `l2 = math.log2(hv)`. (The same would occur earlier at the `math.log2`/float boundary depending on representation; here it manifests at the 10**1000 case.)

Mutation: `python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py --mutate` exits 1 with
`MUTATION FAIL (expected): (2, 190, 80)`. This is the intended mutation failure, but it is caught in the finite `h <= 20000` loop (before the broken asymptotic tail), so `--mutate` does not exercise the asymptotic branch.

`python3 scripts/check-research-docs.py` passes on current `origin/optimal-noisy` (the target note is not on optimal-noisy; the target's own docs-hygiene was not separately run on a tree containing it, but the note's structure is consistent).

## Mathematical/content check

### What is correct

- **Finite bound (reproduced).** Independent reproduction of the finite loop gives: for `h = 2..20000`, the `need(h)` formula, `X(h)` prime-sum stopping rule, `X(h) <= 8*(h*log2(h)+2*h)+64`, `P(h) <= 3*h+20`, and `K_M^{res}(h) <= 20*h^4` all hold. Max `T/h^4 = 11.875` at `(h, X, P, T, need) = (2, 11, 5, 190, 7)`; max `P/h = 2.5`. This matches the note's "max ratio 11.875 at h=2".
- **Core bound is plausible.** The claimed `K_M^{res}(h) <= 20*h^4` for all `h >= 2` is mathematically supported: finite for `h <= 20000`; asymptotically `P(h) = pi(X(h)) < 1.25506*X(h)/ln(X(h))` (RS (3.6), as cited by Lemma M / R-BG-1 context) with `X(h) <= h*(8*log2(h)+17)` gives `P(h)/h <= 1.25506*(8*log2(h)+17)/ln(8*h*log2(h)) -> 1.25506*8/ln(2) ~ 14.485 < 15`, and the sieve/per-prime/tail terms are lower order than `h^4`, so total `<= 16*h^4 < 20*h^4` for large `h`. The asymptotic X bound remains an imported/cited RS consequence, as the note states.
- **R-BG-1 / model dependence preserved.** The note keeps the word-model dependence explicit (`K_M := 20*C_word(c0)`, residue-op normalization stated). This matches tournament-bgl-506 audit R-BG-1.
- **No-closure / scope labels.** The note is explicit that this is hygiene only, no math change, no closure claim.
- **Source alignment.** Lemma M's `need`, stopping rule, `X = O(h log h)`, and `O(h^4)` cost are consistent with tournament-bgl-506.md §2 and its audit.

### Issues (repairs needed)

1. **Verifier crashes on normal run (blocking).** The asymptotic spot-check uses Python float arithmetic on `10**1000`-scale integers (`x_lower = 8 * hv * l2`), causing `OverflowError`. The verifier therefore does not pass; the note's "prints `OK`" / "The verifier checks..." claim is not supported by a passing run. Repair: avoid float/int overflow in the large-h spot checks (e.g. compare ratios using `math.log10`/log-domain arithmetic, or keep the check purely symbolic/structural for those values) and ensure `python3 -I ...` prints `OK` and exits 0.

2. **Wrong/misleading asymptotic parameter statement (note + docstring).** The note states: "asymptotic check for `h >= 20000` gives `<= 14*h^4` using `P(h)<=12*h`, `X(h)<=131*h`, `bitlen(X(h))<=21` (verifier)". The docstring states the same. These are snapshot values at `h=20000` (`X=244159 <= 2,620,000`, `P=21559 <= 240,000`, `bitlen(X)=18`), not valid general bounds for all `h >= 20000`: `X(h)` is `Theta(h log h)` (so `X(h) <= 131*h` fails for large `h`), `bitlen(X(h))` grows, and `P(h)/h -> 14.485` so `P(h) <= 12*h` is false asymptotically. Repair: restate the asymptotic branch with correct general bounds (e.g. `X(h) <= h*(8*log2(h)+17)`, `P(h)/h <= 15` for `h >= 20000` by the RS envelope checked on a grid and limit, total `<= 16*h^4 < 20*h^4`), or else clearly label the `131*h/12*h/21` numbers as the `h=20000` endpoint only.

3. **Dead/unused asymptotic parameter in code.** `p_linear = 2 if mutate else 12  # asymptotic P(h) <= p_linear*h` is assigned but never used. Repair: remove it or wire it into an actual assertion (and make the assertion mathematically correct).

4. **Mutation does not cover the asymptotic branch.** `--mutate` fails in the finite loop, so a regression in the asymptotic tail would not be caught by the advertised mutation mode. Repair: add a mutation that reaches the asymptotic branch (or split finite/asymptotic mutation cases).

5. **Minor: stale base metadata.** The note says "based on `origin/optimal-noisy`" which was true at `bea80ec2` but the target is now 3 merges behind current optimal-noisy. Content is merge-clean; this is metadata only.

## Verdict

**PASS with repairs.**

The packet's mathematical goal is achieved in substance: Lemma M's previously unquantified `K_M` is made explicit as `K_M^{res}(h) <= 20*h^4` (residue operations), with the `c0` word-model dependence retained (R-BG-1), and the finite `h <= 20000` case is independently reproduced. No scope-lock violation and no new closure claim. However the target verifier does not pass on normal run (OverflowError), and the note/docstring state incorrect general asymptotic parameters (`P<=12*h`, `X<=131*h`, `bitlen<=21` for all `h>=20000`) that should be corrected to match the actual RS asymptotic argument.

## Required repairs before promotion

- Fix the verifier overflow so `python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py` exits 0 and prints `OK`; keep `--mutate` failing.
- Correct the asymptotic-branch parameter text in the note and docstring (do not present h=20000 snapshot values as general `h>=20000` bounds).
- Remove or use `p_linear`; make mutation cover the asymptotic path if that path is claimed as checked.

## Evidence

- `python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py` -> OverflowError (exit 1).
- `python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py --mutate` -> `MUTATION FAIL (expected): (2, 190, 80)` (exit 1).
- Independent finite reproduction: `finite OK 11.875 (2, 11, 5, 190, 7) maxP/h 2.5`; at `h=20000`: `X=244159, P=21559, X/h=12.20795, P/h=1.07795, bitlen(X)=18`.
- `python3 scripts/check-research-docs.py` -> `OK` (on current optimal-noisy worktree).
