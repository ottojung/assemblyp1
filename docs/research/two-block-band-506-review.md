# Independent audit: two-block-band-506.md (certificate spans of the B2 witness and the end-regime affordability gap; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/506-s51-twoblockband-20261225` at `78a40a8ff972178903dee8bc3c872f4a5175c9c0` — `docs/research/two-block-band-506.md` and `docs/research/verify_506_two_block_band.py`. Audited from scratch against `origin/optimal-noisy` at `fe033c59` (merged into the audit branch for merge cleanliness) and the merged/audited imports it cites: [band-two-block-506.md](band-two-block-506.md) (audited, R-B2B-1), [two-block-certificates-506.md](two-block-certificates-506.md) (audited, R-TBC-1..5), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Target verifier rerun (after repairs):** `python3 -I docs/research/verify_506_two_block_band.py` -> `OK: verify_506_two_block_band.py passed (A,B,C,L)`, exit 0 (6.85s). `python3 -I docs/research/verify_506_two_block_band.py --mutate` -> `MUTATE: FAIL block A ...`, `MUTATE: FAIL block B ...`, `MUTATE: FAIL block C ...`, `MUTATE: FAIL block L ...`, `MUTATE: caught 4/4 blocks`, exit 1.

## 0. Verdict

**PASS with repairs R-TBB-1..R-TBB-3 (all applied).** The note correctly locates the B2 witness's two-block certificates in the unaffordable full family (end-anchored offsets `s ∈ [481,497]`, spans `502..518`), proves the fixed end pattern has count 2, proves no non-end-anchored pattern certifies, and correctly relates this to the end-regime affordability gap (first full scale at `H = 8000` for `L = 1000`). The verifier and its mutation check pass. No closure, lower-bound, or milestone-2 claim is made. The repairs are: (R-TBB-1) correct the proof of TBB1(2), which wrongly cited positions 100 and 601 as occurrences of every non-end-anchored pattern; (R-TBB-2) correct the citation of Lemma MONO2 in TBB3, since B2 has no certificate in its regime family `D_S = D_end` — the persistence is the Lemma C2(1) containment step, not MONO2 itself; (R-TBB-3) strengthen the verifier's non-end-anchored check from a 2000-case sample to an exhaustive scan over all `(s,d)`.

## 1. Statement / proof / obstruction correct and scoped — PASS with repairs R-TBB-1, R-TBB-2

*Scope.* The note is explicitly scoped to #506 / exactly `epsilon = 1/20`, uses only the imported two-block definitions (Lemma C2, Lemma MONO2, Proposition REG, Proposition COST, `D_end`, `D_full`), does not consider other noise rates, does not change any leaf label, and makes no lower-bound or milestone-completion claim. In scope.

*Lemma TBB1 (B2 certificates are exactly end-anchored with offset `481..497`).* Verified exhaustively in the (repaired) verifier block [B]: end pattern (`s=0`, `d=lambda=999`) has cyclic count 2; the certificate set is exactly `s ∈ [481,497]` (spans `502..518`); no end-anchored pattern with `s >= 498` certifies; and no non-end-anchored pattern certifies (exhaustive over all `466,095` valid `(s,d)` pairs, each count at least 3). The shadow argument in (3) is correct: the right block is `A^{15} C`, anchored at `y = 100` and `y = 601`; the left block `A^{17}` matches at `y = 601` iff `s <= 480` (first run) or `s >= 498` (second run), and straddles the separator `C` at position 1098 for `481 <= s <= 497`.

*R-TBB-1 (low, applied).* The original item (2) claimed that for a non-end-anchored pattern "both positions 100 and 601 of `S` then satisfy the pattern ... so the count is at least 2." This is false as a universal occurrence claim: a non-end-anchored pattern may include column 497, in which case the occurrence at `y = 601` hits the separator `C` at position 1098 and fails. The count is nevertheless at least 3 (in fact at least 101), because all required letters are `A` and the first `A`-run has length 1098, which exceeds the largest possible column `s+d-1 <= 997`. The repair rewrites item (2) and the corresponding sentence of the proof accordingly; positions 100 and 601 are reassigned to the end-anchored shadow case (3).

*Corollary TBB2 (end-regime obstruction at span level).* Correct: in the end regime the only affordable two-block pattern is the end pattern (`s = 0`, `d = lambda`), which has count 2, while every certificate requires `s >= 481` (span at most 518 and at least 502). Consistent with Corollary B3 of [band-two-block-506.md](band-two-block-506.md).

*Proposition TBB3 (certificates become affordable only after `Full(H)` holds).* For `L = 1000`: `H_0(h) = 2000` (band), `Full(2000)` false with `k = 34`; `Full(4000)` false with `k = 36`; `Full(8000)` true with `k = 39` (first full scale, `j = 3`). The minimal certificate span `502` exceeds `10 * k_S = 330`. These values are reproduced by verifier block [C].

*R-TBB-2 (low, applied).* The original text invoked "Lemma MONO2 a certificate at `k_S` persists to every `k(H)`" for B2's certificates. This is not applicable as stated: MONO2 requires an initial certificate in the regime family `T_{k_S}^{D_S}(F)`, and for B2 (band) `D_S = D_end`, whose only member (the end pattern) has count 2, not 1. The certificates live in the full family, not in `D_S`. What is true is the containment step underlying MONO2 (Lemma C2(1)): a `(k_S,d)`-pattern with count 1 extends to a `(k(H),d)`-pattern with count 1 for every `k(H) >= k_S`, irrespective of `D_S`. The repair replaces the MONO2 citation with this Lemma C2(1) statement and separates mathematical existence of the sub-patterns (all scales) from membership in the tested family `T_{k(H)}^{D(H)}(F)` (only when `Full(H)` holds, since then `D(H) = D_full(k(H))` contains spans `502..518`; otherwise `D(H) = D_end`). Proposition COST (imported, audited) still supplies the affordability test.

## 2. Verifier rerun + `--mutate` — PASS (after R-TBB-3)

Reran from scratch after the repairs:

- `python3 -I docs/research/verify_506_two_block_band.py` -> `OK: verify_506_two_block_band.py passed (A,B,C,L)`, exit 0 (6.85s).
- `python3 -I docs/research/verify_506_two_block_band.py --mutate` -> `MUTATE: FAIL block A`, `MUTATE: FAIL block B`, `MUTATE: FAIL block C`, `MUTATE: FAIL block L`, `MUTATE: caught 4/4 blocks`, exit 1.

Block [A]: band/regime arithmetic — `L < h < 2L` for B2; `Full(2000)` and `Full(4000)` false, `Full(8000)` true for `L = 1000`; `Full(2L)` fails at `L = 400`.

*R-TBB-3 (low, applied).* Block [B] previously checked the non-end-anchored claim by sampling 2000 random `(s,d)` pairs. The repair replaces this with an exhaustive scan over all `466,095` valid non-end-anchored pairs, each requiring count at least 3 (the first `A`-run length 1098 exceeds the largest possible column 997). The verifier still runs in 6.85s. The mutation check still catches block [B] via the end-pattern count and the certificate set.

Block [B] now also verifies: end pattern count 2; certificates exactly `s ∈ [481,497]`; no end-anchored pattern with `s >= 498` certifies; no non-end-anchored pair has count below 3.

Block [C]: affordability — `Full(2000)` / `Full(4000)` false, `Full(8000)` true; minimal span `502 > 10 * 33`.

Block [L]: relative links resolve (including the new review link).

The verifier is stdlib-only and makes no network assumptions.

## 3. Arithmetic checked — PASS

- Band: `L = 1000 < h = 1600 < 2L = 2000`. `k_S = min(klog(1600), floor(1000/2)) = 33`. `lambda = 999`. `F = S[100, 1099) = A^{998} C`, length 999.
- End pattern columns `[0,17) ∪ [983,999)`; anchors of the right block `A^{15} C` are `y = 100, 601`; certificate offsets `481..497` give spans `999 - 481 = 518` down to `999 - 497 = 502`. Minimal span 502.
- `Full` test `L * rho^k * bitlen(H*L) <= 32*H` with `rho = 3307/3136`: for `L = 1000`, `H = 2000, k = 34` false; `H = 4000, k = 36` false; `H = 8000, k = 39` true. `Full(2L)` fails at `L = 400` (`rho^29 * 19 = 88.5... > 64`) and, by monotonicity of `k(2L)` and `bitlen(2L^2)`, for every `L >= 400`.
- Non-end-anchored: `s + d - 1 <= 997`, all required letters `A`; first `A`-run length 1098, so at least 3 (in fact >= 101) occurrences. Exhaustive scan: 0 failures.

## 4. No closure / milestone-2 claim — PASS

The note states "No merged note is edited, no leaf label is changed, and milestone 2 is not claimed." Section 3 ("Scope and non-claims") explicitly disclaims: `C_506(1000)` membership for B2; row-by-row coverage of B2 by other proposers; any other affordable band mechanism; generalisation beyond the exhibited witness; any lower bound for the #506 milestone-2 family; any closure of the band; and milestone-2 completion. The ledger's recommended next packet is a band-safe certificate mechanism or a row-by-row check for B2. The repairs add no closure or completion claim.

## 5. Evidence / residual risk

- The B2 witness is fully finite and directly checked (end pattern count 2, certificate set exact, non-end-anchored exhaustive).
- The affordability arithmetic is reproduced by the verifier and cross-checked against [two-block-certificates-506.md](two-block-certificates-506.md) (Proposition REG, Proposition COST).
- Residual (already stated by the note): B2 may still be listed by some other mechanism/row; the note gives only an end-regime two-block obstruction. This is a limitation of the claim made, not a gap in it. The note also does not claim `S ∈ C_506(1000)` for B2; this is an appropriate limitation.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-TBB-1, R-TBB-2, R-TBB-3 applied)**.
