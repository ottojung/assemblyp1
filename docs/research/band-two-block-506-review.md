# Independent audit: band-two-block-506.md (end-regime band obstruction for two-block certificates; #506, exactly epsilon = 1/20)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/506-s51-band2block-20261225` at `69f58b476b7ba833d18384d97a6a0f3b06c415ab` — `docs/research/band-two-block-506.md` and `docs/research/verify_506_band_two_block.py`. Audited from scratch against `origin/optimal-noisy` at `6b6c2dfa4` (merged into the audit branch for merge cleanliness) and the merged/audited imports it cites: [two-block-certificates-506.md](two-block-certificates-506.md) (audited, R-TBC-1..5), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md), and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**Target verifier rerun:** `python3 -I docs/research/verify_506_band_two_block.py` -> `OK: verify_506_band_two_block.py passed (A,B,L)`, exit 0. `python3 -I docs/research/verify_506_band_two_block.py --mutate` -> `MUTATE: FAIL block A ...`, `MUTATE: FAIL block B ...`, `MUTATE: FAIL block L ...`, `MUTATE: caught 3/3 blocks`, exit 1.

## 0. Verdict

**PASS with repair R-B2B-1 (low, applied).** The obstruction is correct and in scope: at the band truth scale `H_0(h)=2L` the two-block family is end-regime only, and the explicit witness B2 is a non-run band window with no contiguous `k_S`-mer certificate and no end-pattern certificate. The verifier and its mutation check pass. No closure or milestone-2 claim is made. R-B2B-1 fixes a precision overclaim in Lemma B1: `D_S=D_end` and `D(H_0)=D_end` are proved, but `D(H)` can become `D_full` at higher scales where `Full(H)` holds (e.g. `L=1000`: `Full(2000)=False`, `Full(4000)=False`, `Full(8000)=True`), so the end-regime obstruction applies at scales with `Full(H)` false, not "along all scales".

## 1. Lemma/obstruction statement correct and in scope — PASS with repair R-B2B-1

*Scope.* The note is explicitly scoped to #506 / exactly `epsilon=1/20`, uses only the imported two-block definitions, does not consider other noise rates, does not change any leaf label, and does not claim lower bounds or milestone completion. In scope.

*Lemma B1 (repaired).* For `L >= 400` and `L < h < 2L`, `H_0(h)=2L` is immediate (`2L >= h` and `j=1` is the least allowed scale). `Full(2L)` is equivalent to `rho^{k(2L)} * bitlen(2L^2) <= 64` (from `L * rho^{k(2L)} * bitlen(2L^2) <= 32 * 2L`, dividing by `L`), with `k(2L)=min(klog(2L), L/2)=klog(2L)` for `L>=400`. At `L=400`, `k(800)=29` and `bitlen(320000)=19`, so the LHS is `rho^29 * 19 = 88.5... > 64`. Both factors are nondecreasing in `L` (`klog(2L)` and `bitlen(2L^2)` are nondecreasing; `rho>1`), hence the inequality fails for every `L>=400`. This gives `D_S=D_end` and `D(H_0)=D_end` by definition (`Full(H_0)` false). The monotonicity of `Full` (Proposition REG, imported audited) means `Full(H)` false holds on an initial interval of scales. Correct.

*R-B2B-1 (low, applied).* The original proof concluded "the monotone lift of Lemma MONO2 uses the same span family `D(H)=D_end` along the scales, so no other span is ever introduced in the band." This is false as stated: `D(H)=D_full(k(H))` whenever `Full(H)` holds, and `Full` becomes true at higher scales (e.g. `L=1000`, `H=8000`). What is true is: `D_S=D_end`; `D(H)=D_end` for every scale with `Full(H)` false (an initial interval containing `H_0`); and Lemma MONO2 preserves a span-`lambda` certificate across all scales because `lambda in D(H)` always. The repair narrows the lemma/proof/question/ledger/summary to this correct statement. The witness and the end-regime obstruction are unaffected (they are at/for scales with `Full(H)` false).

*Witness B2.* `L=1000`, `lambda=999`, `h=1600`, `S=A^{1098} C A^{500} C` (length 1600, primitive), `k_S=min(klog(1600),500)=33`, band `1000<1600<2000`. `F=S[100,1099)=A^{998}C` is non-run (`smallest_period(F)=999 > tau=249`, `tau=p_R(1000)=floor((999-500)/2)=249`). The only `C` positions in `S` are 1098 and 1599, so `c(F)=1` (only anchor 100 matches the `C` at column 998 with the preceding 998 `A`'s; anchor 601 fails because `S[1098]=C` falls inside the required `A^{998}`). Contiguous 33-mers of `F` are `A^{33}` and `A^{32}C`; both occur again at the second `C` (anchors giving `A^{32}C` at 1099 are 1066 and 1567 mod 1600), so minimum count is 2. The end pattern uses `[0,17) union [983,999)`, i.e. `A^{17}` then `A^{15}C`; it matches only at anchors 100 and 601 (the two positions whose column 998 hits a `C` and whose first/last blocks land in `A` runs / the `A^{15}C` tail). Thus end-pattern count is 2 and the end-regime family minimum is 2 > 1 = c(F). All counts are reproduced by the verifier's direct scan.

*Corollary B3.* Immediate from Lemma B1 (end regime at `H_0`) and Witness B2. Correctly scoped to the end-regime family / end-regime branch; it does not claim B2 is outside every row or outside scales where `Full(H)` is true.

## 2. Verifier rerun + --mutate — PASS

Reran from scratch in this worktree on the repaired note:

- `python3 -I docs/research/verify_506_band_two_block.py` -> `OK: verify_506_band_two_block.py passed (A,B,L)` (exit 0).
- `python3 -I docs/research/verify_506_band_two_block.py --mutate` -> all three blocks caught (`A`: injected wrong `Full(2L)` expectation at `L=777,200000`; `B`: forced `min(all_counts)==cF`; `L`: forced broken-link detection), `MUTATE: caught 3/3 blocks` (exit 1).

Block A checks `Full(2L)` false exhaustively for `L=400..20000` and on sampled larger `L` up to `10^6`, plus monotonicity sanity for `k(2L)`/`bitlen(2L^2)` and the `L=400` anchor (`k=29`, `bitlen=19`, `rho^29*19>64`). Block B checks the B2 witness structurally (band/primitive/period/non-run, `c(F)=1`, contiguous `k_S`-mer minimum 2, end-pattern count 2, explicit occurrence positions `[100,601]`, end-regime family minimum > `c(F)`). Block L checks local markdown links resolve. The verifier is stdlib-only and makes no external-network assumptions.

## 3. No closure/milestone claim — PASS

The note states "No merged note is edited, no leaf label is changed, and milestone 2 is not claimed." Section 3 ("Scope and non-claims") explicitly disclaims: row-by-row coverage of B2, any other affordable band mechanism, generalisation beyond the witness, any lower bound for the #506 milestone-2 family, any closure of the band, or milestone-2 completion. The ledger's recommended next packet is a band-safe certificate mechanism / a row-by-row check for B2, not a closure claim. The repair does not add any closure claim.

## 4. Evidence / residual risk

- The B2 witness is fully finite and directly checked. The Lemma B1 monotonicity argument is a small exact proof; the verifier exhaustively confirms the `Full(2L)` inequality over `400..20000` and samples to `10^6`.
- The note does not claim `S in C_506(1000)` for B2 (it states "No C_506/BEST-membership claim is made for B2 beyond primitivity and `h>L`"); this is an appropriate limitation and does not weaken the certificate-family obstruction.
- Residual (already stated by the note): B2 may still be listed by some other mechanism/row; the note gives only an end-regime two-block obstruction. This is not a gap in the claim made.

Overall for merge into `optimal-noisy`: **PASS with repairs** — R-B2B-1 (narrow Lemma B1 to scales with `Full(H)` false; `D(H)` may become full at higher scales) applied; witness/verifier/mutation pass; no closure or milestone-2 claim.
