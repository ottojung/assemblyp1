# Ledger: Two-block band (#506 M2)

## Question
In the band `L < h < 2L` under the #506 scope lock with exactly `epsilon = 1/20`, where only end patterns are affordable, what is the exact certified subclass or witness for remaining truths? Specifically: handle the band L < h < 2L where only end patterns are affordable and give exact certified subclass or witness for remaining truths.

## Result
- **Band forces end regime at truth scale:** For `L >= 400` and `L < h < 2L`, `H_0(h) = 2L`, `Full(2L)` is false, and `D_S = D_end = {lambda}` (Lemma B1). The only affordable two-block pattern at the truth scale is the fixed end pattern (`s=0`, `d=lambda`), which has count 2.
- **End pattern fails on band witness B2:** Witness B2 (`L=1000`, `h=1600`, `S = A^{1098} C A^{500} C`, `F = S[100,1099) = A^{998} C`) has `c(F) = 1`, end-pattern count 2 (anchors 100 and 601), and no certificate in the end-regime family. The fixed end pattern is not a certificate for B2.
- **B2's actual certificates live in the unaffordable full family:** In the full two-block family (at scale `H = 8000`), B2's two-block certificates are exactly the end-anchored patterns with left-block offset `s in {481,...,497}`, i.e. spans `d = lambda - s in {502,...,518}` (Lemma TBB1). The minimal certificate span is 502.
- **Affordability gap:** These certificates require `Full(H)` to hold. For `L=1000`: `Full(2000)` false (`k=34`), `Full(4000)` false (`k=37`), `Full(8000)` true (`k=40`, first full scale). At the truth scale `H_0 = 2000` and at `H = 4000`, only `D_end` is affordable, so the certificates are not usable. At `H = 8000` the full family becomes affordable.
- **End-anchored candidate-head family `EA_k`:** Affordable by Lemma EA-cost, contains B2's certificates at `s = 481,...,497`, but not known complete (obstructed by BEA-OBS).
- **No closure or milestone-2 claim made:** The end-regime obstruction is documented, the affordability gap is located, and the certified subclass (end-anchored offsets `481..497` in the full family) is given, but no claim is made that this closes the band or completes milestone 2.

## Epistemic class
- [proved] Lemma B1 (band forces end regime), arithmetic of `Full(H)` test
- [finite check] All B2 counts, certificate span sets, non-end-anchored exhaustive verification
- [imported] Witness B2/Corollary B3, Lemma TBB1, Proposition TBB3, Lemma EA-cost, Lemma EA-select
- [open] Completeness of `EA_k` for all band candidate heads; band closure

## Assumptions
- Scope lock #506 M2 unchanged; exactly `epsilon = 1/20`
- Primitive circular singleton own-length `L`-spectrum fibre truths; `L >= 400`
- Band `L < h < 2L`; instance `L = 1000`, `h = 1600`
- Estimator receives neither `h` nor `B`
- Definitions and imports from `two-block-certificates-506.md`, `band-two-block-506.md`, `two-block-band-506.md`, `band-end-anchor-506.md`

## Evidence
- `python3 -I docs/research/verify_506_two_block_band.py` -> `OK: verify_506_two_block_band.py passed (A,B,C,L)`, exit 0
- `python3 -I docs/research/verify_506_bl_twoblock_bandL.py` -> OK (re-checked)
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`
- Verifier blocks: [A] band/regime arithmetic, [B] B2 certificate spans, [C] affordability gap, [L] relative links

## Failed approaches
- Expecting the fixed end pattern to certify band windows (refuted by B2; end pattern has count 2, not 1)
- Treating `k_S = floor(L/2)` in the band (false: `k_S = klog(h)`, far below `floor(L/2)` for `L=1000, h=1600`)
- Saying the regime is never full in the band (false at higher scales, e.g. `H = 8000` for `L = 1000`)
- Using `k(4000) = 36` or `k(8000) = 39` (off by one relative to `klog` definition)
- Claiming accepted `L=1000` witnesses are in the band (they have `h > 2L`, all in full regime at `H_0 = 8000`)

## Recommended next packet
Prove or refute completeness of an affordable band candidate-head mechanism (e.g., whether some extension of `EA_k` or a different data-chosen family covers multi-shadow heads like BEA-OBS), or produce a band-safe certificate/obstruction statement. Keep it small, finite-checked, and without closure claims.

## Branch and commit
- **Branch:** `packet-506-m2-two-block-band` (based on `origin/optimal-noisy`)
- **Commit:** `bff5e69` - `research: two-block band (#506 M2)` (signed, `git commit -S`)
- **Push:** `git push origin packet-506-m2-two-block-band` succeeded (`ls-remote` confirms)