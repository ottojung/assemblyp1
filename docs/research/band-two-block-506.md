# Two-block certificates in the band `L < h < 2L`: end regime only, and an explicit end-pattern obstruction (#506, exactly `epsilon = 1/20`)

Status: small exact note; independently audited (PASS with repair R-B2B-1, see [band-two-block-506-review.md](band-two-block-506-review.md)); not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `70d9a1f94` (this branch is based on it). It uses the merged/audited two-block note [two-block-certificates-506.md](two-block-certificates-506.md) (Theorem X2, Lemma C2, Proposition REG, Proposition COST, the end-regime/band remarks and the SHADOW witness) and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

In the band `L < h < 2L` (so `H_0(h) = 2L`), the two-block proposer `XREP-2` of [two-block-certificates-506.md](two-block-certificates-506.md) is in the end regime at the truth scale: `D(H_0) = D_end = {lambda}` and the tested family is `{k`-mers of `F`} ∪ {end pattern of `F`}` (one two-block pattern per window). The full all-span family is not affordable at that scale (and remains unaffordable until `Full(H)` holds). This note records one precise band obstruction: an explicit band truth whose certified-by-`XREP-2` mechanism fails at end-regime level because a non-run window has no contiguous `k`-mer certificate and its end pattern is not a certificate.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 [imported, audited]. `L >= 400` unless said otherwise, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A, C, G, T}`. `F_x = S[x, x + lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences of a sub-pattern `Q`. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `k(H) = min(klog(H), floor(L/2))`. `rho = 3307/3136`, `kappa = 32`. `Full(H)` means `L * rho^{k(H)} * bitlen(H*L) <= kappa * H` (exact integer form `L * 3307^{k(H)} * bitlen(H*L) <= 32 * H * 3136^{k(H)}`). `H_0(h)` is the least `2^j L >= h` with `j >= 1`. The end pattern of `F` is the `(k, lambda)`-pattern at offset 0: `F|_{[0,b_1) ∪ [lambda-b_2, lambda)}`, `b_1 = ceil(k/2)`, `b_2 = floor(k/2)`.

## 1. Band means end regime

**Lemma B1 (band forces the end regime at the truth scale).** [proved] Assume `L >= 400` and `L < h < 2L` (the band). Then `H_0(h) = 2L`, `Full(H_0(h))` is false, and `D_S = D_end = {lambda}`. Consequently at scale `H_0(h)` the tested two-block family is only the end pattern `{(k(H_0), lambda)`-pattern at offset 0`}`; the same holds at every higher scale `H` with `Full(H)` false (an initial interval, by Proposition REG).

*Proof.* Since `L < h <= 2L - 1`, the least scale `2^j L >= h` with `j >= 1` is `2L`, so `H_0(h)=2L`. By [two-block-certificates-506.md](two-block-certificates-506.md) §1 (Proposition REG / the band remark, imported, audited): `Full(2L)` means `rho^{k(2L)} * bitlen(2L^2) <= 64`, which fails at `L=400` because `rho^{29} * 19 = 88.5... > 64`, and for larger `L` both factors are nondecreasing in `L` (`k(2L)` is nondecreasing and `bitlen(2L^2)` is nondecreasing), so the inequality fails for every `L >= 400`. Therefore `D_S = D_end` by definition of `D_S` in §0 of the two-block note, and `D(H_0)=D_end`. For any scale `H >= H_0(h)` with `Full(H)` false, `D(H)=D_end` as well; by Proposition REG (`Full(2^j L)` implies `Full(2^{j+1} L)`) this is an initial interval of scales. The monotone lift of Lemma MONO2 preserves a span-`lambda` certificate across all scales (`lambda in D(H)` always), but at scales where `Full(H)` becomes true the algorithm tests the full family `D_full(k(H))`, so the end-regime obstruction applies only at scales with `Full(H)` false. ∎

[proved, exact arithmetic in verifier [A]: the `Full(2L)` inequality fails for every `L` in `400..20000` and for sampled larger `L` up to `10^6`; the monotonicity argument is the one above.]

## 2. An explicit band obstruction

The obstruction is the SHADOW mechanism placed entirely inside the band: a long `A`-run, a separator `C`, a medium `A`-run, and a separator `C`, arranged so that the end pattern of the long-run exit window is shadowed by the medium run.

**Witness B2 (band SHADOW).** [proved by explicit finite check; verifier [B]] Fix `L = 1000`, `lambda = 999`, `h = 1600` (band: `1000 < 1600 < 2000`), and
`S := A^{1098} C A^{500} C` (a cyclic rotation of the same word written as `A^{1002} C A^{500} C A^{96}`).
Then `S` is primitive, `h > L`, `k_S = 33`, and the window
`F := S[100, 100+lambda) = A^{998} C`
is a non-run `(L-1)`-window with the following properties:

1. `c(F) = 1` (its only cyclic occurrence starts at 100).
2. Every contiguous `k_S`-mer of `F` has cyclic count at least 2 (minimum 2, attained at `A^{32}C`).
3. The end pattern `E(F) = F|_{[0,17) ∪ [983,999)}` (size 33, span 999) has cyclic count 2 (occurrences at positions 100 and 601).
4. Therefore `min_{P in T_{k_S}^{D_end}(F)} c(P) >= 2 > 1 = c(F)`, and `F` has no certificate in the end-regime family.

*Proof.* (1) `F` contains `C` only at its last position. The two `C`'s of `S` are at 1098 and 1599. The occurrence condition `S[y+998]=C` and `S[y..y+997]=A^{998}` holds for `y=100` (inside the `A^{1098}` run) and fails for `y=601` because `S[601..1097]` is only 497 `A`'s followed by `C` at 1098. (2) The contiguous `k_S`-mers of `A^{998}C` are `A^{33}` and `A^{32}C`; both occur again at the second `C` (positions 1600-33 and 1600-32 modulo 1600). (3) The end pattern requires `A^{17}` at offset 0 and `A^{15}C` at the window end. At `y=601` the first block lies in `S[601..617]=A^{17}` and the last block lies in `S[1584..1598]=A^{15}` followed by `S[1599]=C`. (4) By (1)-(3) and Lemma C2(1) of [two-block-certificates-506.md](two-block-certificates-506.md), the minimum over the end-regime family is at least 2 but `c(F)=1`. ∎

**Corollary B3 (end-pattern two-block certificates are not complete in the band).** [proved] For `L=1000` there exists a primitive cyclic band truth `S` (`h=1600`) and a non-run window `F` of `S` such that no contiguous `k_S`-mer and no end pattern certifies `F`. Hence the end-regime family `T_{k_S}^{D_end}` is not a certificate family for every band truth, and `XREP-2`'s end-regime branch cannot list this window by a certificate (it may still be excluded by other means only if some other mechanism applies; this note makes no such claim).

*Proof.* Immediate from Lemma B1 and Witness B2. ∎

## 3. Scope and non-claims

[proved] This note establishes only the obstruction above. It does **not** claim:
- that B2 is outside every merged proposer row (that would require a row-by-row check against the full family and is not done here);
- that no other affordable band mechanism certifies B2 (a different proposer may list it);
- that every SHADOW-type word lies in the band obstruction class beyond the exhibited witness;
- any lower bound for the #506 milestone-2 family, any closure of the band, or milestone-2 completion.

[judgement] The mechanism is the same as the SHADOW obstruction in [two-block-certificates-506.md](two-block-certificates-506.md) §7: a medium run in step shadows the end pattern. The only new point is that the band forces `D_S=D_end` at the truth scale `H_0` (and at every scale before `Full(H)` becomes true), so the full-span repair used by `XREP-2` outside the band is unavailable at those scales.

## 4. Verifier

[verify_506_band_two_block.py](verify_506_band_two_block.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` replaces one checked claim by a false variant, prints `MUTATE: FAIL` diagnostics, and exits 1.

Blocks:
- **[A]** Lemma B1 arithmetic: `Full(2L)` fails for `L=400..20000` and sampled `L` up to `10^6`; monotone-factor sanity.
- **[B]** Witness B2: band/primitive/period, `c(F)=1`, contiguous `k_S`-mer minimum 2, end-pattern count 2, end-regime family minimum >=2.
- **[L]** Every relative link in this note resolves from `docs/research/`.

## Ledger

**Question.** Give one precisely stated lemma/obstruction for two-block certificates in band `L < h < 2L`, where only end patterns are affordable.

**Result.** Lemma B1 [proved]: in the band (`L>=400`, `L<h<2L`), `H_0(h)=2L`, `Full(2L)` fails, so `D_S=D_end` and at scale `H_0` only the end pattern is available (likewise at every higher scale with `Full(H)` false). Witness B2/Corollary B3 [proved by explicit finite check]: the primitive band word `S=A^{1098} C A^{500} C` (`L=1000`, `h=1600`) has a non-run window `F=A^{998}C` with `c(F)=1`, no contiguous `k_S`-mer certificate (minimum count 2), and end-pattern count 2; therefore the end-regime two-block family does not certify `F`.

**Epistemic class.** Lemma B1 is [proved] (imports the audited band/full-regime remark of two-block-certificates-506.md and adds the explicit monotonicity argument). Witness B2 and Corollary B3 are [proved] by explicit finite verification in the verifier (and the proof spells out the counted occurrences). No C_506/BEST-membership claim is made for B2 beyond primitivity and `h>L`; no row-membership claim is made.

**Assumptions.** Scope lock #506, exactly `epsilon=1/20`; `L>=400`; definitions/imports from [two-block-certificates-506.md](two-block-certificates-506.md) as cited.

**Evidence.** [verify_506_band_two_block.py](verify_506_band_two_block.py) (`OK`, `--mutate` fails); cited two-block note.

**Failed approaches.** None (small direct obstruction packet). A naive one-C band word (`A^{1002} C A^{597}`) does not shadow the end pattern because it contains only one C.

**Recommended next packet.** A band-safe certificate mechanism: either a data-chosen span/end-anchor test affordable in end regime (candidate heads / run exits only), or a proof that B2 is already listed by some existing band proposer row; both require a separate audited note.
