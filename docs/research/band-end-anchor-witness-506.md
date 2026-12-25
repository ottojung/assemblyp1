# Band `L < h < 2L`: a false XREP-2 candidate head with no end-anchored refutation (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `faa843a0f`. It builds on [band-end-anchor-506.md](band-end-anchor-506.md) (definition of `EA_k`, Lemmas EA-cost and EA-select, Proposition B2-EA), [band-two-block-506.md](band-two-block-506.md) (Lemma B1 and Witness B2), [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Lemma RF, (R3X), XREP-2 step (d3)), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (run classes, existence pattern `B_{phi,b}`, Lemma TB, events `(G_B)`), and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled `[proved]`, `[finite check]` or `[judgement]`; links are relative to `docs/research/`.

## Question

The note [band-end-anchor-506.md](band-end-anchor-506.md) introduced the end-anchored family `EA_k(W)` for XREP-2 candidate heads in the band `L < h < 2L` and asked (recommended next packet) to prove or refute end-anchored completeness for candidate heads, or to find a band candidate head with no end-anchored certificate or refutation. This note refutes the **refutation side**: it exhibits a band truth and a **false** candidate head `U` that XREP-2's run-exit existence test creates on the exact oracle (and on event `(G_B)`), yet every member of `EA_k(U)` has cyclic count at least `1` (and every contiguous `k`-mer of `U` also occurs). Thus `EA_k` cannot refute this false candidate head. Nothing is claimed about certificate completeness for occurring candidate heads, about the full-span family, or about any other mechanism.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 and [band-end-anchor-506.md](band-end-anchor-506.md) §0 [imported, audited]. `L >= 400`, `lambda = L - 1`, `H = 2^j L >= h`, `k = k(H) = min(klog(H), floor(L/2))`, `k_S = min(klog(h), floor(L/2))`, `b_1 = ceil(k/2)`, `b_2 = floor(k/2)`. A truth is a primitive circular word `S` over `{A,C,G,T}` of length `h > L`; `c(Q)` is the cyclic count of a pattern `Q` (anchors `y in Z_h` matching every point of `Q`). The order-`(L-1)` de Bruijn multigraph `G_S` has one vertex per occurring `(L-1)`-window and one edge per length-`L` window. `C_506(L)` is the class of primitive circular words of length `h >= L` whose own-length `L`-spectrum fibre is a singleton [imported: composition3-promise-506.md §1].

For a run class `P_j` of period `p_j` and phase `phi`, the two-block existence pattern `B_{phi,b}` (`b != P_j[phi+lambda]`) puts `P_j^inf[phi, phi+k)` on columns `0..k-1` and `P_j^inf[phi+lambda-k, phi+lambda) b` on columns `lambda-k..lambda` [imported: medium-and-dominant-runs-506.md §0]. In XREP-2 step (d3), a run vertex `F_{j,phi}` records a breaking arrow for `b` when XREP-RM's existence test passes (`y^ > 1/(2H)` on the `m_B` sample) and discovers the candidate head `U = F_{j,phi}[1,lambda) b` [imported: two-block-certificates-506.md §4.2 (d3)]. Under `(G_B)` every `B_{phi,b}` estimate is within `1/(4H)` of its frequency, so a pattern with count at least `1` passes the test; in particular it passes on the exact-estimate oracle.

For `k` and a `lambda`-window `W`, the end-anchored family of [band-end-anchor-506.md](band-end-anchor-506.md) §1 is

`EA_k(W) := { W|_{[s, s+b_1) union [lambda-b_2, lambda)} : 0 <= s <= lambda - k }`.

It has `lambda - k + 1` members; the member `s = 0` is the fixed end pattern of the end regime.

## 1. Witness

**Proposition W (false candidate head in the band with no end-anchored refutation).** [proved; exact finite check in verifier [A]-[C]] Let `L = 1000`, `lambda = 999`, `H_0 = 2L = 2000`, `k = k(H_0) = 34` (`b_1 = b_2 = 17`), `k_S = klog(1053) = 31`, and let `S` be the cyclic word

`S := A^{999} C A^{17} G A^{34} G`  (`h = 1053`).

Then:

1. `S` is primitive, `L < h < 2L` (so `H_0(h) = 2L` and the truth scale is end regime), and `S in C_506(1000)`: all `h = 1053` cyclic `L`-windows and all `h` cyclic `(L-1)`-windows are distinct, every vertex of `G_S` has in-degree and out-degree `1`, and the graph is the single cycle traversed by `S`, so its Euler circuit is unique up to rotation.
2. The run window `F = S[0, lambda) = A^{999}` occurs once, so class `A` is present. The true `C`-exit has `c(A^{999} C) = 1` and head `A^{998} C` has count `1`.
3. For `b = G`, `c(A^{999} G) = 0`, while the existence pattern `B_{0,G}` at `k = 34` has count `1`, attained at the unique anchor `x = 53`:
   positions `53..86` are `A^{34}` inside the long run `A^{999}`, and positions `x + lambda - k = 1018` through `1051` are `A^{34}` (the final run) followed by `G` at column `x + lambda = 1052`.
   Thus the existence test creates the candidate head

   `U := F[1, lambda) G = A^{998} G`

   with count `c(U) = 0`: every `G` of `S` is at position `1017` or `1052`, and the `998` letters preceding either contain the separator `C` at `999` (and, for `1052`, also the `G` at `1017`), so neither starts an occurrence of `A^{998} G`. Hence `U` is a **false** candidate head.
4. All contiguous `k`-mers of `U` occur: at `k = 34`, the distinct `k`-mers of `U` are `A^{34}` (count `967`) and `A^{33} G` (count `1`); at `k_S = 31`, they are `A^{31}` (count `973`) and `A^{30} G` (count `1`). The fixed end pattern of `U` (`s = 0` in `EA_k`, equivalently `D_end`) has count `2` at both `k = 34` and `k_S = 31`, with anchors `y = 19` and `y = 54`.
5. For every `s in [0, lambda - k] = [0, 965]`, the end-anchored pattern `Q_s := U|_{[s, s+17) union [982, 999)} in EA_k(U)` satisfies `c(Q_s) >= 1`. More precisely, the cyclic counts over the `966` offsets `s = 0..965` are `2` for `930` offsets and `1` for `36` offsets; there is no offset with count `0`. (For `k_S = 31`, `s = 0..968`, the analogous histogram is `933` twos and `36` ones, also with no zero.)

*Proof of (1)-(5).* Parts (1)-(4) are direct finite counts over the displayed word and are checked by exhaustive scan in verifier [B]. For (5), write `U = A^{998} G`. Since `s + 16 <= 965 + 16 = 981 < 998`, the left block of `Q_s` is always `A^{17}`; the right block at columns `982..998` is always `A^{16} G`. Thus an occurrence of `Q_s` anchored at `y` requires `S[y + 982 .. y + 998] = A^{16} G`. Because the only `G`s are at `1017` and `1052`, the only possible right-block anchors are

`y_1 = 1017 - 998 = 19`,  `y_2 = 1052 - 998 = 54`.

Both do satisfy the right block: at `y_1`, `S[1001..1016] = A^{16}` and `S[1017] = G`; at `y_2`, `S[1036..1051] = A^{16}` and `S[1052] = G` (the final `A`-run has length `34`). For the left block `A^{17}`:

* For `0 <= s <= 963`, `y_1 + s = 19 + s` and `y_1 + s + 16 = 35 + s <= 998`, so the whole left block lies in `S[0..998] = A^{999}`; hence `c(Q_s) >= 1` (via `y_1`).
* For `s in {964, 965}`, use `y_2`: `y_2 + s` is `1018` or `1019` and the block ends at `1034` or `1035`, inside the final run `S[1018..1051] = A^{34}`; the right block is the one checked above, so `c(Q_s) >= 1` (via `y_2`).

Thus every `Q_s` occurs at least once. (For `y_1`, `s = 964,965` block the separator `C` at `999`; `y_2` also matches some offsets with `s <= 963` (for example `s = 946`), but those offsets are already covered by `y_1`. No other right-block anchors exist.) The exact histograms were computed by the same anchor enumeration and cross-checked by full cyclic scanning in verifier [C]. ∎

[finite check] Verifier [B] checks primitivity, `S in C_506` data, `c(A^{999}C)=1`, `c(A^{999}G)=0`, `c(B_{0,G})=1` at `k=34` and `k_S=31`, `c(U)=0`, and all `k`-mer counts. Verifier [C] checks all `966` counts of `EA_k(U)`, the anchor set `{19,54}`, the histograms, and the fixed end-pattern counts.

## 2. Consequence for end-anchored refutation in the band

**Corollary EA-refute fails on U.** [proved, from Proposition W] In the band at `L = 1000`, the end-anchored family `EA_k` of [band-end-anchor-506.md](band-end-anchor-506.md) with `k = k(2L) = 34` is not a complete refutation family for XREP-2 candidate heads:

1. The false candidate head `U = A^{998} G` is created by XREP-2 step (d3) at the run vertex `F = A^{999}` for the letter `G`, since the existence pattern `B_{0,G}` has count `1` (and the estimate test passes on the exact oracle and on `(G_B)`).
2. `c(U) = 0`, so any refutation of `U` in the tested family would have to be a sub-pattern of `U` of count `0`.
3. Every contiguous `k`-mer of `U` has count at least `1`, and every `Q in EA_k(U)` has count at least `1` (Proposition W(4)-(5)). In particular the Lemma EA-select(2) test over `EA_k(U)` (minimise the estimated count) sees a minimum true count of `1`, not `0`, and no member is a refutation. The fixed end pattern (`s = 0`, the end-regime family `D_end`) likewise has count `2`.

Hence `U` is not refuted by `EA_k` (nor by `D_end`), and `S` fails clause `(R3X)` at the truth scale for the end-regime family: `c(B_{0,G}) >= 1`, `c(F G) = 0`, `c(U) = 0`, yet no `(k, d)`-pattern of `U` with `d = lambda` (or any `Q in EA_k(U)`) has count `0`. This is a concrete obstruction to using these end-anchored refutation tests as a complete refutation rule for candidate heads in the band.

[proved] The statement concerns refutation only. `U` is a false candidate head (`c(U) = 0`), so Proposition W says nothing about whether `EA_k` certifies every occurring candidate head; the true `C`-exit head `A^{998} C` is in fact certified by `EA_k` (its fixed end pattern has count `1`, computed in verifier [B]). No claim is made about the full-span family `D_full`, about any other proposer row, or about whether `S` lies in `H_X2` or in any other home class.

## 3. Scope and non-claims

* No claim that `EA_k` fails to certify occurring candidate heads; the witness is a false head obstructing refutation.
* No claim that the full-span two-block family fails to refute `U` (the full-span family is unaffordable in the band and is not tested here).
* No claim that `S` is outside every proposer row, nor that XREP-2 as a whole fails on `S`; only the end-anchored refutation mechanism is obstructed on an explicit candidate head.
* No lower bound, no closure of the band, and no milestone-2 completion claim.
* `k = 34` is the algorithm's block length at `H_0 = 2L = 2000`; the values at `k_S = 31` are recorded only to show the obstruction is not an artifact of the scale choice.

## 4. Verifier

[verify_506_band_end_anchor_witness.py](verify_506_band_end_anchor_witness.py) (standard library, `python3 -I docs/research/verify_506_band_end_anchor_witness.py`) prints `OK: verify_506_band_end_anchor_witness.py passed (A,B,C,L)` and exits `0`. `--mutate` changes one checked claim in each block, prints `[A] FAIL ...`, `[B] FAIL ...`, `[C] FAIL ...`, `[L] FAIL ...` and `MUTATE: caught 4/4 blocks`, and exits `1`.

Blocks:
- **[A]** Band arithmetic and exact `Full(2L)` failure; `k(2L)=34`, `k_S=31`, `(b_1,b_2)=(17,17)`.
- **[B]** Witness word: primitivity, singleton-spectrum data (`C_506`), true `C`-exit, false `G`-pass existence pattern, candidate head identity, `c(U)=0`, and `k`-mer counts at both `k` values.
- **[C]** All `EA_k(U)` counts, anchors `{19,54}`, histograms, fixed end pattern, and brute-force cross-checks.
- **[L]** Every relative link in this note resolves from `docs/research/`.

## Ledger

**Question.** Give an explicit band witness (or precise obstruction) for end-anchored completeness/refutation of XREP-2 candidate heads in `L < h < 2L`, as requested after [band-end-anchor-506.md](band-end-anchor-506.md), or exhibit a band candidate head with no end-anchored certificate/refutation.

**Result.** Proposition W: for `L = 1000`, `h = 1053`, `S = A^{999} C A^{17} G A^{34} G` (primitive, in `C_506(1000)`), the run window `F = A^{999}` creates the false candidate head `U = A^{998} G` from the existence pattern `B_{0,G}` of count `1`, with `c(U) = 0`; all contiguous `k`-mers of `U` occur and every pattern in `EA_k(U)` (`k = k(2L) = 34`) has cyclic count at least `1` (histogram `930` twos and `36` ones; no zero). Corollary: `EA_k` (and the fixed end pattern `D_end`) cannot refute this false candidate head in the band.

**Epistemic class.** Structural proof plus exact finite scans (`[proved]` for the counting implications; `[finite check]` for the listed counts, all reproduced by the verifier). No claim about occurring-head certificate completeness, full-span refutation, other proposers, or milestone completion.

**Assumptions.** Scope lock #506, exactly `epsilon = 1/20`; band `L < h < 2L`; definitions imported from [band-end-anchor-506.md](band-end-anchor-506.md), [band-two-block-506.md](band-two-block-506.md), [two-block-certificates-506.md](two-block-certificates-506.md), and [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md).

**Evidence.** [verify_506_band_end_anchor_witness.py](verify_506_band_end_anchor_witness.py) (`OK`, `--mutate` fails, blocks A/B/C/L).

**Failed approaches.** None in this small note; the witness was constructed by arranging two suffix anchors (`y=19`, `y=54`) whose left-block match ranges cover all offsets `s`, so no single shadow gap remains for `EA_k` to detect.

**Recommended next packet.** Separately settle certificate completeness for occurring candidate heads (the true-head direction) and/or determine whether a minimal marked refutation family beyond `EA_k` (for example, one additional block anchored at the run's start) can refute `U` within `O(nL)` band cost; no closure is claimed here.
