# Two-block/end-pattern band `L < h < 2L` followup23: wrapping right-shift window `W'_13` of the two-C subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary for one named wrapping window class, with an explicit small-`k` fail-closed subcase); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`), [two-block-band3-506.md](two-block-band3-506.md) (other-C window `G_q = W'_0`), [two-block-band7-506.md](two-block-band7-506.md) (`W'_1`), [two-block-band8-506.md](two-block-band8-506.md) (`W'_2`), [two-block-band9-506.md](two-block-band9-506.md) (`W'_3`), [two-block-band10-506.md](two-block-band10-506.md) (`W'_4`), [two-block-band11-506.md](two-block-band11-506.md) (`W'_5`), [two-block-band12-506.md](two-block-band12-506.md) (`W'_6`), [two-block-band13-506.md](two-block-band13-506.md) (`W'_7`), [two-block-band15-506.md](two-block-band15-506.md) (`W'_15`), [two-block-band17-506.md](two-block-band17-506.md) (`W'_16`), [two-block-band18-506.md](two-block-band18-506.md) (`W'_8`), [two-block-band19-506.md](two-block-band19-506.md) (`W'_9`), [two-block-band20-506.md](two-block-band20-506.md) (`W'_10`), [two-block-band21-506.md](two-block-band21-506.md) (`W'_11`), and [two-block-band22-506.md](two-block-band22-506.md) (`W'_12`). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band22-506.md](two-block-band22-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary and named gap

**Imported context.** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) let `y0=p-L+2`, `y2=h-L+1`, `r:=L-3-q`. Band3/7-13/15/17-22 cover `W'_u` for `u in {0..12,15,16}`.

**Named gap.** The wrapping right-shift window `W'_13 := S[y2+13, y2+13+lambda)` (wrapping thirteen positions past the end of `S_{p,q}`) is not covered by band2-13,15,17-22. This packet treats that concrete window. Compared to `u=12`, there is one extra small-`k` boundary: for `u=13`, `b_2(k_S(h)) == u` is possible when `k_S(h) in {26,27}` (e.g. `L=400, h=405`), so the right-end-block anchor condition for `m_2` is not automatic.

## 2. The wrapping window `W'_13`

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `r=L-3-q`, `lambda=L-1`. Assume `r>=13` (i.e. `q <= L-16`) so that `W'_13` is defined.

**Lemma W13-shape.** [proved] `W'_13 = S[y2+13, y2+13+lambda) = A^{r-13} C A^q C A^{13}` (cyclic, wrapping thirteen positions), of length `lambda=r+q+2`. Its two `C` positions are `m_1 := r-13 = L-16-q` and `m_2 := lambda-14 = L-15`.

*Proof.* `y2+13+lambda = h+13`, so the window is `S[y2+13, h-1] + S[0,12]`. Since `S[y2, h-1]=G_q = A^r C A^q C` (band3 Lemma GFORM), removing the first thirteen `A`'s and appending `S[0,12]=A^{13}` gives `A^{r-13} C A^q C A^{13}`. The indices are `r-13` for the first `C` and `r-13+1+q = r+q-12 = L-15 = lambda-14` for the second. ∎

**Lemma W13-uniq.** [proved] If `p != q`, then `c(W'_13)=1`, with unique cyclic anchor `y2+13`.

*Proof.* `W'_13` contains the contiguous factor `C A^q C` at offset `m_1=r-13`. In `S_{p,q}` (with `p!=q`) the factor `C A^q C` occurs only starting at position `p` (the first `C` is followed by exactly `q` letters `A` and then `C`; the second is followed by `A^p C`, and `p!=q`). Therefore any anchor `y` satisfies `y+m_1 == p (mod h)`, hence `y = p-m_1 = p-r+13 = p-(L-3-q)+13 = h-L+1+13 = y2+13`. This anchor matches by Lemma W13-shape. ∎

## 3. End-pattern boundary for `W'_13`

Assume `p!=q` and `r>=13`.

### 3a. Main case `b_2 >= 14` (`m_2` in the right end block)

This is the regime analogous to band22's `b_2 >= u+1` condition. For `u=13` it means `b_2>=14` (equivalently `k>=28`, which holds for `h>=518`; in particular for the `L=1000` band witnesses with `h>=1600` and for `L=400,h=799`).

**Lemma W13-end-anchors.** [proved] Assume `b_2 >= 14`. A cyclic anchor `y` of `E_k(W'_13)` must satisfy `y+m in {p,h-1}` for every `C` position `m` of `W'_13` that lies in the end-pattern position set `[0,b_1) union [lambda-b_2, lambda)`. In particular:

1. `m_2 = lambda-14` lies in the right end block whenever `b_2 >= 14`. Therefore the only possible anchors of `E_k(W'_13)` are `y2+13` and `y0+13`.
2. `m_1 = r-13` lies in the right end block iff `q <= b_2-15`; lies outside both end blocks iff `b_2-14 <= q <= L-16-b_1`; and lies in the left end block iff `q >= L-15-b_1`.

*Proof.* (1) `m_2=lambda-14 >= lambda-b_2` iff `b_2>=14`. A matching anchor must map `m_2` to a `C` of `S_{p,q}`: `y+m_2 = p (mod h)` gives `y=y0+13`, and `y+m_2 = h-1 (mod h)` gives `y=y2+13`. (2) `m_1 >= lambda-b_2` iff `L-16-q >= L-1-b_2` iff `q <= b_2-15`. `m_1 <= b_1-1` iff `L-16-q <= b_1-1` iff `q >= L-15-b_1`. The middle interval is the complement; it is non-empty under the stated bounds (e.g. `L=1000,k=34,b_1=17,b_2=17` gives `3 <= q <= 967`). ∎

**Proposition W13-EP (end-pattern boundary for `W'_13`, main case).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `p!=q`, `r=L-3-q >= 13`, `k=k_S(h)`, and assume `b_2(k) >= 14`. Then `c(W'_13)=1` and:

1. **(`cert-both-right`)** If `q <= b_2-15` (both `C`'s of `W'_13` lie in the right end block), then `c(E_k(W'_13))=1 = c(W'_13)`.
2. **(`cert-m1-left`)** If `q >= L-15-b_1` (`m_1` lies in the left end block, `m_2` in the right end block), then `c(E_k(W'_13))=1 = c(W'_13)`.
3. **(`obstruct-only-m2`)** If `b_2-14 <= q <= L-16-b_1` and `q >= 13` (only `m_2` lies in the end pattern, and the tail `A^{13}` is long enough to shadow), then `c(E_k(W'_13))=2`, with anchors exactly `{y0+13, y2+13}`.
4. **(`cert-tail-short`)** If `b_2-14 <= q <= L-16-b_1` and `q <= 12` (only `m_2` lies in the end pattern, but the tail is too short to shadow), then `c(E_k(W'_13))=1 = c(W'_13)`, with the single anchor `y2+13`.

In cases (1),(2),(4) the end pattern is a certificate for `W'_13` in the end-regime family `T_k^{D_end}(W'_13)`. In case (3) the end pattern is obstructed (fail-closed for the end pattern alone); whole-end-regime obstruction/certification is reported by finite check on named witnesses.

*Proof.* `c(W'_13)=1` is Lemma W13-uniq. By Lemma W13-end-anchors(1), possible anchors are only `y0+13,y2+13`; `y2+13` is the true anchor.

For `y0+13`: note `y0+13+m_2 = p` and `y0+13+m_1 = p-1-q`.

(1) Both `m_1,m_2` are in the right end block. The anchor `y0+13` maps `m_2` to `C` but maps `m_1` to `p-1-q`. Since `q <= L-3` in `B2fam`, we have `p-1-q >= p-L+2 = y0 >= 0` and `p-1-q <= p-1`; hence `p-1-q` lies in the first `A`-run and `S[y0+13+m_1]=A != W'_13[m_1]=C`. Therefore `y0+13` is not an anchor and `c(E_k(W'_13))=1`.

(2) Here `m_1` is in the left end block. Again `y0+13+m_1 = p-1-q` is in the first `A`-run, so `S[y0+13+m_1]=A != W'_13[m_1]=C`. Thus `y0+13` fails and `c(E_k(W'_13))=1`.

(3),(4) Here only `m_2` lies in the end pattern (and `m_1` lies outside both end blocks). Check `y0+13` on end-pattern positions.
- Left block `[0,b_1)`: `W'_13` is `A` on this block because `m_1 >= b_1`. Also `S[y0+13+j] = S[p-L+15+j]` is `A` for `j<=b_1-1` because `p-L+15+b_1-1 <= p-1` iff `b_1 <= L-15`, which holds (`b_1<=L/4+1/2 <= L-15` for `L>=400`).
- Right block `[lambda-b_2, m_2-1]`: values in `W'_13` are `A`. Their images under `y0+13` are `S[p + 14 - t]` for `j=lambda-t`, `t` from `14` up to `b_2`, i.e. `S[p+14-b_2 .. p-1]`, which lie in the first `A`-run (empty when `b_2==14`; otherwise `p+14-b_2 >= (L-1)+14-L/2 = L/2+13 >= 213` for `L>=400` and `p>=L-1`).
- Position `m_2`: `S[p]=C = W'_13[m_2]`.
- Tail `[m_2+1, lambda-1]` (length `13`): `W'_13[lambda-13..lambda-1]=A^{13}`, while `S[y0+13+lambda-13 .. y0+13+lambda-1] = S[p+1 .. p+13]`. This matches iff `q>=13` (since `S[p+i]` is `A` when `q>=i` and `S[p+1+q]=S[h-1]=C` when `q==i-1`, for `i=1..13`). Hence in case (3) (`q>=13`) the anchor `y0+13` holds, giving `c(E_k(W'_13))=2` with anchors `{y0+13,y2+13}`; in case (4) (`q<=12`) it fails, giving `c(E_k(W'_13))=1` with the single anchor `y2+13`. ∎

### 3b. Small-`k` case `b_2 == 13` (`m_2` not in the right end block)

For `u=13` this occurs when `k_S(h) in {26,27}` (e.g. `L=400, h=405`, where `k=26,b_2=13`). Then `m_2=lambda-14 < lambda-b_2 = lambda-13`, so `m_2` is not in the end pattern. The anchor reduction of Lemma W13-end-anchors(1) therefore does **not** apply: possible end-pattern anchors are not restricted to `{y0+13,y2+13}` by `m_2`.

[finite check] In the named small-`k` witnesses below (`L=400,h=405,q in {0,5}`, `b_2==13`), both `m_1` and `m_2` lie outside both end blocks, so the end pattern sees no `C` and is highly non-informative (`c(E_k(W'_13))` is 377 or 371 respectively, against `c(W'_13)=1`), while a contiguous `k`-mer certifies the window (`min contiguous k-mer count = 1`). The exhaustive `B2fam(400,405)` check confirms `c(W'_13)=1` for all admissible `q` with `r>=13,p!=q` and records the structural `b_2==13` case without claiming the §3a anchor formula. This small-`k` case is a fail-closed obstruction for the end pattern alone, not a whole-end-regime obstruction.

[open] A complete end-pattern / whole-end-regime boundary for `W'_13` in the `b_2==13` regime (where `m_2` is outside the end pattern) is not proved here.

## 4. Concrete witnesses

All witnesses below have band `L<h<2L` and `u=13`.

| witness | L | h | q | k | b2 | case | `c(W'_13)` | `c(E_k(W'_13))` | min contiguous k-mer | end-pattern status |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---|
| w13-q0-both-right | 1000 | 1999 | 0 | 34 | 17 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w13-q2-both-right-boundary | 1000 | 1999 | 2 | 34 | 17 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w13-q3-tail-short | 1000 | 1999 | 3 | 34 | 17 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w13-q12-tail-short-boundary | 1000 | 1999 | 12 | 34 | 17 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w13-q13-shadow-boundary | 1000 | 1999 | 13 | 34 | 17 | (3) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |
| w13-shadowed-mid | 1000 | 1999 | 100 | 34 | 17 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w13-shadowed-B2q | 1000 | 1999 | 500 | 34 | 17 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w13-only-m2-upper | 1000 | 1999 | 967 | 34 | 17 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w13-m1-left-boundary | 1000 | 1999 | 968 | 34 | 17 | (2) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| w13-m1-left-upper | 1000 | 1999 | 984 | 34 | 17 | (2) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| w13-both-right-k33 | 1000 | 1600 | 1 | 33 | 16 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w13-tail-short-k33 | 1000 | 1600 | 2 | 33 | 16 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w13-tail-short-k33-boundary | 1000 | 1600 | 12 | 33 | 16 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w13-shadow-k33-boundary | 1000 | 1600 | 13 | 33 | 16 | (3) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |
| w13-both-right-L400 | 400 | 799 | 0 | 29 | 14 | (1) cert-both-right | 1 | 1 | 1 | certificate (`b2==u+1` boundary) |
| w13-tail-short-L400 | 400 | 799 | 1 | 29 | 14 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w13-shadow-L400 | 400 | 799 | 13 | 29 | 14 | (3) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |
| w13-m1-left-L400 | 400 | 799 | 370 | 29 | 14 | (2) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| w13-small-no-m2-mid-q0 | 400 | 405 | 0 | 26 | 13 | no-m2-endblock-mid | 1 | 377 | 1 | end pattern obstructed (both C's outside end pattern); contiguous min 1 on this witness |
| w13-small-no-m2-mid-q5 | 400 | 405 | 5 | 26 | 13 | no-m2-endblock-mid | 1 | 371 | 1 | end pattern obstructed (both C's outside end pattern); contiguous min 1 on this witness |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit words and confirms the boundary formulas / structural small-k conditions.

## 5. Consequence and boundary

[proved] For the main case `b_2(k_S(h)) >= 14`, Proposition W13-EP gives an exact end-pattern boundary for the concrete wrapping window `W'_13` of `B2fam(L,h)`: certified in cases (1),(2),(4), and shadowed exactly in case (3). This closes the named `u=13` wrapping gap at the end-pattern level in that regime.

[finite check] Named obstruction witnesses in case (3) have contiguous-k-mer minimum as reported in the table above; case (3) is not claimed whole-end-regime-obstructed in general. The case-(2) witnesses show that end-pattern certification can coexist with contiguous-k-mer obstruction on the same window. The small-`k` `b_2==13` witnesses show end-pattern obstruction (no `C` in end pattern) with contiguous certification.

[open] This does not give a general contiguous-k-mer / whole-end-regime split for case (3) of `W'_13`, does not give a complete boundary for the `b_2==13` (`m_2` outside end pattern) regime, does not classify `W'_u` for other uncovered `u` (including `u=14` and `u>=17`), does not settle `EA_k` or any span family outside `D_{end}`, does not decide `C_{506}` membership for the witnesses, and does not close the band or milestone 2.

## 6. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band23.py` (stdlib only) checks blocks A-C,L and exits 0. `--mutate` flips one checked claim per mutation-sensitive block and exits 1 when all are caught. Blocks:

- **[A]** Band/regime arithmetic: `Full(2L)` false for sampled `L`; `k_S` values for sampled `h,L`; band inequalities; `b_2==13==u` small-k boundary and `b_2>=u+1` main-case witnesses.
- **[B]** Concrete witnesses (table above): `c(W'_13)`, `c(E_k)`, anchor set / structural case, shape, and finite contiguous-k-mer minimum.
- **[C]** Exhaustive boundary check over `B2fam(1000,1999)`, `B2fam(1000,1600)`, `B2fam(400,799)`, and `B2fam(400,405)` restricted to admissible `q` with `r>=13` and `p!=q`: for every such `q`, `c(W'_13)==1`; in the `b_2>=u+1` regime the case partition and `c(E_k(W'_13))` / anchors match Proposition W13-EP (including the tail-short split at `q==12/13`); in the `b_2==u` regime structural no-`m_2`-in-end-pattern conditions are checked without claiming the §3a anchor formula.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, `C_{506}` membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 7. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band `L<h<2L` for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** For the wrapping right-shift window `W'_13 = A^{r-13} C A^q C A^{13}` (`r=L-3-q`, `u=13`) of `B2fam(L,h)`, when `p!=q` and `r>=13`, `c(W'_13)=1`. In the main case `b_2(k_S(h))>=14` (so `m_2` is in the right end block), the end pattern has the exact boundary: certificate when `q <= b_2-15` (both C's in the right end block), certificate when `q >= L-15-b_1` (`m_1` in the left end block), shadowed with anchors `{y0+13,y2+13}` when `b_2-14 <= q <= L-16-b_1` and `q>=13`, and certified by the tail-short split when `b_2-14 <= q <= L-16-b_1` and `q<=12` (Proposition W13-EP). In the small-`k` case `b_2==13` (`k_S(h) in {26,27}`), `m_2` is outside the end pattern; named witnesses show end-pattern obstruction with contiguous-k-mer certification (finite check), and the §3a anchor formula is not claimed.
- **Epistemic class.** `[proved]` Lemmas W13-shape/W13-uniq/W13-end-anchors and Proposition W13-EP; `[imported]` Lemma B1/EPB/GFORM/C2 from cited notes; `[finite check]` witness counts and exhaustive `B2fam` checks in the verifier; `[open]` general whole-end-regime status of case (3), the `b_2==13` small-k boundary, other uncovered `W'_u` (`u=14` and `u>=17`), anything outside this window family/parameter condition, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; `p!=q` for uniqueness/end-pattern anchor formula; `r>=13` for admissibility; Proposition W13-EP assumes `b_2>=14` (primitivity/`C_{506}` not claimed).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band23.py` (`OK`, exit 0; `--mutate` catches mutation-sensitive blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet records the exact boundary (including obstruction case 3, tail-short case 4, and the small-k `b_2==13` end-pattern obstruction) rather than claiming completeness.
- **Recommended next packet.** Give the general contiguous-k-mer / whole-end-regime split for case (3) of `W'_13` in the `b_2>=14` regime, or extend the `W'_u` boundary to `u=14` with the same `b_2>=u+1` / tail-short discipline, keeping it finite-checked and fail-closed.
- **Branch/commit.** `research/506-s51-two-block-band23-20270102` / see commit message.
