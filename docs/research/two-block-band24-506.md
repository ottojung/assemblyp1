# Two-block/end-pattern band `L < h < 2L` followup24: wrapping right-shift window `W'_14` of the two-C subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary for one named wrapping window class, with an explicit small-`k` fail-closed subcase); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`), [two-block-band3-506.md](two-block-band3-506.md) (other-C window `G_q = W'_0`), [two-block-band7-506.md](two-block-band7-506.md) (`W'_1`), [two-block-band8-506.md](two-block-band8-506.md) (`W'_2`), [two-block-band9-506.md](two-block-band9-506.md) (`W'_3`), [two-block-band10-506.md](two-block-band10-506.md) (`W'_4`), [two-block-band11-506.md](two-block-band11-506.md) (`W'_5`), [two-block-band12-506.md](two-block-band12-506.md) (`W'_6`), [two-block-band13-506.md](two-block-band13-506.md) (`W'_7`), [two-block-band15-506.md](two-block-band15-506.md) (`W'_15`), [two-block-band17-506.md](two-block-band17-506.md) (`W'_16`), [two-block-band18-506.md](two-block-band18-506.md) (`W'_8`), [two-block-band19-506.md](two-block-band19-506.md) (`W'_9`), [two-block-band20-506.md](two-block-band20-506.md) (`W'_10`), [two-block-band21-506.md](two-block-band21-506.md) (`W'_11`), [two-block-band22-506.md](two-block-band22-506.md) (`W'_12`), and [two-block-band23-506.md](two-block-band23-506.md) (`W'_13`). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band23-506.md](two-block-band23-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary and named gap

**Imported context.** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) let `y0=p-L+2`, `y2=h-L+1`, `r:=L-3-q`. Band3/7-13/15/17-23 cover `W'_u` for `u in {0..13,15,16}`.

**Named gap.** The wrapping right-shift window `W'_14 := S[y2+14, y2+14+lambda)` (wrapping fourteen positions past the end of `S_{p,q}`) is not covered by band2-13,15,17-23. This packet treats that concrete window. As at `u=13`, there is a small-`k` boundary: for `u=14`, `b_2(k_S(h)) <= u` is possible when `k_S(h) in {26,27,28,29}` (e.g. `L=400, h=520` gives `b_2==14`; `L=400, h=405` gives `b_2==13`), so the right-end-block anchor condition for `m_2` is not automatic.

## 2. The wrapping window `W'_14`

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `r=L-3-q`, `lambda=L-1`. Assume `r>=14` (i.e. `q <= L-17`) so that `W'_14` is defined.

**Lemma W14-shape.** [proved] `W'_14 = S[y2+14, y2+14+lambda) = A^{r-14} C A^q C A^{14}` (cyclic, wrapping fourteen positions), of length `lambda=r+q+2`. Its two `C` positions are `m_1 := r-14 = L-17-q` and `m_2 := lambda-15 = L-16`.

*Proof.* `y2+14+lambda = h+14`, so the window is `S[y2+14, h-1] + S[0,13]`. Since `S[y2, h-1]=G_q = A^r C A^q C` (band3 Lemma GFORM), removing the first fourteen `A`'s and appending `S[0,13]=A^{14}` gives `A^{r-14} C A^q C A^{14}`. The indices are `r-14` for the first `C` and `r-14+1+q = r+q-13 = L-16 = lambda-15` for the second. ∎

**Lemma W14-uniq.** [proved] If `p != q`, then `c(W'_14)=1`, with unique cyclic anchor `y2+14`.

*Proof.* `W'_14` contains the contiguous factor `C A^q C` at offset `m_1=r-14`. In `S_{p,q}` (with `p!=q`) the factor `C A^q C` occurs only starting at position `p` (the first `C` is followed by exactly `q` letters `A` and then `C`; the second is followed by `A^p C`, and `p!=q`). Therefore any anchor `y` satisfies `y+m_1 == p (mod h)`, hence `y = p-m_1 = p-r+14 = p-(L-3-q)+14 = h-L+1+14 = y2+14`. This anchor matches by Lemma W14-shape. ∎

## 3. End-pattern boundary for `W'_14`

Assume `p!=q` and `r>=14`.

### 3a. Main case `b_2 >= 15` (`m_2` in the right end block)

This is the regime analogous to band23's `b_2 >= u+1` condition. For `u=14` it means `b_2>=15` (equivalently `k>=30`, which holds for `h>=1008`; in particular for the `L=1000` band witnesses with `k>=31` and for `L=400,h=799` where `k=29` gives `b_2=14` -- so `L=400,h=799` is a small-`k` case here, while `L=1000` witnesses in the band have `k>=31` and `b_2>=15`).

**Lemma W14-end-anchors.** [proved] Assume `b_2 >= 15`. A cyclic anchor `y` of `E_k(W'_14)` must satisfy `y+m in {p,h-1}` for every `C` position `m` of `W'_14` that lies in the end-pattern position set `[0,b_1) union [lambda-b_2, lambda)`. In particular:

1. `m_2 = lambda-15` lies in the right end block whenever `b_2 >= 15`. Therefore the only possible anchors of `E_k(W'_14)` are `y2+14` and `y0+14`.
2. `m_1 = r-14` lies in the right end block iff `q <= b_2-16`; lies outside both end blocks iff `b_2-15 <= q <= L-17-b_1`; and lies in the left end block iff `q >= L-16-b_1`.

*Proof.* (1) `m_2=lambda-15 >= lambda-b_2` iff `b_2>=15`. A matching anchor must map `m_2` to a `C` of `S_{p,q}`: `y+m_2 = p (mod h)` gives `y=y0+14`, and `y+m_2 = h-1 (mod h)` gives `y=y2+14`. (2) `m_1 >= lambda-b_2` iff `L-17-q >= L-1-b_2` iff `q <= b_2-16`. `m_1 <= b_1-1` iff `L-17-q <= b_1-1` iff `q >= L-16-b_1`. The middle interval is the complement; it is non-empty under the stated bounds (e.g. `L=1000,k=31,b_1=16,b_2=15` gives `0 <= q <= 967`). ∎

**Proposition W14-EP (end-pattern boundary for `W'_14`, main case).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `p!=q`, `r=L-3-q >= 14`, `k=k_S(h)`, and assume `b_2(k) >= 15`. Then `c(W'_14)=1` and:

1. **(`cert-both-right`)** If `q <= b_2-16` (both `C`'s of `W'_14` lie in the right end block), then `c(E_k(W'_14))=1 = c(W'_14)`.
2. **(`cert-m1-left`)** If `q >= L-16-b_1` (`m_1` lies in the left end block, `m_2` in the right end block), then `c(E_k(W'_14))=1 = c(W'_14)`.
3. **(`obstruct-only-m2`)** If `b_2-15 <= q <= L-17-b_1` and `q >= 14` (only `m_2` lies in the end pattern, and the tail `A^{14}` is long enough to shadow), then `c(E_k(W'_14))=2`, with anchors exactly `{y0+14, y2+14}`.
4. **(`cert-tail-short`)** If `b_2-15 <= q <= L-17-b_1` and `q <= 13` (only `m_2` lies in the end pattern, but the tail is too short to shadow), then `c(E_k(W'_14))=1 = c(W'_14)`, with the single anchor `y2+14`.

In cases (1),(2),(4) the end pattern is a certificate for `W'_14` in the end-regime family `T_k^{D_end}(W'_14)`. In case (3) the end pattern is obstructed (fail-closed for the end pattern alone); whole-end-regime obstruction/certification is reported by finite check on named witnesses.

*Proof.* `c(W'_14)=1` is Lemma W14-uniq. By Lemma W14-end-anchors(1), possible anchors are only `y0+14,y2+14`; `y2+14` is the true anchor.

For `y0+14`: note `y0+14+m_2 = p` and `y0+14+m_1 = p-1-q`.

(1) Both `m_1,m_2` are in the right end block. The anchor `y0+14` maps `m_2` to `C` but maps `m_1` to `p-1-q`. Since `q <= L-3` in `B2fam`, we have `p-1-q >= p-L+2 = y0 >= 0` and `p-1-q <= p-1`; hence `p-1-q` lies in the first `A`-run and `S[y0+14+m_1]=A != W'_14[m_1]=C`. Therefore `y0+14` is not an anchor and `c(E_k(W'_14))=1`.

(2) Here `m_1` is in the left end block. Again `y0+14+m_1 = p-1-q` is in the first `A`-run, so `S[y0+14+m_1]=A != W'_14[m_1]=C`. Thus `y0+14` fails and `c(E_k(W'_14))=1`.

(3),(4) Here only `m_2` lies in the end pattern (and `m_1` lies outside both end blocks). Check `y0+14` on end-pattern positions.
- Left block `[0,b_1)`: `W'_14` is `A` on this block because `m_1 >= b_1`. Also `S[y0+14+j] = S[p-L+16+j]` is `A` for `j<=b_1-1` because `p-L+16+b_1-1 <= p-1` iff `b_1 <= L-16`, which holds (`b_1<=L/4+1/2 <= L-16` for `L>=400`).
- Right block `[lambda-b_2, m_2-1]`: values in `W'_14` are `A`. Their images under `y0+14` are `S[p + 15 - t]` for `j=lambda-t`, `t` from `15` up to `b_2`, i.e. `S[p+15-b_2 .. p-1]`, which lie in the first `A`-run (empty when `b_2==15`; otherwise `p+15-b_2 >= (L-1)+15-L/2 = L/2+14 >= 214` for `L>=400` and `p>=L-1`).
- Position `m_2`: `S[p]=C = W'_14[m_2]`.
- Tail `[m_2+1, lambda-1]` (length `14`): `W'_14[lambda-14..lambda-1]=A^{14}`, while `S[y0+14+lambda-14 .. y0+14+lambda-1] = S[p+1 .. p+14]`. This matches iff `q>=14` (since `S[p+i]` is `A` when `q>=i` and `S[p+1+q]=S[h-1]=C` when `q==i-1`, for `i=1..14`). Hence in case (3) (`q>=14`) the anchor `y0+14` holds, giving `c(E_k(W'_14))=2` with anchors `{y0+14,y2+14}`; in case (4) (`q<=13`) it fails, giving `c(E_k(W'_14))=1` with the single anchor `y2+14`. ∎

### 3b. Small-`k` case `b_2 <= 14` (`m_2` not in the right end block)

For `u=14` this occurs when `k_S(h) in {26,27,28,29}` (e.g. `L=400, h=520`, where `k=28,b_2=14`; or `L=400, h=405`, where `k=26,b_2=13`). Then `m_2=lambda-15 < lambda-b_2` (or `<=`), so `m_2` is not in the end pattern. The anchor reduction of Lemma W14-end-anchors(1) therefore does **not** apply: possible end-pattern anchors are not restricted to `{y0+14,y2+14}` by `m_2`.

[finite check] In the named small-`k` witnesses below (`L=400,h=520,q in {0,5}`, `b_2==14`; and `L=400,h=405,q in {0,5}`, `b_2==13`), `m_2` lies outside the right end block, so the end pattern is not constrained by `m_2` and is highly non-informative (`c(E_k(W'_14))` is 377/371 or 378/373 respectively, against `c(W'_14)=1`), while a contiguous `k`-mer certifies the window (`min contiguous k-mer count = 1`). The exhaustive `B2fam(400,520)` and `B2fam(400,405)` checks confirm `c(W'_14)=1` for all admissible `q` with `r>=14,p!=q` and record the structural `b_2<=14` case without claiming the §3a anchor formula. This small-`k` case is a fail-closed obstruction for the end pattern alone, not a whole-end-regime obstruction.

[open] A complete end-pattern / whole-end-regime boundary for `W'_14` in the `b_2<=14` regime (where `m_2` is outside the end pattern) is not proved here.

## 4. Concrete witnesses

All witnesses below have band `L<h<2L` and `u=14`.

| witness | L | h | q | k | b2 | case | `c(W'_14)` | `c(E_k(W'_14))` | min contiguous k-mer | end-pattern status |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---|
| w14-q0-both-right-k34 | 1000 | 1999 | 0 | 34 | 17 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w14-q1-both-right-boundary-k34 | 1000 | 1999 | 1 | 34 | 17 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w14-q2-tail-short-k34 | 1000 | 1999 | 2 | 34 | 17 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w14-q13-tail-short-boundary-k34 | 1000 | 1999 | 13 | 34 | 17 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w14-q14-shadow-boundary-k34 | 1000 | 1999 | 14 | 34 | 17 | (3) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |
| w14-shadowed-mid-k34 | 1000 | 1999 | 100 | 34 | 17 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w14-shadowed-B2q-k34 | 1000 | 1999 | 500 | 34 | 17 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w14-only-m2-upper-k34 | 1000 | 1999 | 966 | 34 | 17 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w14-m1-left-boundary-k34 | 1000 | 1999 | 967 | 34 | 17 | (2) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| w14-m1-left-upper-k34 | 1000 | 1999 | 983 | 34 | 17 | (2) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| w14-both-right-k33 | 1000 | 1600 | 0 | 33 | 16 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w14-tail-short-k33 | 1000 | 1600 | 1 | 33 | 16 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w14-tail-short-boundary-k33 | 1000 | 1600 | 13 | 33 | 16 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w14-shadow-k33-boundary | 1000 | 1600 | 14 | 33 | 16 | (3) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |
| w14-shadow-k33-mid | 1000 | 1600 | 100 | 33 | 16 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w14-only-m2-upper-k33 | 1000 | 1600 | 584 | 33 | 16 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness (upper q in range for h=1600) |
| w14-k31-b2eq15-tail-short | 1000 | 1200 | 0 | 31 | 15 | (4) cert-tail-short | 1 | 1 | 1 | certificate (`b2==u+1` boundary, tail too short to shadow) |
| w14-k31-tail-short | 1000 | 1200 | 1 | 31 | 15 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w14-k31-shadow-boundary | 1000 | 1200 | 14 | 31 | 15 | (3) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |
| w14-k31-only-m2-upper | 1000 | 1200 | 184 | 31 | 15 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness (upper q in range for h=1200) |
| w14-small-no-m2-b2eq14-L400h799-q0 | 400 | 799 | 0 | 29 | 14 | no-m2-endblock-mid | 1 | 768 | 1 | end pattern obstructed (`b2==u`, m2 outside end pattern); contiguous min 1 on this witness |
| w14-small-no-m2-b2eq14-L400h799-q13 | 400 | 799 | 13 | 29 | 14 | no-m2-endblock-mid | 1 | 742 | 1 | end pattern obstructed (`b2==u`, m2 outside end pattern); contiguous min 1 on this witness |
| w14-small-no-m2-b2eq14-q0 | 400 | 520 | 0 | 28 | 14 | no-m2-endblock-mid | 1 | 490 | 1 | end pattern obstructed (`b2==u`, m2 outside end pattern); contiguous min 1 on this witness |
| w14-small-no-m2-b2eq14-q5 | 400 | 520 | 5 | 28 | 14 | no-m2-endblock-mid | 1 | 480 | 1 | end pattern obstructed (`b2==u`, m2 outside end pattern); contiguous min 1 on this witness |
| w14-small-no-m2-b2eq13-q0 | 400 | 405 | 0 | 26 | 13 | no-m2-endblock-mid | 1 | 377 | 1 | end pattern obstructed (`b2<u`, m2 outside end pattern); contiguous min 1 on this witness |
| w14-small-no-m2-b2eq13-q5 | 400 | 405 | 5 | 26 | 13 | no-m2-endblock-mid | 1 | 367 | 1 | end pattern obstructed (`b2<u`, m2 outside end pattern); contiguous min 1 on this witness |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit words and confirms the boundary formulas / structural small-k conditions.

## 5. Consequence and boundary

[proved] For the main case `b_2(k_S(h)) >= 15`, Proposition W14-EP gives an exact end-pattern boundary for the concrete wrapping window `W'_14` of `B2fam(L,h)`: certified in cases (1),(2),(4), and shadowed exactly in case (3). This closes the named `u=14` wrapping gap at the end-pattern level in that regime.

[finite check] Named obstruction witnesses in case (3) have contiguous-k-mer minimum as reported in the table above; case (3) is not claimed whole-end-regime-obstructed in general. The case-(2) witnesses show that end-pattern certification can coexist with contiguous-k-mer obstruction on the same window. The small-`k` `b_2<=14` witnesses show end-pattern obstruction (`m_2` outside end pattern) with contiguous certification.

[open] This does not give a general contiguous-k-mer / whole-end-regime split for case (3) of `W'_14`, does not give a complete boundary for the `b_2<=14` regime (`m_2` outside end pattern), does not classify `W'_u` for other uncovered `u` (`u>=17`), does not settle `EA_k` or any span family outside `D_{end}`, does not decide `C_{506}` membership for the witnesses, and does not close the band or milestone 2.

## 6. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band24.py` (stdlib only) checks blocks A-C,L and exits 0. `--mutate` flips one checked claim per mutation-sensitive block and exits 1 when all are caught. Blocks:

- **[A]** Band/regime arithmetic: `Full(2L)` false for sampled `L`; `k_S` values for sampled `h,L`; band inequalities; `b_2==14==u` and `b_2==13<u` small-k boundaries and `b_2>=u+1` main-case witnesses.
- **[B]** Concrete witnesses (table above): `c(W'_14)`, `c(E_k)`, anchor set / structural case, shape, and finite contiguous-k-mer minimum.
- **[C]** Exhaustive boundary check over `B2fam(1000,1999)`, `B2fam(1000,1600)`, `B2fam(1000,1200)`, `B2fam(400,799)`, `B2fam(400,520)`, and `B2fam(400,405)` restricted to admissible `q` with `r>=14` and `p!=q`: for every such `q`, `c(W'_14)==1`; in the `b_2>=u+1` regime the case partition and `c(E_k(W'_14))` / anchors match Proposition W14-EP (including the tail-short split at `q==13/14`); in the `b_2<=u` regime structural no-`m_2`-in-end-pattern conditions are checked without claiming the §3a anchor formula.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, `C_{506}` membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 7. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band `L<h<2L` for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** For the wrapping right-shift window `W'_14 = A^{r-14} C A^q C A^{14}` (`r=L-3-q`, `u=14`) of `B2fam(L,h)`, when `p!=q` and `r>=14`, `c(W'_14)=1`. In the main case `b_2(k_S(h))>=15` (so `m_2` is in the right end block), the end pattern has the exact boundary: certificate when `q <= b_2-16` (both C's in the right end block), certificate when `q >= L-16-b_1` (`m_1` in the left end block), shadowed with anchors `{y0+14,y2+14}` when `b_2-15 <= q <= L-17-b_1` and `q>=14`, and certified by the tail-short split when `b_2-15 <= q <= L-17-b_1` and `q<=13` (Proposition W14-EP). In the small-`k` case `b_2<=14` (`k_S(h) in {26,27,28,29}`), `m_2` is outside the end pattern; named witnesses show end-pattern obstruction with contiguous-k-mer certification (finite check), and the §3a anchor formula is not claimed.
- **Epistemic class.** `[proved]` Lemmas W14-shape/W14-uniq/W14-end-anchors and Proposition W14-EP; `[imported]` Lemma B1/EPB/GFORM/C2 from cited notes; `[finite check]` witness counts and exhaustive `B2fam` checks in the verifier; `[open]` general whole-end-regime status of case (3), the `b_2<=14` small-k boundary, other uncovered `W'_u` (`u>=17`), anything outside this window family/parameter condition, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; `p!=q` for uniqueness/end-pattern anchor formula; `r>=14` for admissibility; Proposition W14-EP assumes `b_2>=15` (primitivity/`C_{506}` not claimed).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band24.py` (`OK`, exit 0; `--mutate` catches mutation-sensitive blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet records the exact boundary (including obstruction case 3, tail-short case 4, and the small-k `b_2<=14` end-pattern obstruction) rather than claiming completeness.
- **Recommended next packet.** Give the general contiguous-k-mer / whole-end-regime split for case (3) of `W'_14` in the `b_2>=15` regime, or extend the `W'_u` boundary to `u>=17` with the same `b_2>=u+1` / tail-short discipline, keeping it finite-checked and fail-closed.
- **Branch/commit.** `research/506-s51-two-block-band24-20270102` / see commit message.
