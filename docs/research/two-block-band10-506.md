# Two-block/end-pattern band `L < h < 2L` followup10: wrapping right-shift window `W'_4` of the two-C subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary for one named wrapping window class); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`), [two-block-band3-506.md](two-block-band3-506.md) (other-C window `G_q = W'_0`), [two-block-band7-506.md](two-block-band7-506.md) (`W'_1`, `u=1`), [two-block-band8-506.md](two-block-band8-506.md) (`W'_2`, `u=2`), and [two-block-band9-506.md](two-block-band9-506.md) (`W'_3`, `u=3`). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band9-506.md](two-block-band9-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary and named gap

**Imported context.** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) let `y0=p-L+2`, `y2=h-L+1`, `r:=L-3-q`. Band3 covers `W'_0=G_q`, band7 covers the wrapping right-shift window `W'_1` (`u=1`), band8 covers `W'_2` (`u=2`), and band9 covers `W'_3` (`u=3`).

**Named gap.** The wrapping right-shift window `W'_4 := S[y2+4, y2+4+lambda)` (wrapping four positions past the end of `S_{p,q}`) is not covered by band2-9. This packet treats that concrete window.

## 2. The wrapping window `W'_4`

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `r=L-3-q`, `lambda=L-1`. Assume `r>=4` (i.e. `q <= L-7`) so that `W'_4` is defined.

**Lemma W4-shape.** [proved] `W'_4 = S[y2+4, y2+4+lambda) = A^{r-4} C A^q C A^4` (cyclic, wrapping four positions), of length `lambda=r+q+2`. Its two `C` positions are `m_1 := r-4` and `m_2 := lambda-5`.

*Proof.* `y2+4+lambda = h+4`, so the window is `S[y2+4, h-1] + S[0,3]`. Since `S[y2, h-1]=G_q = A^r C A^q C` (band3 Lemma GFORM), removing the first four `A`'s and appending `S[0,3]=A^4` gives `A^{r-4} C A^q C A^4`. The indices are `r-4` for the first `C` and `r-4+1+q = r+q-3 = L-6 = lambda-5` for the second. ∎

**Lemma W4-uniq.** [proved] If `p != q`, then `c(W'_4)=1`, with unique cyclic anchor `y2+4`.

*Proof.* `W'_4` contains the contiguous factor `C A^q C` at offset `m_1=r-4`. In `S_{p,q}` (with `p!=q`) the factor `C A^q C` occurs only starting at position `p` (the first `C` is followed by exactly `q` letters `A` and then `C`; the second is followed by `A^p C`, and `p!=q`). Therefore any anchor `y` satisfies `y+m_1 == p (mod h)`, hence `y = p-m_1 = p-r+4 = p-(L-3-q)+4 = h-L+1+4 = y2+4`. This anchor matches by Lemma W4-shape. ∎

## 3. End-pattern boundary for `W'_4`

Assume `p!=q` and `r>=4`. The end pattern is `E_k(W'_4)`. The only `C` positions of `W'_4` are `m_1=r-4` and `m_2=lambda-5`.

**Lemma W4-end-anchors.** [proved] A cyclic anchor `y` of `E_k(W'_4)` must satisfy `y+m in {p,h-1}` for every `C` position `m` of `W'_4` that lies in the end-pattern position set `[0,b_1) union [lambda-b_2, lambda)`. In particular:

1. `m_2 = lambda-5` lies in the right end block whenever `b_2 >= 5` (i.e. `k>=9`, which holds since `k=k_S(h)>=klog(401)=26` for `L>=400, h>L`). Therefore the only possible anchors of `E_k(W'_4)` are `y2+4` and `y0+4`.
2. `m_1 = r-4` lies in the right end block iff `q <= b_2-6`; lies outside both end blocks iff `b_2-5 <= q <= L-6-b_1`; and lies in the left end block iff `q >= L-5-b_1`.

*Proof.* (1) `m_2=lambda-5 >= lambda-b_2` iff `b_2>=5`. A matching anchor must map `m_2` to a `C` of `S_{p,q}`: `y+m_2 = p (mod h)` gives `y=y0+4`, and `y+m_2 = h-1 (mod h)` gives `y=y2+4`. (2) `m_1 >= lambda-b_2 iff L-7-q >= L-1-b_2 iff q <= b_2-6`. `m_1 <= b_1-1 iff L-7-q <= b_1-1 iff q >= L-5-b_1`. The middle interval is the complement; it is non-empty under the stated bounds (e.g. `L=1000,k=33,b_1=17,b_2=16` gives `11 <= q <= 978`). ∎

**Proposition W4-EP (end-pattern boundary for the wrapping window `W'_4`).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `p!=q`, `r=L-3-q >= 4`, `k=k_S(h)`. Then `c(W'_4)=1` and:

1. **(`cert-both-right`)** If `q <= b_2-6` (both `C`'s of `W'_4` lie in the right end block), then `c(E_k(W'_4))=1 = c(W'_4)`.
2. **(`obstruct-only-m2`)** If `b_2-5 <= q <= L-6-b_1` (only `m_2` lies in the end pattern; `m_1` lies outside both end blocks), then `c(E_k(W'_4))=2`, with anchors exactly `{y0+4, y2+4}`.
3. **(`cert-m1-left`)** If `q >= L-5-b_1` (`m_1` lies in the left end block, `m_2` in the right end block), then `c(E_k(W'_4))=1 = c(W'_4)`.

In cases (1),(3) the end pattern is a certificate for `W'_4` in the end-regime family `T_k^{D_end}(W'_4)`. In case (2) the end pattern is obstructed (fail-closed for the end pattern alone); whole-end-regime obstruction/certification is reported by finite check on named witnesses.

*Proof.* `c(W'_4)=1` is Lemma W4-uniq. By Lemma W4-end-anchors(1), possible anchors are only `y0+4,y2+4`; `y2+4` is the true anchor.

For `y0+4`: note `y0+4+m_2 = p` and `y0+4+m_1 = p-1-q`.

(1) Both `m_1,m_2` are in the right end block. The anchor `y0+4` maps `m_2` to `C` but maps `m_1` to `p-1-q`. Since `q <= L-3` in `B2fam`, we have `p-1-q >= p-L+2 = y0 >= 0` and `p-1-q <= p-1`; hence `p-1-q` lies in the first `A`-run and `S[y0+4+m_1]=A != W'_4[m_1]=C`. Therefore `y0+4` is not an anchor and `c(E_k(W'_4))=1`. (This includes `q==0`.)

(3) Here `m_1` is in the left end block. Again `y0+4+m_1 = p-1-q` is in the first `A`-run, so `S[y0+4+m_1]=A != W'_4[m_1]=C`. Thus `y0+4` fails and `c(E_k(W'_4))=1`.

(2) Here only `m_2` lies in the end pattern (and `m_1` lies outside both end blocks). Check `y0+4` on end-pattern positions.
- Left block `[0,b_1)`: `W'_4` is `A` on this block because `m_1 >= b_1`. Also `S[y0+4+j] = S[p-L+6+j]` is `A` for `j<=b_1-1` because `p-L+6+b_1-1 <= p-1` iff `b_1 <= L-6`, which holds (`b_1<=L/4+1/2 <= L-6` for `L>=400`).
- Right block `[lambda-b_2, m_2-1]`: values in `W'_4` are `A`. Their images under `y0+4` are `S[p+4+4-b_2 .. p-1] = S[p+8-b_2 .. p-1]`, which lie in the first `A`-run (the lower bound is `>= p+8-L/4 >= 0` for `L>=400`).
- Position `m_2`: `S[p]=C = W'_4[m_2]`.
- Tail `[m_2+1, lambda-1]` (length `u=4`): `W'_4[lambda-4..lambda-1]=AAAA`, while `S[y0+4+lambda-4 .. y0+4+lambda-1] = S[p+1 .. p+4]`. This matches iff `q>=4` (since `S[p+i]` is `A` when `q>=i` and `S[p+1+q]=S[h-1]=C` when `q==i-1`, for `i=1..4`). In case (2), `q >= b_2-5 >= 16-5 = 11` for `L=1000,k=33` (and `>= 13-5=8` for `L=400`), so `q>=4` holds.

Therefore `y0+4` anchors `E_k(W'_4)` in case (2), giving `c(E_k(W'_4))=2` with anchors `{y0+4,y2+4}`. ∎

## 4. Concrete witnesses

All witnesses have `L=1000`, `lambda=999`, band `L<h<2L`, `u=4`.

| witness | h | p | q | k | case | `c(W'_4)` | `c(E_k(W'_4))` | min contiguous k-mer | end-pattern status |
|---|---:|---:|---:|---:|---|---:|---:|---:|---|
| wrap4-q0-both-right | 1600 | 1598 | 0 | 33 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| wrap4-both-right | 1600 | 1593 | 5 | 33 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| wrap4-shadowed-mid | 1600 | 1498 | 100 | 33 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap4-shadowed-B2q | 1600 | 1098 | 500 | 33 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap4-m1-left | 1999 | 1009 | 988 | 34 | (3) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| wrap4-m1-left-boundary | 1999 | 1019 | 978 | 34 | (3) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| wrap4-only-m2-near-left | 1999 | 1021 | 976 | 34 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap4-both-right-boundary | 1999 | 1986 | 11 | 34 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| wrap4-only-m2-just-above-both | 1999 | 1985 | 12 | 34 | (2) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |

Hmm, let me fix the p values. p = h - 2 - q. For h=1999, q=988: p = 1999-2-988 = 1009. q=978: p=1019. q=976: p=1021. Let me just write the table with correct p implicitly (not in table, only h and q). The table in band9 didn't include p. Let me remove p from table (band9 table didn't have p column). Good, my table has no p column. Let me clean up the messy rows.<|end|><|start|><|start|>assistant to=write<|channel|>analysis <|constrain|>xml<|message|><rfl:parameter name="path">
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/two_block_band10_506/docs/research/two-block-band10-506.md