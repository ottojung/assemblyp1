# Two-block/end-pattern band `L < h < 2L` followup20: wrapping right-shift window `W'_10` of the two-C subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary for one named wrapping window class); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`), [two-block-band3-506.md](two-block-band3-506.md) (other-C window `G_q = W'_0`), [two-block-band7-506.md](two-block-band7-506.md) (`W'_1`, `u=1`), [two-block-band8-506.md](two-block-band8-506.md) (`W'_2`, `u=2`), [two-block-band9-506.md](two-block-band9-506.md) (`W'_3`, `u=3`), [two-block-band10-506.md](two-block-band10-506.md) (`W'_4`, `u=4`), [two-block-band11-506.md](two-block-band11-506.md) (`W'_5`, `u=5`), [two-block-band12-506.md](two-block-band12-506.md) (`W'_6`, `u=6`), [two-block-band13-506.md](two-block-band13-506.md) (`W'_7`, `u=7`), [two-block-band15-506.md](two-block-band15-506.md) (`W'_15`, `u=15`), [two-block-band17-506.md](two-block-band17-506.md) (`W'_16`, `u=16`), [two-block-band18-506.md](two-block-band18-506.md) (`W'_8`, `u=8`), and [two-block-band19-506.md](two-block-band19-506.md) (`W'_9`, `u=9`). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band19-506.md](two-block-band19-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary and named gap

**Imported context.** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) let `y0=p-L+2`, `y2=h-L+1`, `r:=L-3-q`. Band3 covers `W'_0=G_q`, band7 covers `W'_1` (`u=1`), band8 covers `W'_2` (`u=2`), band9 covers `W'_3` (`u=3`), band10 covers `W'_4` (`u=4`), band11 covers `W'_5` (`u=5`), band12 covers `W'_6` (`u=6`), band13 covers `W'_7` (`u=7`), band18 covers `W'_8` (`u=8`), band19 covers `W'_9` (`u=9`), band15 covers `W'_15` (`u=15`), and band17 covers `W'_16` (`u=16`).

**Named gap.** The wrapping right-shift window `W'_10 := S[y2+10, y2+10+lambda)` (wrapping ten positions past the end of `S_{p,q}`) is not covered by band2-13,15,17-19. This packet treats that concrete window. As at `u=8,9`, the middle case (`m_1` outside both end blocks) splits into a shadowed subcase and a tail-short certified subcase, depending on whether `q >= 10`.

## 2. The wrapping window `W'_10`

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `r=L-3-q`, `lambda=L-1`. Assume `r>=10` (i.e. `q <= L-13`) so that `W'_10` is defined.

**Lemma W10-shape.** [proved] `W'_10 = S[y2+10, y2+10+lambda) = A^{r-10} C A^q C A^{10}` (cyclic, wrapping ten positions), of length `lambda=r+q+2`. Its two `C` positions are `m_1 := r-10 = L-13-q` and `m_2 := lambda-11 = L-12`.

*Proof.* `y2+10+lambda = h+10`, so the window is `S[y2+10, h-1] + S[0,9]`. Since `S[y2, h-1]=G_q = A^r C A^q C` (band3 Lemma GFORM), removing the first ten `A`'s and appending `S[0,9]=A^{10}` gives `A^{r-10} C A^q C A^{10}`. The indices are `r-10` for the first `C` and `r-10+1+q = r+q-9 = L-12 = lambda-11` for the second. ∎

**Lemma W10-uniq.** [proved] If `p != q`, then `c(W'_10)=1`, with unique cyclic anchor `y2+10`.

*Proof.* `W'_10` contains the contiguous factor `C A^q C` at offset `m_1=r-10`. In `S_{p,q}` (with `p!=q`) the factor `C A^q C` occurs only starting at position `p` (the first `C` is followed by exactly `q` letters `A` and then `C`; the second is followed by `A^p C`, and `p!=q`). Therefore any anchor `y` satisfies `y+m_1 == p (mod h)`, hence `y = p-m_1 = p-r+10 = p-(L-3-q)+10 = h-L+1+10 = y2+10`. This anchor matches by Lemma W10-shape. ∎

## 3. End-pattern boundary for `W'_10`

Assume `p!=q` and `r>=10`. The end pattern is `E_k(W'_10)`. The only `C` positions of `W'_10` are `m_1=r-10` and `m_2=lambda-11`.

**Lemma W10-end-anchors.** [proved] A cyclic anchor `y` of `E_k(W'_10)` must satisfy `y+m in {p,h-1}` for every `C` position `m` of `W'_10` that lies in the end-pattern position set `[0,b_1) union [lambda-b_2, lambda)`. In particular:

1. `m_2 = lambda-11` lies in the right end block whenever `b_2 >= 11` (i.e. `k>=22`, which holds since `k=k_S(h)>=klog(401)=26` for `L>=400, h>L`). Therefore the only possible anchors of `E_k(W'_10)` are `y2+10` and `y0+10`.
2. `m_1 = r-10` lies in the right end block iff `q <= b_2-12`; lies outside both end blocks iff `b_2-11 <= q <= L-13-b_1`; and lies in the left end block iff `q >= L-12-b_1`.

*Proof.* (1) `m_2=lambda-11 >= lambda-b_2` iff `b_2>=11`. A matching anchor must map `m_2` to a `C` of `S_{p,q}`: `y+m_2 = p (mod h)` gives `y=y0+10`, and `y+m_2 = h-1 (mod h)` gives `y=y2+10`. (2) `m_1 >= lambda-b_2` iff `L-13-q >= L-1-b_2` iff `q <= b_2-12`. `m_1 <= b_1-1` iff `L-13-q <= b_1-1` iff `q >= L-12-b_1`. The middle interval is the complement; it is non-empty under the stated bounds (e.g. `L=1000,k=34,b_1=17,b_2=17` gives `6 <= q <= 970`). ∎

**Proposition W10-EP (end-pattern boundary for the wrapping window `W'_10`).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `p!=q`, `r=L-3-q >= 10`, `k=k_S(h)`. Then `c(W'_10)=1` and:

1. **(`cert-both-right`)** If `q <= b_2-12` (both `C`'s of `W'_10` lie in the right end block), then `c(E_k(W'_10))=1 = c(W'_10)`.
2. **(`cert-m1-left`)** If `q >= L-12-b_1` (`m_1` lies in the left end block, `m_2` in the right end block), then `c(E_k(W'_10))=1 = c(W'_10)`.
3. **(`obstruct-only-m2`)** If `b_2-11 <= q <= L-13-b_1` and `q >= 10` (only `m_2` lies in the end pattern, and the tail `A^{10}` is long enough to shadow), then `c(E_k(W'_10))=2`, with anchors exactly `{y0+10, y2+10}`.
4. **(`cert-tail-short`)** If `b_2-11 <= q <= L-13-b_1` and `q <= 9` (only `m_2` lies in the end pattern, but the tail is too short to shadow), then `c(E_k(W'_10))=1 = c(W'_10)`, with the single anchor `y2+10`.

In cases (1),(2),(4) the end pattern is a certificate for `W'_10` in the end-regime family `T_k^{D_end}(W'_10)`. In case (3) the end pattern is obstructed (fail-closed for the end pattern alone); whole-end-regime obstruction/certification is reported by finite check on named witnesses.

*Proof.* `c(W'_10)=1` is Lemma W10-uniq. By Lemma W10-end-anchors(1), possible anchors are only `y0+10,y2+10`; `y2+10` is the true anchor.

For `y0+10`: note `y0+10+m_2 = p` and `y0+10+m_1 = p-1-q`.

(1) Both `m_1,m_2` are in the right end block. The anchor `y0+10` maps `m_2` to `C` but maps `m_1` to `p-1-q`. Since `q <= L-3` in `B2fam`, we have `p-1-q >= p-L+2 = y0 >= 0` and `p-1-q <= p-1`; hence `p-1-q` lies in the first `A`-run and `S[y0+10+m_1]=A != W'_10[m_1]=C`. Therefore `y0+10` is not an anchor and `c(E_k(W'_10))=1`. (This includes `q==0`.)

(2) Here `m_1` is in the left end block. Again `y0+10+m_1 = p-1-q` is in the first `A`-run, so `S[y0+10+m_1]=A != W'_10[m_1]=C`. Thus `y0+10` fails and `c(E_k(W'_10))=1`.

(3),(4) Here only `m_2` lies in the end pattern (and `m_1` lies outside both end blocks). Check `y0+10` on end-pattern positions.
- Left block `[0,b_1)`: `W'_10` is `A` on this block because `m_1 >= b_1`. Also `S[y0+10+j] = S[p-L+12+j]` is `A` for `j<=b_1-1` because `p-L+12+b_1-1 <= p-1` iff `b_1 <= L-12`, which holds (`b_1<=L/4+1/2 <= L-12` for `L>=400`).
- Right block `[lambda-b_2, m_2-1]`: values in `W'_10` are `A`. Their images under `y0+10` are `S[p + 11 - t]` for `j=lambda-t`, `t` from `11` up to `b_2`, i.e. `S[p+11-b_2 .. p-1]`, which lie in the first `A`-run (the lower bound is `>= p+11-L/4 >= 0` for `L>=400`).
- Position `m_2`: `S[p]=C = W'_10[m_2]`.
- Tail `[m_2+1, lambda-1]` (length `10`): `W'_10[lambda-10..lambda-1]=A^{10}`, while `S[y0+10+lambda-10 .. y0+10+lambda-1] = S[p+1 .. p+10]`. This matches iff `q>=10` (since `S[p+i]` is `A` when `q>=i` and `S[p+1+q]=S[h-1]=C` when `q==i-1`, for `i=1..10`). Hence in case (3) (`q>=10`) the anchor `y0+10` holds, giving `c(E_k(W'_10))=2` with anchors `{y0+10,y2+10}`; in case (4) (`q<=9`) it fails, giving `c(E_k(W'_10))=1` with the single anchor `y2+10`. ∎

## 4. Concrete witnesses

All witnesses below have band `L<h<2L` and `u=10`.

| witness | L | h | q | k | case | `c(W'_10)` | `c(E_k(W'_10))` | min contiguous k-mer | end-pattern status |
|---|---:|---:|---:|---:|---|---:|---:|---:|---|
| w10-q0-both-right | 1000 | 1999 | 0 | 34 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w10-q5-both-right-boundary | 1000 | 1999 | 5 | 34 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w10-q6-tail-short | 1000 | 1999 | 6 | 34 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w10-q9-tail-short-boundary | 1000 | 1999 | 9 | 34 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w10-q10-shadow-boundary | 1000 | 1999 | 10 | 34 | (3) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |
| w10-shadowed-mid | 1000 | 1999 | 100 | 34 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w10-shadowed-B2q | 1000 | 1999 | 500 | 34 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w10-only-m2-upper | 1000 | 1999 | 970 | 34 | (3) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| w10-m1-left-boundary | 1000 | 1999 | 971 | 34 | (2) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| w10-m1-left-upper | 1000 | 1999 | 987 | 34 | (2) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| w10-both-right-k33 | 1000 | 1600 | 4 | 33 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w10-tail-short-k33 | 1000 | 1600 | 5 | 33 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w10-tail-short-k33-boundary | 1000 | 1600 | 9 | 33 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w10-shadow-k33-boundary | 1000 | 1600 | 10 | 33 | (3) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |
| w10-both-right-L400 | 400 | 799 | 2 | 29 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w10-tail-short-L400 | 400 | 799 | 9 | 29 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |
| w10-shadow-L400 | 400 | 799 | 10 | 29 | (3) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |
| w10-m1-left-L400 | 400 | 799 | 373 | 29 | (2) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| w10-both-right-small | 400 | 405 | 1 | 26 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| w10-tail-short-small | 400 | 405 | 5 | 26 | (4) cert-tail-short | 1 | 1 | 1 | certificate (tail too short to shadow) |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit words and confirms the boundary formulas.

## 5. Consequence and boundary

[proved] Proposition W10-EP gives an exact end-pattern boundary for the concrete wrapping window `W'_10` of `B2fam(L,h)`: certified in cases (1),(2),(4), and shadowed exactly in case (3). This closes the named `u=10` wrapping gap at the end-pattern level.

[finite check] Named obstruction witnesses in case (3) have contiguous-k-mer minimum as reported in the table above; case (3) is not claimed whole-end-regime-obstructed in general. The case-(2) witnesses show that end-pattern certification can coexist with contiguous-k-mer obstruction on the same window.

[open] This does not give a general contiguous-k-mer / whole-end-regime split for case (3) of `W'_10`, does not classify `W'_u` for other uncovered `u` (including `u=11..14` and `u>=17`), does not settle `EA_k` or any span family outside `D_{end}`, does not decide `C_{506}` membership for the witnesses, and does not close the band or milestone 2.

## 6. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band20.py` (stdlib only) checks blocks A-C,L and exits 0. `--mutate` flips one checked claim per mutation-sensitive block and exits 1 when all are caught. Blocks:

- **[A]** Band/regime arithmetic: `Full(2L)` false for sampled `L`; `k_S` values for sampled `h,L`; band inequalities.
- **[B]** Concrete witnesses (table above): `c(W'_10)`, `c(E_k)`, anchor set, case label, shape, and finite contiguous-k-mer minimum.
- **[C]** Exhaustive boundary check over `B2fam(1000,1999)`, `B2fam(1000,1600)`, and `B2fam(400,799)` restricted to admissible `q` with `r>=10`: for every such `q`, `c(W'_10)==1`, the case partition is exact, and `c(E_k(W'_10))` / anchors match Proposition W10-EP (including the tail-short split at `q==9/10`).
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, `C_{506}` membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 7. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band `L<h<2L` for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** For the wrapping right-shift window `W'_10 = A^{r-10} C A^q C A^{10}` (`r=L-3-q`, `u=10`) of `B2fam(L,h)`, when `p!=q` and `r>=10`, `c(W'_10)=1` and the end pattern has the exact boundary: certificate when `q <= b_2-12` (both C's in the right end block), certificate when `q >= L-12-b_1` (`m_1` in the left end block), shadowed with anchors `{y0+10,y2+10}` when `b_2-11 <= q <= L-13-b_1` and `q>=10`, and certified by the tail-short split when `b_2-11 <= q <= L-13-b_1` and `q<=9` (Proposition W10-EP). Named witnesses confirm the boundary and show contiguous-k-mer minima as reported (finite check).
- **Epistemic class.** `[proved]` Lemmas W10-shape/W10-uniq/W10-end-anchors and Proposition W10-EP; `[imported]` Lemma B1/EPB/GFORM/C2 from cited notes; `[finite check]` witness counts and exhaustive `B2fam` checks in the verifier; `[open]` general whole-end-regime status of case (3), other uncovered `W'_u` (`u=11..14` and `u>=17`), anything outside this window family/parameter condition, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; `p!=q` for uniqueness/end-pattern anchor formula; `r>=10` for admissibility (primitivity/`C_{506}` not claimed).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band20.py` (`OK`, exit 0; `--mutate` catches mutation-sensitive blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet records the exact boundary (including obstruction case 3 and tail-short case 4) rather than claiming completeness.
- **Recommended next packet.** Give the general contiguous-k-mer / whole-end-regime split for case (3) of `W'_10` (analogous to band2), or extend the `W'_u` boundary to `u=11` with the same tail-short/anchor discipline, keeping it finite-checked and fail-closed.
- **Branch/commit.** `research/506-s51-two-block-band20-20270102` / see commit message.
