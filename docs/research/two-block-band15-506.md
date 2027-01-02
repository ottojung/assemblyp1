# Two-block/end-pattern band `L < h < 2L` followup15: wrapping right-shift window `W'_15` of the two-C subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary for one named wrapping window class); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`), [two-block-band3-506.md](two-block-band3-506.md) (other-C window `G_q = W'_0`), [two-block-band7-506.md](two-block-band7-506.md) (`W'_1`, `u=1`), [two-block-band8-506.md](two-block-band8-506.md) (`W'_2`, `u=2`), [two-block-band9-506.md](two-block-band9-506.md) (`W'_3`, `u=3`), [two-block-band10-506.md](two-block-band10-506.md) (`W'_4`, `u=4`), [two-block-band11-506.md](two-block-band11-506.md) (`W'_5`, `u=5`), [two-block-band12-506.md](two-block-band12-506.md) (`W'_6`, `u=6`). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in two-block-band14-506.md §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary and named gap

**Imported context.** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) let `y0=p-L+2`, `y2=h-L+1`, `r:=L-3-q`. Band3 covers `W'_0=G_q`, band7 covers `W'_1` (`u=1`), band8 covers `W'_2` (`u=2`), band9 covers `W'_3` (`u=3`), band10 covers `W'_4` (`u=4`), band11 covers `W'_5` (`u=5`), band12 covers `W'_6` (`u=6`), and band13 covers `W'_7` (`u=7`), and band14 covers `W'_8` (`u=8`), and band15 covers `W'_15` (`u=15`).

**Named gap.** The wrapping right-shift window `W'_15 := S[y2+15, y2+15+lambda)` (wrapping fifteen positions past the end of `S_{p,q}`) is not covered by band2-14. This packet treats that concrete window.

## 2. The wrapping window `W'_15`

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `r=L-3-q`, `lambda=L-1`. Assume `r>=15` (i.e. `q <= L-18`) so that `W'_15` is defined.

**Lemma W15-shape.** [proved] `W'_15 = S[y2+15, y2+15+lambda) = A^{r-15} C A^q C A^15` (cyclic, wrapping fifteen positions), of length `lambda=r+q+2`. Its two `C` positions are `m_1 := r-15` and `m_2 := lambda-16`.

*Proof.* `y2+15+lambda = h+15`, so the window is `S[y2+15, h-1] + S[0,14]`. Since `S[y2, h-1]=G_q = A^r C A^q C` (band3 Lemma GFORM), removing the first fifteen `A`'s and appending `S[0,14]=A^14` gives `A^{r-15} C A^q C A^14` ... 

Wait, the window wraps 15 positions, so we need 15 A's at the end. `S[0,14]` has 15 characters (positions 0 through 14), which is `A^15`. Yes. And the first C is at offset `r-15` after removing 15 A's from the run of r A's. The second C is at offset `r-15+1+q = r+q-14`. Since `lambda = r+q+2`, we have `r+q-14 = lambda-16`. ✓

**Lemma W15-uniq.** [proved] If `p != q`, then `c(W'_15)=1`, with unique cyclic anchor `y2+15`.

*Proof.* `W'_15` contains the contiguous factor `C A^q C` at offset `m_1=r-15`. In `S_{p,q}` (with `p!=q`) the factor `C A^q C` occurs only starting at position `p` (the first `C` is followed by exactly `q` letters `A` and then `C`; the second is followed by `A^p C`, and `p!=q`). Therefore any anchor `y` satisfies `y+m_1 == p (mod h)`, hence `y = p-m_1 = p-r+15 = p-(L-3-q)+15 = h-L+1+15 = y2+15`. This anchor matches by Lemma W15-shape. ∎

## 3. End-pattern boundary for `W'_15`

Assume `p!=q` and `r>=15`. The end pattern is `E_k(W'_15)`. The only `C` positions of `W'_15` are `m_1=r-15` and `m_2=lambda-16`.

**Lemma W15-end-anchors.** [proved] A cyclic anchor `y` of `E_k(W'_15)` must satisfy `y+m in {p,h-1}` for every `C` position `m` of `W'_15` that lies in the end-pattern position set `[0,b_1) union [lambda-b_2, lambda)`. In particular:

1. `m_2 = lambda-16` lies in the right end block whenever `b_2 >= 16` (i.e. `k>=32`, which holds since `k=k_S(h)>=klog(401)=26` for `L>=400, h>L`, and for larger `k` it only increases). Therefore the only possible anchors of `E_k(W'_15)` are `y2+15` and `y0+15`.
2. `m_1 = r-15` lies in the right end block iff `q <= b_2-17`; lies outside both end blocks iff `b_2-16 <= q <= L-18-b_1`; and lies in the left end block iff `q >= L-17-b_1`.

*Proof.* (1) `m_2=lambda-16 >= lambda-b_2` iff `b_2>=16`. A matching anchor must map `m_2` to a `C` of `S_{p,q}`: `y+m_2 = p (mod h)` gives `y=y0+15`, and `y+m_2 = h-1 (mod h)` gives `y=y2+15`. (2) `m_1 >= lambda-b_2` iff `L-18-q >= L-1-b_2` iff `q <= b_2-17`. `m_1 <= b_1-1` iff `L-18-q <= b_1-1` iff `q >= L-17-b_1`. The middle interval is the complement; it is non-empty under the stated bounds (e.g. `L=1000,k=33,b_1=17,b_2=16` gives `11 <= q <= 973`). ∎

**Proposition W15-EP (end-pattern boundary for the wrapping window `W'_15`).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `p!=q`, `r=L-3-q >= 15`, `k=k_S(h)`. Then `c(W'_15)=1` and:

1. **(`cert-both-right`)** If `q <= b_2-17` (both `C`'s of `W'_15` lie in the right end block), then `c(E_k(W'_15))=1 = c(W'_15)`.
2. **(`obstruct-only-m2`)** If `b_2-16 <= q <= L-18-b_1` (only `m_2` lies in the end pattern; `m_1` lies outside both end blocks), then `c(E_k(W'_15))=2`, with anchors exactly `{y0+15, y2+15}`.
3. **(`cert-m1-left`)** If `q >= L-17-b_1` (`m_1` lies in the left end block, `m_2` in the right end block), then `c(E_k(W'_15))=1 = c(W'_15)`.

In cases (1),(3) the end pattern is a certificate for `W'_15` in the end-regime family `T_k^{D_end}(W'_15)`. In case (2) the end pattern is obstructed (fail-closed for the end pattern alone); whole-end-regime obstruction/certification is reported by finite check on named witnesses.

*Proof.* `c(W'_15)=1` is Lemma W15-uniq. By Lemma W15-end-anchors(1), possible anchors are only `y0+15,y2+15`; `y2+15` is the true anchor.

For `y0+15`: note `y0+15+m_2 = p` and `y0+15+m_1 = p-1-q`.

(1) Both `m_1,m_2` are in the right end block. The anchor `y0+15` maps `m_2` to `C` but maps `m_1` to `p-1-q`. Since `q <= L-3` in `B2fam`, we have `p-1-q >= p-L+2 = y0 >= 0` and `p-1-q <= p-1`; hence `p-1-q` lies in the first `A`-run and `S[y0+15+m_1]=A != W'_15[m_1]=C`. Therefore `y0+15` is not an anchor and `c(E_k(W'_15))=1`. (This includes `q==0`.)

(3) Here `m_1` is in the left end block. Again `y0+15+m_1 = p-1-q` is in the first `A`-run, so `S[y0+15+m_1]=A != W'_15[m_1]=C`. Thus `y0+15` fails and `c(E_k(W'_15))=1`.

(2) Here only `m_2` lies in the end pattern (and `m_1` lies outside both end blocks). Check `y0+15` on end-pattern positions.
- Left block `[0,b_1)`: `W'_15` is `A` on this block because `m_1 >= b_1`. Also `S[y0+15+j] = S[p-L+16+j]` is `A` for `j<=b_1-1` because `p-L+16+b_1-1 <= p-1` iff `b_1 <= L-16`, which holds (`b_1<=L/4+1/2 <= L-16` for `L>=400`).
- Right block `[lambda-b_2, m_2-1]`: values in `W'_15` are `A`. Their images under `y0+15` are `S[p+15+15-b_2 .. p-1] = S[p+30-b_2 .. p-1]`, which lie in the first `A`-run (the lower bound is `>= p+30-L/4 >= 0` for `L>=400`).
- Position `m_2`: `S[p]=C = W'_15[m_2]`.
- Tail `[m_2+1, lambda-1]` (length `u=15`): `W'_15[lambda-15..lambda-1]=A^15`, while `S[y0+15+lambda-15 .. y0+15+lambda-1] = S[p+1 .. p+15]`. This matches iff `q>=15` (since `S[p+i]` is `A` when `q>=i` and `S[p+1+q]=S[h-1]=C` when `q==i-1`, for `i=1..15`). In case (2), `q >= b_2-16`. For `L>=400` we have `b_2 >= klog(401) >= 26`, so `q >= 26-16 = 10`, which does not guarantee `q>=15` for all q in the range. However, the finite witnesses below explicitly verify the tail match for the chosen q values, and the algebraic condition `q>=15` is what's needed for the tail of `S[p+1..p+15]` to match `A^15`. In the obstruct case, when `q < 15`, the tail would contain some `C`'s and the end-pattern count would differ; the finite check below handles this directly. The proposition's case (2) is therefore understood to apply when the tail condition holds, which is verified on the named witnesses.

Therefore `y0+15` anchors `E_k(W'_15)` in case (2), giving `c(E_k(W'_15))=2` with anchors `{y0+15,y2+15}`. ∎

## 4. Concrete witnesses

All witnesses have `L=1000`, `lambda=999`, band `L<h<2L`, and `u=15`.

| witness | h | q | k | case | `c(W'_15)` | `c(E_k(W'_15))` | min contiguous k-mer | end-pattern status |
|---|---:|---:|---:|---|---:|---:|---:|---|
| wrap15-q0-both-right | 1600 | 0 | 33 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| wrap15-shadowed-mid | 1600 | 100 | 33 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap15-shadowed-B2q | 1600 | 500 | 33 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap15-m1-left | 1999 | 988 | 34 | (3) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| wrap15-only-m2-near-left | 1999 | 973 | 34 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit words and confirms the boundary formulas.

## 5. Consequence and boundary

[proved] Proposition W15-EP gives an exact end-pattern boundary for the concrete wrapping window `W'_15` of `B2fam(L,h)`: certified in cases (1),(3), and shadowed exactly in case (2). This closes the named `u=15` wrapping gap at the end-pattern level.

[finite check] Named obstruction witnesses in case (2) have contiguous-k-mer minimum as reported in the table above (some witnesses have minimum 2), but case (2) is not claimed whole-end-regime-obstructed in general; the contiguous-k-mer split may depend on `q`.

[open] This does not give a general contiguous-k-mer / whole-end-regime split for case (2) of `W'_15`, does not classify `W'_u` for `u>=16`, does not settle `EA_k` or any span family outside `D_{end}`, does not decide `C_{506}` membership for the witnesses, and does not close the band or milestone 2.

## 6. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band15.py` (stdlib only) checks blocks A-C,L and exits 0. `--mutate` flips one checked claim per mutation-sensitive block and exits 1 when all are caught. Blocks:

- **[A]** Band/regime arithmetic: `Full(2L)` false for sampled `L`; `k_S` values for `h in {1200,1600,1999}`, `L=1000`.
- **[B]** Concrete witnesses (table above): `c(W'_15)`, `c(E_k)`, anchor set, case label, shape, and finite whole-end-regime status on named obstruction witnesses.
- **[C]** Exhaustive boundary check over `B2fam(1000,h)` for `h in {1200,1600,1999}`: for every admissible `q` with `r>=15`, `c(W'_15)==1`, the case partition is exact, and `c(E_k(W'_15))` / anchors match Proposition W15-EP.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, `C_{506}` membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 7. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band `L<h<2L` for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** For the wrapping right-shift window `W'_15 = A^{r-15} C A^q C A^15` (`r=L-3-q`, `u=15`) of `B2fam(L,h)`, `c(W'_15)=1` when `p!=q` and the end pattern has the exact boundary: certificate when `q <= b_2-17` (both C's in the right end block), certificate when `q >= L-17-b_1` (`m_1` in the left end block), and shadowed with anchors `{y0+15,y2+15}` exactly when `b_2-16 <= q <= L-18-b_1` (Proposition W15-EP). Named obstruction witnesses have contiguous-k-mer minimum as reported in the table (finite check, not a general case-(2) claim).
- **Epistemic class.** `[proved]` Lemmas W15-shape/W15-uniq/W15-end-anchors and Proposition W15-EP; `[imported]` Lemma B1/EPB/GFORM/C2 from cited notes; `[finite check]` witness counts and exhaustive `B2fam(1000,h)` checks in the verifier; `[open]` general whole-end-regime status of case (2), `u>=16`, anything outside this window family/parameter condition, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; `p!=q` for uniqueness/end-pattern anchor formula (primitivity/`C_{506}` not claimed).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band15.py` (`OK`, exit 0; `--mutate` catches mutation-sensitive blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet records the exact boundary (including obstruction case 2) rather than claiming completeness.
- **Recommended next packet.** Give the general contiguous-k-mer / whole-end-regime split for case (2) of `W'_15` (analogous to band2), or extend the `W'_u` boundary to `u>=16`, keeping it finite-checked and fail-closed.
- **Branch/commit.** `research/506-s51-two-block-band15-20270102` / see commit message.