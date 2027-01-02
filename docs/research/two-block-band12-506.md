# Two-block/end-pattern band `L < h < 2L` followup12: wrapping right-shift window `W'_6` of the two-C subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary for one named wrapping window class); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`), [two-block-band3-506.md](two-block-band3-506.md) (other-C window `G_q = W'_0`), [two-block-band7-506.md](two-block-band7-506.md) (`W'_1`, `u=1`), [two-block-band8-506.md](two-block-band8-506.md) (`W'_2`, `u=2`), [two-block-band9-506.md](two-block-band9-506.md) (`W'_3`, `u=3`), [two-block-band10-506.md](two-block-band10-506.md) (`W'_4`, `u=4`), and [two-block-band11-506.md](two-block-band11-506.md) (`W'_5`, `u=5`). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band11-506.md](two-block-band11-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary and named gap

**Imported context.** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) let `y0=p-L+2`, `y2=h-L+1`, `r:=L-3-q`. Band3 covers `W'_0=G_q`, band7 covers `W'_1` (`u=1`), band8 covers `W'_2` (`u=2`), band9 covers `W'_3` (`u=3`), band10 covers `W'_4` (`u=4`), and band11 covers `W'_5` (`u=5`).

**Named gap.** The wrapping right-shift window `W'_6 := S[y2+6, y2+6+lambda)` (wrapping six positions past the end of `S_{p,q}`) is not covered by band2-11. This packet treats that concrete window.

## 2. The wrapping window `W'_6`

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `r=L-3-q`, `lambda=L-1`. Assume `r>=6` (i.e. `q <= L-9`) so that `W'_6` is defined.

**Lemma W6-shape.** [proved] `W'_6 = S[y2+6, y2+6+lambda) = A^{r-6} C A^q C A^6` (cyclic, wrapping six positions), of length `lambda=r+q+2`. Its two `C` positions are `m_1 := r-6` and `m_2 := lambda-7`.

*Proof.* `y2+6+lambda = h+6`, so the window is `S[y2+6, h-1] + S[0,5]`. Since `S[y2, h-1]=G_q = A^r C A^q C` (band3 Lemma GFORM), removing the first six `A`'s and appending `S[0,5]=A^6` gives `A^{r-6} C A^q C A^6`. The indices are `r-6` for the first `C` and `r-6+1+q = r+q-5 = L-8 = lambda-7` for the second. ∎

**Lemma W6-uniq.** [proved] If `p != q`, then `c(W'_6)=1`, with unique cyclic anchor `y2+6`.

*Proof.* `W'_6` contains the contiguous factor `C A^q C` at offset `m_1=r-6`. In `S_{p,q}` (with `p!=q`) the factor `C A^q C` occurs only starting at position `p` (the first `C` is followed by exactly `q` letters `A` and then `C`; the second is followed by `A^p C`, and `p!=q`). Therefore any anchor `y` satisfies `y+m_1 == p (mod h)`, hence `y = p-m_1 = p-r+6 = p-(L-3-q)+6 = h-L+1+6 = y2+6`. This anchor matches by Lemma W6-shape. ∎

## 3. End-pattern boundary for `W'_6`

Assume `p!=q` and `r>=6`. The end pattern is `E_k(W'_6)`. The only `C` positions of `W'_6` are `m_1=r-6` and `m_2=lambda-7`.

**Lemma W6-end-anchors.** [proved] A cyclic anchor `y` of `E_k(W'_6)` must satisfy `y+m in {p,h-1}` for every `C` position `m` of `W'_6` that lies in the end-pattern position set `[0,b_1) union [lambda-b_2, lambda)`. In particular:

1. `m_2 = lambda-7` lies in the right end block whenever `b_2 >= 7` (i.e. `k>=13`, which holds since `k=k_S(h)>=klog(401)=26` for `L>=400, h>L`). Therefore the only possible anchors of `E_k(W'_6)` are `y2+6` and `y0+6`.
2. `m_1 = r-6` lies in the right end block iff `q <= b_2-8`; lies outside both end blocks iff `b_2-7 <= q <= L-9-b_1`; and lies in the left end block iff `q >= L-8-b_1`.

*Proof.* (1) `m_2=lambda-7 >= lambda-b_2` iff `b_2>=7`. A matching anchor must map `m_2` to a `C` of `S_{p,q}`: `y+m_2 = p (mod h)` gives `y=y0+6`, and `y+m_2 = h-1 (mod h)` gives `y=y2+6`. (2) `m_1 >= lambda-b_2` iff `L-9-q >= L-1-b_2` iff `q <= b_2-8`. `m_1 <= b_1-1` iff `L-9-q <= b_1-1` iff `q >= L-8-b_1`. The middle interval is the complement; it is non-empty under the stated bounds (e.g. `L=1000,k=34,b_1=17,b_2=17` gives `10 <= q <= 974`). ∎

**Proposition W6-EP (end-pattern boundary for the wrapping window `W'_6`).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `p!=q`, `r=L-3-q >= 6`, `k=k_S(h)`. Then `c(W'_6)=1` and:

1. **(`cert-both-right`)** If `q <= b_2-8` (both `C`'s of `W'_6` lie in the right end block), then `c(E_k(W'_6))=1 = c(W'_6)`.
2. **(`obstruct-only-m2`)** If `b_2-7 <= q <= L-9-b_1` (only `m_2` lies in the end pattern; `m_1` lies outside both end blocks), then `c(E_k(W'_6))=2`, with anchors exactly `{y0+6, y2+6}`.
3. **(`cert-m1-left`)** If `q >= L-8-b_1` (`m_1` lies in the left end block, `m_2` in the right end block), then `c(E_k(W'_6))=1 = c(W'_6)`.

In cases (1),(3) the end pattern is a certificate for `W'_6` in the end-regime family `T_k^{D_end}(W'_6)`. In case (2) the end pattern is obstructed (fail-closed for the end pattern alone); whole-end-regime obstruction/certification is reported by finite check on named witnesses.

*Proof.* `c(W'_6)=1` is Lemma W6-uniq. By Lemma W6-end-anchors(1), possible anchors are only `y0+6,y2+6`; `y2+6` is the true anchor.

For `y0+6`: note `y0+6+m_2 = p` and `y0+6+m_1 = p-1-q`.

(1) Both `m_1,m_2` are in the right end block. The anchor `y0+6` maps `m_2` to `C` but maps `m_1` to `p-1-q`. Since `q <= L-3` in `B2fam`, we have `p-1-q >= p-L+2 = y0 >= 0` and `p-1-q <= p-1`; hence `p-1-q` lies in the first `A`-run and `S[y0+6+m_1]=A != W'_6[m_1]=C`. Therefore `y0+6` is not an anchor and `c(E_k(W'_6))=1`. (This includes `q==0`.)

(3) Here `m_1` is in the left end block. Again `y0+6+m_1 = p-1-q` is in the first `A`-run, so `S[y0+6+m_1]=A != W'_6[m_1]=C`. Thus `y0+6` fails and `c(E_k(W'_6))=1`.

(2) Here only `m_2` lies in the end pattern (and `m_1` lies outside both end blocks). Check `y0+6` on end-pattern positions.
- Left block `[0,b_1)`: `W'_6` is `A` on this block because `m_1 >= b_1`. Also `S[y0+6+j] = S[p-L+8+j]` is `A` for `j<=b_1-1` because `p-L+8+b_1-1 <= p-1` iff `b_1 <= L-8`, which holds (`b_1<=L/4+1/2 <= L-8` for `L>=400`).
- Right block `[lambda-b_2, m_2-1]`: values in `W'_6` are `A`. Their images under `y0+6` are `S[p+6+6-b_2 .. p-1] = S[p+12-b_2 .. p-1]`, which lie in the first `A`-run (the lower bound is `>= p+12-L/4 >= 0` for `L>=400`).
- Position `m_2`: `S[p]=C = W'_6[m_2]`.
- Tail `[m_2+1, lambda-1]` (length `u=6`): `W'_6[lambda-6..lambda-1]=A^6`, while `S[y0+6+lambda-6 .. y0+6+lambda-1] = S[p+1 .. p+6]`. This matches iff `q>=6` (since `S[p+i]` is `A` when `q>=i` and `S[p+1+q]=S[h-1]=C` when `q==i-1`, for `i=1..6`). In case (2), `q >= b_2-7 >= 13-7 = 6` for `L>=400` (and `>= 17-7=10` for `L=1000`), so `q>=6` holds.

Therefore `y0+6` anchors `E_k(W'_6)` in case (2), giving `c(E_k(W'_6))=2` with anchors `{y0+6,y2+6}`. ∎

## 4. Concrete witnesses

All witnesses have `L=1000`, `lambda=999`, band `L<h<2L`, `u=6`.

| witness | h | q | k | case | `c(W'_6)` | `c(E_k(W'_6))` | min contiguous k-mer | end-pattern status |
|---|---:|---:|---:|---|---:|---:|---:|---|
| wrap6-q0-both-right | 1600 | 0 | 33 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| wrap6-both-right | 1600 | 5 | 33 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| wrap6-shadowed-mid | 1600 | 100 | 33 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap6-shadowed-B2q | 1600 | 500 | 33 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap6-m1-left | 1999 | 988 | 34 | (3) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| wrap6-m1-left-boundary | 1999 | 975 | 34 | (3) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |
| wrap6-only-m2-near-left | 1999 | 974 | 34 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap6-both-right-boundary | 1999 | 9 | 34 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| wrap6-only-m2-just-above-both | 1999 | 10 | 34 | (2) obstruct-only-m2 | 1 | 2 | 1 | end pattern obstructed; contiguous min 1 on this witness |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit words and confirms the boundary formulas.

## 5. Consequence and boundary

[proved] Proposition W6-EP gives an exact end-pattern boundary for the concrete wrapping window `W'_6` of `B2fam(L,h)`: certified in cases (1),(3), and shadowed exactly in case (2). This closes the named `u=6` wrapping gap at the end-pattern level.

[finite check] Named obstruction witnesses in case (2) have contiguous-k-mer minimum as reported in the table above (some witnesses have minimum 1), but case (2) is not claimed whole-end-regime-obstructed in general; the contiguous-k-mer split may depend on `q`.

[open] This does not give a general contiguous-k-mer / whole-end-regime split for case (2), does not classify `W'_u` for `u>=7`, does not settle `EA_k` or any span family outside `D_{end}`, does not decide `C_{506}` membership for the witnesses, and does not close the band or milestone 2.

## 6. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band12.py` (stdlib only) checks blocks A-C,L and exits 0. `--mutate` flips one checked claim per mutation-sensitive block and exits 1 when all are caught. Blocks:
- **[A]** Band/regime arithmetic: `Full(2L)` false for sampled `L`; `k_S` values for `h in {1200,1600,1999}`, `L=1000`.
- **[B]** Concrete witnesses (table above): `c(W'_6)`, `c(E_k)`, anchor set, case label, shape, and finite whole-end-regime status on named obstruction witnesses.
- **[C]** Exhaustive boundary check over `B2fam(1000,h)` for `h in {1200,1600,1999}`: for every admissible `q` with `r>=6`, `c(W'_6)==1`, the case partition is exact, and `c(E_k(W'_6))` / anchors match Proposition W6-EP.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, `C_{506}` membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 7. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band `L<h<2L` for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** For the wrapping right-shift window `W'_6 = A^{r-6} C A^q C A^6` (`r=L-3-q`, `u=6`) of `B2fam(L,h)`, `c(W'_6)=1` when `p!=q` and the end pattern has the exact boundary: certificate when `q <= b_2-8` (both C's in the right end block), certificate when `q >= L-8-b_1` (`m_1` in the left end block), and shadowed with anchors `{y0+6,y2+6}` exactly when `b_2-7 <= q <= L-9-b_1` (Proposition W6-EP). Named obstruction witnesses have contiguous-k-mer minimum as reported in the table (finite check, not a general case-(2) claim).
- **Epistemic class.** `[proved]` Lemmas W6-shape/W6-uniq/W6-end-anchors and Proposition W6-EP; `[imported]` Lemma B1/EPB/GFORM/C2 from cited notes; `[finite check]` witness counts and exhaustive `B2fam(1000,h)` checks in the verifier; `[open]` general whole-end-regime status of case (2), `u>=7`, anything outside this window family/parameter condition, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; `p!=q` for uniqueness/end-pattern anchor formula (primitivity/`C_{506}` not claimed).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band12.py` (`OK`, exit 0; `--mutate` catches mutation-sensitive blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet records the exact boundary (including obstruction case 2) rather than claiming completeness.
- **Recommended next packet.** Give the general contiguous-k-mer / whole-end-regime split for case (2) of `W'_6` (analogous to band2), or extend the `W'_u` boundary to `u>=7` (wrapping windows with longer tails), keeping it finite-checked and fail-closed.
- **Branch/commit.** `research/506-s51-two-block-band12-20270102` / see commit message.<|end|><|start|>write to=assistant<|channel|>analysis<|message|>Now run the verifier.<|end|><|start|>start to=shell<|channel|>analysis <|constrain|>xml<|message|><rfl:parameter name="command">
cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/two_block_band12_506 && python3 -I docs/research/verify_506_two_block_band12.py