# Two-block/end-pattern band `L < h < 2L` followup7: wrapping right-shift window `W'_1` of the two-C subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary for one named wrapping window class); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`), [two-block-band2-506.md](two-block-band2-506.md) (Lemma CK), [two-block-band3-506.md](two-block-band3-506.md) (other-C window `G_q = W'_0`), [two-block-band4-506.md](two-block-band4-506.md) (middle-C windows `W_t`, `t <= q`), [two-block-band5-506.md](two-block-band5-506.md), and [two-block-band6-506.md](two-block-band6-506.md). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band4-506.md](two-block-band4-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary and named gap

**Imported context.** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) let `y0=p-L+2`, `y2=h-L+1`, `r:=L-3-q`. Band2 covers the `y0`-window `W_0=F`, band3 covers the other-C window `G_q = S[y2,y2+lambda)=A^r C A^q C = W'_0`, and band4-6 cover the middle-C windows `W_t = S[y0+t,y0+t+lambda)`, `0 <= t <= q`.

**Named gap.** The wrapping right-shift windows `W'_u := S[y2+u, y2+u+lambda)` for `u>=1` (wrapping `u` positions past the end of `S_{p,q}`) are not covered by band2-6. This packet treats the first such window `W'_1`.

## 2. The wrapping window `W'_1`

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `r=L-3-q`, `lambda=L-1`. Assume `r>=1` (i.e. `q <= L-4`) so that `W'_1` is defined.

**Lemma W1-shape.** [proved] `W'_1 = S[y2+1, y2+1+lambda) = A^{r-1} C A^q C A` (cyclic, wrapping one position), of length `lambda=r+q+2`. Its two `C` positions are `m_1 := r-1` and `m_2 := lambda-2`.

*Proof.* `y2+1+lambda = h+1`, so the window is `S[y2+1, h-1] + S[0]`. Since `S[y2, h-1]=G_q = A^r C A^q C` (band3 Lemma GFORM), removing the first `A` and appending `S[0]=A` gives `A^{r-1} C A^q C A`. The indices are `r-1` for the first `C` and `r-1+1+q = r+q = lambda-2` for the second. ∎

**Lemma W1-uniq.** [proved] If `p != q`, then `c(W'_1)=1`, with unique cyclic anchor `y2+1`.

*Proof.* `W'_1` contains the contiguous factor `C A^q C` at offset `m_1=r-1`. In `S_{p,q}` (with `p!=q`) the factor `C A^q C` occurs only starting at position `p` (the first `C` is followed by exactly `q` letters `A` and then `C`; the second is followed by `A^p C`, and `p!=q`). Therefore any anchor `y` satisfies `y+m_1 == p (mod h)`, hence `y = p-m_1 = p-r+1 = p-(L-3-q)+1 = h-L+1+1 = y2+1`. This anchor matches by Lemma W1-shape. ∎

## 3. End-pattern boundary for `W'_1`

Assume `p!=q` and `r>=1`. The end pattern is `E_k(W'_1)`. The only `C` positions of `W'_1` are `m_1=r-1` and `m_2=lambda-2`.

**Lemma W1-end-anchors.** [proved] A cyclic anchor `y` of `E_k(W'_1)` must satisfy `y+m in {p,h-1}` for every `C` position `m` of `W'_1` that lies in the end-pattern position set `[0,b_1) union [lambda-b_2, lambda)`. In particular:

1. `m_2 = lambda-2` lies in the right end block whenever `b_2 >= 2` (i.e. `k>=3`, which holds since `k=k_S(h)>=klog(401)=26` for `L>=400, h>L`). Therefore the only possible anchors of `E_k(W'_1)` are `y2+1` and `y0+1`.
2. `m_1 = r-1` lies in the right end block iff `q <= b_2-3`; lies outside both end blocks iff `b_2-2 <= q <= L-4-b_1`; and lies in the left end block iff `q >= L-3-b_1`.

*Proof.* (1) `m_2=lambda-2 >= lambda-b_2` iff `b_2>=2`. A matching anchor must map `m_2` to a `C` of `S_{p,q}`: `y+m_2 = p (mod h)` gives `y=y0+1`, and `y+m_2 = h-1 (mod h)` gives `y=y2+1`. (2) `m_1 >= lambda-b_2 iff L-4-q >= L-1-b_2 iff q <= b_2-3`. `m_1 <= b_1-1 iff L-4-q <= b_1-1 iff q >= L-3-b_1`. The middle interval is the complement; it is non-empty under the stated bounds (e.g. `L=1000,k=33` gives `14 <= q <= 980`). ∎

**Proposition W1-EP (end-pattern boundary for the wrapping window `W'_1`).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `p!=q`, `r=L-3-q >= 1`, `k=k_S(h)`. Then `c(W'_1)=1` and:

1. **(`cert-both-right`)** If `q <= b_2-3` (both `C`'s of `W'_1` lie in the right end block), then `c(E_k(W'_1))=1 = c(W'_1)`.
2. **(`obstruct-only-m2`)** If `b_2-2 <= q <= L-4-b_1` (only `m_2` lies in the end pattern; `m_1` lies outside both end blocks), then `c(E_k(W'_1))=2`, with anchors exactly `{y0+1, y2+1}`.
3. **(`cert-m1-left`)** If `q >= L-3-b_1` (`m_1` lies in the left end block, `m_2` in the right end block), then `c(E_k(W'_1))=1 = c(W'_1)`.

In cases (1),(3) the end pattern is a certificate for `W'_1` in the end-regime family `T_k^{D_end}(W'_1)`. In case (2) the end pattern is obstructed (fail-closed for the end pattern alone); whole-end-regime obstruction/certification is reported by finite check on named witnesses.

*Proof.* `c(W'_1)=1` is Lemma W1-uniq. By Lemma W1-end-anchors(1), possible anchors are only `y0+1,y2+1`; `y2+1` is the true anchor.

For `y0+1`: note `y0+1+m_2 = p` and `y0+1+m_1 = p-1-q`.

(1) Both `m_1,m_2` are in the right end block. The anchor `y0+1` maps `m_2` to `C` but maps `m_1` to `p-1-q`. Since `q <= L-3` in `B2fam`, we have `p-1-q >= p-L+2 = y0 >= 0` and `p-1-q <= p-1`; hence `p-1-q` lies in the first `A`-run and `S[y0+1+m_1]=A != W'_1[m_1]=C`. Therefore `y0+1` is not an anchor and `c(E_k(W'_1))=1`. (This includes `q==0`.)

(4) Here $m_1$ is in the left end block. Again $y0+1+m_1 = p-1-q$ is in the first $A$-run, so $S[y0+1+m_1]=A != W'_1[m_1]=C$. Thus $y0+1$ fails and $c(E_k(W'_1))=1$.

(2),(3) Here only $m_2$ lies in the end pattern (and $m_1$ lies outside both end blocks). Check $y0+1$ on end-pattern positions.
- Left block $[0,b_1)$: $W'_1$ is $A$ on this block because $m_1 >= b_1$. Also $S[y0+1+j] = S[p-L+3+j]$ is $A$ for $j<=b_1-1$ because $p-L+3+b_1-1 <= p-1$ iff $b_1 <= L-3$, which holds ($b_1<=L/4+1/2 <= L-3$ for $L>=400$).
- Right block $[lambda-b_2, m_2-1]$: values in $W'_1$ are $A$. Their images under $y0+1$ are $S[p+1+1-b_2 .. p-1]$, which lie in the first $A$-run.
- Position $m_2$: $S[p]=C = W'_1[m_2]$.
- Tail $[m_2+1, lambda-1] = \{lambda-1\}$ (length $u=1$): $W'_1[lambda-1]=A$, while $S[y0+1+lambda-1]=S[p+1]$. This is $A$ iff $q>=1$ (since $S[p+1]$ is in the second $A$-run when $q>=1$, and is $S[h-1]=C$ when $q==0$).

Therefore $y0+1$ anchors $E_k(W'_1)$ iff $q>=1$ in this case, giving (2) ($q==0$, $c=1$) and (3) ($q>=1$, $c=2$). ∎

## 4. Concrete witnesses

All witnesses have $L=1000$, `lambda=999`, band `L<h<2L`, `u=1`.

| witness | h | p | q | k | case | `c(W'_1)` | `c(E_k(W'_1))` | min contiguous k-mer | end-pattern status |
|---|---:|---:|---:|---:|---|---:|---:|---:|---|
| wrap-q0-both-right | 1600 | 1598 | 0 | 33 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| wrap-both-right | 1600 | 1593 | 5 | 33 | (1) cert-both-right | 1 | 1 | 1 | certificate |
| wrap-shadowed-mid | 1600 | 1498 | 100 | 33 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap-shadowed-B2q | 1600 | 1098 | 500 | 33 | (2) obstruct-only-m2 | 1 | 2 | 2 | end pattern obstructed; contiguous min 2 on this witness |
| wrap-m1-left | 1999 | 1007 | 990 | 34 | (3) cert-m1-left | 1 | 1 | 1 | certificate |
| wrap-m1-left-boundary | 1999 | 1017 | 980 | 34 | (3) cert-m1-left | 1 | 1 | 2 | certificate (end pattern); contiguous k-mers obstructed on this witness |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit words and confirms the boundary formulas.

## 5. Consequence and boundary

[proved] Proposition W1-EP gives an exact end-pattern boundary for the concrete wrapping window `W'_1` of `B2fam(L,h)`: certified in cases (1),(3), and shadowed exactly in case (2). This closes the named `u=1` wrapping gap at the end-pattern level.

[finite check] Named obstruction witnesses in case (2) have contiguous-k-mer minimum `>=2` (table above), but case (2) is not claimed whole-end-regime-obstructed in general; the contiguous-k-mer split may depend on `q` (as in band2).

[open] This does not give a general contiguous-k-mer / whole-end-regime split for case (2), does not classify `W'_u` for `u>=2`, does not settle `EA_k` or any span family outside `D_{end}`, does not decide `C_{506}` membership for the witnesses, and does not close the band or milestone 2.

## 6. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band7.py` (stdlib only) checks blocks A-C,L and exits 0. `--mutate` flips one checked claim per mutation-sensitive block and exits 1 when all are caught. Blocks:
- **[A]** Band/regime arithmetic: `Full(2L)` false for sampled `L`; `k_S` values for `h in {1200,1600,1999}`, `L=1000`.
- **[B]** Concrete witnesses (table above): `c(W'_1)`, `c(E_k)`, anchor set, case label, shape, and finite whole-end-regime status on named obstruction witnesses.
- **[C]** Exhaustive boundary check over `B2fam(1000,h)` for `h in {1200,1600,1999}`: for every admissible `q` with `r>=1`, `c(W'_1)==1`, the case partition is exact, and `c(E_k(W'_1))` / anchors match Proposition W1-EP.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, `C_{506}` membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 7. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band `L<h<2L` for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** For the wrapping right-shift window `W'_1 = A^{r-1} C A^q C A` (`r=L-3-q`, `u=1`) of `B2fam(L,h)`, `c(W'_1)=1` when `p!=q` and the end pattern has the exact boundary: certificate when `q <= b_2-3` (both C's in the right end block), certificate when `q >= L-3-b_1` (`m_1` in the left end block), and shadowed with anchors `{y0+1,y2+1}` exactly when `b_2-2 <= q <= L-4-b_1` (Proposition W1-EP). Named obstruction witnesses have contiguous-k-mer minimum `>=2` by finite check (not a general case-(2) claim).
- **Epistemic class.** `[proved]` Lemmas W1-shape/W1-uniq/W1-end-anchors and Proposition W1-EP; `[imported]` Lemma B1/EPB/CK/GFORM/C2 from cited notes; `[finite check]` witness counts and exhaustive `B2fam(1000,h)` checks in the verifier; `[open]` general whole-end-regime status of case (3), `u>=2`, anything outside this window family/parameter condition, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; `p!=q` for uniqueness/end-pattern anchor formula (primitivity/`C_{506}` not claimed).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band7.py` (`OK`, exit 0; `--mutate` catches mutation-sensitive blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet records the exact boundary (including obstruction case 3) rather than claiming completeness.
- **Recommended next packet.** Give the general contiguous-k-mer / whole-end-regime split for case (2) of `W'_1` (analogous to band2), or extend the `W'_u` boundary to `u>=2` (wrapping windows with longer tails), keeping it finite-checked and fail-closed.
- **Branch/commit.** `research/506-s51-two-block-band7-20270102` / see commit message.
