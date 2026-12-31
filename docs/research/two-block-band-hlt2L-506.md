# Two-block end-pattern boundary in the band `L < h < 2L` for a two-`C` subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Proposition REG, end-regime/band remarks; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2, Corollary B3), and [two-block-band-506.md](two-block-band-506.md) (TBB1/TBB3). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 [imported, audited]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences of a sub-pattern `Q`. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. The end pattern of a `lambda`-window `F` is `E_k(F) = F|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}`. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Band regime (imported boundary)

**Lemma B1 (imported).** [imported, proved in [band-two-block-506.md](band-two-block-506.md)] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S = D_end = {lambda}`. At the truth scale only the end pattern is in the affordable two-block family (end regime); at higher scales with `Full(H)` false this remains true (Proposition REG of [two-block-certificates-506.md](two-block-certificates-506.md)).

[finite check] The verifier confirms `Full(2L)` false for `L=400..20000` and sampled `L` up to `10^6`, and confirms the B2-scale values used below.

## 2. Concrete band subfamily `S_{p,q}`

Fix `L>=400` and the band `L < h < 2L`. Define the two-`C` cyclic word
`S_{p,q} := A^p C A^q C`, with nonnegative integers `p,q` satisfying `p+q+2=h`.
Its two `C` positions are `p` and `h-1`.

Consider the subfamily
`B2fam(L,h) := { S_{p,q} : p+q+2=h, p >= L-2, 0 <= q <= L-3 }`.
For `S_{p,q} in B2fam(L,h)` let
`y0 := p-L+2`, `y2 := h-L+1`, and `F := S[y0, y0+lambda) = A^{lambda-1} C`.

This is a concrete band subfamily: it contains Witness B2 of [band-two-block-506.md](band-two-block-506.md) (`L=1000,h=1600,p=1098,q=500`).

## 3. Exact end-pattern boundary

**Proposition EPB (end-pattern boundary on `B2fam`).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, and let `k:=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`. Then:

1. `F = A^{lambda-1}C` has `c(F)=1`; its only cyclic anchor is `y0`. (Moreover `S_{p,q}` is primitive iff `p != q`; the count argument does not use primitivity.)
2. The only possible cyclic anchors of the end pattern `E_k(F)` are `y0` and `y2` (the two positions whose offset `lambda-1` is a `C` in `S_{p,q}`); hence `c(E_k(F)) in {1,2}`.
3. `c(E_k(F)) = 2` (end pattern is shadowed / obstructed) iff
   `q >= b_2-1` and `q <= L-3-b_1`.
4. `c(E_k(F)) = 1 = c(F)` (end pattern is a certificate) iff
   `q <= b_2-2` or `q >= L-2-b_1`.
5. Therefore, within `B2fam(L,h)`, the end-regime two-block family certifies `F` by the end pattern exactly in case (4), and fails to certify `F` by the end pattern exactly in case (3). In case (3) the contiguous `k`-mers of `F` are also not unique certificates in the named witnesses (B2 has contiguous minimum 2); the general contiguous-k-mer count in case (3) is not needed here and is left to the verifier/witness rows.

*Proof.* (1) The window anchor condition is $S[y+lambda-1]=C$ iff $y+L-2 \in \{p,h-1\}$ iff $y\in\{y0,y2\}$. At $y0$ the preceding $lambda-1=L-2$ letters are $A^{L-2}$ (since $p>=L-2$), so $y0$ is an anchor of $F$. At $y2=h-L+1$, the window requires $S[h-L+1 .. h-2]=A^{L-2}$, but $q<=L-3$ means only $q$ of these positions lie in the second $A$-run before the terminal $C$; equivalently $h-L+1 <= p$ and the interval hits $p$ unless $q>=L-2$. Since $q<=L-3$, $y2$ is not an anchor. Thus $c(F)=1$. Primitivity: a nontrivial rotation $d$ maps the $C$-set $\{p,h-1\}$ to itself, so either $d=0$ or $d=q+1=p+1$ and $p=q$; hence primitive iff $p!=q$.

(2) $E_k(F)$ contains the point $(lambda-1, C)$, since $lambda-1 \in [lambda-b_2, lambda)$ (because $b_2>=1$ for $k>=1$). Therefore any anchor $y$ of $E_k(F)$ satisfies $S[y+lambda-1]=C$, hence $y\in\{y0,y2\}$. Since $c(E_k(F))>=c(F)=1$ by Lemma C2(1) [imported, audited] and anchors are a subset of $\{y0,y2\}$, we get $c(E_k(F))\in\{1,2\}$.

(3) Anchor $y0$ matches $E_k(F)$ because $F$ occurs at $y0$. Anchor $y2$ matches the right block $A^{b_2-1}C$ iff $S[h-b_2 .. h-2]=A^{b_2-1}$, i.e. iff $q>=b_2-1$. Anchor $y2$ matches the left block $A^{b_1}$ iff $S[y2 .. y2+b_1-1]$ lies inside the first $A$-run: since $y2=p+q+3-L <= p$ (by $q<=L-3$), this holds iff $y2+b_1-1 <= p-1$, i.e. $q <= L-3-b_1$. Both hold together iff $q>=b_2-1$ and $q<=L-3-b_1$.

(4) Immediate from (2),(3) and $c(F)=1$.

(5) The first sentence is (4),(3). The witness-row contiguous minimum is a finite check (verifier block B/C). ∎

*Remark (scope of (5)).* The "every contiguous $k$-mer has count >=2" argument in (5) is a simple sufficient check (two occurrences of $A^k$). The verifier gives the exact contiguous-minimum for the named witnesses.

## 4. Concrete witnesses (band, L=1000)

All witnesses have `L=1000`, `lambda=999`, and lie in the band `L < h < 2L`.

| witness | h | p | q | k=k_S(h) | (b1,b2) | c(F) | c(E_k(F)) | end-pattern status | source |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| B2 (obstruction) | 1600 | 1098 | 500 | 33 | (17,16) | 1 | 2 | shadowed (both blocks) | [band-two-block-506.md](band-two-block-506.md) |
| C1 (certificate, small q) | 1600 | 1588 | 10 | 33 | (17,16) | 1 | 1 | certificate (right block unshadowed: q=10 < 15) | this note |
| C2 (certificate, large q) | 1999 | 1007 | 990 | 34 | (17,17) | 1 | 1 | certificate (left block unshadowed: q=990 > 980) | this note |

Note: for `h=1600,L=1000` the subfamily condition `p>=L-2` implies `q <= h-L = 600`, so the large-`q` certificate side (`q >= L-2-b_1 = 981`) is empty at that `h`; C2 uses the band-top height `h=1999` where `q` can reach 997.

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit word, confirms the boundary inequalities, and confirms B2's contiguous-k-mer minimum is 2.

## 5. Consequence and boundary

[proved] Proposition EPB gives an exact two-way boundary on the concrete band subfamily `B2fam`: the fixed end pattern is a certificate exactly on the complement of the explicit inequality window `b_2-1 <= q <= L-3-b_1`, and is an obstruction exactly on that window. This is a small exact certificate/obstruction classification, not a closure claim.

[imported] Witness B2 is the obstruction case and is already recorded as the SHADOW-in-band obstruction ([band-two-block-506.md](band-two-block-506.md), Corollary B3). C1/C2 are certificate cases in the same subfamily.

[open] This does not classify all band windows, does not prove completeness of the end pattern outside `B2fam`, does not settle `EA_k` completeness, does not decide B2/C1/C2 membership in `C_506(1000)`, and does not close the band or milestone 2.

## 6. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band_hlt2L.py` (stdlib only) prints `OK: verify_506_two_block_band_hlt2L.py passed (A,B,C,L)` and exits 0. `--mutate` flips one checked claim per block, expects all blocks to catch it, and exits 1 when all are caught. Blocks:
- **[A]** Band/regime arithmetic: `Full(2L)` false for `L=400..20000` and sampled `L` up to `10^6`; `L=1000` scale values `k(2000)=34`, `k(4000)=37`, `k(8000)=40`.
- **[B]** Proposition EPB on explicit witnesses: B2 obstruction, C1/C2 certificates, boundary inequalities, `c(F)=1`, `c(E_k(F))` values, anchor sets, contiguous-k-mer minimum for B2.
- **[C]** Exhaustive boundary check over `B2fam(1000,h)` for `h in {1200,1600,1999}`: for every admissible `q`, `c(E_k(F))==2` iff the inequality window holds, and anchors are subset of `{y0,y2}`.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, `C_506` membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 7. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in the band `L < h < 2L` for a concrete subfamily, where only end patterns are affordable.
- **Result.** On the concrete two-`C` band subfamily `B2fam(L,h) = {A^p C A^q C : p+q+2=h, p>=L-2, 0<=q<=L-3}` the end pattern of the unique-exit window `F=A^{L-2}C` has only the two `C`-anchors `y0,y2` and is a certificate iff `q <= b_2-1-1` or `q >= L-2-b_1`, and is shadowed/obstructed iff `b_2-1 <= q <= L-3-b_1` (Proposition EPB). B2 is the obstruction witness; C1/C2 are certificate witnesses in the same subfamily.
- **Epistemic class.** `[proved]` Proposition EPB and the anchor argument; `[imported]` Lemma B1/REG/C2 from cited audited notes; `[finite check]` all witness counts/boundary checks in the verifier; `[open]` anything outside this subfamily, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; primitive cyclic singleton-fibre truth context as in #506 (primitivity/`C_506` not claimed for all `B2fam` members, only checked for named witnesses where stated).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band_hlt2L.py` (`OK`, exit 0; `--mutate` catches all blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet records the exact boundary (including the failing B2 case) rather than claiming end-pattern completeness.
- **Recommended next packet.** Extend the boundary to a larger concrete band subfamily (e.g. two-`C` windows with variable split, or multi-`C` with controlled right block), or give an affordable data-chosen end-anchored certificate/refutation for one such subfamily; keep it small and finite-checked.
- **Branch/commit.** `research/506-s51-twoblock-band-hlt2L-20261231` (this packet).
