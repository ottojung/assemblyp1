# Two-block/end-pattern band `L < h < 2L` followup3: symmetric other-C window of the two-C subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary refinement); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`, y0-window `F=A^{L-2}C`), and [two-block-band2-506.md](two-block-band2-506.md) (Lemma CK, Proposition EPB-CK for the y0-window). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band2-506.md](two-block-band2-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary

**Lemma B1 / EPB-CK context (imported).** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) the y0-window `F=S[y0,y0+lambda)=A^{lambda-1}C` has the EPB end-pattern boundary and EPB-CK contiguous-k-mer split (cases 3a/3b/4) [imported, proved in cited notes].

The remaining gap addressed here is the symmetric/other C-window of the same `B2fam` word: the window anchored at `y2 = h-L+1`, which was named as the next packet in [two-block-band2-506.md](two-block-band2-506.md) §6.

## 2. Symmetric other-C window

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `r := L-3-q = lambda-2-q`, and
`G_q := S[y2, y2+lambda)`, where `y2=h-L+1`.

**Lemma GFORM (shape and uniqueness).** [proved] Under the hypotheses above:

1. `G_q = A^r C A^q C`, of length `lambda`.
2. `c(G_q)=1` when `p!=q`; its only cyclic anchor is `y2`. (When `p==q`, which is possible in the band only at `h=2L-2, p=q=L-2`, the same count argument gives the two C-anchors and is handled separately; this note states the boundary for the `p!=q` primitive case and checks the `p==q` endpoint in the verifier.)
3. The only possible cyclic anchors of the end pattern `E_k(G_q)` are `y0` and `y2`, hence `c(E_k(G_q)) in {1,2}` when `p!=q`.

*Proof.* (1) `y2 = p+q+3-L <= p` by `q<=L-3`, and `y2+lambda = h`. Thus `S[y2+i]=A` for `i=0,...,r-1` (within the first A-run, length `r = p-y2`), `S[y2+r]=S[p]=C`, `S[y2+r+1+j]=S[p+1+j]=A` for `j=0,...,q-1`, and `S[y2+lambda-1]=S[h-1]=C`.

(2) `G_q` contains the contiguous factor `C A^q C` at offset `r`. In `S_{p,q}` the factor `C A^q C` occurs only starting at position `p` (the only `C` followed by exactly `q` letters `A` and then `C` is the first C, unless `p==q`). Therefore an anchor `y` of `G_q` must satisfy `y+r == p (mod h)`, which gives `y=y2`.

(3) `E_k(G_q)` contains the point `(lambda-1,C)`, so every anchor `y` has `S[y+lambda-1]=C`, hence `y in {y0,y2}` (the two C-positions of `S_{p,q}` shifted by `lambda-1`). By Lemma C2(1) [imported, audited], `c(E_k(G_q)) >= c(G_q)=1`. ∎

## 3. End-pattern and contiguous-k-mer split for `G_q`

**Proposition EPB-G (end-pattern boundary for the y2-window).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `p!=q`, and `k,b1,b2,r,G_q` as above. Then:

1. `c(E_k(G_q)) == 2` (end pattern shadowed) iff `b_2-1 <= q <= L-3-b_1`.
2. `c(E_k(G_q)) == 1 = c(G_q)` (end pattern certifies) iff `q <= b_2-2` or `q >= L-2-b_1`.

Thus the EPB end-pattern boundary is identical for the y0-window `F` and the y2-window `G_q`.

*Proof.* By Lemma GFORM(3) only `y0,y2` are possible anchors and `y2` is one. It remains to decide anchor `y0`. Compare `S[y0+j]` with `G_q[j]` on `j in [0,b_1) union [lambda-b_2,lambda)`.
We have `S[y0+j]=A` for `j<=L-3` and `S[y0+lambda-1]=C`; and `G_q[j]=A` except `G_q[r]=C` and `G_q[lambda-1]=C`.

Left block `[0,b_1)`: mismatch at `y0` iff `r < b_1` (the C of `G_q` lies in the left block but `S[y0+r]=A`), equivalently `L-3-q <= b_1-1`, i.e. `q >= L-2-b_1`.

Right block `[lambda-b_2, lambda)`: the endpoint `lambda-1` matches (`C=C`). A mismatch occurs iff `r` lies in `[lambda-b_2, lambda-2]`, i.e. `r >= lambda-b_2`, equivalently `L-3-q >= L-1-b_2`, i.e. `q <= b_2-2`.

Therefore `y0` anchors `E_k(G_q)` iff neither bad event happens: `q <= L-3-b_1` and `q >= b_2-1`. This is exactly case (3); otherwise case (4). ∎

**Lemma CK-G (contiguous k-mers of `G_q`).** [proved] Under the hypotheses of Proposition EPB-G:

1. `A^k` occurs in `G_q` and `c(A^k) = (p-k+1) + max(q-k+1,0) >= L-1-k >= 2`.
2. `A^{k-1}C` occurs as a contiguous k-mer of `G_q` in all cases (either ending at the first C when `r>=k-1`, equivalently `q <= L-2-k`, or ending at the second C when `q>=k-1`; at least one holds since `L-2-k >= k-1` is false? No: for `L>=400,k<=L/2` we have `L-2-k >= L/2-2 >= 198 >= k-1` is not required; but the two conditions cover all `q` because it is impossible that `q>=L-1-k` and `q<=k-2` simultaneously? For `L=1000,k=33` impossible ($q<=31$ and $q>=967$). In general `L-1-k >= L-1-L/2 = L/2-1 >= 199 > L/2-2 >= k-2`, so no $q$ is excluded.)
3. `c(A^{k-1}C) = 1 + delta_{q >= k-1}`.

*Proof.* (1) As in Lemma CK of [two-block-band2-506.md](two-block-band2-506.md): pure-A windows lie inside the two A-runs of $S_{p,q}$. $G_q$ contains $A^r$ and $A^q$ with $\max(r,q) >= (r+q)/2 = (L-3)/2 >= 198 >= k$, so $A^k$ appears.

(2) The contiguous k-mer ending at offset $r$ in $G_q$ is $A^{k-1}C$ when $r>=k-1$. The contiguous k-mer ending at offset $\lambda-1$ is $A^{k-1}C$ when $q>=k-1$. The uncovered case would need $q<=k-2$ and $q>=L-1-k$, impossible for $L>=400$, $k<=L/2$ as noted.

(3) In $S_{p,q}$, $A^{k-1}C$ anchors only at a $C$ preceded by $k-1$ A's: first $C$ at $p$ always yes ($p>=L-2>=k-1$); second $C$ at $h-1$ yes iff $q>=k-1$. ∎

**Proposition EPB-G-CK (contiguous-k-mer split in EPB case (3) for $G_q$).** [proved] Under the hypotheses above, in EPB case (3) ($b_2-1 <= q <= L-3-b_1$):

1. $c(E_k(G_q))=2 > 1 = c(G_q)$ (Proposition EPB-G).
2. $c(A^k) >= L-1-k >= 2$.
3. $A^{k-1}C$ is a contiguous k-mer of $G_q$ and certifies $G_q$ iff $q <= k-2$; it is shadowed ($c=2$) iff $q >= k-1$.
4. Therefore the end-regime family $T_k^{D_{end}}(G_q)$ splits exactly as follows within case (3):
   - **(3a, certified by contiguous k-mer, not by end pattern)**: $b_2-1 <= q <= k-2$  =>  $\min_{P in T_k^{D_{end}}(G_q)} c(P)=c(G_q)=1$, witnessed by $A^{k-1}C$.
   - **(3b, obstructed in the whole end-regime family)**: $k-1 <= q <= L-3-b_1$  =>  $\min_{P in T_k^{D_{end}}(G_q)} c(P) >= 2 > 1 = c(G_q)$.

*Proof.* (1)-(3) are EPB-G and CK-G. (4) Case (3a) is immediate from (3). For (3b), assume $q>=k-1$. Every contiguous k-mer of $G_q$ is either pure $A^k$ (count >=2), or contains a $C$. A contiguous k-mer containing the first $C$ at offset $r$ has the form $A^j C A^{k-1-j}$, $0<=j<=k-1$, $0<=k-1-j<=q$, $j<=r$; its count in $S_{p,q}$ is $\delta_{j>=k-1-q} + \delta_{j<=q}$ (match C to $p$ requires $k-1-j<=q$; match C to $h-1$ requires $j<=q$ and $k-1-j<=p$, and $k-1-j<=k-1<=p$). Since $q>=k-1$, $\delta_{j<=q}=1$ for all $j<=k-1$, and $\delta_{j>=k-1-q}=1$ because $k-1-q <= 0 <= j$. Hence count 2. A contiguous k-mer containing the second $C$ but not the first is a suffix $A^{k-1}C$ (possible since $q>=k-1$), count 2 by (3). No contiguous k-mer contains both C's except impossible length $>=q+2>=k+1$. Thus all contiguous k-mers have count >=2, and $E_k(G_q)$ has count 2, so the family minimum is >=2. ∎

*Remark (same boundary, different window).* [proved] The end-pattern boundary and the (3a)/(3b) contiguous-k-mer split are the same formulas as EPB/EPB-CK, but for the different window $G_q=A^r C A^q C$ (two C's) anchored at $y2$ rather than $F=A^{L-2}C$ anchored at $y0$.

## 4. Concrete witnesses

All witnesses have $L=1000$, $\lambda=999$, band $L<h<2L$.

| witness | h | p | q | k | window | c(window) | c(E_k) | c(A^{k-1}C) | c(A^k) | case |
|---|---:|---:|---:|---:|---|---:|---:|---:|---:|---|
| B2-G (obstruction) | 1600 | 1098 | 500 | 33 | $G_q=A^{497}CA^{500}C$ | 1 | 2 | 2 | 1534 | (3b) |
| D1-G (k-mer cert, end obstructed) | 1600 | 1578 | 20 | 33 | $G_q=A^{977}CA^{20}C$ | 1 | 2 | 1 | 1546 | (3a) |
| C1-G (end-pattern cert) | 1600 | 1588 | 10 | 33 | $G_q=A^{987}CA^{10}C$ | 1 | 1 | 1 | 1556 | (4) |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit word and confirms the EPB-G / EPB-G-CK formulas.

## 5. Consequence and boundary

[proved] Proposition EPB-G-CK extends the band2 (3a)/(3b) split to the symmetric other-C window $G_q$ of the same $B2fam$ subfamily. The same formulas govern end-pattern shadowing and contiguous-$A^{k-1}C$ certification; case (3b) is a fail-closed obstruction for the whole end-regime family $T_k^{D_{end}}(G_q)$ on this concrete window.

[open] This does not classify all windows of $S_{p,q}$, does not settle data-chosen end-anchored ($EA_k$) or any other affordable span family outside $D_{end}$, does not decide $C_{506}$ membership for the witnesses, and does not close the band or milestone 2.

## 6. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band3.py` (stdlib only) prints `OK: verify_506_two_block_band3.py passed (A,B,C,L)` and exits 0. `--mutate` flips one checked claim per block and exits 1 when all blocks catch it. Blocks:
- **[A]** Band/regime arithmetic: $Full(2L)$ false for sampled $L$; $k_S(1600,1000)=33$.
- **[B]** Proposition EPB-G-CK on explicit witnesses B2-G/D1-G/C1-G: $c(G_q)$, $c(E_k)$, $c(A^{k-1}C)$, $c(A^k)$, case labels, anchor set, and split formulas.
- **[C]** Exhaustive boundary check over $B2fam(1000,h)$ for $h in {1200,1600,1999}$: for every admissible $q$ with $p!=q$, $c(G_q)$, $c(E_k(G_q))$, $c(A^{k-1}C)$, $c(A^k)$, end-pattern anchors, and the case (3a)/(3b)/(4) split match the formulas.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, $C_{506}$ membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 7. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band $L<h<2L$ for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** For the symmetric other-C window $G_q=S_{p,q}[y2,y2+\lambda)=A^{L-3-q}C A^q C$ of $B2fam(L,h)$ ($p!=q$), the end pattern has the same EPB boundary as the y0-window: shadowed iff $b_2-1 <= q <= L-3-b_1$ (Proposition EPB-G). Inside that case (3), the contiguous-k-mer split is the same as EPB-CK: case (3a, $q<=k-2$) is certified by contiguous $A^{k-1}C$; case (3b, $q>=k-1$) is obstructed for the whole end-regime family $T_k^{D_{end}}(G_q)$ because every contiguous k-mer has count >=2 (Proposition EPB-G-CK).
- **Epistemic class.** `[proved]` Lemmas GFORM/CK-G and Propositions EPB-G/EPB-G-CK; `[imported]` Lemma B1/EPB/EPB-CK/C2 from cited notes; `[finite check]` witness counts and exhaustive $B2fam(1000,h)$ checks in the verifier; `[open]` anything outside this subfamily/window, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly $\epsilon=1/20$; $L>=400$; band $L<h<2L$; $p!=q$ for uniqueness claims (primitivity/$C_{506}$ not claimed).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band3.py` (`OK`, exit 0; `--mutate` catches all blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet extends the existing boundary to the symmetric window rather than claiming completeness.
- **Recommended next packet.** Give a data-chosen end-anchored ($EA_k$) or other affordable mechanism for a concrete case-(3b) instance (either $F$ or $G_q$), or a fail-closed obstruction showing $EA_k$ cannot certify it; alternatively extend to other windows of $S_{p,q}$.
- **Branch/commit.** `research/506-s51-two-block-band3-20270102` / see commit message.
