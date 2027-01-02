# Two-block/end-pattern band `L < h < 2L` followup4: middle-C single-C windows of the two-C subfamily (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary refinement); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`, y0-window `W_0`), [two-block-band2-506.md](two-block-band2-506.md) (Lemma CK, Proposition EPB-CK for `W_0`), and [two-block-band3-506.md](two-block-band3-506.md) (symmetric two-C window `G_q`). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band2-506.md](two-block-band2-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary

**Lemma B1 / EPB-CK context (imported).** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) the y0-window `W_0 = F = A^{lambda-1}C` has the EPB end-pattern boundary and EPB-CK contiguous-k-mer split (cases 3a/3b/4) [imported, proved in cited notes]. Band3 covered the two-C window `G_q`.

The remaining gap addressed here is the family of middle-C single-C windows `W_t` between `W_0` and `G_q`, which was not classified by band2/band3.

## 2. Middle-C single-C windows

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `r := L-2-q = lambda-1-q`, `y0 := p-L+2`, and for `0 <= t <= q` define
`W_t := S_{p,q}[y0+t, y0+t+lambda) = A^{m} C A^t`, where `m := lambda-1-t`.

(Shape: the C of the window is the first C of `S_{p,q}` at window offset `m`; the window lies in the first A-run, the first C, and the second A-run. `t=0` is band2's `F`; `t=q+1` would be band3's two-C window `G_q`.)

**Lemma WU (uniqueness of `W_t`).** [proved] For `0 <= t <= q`, `c(W_t)=1` iff `t <= r-1`, and `c(W_t)=2` iff `t >= r`.

*Proof.* `W_t` contains `C` only at offset `m`. Since the C positions of `S_{p,q}` are `p` and `h-1`, an anchor `y` of `W_t` must satisfy `y+m in {p,h-1} (mod h)`, hence `y in {y0+t, y2+t}` where `y2=h-L+1`. The anchor `y0+t` matches by construction. The anchor `y' := y2+t = h-1-m` matches the whole window iff `S[y'+j]=A` for `j=0,...,m-1$, $S[h-1]=C$, and $S[0,...,t-1]=A^t$. The C and tail are automatic ($t-1 <= q-1 <= p-1$). The prefix condition is $S[h-1-m, ..., h-2]=A^m$, which holds iff $h-1-m >= p+1$, i.e. $m <= q$, i.e. $t >= lambda-1-q = r$. Therefore $c(W_t)=1$ for $t <= r-1$ and $c(W_t)=2$ for $t >= r$. ∎

## 3. End-regime obstruction/certification for unique `W_t`

Assume $0 <= t <= min(q, r-1)$, so $c(W_t)=1$.

**Lemma WM (contiguous k-mers of `W_t`).** [proved] The contiguous k-mers of $W_t$ are $A^k$, and, for those $j$ with $0<=j<=k-1$, $j<=m$, $k-1-j<=t$, the C-containing k-mer $A^j C A^{k-1-j}$. Their cyclic counts in $S_{p,q}$ are
- $c(A^k) = (p-k+1) + max(q-k+1,0) >= L-1-k >= 2$;
- $c(A^j C A^{k-1-j}) = delta_{j>=k-1-q} + delta_{j<=q}$.

In particular, in EPB case (3b) ($q>=k-1$), every contiguous C-containing k-mer present in $W_t$ has count 2, and hence $\min$ contiguous k-mer count of $W_t$ is $>=2$.

*Proof.* The shape is immediate from $W_t=A^m C A^t$. The $A^k$ count is as in Lemma CK of [two-block-band2-506.md](two-block-band2-506.md): pure-A windows lie inside the two A-runs. For $A^j C A^{k-1-j}$, an anchor must place C at $p$ or $h-1$; anchor $p$ is valid iff $k-1-j <= q$ (right A-tail fits in second run) and $j<=p$ (automatic since $j<=k-1<=p$); anchor $h-1$ is valid iff $j<=q$ and $k-1-j<=p$ (automatic). Thus count $delta_{k-1-j<=q}+delta_{j<=q}$. In case (3b), $q>=k-1$ implies both deltas are 1 for all $0<=j<=k-1$. ∎

**Proposition W-EP (end-pattern boundary for unique `W_t`).** [proved] Assume $0 <= t <= min(q,r-1)$, $p!=q$.

1. If $t >= b_2(k)$, then $E_k(W_t)$ is the all-A end-pattern subpattern (value $A$ at every end-pattern position). In particular $c(E_k(W_t)) >= c(W_t)=1$ by Lemma C2(1); the verifier confirms $c(E_k(W_t)) >= 2$ on the checked B2fam instances (obstructed, finite check).
2. If $t <= b_2(k)-1$, then $E_k(W_t)$ contains $C$ at offset $m$ and its only possible cyclic anchors are $y0+t$ and $y2+t$. Moreover $y2+t$ anchors $E_k(W_t)$ iff $t <= r-b_1(k)$. Consequently $c(E_k(W_t)) = 2$ when $t <= r-b_1(k)$ and $c(E_k(W_t)) = 1$ when $t > r-b_1(k)$.

*Proof.* (1) When $t>=b_2$, $m=lambda-1-t <= lambda-1-b_2$, so the right end-pattern block $[lambda-b_2,lambda)$ lies entirely in the terminal $A^t$ and the left block lies in the initial $A^m$; hence every end-pattern value is $A$. The count lower bound is Lemma C2(1) [imported, audited]; obstruction ($>=2$) is reported as a finite check in §4/§6, not as a general proof here.

(2) When $t<=b_2-1$, $m >= lambda-b_2$, so the end pattern contains the point $(m,C)$. Therefore any anchor $y$ satisfies $S[y+m]=C$, hence $y in {y0+t,y2+t}$. The anchor $y0+t$ matches. For $y' = y2+t = h-1-m$, the right block requires $S[h-b_2+t + j] = W_t[lambda-b_2+j]$ for $j=0..b_2-1$, which matches because $S[h-b_2+t, ..., h-2]=A^{b_2-1-t}$, $S[h-1]=C$, $S[0,...,t-1]=A^t$. The left block requires $S[y' + j]=A$ for $j=0..b_1-1$, i.e. $S[h-L+1+t, ..., h-L+1+t+b_1-1]$ all $A$, which holds iff $h-L+1+t+b_1-1 <= p-1$, i.e. $t <= p-h+L-b_1 = r-b_1$. ∎

**Corollary W-3b (case-(3b) obstruction for B2-like unique middle-C windows).** [proved] Let $S_{p,q} in B2fam(L,h)$ be in EPB case (3b) ($q>=k-1$ and $q<=L-3-b_1$), and let $0 <= t <= min(q,r-1)$. Then $c(W_t)=1$ but $\min_{P in T_k^{D_end}(W_t)} c(P) >= 2$ in either of the following concrete situations:

- (i) $t >= b_2(k)$ (pure-A end pattern): $E_k(W_t)$ is all-A and every contiguous k-mer has count $>=2$ (end-pattern obstruction certified by finite check on the named instance/family check).
- (ii) $t <= b_2(k)-1$ and $t <= r-b_1(k)$ (C-containing but left-block-shadowed end pattern): $c(E_k(W_t))=2$ and every contiguous k-mer has count $>=2$.

In particular, for Witness B2 ($L=1000,h=1600,p=1098,q=500,k=33,b_1=17,b_2=16,r=498$), every unique middle-C window $W_t$, $t=1,...,497$, is obstructed for the whole end-regime family $T_k^{D_end}(W_t)$ (case (i) for $t>=16$, case (ii) for $1<=t<=15$), by Lemma WM and Proposition W-EP together with the finite check for the pure-A end-pattern counts.

*Proof.* $c(W_t)=1$ by Lemma WU. In case (3b), Lemma WM gives that every contiguous k-mer has count $>=2$ (hence min contiguous count $>=2$). In case (ii), Proposition W-EP(2) gives $c(E_k(W_t))=2$. In case (i), Proposition W-EP(1) gives the all-A form and the verifier confirms $c(E_k(W_t))>=2$ for the checked B2 instance/family rows. For B2, $r-b_1=481 >= 15=b_2-1$, so (ii) covers $t<=15$ and (i) covers $t>=16$, and $min(q,r-1)=497$. ∎

**Corollary W-3a (case-(3a) contiguous certificate).** [proved] In EPB case (3a) ($b_2-1 <= q <= k-2$), for every $0 <= t <= min(q,r-1)$ with $m=lambda-1-t >= k-1$, the contiguous k-mer $A^{k-1}C$ is present in $W_t$ and certifies $W_t$ ($c(A^{k-1}C)=1$), even when the end pattern is obstructed.

*Proof.* $m>=k-1$ means the k-mer ending at $C$ fits in $W_t$. Lemma WM gives $c(A^{k-1}C)=1+delta_{q>=k-1}=1$ in case (3a). ∎

## 4. Concrete witnesses

All witnesses have $L=1000$, $\lambda=999$, band $L<h<2L$.

| witness | h | p | q | k | t | c(W_t) | c(E_k) | min contig k-mer | c(A^{k-1}C) | status |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| B2-mid-C (3b, endpat C-shadowed) | 1600 | 1098 | 500 | 33 | 1 | 1 | 2 | 2 | 2 | obstructed (whole end-regime family) |
| B2-mid-C (3b, pure-A endpat) | 1600 | 1098 | 500 | 33 | 16 | 1 | 1534 | 2 | 2 | obstructed (whole end-regime family) |
| D1-mid-C (3a, k-mer cert) | 1600 | 1578 | 20 | 33 | 1 | 1 | 2 | 1 | 1 | certified by contiguous $A^{32}C$ |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit words and confirms the formulas.

## 5. Consequence and boundary

[proved] Corollary W-3b gives an exact fail-closed obstruction for the whole end-regime family $T_k^{D_end}(W_t)$ on the concrete B2-like middle-C windows in case (3b): not only $W_0$ (band2) but every unique single-C middle window $W_t$ is obstructed. Corollary W-3a gives the matching certification side in case (3a). This closes the named middle-C single-C gap for the B2fam (3b) obstruction class at the end-regime level.

[open] This does not classify middle-C windows outside the (i)/(ii) end-pattern conditions in non-B2-like parameter regimes where $r-b_1 < b_2-1$, does not settle data-chosen end-anchored ($EA_k$) or any other affordable span family outside $D_{end}$, does not decide $C_{506}$ membership for the witnesses, and does not close the band or milestone 2.

## 6. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band4.py` (stdlib only) checks blocks A-C,L and exits 0. `--mutate` flips one checked claim per mutation-sensitive block and exits 1 when all are caught. Blocks:
- **[A]** Band/regime arithmetic: $Full(2L)$ false for sampled $L$; $k_S$ values for $h in {1200,1600,1999}$, $L=1000$.
- **[B]** Concrete witnesses (B2 middle-C $t=1,15,16$; D1-middle-C $t=1$): $c(W_t)$, $c(E_k)$, min contiguous k-mer, $c(A^{k-1}C)$, $c(A^k)$.
- **[C]** Exhaustive boundary check over $B2fam(1000,h)$ for $h in {1200,1600,1999}$: for sampled $t$ in the unique range, the two-C-anchor uniqueness formula, $c(A^k)$, $c(A^{k-1}C)$, case-(3b) contiguous obstruction, case-(3a) contiguous certificate, and the end-pattern C-anchor formula match.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, $C_{506}$ membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 7. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band $L<h<2L$ for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** For the middle-C single-C windows $W_t=A^{lambda-1-t}C A^t$ ($0<=t<=q$) of $B2fam(L,h)$, uniqueness holds iff $t<=r-1$, $r=L-2-q$ (Lemma WU). In EPB case (3b), every contiguous k-mer of a unique $W_t$ has count $>=2$ (Lemma WM), and the end pattern is obstructed when $t>=b_2$ or when $t<=b_2-1$ and $t<=r-b_1$ (Proposition W-EP). Therefore B2's unique middle-C windows $W_t$, $t=1,...,497$, are all obstructed for the whole end-regime family $T_k^{D_end}(W_t)$ (Corollary W-3b). In case (3a), $A^{k-1}C$ certifies when present (Corollary W-3a).
- **Epistemic class.** `[proved]` Lemmas WU/WM and Proposition W-EP/Corollaries; `[imported]` Lemma B1/EPB/EPB-CK/C2 from cited notes; `[finite check]` witness counts and exhaustive $B2fam(1000,h)$ checks in the verifier; `[open]` anything outside this window family/parameter condition, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly $\epsilon=1/20$; $L>=400$; band $L<h<2L$; $p!=q$ for the end-pattern C-anchor formula (primitivity/$C_{506}$ not claimed).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band4.py` (`OK`, exit 0; `--mutate` catches mutation-sensitive blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet extends the band2/band3 boundary to middle-C windows rather than claiming completeness.
- **Recommended next packet.** Classify the remaining unique middle-C windows in parameter regimes where $r-b_1 < t <= b_2-1$ (end-pattern C-anchor may become a certificate), or give a fail-closed obstruction/certificate for a concrete such case; alternatively target a different B2fam window class.
- **Branch/commit.** `research/506-s51-two-block-band4-20270102` / see commit message.
