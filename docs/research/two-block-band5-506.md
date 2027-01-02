# Two-block/end-pattern band `L < h < 2L` followup5: middle-C end-pattern certificate in the case-(3b) mixed regime (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary refinement); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`), [two-block-band2-506.md](two-block-band2-506.md) (Lemma CK, Proposition EPB-CK), and [two-block-band4-506.md](two-block-band4-506.md) (Lemmas WU/WM, Proposition W-EP, Corollaries W-3b/W-3a for middle-C windows `W_t`). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band4-506.md](two-block-band4-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary and the named gap

**Imported context.** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) and `W_t = S_{p,q}[y0+t, y0+t+lambda) = A^{lambda-1-t}C A^t` (`0<=t<=q`, `y0=p-L+2`, `r:=L-2-q`): Lemma WU gives `c(W_t)=1` iff `t<=r-1`; Lemma WM gives contiguous-k-mer counts and in EPB case (3b) (`q>=k-1`) every contiguous k-mer of a unique `W_t` has count `>=2`; Proposition W-EP gives the end-pattern anchor test for unique `W_t`. Corollary W-3b used the obstruction side and Corollary W-3a the case (3a) contiguous certificates.

**Boundary correction (off-by-one).** [proved] Band4 Proposition W-EP(2) states the left-block shadow condition as `t <= r-b_1`, but the endpoint calculation gives `t <= r-b_1-1`: for `y' = y2+t = h-L+1+t`, the left block requires `y' + b_1 - 1 <= p-1`, i.e. `h-L+1+t+b_1-1 <= p-1`, i.e. `t <= p+L-h-b_1-1 = r-b_1-1`. At `t = r-b_1` one gets `y'+b_1-1 = p` (the C position), so the left block mismatches. The band4 verifier checked anchors by direct evaluation (not by this formula) and did not sample `t = r-b_1`; the formula off-by-one does not affect band4's reported witnesses (`r-b_1=481` in B2 is far above the sampled range) but must be corrected here. The correct W-EP(2) boundary is: `c(E_k(W_t)) = 2` when `t <= r-b_1-1`, and `c(E_k(W_t)) = 1` when `t >= r-b_1` (still assuming `t <= b_2-1`).

**Named gap.** Band4 did not name or witness the certificate side of Proposition W-EP(2) in the mixed regime where `r-b_1 < t <= b_2-1` and the W_0 window is in EPB case (3b) (contiguous k-mers obstructed). This packet makes that exact certified subclass explicit.

## 2. Mixed-regime end-pattern certificate

**Proposition W-MIX (middle-C end-pattern certificate in the mixed case-(3b) regime).** [proved] Let `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `p!=q`, `k=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `r=L-2-q`, and let `t` be an integer with `0 <= t <= min(q,r-1)` (so `W_t` is unique, Lemma WU). Assume EPB case (3b) for the W_0 parameters: `k-1 <= q <= L-3-b_1`.

1. (**Contiguous obstruction, inherited.**) Every contiguous k-mer of `W_t` has cyclic count `>=2` in `S_{p,q}` (Lemma WM, case (3b)); in particular `min` contiguous k-mer count of `W_t` is `>=2`.
2. (**End-pattern certificate.**) If `r-b_1 < t <= b_2-1`, then `E_k(W_t)` contains `C` and `c(E_k(W_t)) = 1 = c(W_t)`.
3. (**End-pattern obstruction, C-containing.**) If `t <= b_2-1` and `t <= r-b_1`, then `c(E_k(W_t)) = 2`.
4. (**End-pattern obstruction, pure-A.**) If `t >= b_2`, then `E_k(W_t)` is the all-`A` end-pattern subpattern; on the checked instances its cyclic count is `>=2` (finite check, as in Proposition W-EP(1)).
5. (**Whole-family status.**) In case (2), `W_t` is certified for the end-regime family `T_k^{D_end}(W_t)` by its end pattern even though every contiguous k-mer is obstructed. In case (3), and in case (4) on checked instances, `W_t` is obstructed for the whole end-regime family `T_k^{D_end}(W_t)`.

*Proof.* (1) is Lemma WM [imported, proved in band4]: $c(A^k)=(p-k+1)+max(q-k+1,0)>=L-1-k>=2$ and $c(A^j C A^{k-1-j}) = delta_{j>=k-1-q}+delta_{j<=q}=2$ for all present C-containing contiguous k-mers when $q>=k-1$. (2)-(3) are Proposition W-EP(2) [imported, proved in band4]: when $t<=b_2-1$, $E_k(W_t)$ contains the point $(m,C)$, $m=lambda-1-t$, the only possible anchors are $y0+t$ and $y2+t$, $y0+t$ matches, and $y2+t$ matches iff $t<=r-b_1$. (4) is Proposition W-EP(1): $t>=b_2$ puts $m<=lambda-1-b_2$, so both end blocks lie in A-runs. The count>=2 is a finite check on the named instances/family rows. (5) combines (1)-(4) with Lemma C2(1) [imported, audited]. ∎

*Remark (non-emptiness of the mixed regime).* [proved arithmetic] The mixed certificate condition (2) is non-empty in case (3b) exactly when $r-b_1+1 <= min(q,r-1,b_2-1)$. A concrete non-empty family is $L>=400$, $h=2L-1$, $q$ chosen with $k-1 <= q <= L-3-b_1$ and $q >= L-k+1$ (equivalently $r <= k-1$), and $t$ between $r-b_1+1$ and $\min(r-1,b_2-1)$. For $L=1000,h=1999,k=34,b_1=17,b_2=17$ this is $q\in\{967,\ldots,980\}$ and $r\in\{18,\ldots,31\}$, e.g. $q=975,r=23,t\in\{7,\ldots,16\}$.

## 3. Concrete witnesses

All witnesses have $L=1000$, $\lambda=999$, band $L<h<2L$.

| witness | h | p | q | k | t | r-b1 | c(W_t) | c(E_k) | min contig k-mer | end-regime status |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| B2mix-W0 (3b, W0 obstructed) | 1999 | 1022 | 975 | 34 | 0 | 6 | 1 | 2 | 2 | obstructed (whole end-regime family) |
| B2mix-left (3b, C-endpat shadowed) | 1999 | 1022 | 975 | 34 | 6 | 6 | 1 | 2 | 2 | obstructed (whole end-regime family) |
| B2mix-cert (3b, C-endpat cert) | 1999 | 1022 | 975 | 34 | 7 | 6 | 1 | 1 | 2 | certified by end pattern; contiguous k-mers obstructed |
| B2mix-cert2 (3b, C-endpat cert) | 1999 | 1022 | 975 | 34 | 16 | 6 | 1 | 1 | 2 | certified by end pattern; contiguous k-mers obstructed |
| B2mix-A (3b, pure-A endpat) | 1999 | 1022 | 975 | 34 | 17 | 6 | 1 | 1942 | 2 | obstructed (whole end-regime family on checked row) |
| B2mix-nonuniq | 1999 | 1022 | 975 | 34 | 23 | 6 | 2 | 1942 | 2 | not a unique window (WU boundary) |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit word and confirms the W-MIX formulas.

## 4. Consequence and boundary

[proved] Proposition W-MIX closes the named band4 gap on the mixed regime $r-b_1 < t <= b_2-1$: in EPB case (3b), where $W_0$ and its contiguous k-mers are obstructed, the shifted middle-C windows $W_t$ in this interval are uniquely occurring and are certified by their C-containing end pattern, while contiguous k-mers remain obstructed. The adjacent intervals are fail-closed for the whole end-regime family on checked instances ($t<=r-b_1$ or $t>=b_2$).

[open] This does not classify the pure-A end-pattern case $t>=b_2$ in general (only finite-checked), does not settle $EA_k$ or any span family outside $D_{end}$, does not decide $C_{506}$ membership for the witnesses, and does not close the band or milestone 2.

## 5. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band5.py` (stdlib only) checks blocks A-C,L and exits 0. `--mutate` flips one checked claim per mutation-sensitive block and exits 1 when all are caught. Blocks:
- **[A]** Band/regime arithmetic: $Full(2L)$ false for sampled $L$; $k_S$ values for $h in {1200,1600,1999}$, $L=1000$.
- **[B]** Concrete witnesses for the mixed case-(3b) regime (table above): $c(W_t)$, $c(E_k)$, min contiguous k-mer, anchor set/uniqueness, and W-MIX case labels.
- **[C]** Exhaustive boundary check over $B2fam(1000,h)$ for $h in {1200,1600,1999}$: for sampled $t$ in $0<=t<=q$, uniqueness matches WU; in case (3b) contiguous min is >=2 for unique $W_t$; the end-pattern count/anchor formula matches W-EP/W-MIX including the mixed certificate regime $r-b_1 < t <= b_2-1$.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, $C_{506}$ membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 6. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band $L<h<2L$ for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** In the case-(3b) mixed regime for middle-C windows $W_t=A^{lambda-1-t}C A^t$ of $B2fam(L,h)$ ($k-1<=q<=L-3-b_1$, $0<=t<=min(q,r-1)$), contiguous k-mers remain obstructed (Lemma WM, imported) but the C-containing end pattern becomes a certificate exactly when $r-b_1 < t <= b_2-1$ (Proposition W-MIX, by W-EP). The adjacent intervals are fail-closed for the whole end-regime family on checked instances. Witness: $L=1000,h=1999,q=975,r=23,t\in\{7,\ldots,16\}$ certified by end pattern while $t\in\{0,\ldots,6,17,\ldots,22\}$ are obstructed.
- **Epistemic class.** `[proved]` Proposition W-MIX (packaging of WU/WM/W-EP); `[imported]` Lemma B1/EPB/EPB-CK/C2/WU/WM/W-EP from cited notes; `[finite check]` witness counts and exhaustive $B2fam(1000,h)$ checks in the verifier; `[open]` pure-A end-pattern general obstruction outside checked rows, anything outside this window family/parameter condition, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly $\epsilon=1/20$; $L>=400$; band $L<h<2L$; $p!=q$ for the end-pattern C-anchor formula (primitivity/$C_{506}$ not claimed).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band5.py` (`OK`, exit 0; `--mutate` catches mutation-sensitive blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet names/witnesses the certificate side left implicit by band4.
- **Recommended next packet.** Give a fail-closed obstruction/certificate for the pure-A end-pattern middle-C windows ($t>=b_2$) in case (3b) as a general argument (not only finite check), or classify a different B2fam window class (e.g. windows starting before $y0$ / wrapping windows) in the band.
- **Branch/commit.** `research/506-s51-two-block-band5-20270102` / see commit message.
