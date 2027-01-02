# Two-block/end-pattern band `L < h < 2L`: contiguous-k-mer split inside the end-pattern-obstructed B2fam case (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (certificate/obstruction boundary refinement); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}` = k-mers union end pattern; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), and [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences of a sub-pattern `Q`. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. The end pattern of a `lambda`-window `F` is `E_k(F) = F|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}`. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary

**Lemma B1 / EPB context (imported).** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1 of [band-two-block-506.md](band-two-block-506.md)). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`), the window `F=S[y0,y0+lambda)=A^{lambda-1}C` has `c(F)=1`; its end pattern `E_k(F)` is shadowed (`c(E_k(F))=2`) exactly in EPB case (3): `b_2-1 <= q <= L-3-b_1`, and is a certificate exactly in EPB case (4): `q <= b_2-2` or `q >= L-2-b_1` (Proposition EPB of [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md)).

The remaining gap addressed here is EPB case (3): the end pattern is obstructed, but the end-regime family `T_k^{D_end}(F)` also contains contiguous `k`-mers. EPB left the contiguous-`k`-mer count in case (3) open (it only recorded B2's contiguous minimum 2).

## 2. Contiguous-k-mer split inside EPB case (3)

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, and `F=A^{lambda-1}C` as above.

**Lemma CK (contiguous k-mer counts for `F`).** [proved] The contiguous `k`-mers of `F` are exactly `A^k` (at every offset `i` with `0 <= i <= lambda-1-k`) and `A^{k-1}C` (at offset `i = lambda-k`). Their cyclic counts in `S_{p,q}` are
- `c(A^k) = (p-k+1) + max(q-k+1,0) >= p-k+1 >= L-1-k >= 2`;
- `c(A^{k-1}C) = 1 + delta_{q >= k-1}` (i.e. 1 if `q <= k-2`, else 2).

*Proof.* Since `F=A^{L-2}C` has length `lambda=L-1`, its length-`k` contiguous subwords are `F[i,i+k)=A^k` when `i+k <= L-2` and `F[L-1-k, L-1)=A^{k-1}C`. No other contiguous `k`-mers occur.

For `A^{k-1}C`: a cyclic occurrence ends at a `C` and is preceded by `k-1` `A`'s. The two `C` positions of `S_{p,q}` are `p` and `h-1`. The `k-1` letters before `p` are all `A` because `p >= L-2 >= k-1`. The `k-1` letters before `h-1` lie in the second `A`-run of length `q`, so they are all `A` iff `q >= k-1`. No other `C` exists, hence `c(A^{k-1}C)=1+delta_{q>=k-1}`.

For `A^k`: an occurrence cannot cross a `C` (it contains no `C`). It lies entirely in the first `A`-run iff its start `s` satisfies `0 <= s <= p-k` (`p-k+1` positions), and entirely in the second `A`-run iff `p+1 <= s <= p+1+q-k` (`max(q-k+1,0)` positions). These are disjoint and exhaust all-`A` cyclic windows. Therefore `c(A^k)=(p-k+1)+max(q-k+1,0)`. Moreover `p>=L-2` and `k=k_S(h) <= floor(L/2)`, so `p-k+1 >= L-1-L/2 = L/2-1 >= 199 >= 2`. ∎

**Proposition EPB-CK (contiguous-k-mer split in EPB case (3)).** [proved] Under the hypotheses above (in particular EPB case (3): `b_2-1 <= q <= L-3-b_1`):

1. The end pattern is obstructed: `c(E_k(F))=2 > 1 = c(F)` (EPB case (3), imported).
2. The contiguous `k`-mer `A^k` never certifies: `c(A^k) >= L-1-k >= 2`.
3. The contiguous `k`-mer `A^{k-1}C` certifies `F` iff `q <= k-2`; it is shadowed (`c=2`) iff `q >= k-1`.
4. Consequently the end-regime family `T_k^{D_end}(F) = {contiguous k-mers of F} union {E_k(F)}` splits exactly as follows within EPB case (3):
   - **(3a, certified by contiguous k-mer, not by end pattern)**: `b_2-1 <= q <= k-2`  =>  `min_{P in T_k^{D_end}(F)} c(P)=c(F)=1`, witnessed by `A^{k-1}C`.
   - **(3b, obstructed in the whole end-regime family)**: `k-1 <= q <= L-3-b_1`  =>  `min_{P in T_k^{D_end}(F)} c(P) >= 2 > 1 = c(F)`.

*Proof.* (1) is EPB case (3). (2)-(3) are Lemma CK and `c(F)=1`. (4) The family `T_k^{D_end}(F)` consists of the two contiguous `k`-mer types and the single end pattern; its minimum is `min(c(A^k), c(A^{k-1}C), c(E_k(F)))`. In case (3) this is `min(c(A^k), c(A^{k-1}C), 2) = c(A^{k-1}C)` by (2), which is 1 in (3a) and 2 in (3b). ∎

*Remark (range non-emptiness).* [proved] The split point `k-1` lies inside the EPB case-(3) interval for the relevant parameters: `b_2-1 <= k-1` since `b_2=floor(k/2) <= k-1`, and `k-1 <= L-3-b_1` since `k+b_1 = ceil(3k/2) <= ceil(3L/4) <= L-2` for `L>=8`. The verifier reports whether (3a)/(3b) are non-empty for each checked band instance.

## 3. Concrete witnesses

All witnesses have `L=1000`, `lambda=999`, and lie in the band `L < h < 2L`.

| witness | h | p | q | k=k_S(h) | case | c(F) | c(E_k(F)) | c(A^{k-1}C) | c(A^k) | end-regime status |
|---|---:|---:|---:|---:|---|---:|---:|---:|---:|---|
| B2 (obstruction) | 1600 | 1098 | 500 | 33 | (3b) | 1 | 2 | 2 | 1534 | obstructed (end pattern and all contiguous k-mers) |
| D1 (k-mer cert, end obstructed) | 1600 | 1578 | 20 | 33 | (3a) | 1 | 2 | 1 | 1546 | certified by contiguous `A^{32}C`; end pattern shadowed |
| C1 (end-pattern cert) | 1600 | 1588 | 10 | 33 | (4) | 1 | 1 | 1 | 1556 | certified by end pattern (and by contiguous k-mer) |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit word and confirms the EPB-CK inequalities.

## 4. Consequence and boundary

[proved] Proposition EPB-CK refines EPB case (3): "end pattern obstructed" does not imply "end-regime family obstructed". The exact split is `q <= k-2` (contiguous `A^{k-1}C` certificate, case 3a) versus `q >= k-1` (whole `T_k^{D_end}(F)` obstructed, case 3b). This is a small exact certificate/obstruction classification inside the named subfamily, not a closure claim.

[imported] Lemma B1/EPB provide the end-regime and end-pattern boundary; B2 remains the canonical whole-end-regime obstruction witness.

[open] This does not classify all band windows, does not settle `EA_k` or any data-chosen-span family outside `D_end`, does not decide B2/D1/C1 membership in `C_506(1000)`, and does not close the band or milestone 2.

## 5. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band2.py` (stdlib only) prints `OK: verify_506_two_block_band2.py passed (A,B,C,L)` and exits 0. `--mutate` flips one checked claim per block, expects all blocks to catch it, and exits 1 when all are caught. Blocks:
- **[A]** Band/regime arithmetic: `Full(2L)` false for sampled `L`; `L=1000` scale values `k(2000)=34`, `k(3200)=36` context; `k_S(1600)=33`.
- **[B]** Proposition EPB-CK on explicit witnesses B2/D1/C1: `c(F)`, `c(E_k)`, `c(A^{k-1}C)`, `c(A^k)`, case labels, and the split inequalities.
- **[C]** Exhaustive boundary check over `B2fam(1000,h)` for `h in {1200,1600,1999}`: for every admissible `q`, contiguous minimum and end-pattern count match EPB-CK/EPB formulas, and case (3) splits into (3a)/(3b) exactly at `q == k-1`.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, `C_506` membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 6. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in the band `L < h < 2L` for a concrete remaining gap, where only end patterns are affordable.
- **Result.** Inside EPB case (3) of [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (end pattern obstructed for `F=A^{L-2}C` in `B2fam(L,h)`), the contiguous `k`-mers of `F` are `A^k` and `A^{k-1}C` with `c(A^k)>=L-1-k>=2` and `c(A^{k-1}C)=1+delta_{q>=k-1}` (Lemma CK). This gives an exact split: (3a) `b_2-1 <= q <= k-2` is certified by contiguous `A^{k-1}C` though the end pattern is shadowed; (3b) `k-1 <= q <= L-3-b_1` is obstructed for the whole end-regime family `T_k^{D_end}(F)`. B2 is (3b); D1 is a concrete (3a) witness.
- **Epistemic class.** `[proved]` Lemma CK and Proposition EPB-CK; `[imported]` Lemma B1/EPB/C2 from cited notes; `[finite check]` witness counts and exhaustive `B2fam(1000,h)` checks in the verifier; `[open]` anything outside this subfamily/window, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; primitive cyclic singleton-fibre truth context as in #506 (primitivity/`C_506` not claimed for all `B2fam` members, only checked for named witnesses where stated).
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band2.py` (`OK`, exit 0; `--mutate` catches all blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet refines the EPB obstruction rather than claiming completeness.
- **Recommended next packet.** Give a data-chosen end-anchored (`EA_k`) or other affordable band mechanism for case (3b) / a fail-closed obstruction for `EA_k` on a concrete (3b) instance; or extend the (3a)/(3b) split to the symmetric/other windows of the two-C band family.
- **Branch/commit.** `research/506-s51-two-block-band2-20270102` (this packet).
