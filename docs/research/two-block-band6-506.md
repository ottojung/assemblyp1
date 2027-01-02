# Two-block/end-pattern band `L < h < 2L` followup6: pure-A end-pattern middle-C windows in case (3b) (#506, exactly `epsilon = 1/20`)

**Status:** small exact note (general obstruction for a named end-pattern subcase); not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end-regime family `T_k^{D_end}`; audited with repairs R-TBC-1..R-TBC-5), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-hlt2L-506.md](two-block-band-hlt2L-506.md) (Proposition EPB, subfamily `B2fam`), [two-block-band2-506.md](two-block-band2-506.md) (Lemma CK, Proposition EPB-CK), [two-block-band4-506.md](two-block-band4-506.md) (Lemmas WU/WM, Proposition W-EP, Corollary W-3b for middle-C windows `W_t`), and [two-block-band5-506.md](two-block-band5-506.md) (corrected W-EP left-block boundary and mixed-regime certificate). Labels: `[proved]`, `[finite check]`, `[imported]`, `[open]`. This note does not edit those notes.

## 0. Conventions

As in [two-block-band4-506.md](two-block-band4-506.md) §0 [imported]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S = k_S(h) = min(klog(h), floor(L/2))`, `klog(x) = max{j >= 0 : (5/4)^j <= x}`. `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `E_k(G) = G|_{[0,b_1(k)) union [lambda-b_2(k), lambda)}` is the end pattern. `H_0(h)` is the least `2^j L >= h`, `j>=1`.

## 1. Imported band/end-regime boundary and named gap

**Imported context.** [imported] For `L>=400` and `L < h < 2L`, `H_0(h)=2L`, `Full(2L)` is false, and `D_S=D_end={lambda}` (Lemma B1). For `S_{p,q}=A^p C A^q C in B2fam(L,h)` (`p+q+2=h, p>=L-2, 0<=q<=L-3`) and `W_t = S_{p,q}[y0+t, y0+t+lambda) = A^{lambda-1-t}C A^t` (`0<=t<=q`, `y0=p-L+2`, `r:=L-2-q`): Lemma WU gives `c(W_t)=1` iff `t<=r-1`; Lemma WM gives contiguous-k-mer counts and in EPB case (3b) (`q>=k-1`) every contiguous k-mer of a unique `W_t` has count `>=2`; Proposition W-EP(1) states that for `t>=b_2(k)` the end pattern `E_k(W_t)` is the all-`A` end-pattern subpattern and its obstruction (`count >=2`) was left as a finite check on the named instances.

**Named gap.** Band5 recommended a general argument (not only finite check) for the pure-A end-pattern middle-C windows (`t>=b_2`) in case (3b). This packet gives that general fail-closed obstruction.

## 2. Pure-A end-pattern obstruction (general)

Fix `L>=400`, `L<h<2L`, `S_{p,q} in B2fam(L,h)`, `k=k_S(h)`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `r=L-2-q`, `y0=p-L+2`, `lambda=L-1`.

**Lemma PA-shape (pure-A end pattern).** [proved] Assume EPB case (3): `b_2-1 <= q <= L-3-b_1`. If `b_2 <= t <= q`, then `E_k(W_t)` is the all-`A` end-pattern subpattern: `W_t[j] = A` for every `j in [0,b_1) union [lambda-b_2, lambda)`.

*Proof.* `W_t = A^m C A^t` with `m=lambda-1-t`, and the C is at offset `m`. The right end block is `[lambda-b_2, lambda)`; since `t >= b_2`, we have `m = lambda-1-t <= lambda-1-b_2`, so the C lies strictly before the right block and the whole right block is inside the terminal `A^t`. The left end block is `[0,b_1)`; since `t <= q <= L-3-b_1`, we have `m = lambda-1-t >= L-2-q >= b_1+1`, so the whole left block lies inside the initial `A^m`. ∎

**Proposition PA-OBS (general pure-A end-pattern obstruction in case (3)).** [proved] Assume EPB case (3): `b_2-1 <= q <= L-3-b_1`. For every integer `t` with `b_2 <= t <= q`,

1. `E_k(W_t)` is all-`A` (Lemma PA-shape).
2. For every `s in {b_2, ..., q}`, the cyclic position `y_s := y0+s` is an anchor of `E_k(W_t)` in `S_{p,q}`.
3. `c(E_k(W_t)) >= q-b_2+1`. In particular, in case (3b) (`q >= k-1`) this gives `c(E_k(W_t)) >= b_1 >= 2`, and in case (3a) (`q <= k-2`) it gives `c(E_k(W_t)) >= q-b_2+1 >= 1`.

*Proof.* (1) is Lemma PA-shape. For (2), fix `s` with `b_2 <= s <= q` and let `y=y_s=p-L+2+s`. The end-pattern values are all `A`, so it suffices to show `S_{p,q}[y+j]=A` for every `j in [0,b_1) union [lambda-b_2,lambda)` (cyclic indices in `Z_h`).

Left block: `y+j <= y_0+q+b_1-1 = p-L+2+q+b_1-1 = p + q + b_1 + 1 - L <= p + (L-3-b_1) + b_1 + 1 - L = p-2`. Also `y+j >= y_0+b_2 >= p-L+2+b_2 >= 0`. Hence the whole left block lies in the first A-run `[0,p)` of `S_{p,q}`.

Right block: `y+lambda-b_2 = p-L+2+s+L-1-b_2 = p+1+s-b_2 >= p+1`. And `y+lambda-1 = p+s <= p+q = h-2`. Hence the whole right block lies in the second A-run `[p+1, h-2]` of `S_{p,q}`.

No C position (`p` or `h-1`) is hit. Therefore `y_s` anchors `E_k(W_t)`. The anchors are distinct because `s` ranges over a set of distinct residues and `q-b_2 < h`.

(3) The `q-b_2+1` anchors in (2) are distinct, so `c(E_k(W_t)) >= q-b_2+1`. In case (3b), `q >= k-1` gives `q-b_2+1 >= k-1-floor(k/2)+1 = ceil(k/2) = b_1 >= 2` (using `k=k_S(h)>=klog(L+1)>=klog(401)=26` for `L>=400`). In case (3a) the same anchor-family lower bound is `q-b_2+1 >= (b_2-1)-b_2+1 = 0` (and the window's own anchor `y_0+t` is in this family when `b_2 <= t <= q`); the obstruction conclusion is used in this note only in case (3b). ∎

**Corollary PA-3b (whole-end-regime obstruction for pure-A middle-C windows in case (3b)).** [proved] Assume case (3b): `k-1 <= q <= L-3-b_1`. Let `t` satisfy `b_2 <= t <= min(q,r-1)` (unique middle-C window, Lemma WU). Then:

- `c(W_t)=1` (Lemma WU, imported);
- every contiguous `k`-mer of `W_t` has cyclic count `>=2` in `S_{p,q}` (Lemma WM, imported);
- `E_k(W_t)` is all-`A` and `c(E_k(W_t)) >= b_1 >= 2` (Proposition PA-OBS);
- therefore `min_{P in T_k^{D_end}(W_t)} c(P) >= 2 > 1 = c(W_t)`.

*Proof.* Immediate combination of Lemma WU, Lemma WM, Proposition PA-OBS, and the definition of `T_k^{D_end}(W_t)` as contiguous `k`-mers union the end pattern. ∎

*Remark (scope of the lower bound).* [proved] Proposition PA-OBS gives a general obstruction for the end pattern itself; it does not require `t <= r-1`. The uniqueness hypothesis enters only through Corollary PA-3b's statement about `c(W_t)`. For non-unique `W_t` (`t>=r`) the same end-pattern lower bound holds, but the window is already non-unique.

## 3. Concrete witnesses

All witnesses have `L=1000`, `lambda=999`, band `L<h<2L`.

| witness | h | p | q | k | t | case | c(W_t) | c(E_k) | PA lower bound `q-b_2+1` | min contiguous k-mer | whole end-regime status |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---|
| B2-pureA-t16 | 1600 | 1098 | 500 | 33 | 16 | (3b), pure-A, unique | 1 | 1534 | 485 | 2 | obstructed (general) |
| B2-pureA-t497 | 1600 | 1098 | 500 | 33 | 497 | (3b), pure-A, unique boundary | 1 | 1534 | 485 | 2 | obstructed (general) |
| B2mix-pureA-t17 | 1999 | 1022 | 975 | 34 | 17 | (3b), pure-A, unique | 1 | 1942 | 959 | 2 | obstructed (general) |
| B2mix-nonuniq-t23 | 1999 | 1022 | 975 | 34 | 23 | (3b), pure-A, non-unique | 2 | 1942 | 959 | 2 | end pattern obstructed; window non-unique |

[finite check] The verifier checks all table entries by direct cyclic counting over the explicit word and confirms the PA-OBS lower bound / anchor family.

## 4. Consequence and boundary

[proved] Corollary PA-3b supplies the general argument requested by band5 for the pure-A end-pattern middle-C windows in case (3b): for every unique such window (`b_2 <= t <= min(q,r-1)`), the end pattern is all-`A` and is anchored at the `q-b_2+1 >= b_1 >= 2` explicit positions `y_0+b_2, ..., y_0+q`, so `c(E_k(W_t))>=2`; together with Lemma WM this obstructs the whole end-regime family `T_k^{D_end}(W_t)`.

[open] This does not classify non-case-(3) parameter regimes where the left end block may hit the C (i.e. `q > L-3-b_1`), does not settle `EA_k` or any span family outside `D_{end}`, does not decide `C_{506}` membership for the witnesses, and does not close the band or milestone 2.

## 5. Verifier and checks

[finite check] `python3 -I docs/research/verify_506_two_block_band6.py` (stdlib only) checks blocks A-E,L and exits 0. `--mutate` flips one checked claim per mutation-sensitive block and exits 1 when all are caught. Blocks:
- **[A]** Band/regime arithmetic: `Full(2L)` false for sampled `L`; `k_S` values for `h in {1200,1600,1999}`, `L=1000`.
- **[B]** Lemma PA-shape on named witnesses: end pattern is all-`A` when `b_2 <= t <= q` in case (3).
- **[C]** Proposition PA-OBS anchor-family check on named witnesses: every `y_0+s`, `s=b_2,...,q`, anchors `E_k(W_t)`, and `c(E_k(W_t)) >= q-b_2+1`.
- **[D]** Corollary PA-3b whole-family obstruction on named unique case-(3b) pure-A windows: `c(W_t)==1`, `min contiguous k-mer >=2`, `c(E_k)>=b_1>=2`.
- **[E]** Exhaustive boundary check over `B2fam(1000,h)` for `h in {1200,1600,1999}`: for every case-(3) row and every `t` with `b_2 <= t <= q`, the end pattern is all-`A`, the PA-OBS anchor family is valid, `c(E_k)>=q-b_2+1`, and case (3b) implies `c(E_k)>=b_1`.
- **[L]** Every relative markdown link in this note resolves from `docs/research/`.

Not checked: imported theorem proofs, `C_{506}` membership for witnesses, full `XREP-2` runs, or any Lean statement.

## 6. Ledger

- **Question.** Give one small exact two-block certificate/obstruction in band `L<h<2L` for a concrete remaining gap not yet certified on optimal-noisy.
- **Result.** For middle-C windows `W_t=A^{lambda-1-t}C A^t` of `B2fam(L,h)` in EPB case (3), every pure-A-end-pattern window (`b_2 <= t <= q`) has an all-`A` end pattern (Lemma PA-shape) anchored at the explicit positions `y_0+b_2,...,y_0+q`, hence `c(E_k(W_t)) >= q-b_2+1` (Proposition PA-OBS). In case (3b) this is `>=b_1>=2`, so together with Lemma WM it gives a general whole-end-regime obstruction for every unique pure-A middle-C window (`b_2 <= t <= min(q,r-1)`) (Corollary PA-3b).
- **Epistemic class.** `[proved]` Lemma PA-shape, Proposition PA-OBS, Corollary PA-3b; `[imported]` Lemma B1/EPB/EPB-CK/C2/WU/WM/W-EP from cited notes; `[finite check]` witness counts and exhaustive `B2fam(1000,h)` checks in the verifier; `[open]` non-case-(3) regimes, any span family outside `D_{end}`, band closure, and milestone 2.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; `p!=q` not required for the end-pattern anchor lower bound (it is a direct cyclic-anchor count in `S_{p,q}`), but uniqueness uses Lemma WU as imported.
- **Evidence.** `python3 -I docs/research/verify_506_two_block_band6.py` (`OK`, exit 0; `--mutate` catches mutation-sensitive blocks); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No new failed construction; this packet supplies the general proof left as a finite check in band4/band5.
- **Recommended next packet.** Classify a different B2fam window class not covered by band2-band6 (e.g. windows starting before `y0` / wrapping windows, or windows whose C lies in the left end block) with an exact certificate or fail-closed obstruction in band `L<h<2L`.
- **Branch/commit.** `research/506-s51-two-block-band6-20270102` / see commit message.
