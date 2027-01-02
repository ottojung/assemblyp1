# Two-block certificates for non-run windows: the least-count rule for any pattern family, a search that inherits all but one placement per span, refutation of false heads, and the proposer `XREP-2` (#506, exactly `epsilon = 1/20`)

> **Handover status (2026-12-25):** saved by the coordinator Claude when the owner paused Claude work. NOT merged into optimal-noisy. Audit state: audited 2026-12-25 (PASS with repairs R-TBC-1..R-TBC-5; see review). What is proved / checked / unchecked after repair: Theorem X2 holds with repaired constant `c_X2 = 1.5 x 10^11` (R-TBC-1); witnesses `SAMECTX`, `O2`, `SHADOW`, `SHADOW′` move into `H_X2` as claimed; Proposition MB holds with the non-run hypothesis stated (R-TBC-2); `BAL`, `TWO` and band stretches like `A^998 C` remain open. Next step: integrate only after independent review/verification as required.

Status: research note; audited (PASS with repairs R-TBC-1..R-TBC-5, 2026-12-25, see [two-block-certificates-506-review.md](two-block-certificates-506-review.md)); repairs applied; not Lean-checked.

> **Audit repairs (2026-12-25).** **R-TBC-1 (moderate):** two-block relay patterns are placed at natural placement (read columns `s + sigma_d(k)`; class-table phase patterns at columns `sigma_d(k)`), so the `(G_2)` family has at most `hL^2` members, not `(h+P+3P)|D|`; `m_2 = B(k, e_2, 8192HL^2)`, the full-regime relay per-read cost is `2L^2+31VL+3L+4V` (class prefix sums `3p_jL`, not `3(L+p_j)`), and `c_X2 = 1.5 x 10^11` (exact maximum `1.16819 x 10^11` at `(512,2)`; majorant bound `1.4066 x 10^11`). This supersedes the handover block's `1.1 x 10^11`. **R-TBC-2 (low):** Proposition MB's conclusion needs `F` non-run. **R-TBC-3 (low):** ANCH's least-count `3`-mer is taken at its first least offset (ties at offsets 0, 2, 6). **R-TBC-4 (low):** Lemma HD's absent-term caveats as in Lemma INH. **R-TBC-5 (low):** Proposition COST(2)'s exponent assumes `k = klog(H)` uncapped; the class cap in (d1) is checked before building a class table. 2026-12-25, written against `origin/optimal-noisy` at `9b85b6eb` (read-only clone, depth 120). It uses the merged and audited notes [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) (`XREP`, `XREP′`, Lemma XR1, condition (KRμ), Lemma FR, Lemma UNIT; with the audit of its §4A, [xrep-unit-free-506-review.md](xrep-unit-free-506-review.md), whose repair R-XU-1 gives the sharp Farey margin used in Lemma FR′ below), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`XREP-R`, Lemmas ST, FL, SC), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (`XREP-RM`, Lemmas TB, HF, GI′, MK′, LM, Theorem RM, Proposition SC-RM, and the open witnesses `SHADOW`, `SAMECTX`, `BAL`, `TWO`) and [long-genome-marker-proposer-506.md](long-genome-marker-proposer-506.md) (`LMARK`, its mosaic witness `O2`), and the map [list-completeness-map-506.md](list-completeness-map-506.md). It answers next step 2 of the unaudited working copy `list-completeness-map-v2-506.md` (not merged, so not linked). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]; [proved] means proved here, or composed here from cited results at their stated scope, and a claim resting on an audited note is marked "imported, audited". Links are relative to `docs/research/`.

## Plain-words summary

The long-genome proposers rebuild the genome's map of overlaps: one dot per stretch of `L - 1` letters, one arrow per read-length stretch, each with its count. They read the count of a stretch off a short piece inside it that occurs exactly as often as the stretch, a *certificate*. Three genomes in the benchmark class have stretches with no such piece, although the whole stretch occurs once. `SAMECTX` has a long and a medium run of `A`s with the same 60 letters after them; a stretch "many `A`s, then `C`, then those 60 letters" has every short piece also at the medium run. `O2` is a mosaic: copied pieces of 600 letters overlap so that every piece of up to 300 letters occurs twice. `SHADOW` has one such stretch, `A^998 C`.

**The idea.** Allow a certificate made of **two short blocks**: about 20 letters at one place and about 20 letters up to one read length further on, at a fixed distance. Two blocks almost never occur together at the same distance anywhere else. Each block has half of `XREP`'s pattern length, so a two-block pattern costs exactly what one `XREP` pattern costs in reads.

**The counting rule still works** (Lemma C2). Adding letters to a pattern can only lower its count, and no piece of a stretch occurs less often than the stretch. So if some piece of a family has the stretch's own count, the smallest count in the family is that count, and every piece with the smallest count is a certificate. This holds for any family of pieces.

**Which pair to test.** There are about `L^2/2` ways to place two blocks in a stretch. Two facts make the search cheap.

* The obvious shortcut, "take the rarest short piece as the first block and try every place for the second", **misses** certificates (Proposition ANCH, explicit example). The rarest piece may have two false matches that differ from the stretch at two places farther apart than a block.
* The proposer walks along the map, one letter at a time. Going from one stretch to the next, every placement that avoids the old first letter is a placement of the new stretch too, already counted. Only the placements that use the new last letter are new: **one per distance**, about `L` per stretch (Lemma INH). Keeping, for each starting column, the best value seen so far is enough to know the minimum.

**What it costs.** Testing all distances costs about `L` pattern counts per stretch, each as cheap as one `XREP` count. The budget allows this when the genome is long enough compared with the read: roughly `h >= (L log h / 32)^1.31`. Concretely, at read length 1000 from about 4 read lengths on, at read length 10,000 from about 16. The brief's estimate `h >= L^1.48` needs a correction: at the scale of the genome the pattern length grows with `log h`, which raises the exponent to 1.91 for blocks of the full short length and lowers it to 1.31 for half-length blocks (Proposition COST). For shorter genomes, and in particular whenever `h <= 2L` (the "band"), the proposer tests one placement per stretch: **its first 20 and last 20 letters** (the "end pattern"). That is always affordable.

**False heads.** Two-block counts can also show that a proposed stretch **does not occur at all**: some two-block piece of it has count 0. This repairs `XREP-RM`'s weak point at runs. Its yes/no test for "the run ends with letter `b`" can be fooled by a medium run in step with the long one (`SHADOW`). Now the proposed next stretch is checked, and if a two-block piece of it never occurs, it is dropped (Lemma RF). If it does occur, the bookkeeping at that dot gives the false arrow count 0, and it is dropped too. `XREP-RM`'s condition ISO ("no medium run in step") is replaced by the weaker condition (R3X): every false proposal is caught one of these two ways.

**What is proved.**

1. **Theorem X2.** The two-branch proposer `XREP-2` is `XREP-RM` with two-block certificates, refutation and zero head flow. It rebuilds every genome of its class `H_X2` with one candidate per branch, in worst-case `O(nL)` time, read constant `1.5 x 10^11` in units of the yardstick, failure at most `2^-u`. Its class contains `XREP-RM`'s (hence `XREP-R`'s, `XREP′`'s, `XREP`'s and `LMARK`'s).
2. **Witnesses.** `SAMECTX` (62 stretches certified by end patterns), `O2` (204 stretches, end patterns), `SHADOW` (one stretch, certified by blocks 621 letters apart; its failed ISO is harmless, because the medium run ends with the same letter as the long run) and a new variant `SHADOW′` (ISO fails, the false proposal is refuted) are in `H_X2` and outside `H_RM`. The exact-oracle runs of `XREP-2` return them; `XREP-RM`'s block does not.
3. **Obstructions.** `O3`: three near-copies of a read-length stretch, each with one changed letter at a different place. The stretch occurs once, but every one-block or two-block piece of it also occurs in a near-copy. In general `m` such near-copies defeat every certificate with fewer than `m` blocks, so **no fixed number of blocks covers the benchmark class** (Proposition MB). `BAL` and `TWO` are untouched: their problem is the meter, not certificates. In the band at large `L`, stretches like `SHADOW`'s `A^998 C` stay uncertified, because only the end pattern is affordable there.

## 0. Conventions

As in [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §0 [imported, audited]. `L >= 400` unless said otherwise, `lambda = L - 1`. A truth `S` is a primitive circular word of length `h > L` over `{A, C, G, T}`; `F_x = S[x, x + lambda)`; `c(Q)` counts cyclic occurrences (anchors `y in Z_h` with `S[y + c] = w` for every point `(c, w)` of `Q`); `G_S` is the order-`lambda` de Bruijn multigraph. `k_S = k_S(h) = min(klog(h), floor(L/2))`, and the algorithm's `k = k(H) = min(klog(H), floor(L/2)) >= k_S` at every scale `H >= h`. `M = 4`, `rho = 3307/3136`, `R = 59/56`, `q = 20/19`; the Bernstein form `B(r, e, X)` and `c_B >= 1/52500` are those of the `XREP` note §0. Run windows, classes `P_j`, phases, phase windows `F_{j,phi}`, phase `k`-mers, long and medium matches, ISO, the two-block existence pattern `B_{phi,b}` and the clauses (R2), (R4), (R5), (R6+), (L*) are those of `XREP-RM` [imported, audited].

New notation.

* A **sub-pattern** of a string `F` of length `lambda` is a set of points `(c, F[c])` with `c in [0, lambda)`. Counts are invariant under shifting all columns, so a sub-pattern can be placed at any read columns. Two-block relay estimates are made at **natural placement**: the `(k, d)`-pattern of `F` at offset `s` is placed on read columns `s + sigma_d(k)` (class-table phase patterns `P^inf|_{psi + sigma_d(k)}` at columns `sigma_d(k)`; reveal patterns likewise at natural columns plus column `lambda`). This placement is what the prefix-sum work count uses, and the `(G_2)` family below counts placed patterns (repair R-TBC-1).
* **Blocks.** `b_1(k) = ceil(k/2)`, `b_2(k) = floor(k/2)`.
* **Two-block shape** of span `d`, for `k < d <= lambda`: `sigma_d(k) = [0, b_1) ∪ [d - b_2, d)`, exactly `k` columns. The **`(k, d)`-pattern of `F` at offset `s`** (`0 <= s`, `s + d <= lambda`) is `F|_{s + sigma_d(k)}`: the `b_1` letters of `F` from column `s` and the `b_2` letters ending at column `s + d - 1`.
* **Span families.** `D_full(k) = {k + 1, ..., lambda}` and `D_end = {lambda}`. The single `(k, lambda)`-pattern at offset 0 is the **end pattern** of `F`: its first `b_1` and last `b_2` letters.
* **Tested family** `T_k^D(F)`: the `k`-mers of `F` and the `(k, d)`-patterns of `F` at every offset, `d in D`.
* **Regime test.** `Full(H)` holds iff `L rho^k bitlen(H L) <= kappa H` with `kappa = 32` and `k = k(H)`, decided in exact integer arithmetic (`L 3307^k bitlen(HL) <= 32 H 3136^k`). The algorithm's family at scale `H` is `D(H) = D_full(k(H))` if `Full(H)`, else `D_end`. A truth's family is `D_S = D_full(k_S)` if `Full(H_0(h))`, else `D_end`, where `H_0(h)` is the least `2^j L >= h` with `j >= 1`. Both depend on `L` and `h` only.

## 1. Certificates made of any sub-pattern

**Lemma C2 (sub-pattern certificates).** [proved; verifier [A]: every primitive binary word with `h <= 10` and ternary word with `h <= 6`, every `3 <= L < h`, every window and every two-block sub-pattern with any block lengths, spans and offsets: 11,903 (word, `L`, window) cases, 615,541 patterns, 350,697 certificates, no mismatch] Let `F` be a `lambda`-window of `S` and `P` a sub-pattern of `F`.

1. `c(P) >= c(F)`.
2. If `c(P) = c(F)`, every anchor of `P` is an anchor of `F`.
3. If `c(P) = c(F)`, then `c(P ∪ {(lambda, b)}) = c(F b)` for every letter `b`.
4. If a family `T` of sub-patterns of `F` contains a pattern with count `c(F)`, then `min_{P in T} c(P) = c(F)`, and every `P in T` with `c(P) = c(F)` satisfies (2) and (3).

*Proof.* (1) Every anchor of `F` is an anchor of `P` (`P ⊆ F`), and anchors are positions in `Z_h`. (2) Equal finite sets: the anchors of `F` are a subset of the anchors of `P` of the same size. (3) The anchors of `P ∪ {(lambda, b)}` are the anchors `y` of `P` with `S[y + lambda] = b`; by (2) these are the anchors of `F` with `S[y + lambda] = b`, which are the anchors of `F b`. (4) From (1). ∎

This is `XREP` Lemma XR1 for patterns of any shape. The least-count argument needs only (1): **the count is monotone under adding points**, so it is the same for every family.

**Definition (KR2μ).** `S` satisfies (KR2μ) if every non-run `lambda`-window `F` has a certificate in `T_{k_S}^{D_S}(F)`: a `k_S`-mer or a `(k_S, d)`-pattern, `d in D_S`, with count `c(F)`. A contiguous certificate of at most `k_S` letters extends to a `k_S`-mer inside `F` (`XREP` Lemma XR1(3)), so (KR2μ) contains (R1) of `XREP-RM` and (KRμ) of `XREP`.

**Lemma MONO2.** [proved; verifier [A]: 309,596 inward extensions, and 14,158 families whose least count stays `c(F)` from `k` to `k + 1`] If `F` has a certificate in `T_{k_S}^{D_S}(F)` and `H >= H_0(h)` is a scale `2^j L`, then `F` has a certificate in `T_k^{D(H)}(F)` with `k = k(H)`.

*Proof.* A `k_S`-mer extends to a `k`-mer inside `F`, with the same count (Lemma C2). A `(k_S, d)`-pattern at offset `s` with `d > k` is contained in the `(k, d)`-pattern at the same offset: the blocks grow inward, `[0, b_1(k_S)) ⊆ [0, b_1(k))` and `[d - b_2(k_S), d) ⊆ [d - b_2(k), d)`, and `b_1(k) + b_2(k) = k < d`. If `d <= k`, the pattern lies in `[s, s + d)`, which lies in a `k`-window inside `F` (`k <= lambda`), so a `k`-mer contains it. In each case the larger pattern has count between `c(F)` and `c(P) = c(F)`. The span is in `D(H)`: if `D_S = D_end`, then `lambda in D(H)` always; if `D_S = D_full(k_S)`, then `Full(H_0)` holds, hence `Full(H)` (Proposition REG), and `D(H) = D_full(k)` contains every `d > k`. ∎

**Proposition REG (the regime is monotone).** [proved; verifier [F] on 52 read lengths from 400 to `10^8`, 69 scales each] Along `H = 2^j L` the ratio `L rho^{k(H)} bitlen(HL)/H` decreases strictly, so `Full(2^j L)` implies `Full(2^{j+1} L)`. *Proof.* Doubling `H` raises `k(H)` by at most 4 (`klog(2H) - klog(H) <= ceil(log_{5/4} 2) = 4`), so `rho^k` grows by at most `rho^4 < 1.237`; `bitlen(2HL) = bitlen(HL) + 1` grows by a factor at most `20/19` (since `bitlen(HL) >= bitlen(800 * 400) = 19`); and `1.237 * 20/19 < 2`. ∎

The first scale with `Full` is `j = 2` at `L = 400`, `j = 3` at `L = 1000` and `2000`, `j = 4` at `5000`, `j = 5` at `10^4`, `j = 6` at `10^5`, `j = 7` at `10^6`, `j = 10` at `10^8` [numerical; verifier [F]]. **In the band the regime is never full:** for `L < h <= 2L`, `H_0 = 2L`, and `Full(2L)` means `rho^{k(2L)} bitlen(2L^2) <= 64`, which fails at `L = 400` (`rho^29 * 19 = 88.5`) and at every larger `L`, since both factors are nondecreasing in `L` [proved].

## 2. Search

### 2.1 The least-count rule and why anchoring fails

By Lemma C2(4) the algorithm may minimise over any family that is fixed in advance and contains a certificate. The brief proposes a cheaper family: the first block is the least-count `k`-mer of the window, and only the second block moves.

**Proposition ANCH (anchoring at the least-count `k`-mer is incomplete).** [proved by an explicit word, recounted by scanning; verifier [C]] Let `S = CCACACAAACACACCAAACACCCAACAAACCCAAACAAACAACCCA` (`h = 46`, primitive), `L = 14`, blocks of `k = 3` letters. The window `F = CCAAACAAACAAC` occurs once. Its least `k`-mer count is 5, attained first at offset 0 (`CCA`; also at offsets 2 and 6), and anchoring at that first least offset fails (repair R-TBC-3): every two-block pattern made of `F[0, 3)` and one more disjoint 3-letter block of `F` has count at least 2, while the pattern `F[1, 4) ∪ F[6, 9)` has count 1. In the verifier's random search (least offset among least-count `k`-mers), 225 of 7,425 windows with a two-block certificate of this kind have none with that anchored block [numerical].

The reason is structural: the false matches of the least-count `k`-mer can differ from `F` at two columns more than a block apart, so no single second block removes both.

### 2.2 Inheritance along arrows

**Lemma INH (rows are inherited).** [proved; verifier [B]: 13,920 (window, child) pairs, rows compared with rows from scratch] For a string `G` of length `lambda`, a span family `D` and `0 <= s <= lambda - k - 1`, let `row_G(s)` be the least pair (count, span) over the `(k, d)`-patterns of `G` at offset `s` with `d in D`, `s + d <= lambda`. Let `G′ = G[1, lambda) b`. Then for every `s`,

`row_{G′}(s) = min( row_G(s + 1), (c(G′|_{s + sigma_{lambda - s}(k)}), lambda - s) )`,

where the first term is absent if `s + 1 > lambda - k - 1` and the second if `lambda - s notin D`. So `G′` has at most one new pattern per row, `|D|` in all: the one whose second block ends at the new last column.

*Proof.* The `(k, d)`-pattern of `G′` at offset `s` reads columns `s .. s + d - 1` of `G′`, that is columns `s + 1 .. s + d` of `G b`. If `s + d <= lambda - 1` it is the `(k, d)`-pattern of `G` at offset `s + 1`, shifted, with the same count. Otherwise `s + d = lambda`, `d = lambda - s`, and the pattern uses the new letter. Row `s + 1` of `G` contains exactly the spans `d <= lambda - s - 1`. ∎

**Lemma HD (heads of run windows).** [proved; verifier [B]: 60 heads] For a phase window `F_phi` of class `P` and `U = F_phi[1, lambda) b`, row `s` of `U` is the minimum of the new pattern (absent if `lambda - s notin D`, as in Lemma INH) and of `tab(phi + s + 1, lambda - s - 1)` (absent if no span fits; repair R-TBC-4), where `tab(psi, D′)` is the least (count, span) over the phase patterns `P^∞|_{psi + sigma_d(k)}`, `k < d <= D′`, `d in D`. *Proof.* Lemma INH with `G = F_phi`, whose `(k, d)`-pattern at offset `s + 1` is the phase pattern at phase `phi + s + 1`. ∎

So each class needs one table of `p_j |D|` phase patterns, made once, and every vertex and every candidate head needs `|D|` new estimates. The minimum over the whole tested family is the minimum over the rows and the `k`-mer relay array.

### 2.3 Cost

**Proposition COST.** [proved: the work count of §4; arithmetic in verifier [F]]

1. *Per block.* With per-read prefix sums of mismatches at natural placement (one pass of `3L` operations per vertex or candidate head, `3p_jL` for a class of period `p_j`), each new vertex/head pattern costs 3 operations per read (one prefix difference, one addition, one counter increment; the other block's mismatch count is computed once per pass) and each first-vertex/class pattern 4 (repair R-TBC-1). In the full regime the two-block relay costs `m_2 (2L^2 + 31 V L + 3L + 4V)` operations, with `V = 2H` and `m_2 = B(k, 1/(5H), 8192 H L^2)`, about `50 rho^k H^2 * 0.69 * bitlen(8192HL^2)` reads. The budget is `n L >= c c_B h^4 u` (by `X5(2)`). So the relay fits at an absolute constant iff `L rho^k log(HL)/H` is bounded, which is the test `Full(H)`.
2. *Exponent.* While `k = klog(H)` is uncapped (as at the threshold below), `rho^{k(H)} = H^{theta}` up to a factor `rho`, with `theta = ln rho/ln(5/4) = 0.23782` (repair R-TBC-5). So `Full(H)` holds once `H^{1 - theta} >= L bitlen(HL)/kappa`, that is `H >= (L log(HL)/32)^{1.312}` up to constant factors. With blocks of `k` letters each (`2k` points, as in the brief) the variance is `rho^{2k} = H^{0.4756}` and the exponent is `1/(1 - 0.4756) = 1.907`. The brief's `1.48` evaluates `rho^{2k}` at `H` near `L`; at the scale `H >= h` that matters here, `k = k(H)` grows with `log h` [proved arithmetic].
3. *End regime.* With `D = D_end` a vertex has one new pattern, `k` operations per read, as cheap as one `XREP` relay estimate. This fits at every scale.
4. *All splits.* Allowing every split `k_1 + k_2 = k` multiplies the family by `k - 1` and the cost by about `k` [proved, by counting]. Not adopted.

**Other searches.** [judgement, with one proved bound] Indexing the sample by occurrences of the first block does not help in the worst case. The inverse-channel weight of a read whose first block shows `j` mismatches is at most `R^k 59^{-j}` in absolute value [proved: each mismatch contributes `1/56 = R/59`]. So dropping reads with more than `j_0` mismatches biases each estimate by at most `R^k 59^{-(j_0 + 1)}`, and `j_0 = O(log H)` keeps the bias below `1/(100H)`. But the reads that pass are those from positions near the first block, and inside a run every position is within one letter of a block like `A^{b_1 - 1} C`. These are exactly the windows (`SAMECTX`) that need two blocks, so the filter keeps a constant fraction of a long run's reads.

## 3. Refuting false heads

`XREP-RM` records a breaking arrow `F_phi b` of a run window when the two-block existence pattern `B_{phi,b}` passes. Its count then follows by flow at the head `U = F_phi[1, lambda) b` (Lemma HF). Lemma TB says `c(B_{phi,b}) = c(F_phi b) + sigma(phi, b)`, with `sigma` the number of shadowed medium matches. A false pass (`sigma >= 1`, `c(F_phi b) = 0`) makes `XREP-RM` invent a vertex. ISO forbids this.

**Lemma RF (refutation and zero head flow).** [proved; verifier [D]: 160 planted run words; the false passes split into 33 with an occurring head, 9 refuted and 5 that (R3X) excludes] Let `c(B_{phi,b}) >= 1` at block length `k`, and `U = F_phi[1, lambda) b`.

1. Every `k`-mer of `U` occurs in `S`. The first `lambda - k` are phase `k`-mers (Lemma ST(3)); the last is contained in the right block of `B_{phi,b}`.
2. If `c(F_phi b) >= 1`, every sub-pattern of `U` has count at least 1, so no pattern refutes `U`.
3. If `c(U) >= 1`, then `U` is a non-run window of `S`, and `c(U) - sum_{x != P[phi]} c(x U) = c(F_phi b)` (Lemma HF), which is 0 for a false pass.
4. If `c(U) = 0`, then `U` is not a vertex. Some sub-pattern of `U` has count 0 (`U` itself). By (1) none of its `k`-mers does, so a refuting pattern in `T_k^D(U)` is a two-block pattern.

*Proof.* (1) `U[s, s + k) = P^∞[phi + 1 + s, phi + 1 + s + k)` for `s <= lambda - k - 1`. The last `k`-mer is `P^∞[phi + lambda - k + 1, phi + lambda) b`, a suffix of the right block of `B_{phi,b}`, which occurs. (2) `U` occurs at every occurrence of `F_phi b`, shifted by one. (3) Lemma HF [imported, audited]; its proof uses only that `U` is the head and that the other tails are non-run. (4) From (1). ∎

**Definition (R3X).** For every run class `P_j`, phase `phi` and letter `b != P_j[phi + lambda]` with `c(B_{phi,b}) >= 1` (at `k_S`) and `c(F_{j,phi} b) = 0`: either `c(U) >= 1`, or some `(k_S, d)`-pattern of `U`, `d in D_S`, has count 0.

ISO implies (R3X): without shadowed matches there are no false passes (Lemma TB) [proved]. (R3X) at `k_S` implies (R3X) at every `k(H)`, `H >= H_0` [proved]. A pass at `k` is a pass at `k_S`, because `B` at `k_S` is a sub-pattern of `B` at `k`. A refuting `(k_S, d)`-pattern with `d <= k` would lie in a `k`-mer of `U` of count 0, which Lemma RF(1) excludes. So `d > k`, and the inward extension (Lemma MONO2) is a `(k, d)`-pattern of count 0, with `d in D(H)`.

## 4. The class and the algorithm

### 4.1 The class

**Definition.** For `L >= 400` and `tau = p_R(L)`, `H_X2base(L)` is the set of `S in C_506(L)` with `h > L` such that, with `k_S`, `D_S` and run windows at threshold `tau`:

* **(R0′)** some non-run window of least count `c*` among the non-run windows has a contiguous certificate of at most `k_S` letters;
* **(R1-2)** every non-run window has a certificate in `T_{k_S}^{D_S}(F)`, as in (KR2μ);
* **(R2)** every non-run window occurs at most `M = 4` times;
* **(R3X)** as in §3;
* **(R5)**, **(R6+)** as in `XREP-RM`.

Then `H_X2s(L) = H_X2base(L) ∩ {(R4) if J >= 1}`, `H_X2m(L) = H_X2base(L) ∩ {J = 0 or (L*)}`, and `H_X2(L) = H_X2s(L) ∪ H_X2m(L)`. For `L < 400` all are empty. Every clause is a property of `S` and `L`.

**Proposition CONT2.** [proved; verifier [G], 22 members of `H_RM` among 50 random small words, all in the corresponding branch of `H_X2`] `H_RMs ⊆ H_X2s` and `H_RMm ⊆ H_X2m`, so `H_RR, H_XR′, H_XR, H_LM ⊆ H_X2`. *Proof.* (R1) implies (R1-2) and (R0′) (a certificate of a least-count window is one). (R3M), that is ISO at `k_S`, implies (R3X). The other clauses are the same. The chain below `H_RM` is imported from `XREP-RM`'s Proposition CONT′ [imported, audited]. ∎

### 4.2 The algorithm `XREP-2`

**Parameters at scale `H`** (`H = 2^j L`, `j >= 1`): those of `XREP-RM` (`k`, `eps_T`, `eps′ = 1/(50H)`, `N_c`, `m_T`, `m_R`, `m_E`, `m_B`, `m_D`, `V = 2H`, `tau`), and

* `b_1 = ceil(k/2)`, `b_2 = floor(k/2)`; `Full(H)`; `D = D(H)`, `|D| = lambda - k` or 1;
* `e_2 = 1/(5H)`, `m_2 = B(k, e_2, 8192 H L^2)` (two-block relay sample; repair R-TBC-1);
* `e_E2 = 1/(18H)`, `m_E2 = B(k + 1, e_E2, 32768 H L |D|)` (two-block reveal sample);
* `N_blk = N_blk(XREP-RM) + m_2 + m_E2`, `W_blk = W_blk(XREP-RM) + Delta W`, with
  * full regime: `Delta W = m_2 (2L^2 + 31 V L + 3L + 4V) + 8(k + 2)^2 (L^2 + 5 V L) + 40 V L + (k + 5) V m_E2 + 32 V (k + 3)^2`;
  * end regime: `Delta W = m_2 k (1 + 5V) + 8(k + 2)^2 (1 + 5V) + 32 V + (k + 5) V m_E2 + 32 V (k + 3)^2`.

**Algorithm `XREP-2`, branch `s` or `m`** (inputs `n`, `L`, `u`, reads; no `B`, no `h`). It is `XREP-RM` in its audited form (§3.2 of that note, with the `k`-mer relay memo of R-MD-1), with two more sub-samples per block (`m_2` and `m_E2` reads) and these changes.

* (d1) *Rows.* Every non-run vertex and every candidate head `G` keeps `row_G(s)`, `0 <= s < lambda - k` (full regime) or `s = 0` (end regime). Each entry is the least (two-block relay mean, span) over its offset. The first vertex computes its rows from scratch. A non-run child inherits them by Lemma INH, a candidate head from its run parent's class table by Lemma HD, with the new patterns estimated on the `m_2` sample. In the full regime each run class, when first met, first checks `sum_j p_j <= V` (⊥ otherwise; repair R-TBC-5), then builds its table `tab` of `p_j |D|` phase estimates and prefix minima. A run window keeps no rows.
* (d2) *Certificate and reveal at a non-run vertex `F`.* Let `mu` be the least value over the `k`-mer relay array and the rows. If some `k`-mer has relay mean at most `mu + 2 e_2`, take the least such offset and reveal as `XREP′` does. Otherwise take the least offset `s` whose row value is at most `mu + 2 e_2`, with its span `d`, and estimate on the `m_E2` sample `t_b` = the mean of `X` over `F|_{s + sigma_d(k)} ∪ {(lambda, b)}` for each letter `b`. Record the arrow `(F, b)` with estimate `t_b` iff `t_b > 2 e_E2`, and discover the child `F[1, lambda) b`.
* (d3) *Run vertex `F_phi`.* For each `b != P[phi + lambda]`, run `XREP-RM`'s existence test (`y^ > 1/(2H)` on the `m_B` sample). If it passes, compute the rows of `U = F_phi[1, lambda) b` (Lemma HD). If their least value is at most `1/(2H)`, **refute**: drop `(phi, b)`. Otherwise record the breaking arrow `(F_phi, b)` and discover `U` with these rows. The relay estimate of `U`'s last `k`-mer is made only then.
* (e) *Counts.* Apply the reconstruction from ratios (Lemma FR′) to the recorded arrows with non-run tails, whose estimates come from either reveal sample; stop (⊥) if a count exceeds `M`. For each recorded breaking arrow set its count to `c(U) - (sum of the reconstructed non-run-tail counts into U)` (head flow). **Drop** it if this is 0, and stop if it is negative.
* Everything else is `XREP-RM`'s: the count test, the first reveal, the windings of branch `s` or `m`, the circuit and the vote.

Every estimate is an exact rational combination of integer counters, as in `XREP`.

## 5. Theorem X2

**Lemma FR′ (counts from ratios at relative precision `1/18`).** [proved, from the argument of audit R-XU-1 of [xrep-unit-free-506-review.md](xrep-unit-free-506-review.md); verifier [E]: every count vector of length at most 4 with entries in `[1, 4]` and gcd 1, all sign patterns of errors `1/18` and `1/50`, mixed, and 3000 random vectors: 44,892 cases] Let `M = 4`, let `1 <= c(e) <= M` with gcd 1, and let `|x^_e - c(e)/h| <= delta_e/h` with `delta_e <= 1/18` (the two precisions may be mixed). Then `XREP′`'s rounding (ratios to the largest estimate, nearest member of `F_M`, ties to the smaller, scaled by the lcm and divided by the gcd) returns `c(e)` for every `e`.

*Proof.* `2 delta < 1`, so an arrow of largest estimate has the largest count `C`. For a ratio `c/C = a/b` in lowest terms, `C >= b`. Its estimate `(c + eta)/(C + eta_0)` differs from `a/b` by at most `2 delta/(C - delta) <= 2 delta/(b - delta)`. Any other member `a′/b′` of `F_M` is at least `1/(b M)` away. Rounding is exact if `2 delta/(b - delta) < 1/(2 b M)`, that is `delta (4 b M + 1) < b`. The hardest case is `b = 1`, which needs `delta < 1/(4M + 1) = 1/17`; `1/18` satisfies it. The scaled vector is the primitive integer vector proportional to the counts, which are coprime. ∎ At `delta = 1/15 = 1/(4M - 1)` two count-1 arrows with errors `-delta`, `+delta` give the ratio `7/8`, a tie between `3/4` and `1`, and the rounding fails [proved; verifier [E]].

**Proposition SC-X2 (constants).** [proved; verifier [F]] With `c_X2 = 1.5 x 10^11` (repair R-TBC-1): for `L >= 400`, `h > L`, `B >= h` and `n >= c_X2 N*(B, L, 2^-u)`, the least `H_0 = 2^j L >= h` is affordable for `XREP-2`. With `Need = (2/3) 52500 max(W_blk, N_blk L)/h_min^4`, the added part satisfies `Delta N L <= Delta W`, so `Need(XREP-2) <= Need(XREP-RM) + Delta Need`, `Delta Need = (2/3) 52500 Delta W/h_min^4`.

* *Exact range* `H < 12800`: the maximum of `Need(XREP-2)` is `1.16819 x 10^11`, at `L = 512`, `j = 2`, `k = 34` (full regime). The added part is at most `8.1715 x 10^10` (at `L = 524`, `j = 2`, full regime). `XREP-RM`'s exact maximum is reproduced, `5.775005 x 10^10` at `(404, 1)`.
* *Majorant region* `H >= 12800` (there `k >= 42`, `(5/4)^k <= H`, `L <= H/2`, `bitlen(HL) >= 23`, `h_min > H/2`). `Need(XREP-RM) <= 5.7751 x 10^10` at every scale [imported, audited: Proposition SC-RM]. `Delta Need <= max(A + f_full(k, H), f_nf(k, H))`. Here `A = 560000 * 63.1 * 50 kappa * 0.6932 * 2.09 = 8.1910 x 10^10` is the full-regime relay term, bounded by the test `Full(H)` (`L rho^k <= kappa H/bitlen(HL)`; the per-read relay cost is at most `63.1HL`, and `bitlen(8192HL^2) <= 14 + bitlen(HL) + log2 L` with `log2 L < (bitlen(HL)-1)/2`, so the ratio to `bitlen(HL)` is at most `2.09`). The `f` are sums of terms `a k^i (d + e log2 H) theta^k/H^{e′}` with `e′ >= 1`, decreasing in `H` (functions `maj_terms` of the verifier; they dominate the exact added `Need` at 13 sample points). So `Delta Need <= G(k) := max(A + f_full, f_nf)` at `H = max(12800, (5/4)^k)`. The maximum of `G` on `42 <= k <= 400` is `8.2909 x 10^10` at `k = 42`, so `Need <= 1.4066 x 10^11`.
* *Tail* `k > 400`: at `H = (5/4)^k`, `log2 H <= 0.321929 k`, the `H`-dependent part is a sum of 28 monomials `c k^i theta^k` with `c > 0`, `i <= 2` and `theta (401/400)^i <= 0.84785 < 1`. So it decreases from `k = 400` on, where it is `2.6 x 10^-16`.

`N_blk L <= W_blk` and `W_blk >= H^3` hold on the exact range, so the scale search's pre-check never binds, as in `XREP`. So `Need <= 1.4066 x 10^11 < c_X2` at every `L >= 400` and every scale. ∎

[numerical] The constant is set by `kappa`. At `kappa = 64` the full regime starts earlier (`j = 1` at `L = 400` and `L = 1000`), and the exact added part rises to about `1.66 x 10^11` (maximum at `L = 987`, `j = 1`). Not adopted.

**Theorem X2.** [proved] Both branches of `XREP-2` satisfy (B1) and (B3): each receives only `n`, `L`, `u` and the reads, and runs in worst-case `O(nL + L)` word-RAM work on every input. For every `L >= 400`, every integer `u >= 3` and every `n` at which `H_0` is affordable, branch `s` outputs a rotation of `S` with probability at least `1 - 2^-u` for every `S in H_X2s(L)`, and branch `m` does so for every `S in H_X2m(L)`. With Proposition SC-X2, both are raw-complete with `c_X2 = 1.5 x 10^11` and block failure at most `3 * 2^-10`, and each outputs **one** word. As a family of two branches they are raw-complete on `H_X2(L) ⊇ H_RM(L)`.

*Proof.* Fix one block, `H >= H_0 >= h` and `k = k(H) >= k_S`. The clauses hold at `k` with the family `D(H)`: (R1-2) by Lemma MONO2, (R3X) by §3, (R0′) because its certificate extends to a `k`-mer, and the rest by `XREP-RM`'s Lemma MONO′ [imported, audited].

*Events.* `XREP-RM`'s six events [imported, audited] are (G_c), (G_T), (G_R), (G_E) at `2^-11` each and (G_B), (G_D) at `2^-12` each, with the same samples and parameters. Two are new:

* (G_2): every pattern of the family `P_2(S)` has its `m_2`-sample mean within `e_2` of its frequency. `P_2(S)` consists of the natural-placement `(k, d)`-patterns of `S` at every position and offset (as queried for the first vertex and inherited by rows thereafter: at most `hL^2/2` placed patterns), the canonical phase patterns `P_j^∞|_{psi + sigma_d(k)}` (`P|D|` patterns), and the natural new patterns of the candidate heads `U_{j,phi,b}` (`3PL` patterns), with `d in D(H)` (repair R-TBC-1). It is fixed by `S` and has at most `hL^2/2 + P|D| + 3PL <= hL^2` members for `L >= 400` (`P <= h` by Lemma ST(4) under (R6+), `|D| <= L`). Every member has exactly `k` points, so Bernstein with `m_2 = B(k, e_2, 8192HL^2)` gives failure at most `hL^2 * 2/(8192 H L^2) <= 2^-12` (using `h <= H`).
* (G_E2): every pattern `Q ∪ {(lambda, b)}`, with `Q` a `(k, d)`-pattern of a `lambda`-window of `S` at some offset, has its `m_E2`-sample mean within `e_E2` of its frequency. There are at most `4hL|D|` of them, so the failure is at most `2^-12`.

The block fails with probability at most `4 * 2^-11 + 4 * 2^-12 = 3 * 2^-10`. As in `XREP`, the queries are adaptive but every query lies in these fixed families, by the induction below.

*On the events.*

* *Start.* `XREP-RM`'s count test and first reveal are unchanged. The second part of Lemma MK′ holds with (R0′) in place of (R1). Phase `k`-mers have count above `c*` (the first part of MK′, which does not use (R1)). The `k`-mer extension of (R0′)'s certificate has count `c*`. A non-phase `k`-mer `v` starts only non-run windows `F_y`, so `c(v) >= c(F_y) >= c*`. So the least `k`-mer count is `c*`, attained only off the phase `k`-mers, and a least-count `v` certifies the window it starts. The first reveal returns a true non-run vertex [proved].
* *Exploration* (induction over processed vertices). Let `F` be a true non-run vertex. Its `k`-mer array is within `eps′ <= e_2` (G_R), and its rows are within `e_2` (G_2) of the true rows (Lemmas INH, HD). `T_k^{D(H)}(F)` contains a certificate, so the true minimum is `c(F)/h` (Lemma C2(4)). The selected pattern has estimate at most `c(F)/h + 3 e_2`. A pattern of count at least `c(F) + 1` has estimate at least `(c(F) + 1)/h - e_2`, which is larger because `4 e_2 < 1/h`. So the selected pattern is a certificate. By Lemma C2(3) and (G_E) or (G_E2), each `t_b` is within `eps′` or `e_E2` of `c(F b)/h`. Count at least 1 gives at least `1/h - e_E2 > 2 e_E2`, and count 0 at most `e_E2`. So the recorded arrows are exactly the out-arrows of `F`, and the children are true windows. At a run vertex `F_phi`, the existence test passes for every true breaking arrow and for the false passes, and for nothing else (on (G_B), as in `XREP-RM`). For a true arrow, `U` is never refuted: every pattern of `U` has count at least 1, hence estimate at least `1/h - e_2 > 1/(2H)` (Lemma RF(2)). For a false pass, (R3X) at `k` gives either `c(U) >= 1`, and then `U` is a true vertex, recorded and not refuted; or a pattern of count 0 in the rows of `U`, estimate at most `e_2 < 1/(2H)`, and `U` is refuted. So every discovered string is a true window or a phase window (a phase window may have count 0, as in `XREP-R`; its false passes are covered by (R3X), which quantifies over all phases), and every arrow of `G_S` out of a discovered vertex is recorded or is a cycle arrow into a discovered phase window. `G_S` is strongly connected, so all of it is discovered, at most `h + P <= 2h <= V` strings (Lemma ST(4)). The class cap `sum_j p_j <= V` holds since `P <= h`.
* *Counts.* The recorded non-run-tail arrows are exactly the arrows of `G_S` with non-run tails, with counts in `[1, M]` and gcd 1 (Lemma UNIT if `J = 0`, (R5) otherwise, as in `XREP-RM`). Their estimates have relative error at most `1/18` (`eps′ h <= 1/50`, `e_E2 h <= 1/18`). Lemma FR′ returns them exactly. Head flow (Lemma HF) gives every recorded breaking arrow its exact count, 0 exactly for the false passes with an occurring head (Lemma RF(3)). Dropping those leaves the breaking arrows of `G_S` with their counts.
* *Windings, circuit, amplification.* As in `XREP-RM` [imported, audited]: Lemmas FL, GI′ and SC for branch `s`, Lemma LM for branch `m`; the recorded multigraph with the cycle arrows is `G_S`, and its Euler circuit spells a rotation of `S`. The vote fails only if at least `g/2` blocks fail, with probability at most `2^g (3 * 2^-10)^{g/2} = (12/1024)^{g/2} <= 2^-u` (exact binomial tails for `3 <= u <= 40` in verifier [F]).

*Work (B3).* `XREP-RM`'s accounting [imported, audited], plus the new steps. In the full regime the relay passes are: the first vertex (at most `L^2/2` patterns), at most `V` non-run vertices and `3V` candidate heads (`|D| <= L` new patterns each), and at most `V` class tables (at most `V L` patterns in all, by the cap `sum p_j <= V`). Each pass costs `3L` per read for the prefix sums, or `3p_jL` for a class, and `O(1)` per pattern (3 operations for a new vertex/head pattern, 4 for a first-vertex/class pattern; repair R-TBC-1). That totals at most `2L^2 + 31 V L + 3L + 4V` operations per read of the `m_2` sample. There are at most `L^2 + 5 V L` estimates, each `8(k + 2)^2` word operations of exact arithmetic. Rows, minima and tables cost `40 V L`. In the end regime each vertex and head has one `k`-point pattern (`k` operations per read): `k (1 + 5V)` per read. The two-block reveal makes at most `V` passes of `k + 5` operations per read and `4V` estimates of `8(k + 3)^2`. A candidate head costs no `k`-mer relay estimate unless it is recorded, so `XREP-RM`'s count of at most `(L - k) + V` fresh `k`-mer estimates stands. This is `O(W_blk)`, and `g W_blk <= nL` by affordability. Every loop is capped on every input: vertex cap `V`, at most 3 candidate heads per run vertex, the class cap, and the count and length checks before Hierholzer. ∎

## 6. Witnesses at `L = 1000`

[numerical: exact computations on specific words, verifier [H]; outside-row facts as in the cited notes] Constructions: `SAMECTX`, `SHADOW`, `BAL`, `TWO` as in [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §7 (seeds 50655, 50654, 50656, 50657). `O2` is as in [long-genome-marker-proposer-506.md](long-genome-marker-proposer-506.md) §5 (seed 5072). **`SHADOW′`** is `SHADOW` with its letter 3603, the one after the medium run (`C`), changed to `G`.

| Word | `h` | `k_S` | `H_0` | regime | windows without contiguous certificate | their certificates | (R3X) cases | outside `H_RM` because |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `SAMECTX` | 7724 | 40 | 8000 | full | 62 (`G A^998` entering the long run, and `A^t C X[0, 998 - t)` for `938 <= t <= 998`) | 62 end patterns | none (ISO) | (R1) |
| `SHADOW` | 6603 | 39 | 8000 | full | 1 (`A^998 C`, at 2004) | offset 378, span 621 (end pattern count 2) | none: the shadowed run ends with `C`, and `c(A^999 C) = 1` | (R1) and ISO |
| `SHADOW′` | 6603 | 39 | 8000 | full | 0 | — | `(A, 0, G)`: head `A^998 G` refuted by offset 378, span 621 | ISO only |
| `O2` | 7000 | 39 | 8000 | full | 204 (starts 0..201 inside the mosaic `Z`, and the two that wrap into it) | 204 end patterns | none (`J = 0`) | (R1) ((W1) holds) |

All four are in `C_506(1000)` (compacted BEST count) and in `H_X2s ∩ H_X2m`. `SAMECTX`, `SHADOW` and `SHADOW′` have one class `A`, dominance `Omega` 0.246, 0.301 and 0.301, and absent letters `C, G, T` (route A). Every certificate and refutation is recounted by direct scanning, and every certified window is checked to have no contiguous certificate. In `SHADOW`, the medium run's shadow lands with its first block exactly on the `C` between the runs, so the pair (offset 378, span 621) separates the two. `SHADOW`'s failed ISO is harmless for `XREP-2`. The shadowed medium run ends with `C`, the long run's real exit letter, so the existence test overstates an arrow that exists. Head flow is right once `A^998 C` is certified. `XREP-RM` failed there because that head had no certificate. `SHADOW′` isolates the other repair: all of its windows have contiguous certificates, and only the false proposal `A^998 G` has to be refuted. `SHADOW′` is primitive, has two coinciding `(L-1)`-windows inside the run (`dmin <= 1`), `2L <= h < K(1000)`, and is not `a^{h-1} c`. These are the facts that place `SHADOW` outside every row other than `XREP-RM`'s, by the argument of the `XREP` note §6.1, so `SHADOW′` lies outside the same rows [proved from the computed facts], and outside `H_RM` because ISO fails.

---

### Truth cases for h above about 2L (full regime)

For `h > 2L` (the "full regime" where `Full(H_0(h))` holds), two-block certificates with span family `D_full(k_S)` are affordable, and the XREP-2 proposer certifies non-run windows using either a `k_S`-mer or a `(k_S, d)`-pattern with `d > k_S`. The four witness types below are **explicitly witnessed** examples in `C_506(L)` with `h > 2L` that are handled by the XREP-2 two-block/end-pattern mechanism (as recounted in §6); this list is **not** claimed to be exhaustive over `C_506(L) ∩ {h > 2L}`.

| Word | `h` (relative to `L`) | `k_S` | `H_0` | regime | Certified by | Certificate details |
|------|----------------------|-------|-------|--------|-------------|---------------------|
| `SAMECTX` | `h >> 2L` (e.g. `h = 7724` at `L = 1000`) | 40 | 8000 | full | **end patterns** | 62 end-pattern certificates; ISO holds; outside `H_RM` by (R1) |
| `SHADOW` | `h > 2L` but marginal (e.g. `h = 6603` at `L = 1000`) | 39 | 8000 | full | **two-block pattern** `(offset 378, span 621)` | Separates the long run `A^{998}C` from the shadowed medium run `A^{~500}C`; end-pattern count 2 (shadowed match); ISO fails harmlessly |
| `SHADOW′` | `h > 2L` with ISO-breaking variant (e.g. `h = 6603` at `L = 1000`) | 39 | 8000 | full | **two-block refutation** | All windows have contiguous certificates; the false head `A^{998}G` is refuted by `(offset 378, span 621)` of count 0; ISO fails |
| `O2` | `h > 2L` (e.g. `h = 7000` at `L = 1000`) | 39 | 8000 | full | **end patterns** | 204 end-pattern certificates; (W1) holds; outside `H_RM` by (R1) |

**Known remaining/open cases (not an exhaustive partition):**

- **Band-type truths** (`L < h <= 2L`): `Full(2L)` is false for every `L >= 400`, so only the end-regime family `T_{k_S}^{D_end}` is tested. In this regime, `SHADOW`-type windows `A^{lambda-1}C` have end-pattern count 2 (shadowed medium-run match) and no contiguous certificate, so they remain uncertified. Lemma B1 and Witness B2 demonstrate this obstruction at `L = 1000`, `h = 1600`.

- **O3-type truths** (`m` spread near-copies): Witness O3 shows that `m` near-copies of a read-length stretch defeat every certificate with fewer than `m` blocks. With `r = 2`, Proposition MB implies `S ∉ H_X2` when `F` is non-run and `beta >= k_S`. No fixed number of blocks covers the full benchmark class (Proposition MB).

- **Meter-dominated truths** (`BAL`, `TWO`, `HIGH-P`): These fail clauses (R4) and (L*) or have dominant meter patterns; certificates do not address their obstruction. Their problem is the meter, not the two-block certificate coverage.

- **Unrefutable false heads** ((R3X) fails): Five of 47 planted false passes have a head that does not occur and whose every two-block pattern occurs. These need a start-anchored test or a third block (Proposition MB's `r = 3`).

**Witnessed certified examples for h > 2L (not exhaustive):** The four witness types above (`SAMECTX`, `SHADOW`, `SHADOW′`, `O2`) are explicit witnesses whose certificates/refutations are recounted in §6 and verified by the verifier block [H]. No claim is made that these are the only certified subclasses of `C_506(L)` with `h > 2L`.

---

Oracle runs at `H = 8000` (every estimate moved to an end of its tolerance or alternately) [numerical; verifier [H]]:

| Word | branch, mode | `XREP-2` | vertices | two-block reveals | refuted heads | `XREP-RM`'s block |
| --- | --- | --- | --- | --- | --- | --- |
| `SAMECTX` | `s`, hi | `canon(S)` | 7721 | 62 | 0 | refused (negative cycle multiplicity) |
| `SHADOW` | `m`, lo | `canon(S)` | 6600 | 1 | 0 | refused (flow) |
| `SHADOW′` | `s`, alt | `canon(S)` | 6600 | 0 | 1 | refused (flow) |
| `O2` | `s`, lo | `canon(S)` | 7000 | 204 | 0 | refused (unbalanced) |

Small members (below the class's `L >= 400`, so they check the code path only): analogues of `SAMECTX`, `SHADOW`, `SHADOW′`, `O2` and `XREP-RM`'s shapes at `L in {64, 80}`. Rows are inherited and compared with rows from scratch. 224 exact-oracle runs return `canon(S)` in four modes, at two scales and in every branch whose class holds the word. The `SAMECTX`, `SHADOW` and `O2` analogues use two-block reveals, and the `SHADOW′` analogues refute false heads. `XREP-RM`'s block returns none of the 16 runs on the four analogues. 16 runs in the forced end regime succeed. The work counters stay within their caps on members and on 32 runs on arbitrary words [numerical; verifier [G]].

## 7. Obstructions

**Proposition MB (no fixed number of blocks suffices).** [proved; witness `O3` numerical, verifier [I]] Let `r >= 1` and `beta >= 1`. Suppose a `lambda`-window `F` occurs once in `S` and `S` contains `r + 1` other `lambda`-windows `F^{(1)}, ..., F^{(r+1)}`, where `F^{(i)}` differs from `F` exactly in column `a_i` and `a_{i+1} - a_i >= beta`. Then every sub-pattern of `F` made of at most `r` contiguous blocks of at most `beta` letters each has count at least 2. If moreover `S` is primitive and every `lambda`-window of `S` occurs once (W1), then `S in C_506(L)`; and with `r = 2`, `beta >= k_S` and `F` non-run, (KR2μ) fails at `F` for every span family, so `S notin H_X2` (repair R-TBC-2).

*Proof.* A block of at most `beta` letters contains at most one of the columns `a_i`, so `r` blocks miss some `a_i`. The pattern then occurs at `F^{(i)}` as well as at `F`. Under (W1) every vertex of `G_S` has one out-arrow and one in-arrow, of multiplicity 1, so `G_S` is one cycle of length `h` with one Euler circuit, and for primitive `S` the fibre is the rotation class of `S` (`XREP` note Lemma W and Theorem B [imported, audited]). A `k_S`-mer is one block of `k_S <= beta` letters, and a two-block pattern has two blocks of at most `b_1(k_S) <= beta` letters, so with `r = 2` no member of `T_{k_S}^{D}(F)`, for any span family `D`, certifies `F`. ∎

Witness **`O3`**: 7000 letters of `Random(50661)` (one `rng.choice("ACGT")` per letter); `Z = S[0, 999)` is copied to `2000`, `3500`, `5000`, and the copy's letter at offset 100, 450, 800 respectively is moved to the next letter in the order `A, C, G, T` (cyclically). It is primitive and has (W1), so it is in `C_506(1000)`; the variant columns are 350 apart, more than `k_S = 39`. Window 0 (`= Z`, non-run) has count 1, every `k_S`-mer in it (`k_S = 39`) occurs at least 3 times, and an exhaustive check of every offset and span finds no two-block pattern of count 1 (likewise at window 1). A three-block pattern of 13-letter blocks centred on columns 100, 450 and 800 has count 1 [numerical]. Windows 0 and 1 are the uncertified ones. So `O3` needs three blocks, and an `O3` with `m` copies needs `m` blocks. The full-family cost of `r`-block certificates grows like `L^{r-1}` placements per vertex [proved, by the count of new placements as in Lemma INH; affordability judgement as in Proposition COST].

**The end regime.** [proved from the structure; verifier [I] for `SHADOW`] In the end regime the family is `{k`-mers, end pattern`}`. `SHADOW`'s window `A^{lambda - 1} C` has end-pattern count 2 (the medium run's shadow) and no contiguous certificate, so it is uncertified. The same holds in any word with this structure (a long run, the separator `C`, a medium run in step exiting with `C`). So `SHADOW`-type truths are open whenever `h <= 2^{j_full(L) - 1} L`, in particular throughout the band (`Full(2L)` fails for every `L >= 400`, §1). So is `SHADOW′`-type when its false head has no refuting end pattern.

**Unrefutable false heads ((R3X) fails).** [numerical; verifier [D]] 5 of the 47 false passes in the planted search have a head that does not occur and whose every two-block pattern occurs. [judgement] These need the start-anchored test that `XREP-RM`'s §7 mentions, or a third block.

**Untouched by certificates.** [imported: medium-and-dominant-runs-506.md §7; numerical, verifier [I]] `BAL` (balanced composition: `delta_b = 0`, `Omega = 57.14`) and `TWO` (two classes, every letter used: `Omega = 47.86`) fail (R4) and (L*), so they remain outside `H_X2`. `HIGH-P` (periods above `p_R(L)`) is as before (the `+` instances). More than 4 copies of a non-run window, (R5), (R6+) and `h = L` are as in `XREP-RM`.

## 8. How this changes the map

* **New rows**, replacing `XREP-RMs` and `XREP-RMm` (their classes are contained, Proposition CONT2):

| Regime of the truth | Listed by (raw-complete, fast) | `c_q` | Source (audit state) |
| --- | --- | --- | --- |
| `h > L`, `L >= 400`, `S in C_506(L)`, run windows with any count: (R0′); (R1-2) every non-run window certified by a `k_S`-mer or a two-block pattern (all spans if `Full(H_0(h))`, else the end pattern); (R2); (R3X) false passes refuted or with an occurring head; (R4); (R5); (R6+) | **`XREP-2s` (new; replaces `XREP-RMs`)** | `1.5 x 10^11` | **Theorem X2** (this note; audited with repairs R-TBC-1..5) |
| the same with (R4) replaced by (L*) or `J = 0` | **`XREP-2m` (new; replaces `XREP-RMm`)** | `1.5 x 10^11` | **Theorem X2** (this note; audited with repairs R-TBC-1..5) |

* **Family size** is unchanged, since two branches replace two. `c_X2` is far below `SHORT`'s `2^4140`, so `C` is unchanged [proved].
* **Open set.** In `U(a) ∩ {2L <= h < K}`, `SAMECTX`, `SHADOW` and `O2` move from open to listed (by `XREP-2`, once this note is audited), together with the new listed witness `SHADOW′`. The new open witness is `O3` (Proposition MB). `BAL`, `TWO` and `HIGH-P` stay. The band row is unchanged: there only end patterns are affordable, and no explicit band witness outside every row is known [judgement].

## 9. Verifier

[verify_506_two_block_certificates.py](verify_506_two_block_certificates.py) (standard library, `python3 -I`; it resolves this note's links from `docs/research/`) prints `OK: 45 checks passed (10 blocks: A B C D E F G H I L)` and exits 0 in about 3.5 minutes. `--quick` runs smaller sweeps. `--mutate` replaces one claim in each block by a false variant, prints `MUTATION: 10/10 blocks caught` and exits 1. The independent audit checker [verify_506_two_block_certificates_audit.py](verify_506_two_block_certificates_audit.py) (fresh implementation, T1–T8) passes default/`--mutate` and confirms the repaired constants and witness facts. Blocks:

* **[A]** Lemma C2 and Lemma MONO2 by brute force; least counts over the even-split family and their stability from `k` to `k + 1`.
* **[B]** Lemmas INH and HD against rows from scratch.
* **[C]** Proposition ANCH: the explicit word, recounted by scanning; the random census.
* **[D]** Lemma RF on planted run words: Lemma TB's difference, head flow, no true head refuted, the last `k`-mer of a passing head occurs, ISO leaves no false pass, and the three kinds of false passes.
* **[E]** Lemma FR′ (44,892 cases) and its sharpness at `1/15`; the decision margins for every `h <= H` at five scales.
* **[F]** Proposition REG and the first full scales; Proposition SC-X2: exact `Need` on every `(L, j)` with `H < 12800`, with `XREP-RM`'s exact maximum reproduced; the majorant against exact values, on `42 <= k <= 400`; the tail by monomials; block failure and the vote.
* **[G]** Exact-oracle runs of `XREP-2` on small members (analogues and containment shapes), `XREP-RM`'s block on the analogues, the forced end regime, work counters on arbitrary words, Proposition CONT2 on random small words.
* **[H]** `SAMECTX`, `SHADOW`, `SHADOW′`, `O2`: class facts, recounted certificates and refutations, outside-row facts, oracle runs of `XREP-2` and of `XREP-RM`'s block.
* **[I]** `O3` (exhaustive), `SHADOW` in the end regime, `BAL`, `TWO`.
* **[L]** Every relative link resolves from `docs/research/`.

Not checked: the imported results (`XREP-RM`'s events, constants and Lemmas ST, FL, SC, GI′, MK′, LM, HF, TB as audited; Lemma S; Bernstein's inequality; `X5`; the map's rows), and a full block at the theorem's sample sizes.

## Ledger

**Question.** `XREP`'s (KRμ) and `XREP-RM`'s (R1) need every `(L-1)`-window to contain a contiguous pattern of at most `k_S` letters with the window's count. `SAMECTX`, `SHADOW` and `O2` fail this but are in `C_506`. The tasks: generalise to two-block certificates; find a search that fits `O(nL)`; state and prove a theorem with read constant, failure probability, worst-case `O(nL)` and containment of `H_RM`; place the witnesses; state what remains.

**Result.**

1. **Lemma C2**: any sub-pattern with the window's count is a certificate, and the least count over any family containing one is the window's count. **Lemma MONO2**: two-block certificates persist from `k_S` to `k(H)`.
2. **Search.** Anchoring the first block at the least-count `k`-mer is incomplete (**Proposition ANCH**). Along an arrow every placement but one per span is inherited (**Lemmas INH, HD**), so the full family costs `|D| <= L` new estimates per vertex. **Proposition COST**: affordable iff `Full(H)`, which holds for `H >= (L log(HL)/32)^{1.31}` roughly, never in the band. The brief's exponent `1.48` is `1.91` for `k`-letter blocks and `1.31` for the half-length blocks used here. The end pattern is affordable at every scale.
3. **Lemma RF** and (R3X): false passes of the existence test are refuted by a two-block pattern of count 0 or killed by zero head flow. ISO implies (R3X).
4. **Theorem X2**: `XREP-2s`, `XREP-2m` are raw-complete in worst-case `O(nL)` on `H_X2s ⊇ H_RMs` and `H_X2m ⊇ H_RMm`, `c_X2 = 1.5 x 10^11` (exact maximum `1.16819 x 10^11`), block failure `3 * 2^-10`, failure `2^-u`, one word each. Lemma FR′ (precision `1/18`) is used for the two-block reveal.
5. **Witnesses**: `SAMECTX`, `SHADOW`, `O2` and the new `SHADOW′` are in `H_X2`, outside `H_RM`.
6. **Obstructions**: Proposition MB (`m` spread near-copies need `m` blocks; witness `O3` in `C_506`). `SHADOW`-type windows are open in the end regime, in particular in the band. Unrefutable false heads remain. `BAL`, `TWO`, `HIGH-P`, (R2), (R5), (R6+) and `h = L` are unchanged.

**Epistemic class.**

* [proved]: Lemmas C2, MONO2, INH, HD, RF, FR′; Propositions REG, ANCH (by an exhibited word), COST (arithmetic), CONT2, SC-X2, MB; Theorem X2; the band statement `Full(2L)` false for `L >= 400`; the outside-row statements for `SHADOW′` from the computed facts.
* [proved, imported, audited]: `XREP-RM` (Theorem RM, its events and constants, Lemmas TB, HF, GI′, MK′ first part, MONO′, LM), `XREP-R` (Lemmas ST, FL, SC), `XREP′` (Lemmas XR1, FR, UNIT), the audit R-XU-1 argument behind Lemma FR′, `LMARK` Lemma KR1, Lemma S, `X5`.
* [numerical]: every fact about `SAMECTX`, `SHADOW`, `SHADOW′`, `O2`, `O3`, `BAL`, `TWO` at `L = 1000`; the first full scales; the brute-force and census counts; the oracle runs.
* [judgement]: the plain descriptions; that indexing by the first block does not help in the worst case; that no band witness outside every row is known; the remarks on `kappa = 64` and on `r`-block costs.

Audited (PASS with repairs R-TBC-1..R-TBC-5; see the review); not Lean-checked.

**Evidence.** The proofs above; the verifier ([verify_506_two_block_certificates.py](verify_506_two_block_certificates.py), `OK`, 10 blocks; `--mutate` fails); the audited notes [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) and its review [medium-and-dominant-runs-506-review.md](medium-and-dominant-runs-506-review.md), [periodic-run-counts-506.md](periodic-run-counts-506.md), [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) with [xrep-unit-free-506-review.md](xrep-unit-free-506-review.md), [long-genome-marker-proposer-506.md](long-genome-marker-proposer-506.md); [composition3-promise-506.md](composition3-promise-506.md) (`C_506`, `X5`); [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (Lemma S); [tournament-composition-506.md](tournament-composition-506.md) (raw completeness).

**Failed approaches.**

* *Least-count `k`-mer as the first block, scan the second* (the brief's suggestion). Incomplete (Proposition ANCH).
* *Blocks of `k` letters each (`2k` points).* Correct, but the variance `rho^{2k}` moves the full family's threshold from exponent 1.31 to 1.91, and even the end pattern costs a factor `rho^k` more [proved arithmetic].
* *Fresh rows at every vertex.* `L^2/2` estimates per vertex: about `L/2` times the inherited cost.
* *Indexing reads by block-1 occurrence.* Unbiased only up to `R^k 59^{-(j_0+1)}` per read, and no gain where runs give every read a near-occurrence [judgement].
* *Using the existence test's count as the arrow count.* Wrong by the number of shadowed matches (Lemma TB). Head flow is exact once the head is certified.

**Recommended next packet.**

1. ~~An independent audit of this note, especially: Lemma MONO2 with the regime switch; Lemma RF(1) and the argument that refuting patterns at `k_S` have span above `k`; the start under (R0′); the union sizes of (G_2) and (G_E2); the work count of the full regime; Proposition SC-X2's majorant (the use of `Full(H)` in `A`).~~ Done (2026-12-25 audit, repairs R-TBC-1..R-TBC-5; the full-regime relay is now `2L^2 + 31VL` per read with the class cap checked before building).
2. **Three-block certificates at fixed spans** for `O3`-type truths, with `r`-block costs per Proposition MB, and the question whether `m` spread near-copies at growing `m` are identifiable by another route (they have `dmin = 1`).
3. **The band.** A cheaper family than all spans for `h <= 2L`: spans from the data, for example spans at which the existence test or the reveal disagrees, or a test anchored at the run's start for `SHADOW`-type heads.
4. **Meters for `BAL` and `TWO`** (`XREP-RM`'s next packets 2 and 3), which certificates do not touch.

**10. Two-block certificates in the band `L < h < 2L`** [proved, finite check].

**Conventions.** As in §0. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x + lambda)` is a cyclic `(L-1)`-window. `k_S = k_S(h) = min(klog(h), floor(L/2))`. `H_0(h)` is the least `2^j L >= h` with `j >= 1`. `Full(H)` holds iff `L * 3307^{k(H)} * bitlen(H*L) <= 32 * H * 3136^{k(H)}` in exact integer arithmetic. `rho = 3307/3136`, `kappa = 32`. The tested end-regime family at scale `H` with `Full(H)` false is `T_{k(H)}^{D_end}(F) = {contiguous k(H)-mers of F} ∪ {E_{k(H)}(F)}` (one end pattern per window).

**Lemma B1 (band forces the end regime).** [proved] Assume `L >= 400` and `L < h < 2L` (the band). Then `H_0(h) = 2L`, `Full(2L)` is false, and `D_S = D_end = {lambda}`. Consequently at scale `H_0(h)` the tested two-block family is only the end pattern plus the contiguous `k(H_0)`-mers of `F`; the same holds at every higher scale `H` with `Full(H)` false. This is an initial interval by Proposition REG imported (once `Full` becomes true it stays true).

*Proof.* Since `L < h <= 2L - 1`, the least scale `2^j L >= h` with `j >= 1` is `2L`, so `H_0(h)=2L`. By definition of `Full` (dividing by `L`), `Full(2L)` means `rho^{k(2L)} * bitlen(2L^2) <= 64`. At `L=400` this fails because `k(800)=29`, `bitlen(320000)=19`, and `rho^{29} * 19 = 88.601... > 64` (exact rational ratio `1.384394...`). For larger `L` both factors are nondecreasing in `L` (`k(2L)=min(klog(2L),L)` is nondecreasing and `bitlen(2L^2)` is nondecreasing), so the inequality fails for every `L >= 400`. Therefore `D_S = D_end` by definition, and `D(H_0)=D_end`. For any scale `H >= H_0(h)` with `Full(H)` false, `D(H)=D_end` as well. ∎

**Witness B2 (band SHADOW obstruction, fixed instance).** [proved by explicit finite check] Fix `L = 1000`, `lambda = 999`, `h = 1600` (band: `1000 < 1600 < 2000`), and `k_S = k_S(1600) = min(klog(1600), floor(L/2)) = min(33, 500) = 33`. Let `S := A^{1098} C A^{500} C` (cyclic, length 1600; `C` at positions 1098 and 1599). Then `S` is primitive, and the window `F := S[100, 100+lambda) = A^{998} C` is a non-run `(L-1)`-window with the following properties:

1. `c(F) = 1` (its only cyclic occurrence starts at 100; the only other position with `S[y+998]=C` is `y=601`, but `S[601+497]=S[1098]=C` while `F[497]=A`).
2. The contiguous `k_S`-mers of `F` are exactly `A^{33}` with cyclic count 1534 and `A^{32}C` with cyclic count 2 (occurrences at 1066 and 1567). In particular the contiguous-`k_S`-mer minimum is 2, attained at `A^{k_S-1}C`.
3. The end pattern `E_{k_S}(F) = F|_{[0,b_1) ∪ [lambda-b_2, lambda)}` with `b_1=ceil(k_S/2)=17`, `b_2=floor(k_S/2)=16` has cyclic count 2 (occurrences at positions 100 and 601). Its last block is `F[983,999)=A^{15}C = A^{b_2-1}C` (columns 983..997 are `A`, column 998 is `C`).
4. Therefore `min_{P in T_{k_S}^{D_end}(F)} c(P) = 2 > 1 = c(F)`, and `F` has no certificate in the end-regime family.

*Proof.* (1) `F` contains `C` only at column 998. The two `C`'s of `S` are at 1098 and 1599, so `S[y+998]=C` only for `y=100` and `y=601` (mod 1600). At `y=100`, `S[100,1098)=A^{998}` and `S[1098]=C`, giving `F`. At `y=601`, `S[601+497]=S[1098]=C` but `F[497]=A`, so the window differs. (2) `F=A^{998}C` has contiguous 33-mers `A^{33}` at offsets 0..965 and `A^{32}C` at offset 966. Direct cyclic counting in `S` gives `c(A^{33})=1534` and `c(A^{32}C)=2` (anchors 1066,1567). (3) The end pattern requires `A^{17}` on columns 0..16 and `A^{15}C` on columns 983..998. At `y=100` this is the true window. At `y=601`, columns 0..16 map to `S[601..617]=A^{17}`, and columns 983..998 map to `S[1584..1598]=A^{15}` followed by `S[1599]=C`. No other anchor satisfies the right block `A^{15}C`. (4) By (1)-(3) and Lemma C2(1) (a sub-pattern has count at least the window count; conversely a certificate would need count 1), the minimum over contiguous `k_S`-mers and the end pattern is 2, while `c(F)=1`. ∎

**Corollary B3 (end-pattern two-block certificates are not complete in the band).** [proved] There exists a primitive cyclic band truth `S` at `L=1000`, `h=1600` and a non-run window `F=A^{998}C` of `S` such that no contiguous `k_S`-mer and no end pattern certifies `F`. Hence the end-regime family `T_{k_S}^{D_end}` is not a certificate family for every band truth, and `XREP-2`'s end-regime branch cannot list this window by a certificate (it may still be excluded by other means only if some other mechanism applies; this note makes no such claim).

*Proof.* Immediate from Lemma B1 (for `L=1000`, `h=1600`, `H_0=2000`, `Full(2000)` false, so the tested family is the end regime) and Witness B2. ∎

**Scope and non-claims.** [proved] This note establishes only the obstruction above. It does **not** claim:
- that B2 is outside every merged proposer row (that would require a row-by-row check against the full family and is not done here);
- that no other affordable band mechanism certifies B2 (a different proposer may list it);
- that every SHADOW-type word lies in the band obstruction class beyond the exhibited witness;
- that the fixed witness `S` is in `C_506(1000)` (not checked here);
- that the same `h=1600` witness gives the same band/end-regime obstruction for every `L>=400` (for `L!=1000` the window form/counts and the band condition change; this is not claimed);
- any lower bound for the #506 milestone-2 family, any closure of the band, or milestone-2 completion.

[judgement] The mechanism is the same as the SHADOW obstruction in [two-block-certificates-506.md](two-block-certificates-506.md) §7: a medium run in step shadows the end pattern. The only new point is that the band forces `D_S=D_end` at the truth scale `H_0` (and at every scale before `Full(H)` becomes true), so the full-span repair used by `XREP-2` outside the band is unavailable at those scales.

**Verifier.** [verify_506_band_two_block_in_main.py](verify_506_band_two_block_in_main.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` replaces one checked claim by a false variant, prints `MUTATE: FAIL` diagnostics, and exits 1. Blocks:
- **[A]** Lemma B1 arithmetic: `Full(2L)` fails for `L=400..20000` and sampled `L` up to `10^6`; monotonicity sanity (`k(2L)`, `bitlen(2L^2)` nondecreasing).
- **[B]** Witness B2 at `L=1000`, `h=1600`: primitive/period, `c(F)=1` with only anchor 100, contiguous `k_S`-mer counts exactly `{A^{33}:1534, A^{32}C:2}`, end-pattern count 2 with anchors 100 and 601, end-regime family minimum 2.
- **[L]** Every relative link in this note resolves from `docs/research/`.
