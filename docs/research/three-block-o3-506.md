# Three-block certificates for O3-type spread-near-copy windows: a constructive certificate and a two-block obstruction (#506, exactly `epsilon = 1/20`)

Status: research note; audited (PASS with repairs R-3BO3-1..R-3BO3-3, 2026-12-25; see [three-block-o3-506-review.md](three-block-o3-506-review.md)); not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `950bada8` (read-only context; this packet's branch is based on the same base). It uses the merged and audited [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Proposition MB, the O3 witness and its verifier block [I]; audit PASS with repairs R-TBC-1..R-TBC-5, [two-block-certificates-506-review.md](two-block-certificates-506-review.md)), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (conventions, `C_506`) and [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (§3.4, O3 as the named open witness after the two-block note). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

`XREP-2` certifies a non-run window by one short block or by two short blocks placed inside it. This fails on genomes that contain the same read-length window several times except for one changed letter in each copy, with those changed letters far apart: every one- or two-block piece of the true window also appears in one of the near-copies. The `O3` witness is the three-copy case (`r = 2` near-copies, three variant columns).

This note records the small exact fact that closes this case and no more. For an O3-type window (three spread variant columns), a three-block pattern that covers one variant column per near-copy excludes every named near-copy, and for the concrete `O3` witness such a pattern has count 1, so it is a certificate (Lemma 2, [numerical] on `O3`). The obstruction is the same as Proposition MB: no one- or two-block pattern can do this, and more generally `m` spread near-copies defeat every certificate with fewer than `m` blocks (Lemma 1, [proved]). The cost obstruction remains: an `r`-block family has on the order of `L^{r-1}` placements per window, so the three-block full family is not affordable by the `XREP-2` full-regime accounting; this note gives no affordable three-block proposer and no closure claim.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 [imported, audited]. `L >= 400` unless said otherwise, `lambda = L - 1`. `S` is a primitive circular word of length `h > L` over `{A, C, G, T}`. For a string `F` of length `lambda`, `c(Q)` is the number of cyclic anchors `y in Z_h` at which sub-pattern `Q` of `F` occurs (every point `(c, w)` of `Q` satisfies `S[y + c] = w`). A sub-pattern `P` of `F` is a *certificate* of `F` when `c(P) = c(F)`; Lemma C2 of the two-block note [imported, audited] gives `c(P) >= c(F)` and the certificate property (an anchor of `P` is an anchor of `F`).

## 1. O3-type spread-near-copy windows

**Definition (spread near-copies, O3-type).** [proved definition] Fix `r >= 1` and `beta >= 1`. A `lambda`-window `F` of `S` is an *(r, beta)-spread near-copy window* if `c(F) = 1` and `S` contains `r + 1` other `lambda`-windows `F^(1), ..., F^(r+1)` such that for every `i`, `F^(i)` differs from `F` at exactly one column `a_i`, the variant columns are ordered `a_1 < ... < a_{r+1}`, and `a_{i+1} - a_i >= beta` for `1 <= i <= r`. The case `r = 2` (three near-copies, three variant columns) is called **O3-type**.

The condition forces the three/four witness windows to be distinct (`F` has count 1 and each `F^(i)` differs from it). It does not assume that `F^(1),...,F^(r+1)` are the only windows close to `F`, and it does not assume `S in C_506(L)` except where stated.

## 2. Obstruction: fewer than `m` blocks fail

**Lemma 1 (block lower bound, MB specialization).** [proved; imported from two-block-certificates-506.md Proposition MB, whose proof is reproduced here at the same scope] Let `F` be an `(r, beta)`-spread near-copy window with variant columns `a_1 < ... < a_{r+1}`. Every sub-pattern of `F` made of at most `r` contiguous blocks, each of at most `beta` letters, has count at least 2. In particular an O3-type window (`r = 2`) has no 1-block and no 2-block certificate made of blocks of length at most `beta`.

*Proof.* A contiguous block of at most `beta` letters covers an interval of width at most `beta - 1`, so it contains at most one of the columns `a_i` because `a_{i+1} - a_i >= beta`. Therefore `r` such blocks cover at most `r` of the `r + 1` variant columns, and some `a_i` is not covered. The near-copy `F^(i)` differs from `F` only at `a_i`, hence it agrees with `F` at every point of the pattern. The pattern occurs at the anchor of `F^(i)` and at the anchor of `F`, so its count is at least 2. A certificate would need count `c(F) = 1` (Lemma C2), impossible. ∎

**Corollary 1 (no fixed block number suffices, obstruction clause).** [proved obstruction; existence for `r=2` numerical, for `r>2` judgement] For any fixed `r >= 1`, if a truth contains an `(r, beta)`-spread near-copy window with `beta >= k_S`, then no family of sub-patterns all made of at most `r` contiguous blocks of at most `beta` letters contains a certificate of that window. For `r = 2` the explicit witness `O3` below is such a truth in `C_506(1000)` [numerical]. For `r > 2` an analogous construction is expected by the same mechanism but is not constructed or verified here [judgement]. Therefore no fixed number of contiguous blocks can be a uniform certificate family for all such spread near-copy truths; this does not rule out other routes. [The obstruction clause is proved by Lemma 1; the `r=2` existence is witnessed by `O3`.]

## 3. Constructive three-block certificate for O3

**Lemma 2 (three-block certificate for an O3-type window).** [proved for the criterion; numerical for the O3 witness] Let `F` be an O3-type window with variant columns `a_1 < a_2 < a_3` and gap parameter `beta`.

1. *Variant-column exclusion.* Let `P` be any sub-pattern of `F` that contains the three points `(a_1, F[a_1]), (a_2, F[a_2]), (a_3, F[a_3])`. Then the named near-copies `F^(1), F^(2), F^(3)` are not anchors of `P`, and $c(P) = c(F) = 1$ if and only if no other `lambda`-window anchor of `S` agrees with $F$ at $a_1,a_2,a_3$.
2. *Concrete O3 certificate.* Let $S = O3$ be the word of length $h = 7000$ over $\{A,C,G,T\}$ defined by the deterministic construction in [verify_506_two_block_certificates.py](verify_506_two_block_certificates.py) (Random(50661) base; $Z=S[0,999)$ copied to positions $2000,3500,5000$ with the letter at offsets $100,450,800$ advanced cyclically in `A,C,G,T`), and let $L=1000$, $\lambda=999$, $F=S[0,\lambda)$, $k_S = k_S(h)=39$, $b_3 = \lceil k_S/3\rceil = 13$. Then $S$ is primitive and in $C_506(1000)$ [imported, numerical: two-block note §7 / verifier block I, by (W1) and the compacted BEST count], $F$ is O3-type with $(a_1,a_2,a_3)=(100,450,800)$ and $\beta=350 >= k_S$, $c(F)=1$, every $k_S$-mer of $F$ has count at least 3, no 1- or 2-block sub-pattern of $F$ in the full two-block family $T_{k_S}^{D_{full}(k_S)}(F)$ has count 1 (exhaustive), and the explicit three-block pattern
   $$P_3 = F[100-\lfloor b_3/2\rfloor,\; 100-\lfloor b_3/2\rfloor + b_3)\ \cup\ F[450-\lfloor b_3/2\rfloor,\; 450-\lfloor b_3/2\rfloor + b_3)\ \cup\ F[800-\lfloor b_3/2\rfloor,\; 800-\lfloor b_3/2\rfloor + b_3),$$
   placed at the natural offsets $0,350,700$ relative to its first block (equivalently containing the absolute columns around $100,450,800$ in $F$), has $c(P_3)=1$. Therefore $P_3$ is a three-block certificate of $F$.

*Proof.* (1) Since $P$ is a sub-pattern of $F$, $c(P) >= c(F)$ by Lemma C2(1). The near-copy $F^{(i)}$ differs from $F$ only at $a_i$, so it disagrees with $P$ at $(a_i,F[a_i])$ and is not an anchor of $P$. Any anchor of $P$ is a window that agrees with $F$ at $a_1,a_2,a_3$; conversely $F$ is such an anchor. Thus $c(P)=c(F)=1$ exactly when no other window does so.

(2) The construction makes $S[2000:2999],S[3500:4499],S[5000:5999]$ equal to $Z=S[0:999]$ except at the single offsets $100,450,800$ respectively, and the changed letters differ from $Z$ at those offsets; hence the corresponding $\lambda$-windows differ from $F$ only at columns $100,450,800$. The verifier [numerical] confirms $c(F)=1$, primitivity, (W1) and $S\in C_506(1000)$, the exact one-column differences, the minimum $k_S$-mer count $\ge 3$, the exhaustive two-block failure, and $c(P_3)=1$. The two-block failure is also a consequence of Lemma 1 with $\beta=350 >= 13 = b_3$ (and a fortiori for blocks of length at most $b_1(k_S)=20$). ∎

## 4. Cost obstruction (partial)

[proved counting; judgement for affordability] Fix block lengths summing to $k$ and a span family of size $\Theta(L)$. The total number of $r$-block placements in one $\lambda$-window is $\Theta(L^r)$ ($r$ free offset/span parameters), while the incremental number of new placements whose last block ends at a fixed new column is $\Theta(L^{r-1})$ (the remaining $r-1$ span/offset parameters). For $r=2$ this gives $\Theta(L^2)$ total placements and $\Theta(L)$ new ones per vertex, matching the two-block note ($|D| \le L$ new patterns per row, Lemma INH / Proposition COST). For $r=3$ it gives $\Theta(L^3)$ total and $\Theta(L^2)$ new placements per inherited row/vertex.

Thus a three-block analogue of the $XREP-2$ full-family row test would require $\Theta(L^2)$ new pattern estimates per vertex in the worst case, before the per-read prefix-difference cost: a factor $\Theta(L)$ larger than the two-block full regime, whose relay already sits at the $Full(H)$ boundary (Proposition COST of the two-block note). The end-pattern regime (one fixed placement per window) is affordable but does not help O3-type windows: Lemma 1 rules out every two-block pattern, including the end pattern, when $\beta$ is at least the block length.

This note does not construct an affordable three-block proposer, does not give a three-block row-inheritance scheme, does not treat the band $L < h < 2L$ beyond this obstruction, and does not claim that three blocks cover all O3-type truths in $C_506(L)$ (Lemma 2(1) needs the extra "no other window matches the chosen variant columns" condition, which holds for $O3$ but is not automatic from the spread-near-copy definition alone).

## 5. Verifier

[verify_506_three_block_o3.py](verify_506_three_block_o3.py) (standard library, `python3 -I`) prints `OK: ...` and exits 0. `--mutate` replaces one claim in each block by a false variant and exits 1 after reporting caught mutations. Blocks:

* **[A]** Lemma 1 on small exhaustive cases: for random/constructed $(r,\beta)$-spread near-copy windows ($r\in\{1,2,3\}$), every contiguous $r$-block pattern of block length at most $\beta$ has count at least 2.
* **[B]** Lemma 2(1) criterion and Lemma 2(2) O3 witness: exact one-column differences, $c(F)=1$, minimum $k_S$-mer count, exhaustive two-block failure, explicit three-block certificate count 1, and the negative control that the three variant points alone do not certify $O3$.
* **[C]** Cost count: total and incremental placement counts for the contiguous $r$-block family ($r=2,3$) match the note's $\Theta(L^r)$ / $\Theta(L^{r-1})$ formula.
* **[L]** Relative links of this note resolve from `docs/research/`.

Not checked: $S\in C_506(1000)$ by compacted BEST count (imported from the two-block verifier/note), and any affine/runtime claim beyond the placement-count arithmetic.

## Ledger

**Question.** Give one precisely stated lemma/obstruction about three-block certificates for O3-type truths (where two blocks fail), for #506 M2.

**Result.** Lemma 1 (proved, MB specialization): an O3-type ($(2,\beta)$-spread near-copy) window has no 1- or 2-block certificate with blocks of length at most $\beta$; more generally $r+1$ spread near-copies defeat $r$ contiguous blocks. Lemma 2 (criterion proved; O3 numerical): a 3-block sub-pattern containing the three variant columns certifies an O3-type window iff no other window matches those three columns; for the concrete $O3$ witness this holds for an explicit 13-letter three-block pattern ($c(P_3)=1$), while every two-block full-family pattern fails exhaustively. Cost obstruction (proved counting): a three-block full family needs $\Theta(L^2)$ placements per window, so no affordable full-family three-block proposer is obtained here.

**Epistemic class.** [proved]: Definition, Lemma 1, Lemma 2(1), Corollary 1 obstruction clause, placement-count formula. [numerical]: O3 witness facts and $c(P_3)=1$ (finite exhaustive check). [imported, audited]: Lemma C2 / Proposition MB / O3 witness context from `two-block-certificates-506.md`. [judgement]: affordability interpretation.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length spectrum fibre, unknown $h>=L>=2$, common $L$, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, $0<\delta<=1/8$, worst-case $O(nL)$). The O3 witness uses $L=1000$, $h=7000$.

**Evidence.** `docs/research/three-block-o3-506.md`; `python3 -I docs/research/verify_506_three_block_o3.py` (OK); `python3 -I docs/research/verify_506_three_block_o3.py --mutate` (all blocks caught); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Not attempted: an affordable three-block row-inheritance/proposer (cost obstruction remains), a band-specific three-block family, or any claim that three blocks close O3-type truths in general.

**Recommended next packet.** A small exact affordability/cost lemma for an $r$-block inherited-row family (specialized to $r=3$) with an explicit $Full_3(H)$-style threshold, or a band-only three-block placement family for $O3/SHADOW$-type heads (end-anchored or data-chosen spans) with an $O(nL)$ accounting proof/obstruction.

**Branch/commit.** `research/506-s51-o3threeblock-20261225` / (see git log on this branch).
