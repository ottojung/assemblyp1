# Near-power proposers: a hierarchical read partition lists near cubes and higher near powers at the fine scale, in the band `L < h < 2L` (Theorem NP) and at `h = L` (Theorem NP0) (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-NP-1..R-NP-6, see [near-power-proposer-506-review.md](near-power-proposer-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `ce7488c9` (read-only clone, depth 80), audited against `1fe5ef4f` and repaired against `71f71469`. At `71f71469` it uses three merged notes: [list-completeness-map-506.md](list-completeness-map-506.md) (the map; audited, with its LC-K audit [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md)), [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md) (the bootstrap note; audited, PASS with repairs R-NB-1..R-NB-11, [near-repeat-bootstrap-506-review.md](near-repeat-bootstrap-506-review.md)) and [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (audited, PASS with repairs R-AC-1..R-AC-11). The facts imported from them (`tau_N`, `theta_N`, `TWIN` step (a), `H_NS`, `H_NS0`, LO-CP at `k <= 128`) are unchanged by their repairs; only the map's family count changed (`k = 35`, LC-K audit). It takes the bootstrap note's open item "near powers with `p >= 3` at the fine scale". It proves two new raw-complete `O(nL)` proposers, `NPOW` (Theorem NP, band) and `NPOW0` (Theorem NP0, `h = L`), one structure proposition (Proposition ST-P) and three exact obstruction statements (Propositions HOM-4, CAP and COP). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

A "near power" is a genome made of `p` copies of one stretch, laid end to end, where the copies differ from each other in only a few letters. A near square is the case `p = 2`; this note handles near cubes (`p = 3`) and beyond. Reads from the different copies look almost the same, so reads cannot be sorted by copy one at a time. The bootstrap note solved `p = 2` by pairing up letters across the columns where the two copies disagree. With three or more copies, pairs of columns no longer carry enough information: Proposition HOM-4 gives two different near 4th powers whose reads agree on every one-column and every two-column count (after the shift ambiguity is removed).

The new method sorts reads into a tree instead of pairing columns.

* **Coarse groups.** As in the bootstrap note, compare reads with each other and put reads within a cut-off into one group. When the genome is a near power with a clean gap in its stretch distances, each group holds the reads of the `p` copies of one stretch together.
* **A read tree.** Go along the read columns from left to right. In each group, count the letters seen in the current column. A letter counts as "present" if it is seen clearly more often than noise alone would produce. If only one letter is present, every copy has it there. If two or more are present, the copies disagree there: split the group into sub-groups, one per present letter, by the letter each read shows in that column. Then go on to the next column inside each sub-group. No single read is ever classified on its own; each decision uses the counts of a whole sub-group. A sub-group is defined by the letters at the few columns where it split, so a read needs at most `p - 1` of its letters to be right to be counted in the right place.
* **Result.** At the end every leaf of the tree is one copy, spelled exactly. Gluing all the recovered stretches by their overlaps spells the genome, which also puts the copies in the right cyclic order.

When the genome is exactly one read long, every read is a shifted noisy copy of the whole genome. Lining a read up against a first read leaves it shifted by an unknown whole number of copies. The method counts every read once in each of the `p` possible shifts. The counts are then the same whichever shift the line-up chose. Following one branch of the tree spells one shift of the genome, which is all that is needed.

What is proved:

* **Band (genome between one and two reads long).** `NPOW` is a raw-complete `O(nL)` proposer for every near `p`-th power with `p <= 16` whose stretch distances have the clean gap, with read constant `2.3 x 10^8`. It contains the bootstrap note's near-square class, so it can replace `TWIN`.
* **Genome one read long.** `NPOW0` is a raw-complete `O(nL)` proposer, with read constant `2.05 x 10^11`, for every genome whose shifts are far apart outside a small subgroup of at most `P0(L)` shifts. `P0(L)` grows from 2 at `L = 31` to 8 above `L = 2^27`. It contains the classes of the separated generator, of `TWIN0` and of the five bounded-rotation-ambiguity generators. So 7 existing branches can be retired for 1, although for the five bounded-rotation-ambiguity branches this trades a fully proved guarantee for one that is numerical above `L = 2000`. This note therefore retires only the separated generator and `TWIN0` at `h = L` (and `TWIN` in the band) and keeps the five; the fast family then has 40 branches.
* Explicit members outside every existing row: near cubes, near 4th powers and near 5th powers in the band, and a near 4th power at `h = L`.

What stays open:

* near powers with more than 16 copies in the band, or more than `P0(L)` at `h = L`, and near-constant genomes (the costs grow exponentially with the number of copies);
* near repeats whose "near" relation is not transitive, and near repeats without a clean gap (the gray continuum);
* at `h = L`, genomes with a near shift that generates a large group, such as two-run words.

## 0. Conventions

As in the map §0 and the bootstrap note §0.

* `L >= 2`; a truth `S` has length `h = |S| >= L`; `W_x` (`x in Z_h`) are its cyclic length-`L` windows; `d_s(x) = Hamming(W_x, W_{x+s})`; `D(S, s) = Hamming(S, rot_s S)`; `u >= 3` is the confidence exponent.
* Channel: `K(a|a) = 19/20`, `K(b|a) = 1/60`, `lambda = 14/15`, `p0 = 29/300`, `q1 = 871/900`, `sigma2 = 7859/90000`. Write `pi(w|x) = 19/20` if `w = x` and `1/60` otherwise.
* Raw completeness (B1)–(B4) is as in the map §0. `c_B >= 1/52500` is the `X5(2)` constant ([composition3-promise-506.md](composition3-promise-506.md) §X5).
* `tau_N(L)`, `theta_N = p0 L + (5/2) lambda^2 tau_N` and `TWIN` are those of the bootstrap note §3, verbatim. `tau_0(L)` is the threshold of [sepgen-506.md](sepgen-506.md) §1, and `T0 = p0 L + lambda^2 tau_0/2` its midpoint.
* `ln x < 0.6932 bitlen(x)` for every integer `x >= 1` [proved: `x < 2^{bitlen(x)}` and `ln 2 < 0.6932`].

**Near powers.** `S` is a *near `p`-th power* with period `s = h/p` if `p >= 2`, `p | h`, and `S` is not a `p`-th power. Its copies are `U_k = S[ks, (k+1)s)`. For residue `j in Z_s` the *column profile* is `v_j = (U_0[j], ..., U_{p-1}[j])`, read cyclically. `S[ks + j] = v_j[k]`.

## 1. How many reads there are (item (i))

**Lemma R0 (read budgets).** [proved, imported]

* (a) Band. If `L < h < 2L` and `n >= c N*(B, L, 2^-u)` for some `B >= h`, then `n >= c c_B h^4 u/L > c c_B L^3 u` (`X5(2)` with `X5(1)`). Each window gets `Bin(n, 1/h)` reads, with mean above `c c_B L^2 u`.
* (b) `h = L`. `10^-8 L(u + ln L) <= N*(L, L, 2^-u) <= 15000 L(u + ln L)` (`X5(3)`, as used in sepgen §4.3).

[proved] `NPOW` reads its first `g M <= (4/3) u m_P L` reads and needs `n >= g M H <= (8/3) u m_P L^2` (§4), which is at most `c_NP c_B L^3 u <= c_NP N*` with `m_P = O(ln L)`. `NPOW0` reads its first `m g <= 2048 (u + ln L)` reads and needs `n >= m g L <= 2048 L (u + ln L)` (§5), which is within a constant factor of the lower side of the `h = L` sandwich. So at `h = L` the branch is rate-optimal for its class.

[judgement] A per-truth lower bound from Lemma LC of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) adds nothing here. At `h = L` the nearest same-length rival of a near power (a defect moved to another copy) has `D_B` of order 1, so LC gives only `N* = Omega(u)`. In the band, same-length rivals are never near-twins at scale `|S|` (map, proof of LO-F(2)). So, as in the bootstrap note, the obstruction is never a shortage of reads.

## 2. Structure in the band (Proposition ST-P)

**Proposition ST-P (gap and transitivity give a near power).** [proved] Let `L < h < 2L`, `kappa >= 1`, `w >= 1`. Suppose no window pair of `S` has Hamming distance in `[kappa, kappa + w)`, and suppose the relation `x ~ y :<=> Hamming(W_x, W_y) < kappa` is transitive. Let `N = {s != 0 : min_x d_s(x) < kappa}`. Then:

1. every `s in N` has `max_x d_s(x) < kappa`;
2. `N ∪ {0} = s0 Z_h` for a divisor `s0` of `h`; the classes of `~` are the cosets `x + s0 Z_h`, all of size `p = h/s0`;
3. if `p >= 2` and the windows are pairwise distinct, `S` is a near `p`-th power with period `s0`, and `D(S, k s0) <= 2(kappa - 1)` for every `k`.

*Proof.* (1) is ST(1) of the bootstrap note: by Lemma C there, `d_s(·)` changes by at most 1 per step around `Z_h`, so it cannot cross the empty band. (2) Let `s, s' in N`. By (1), `x ~ x + s ~ x + s + s'` for every `x`, so transitivity gives `x ~ x + s + s'` or `s + s' = 0`. Hence `N ∪ {0}` is closed under addition, so it is a subgroup `s0 Z_h`, and `y ~ x` iff `y - x in N`. (3) The windows are distinct, so `S != rot_{s0} S`, and `S` is not a `p`-th power. Two windows `W_x`, `W_{x+L}` cover `Z_h` (`2L > h`), which gives `D(S, k s0) <= d_{k s0}(x) + d_{k s0}(x + L) <= 2(kappa - 1)`. ∎

This needs only a gap of width `w >= 1`. Transitivity replaces the width condition `w >= kappa` of ST(2), so the repair R-NB-2 of the audit does not apply here. Without transitivity the conclusion fails: the audit's word `AAACCAACCC` (`L = 9`, `kappa = 5`, gap `[5, 7)`) has `N = {1, 4, 5, 6, 9}`, which is not a subgroup (verifier [D]). The verifier checks (1)–(2) by brute force on every binary word with `h <= 10` and every ternary word with `h <= 7`, every `L` in the band and every `kappa` with an empty band of width 1 at `kappa` (block [D]).

**Home class of `NPOW`.** For `P >= 1`, `H_NP(L, P)` is the set of circular words `S` with `L < |S| < 2L` and:

* (L) `L >= 456`;
* (W1) the cyclic `(L-1)`-windows of `S` are pairwise distinct;
* (G) no window pair has Hamming distance in `[2 tau_N(L), 3 tau_N(L))`;
* (T) the relation `Hamming(W_x, W_y) < 2 tau_N(L)` is transitive;
* (P) each window has at most `P - 1` other windows at distance below `2 tau_N(L)`.

The branch uses `P = 16`. By Proposition ST-P with `kappa = 2 tau_N`, `w = tau_N`, `H_NP(L, P)` is exactly the set of words with `L >= 456` and (W1) whose windows split into cosets of a subgroup of order `p <= P`, with every within-coset distance below `2 tau_N` and every cross-coset distance at least `3 tau_N` [proved]. For `p = 1` this is `{dmin >= 3 tau_N}`. For `p >= 2` it is a near `p`-th power with `D(S, k s) < 4 tau_N` for every `k`: the copies differ at the fine scale.

**Containment of `TWIN`'s class.** [proved] `H_NS(L) ⊆ H_NP(L, 2) ⊆ H_NP(L, 16)`. (L) costs nothing here, because `H_NS(L)` is empty for `L < 456` (bootstrap note: every word with `h > L` has a non-twin pair at distance at most `L < 3 tau_N`). Condition (P) of the bootstrap note (at most one partner) makes `~` transitive, since `x ~ y ~ z` with `x != z` would give `y` two partners. (W1) for twin pairs is the bootstrap note's membership argument (`L - 1 >= h/2`, so every `(L-1)`-arc meets a defect), and for other pairs it follows from distance `>= 3 tau_N >= 2`.

**(W1) is needed for `p >= 3`.** [proved, verifier [E]] For a near cube the `(L-1)`-arc can miss every defect of a pair of copies. The word `ACCAGT ACCAGT ACGAGT` (`h = 18`) at `L = 12` has pairwise distinct `L`-windows but not distinct `11`-windows. So (W1) is a separate condition, not a consequence of distinct windows.

**Membership.** [proved] (W1) makes the de Bruijn graph on `(L-1)`-windows one simple cycle of length `h`, so the own-length `L`-spectrum fibre is a singleton, and two equal rotations would give equal `(L-1)`-windows, so `S` is primitive (map Theorem WS, membership step). So `H_NP(L, P) ⊆ C_506(L)`. Verifier [E] checks "(W1) gives a singleton fibre" by enumerating the full fibre of binary words with `h <= 12`.

**Range of `L`.** (L) makes `H_NP(L, P)` empty for `L < 456`. Lengths below 400 are covered by `SHORT`. For `16 <= L < 456`, (W1), (G), (T) and (P) leave nothing anyway [proved]: `h > 16 >= p` gives at least two cosets, so some cross-coset pair exists, and its distance is at most `L`. So (G) with a cross-coset distance `>= 3 tau_N` needs `3 tau_N <= L`, which first holds at `L = 456` (bootstrap note; verifier [B]). (L) removes only the one-class words at `L <= 15` (`h <= 16`, `tau_N > L`), which the other four conditions admit and for which `c_NP` is not derived.

## 3. The hierarchical read partition

### 3.1 The deterministic lemma

Let `{h_k : k in K0}` be distinct words of length `L` (the *haplotypes*). A *query* is a triple `(sigma, c, b)`, where `sigma = ((c_1, a_1), ..., (c_r, a_r))` is a *signature*, `c` a column and `b` a letter. Its true answer is "present" if some `h_k` has `h_k[c_i] = a_i` for all `i` and `h_k[c] = b`.

**Procedure `PARTITION`.** Start with one part, with empty signature. For `c = 0, ..., L - 1`, and for each current part with signature `sigma`, ask `(sigma, c, b)` for the four letters `b`. If no letter is present, stop with ⊥. If one letter `b` is present, the part's word gets `b` at `c`. If several are present, replace the part by one part per present letter `b`, with signature `sigma + ((c, b))` and word letter `b` at `c`. Stop with ⊥ if more than `P` parts exist. Output the parts' words.

**Procedure `PATH`** is the same with one part only. When several letters are present, it keeps the smallest one, `b*`, and extends the signature by `(c, b*)`. When one is present, the signature is unchanged. Stop with ⊥ if the signature reaches length `|K0|`.

**Lemma HP.** [proved] Suppose every query that the procedure asks is answered truly. Then:

* (a) `PARTITION` outputs exactly the set `{h_k}`, with `|K0|` parts, and every signature has length at most `|K0| - 1`;
* (b) `PATH` outputs one of the `h_k`, with signature length at most `|K0| - 1`.

*Proof.* (a) Invariant after column `c`: the sets `K(B) = {k : h_k matches sig(B)}` of the current parts partition `K0`, are nonempty, and every `h_k` with `k in K(B)` agrees with the word of `B` on columns `0..c`. A true answer at `(sig(B), c, b)` is "present" iff some `k in K(B)` has `h_k[c] = b`. One present letter keeps the invariant. Several present letters split `K(B)` by the letter at `c`, and each new set is nonempty. At the end all `h_k` in one `K(B)` agree everywhere, so `|K(B)| = 1`, because the `h_k` are distinct. Each split increases the number of parts, so a part's signature has at most `|K0| - 1` entries, and no more than `|K0|` parts ever exist. (b) The same invariant for the single part. Each extension of the signature strictly shrinks `K`, so it has at most `|K0| - 1` entries. ∎

Verifier [F] checks both on random haplotype sets with an exact oracle.

### 3.2 The statistics

A read `y` is a noisy copy of one haplotype. For a query `(sigma, c, b)` the read *matches* if `y[c_i] = a_i` for all `i` and `y[c] = b`. Given the haplotype, the columns are independent, so

```
Pr[y matches | h_k] = pi(b | h_k[c]) * prod_i pi(a_i | h_k[c_i]).
```

**Lemma S (expectation bounds).** [proved; verifier [A], exact enumeration] Let `r = |sigma|`.

* (a) *Mixture with counts.* Let `N_k` reads come from `h_k`, `N = sum_k N_k`, and `Gamma` the number of matching reads. If the answer is "present" through `k0`, then `E Gamma >= N_{k0} (19/20)^{r+1}`. If it is "absent", then `E Gamma <= N (19/20)^r/60`: every `h_k` mismatches at least one of the `r + 1` constraints, which costs a factor `1/60`, and the others cost at most `19/20` each.
* (b) *Symmetrised.* Let `G'` be a subgroup of `Z_L` of order `d`, let `R` be primitive, and let the haplotypes be `rot_g R` (`g in G'`). For a read `z` that is a noisy copy of `R`, let `V(z) = #{g in G' : rot_g z matches}`. If "present", then `E V >= (19/20)^{r+1}`; if "absent", then `E V <= d (19/20)^r/60`.
* (c) *Frame invariance.* For `f in G'`, the multiset `{rot_g rot_f z : g in G'}` equals `{rot_g z : g in G'}`. So `V`, and every count that `PATH` makes over the pairs `(z, g)`, is the same for `z` and `rot_f z`.

## 4. Theorem NP (the band)

**Parameters**, computed from `L` and `u` alone in exact integers:

* `H = 2L`, `P = 16`;
* `tau_N(L)` and `theta_N` as in `TWIN` (with `TWIN`'s own `m_N = 51 bitlen(4608 L^2)`, `M_N = H m_N`, `ell_N`, `Delta_N`);
* `g_P = (19/20)^{P-1} (171 - 5P)/(600 P)` and `e_P = (3/2) g_P^2`. At `P = 16`, `g_P = 0.0043916`, `e_P = 2.8929 x 10^-5` [numerical, exact rational in verifier [A]];
* `m_P = 23962 bitlen(3072 L^2)`, where `23962 = ceil(0.6932/e_P)` [proved, verifier [A]];
* `M = H m_P` and `g = ceil(u/2)`.

Values [numerical, verifier [B]]: `m_P = 718860` at `L = 456`, `766784` at `L = 1000`, `1246024` at `L = 10^6`.

**Algorithm `NPOW`** (inputs `n`, `L`, `u`, reads; no `B`, no `h`).

0. *Guard.* If `u < 3` or `n < g M H` (saturating products), output `A^L`.
1. *Blocks.* For `j = 1..g`, block `j` is the reads `(j-1)M + 1 .. jM`. On each block:
   * (a) *Coarse leader pass*, exactly as `TWIN` step (a): a read joins the least seed of minimal distance among the seeds with `900 Hamming <= 87 L + 1960 tau_N`; otherwise it becomes a seed; at most `H` seeds, else ⊥.
   * (b) *Hierarchical partition.* In each cluster with `N` reads run `PARTITION` with `P = 16`. A part of depth `r` (signature length) holds the list of the cluster's reads that match its signature. The query `(sigma, c, b)` is answered "present" iff `600 P 20^r n_b > N 19^r (171 + 5P)`, where `n_b` is the number of reads in the part's list with letter `b` at `c`. That is `n_b > theta_r := N (19/20)^r (57/(100 P) + 1/60)/2`. A split replaces the list by its sub-lists by letter at `c`; reads with a letter that is not present are dropped.
   * (c) *Assembly*, exactly as `TWIN` step (d), on the words of all clusters: if there are `r <= L` words or two coincide, ⊥; otherwise each word needs a unique successor by its `(L-1)`-overlap, the successor map must be one cycle, and the block word is the first letters along the cycle, in canonical rotation.
2. *Vote.* The Boyer–Moore majority of the `g` block words, if it occurs more than `g/2` times and is not ⊥; otherwise `A^L`.

**Theorem NP.** [proved] `NPOW` satisfies (B1) and (B3): it runs in worst-case `O(nL)` word-RAM work on every input. For every `L >= 2`, every `S in H_NP(L, 16)`, every integer `u >= 3` and every `n >= g M H`, it outputs a rotation of `S` with probability at least `1 - 2^-u`. It is raw-complete on `H_NP(L, 16)` with `c_NP = 2.3 x 10^8`.

*Proof.* `H_NP(L, 16) ⊆ C_506(L)` by §2. By (L), `L >= 456`. Fix a block and condition on the start positions of its `M` reads. Let `s0` be the coset period of §2, so the classes of windows are `x + s0 Z_h`, of size `p <= 16`.

* (E1) *The leader pass makes the classes.* For a read `R` and the first read `R'` of some class that precedes `R` in the block, call the pair *right* if `Hamming(R, R') <= theta_N` exactly when the two reads belong to the same class. These pairs are fixed by the starts, and there are at most `M h < M H` of them. By `TWIN`'s Bernstein bound (same class: window distance `< 2 tau_N`; different classes: `>= 3 tau_N`; margin `lambda^2 tau_N/2 >= Delta_N`), each pair is wrong with probability at most `e^{-ell_N} <= 1/(192 M_N^2)`. The total is at most `M H/(192 M_N^2) = m_P/(192 m_N^2) <= 1/384`, because `2 m_P <= m_N^2` for every `L >= 8` [proved: `23962 bitlen(3072 L^2) <= 1300.5 bitlen(4608 L^2)^2` once `bitlen(4608 L^2) >= 19`; verifier [B]]. If all these pairs are right, then by induction over the reads the seeds are exactly the first reads of the classes, every later read joins its own class's seed and no other, and the cap `H > h` is never reached. So each cluster is exactly the block's reads from one class. (Only these pairs are needed. `TWIN` took a union over all pairs, which is why its `tau_N` can be reused here although `M` is larger.)
* (E2) *Every window gets between `3mu/4` and `5mu/4` reads*, where `mu = M/h > m_P`. Multiplicative Chernoff gives tails `e^{-mu/32}` and `e^{-mu/48}`. The union over `h < 2L` windows is at most `4L e^{-m_P/48} <= 1/384` [proved, verifier [B]]. On (E2), a class cluster has `N <= p (5 mu/4)` reads, so every window of the class has `N_k >= 3 mu/4 >= 3N/(5p) >= 3N/(5P)` reads, and `N >= 3 m_P/4`.
* (E3) *Every query on the correct path is answered truly.* Run `PARTITION` with the haplotypes `W_{x + k s0}`, `k in Z_p`, of the class. Lemma HP's correct path is fixed by the starts. On it there are at most `4 p L` queries per class, so at most `4 L h < 8 L^2` per block. For a query of depth `r <= p - 1 <= P - 1`, `n_b` is a sum of `N` independent indicators given the starts. By Lemma S(a) and (E2):
  * present: `E n_b >= (3N/(5P))(19/20)^{r+1} = N (19/20)^r 57/(100 P)`;
  * absent: `E n_b <= N (19/20)^r/60`.

  The threshold `theta_r` is the midpoint, and the half-gap is `gamma_r = N (19/20)^r (171 - 5P)/(600 P) >= N g_P`; it is positive exactly when `P <= 34`. By Hoeffding, a wrong answer has probability at most `exp(-2 gamma_r^2/N) <= exp(-2 N g_P^2) <= exp(-e_P m_P)`, using `N >= 3 m_P/4`. Since `e_P m_P >= 0.6932 bitlen(3072 L^2) > ln(3072 L^2)`, the union over `8 L^2` queries is at most `1/384`.

On (E1)–(E3), Lemma HP(a) shows that each cluster outputs exactly the `p` windows of its class: the windows are distinct by (W1), and at most `p <= P` parts ever exist, so the cap is not hit. All clusters together give the `h > L` distinct windows. By (W1) each has the unique successor `W_{x+1}`, the successor map is one `h`-cycle, and the block outputs `canon(S)`. The block fails with probability at most `3/384 = 1/128`.

**Conditioning.** The statistics are computed on the clusters, which depend on the noise. On (E1) the clusters equal the class read sets, which depend on the starts only. So `Pr[block fails] <= Pr[not E2] + Pr[not E1] + E[Pr[not E3 for the class read sets | starts] 1_{E2}]`, with no further conditioning.

**Amplification.** The blocks are independent. The vote fails only if at least `g/2` blocks fail, with probability at most `2^g (1/128)^{g/2} <= 2^{-u}`. Verifier [B] checks the exact binomial tail in rationals for `3 <= u <= 160`.

**Work (item (iii)).** All counts are in word-RAM operations on words of `O(log(nL + 2))` bits.

* Leader pass: at most `g M H L` letter comparisons, which is at most `nL` under the guard.
* Partition: in a cluster the part lists are disjoint, so each column costs at most `2N` operations (count, then split). That is `2 N L` per cluster and at most `2 g M L` in all. A threshold test compares `600 P 20^r n_b` with `N 19^r (171 + 5P)`, with `r <= 15`; both sides have `O(1)` words.
* Assembly: at most `P H = 32 L` words, compared pairwise in `O((PH)^2 L) = O(1024 L^3)` per block, which is at most `O(g M H L)` because `m_P >= 256`.
* Parameters: `O(log(nL))` exact operations (`Delta_N` by search as in `WSEP`). The output has length at most `32 L`.

The bound holds on every input, because the guard and the caps on seeds, parts and words are unconditional.

**Read budget.** Under the promise at any `B >= h > L`, Lemma R0(a) gives `n >= c c_B L^3 u`. The guard `n >= g M H = ceil(u/2) 4 L^2 m_P` follows when `c >= (8/3) m_P/(c_B L)`, using `ceil(u/2) <= 2u/3` for `u >= 3`. With `c_B = 1/52500` the right-hand side is largest at `L = 456`, where it is `2.207 x 10^8` [proved: exact rationals for `456 <= L <= 2 x 10^5`, verifier [B]; beyond, `m_P <= 23962(2 log2 L + 12.6)` and `(2 log2 L + 12.6)/L` decreases]. It is `1.07 x 10^8` at `L = 1000`. ∎

## 5. Theorem NP0 (`h = L`)

**Parameters**, computed from `L` and `u` alone:

* `b = ceil(log2 L)`, `K(L) = min(512, floor(isqrt(10^6 L)/(32 b)))`, `m = K(L) b`, `g = ceil(4u/b)`;
* `gamma_d = (19/20)^{d-1}(57 - d)/120` and `e_d = 2 gamma_d^2/d^2`, for `d = 1, ..., 8` (exact rationals);
* `P0(L)` = the largest `d <= 8` with `2 m e_d >= 0.6932 bitlen(16384 d^2 L^3)`;
* `tau_0(L)` (sepgen) and the integer test `900 Sc <= 87 L + 392 tau_0`, that is `Sc <= T0`.

[numerical, verifier [C]] Values of `e_d`: `0.4356, 0.09479, 0.03665, 0.01792, 0.009966, 0.006008, 0.003829, 0.002541` for `d = 1..8`. Values of `K(L)`, `m`: `34, 170` at `L = 31`; `99, 990` at `L = 1020`; `512, 8704` at `L = 10^5`.

[proved, verifier [C]: exhaustive for `31 <= L <= 3 x 10^5`; analytic beyond, where `K(L) = 512` and `bitlen(16384 d^2 L^3) <= 3b + 21`, so the condition holds for `d = 7` once `1024 b e_7 >= 0.6932(3b + 21)`, that is `b >= 8`, and for `d = 8` once `b >= 28`] `P0(L) >= d` for every `L >= L_d`, with

| `d` | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `L_d` | 31 | 145 | 886 | 3775 | 12746 | 36668 | `<= 2^27 + 1` |

**Home class.** For `L >= 31`, `H_NP0(L)` is the set of primitive words `S` of length `L` for which some subgroup `G` of `Z_L` of order at most `P0(L)` has `D(S, g) >= tau_0(L)` for every `g notin G`. There is no condition on `D(S, g)` for `g in G`: the copies `U_k` of the near power may differ in any number of letters, down to one. `H_NP0(L) ⊆ C_506(L)` [proved: at `h = L` the fibre condition is automatic and `S` is primitive]. The smallest such `G` is the subgroup generated by the near shifts `{g != 0 : D(S, g) < tau_0}` [proved: the intersection of two such subgroups is again one].

**Algorithm `NPOW0`** (inputs `n`, `L`, `u`, reads).

0. *Guard.* If `L < 31`, `u < 3` or `m g L > n`, output `A^L`.
1. *Groups.* Split the first `m g` reads into `g` groups of `m`. In each group:
   * (a) *Alignment* (sepgen §4.2). The first read `y_1` is the anchor. For every other read `y_i`, compute `Sc_i(r) = Hamming(rot_r y_i, y_1)` for all `r`, let `r_i` be the least minimiser, and put `z_i = rot_{r_i} y_i`. Put `z_1 = y_1`.
   * (b) *Near offsets.* `A_i = {g : 900 Sc_i(r_i + g) <= 87 L + 392 tau_0}`. If some `|A_i| > P0(L)`, output ⊥. Let `G'` be the subgroup generated by all the `A_i` (`gcd` of `L` and their elements) and `d = |G'|`. If `d > P0(L)`, output ⊥.
   * (c) *Symmetrised path.* Run `PATH` on the `m d` pairs `(i, g)`, `g in G'`, where the pair `(i, g)` reads `rot_g z_i`. A query of depth `r` is "present" iff `120 20^r n_b > m 19^r (57 + d)`, that is `n_b > m (19/20)^r (19/20 + d/60)/2`, where `n_b` counts the pairs in the current list with letter `b` at the column. On a split, keep the pairs with letter `b*`. Stop with ⊥ if the depth reaches `d`. Output the canonical rotation of the path word.
2. *Vote*, as in sepgen: the majority of the `g` group words if it occurs more than `g/2` times and is not ⊥; otherwise `A^L`.

**Theorem NP0.** [proved, composed with the audited per-comparison bound of [sepgen-506.md](sepgen-506.md) §4.3, which is numerical beyond `L = 2000` (its review R-SEPG-4)] `NPOW0` satisfies (B1) and (B3), in worst-case `O(g m L^2) <= O(nL)` work. For every `L >= 31`, every `S in H_NP0(L)`, every integer `u >= 3` and every `n >= m g L`, it outputs a rotation of `S` with probability at least `1 - 2^-u`. It is raw-complete on `H_NP0(L)` with `c_NP0 = 2.05 x 10^11`.

*Proof.* Fix `S`, a subgroup `G` as in the class definition, and a group of reads. Let `R = rot_a S` be the source of the anchor.

* **Alignment event.** For read `i >= 2` let `r_i*` be the true offset, for which `z_i^0 := rot_{r_i*} y_i` is a noisy copy of `R`. Let `Bad_i` be the event that `Sc_i(r_i*) >= T0`, or that `Sc_i(r_i* + g) <= T0` for some `g` with `D(S, g) >= tau_0`. Sepgen's per-comparison bound, at `D = tau_0` and monotone in `D` by coupling `p0 <= q1`, gives `Pr[Bad_i] <= 1/(1000 L)` for `L >= 31`. Off `Bad_i`:
  * `Sc_i(r_i) <= Sc_i(r_i*) < T0`, so the frame `f_i := r_i - r_i*` has `D(S, f_i) < tau_0`, so `f_i in G`;
  * if `g in A_i`, then `r_i + g - r_i* = f_i + g` is not a far shift, so `f_i + g in G` and `g in G`;
  * `-f_i in A_i`, because `Sc_i(r_i - f_i) = Sc_i(r_i*) < T0`.

  So on the event `E_al` that no `Bad_i` occurs, every `A_i ⊆ G` (so `|A_i| <= P0`), `G' ⊆ G` (so `d <= P0`), and every frame `f_i` lies in `G'`. The anchor has frame 0. `Pr[not E_al] <= (m - 1)/(1000 L) <= 1/(32 sqrt L)`, because `(32 K b)^2 <= 10^6 L` by the choice of `K`.
* **Frame invariance.** On `E_al`, `z_i = rot_{f_i} z_i^0` with `f_i in G'`. By Lemma S(c), every count of step (c) equals the count computed from the true-frame reads `z_i^0`. Given the anchor's start, these are iid noisy copies of `R`. So `Pr[group fails] <= Pr[not E_al] + Pr[step (c) fails on the true-frame reads for the realised G']`. Two remarks:
  * `G'` depends on the reads, but on `E_al` it is one of the subgroups of `G`. There are at most `tau(|G|) <= P0` of them, and the second term is bounded by the sum over them.
  * The haplotypes `rot_g R`, `g in G'`, are distinct because `S` is primitive.
* **Statistics.** For a fixed subgroup `H <= G` of order `d`, Lemma HP(b)'s correct path has at most `4L` queries, each of depth `r <= d - 1`. `n_b` is a sum of `m` independent per-read counts in `[0, d]`. By Lemma S(b), "present" gives `E n_b >= m (19/20)^{r+1}` and "absent" gives `E n_b <= m d (19/20)^r/60`. The threshold is the midpoint, with half-gap `m (19/20)^r (57 - d)/120 >= m gamma_d`. Hoeffding gives a wrong answer with probability at most `exp(-2 m gamma_d^2/d^2) = exp(-m e_d)`. Since `e_d` decreases in `d` (verifier [A]) and `d <= P0`, the sum over the subgroups of `G` is at most `P0 * 4L * exp(-m e_{P0}) <= 4L P0/(128 P0 L^{3/2}) = 1/(32 sqrt L)`. This uses the definition of `P0`: `m e_{P0} >= (0.6932/2) bitlen(16384 P0^2 L^3) >= ln(128 P0 L^{3/2})`.
* **Group output.** On both events, Lemma HP(b) gives `rot_g R` for some `g in G'`, which canonicalises to `canon(S)`. So `p_group <= 1/(16 sqrt L)`, the bound of sepgen §4.3.
* **Amplification**, as in sepgen: with `g = ceil(4u/b)` groups and `L > 2^{b-1}`, `2^g p_group^{g/2} <= 2^{-u}` (verifier [C], `b <= 60`, `u <= 200`, and symbolically as in sepgen).
* **Read budget.** `m g <= K b (4u/b + 1) <= 512(4u + b) <= 2048(u + ln L)`, because `b <= 1 + 1.4427 ln L <= 4 ln L` for `L >= 2` (verifier [C] checks the exact inequality on a grid). By `X5(3)` and monotonicity in `B`, `n >= 2.05 x 10^11 N*(B, L, 2^-u) >= 2050 L(u + ln L) >= m g L`.
* **Work (item (iii)).**
  * Alignment: `(m - 1) L^2` letter comparisons per group, as in sepgen.
  * `A_i`: `L` comparisons per read, plus at most `m P0` gcds on `O(log L)`-bit integers.
  * Path: at most `2 m d L <= 16 m L` operations (count and filter per column); the threshold test has `r <= 7` and `O(1)`-word sides.
  * Canonical rotation: `O(L^2)` naively; the vote: `O(g L)`.

  The total is `O(g m L^2) <= O(nL)` under the guard, on every input, because of the caps on `|A_i|`, `d` and the depth. ∎

**Containments.** [proved]

* *Sepgen.* `{D(S) >= tau_0}` is `H_NP0` with `G = {0}`, for every `L >= 31`. Below `31` sepgen's class is empty (sepgen §4.3).
* *`TWIN0`.* `H_NS0(L)` (even `L >= 32`, `S` primitive, `D(S, s) >= tau_0` for `s notin {0, L/2}`) is `H_NP0` with `G = {0, L/2}`, since `P0(L) >= 2` for every `L >= 31`.
* *Bounded rotation ambiguity.* The primitive words of the class of [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1 for `2 <= Q <= 6` (its class (A) intersected with `C_506(L)`) (`D(S, s) >= 5 a_Q` off a subgroup of order at most `Q`) is empty below `L = 22666` (map §2.1 notes). Above that, `P0(L) >= 6`, and `5 a_Q >= 5 sqrt(34 L log2 L) = 35.0 sqrt(L ln L) >= 2 sqrt(L ln L) >= tau_0(L)`. Here `A_Q >= 34` for `Q >= 2`, and the last step uses `ln(4L + 4) <= 1.14 ln L` at `L >= 22666`, as in the audit's R-NB-5 chain (verifier [C]: with exact ceilings on every `L` in `[22666, 3 x 10^5]`, and on a grid). So its primitive part, which is all the family needs, lies in `H_NP0(L)`.

[proved containment; the guarantee on the contained classes is that of Theorem NP0, which for `L > 2000` rests on sepgen's per-comparison bound, numerical there (sepgen review R-SEPG-4). Every BRA class is empty below `L = 22666`, so replacing the five analytic BRA generators by `NPOW0` moves their truths from a proved to a numerical guarantee. Sepgen and `TWIN0` already rest on the same bound.]

So `NPOW0` can replace seven branches of the map's family: sepgen, `TWIN0`, and the five bounded-rotation-ambiguity generators. Only the first two are retired (§10 item 1): for them nothing changes in status, while the five BRA generators keep their analytic guarantee and stay in the family. Its constant `2.05 x 10^11` is about twice sepgen's `10^11`, and below every bounded-rotation-ambiguity constant (`7.13 x 10^13` at `Q = 2`, larger for larger `Q`). The family constant `C` is set by `SHORT`'s `2^4140`, so it does not change.

## 6. How the reads determine the copies and their cyclic order (item (ii))

[proved, by Theorems NP and NP0; the description is a reading of the proofs]

* **Band.** A read covers `L > h/2 >= 3s/2` letters (`p >= 3`), so it sees at least one full copy and every column profile at one or two consecutive copies. The coarse leader pass cannot separate the `p` copies of a stretch, and it does not try: a cluster is the class `{W_x, W_{x+s}, ..., W_{x+(p-1)s}}`. Inside the cluster, the column where the copies first disagree shows two or more letters at clearly more than noise frequency. Splitting the reads by their letter there gives sub-lists, each enriched for a subset of the copies; a read with noise at that column goes into the wrong sub-list. Lemma S(a) prices this exactly: wrong placements cost a factor `1/60` per signature column, which is why the threshold depends on the depth `r`. So which copy each defect column belongs to is decided by counts inside a sub-list, never by a single read. The **cyclic order** of the copies, which is lost inside a cluster, is recovered by the assembly: `W_{x+(k+1)s}` is the unique word whose `(L-1)`-prefix is the `(L-1)`-suffix of `W_{x+(k+1)s-1}`, and the chain of all `h` windows is the cycle of `S`.
* **`h = L`.** Every read covers every column profile at all `p` copies. Alignment fixes each read up to a frame in `G'`, so the frame is the copy at which the read "starts". Counting every read in all `d` frames makes the statistics frame-blind (Lemma S(c)). Following one branch of the tree then fixes one frame: the first split column, with letter `b*`, picks out the copies that have `b*` there, the next split narrows them further, and after at most `d - 1` splits one copy is left. Every later column is read in that copy's frame, so the defects come out in their true cyclic order. The output is `rot_g R` for one `g`, and the canonical rotation removes the remaining choice.

## 7. Class definitions, non-emptiness and explicit members (item (v))

Both classes are properties of `S` alone: `H_NP(L, 16)` of `S` and `L`, as every class of the map, and `H_NP0(L)` of `S` with `L = |S|`.

**Band members outside every merged row.** [numerical, verifier [G]] Take `L = 1000` (`tau_N = 214`, so `2 tau_N = 428` and `3 tau_N = 642`). `S` is `near_power(s, p, defs, 506)` of the verifier: `U` is uniform over `ACGT` from CPython's `random.Random(506)`, copy `k` is `U` with the listed residues changed to a uniform other letter, and the copies are concatenated.

| `h` | `p` | `s` | defects (copy, residue) | within-class distances | cross-class minimum |
| --- | --- | --- | --- | --- | --- |
| 1500 | 3 | 500 | (1,37) (1,250) (2,120) (2,401) (0,300) | `[6, 8]` | 700 |
| 1600 | 4 | 400 | (1,37) (2,150) (3,260) (0,333) (2,70) | `[5, 7]` | 679 |
| 1500 | 5 | 300 | (1,37) (2,150) (3,260) (4,111) (0,201) (4,20) | `[6, 10]` | 665 |

All three have (W1), the empty band `[428, 642)`, coset classes of size `p`, and so lie in `H_NP(1000, 16)` [numerical: exact computation over all window pairs of these three words]. Given those distances, they lie outside every merged band row and outside `TWIN` [proved]:

* `dmin <= 10 < tau_W(1000) = 200` puts them outside `H_WS`, `W_R1`, `W_band` and `H_gamma3`;
* `3h >= 4L` puts them outside the marker band;
* `5h >= 6L` puts them outside `R1`, so outside the separated and bounded-ambiguity length certificates;
* they use three or four letters, so they are not `a^{h-1} c` (outside `D1`);
* every window has `p - 1 >= 2` near partners, so they are outside `H_NS` (bootstrap note).

[judgement] They are not almost constant, so they are outside the `MR_j` classes of [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (audited, merged).

**An `h = L` member outside every merged row.** [proved for this word; verifier [G]] Let `U` be the binary `m`-sequence of period 255 from `x^8 + x^4 + x^3 + x^2 + 1` (initial state `1, 0, ..., 0`), over `{A, C}`. Then `D(U, t) = 128` for every `t != 0`. Let `S = U_0 U_1 U_2 U_3`, `L = 1020`, with `U_0 = U` and:

* `U_1` = `U` with `G` at residue 40;
* `U_2` = `U` with `G` at residue 100;
* `U_3` = `U` with `T` at residue 170 and `G` at residue 210.

The facts that place it:

* For `g notin 255 Z`, `D(S, g) >= 4 * 128 - 2 * 4 = 504` (actual minimum 513), which is at least `tau_0(1020) = 148`.
* `D(S, 255 k) = 8` for `k = 1, 2, 3`, and `S` is primitive.
* `P0(1020) = 4`.

So `S in H_NP0(1020)` with `|G| = 4`. It lies outside every merged `h = L` row:

* sepgen and `TWIN0`: `D(S, 255) < tau_0` and `255 notin {0, 510}`;
* the bounded-rotation-ambiguity classes: empty below `22666`;
* `A_dag` of [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md): its unique 9-mers are exactly those covering a defect, and each has three partner windows at distance 1 in the other copies. So `W(a) >= 3/60` plus a positive remainder, `> 1/20`, checked for every unique 9-mer;
* `R1`, `R1mult`, `H_V` and `H_R1` of [x10-decoder-506.md](x10-decoder-506.md): some 8-mer vertex has non-loop out-multiplicity at least 2;
* `{k* <= 15}` of [x10-decoder-half-506.md](x10-decoder-half-506.md): its 15-windows are not distinct;
* `E_16` of [x10-t16-506.md](x10-t16-506.md) and 9-mer rigidity of [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md): the word `U_0 U_2 U_1 U_3` has the same 16-mer and 9-mer spectra and is not a rotation of `S`;
* folding of [near-periodic-literal-506.md](near-periodic-literal-506.md): `D(S, q) > 2` for every `q <= 12`;
* `NP1-home`: it needs `L >= 2000`;
* `H_ACAG^bal`: `S` is not a four-block word;
* `ONEDEF0` of [almost-constant-proposer-506.md](almost-constant-proposer-506.md): `S` uses four letters, so it is not `a^{L-1} c`;
* `SUPERLIN`: not in the fast family.

**Near cubes at `h = L`.** [numerical for one word, verifier [G]; judgement in general] With `p = 3` a unique 9-mer covering a private defect has only two partner windows at distance 1, so `W(a)` is about `2/60 < 1/20`. The word `U U_1' U_2'` (`L = 765`, `G` at residues 40 and 100 of copies 1 and 2) has such a 9-mer, so it lies in `A_dag` and is already listed by `ANCHOR`. So for `p = 3` at `h = L` the new coverage of `NPOW0` is mainly at `L > 4^9`, where `A_dag` is empty, together with the shifts outside `G` in `[tau_0, 5 a_3)` that the bounded-rotation-ambiguity row misses. No explicit `p = 3` member at `L > 4^9` is verified here, because the verifier cannot check all shifts of a word that long.

## 8. Obstructions (item (vi))

### 8.1 Pairs of columns do not suffice for `p = 4` (Proposition HOM-4)

**Proposition HOM-4.** [proved, exact; verifier [I]] Let `U` be the `m`-sequence above, `s = 255`, `L = 1020`, `G = 255 Z_1020`, and at each of the three residues `j1 = 50`, `j2 = 120`, `j3 = 190` let `x = U[j]` and `y = G`. `S1` has the column profiles `v_{j1} = (x, x, y, y)`, `v_{j2} = (x, y, y, x)`, `v_{j3} = (x, y, x, y)`, and copies equal to `U` elsewhere. `S2` is the same with `v_{j3} = (y, x, y, x)`. Then:

* both lie in `H_NP0(1020)` with `|G| = 4`;
* they are not rotations of each other;
* for every column `c` the multisets `{S1[c + g] : g in G}` and `{S2[c + g] : g in G}` agree;
* for every pair of columns `c < c'` the multisets `{(S1[c + g], S1[c' + g]) : g in G}` and `{(S2[c + g], S2[c' + g]) : g in G}` agree. This is checked for all `519690` pairs.
* The `G`-symmetrised 3-column count at `(j1, j2, j3)` separates them, and so does the joint profile of the residue pair `(j1, j3)` up to simultaneous rotation.

*Proof.* The pair identity is checked by enumerating every column pair (verifier [I]); the other items are direct computations there. The reason it holds: the rows `k = 0..3` of the three profiles (with `x -> 0`, `y -> 1`) form the even-weight code `{000, 011, 110, 101}` in `S1` and the odd-weight code `{001, 010, 111, 100}` in `S2`. Both codes have uniform pair marginals, and they still do after any rotation of the third profile against the first two. The other residues have constant profiles, and `v_{j3}` and its replacement are rotations of each other, so pairs inside one residue agree too. ∎

So, by Lemma S(b), every proposer that uses the aligned reads only through `G`-symmetrised one- and two-column counts sees the same expectations for `S1` and `S2` [proved]. The pairwise link of `TWIN`/`TWIN0`, extended to four copies, is such a proposer, so it cannot list both [proved, at the level of expectations]. [judgement] That no method using only the empirical one- and two-column counts can list both at confidence `1 - 2^-u` is plausible but not proved; their joint fluctuations depend on 3-column marginals (the caution of the audit's R-NB-3). `PATH` uses patterns of up to `d` columns, so it separates them (Theorem NP0).

### 8.2 Cost grows exponentially with the number of copies (Proposition CAP)

**Proposition CAP.** [proved, verifier [J]]

* (a) At `h = L`, `P0(L) <= 8` for every `L`. With `m <= 512 b`, the condition for `d = 9` needs `1024 b e_9 >= 0.6932 bitlen(16384 * 81 L^3)`, but `1024 e_9 = 1.781 < 3 x 0.6932 = 2.080`, so it fails for every `b`.
* (b) The exponent of a depth-`(d-1)` query decays like `(19/20)^{2d}/d^2` (`e_d`), so the group size that the method needs grows like `d^2 (20/19)^{2d} ln L`. A branch for all `p <= P(L)` with `P(L) -> infinity` therefore has no absolute constant at `h = L`, where only `O(L(u + ln L))` reads are guaranteed.
* (c) In the band, the threshold test has a positive gap only for `P <= 34` (`171 - 5P > 0`), because the smallest copy share is `3/(5P)` and noise contributes `1/60`.

[judgement] In the band the budget `c c_B L^3 u` would pay for `P(L)` of order `ln L`. This would need a threshold larger than `tau_N` (the inequality `2 m_P <= m_N^2` of (E1) fails), so the class would change. Not done. Near-constant truths (`p = h`) are beyond any such `P`; they are the subject of [almost-constant-proposer-506.md](almost-constant-proposer-506.md).

### 8.3 A near shift that generates a large group (Proposition COP)

**Proposition COP.** [proved, verifier [J]] If some `g` with `D(S, g) < tau_0(L)` has `gcd(g, L) = 1`, then the near shifts generate `Z_L` and `S notin H_NP0(L)` for every `L > 8`. Two-run words `A^x C^{L-x}` are examples, since `D(S, k) = 2k` for `k <= min(x, L - x)`. Checked at `L = 40, 64, 101`.

[judgement] For such words the frames `f_i` can be any small multiple of `g`. A statistic that is invariant under all of them is invariant under `Z_L`, which leaves only cyclic pattern counts. Those need about `L^2` reads, against the `O(L log L)` guaranteed at `h = L` (Proposition CB0 of the almost-constant note).

### 8.4 Non-transitive near relations and the gray continuum (band)

[proved, imported] Without (T), the near shifts need not form a group even with an empty band of width `tau_N` (§2, the word `AAACCAACCC`). Without (G), every fixed cut-off joins some pair of reads at a coin-flip rate (Proposition GZ of the bootstrap note: `0.493` at `L = 1000`). [judgement] In both cases the leader pass makes clusters that are not unions of classes. Then the copy shares inside a cluster are not bounded below, and the threshold of step (b) has no guarantee. These truths stay open.

## 9. Fast contests (FC)

[proved, imported from the map §2.6, Proposition LO-CP at family size `k <= 128`] Every truth of `H_NP` (`|S| > L`) is resolved when `|S| <= 2.49 x 10^13`, and at every `|S| > L` when `L <= 2.9 x 10^9`. Every truth of `H_NP0` is resolved when `L <= 2.49 x 10^13`, and at every `L` when it is `tau_*`-separated (SEP\*). A near power at `h = L` with `D(S, s) < tau_*(L)` for some `s in G` and `L > 2.49 x 10^13` stays in FC's open part. The family size stays at most 128 (§10).

## 10. How this changes the map

New rows for the map's §2.1 table:

| Regime of the truth | Listed by (raw-complete, fast) | `c_q` | Source (audit state) |
| --- | --- | --- | --- |
| `L >= 456`, `L < h < 2L`, (W1) + (G) + (T) + (P) at `tau_N`, `P = 16`: near `p`-th powers, `p <= 16`, within-class `< 2 tau_N`, cross-class `>= 3 tau_N`, including `p = 1, 2` | **`NPOW` (new)** | `2.3 x 10^8` | **Theorem NP** (this note, audited) |
| `R0`, `L >= 31`, `S` primitive, `D(S, g) >= tau_0` off a subgroup of order `<= P0(L)` (`P0 = 2..8`, table of §5) | **`NPOW0` (new)** | `2.05 x 10^11` | **Theorem NP0** (this note, audited) |

Changes:

1. **Replacements.** [proved containments, §2 and §5] `NPOW` contains `TWIN`'s class (§2, "Containment of `TWIN`'s class"), and `NPOW0` contains the classes of sepgen, `TWIN0` (§5, "Containments", first two bullets) and the five bounded-rotation-ambiguity generators (third bullet). The fast family before this note has `k = 41`: the map's corrected `35` (LC-K audit, repair R-LK-1), `TWIN` and `TWIN0` of the bootstrap note, and `MR_0..MR_2` and `ONEDEF0` of the almost-constant note. Adding `NPOW` and `NPOW0` and retiring `TWIN`, sepgen and `TWIN0` gives `41 + 2 - 3 = 40` branches, with no change of epistemic status. Retiring the five BRA generators as well would give 35, but then the BRA truths (all at `L >= 22666`) would be listed only through sepgen's per-comparison bound, which is numerical beyond `L = 2000` [numerical]. This note takes the first option and keeps the five BRA generators, so the family has `k = 40 <= 128`, inside Proposition LC-K of the map [proved arithmetic on the map's §3.6 count; verifier [C]]. Corollary BL-τ0 of the map uses sepgen only as a raw-complete branch on `{D >= tau_0}`, so `NPOW0` can serve it, at `u = ti + 1` and with its own constant [judgement on the edit; the containment is proved].
2. **`R0` open part.** At `L >= 400` the unlisted length-`L` truths lie in `NP0(L)` minus `H_NP0(L)` [proved]. What is left: words whose near shifts generate a subgroup of order above `P0(L)`, which includes every word with a near shift coprime to `L` (Proposition COP) and every near `p`-th power with `p > P0(L)`; and `tau_*`-separated words of sepgen packet (a) whose near-shift group is large.
3. **Band open part (`h < 2L`).** At `L >= 456`, an unlisted truth has `dmin < tau_W`, and it fails (W1), (G), (T) or (P) at `P = 16` [proved]. Of these, failure of (G) is the gray continuum, failure of (T) is a non-group near relation, and failure of (P) is a near power with `p > 16`, near-constant words included [proved, Proposition ST-P]. A truth failing only (W1) has an `(L-1)`-window repeat; its fibre may still be a singleton, and it is not studied here [judgement].
4. **The bootstrap note's §5.1.** The necklace sketch is replaced by Theorems NP and NP0. Proposition HOM-4 shows that a pair-of-columns link does not extend to `p = 4` [proved].
5. **Repair R-NB-2 of the audit.** Proposition ST-P gives the subgroup structure from a gap of width 1 plus transitivity. So the near-power part of the open band is described by a hypothesis that the algorithm actually uses [proved].

## 11. Verifier

[verify_506_near_power_proposer.py](verify_506_near_power_proposer.py) (standard library, `python3 -I`) prints `OK: 1759741 checks passed (11 blocks, ...)` in about 30 s. `--mutate` runs every block with a semantic mutation. It prints `MUTATION: 11/11 blocks caught` and exits 1, or exits 2 if a block misses. Its blocks:

* **[A]** Exact constants; the pattern product formula by enumeration (`|J| <= 3`); Lemma S(a) and (b) on 400 and 300 random exact instances; frame invariance; `e_d` decreasing; `K1 = 23962` and `K1 e_P >= 0.6932`.
* **[B]** `tau_N` table and the first `L` with `3 tau_N <= L` (456); the word `CAGATTTTCATATTAT` (`L = 15`), which meets (W1), (G), (T) and (P) and is removed by (L); `TWIN`'s margin; `2 m_P <= m_N^2` for `8 <= L < 5000` and on a grid; the (E2) union; the (E3) union as `e_P m_P >= 0.6932 bitlen(3072 L^2)` in exact rationals for `456 <= L <= 20000` and on a grid to `10^18`; the exact binomial vote tails for `u <= 160`; `c_NP` (maximum `2.207 x 10^8` at `L = 456`, exact for `456 <= L <= 2 x 10^5`).
* **[C]** `P0(L)` exhaustively for `31 <= L <= 3 x 10^5`, the thresholds `L_d`, the analytic regime; the alignment and statistics terms; sepgen's amplification; the budget `m g <= 2048(u + ln L)`; `A_Q`; `5 a_2 >= tau_0` with exact ceilings and a rigorous upper bound on `tau_0`, on `[22666, 3 x 10^5]` and a grid to `10^15`; `tau_0 <= 2 sqrt(L ln L)` on a grid; the family count `41 + 2 - 3 = 40 <= 128`.
* **[D]** Proposition ST-P (1)–(3) by brute force (binary `h <= 10`, ternary `h <= 7`, every width-1 gap with transitivity; (3) whenever `p >= 2` and the windows are distinct) and the non-transitive counterexample.
* **[E]** "(W1) gives a singleton fibre", by full fibre enumeration (binary `h <= 12`, subsampled at `h >= 11`), and the near cube with (W0) but not (W1).
* **[F]** Lemma HP(a), (b) with an exact oracle on 300 random instances each.
* **[G]** The three band members and the `h = L` member, and every outside-row fact of §7, including `W(a) > 1/20` for every unique 9-mer, `R1mult`, `k*`, the equal 16-mer and 9-mer spectra, and the `A_dag` contrast for a near cube.
* **[H]** [numerical] Simulations at the theorems' own thresholds:
  * the `NPOW` leader pass at `theta_N` on the `p = 3` member (7500 reads, 5 per window), which returns exactly the 500 classes;
  * `PARTITION` at the `P = 16` thresholds on a `p = 3` class (about 5800 reads) and a `p = 5` class (about 9300 reads), which returns every window exactly;
  * two full `NPOW0` groups at `L = 1020` with `m = 990`. One is on the member above (`D(S, 255) = 8`; 32 of 989 reads aligned in a non-zero frame). The other is on a one-defect near 4th power (`D(S, 255) = 2`; 480 of 989 reads in a non-zero frame). Both return `canon(S)` with `d = |G'| = 4`.

  The `NPOW` block size `M = H m_P` (about `1.5 x 10^9` reads) is not simulated; the cluster sizes used are far below the theorem's `N >= 3 m_P/4`.
* **[I]** Proposition HOM-4, exactly.
* **[J]** Propositions CAP and COP, and `P0(2^39 + 1) >= 7` (`d = 7` admitted at `b = 40`).
* **[K]** Every relative link of this note resolves in `docs/research/` (the script's own folder, or `docs/research/` of a clone next to it). Its mutation removes a note that this note links to from the resolvable set.

Not checked: the imported audited theorems (sepgen's per-comparison bound beyond its verifier's recheck, `X5`, `TWIN`'s Bernstein step, LO-CP), and the Hoeffding, Bernstein and Chernoff inequalities themselves.

## Audit

Independent audit: [near-power-proposer-506-review.md](near-power-proposer-506-review.md), verdict **PASS with repairs R-NP-1..R-NP-6** (Theorems NP and NP0 correct at their stated scope once the band class is cut at `L >= 456`; Proposition ST-P, Lemmas HP and S, the `P0` table, the explicit members, Propositions HOM-4, CAP and COP and the containments correct), audit checker [verify_506_near_power_proposer_audit.py](verify_506_near_power_proposer_audit.py). The review was written against `1fe5ef4f`, where the map counted `k = 125` and the family `127`. The map's LC-K audit has since corrected that count to `35` (repair R-LK-1), and the almost-constant note added four branches, so the family before this note is `41`. The counts in the repairs below are restated on that basis; the review's own text (`127`, `126`, `121`) is kept as written. All repairs are applied above:

* **R-NP-1 (moderate; range of `L`).** The four bullets of `H_NP(L, P)` admit one-class words at `L <= 15` (the audit's `CAGATTTTCATATTAT`, `h = 16`, `L = 15`), where `c_NP` is not derived. The home class now starts with (L) `L >= 456`; the "Range of `L`" paragraph says that (L) removes only those words and that the other conditions leave nothing for `16 <= L < 456`; the proof of Theorem NP uses (L); the §10 row names `L >= 456`. The containment of `TWIN`'s class is unaffected, since `H_NS(L)` is empty below 456.
* **R-NP-2 (moderate; family accounting).** Retiring the five bounded-rotation-ambiguity generators would move their truths from an analytic guarantee to sepgen's per-comparison bound, numerical beyond `L = 2000`. The conservative option is taken: only `TWIN`, sepgen and `TWIN0` are retired, with their containments cited (§2 for `TWIN`, §5 for sepgen and `TWIN0`), and the five BRA generators are kept. The family count is `41 + 2 - 3 = 40 <= 128` (§10 item 1, Ledger result 8, plain-words summary). §5 states the status of the BRA containment.
* **R-NP-3 (low).** §1 separates the reads `NPOW` reads (`g M <= (4/3) u m_P L`) from its guard (`n >= g M H <= (8/3) u m_P L^2`), and states only what is proved: guard `<= c_NP N*`. The same for `NPOW0` (`m g` reads, guard `m g L`), compared with the lower side of the `h = L` sandwich. Ledger result 1 is reworded.
* **R-NP-4 (low).** The BRA containment is stated for the primitive part of the class, `(A) ∩ C_506(L)`, which is all the family needs.
* **R-NP-5 (low).** The status line records the audit, the commits written against, audited against and repaired against, and that the bootstrap and almost-constant notes are merged; every link is relative and resolves in `docs/research/`. Verifier block [K] now resolves links only in `docs/research/` (its own folder, or that of a clone next to it), and its mutation removes a note that this note links to (`near-repeat-bootstrap-506.md`) from the resolvable set.
* **R-NP-6 (low; verifier coverage).** [F] no longer ends with an unconditional failure under `--mutate`, so its corrupted oracle must be caught by the real checks. [J]'s mutation is semantic: it asserts that `d = 7` is never admitted at `b = 40`, which fails. [C] computes `a_2` with exact ceilings and checks `5 a_2 >= tau_0` against a rigorous upper bound on `tau_0` on every `L` in `[22666, 3 x 10^5]` and on a grid to `10^15`. [D] checks ST-P(3). [B] checks (E3) in exact rationals for `456 <= L <= 20000` and on a grid to `10^18`. §11 describes the blocks accordingly.

Audit checker: one change, recorded here. Its block [B] tested finding R-NP-1 by showing that the four bullets admit the `L = 15` word. That check is kept, and it now also checks that the repaired class excludes the word through (L). No other audit check tests a claim that the repairs changed: the family counts and links of R-NP-2 and R-NP-5 are not tested there, and its other blocks check mathematics that the repairs leave unchanged. It reads no repository file. It now prints `OK: 2297681 checks passed (10 blocks, ...)` (the audit's `2297680` plus that one check) in about 50 s, and `--mutate` is still caught by all 10 blocks (`MUTATION: 10/10 blocks caught`, exit 1).

## Ledger

**Question.** The packet asked for raw-complete `O(nL)` proposers for near powers `S = U_1 ... U_p` with `p >= 3` at the fine scale: (a) in the band `L < h < 2L`, and (b) at `h = L`. It asked for `N*`, the copy assignment and cyclic order, explicit word-RAM costs, exact failure constants, a nonempty class that is a property of `S` with members outside every row of the map, and exact obstructions.

**Result.**

1. In the band the guard is paid by `X5(2)` with constant `c_NP` [proved]; reads per window are never the obstruction [judgement]. At `h = L`, `NPOW0` uses `O(L(u + ln L))` reads, within a constant of `N*` (Lemma R0).
2. **Proposition ST-P.** In the band, an empty band of width 1 plus a transitive near relation make the window classes cosets of a subgroup, so the truth is a near power. This avoids R-NB-2's width condition.
3. **Hierarchical read partition** (Lemmas HP and S). Copies are separated by splitting reads at the columns where present letters disagree. Decisions use sub-list counts with thresholds that depend on the depth.
4. **Theorem NP.** `NPOW` is raw-complete in `O(nL)` on `H_NP(L, 16)`: near `p`-th powers with `p <= 16` in the band, at `TWIN`'s scale `tau_N`, including `TWIN`'s class. `c_NP = 2.3 x 10^8`, block failure `1/128`.
5. **Theorem NP0.** `NPOW0` is raw-complete in `O(nL)` on `H_NP0(L)`, `L >= 31`: `D(S, g) >= tau_0` off a subgroup of order at most `P0(L)` (2 to 8), with any defects inside the subgroup. `c_NP0 = 2.05 x 10^11`. It contains the classes of sepgen, `TWIN0` and bounded rotation ambiguity (`Q <= 6`).
6. Explicit members outside every merged row: band `p = 3, 4, 5` at `L = 1000`; `h = L`, `p = 4` at `L = 1020`.
7. Obstructions:
   * HOM-4: identical symmetrised pair statistics for two near 4th powers;
   * CAP: `P0 <= 8` at `K_max = 512`, exponential growth in `p`, and the band gap only for `P <= 34`;
   * COP: coprime near shifts;
   * the imported non-transitivity and gray-zone obstructions.
8. Family accounting: 3 branches (`TWIN`, sepgen, `TWIN0`) can be replaced by 2 at no cost in status (41 to 40, with the map's corrected count); retiring the 5 BRA generators too (35) would make their classes' guarantee numerical beyond `L = 2000`, so they are kept.

**Epistemic class.**

* [proved]:
  * Proposition ST-P, Lemmas HP and S, Theorems NP and NP0, and the containments;
  * the `P0` thresholds (exhaustive to `3 x 10^5`, analytic beyond) and the read constants;
  * the `h = L` member's placement, Propositions HOM-4, CAP and COP, and the map changes of §10 items 1–5 (except the parts marked judgement).
  * Theorem NP0 rests on sepgen's per-comparison bound, which is itself numerical beyond `L = 2000` (sepgen review R-SEPG-4).
* [numerical]: the band members' placement (exhaustive distance profiles of three specific words), the `e_d` and `m_P` value tables, the simulations, and the `A_dag` contrast for one near cube.
* [judgement]:
  * Lemma LC adds nothing;
  * the population-versus-empirical caveat of HOM-4;
  * the `P(L) = Theta(ln L)` extension, and the frame analysis for coprime near shifts;
  * the blocking claims of §8.4, the p = 3 coverage remark at `h = L`, the `MR_j` placement, and the BL-τ0 edit.

Independently audited (PASS with repairs R-NP-1..R-NP-6, §Audit); not Lean-checked.

**Evidence.** The proofs above; the cited notes ([sepgen-506.md](sepgen-506.md) with [sepgen-506-review.md](sepgen-506-review.md), [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md), [composition3-promise-506.md](composition3-promise-506.md), [tournament-composition-506.md](tournament-composition-506.md), [length-ordered-tournament-506.md](length-ordered-tournament-506.md), [gap-elimination-markers-506.md](gap-elimination-markers-506.md), [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md), [separated-length-certificate-506.md](separated-length-certificate-506.md), the map, the bootstrap note and its audit, the almost-constant note); the audit [near-power-proposer-506-review.md](near-power-proposer-506-review.md) and its checker [verify_506_near_power_proposer_audit.py](verify_506_near_power_proposer_audit.py); the verifier (11 blocks, `11/11` mutations caught).

**Failed approaches.**

* *Necklace plurality per residue* (the bootstrap note's sketch). The correct `p`-tuple necklace has probability `(19/20)^p`, and joint necklaces of residues need a reference set of residues with trivial stabiliser. When profiles are periodic (as in HOM-4) the reference set grows to `log2 p` residues. The tree does the same job with depth at most `p - 1` and one uniform threshold.
* *Inverse-channel products* (`M(w, y)`, as in the almost-constant note) for the presence test. They are exactly unbiased (absent means mean 0), but their range `(59/56)^r` makes Hoeffding about 3 times weaker than the indicator counts used here (`1/(8 d^2 R^{2d})` against `e_d`: `0.00185` against `0.0060` at `d = 6`).
* *Plain union over all alignments with a larger group at `h = L`.* With sepgen's `1/(1000 L)` per comparison, a group of `m` reads fails with probability `m/(1000 L)`. That forces `m <= 31.25 sqrt L`, which is why `K(L)` and hence `P0(L)` grow with `L`. Robust counting that tolerates a few misaligned reads would remove this, but it needs a per-anchor bound on misalignment that sepgen does not give.
* *A clean reference for alignment.* A plurality consensus of aligned reads is wrong on every column where the frames used disagree. There are up to `(P - 1) tau_0` such columns, too many for alignment at the `tau_0` scale.
* *Determining the near subgroup by trying every divisor.* No selection rule: when the frames are all 0, every divisor gives correct statistics, and otherwise wrong divisors give mixtures that need not look wrong. The near-offset sets `A_i` solve this, because on the alignment event they lie inside `G` and contain the frames.

**Recommended next packet.**

1. An independent audit of Theorems NP and NP0, Proposition ST-P and Proposition HOM-4.
2. The family edit of §10 item 1, with the map's §3.6 count redone.
3. The `R0` remainder of §10 item 2: words whose near shifts generate a large group (Proposition COP), starting with near powers of `p` above 8 at `L` below `2^27`. A robust-alignment variant of `NPOW0` (tolerating `O(m/(P^2 (59/56)^P))` misaligned reads) would remove the `K(L) <= 31.25 sqrt L / b` limit, and with it the growth of `P0` with `L`.
4. In the band, the non-transitive near relations (§8.4). Proposition ST-P shows that they are exactly the gapped near repeats that are not near powers.
