# List-completeness map for the head-to-head route: which truths some fast branch proposes, which do not, and a new window-separated generator for the near-full band (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-LC-1..R-LC-12, see [list-completeness-map-506-review.md](list-completeness-map-506-review.md)); Proposition LC-K independently audited (PASS with repairs R-LK-1..R-LK-6, see [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `6c9c1931` (read-only clone, depth 80). It restates the open leaves of the [M2 gap map](m2-gap-map-506.md) under Theorem TC of [tournament-composition-506.md](tournament-composition-506.md) and the length-ordered rule of [length-ordered-tournament-506.md](length-ordered-tournament-506.md), maps every regime of the truth to the merged branches that are raw-complete there, and proves five new statements (Theorem WS, Proposition D1, Proposition LO-CP, Corollaries BL-τ0 and LIST-END). Repair R-LC-1 adds Proposition LC-K (§3.6): Theorem LO-F and these statements at every family size `k <= 128`, which covers the map's own family of `k = 35` fast branches (`37` with `TWIN` and `TWIN0` of [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md), merged later; repair R-LK-1). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from the cited audited statements at their stated scope. A row that only imports a merged result cites it and gives its audit state. Links are relative to `docs/research/`.

## Plain-words summary

The head-to-head method has two parts. First, a fixed small set of "proposers" (branches) each suggests one genome from half of the reads. Second, the suggestions compete in pairs on the other half. The contests are now in good shape. For every true genome shorter than about 2.5 x 10^13 letters, the fast contests already pick the truth whenever it is among the suggestions (Proposition LO-CP below). The same holds for every genome length when the reads are shorter than about 2.9 x 10^9 letters. Both sizes grow in proportion to the method's constant `C`, so they are constants, not a uniform answer. An earlier draft used contest results that were proved only for at most 16 proposers. The map's own list has 35, and §3.6 redoes the constants for up to 128 proposers; the price is a larger constant `C`. What is missing is mostly the first part: for many true genomes, no fast proposer is proved to suggest the truth.

This note lists, for each kind of true genome, which proposer is proved to suggest it. Two facts organise the list:

* **Genome length equal to the read length** (every read is a noisy copy of the whole genome, rotated). The proposers cover every genome whose rotations all differ from it in at least about `sqrt(L log L)` places. What is left is "nearly periodic" genomes: some rotation agrees with the genome except in fewer than about `sqrt(L log L)` places.
* **Genome a little longer than the read** (up to twice the read length). The new Theorem WS gives a proposer for every genome in which any two length-`L` stretches differ in at least about `sqrt(L log L)` places. The old window-separated proposer there needed `0.4 L` places; the other old near-full proposers need premises that no genome below about ten thousand letters (separated) or a million letters (bounded ambiguity) can meet, or a short unique marker. So what is left there is genomes that contain two almost identical stretches of read length, that is, a long near-repeat. Such a genome is again nearly periodic over most of its length.

For longer genomes the open parts are the ones the gap map already names (`Res400` in the dense-intermediate band and `R2_open` in the middle band), minus two small families closed here. One of them is the explicit witness family `A...AC` of `R2_open` (Proposition D1). The certificate obligations of the old route ("never confidently wrong" and its checkers) are no longer needed. They are listed exactly in §1.2.

The new proposer of Theorem WS works like this. It compares reads two at a time, letter by letter. Reads from the same stretch of the genome differ in about 10% of places. Reads from different stretches differ in many more places if the stretches themselves differ enough. So the reads sort into groups, one per stretch, and a letter-by-letter majority vote cleans each group. The cleaned stretches overlap by `L - 1` letters, and chaining them spells the genome.

## 0. Conventions

As in [length-ordered-tournament-506.md](length-ordered-tournament-506.md) §1. `L >= 2` is the read length. A truth `S in C_506(L)` has length `h = |S| >= L`. `W_x` (`x in Z_h`) are its cyclic length-`L` windows. `N*(B, L, delta)` is the minimax yardstick. `t = log2(1/delta) >= 3`, and `u >= 3` is an integer exponent. The channel is `K(a|a) = 19/20`, `K(b|a) = 1/60`, with `lambda = 14/15`. For two independent reads of one letter the mismatch probability is `p0 = 29/300`. For two different letters it is `q1 = 871/900 = p0 + lambda^2`.

* `D(S) = min_{0<s<h} Hamming(S, rot_s S)` is the rotation separation, over all `h` positions.
* `dmin(S) = min_{x != y} Hamming(W_x, W_y)` is the window separation. At `h = L` the windows are the rotations, so `dmin = D`. In general `dmin >= D - (h - L)` [proved: two windows `W_x`, `W_{x+s}` see all positions of `S` except an arc of `h - L`; verifier [E]].
* `tau_0(L)` and `tau_*(L)` are the separation thresholds of [sepgen-506.md](sepgen-506.md) §1, with `tau_0 = Theta(sqrt(L ln L))` and `tau_* = Theta(ln L)`. `tau_0(L) >= tau_*(L)` for every `L >= 2` [proved for `L >= 10^5`: `tau_0 >= sqrt(L ln L/0.4355)`, `tau_* <= 2 ln(8.7 L)/1.255 + 1`, and the ratio increases; exhaustive below, audit checker [K] and verifier [K]].
* The regimes `R0..R4` are those of [composition3-promise-506.md](composition3-promise-506.md) §X4: `R0 = {h = L}`, `R1 = {L < h < 6L/5}`, `R2 = {6L/5 <= h < K}`, `R3 = {K <= h < K4}`, `R4 = {h >= K4}`, with `K = ceil(L sqrt(V^L))` and `K4 = max(64K, ceil((4^L K L)^{1/4}))`. Here `R1` is always the near-full regime, never the word class `H_R1` of [x10-decoder-506.md](x10-decoder-506.md) (gap map §4 item 9).

**Raw completeness** ([tournament-composition-506.md](tournament-composition-506.md) §1, repair R-TC-8; [length-ordered-tournament-506.md](length-ordered-tournament-506.md) §6). A branch `q` with home class `H_q` and constant `c_q` must satisfy four conditions:

* (B1) It receives only `n`, `L`, `u` and the reads.
* (B2) For every `S in H_q`, `u >= 3` and `n >= c_q N*(|S|, L, 2^-u)`, it outputs a rotation of `S` with probability at least `1 - 2^-u`.
* (B3) It runs in worst-case `O(nL)` word-RAM work on every input.
* (B4) The family's home classes cover `C_506(L)`.

(B2) is equivalent to the same statement at every `B >= |S|` (LO §6). A truth is **listed** if some branch of the family is raw-complete on a class containing it. It is **resolved** if Theorem LO-F(2) of the LO note applies to it, that is, if the fast contests settle every rival no longer than it.

## 1. The open leaves as list-completeness obligations

### 1.1 Exact restatement

Fix the family `F` of branches (all satisfying (B1) and (B3)), with `k = |F|` an absolute constant. Theorem LO-P then gives the polynomial-time statistical target. Theorem LO-F gives the `O(nL)` target on resolved truths. Both hold with `C = max(18 max_q c_q + 1, C_LO(k))`, where `C_LO(k)` is the contest constant of LO-F at family size `k` (Proposition LC-K, §3.6; `C_LO(k) = 3 x 10^14` for `k <= 17` at `K_M = 10^9`). For the family of §2.1 the first term dominates: `18 max_q c_q + 1 >= 18 * 2^4140 + 1` (`SHORT`). The milestone-2 core reduces to the following obligations. In each one "covered" means that every truth of the slice lies in `H_q` for some `q in F`, with an absolute `c_q`.

* **LC-O4 (was O4 + O5, `R0`).** Every `S in C_506(L)` with `|S| = L` and `L >= 400` is listed. Nothing else: no slice certificate, no slice `(P-sound)`, no `VERIFY_u` tag, no guard half.
* **LC-O3 (was O3, `R1`).** Every `S in C_506(L)` with `L < |S| < 6L/5` and `L >= 400` is listed.
* **LC-O2 (was O2, `R2`).** Every `S` with `6L/5 <= |S| < K` and `L >= 400` is listed.
* **LC-O1 (was O1, `R3`).** Every `S` with `K <= |S| < K4` and `L >= 400` is listed, by finitely many branches (so finitely many `Q`), each with an absolute constant.
* **LC-K (family size).** `k` is absolute. The merged constants assume `k <= 16`. Theorem LO-P's second-half constant `72` (at `k <= 16`) becomes `72, 76, 80` at `k <= 32, 64, 128`, and LO-P's union budget `(k - 1)(1/1024 + 1/(8k)) < 1/4` holds for every `k <= 128` [proved: the same inequality as LO-P's proof with `ln(8k)`; the suprema are `52 + 4 log2 k`, approached as `t -> 3+` and not attained; verifier [I]]. Theorem LO-F, Proposition LO-CP and Corollaries BL-τ0 and LIST-END were proved only for `k <= 16`, while the family of §2.1 has `k = 35` fast branches (repair R-LC-1; count corrected by R-LK-1, §3.6). Proposition LC-K (§3.6) re-derives every `k`-dependent step of LO-F for `k <= 128`: the error budget stays at most `0.920 delta`; the near-twin constant becomes `kappa_k = 4 a*(k)/(C c_B)` with `a*(k) = max(4.52, a_c(k))` (`a*(128) <= 5.188`); the threshold of LO-CP becomes `R(k) = 71.7996 + 6 log2(k/16) <= 89.8`; and the contest constant becomes `C_LO(k) = max(3 x 10^14 a*(k)/4.52, 17500 k K_M, ...)`, which is `1.75 x 10^13 k` for `18 <= k <= 128` at `K_M = 10^9` (`2.24 x 10^15` at `k = 128`) [proved, §3.6; verifier [H], [M]]. A list whose size grows with `L` is **not** admissible by this proof. With the code unchanged, the exact-phase soundness `1/Q <= delta/1024` per rival does not shrink with `k` or `C`. So Theorem LO-F's budget exceeds `delta` from `k = 211` on, and Theorem LO-P's total budget from `k = 386` on (its stated split `< 1/4` from `k = 130`), at every `C` [proved, exact; verifier [M] and [I]]. Raising `Q` to `2^{s + 10 + ceil(log2 k)}` removes that limit, but the contest constants then grow like `log2 k`, while `C` must not depend on `L`. This rules out using, as stated, the one-candidate-per-length lists of [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md) and [separated-alignment-506.md](separated-alignment-506.md) §3 (about `L/5` candidates).
* **FC (fast contests, for the `O(nL)` version only).** Every listed truth is resolved. This is not a list-completeness obligation. Its state is in §2.6.

`L < 400` is covered on `R0..R3` by the `SHORT` tag 10 ([short-read-shared-verify-506.md](short-read-shared-verify-506.md) Theorems 2.5–2.6, audited; `c_q = 2^4140`). `R4` is covered by `G*` (E09; `c_q = 2^42`). So LC-O1..LC-O4 are the whole list-completeness obligation [proved, by (B4) and the partition `X4`].

### 1.2 Certificate obligations that are no longer needed

By Theorem TC (polynomial time, `B` known), Theorem LO-P (polynomial time, length-blind) and Theorem LO-F (fast, length-blind), none of the following is used by the head-to-head route [proved, by reading the three theorems: their hypotheses are only (B1)–(B4) plus, for LO-F, resolution of the truth].

| Obligation | Gap-map entry | Why not needed |
| --- | --- | --- |
| `(P-sound)` of every branch: the `(P-sound)` halves of `X7'`, `X8'`, `X9'`; slice `(P-sound)` of `X10'` | E12, E31, E33, E37 (proved, now unused); the (P-sound) half of E35 (its strip (P-complete) half is still used, §2.1); E23 = O5 (open) | soundness against every rival is Markov (LO Lemma 2(a)) or a computable two-sided bound (LO §4.1) |
| Shared `(P-sound)` self-check | E27 = O7 | same |
| Guard half for `|S| > L` (`Psi_long`, `SG-2L`), `Psi_U` and its runtime | E20, E21, E40–E43 | guards only enforced soundness |
| Certificates, `VERIFY_u` and Definition V; the slice tags | E26, the tag registry | no branch output is verified |
| `X3'` first-verified-certificate selector | E05 | replaced by the tournament |
| `X1'` dispatch ceiling as a schedule | E03 | all `k` branches always run (LO §6 (B1)); a branch may still compute `U` internally |
| `X5(5)` | E08 = O8 | LO-P (Corollary LO-P) |
| `(O3)` and `|g| <= B` | composition3 §5 | replaced by the membership filter and the per-candidate Guard M |

Three things from the certificate era stay. One is the worst-case `O(nL)` work clause (B3), which was part of Definition P. The others are membership in `C_506(L)` (LO step 0, Lemma M of [tournament-bgl-506.md](tournament-bgl-506.md), audited) and the `X5(1-4)` lower bounds, which pay every read budget below.

Refutations that obstruct only a removed obligation no longer block anything [judgement, by reading what each refutes]:

* the `A^83 C` defeat of the separated and bounded-ambiguity length stages ([long-read-soundness-506.md](long-read-soundness-506.md) §2–3);
* the two abstaining `X9'` branches ([x9-certified-length-frontier2-506.md](x9-certified-length-frontier2-506.md), titled "Full (P-sound) settled ... both refuted");
* tag 6 `(P-sound)` ([near-periodic-literal-506.md](near-periodic-literal-506.md) status line);
* the sub-read interface obstruction ([r2-open-506.md](r2-open-506.md) Theorem 3.2, which assumes `(P-sound)`);
* every "no selector" caveat of the session-44/45 subclass notes.

The [x10-o5-massfix-506.md](x10-o5-massfix-506.md), [x10-o7-combined-506.md](x10-o7-combined-506.md) and [psound-selfcheck-506.md](psound-selfcheck-506.md) lines of work target O5 and O7 only. The `x10-o3-*` packets (for example [x10-o3-period-506.md](x10-o3-period-506.md)) are combinatorics on rotation and quadratic-form objects of near-full words. Whether any of them feeds a completeness proof is not settled here [judgement].

## 2. The regime map

Read counts are in units of `N*(|S|, L, 2^-u)`. "Fast" means worst-case `O(nL)`. A raw-complete branch's constant `c_q` enters `C` as `18 c_q + 1`.

### 2.1 Table

| Regime of the truth | Listed by (raw-complete, fast) | `c_q` | Source (audit state) | Open, no fast raw-complete branch |
| --- | --- | --- | --- | --- |
| any `h < K4`, `L < 400` | `SHORT` tag 10 | `2^4140` | [short-read-shared-verify-506.md](short-read-shared-verify-506.md) Thms 2.5–2.6 (audited) | — |
| `R4`, all truths | `G*` dense prefix | `2^42` | [dense-long-read-sound-506.md](dense-long-read-sound-506.md) Thm 6.1 (E09, audited) | — |
| `R0`, `D(S) >= tau_0(L)` | separated generator | `10^11` | [sepgen-506.md](sepgen-506.md) Thm 4.1 (audited) | — |
| `R0`, bounded rotation ambiguity: `D(S, s) >= 5 a_Q` for every `s` outside a subgroup of `Z_L` of order `<= Q`, `a_Q = ceil(sqrt(A_Q L ceil(log2 L)))`, `2 <= Q <= 6` | bounded-rotation-ambiguity generator, one branch per `Q` | `3 x 10^8 (C_Q + 1)` (`7.13 x 10^13` at `Q = 2`) | [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1, §5 (audited, §7–§8 there) | — (empty for `L < 22666`, verifier [G]; `Q = 1` lies in the row above, since `5 a_1 >= tau_0(L)`) |
| `R0`, `H_V u H_ACAG^bal u A_dag u H_R1` | `V`, `ACAG`, `ANCHOR`, `out12` | `<= 3 x 10^12` | [x10-decoder-506.md](x10-decoder-506.md) §6.1 (audited imports) | — |
| `R0`, `{k* <= 15}` and `E_16` | `out_inv16`, `out_eu16` | `10^18`, `5 x 10^18` | [x10-decoder-half-506.md](x10-decoder-half-506.md) Thm I16; [x10-t16-506.md](x10-t16-506.md) §3.2 (both audited) | — |
| `R0`, 9-mer-rigid (all of `R0` if `L <= 9`) | `k`-mer decoder | `1.4 x 10^12` | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Thm A (audited) | — |
| `R0`, `{L >= 2000, q \| L, 2q <= L, q <= sqrt(L/ln L), S_x = V_{x mod q} off exactly one position, V of minimal period q}` | folding branch | `2.448 x 10^11` | [near-periodic-literal-506.md](near-periodic-literal-506.md) §4 (audited, modulo audited Thms F/B/C) | — |
| `R0`, `SUPERLIN` pieces | pair decoders, **`O(nL log L)`** | — | [x10-decoder-506.md](x10-decoder-506.md) §7 item 2 | only `SUPERLIN ∩ {D < tau_0}` (the rest is in row 3) |
| `R0`, `L >= 400`, `D(S) < tau_0(L)`, outside the rows above | **none** | — | — | **OPEN**: near-periodic full-length truths, including `tau_*`-separated ones (anchor-Hamming fails there, [sepgen-506.md](sepgen-506.md) §3) |
| `R1`, `W_R1` (`dmin >= 2L/5 - 1`) | `B_R1*` | `215040000` | E17 ([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md), audited) | — |
| `R1`, class (A): `D >= 2(h - L) + 5 a_h` | separated length certificate | about `2^20/c_B` | [separated-length-certificate-506.md](separated-length-certificate-506.md) §4 (session-45 audit) | — (empty for `h < 9962`: averaging, `sum_{s != 0} D_s <= 3h^2/4`; audit checker [I], verifier [G]) |
| `R1`, bounded rotation ambiguity, `Q <= 6` | bounded-ambiguity length certificate, one branch per `Q` | absolute | [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) (session-45 audit) | — (empty for `h < 9.6 x 10^5`, verifier [G]) |
| `R1` and `R2` with `h < 4L/3`, unique `<= 3`-point marker | gap-elimination markers | absolute (`n >= C L^3 t`, paid by `X5(2)`) | [gap-elimination-markers-506.md](gap-elimination-markers-506.md) (session-46 review) | — |
| `L < h < 2L`, `dmin(S) >= tau_W(L)` (`R1` and the bottom of `R2`) | **`WSEP` (new)** | `6 x 10^6` (`7 x 10^4` at `L >= 400`) | **Theorem WS** (this note, audited) | — |
| `R1`, `L >= 400`, `dmin < tau_W(L)`, outside the rows above | **none** | — | — | **OPEN**: near-full truths with an `L`-window near-repeat; `D(S) < tau_W(L) + (h - L)` (Corollary WS-1) |
| `R2`, `W_band` (`dmin >= 2L/5 - 1`) | clustering estimator | `215040000` (`B*`) | [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md) Thm 2.1 (E14, audited) | — |
| `R2`, `H_gamma3` (`dmin >= 8L/25 - 1`, ..., `13L/50 - 1` by tier) | `B_gamma3` | envelope | E15 (audited) | — |
| every `h > L`, `S = a^{h-1} c` | **`ONEDEF` (new)** | `10^6` | **Proposition D1** (this note, audited) | — |
| `R2`, `L >= 400`, outside the rows above | **none** | — | — | **OPEN**: `R2_open` minus the new rows. For `h < 2L`, contained in `{dmin < tau_W}`; for `h >= 2L`, no square-root-scale generator |
| `R3`, `H7^Q` for every `Q <= Q7 = 19` (one branch `out_7^{(19)}`; `H7^Q` is nondecreasing in `Q`, §3.6) | `out_7^{(19)}` | `105000 C_Q(19)` | [x7-q3-506.md](x7-q3-506.md) Thm 4.1 (E32, audited) | — |
| `R3`, arms | span-`p`, strip, single-cycle (conditional), multi-cycle, inside the extended branch `out_7^{(19)}` | absolute | [x7-residual-506.md](x7-residual-506.md) Thm 2.4; [x7-tail-506.md](x7-tail-506.md) Thms 2.4, 3.4; [x7-multi-506.md](x7-multi-506.md) Thm 3.2 (E34–E38, audited) | — |
| `R3`, `(D)+(A)-(E)` | monotone lap (`h`-correct) | absolute | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) (E11, audited) | — |
| `R3`, `L >= 400`, outside the rows above | **none** | — | — | **OPEN**: `Res400` ([x7-q3-506.md](x7-q3-506.md) §6.1), plus every truth needing `Q > Q7 = 19`, the map's fixed design value. A larger fixed `Q7` costs no branch (§3.6). No fixed schedule covers truths whose least `Q` grows with `L` (`c_7(Q)` grows like `Q^2 16^Q`, gap map O1) |

Notes on the table:

* **The family.** The fast branches of this table are counted in §3.6: `k = 35`, with one extended branch `out_7^{(19)}` in `R3` (`37` with `TWIN` and `TWIN0` of [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md), merged later). The `SUPERLIN` pair decoders are `O(nL log L)` and are not in the fast family.
* **Bounded rotation ambiguity at `h = L`** (repair; the row was missing, as a later note found). The audited generator of [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1 has `R_Q = 2^{Q^2}`, `C_Q = 8 Q^2 R_Q^2 (Q + 10 + ceil(log2(128 Q^2 4^{Q^2})))` and `A_Q = 16 + ceil(log2(C_Q + 1))` (`C_2 = 237568`, `A_2 = 34`). It returns a rotation of `S` with error at most `2^-u` from `n >= (C_Q + 1) L (u + b)` reads, `b = ceil(log2 L)`, in `O_Q(nL + L)` work; it receives only `n`, `L` and the confidence. With `X5(3)`, `N*(L, L, 2^-u) >= 10^-8 L (u + ln L)`, and `u + b <= 3(u + ln L)`, it is raw-complete with `c_q = 3 x 10^8 (C_Q + 1)` [proved, conversion as in the notes below]. By the averaging identity `sum_{s != 0} D_s(S) = L^2 - sum_a c_a^2 <= 3L^2/4`, its class is empty unless `(L - d) 5 a_Q <= 3L^2/4` for some divisor `d <= Q` of `L`; that first happens at `L = 22666, 30666, 43376, 56884, 77814` for `Q = 2, ..., 6` (verifier [G]). At `Q = 1` the class is `tau_0`-separated, because `5 a_1 >= tau_0(L)` (verifier [G], exhaustive to `2 x 10^5` and on a grid to `10^18`). So the row changes nothing below `L = 22666`.
* **Conversions to raw completeness.** For audited `(P-complete)` results: drop the certificate (TC §1) [proved]. For `h`-correct results given with an explicit read count: convert through `X5(2)` at `h > L` and `X5(3)`/`X5(4)` at `h = L` (R-TC-3) [proved where the read count is explicit]. The session-44/45/46 notes state their constants only as "sufficiently large absolute". Their raw constants are therefore [judgement], and so is the `2^20/c_B` estimate, read off `m = 2^18 L^3`, `g = t + 2` there.
* **All `u >= 3`.** A result proved only at a fixed confidence needs amplification by independent blocks. That needs the block's read count to be explicit (as in every row above), not a fixed multiple of `N*(·, 1/8)`. The reason is that `N*(2^-u) >= (u/3) N*(2^-3)` is not proved [judgement].
* **Not counted.** [filtered-spectrum-506.md](filtered-spectrum-506.md), an "unreviewed analytical proof candidate", claims a bounded-local-ambiguity class `(C)` at the larger scale `12(Q+1) ceil(sqrt((Q+32) L b))`. With `Q = 1`, its part with `L < h < 2L` is contained in Theorem WS's class, because `24 ceil(sqrt(33 L b)) >= tau_W(L)` [numerical: verifier [A], every `L < 20000` and a grid to `10^15`]. It is not counted (gap map §4 item 8). The `x10-r1-*` notes of the O3 section concern the word class `H_R1` at `h = L`, not the near-full regime.

### 2.2 `|S| = L`, by separation

[proved, set algebra on the rows above] At `L >= 400` the unlisted length-`L` truths form a subset of the near-periodic class `NP0(L) = {S : D(S) < tau_0(L)}`. In particular, the decoder remainder `H_10 \ VC` of [x10-decoder-506.md](x10-decoder-506.md) §6.2 matters for list completeness only inside `NP0(L)`. That remainder consists of `RES \ H_R1`, `SUPERLIN \ ...` and `NP1-home \ VC`, and sepgen covers its `tau_0`-separated part. Its last piece is closed outright: folding is `h`-correct there, and the certificate was the only missing part.

* `tau_0`-separated truths are listed and resolved: **closed end to end** (Corollary BL-τ0).
* Truths that are `tau_*`-separated but not `tau_0`-separated: resolved (SEP\*), not listed except by the rigid and near-periodic rows of §2.1. This is the generator packet (a) of [sepgen-506.md](sepgen-506.md).
* Truths that are not `tau_*`-separated (a rival with `beta > 0.40`, log-near-periodic): not listed, except the near-periodic rows. Resolved when `L <= C/89.8`, which is at least `2.49 x 10^13` (Proposition LO-CP at family size `k <= 128`). The `O(nL)` contest for larger `L` is open ([nearpercontest-506.md](nearpercontest-506.md) §6).

### 2.3 `L < |S| < 2L`, by window separation

[proved, Theorem WS and the rows above] At `L >= 400`, an unlisted truth with `L < h < 2L` has `dmin(S) < tau_W(L)`. Then some `W_x` and `W_{x+s}` agree except at fewer than `tau_W` positions, so `D(S, s) < tau_W(L) + (h - L)` (Corollary WS-1). On `R1` (`h - L < L/5`) such a truth agrees with a rotation of itself on more than `5/6` of its positions, up to `tau_W` exceptions.

In repeat language: exact repeats of length below `L - tau_W(L)` are harmless, and so is anything else that keeps every two windows `tau_W` apart. The open part has an approximate repeat of length `L` with fewer than `tau_W` mismatches. That is the near-full counterpart of `NP0`.

### 2.4 `|S| >= 2L`

The listed classes are the linear-scale separated ones (`W_band`, `H_gamma3`, the `R3` arms and `H7^Q`), `D1`, `R4` and `L < 400`. No square-root-scale generator exists for `h >= 2L`.

Theorem WS's method does not extend directly. It needs `n >= ceil(u/2) m1 H^2` reads for a ceiling `H` on `h`, while the promise only guarantees `n >= C c_B h^4 u/L`. So it works up to `H` of order `L^{3/2}/polylog`, but not up to `K` [proved arithmetic, the same chain as verifier [C]]. A length-adaptive stopping rule is the natural extension. It is not done here [judgement].

### 2.5 Periodic, near-periodic, aperiodic

Exactly periodic words are not in `C_506(L)`. "Aperiodic" in the separated sense (`D >= tau_0` at `h = L`; `dmin >= tau_W` at `L < h < 2L`; linear `dmin` in `R2`/`R3`; anything in `R4`) is listed [proved, rows above]. "Near-periodic" (`D < tau_0`, or `dmin < tau_W`) is listed only on the special near-periodic and rigid rows. This is the main open area at ordinary sizes [judgement].

### 2.6 Fast contests (FC)

[proved, Proposition LO-CP at family size `k <= 128`] Every truth with `|S| <= (1 - 10^-6)(1 - 1/C) C/89.8` is resolved by the cheap phase of `LOTOUR-F` alone. That is `2.49 x 10^13` at `C = C_LO(128) = 2.24 x 10^15` (`K_M = 10^9`); at `k <= 16` and `C = 3 x 10^14` it is `4.178 x 10^12` with `71.8` in place of `89.8`. The range is `(1 - 10^-6)(1 - 1/C) C/R(k)` and grows with `C`; with the table's constants `C >= 18 * 2^4140 + 1` (repair R-LC-5). At `|S| = L` the same holds for `L <= C/89.8`, and SEP\* resolves every `tau_*`-separated truth at every `L` (LO-F(3)(c)).

[proved, imported: LO-F(3)(b) with Theorem 5's residual condition (R2) of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md), both audited; the moved value `5.0 x 10^8` (at `k <= 16`, `C = 3 x 10^14`) is numerical, LO verifier [F] and audit checker [K]; at `k <= 128` the value `2.9 x 10^9` at `C = C_LO(128)` is numerical, verifier [M]] By LO-F(3)(b), with Theorem 5(3)(b) of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) at the moved range of R-LO-5 and at family size `k <= 128` (§3.6, step 7), every truth with `|S| > L` is resolved when `L <= 2.9 x 10^9`. So an unresolved truth needs `L > 2.9 x 10^9` and `|S| > 2.49 x 10^13`, or `|S| = L > 2.49 x 10^13` and not `tau_*`-separated. So, for `|S| <= 2.49 x 10^13` (family size `k <= 128`, R-LC-1), and for `|S| > L` with `L <= 2.9 x 10^9`, the fast target reduces to list completeness. Outside these constant-size ranges, both list completeness and the contests stay open on the same truths: near-periodic full-length truths with `L > 2.49 x 10^13`, and `Res400` truths with `L > 2.9 x 10^9` (`K(L) > 2.49 x 10^13` once `L >= 906`, verifier [M]) [proved arithmetic; judgement on relevance].

## 3. New results

### 3.1 Theorem WS (window-separated generator for `L < h < 2L`)

**Parameters.** These are computed from `L` and `u` alone, with exact integer arithmetic:

* `H = 2L`.
* `m1 = 7 bitlen(384 L^2)`. This is at least `10 ln(384 L^2)`, because `ln x < 0.6932 bitlen(x)`.
* `M = H m1` and `g = ceil(u/2)`.
* `ell = ceil(7 bitlen(192 M^2)/10)`, which is at least `ln(192 M^2)`.
* `sigma2 = 7859/90000 = p0(1 - p0)`.
* `Delta` = the least integer `D >= 1` with `D^2 >= 2 ell (sigma2 L + D/3)`.
* `tau_W(L) = ceil(450 Delta/196) = ceil(2 Delta/lambda^2)`.

[numerical, verifier [A]] Some values:

| `L` | 400 | 1000 | 4000 | `10^4` | `10^6` |
| --- | --- | --- | --- | --- | --- |
| `tau_W(L)` | 131 | 200 | 389 | 623 | 6615 |
| `2L/5 - 1` (`W_R1` scale) | 159 | 399 | 1599 | 3999 | 399999 |
| `tau_0(L)` (sepgen) | 90 | 147 | 308 | 503 | 5922 |

[proved] `tau_W(L) <= 2L/5 - 1` for every `L >= 303`. The verifier checks this exhaustively for `303 <= L <= 10^6`; it fails at `L = 302` and first holds at `285`. For `L >= 10^6` it follows from the chain `M <= L^2`, `192 M^2 <= L^5`, `ell <= 4 log2 L` and `tau_W <= 2.296((8/3) log2 L + sqrt(0.6987 L log2 L) + 1) + 1 <= 2L/5 - 1`, checked at `10^6` with monotone terms. Asymptotically `tau_W(L) = (1.36 + o(1)) sqrt(L ln L)`, convergence is slow (`1.59` at `L = 10^12`), and `tau_W/tau_0 <= 1.5` at the grid points `L = 400..10^12` [numerical].

**Algorithm `WSEP`** (inputs `n`, `L`, `u`, reads; no `B`, no `h`).

0. *Guard.* If `u < 3` or `n < g M H` (saturating products), output `A^L`.
1. *Blocks.* For `j = 1..g`, block `j` is the reads `(j-1)M + 1 .. jM`. On each block:
   * (a) *Leader pass.* Keep a list of seeds, at most `H` of them. For each read `R` in order, compute `Hamming(R, sigma)` for every seed `sigma`. If some seed has `300 Hamming <= 29L + 300 Delta`, that is, `Hamming <= theta := p0 L + Delta`, assign `R` to the least such minimiser. Otherwise make `R` a new seed. If `H` seeds already exist, the block outputs ⊥.
   * (b) *Majority.* For each seed, take the per-position plurality of its assigned reads (ties broken by `A < C < G < T`).
   * (c) *Assembly.* Let `r` be the number of seeds. If `r <= L` or two majority words coincide, output ⊥. Otherwise, for each word `w` look for the unique word `w'` with `w'[0..L-2] = w[1..L-1]`. If every word has exactly one successor and the successor map is one cycle of length `r`, the block word is the first letters along the cycle, put in canonical (least) rotation. Otherwise output ⊥.
2. *Vote.* Take the Boyer–Moore majority of the `g` block outputs. If it occurs more than `g/2` times and is not ⊥, output it; otherwise output `A^L`.

**Theorem WS.** [proved] `WSEP` satisfies (B1) and (B3): it runs in worst-case `O(nL)` word-RAM work on every input. Let `L >= 2`, and let `S` be a circular word of length `h` with `L < h < 2L` and `dmin(S) >= tau_W(L)`. Then `S in C_506(L)`. For every integer `u >= 3` and every `n >= g M H`, `WSEP` outputs a rotation of `S` with probability at least `1 - 2^-u`. In particular `WSEP` is raw-complete on

```
H_WS(L) = { S in C_506(L) : L < |S| < 2L, dmin(S) >= tau_W(L) }
```

with `c_WS = 6 x 10^6` for every `L >= 2` (`7 x 10^4` for `L >= 400`).

*Proof.* **Membership.** `tau_W >= 2`, so the `(L-1)`-windows of `S` are pairwise distinct: two equal ones would be prefixes of windows at Hamming distance at most 1. So the de Bruijn graph of `S` on `(L-1)`-windows is one simple cycle of length `h`. Its only Eulerian circuit spells `S`, which gives a singleton fibre. `S` is primitive, because a period `p < h` would give `W_x = W_{x+p}`. Verifier [E] checks these statements by brute force on small words.

**One block.** Condition on the start positions of the block's `M` reads. The noise is independent across reads and positions.

* (E1) *Every pair of reads is classified correctly.* For two reads of the same window, the Hamming distance is a sum of `L` independent Bernoulli(`p0`) variables. For reads of windows at distance `d >= tau_W`, it is a sum of `L - d` Bernoulli(`p0`) and `d` Bernoulli(`q1`) variables, with mean `p0 L + lambda^2 d >= p0 L + 2 Delta`; the per-position variances are at most `sigma2`, since `q1(1 - q1) < p0(1 - p0)`. By Bernstein's inequality, each pair falls on the wrong side of `theta` with probability at most `exp(-Delta^2/(2(sigma2 L + Delta/3))) <= e^{-ell} <= 1/(192 M^2)`. The union over at most `M^2/2` pairs is at most `1/384`.

  On (E1), the leader pass makes exactly one seed per window that appears in the block. The first read of a window is more than `theta` away from every other window's seed, and every later read of it is within `theta` of its own seed only. So the cap `H > h` is never reached, and each cluster is exactly the set of the block's reads from one window.
* (E2) *Every window gets at least `m1/2` reads.* Each window gets `Bin(M, 1/h)` reads, with mean above `M/H = m1`. By the multiplicative Chernoff bound, a window gets fewer than half the mean with probability at most `e^{-m1/8}`. The union over `h < H` windows is at most `H e^{-m1/8} <= 1/192`, because `m1 >= 8 ln(192 H)`.
* (E3) *Every plurality is right.* Given (E2), a plurality of `J >= m1/2` independent reads, each correct with probability `19/20`, is wrong at a position with probability at most `e^{-0.405 J}` (Hoeffding: `2(19/20 - 1/2)^2 = 0.405`). The union over `H L` window-positions is at most `H L e^{-0.2025 m1} <= 1/192`, because `m1 >= 10 ln(384 L^2) >= ln(192 H L)/0.2025`.

On (E1)–(E3) the majority words are exactly `{W_x : x in Z_h}`: `h > L` distinct words. Each has a unique successor `W_{x+1}` (distinct `(L-1)`-prefixes), the successor map is one `h`-cycle, and the block outputs `canon(S)`. The block failure is at most `1/384 + 2/192 = 5/384 < 1/64`.

**Amplification.** The blocks use disjoint reads, so they are independent. The vote fails only if at least `g/2` blocks fail. That has probability at most `2^g (5/384)^{g/2} <= 4^{-g} <= 2^{-u}` (verifier [B], including the exact binomial tails for `u < 400`).

**Work.** Under the guard, the leader passes cost at most `g M H L <= nL`. Majorities cost `O(g M L)`. Distinctness, assembly and canonical rotation cost `O(g H^2 L) <= O(g M H L)`. The vote costs `O(g H^2)`. The parameters cost `O(log(nL))` exact operations, with `Delta` found by a search over integers below `2^{bitlen(ell L) + 1}`. Indices and counters fit in `O(1)` words. The output has length at most `H`.

**Read budget.** Under the promise at any `B >= h > L`, `X5(2)` gives `n >= c N*(B, L, 2^-u) >= c c_B L^3 u`, with `c_B >= 1/52500` ([composition3-promise-506.md](composition3-promise-506.md) §X5 item 2, audited). The guard `n >= g M H = ceil(u/2) m1 4L^2` follows whenever `c >= (8/3) m1/(c_B L)`, using `ceil(u/2)/u <= 2/3`. The right-hand side is largest at `L = 2` (`5.39 x 10^6`) and is at most `6.37 x 10^4` for `L >= 400` (verifier [C], exhaustive for `L <= 10^5`, then on a grid; `m1/L <= 7(log2(384 L^2) + 1)/L`, which decreases; exhaustive below `2 x 10^5`, audit checker [C]). ∎

**Corollary WS-1 (structure of the remainder).** [proved] If `L < h < 2L` and `S notin H_WS(L)`, there are `x` and `s != 0` with `Hamming(W_x, W_{x+s}) < tau_W(L)`. Hence `D(S, s) < tau_W(L) + (h - L)`, since the two windows miss only an arc of `h - L` positions. On `R1` this is a near-period that holds on more than `5/6` of the circle.

**Comparison with the merged classes.** [proved] For `L >= 303`, `H_WS(L) ⊇ W_R1(L) ∩ {h < 2L}` and `H_WS(L) ⊇ W_band(L) ∩ {h < 2L}`. Both have `dmin >= 2L/5 - 1 >= tau_W(L)`.

[numerical: verifier [A], exhaustive] `H_WS(L) ⊇ H_gamma3 ∩ {h < 2L}` for `L = 435` and every `444 <= L <= 10^6`. It fails for `400 <= L <= 443`, `L != 435`; at `L = 400` the tier `8L/25 - 1 = 127` is below `tau_W = 131`.

Class (A) of the separated length certificate is empty for every `h < 9962` (averaging: `sum_{s != 0} D_s <= 3h^2/4`; audit checker [I], verifier [G]). Where it is not empty it satisfies `dmin >= D - (h - L) >= 5 a_h`. So the new class adds members wherever `tau_W <= dmin < 2L/5 - 1`. The bounded-ambiguity class is empty for every `h < 9.6 x 10^5` by the same averaging (audit checker [I], verifier [G]), so the witness below is outside it too; only the marker class is not checked [judgement].

[numerical, verifier [G]] An explicit member outside `W_R1` and outside (A): `L = 1000`, `h = 1100`. Take `u^4` with `u` a seeded random word of length 275, then substitute each letter with probability `1/5` (seed 506). Its window separation is `dmin = 353`, and `200 = tau_W(1000) <= 353 < 399`. It is outside the bounded-ambiguity classes, which are empty at `h = 1100`; its membership in the marker class is not checked [judgement].

### 3.2 Proposition D1 (one-defect words at every length)

**Algorithm `ONEDEF`** (inputs `n`, `L`, `u`, reads).

1. Count the letters `T_x` (`x in {A, C, G, T}`) over all `n` reads.
2. Let `a = argmax T_x` and let `c` be the argmax of `T_x` over `x != a`. Ties are broken by `A < C < G < T`.
3. Compute `h^ = round(56 L n/(60 T_c - nL))` in integer arithmetic.
4. Output `a^{h^ - 1} c` if `L < h^ <= nL` and the denominator is positive; otherwise output `A^L`.

**Proposition D1.** [proved] `ONEDEF` satisfies (B1) and (B3). It is raw-complete on `D1(L) = {a^{h-1}c : a != c, h > L}`, which is a subset of `C_506(L)` by the argument of [r2-open-506.md](r2-open-506.md) Theorem 2.2, with `c_D1 = 10^6`.

*Proof.* For `S = a^{h-1}c`, a read letter equals `x` with probability `1/60 + lambda 1[S_pos = x]`, and positions are uniform. So `E T_x/n = L/60 + lambda L f_x`, with `f_a = (h-1)/h`, `f_c = 1/h` and the other two frequencies zero.

The per-read count `X_r in [0, L]` has variance at most `(19/400) L + lambda^2/4 <= L/5`: the conditional variance given the start, plus the spread of the conditional mean. Let `eps = lambda L/(4h^2)`. Since `h > L`, `eps < lambda/(4L)` and `L/5 + L eps/3 <= 0.24 L`. Bernstein then gives, for each letter, `Pr[|T_x/n - E| >= eps] <= 2 exp(-n lambda^2 L/(7.68 h^4))`. Under the promise `n >= c_D1 c_B h^4 u/L` (`X5(2)`, with `B >= h > L`), the four letters together fail with probability at most `8 exp(-c_D1 c_B lambda^2 u/7.68) <= 2^-u`, because `c_D1 c_B lambda^2/7.68 >= ln 2 + (ln 8)/3` (verifier [J]).

On the good event:

* `a` is the argmax, because its gap to the others is `lambda L (h - 2)/h >> eps`;
* `c` is the argmax among the other three, because its gap is `lambda L/h = 4 h eps > 2 eps`;
* with `x = T_c/n - L/60 = lambda L/h + e` and `|e| < eps`, `lambda L/x = h/(1 + eh/(lambda L))` lies in `(h - 1/4, h + 1/3.5)`, so it rounds to `h`. Verifier [J] checks the rounding exactly at the extremes, and checks that the margin `lambda L/(2h^2)` fails.

The work is one pass over the reads plus `O(1)` operations on `O(log(nL))`-bit integers. The output has length at most `nL`. ∎

This lists the explicit `R2_open` witnesses for every `h in R2`, and every `h > L` beyond `4L/3`. Below `4L/3` the marker branch already covers them. Raw completeness for these words was not on record for `4L/3 <= h`.

### 3.3 Proposition LO-CP (the cheap phase resolves every truth up to `C/R(k)`)

**Proposition LO-CP.** [proved] Let `2 <= k <= 128` be the family size, and let `C >= C_LO(k)` (Proposition LC-K, §3.6; for `k <= 16`, `C >= max(C_LO, 3 x 10^14)` with the merged `C_LO` also suffices). Theorem LO-F at family size `k` holds for every such `C`, because `LOTOUR-F` does not use `C`; in particular it holds at the table's actual constant `C = max(18 max_q c_q + 1, C_LO(k)) >= 18 * 2^4140 + 1`. Let `S in C_506(L)` and `n >= C N*(B, L, delta)` for some `B >= |S|`. If `|S| <= (1 - 10^-6)(1 - 1/C) C/R(k)`, with `R(k) = 4.02/ln 2 + 42 + 6 log2 k = 71.7996 + 6 log2(k/16) <= 89.8`, then in `LOTOUR-F` every candidate `g in C_{|S|}`, not a rotation of `S`, with `|g| <= |S|`, is strongly beaten by `S` in the cheap phase. The failure probability is at most `delta/(8k)` per rival. So `S` is resolved. This is a new sufficient condition for resolution: item (d) of LO-F(3), proved by the cheap-phase completeness step of LO-F(2)'s proof applied to every rival.

*Proof.* The cheap phase compares the pair on `m' = floor(n_2/|S|)` reads, at threshold `eta_c = 1 + ln(64k/delta)` with rounding `|Lambda^ - Lambda| <= 1` (LO §4.2 step 1). By LO Lemma 2(b), failure has probability at most `exp((eta_c + 1)/2 - m' D_B)`. This is at most `delta/(8k)` once `m' D_B >= (eta_c + 1.01)/2 + ln(8k/delta)`; the `0.01` covers the grid rounding of `eta_c`.

Lemma 2(c) of LO, which is Lemma LC in the class `C_{|S|}` through `N*(|S|) <= N*(B)`, gives `n_2 D_B >= (1 - 1/C) C (t - 2) ln 2/4`, as in Lemma BUD of [subsampled-exact-contest-506.md](subsampled-exact-contest-506.md). Also `m' >= (1 - 10^-6) n_2/|S|`, because `|S|/n_2 <= 10^-6` by `X5(2)` at `|S| > L` and `X5(4)` at `|S| = L` (verifier [H]; the slack only improves as `C` grows). The resulting condition is `|S| <= (1 - 10^-6)(1 - 1/C) C/R_k(t)` with

```
R_k(t) = 4((eta_c + 1.01)/2 + ln(8k) + t ln 2)/((t - 2) ln 2) = 4(c_k + 1.5 t ln 2)/((t - 2) ln 2),
c_k = 1.005 + (1/2) ln(64k) + ln(8k).
```

`c_k > 0`, so the `t`-derivative of `R_k` has the sign of `-(c_k + 3 ln 2) < 0`, and `sup_{t >= 3} R_k = R_k(3) = 4 c_k/ln 2 + 18 = 4.02/ln 2 + 42 + 6 log2 k =: R(k)`. That is `71.7996` at `k = 16`, `77.7996`, `83.7996` and `89.7996` at `k = 32, 64, 128`, and at most `89.8` for every `k <= 128` (verifier [H], exact rational brackets of `ln`). ∎

This is Corollary CP of the subsampled note, moved to the length-ordered rule with `B := |S|` and target `delta/(8k)`. At `k = 16` the range moves from `C/71.6` to `C/71.8`; at the map's `k = 35` it is `C/78.6`, and `C/89.8` covers every `k <= 128`. Values: `4.178 x 10^12` at `k <= 16`, `C = 3 x 10^14`; `2.49 x 10^13` at `k <= 128`, `C = C_LO(128) = 2.24 x 10^15`.

### 3.4 Corollary BL-τ0 (end-to-end closure at `|S| = L` for `tau_0`-separated truths)

**Corollary BL-τ0.** [proved, composition of audited results] Let the family of `LOTOUR-F` contain the separated generator of [sepgen-506.md](sepgen-506.md) Theorem 4.1. Then for every `L >= 2`, every `S in C_506(L)` with `|S| = L` and `D(S) >= tau_0(L)`, every `B >= L` and every `n >= C N*(B, L, delta)`, with family size `k <= 128` and `C >= max(C_LO(k), 18 x 10^11 + 1, 18 max_q c_q + 1)`, `LOTOUR-F` outputs a rotation of `S` with probability at least `1 - delta`, in worst-case `O(k^2 nL)` work.

*Proof.* The first half: sepgen at `u = ti + 1`, with `N*(L) <= N*(B)`, puts `S` in `G` with probability at least `1 - delta/2`. The second half: `tau_0 >= tau_*` (§0: proved for `L >= 10^5`, exhaustive below; verifier [K], audit checker [K]), so `S` is `tau_*`-separated and LO-F(3)(c) applies, with `m_1` and the SEP guard at this `k` (§3.6, step 4). So `S` is resolved, and LO-F(2) at family size `k` (Proposition LC-K) concludes. ∎

**Corollary LIST-END.** [proved, from Proposition LO-CP and Theorem LO-F(2)] For every truth `S` that is listed by a family `F` of raw-complete branches, with `|F| <= 128` and `|S| <= (1 - 10^-6)(1 - 1/C) C/R(|F|)` (so in particular `|S| <= (1 - 10^-6)(1 - 1/C) C/89.8`), at `C >= C_LO(|F|)`, `LOTOUR-F` run with `F` outputs a rotation of `S` with probability at least `1 - delta` at `n >= C N*`, in worst-case `O(k^2 nL)` work. So below `2.49 x 10^13` letters (at `C = C_LO(128)`; `4.178 x 10^12` at `k <= 16`, `C = 3 x 10^14`; more at a larger `C`), the length-blind `O(nL)` target **is** list completeness. Corollary BL-τ0 is the one closure here that holds at every `L`.

### 3.5 The obstruction on the remaining near-full regime

[judgement, with the cited finite evidence] The leader test compares two noisy reads. Its noise has standard deviation about `sqrt(sigma2 L)`, and it must be reliable over about `M^2 = Theta(L^2 log^2 L)` pairs. So it cannot separate windows at distance `d = o(sqrt(L log L))`. At `h = L` the same mean/variance gap defeats anchor-Hamming at `tau_*`, as the Sidon-defect family of [sepgen-506.md](sepgen-506.md) §3 shows. The Sidon construction transfers to `L < h < 2L` with all defects inside one window.

Scale is not the obstruction. Against a **clean** reference window, the comparison of two windows depends only on their `d` differing positions. So `d >= c ln(#pairs)` would suffice: the `tau_*` scale. What is missing is a way to get clean references from noisy reads when windows are only `tau_*`-separated: a bootstrap from noisy to clean. A read misassigned between near-twin windows `W_x`, `W_{x+s}` corrupts the plurality exactly on their differing positions. This is the same obstruction at `h = L` (sepgen packet (a)) and at `L < h < 2L`.

### 3.6 Proposition LC-K (Theorem LO-F at family size `k <= 128`; repair R-LC-1)

**Family count.** [proved, by counting the rows of §2.1; verifier [M]] The fast branches of §2.1 are `SHORT`, `G*`, sepgen, `V`, `ACAG`, `ANCHOR`, `out12`, `out_inv16`, `out_eu16`, the `k`-mer decoder, folding, the bounded-rotation-ambiguity generator for `Q = 2, ..., 6` (five branches), `B_R1*`, the separated length certificate, the bounded-ambiguity length certificate for `Q = 1, ..., 6` (six branches), the markers, `WSEP`, `B*`, `B_gamma3`, `ONEDEF` and the monotone lap: 30 branches that do not depend on a schedule. The `R3` rows add one extended branch: `out_7^{(Q7)}` with its four arms, at one fixed design value `Q7`. One value suffices, because `H7^Q` is nondecreasing in `Q` (`(C_Q)` implies `(C_{Q+1})`, [x7-q3-506.md](x7-q3-506.md) §2) and the arms are added inside the same branch ([x7-residual-506.md](x7-residual-506.md) Theorem 2.5, [x7-tail-506.md](x7-tail-506.md) §1). So that branch is raw-complete on `H7^Q` and on the arm classes for every `Q <= Q7`, with the constant at `Q7`. The arms' home conditions involve `Q` only through the old-arm clause `(C_Q)` and through the branch's read count, which the constant at `Q7` pays; for the multi-cycle class `H7M^Q` of [x7-multi-506.md](x7-multi-506.md) Definition 3.1, whose guards are read at the given `n`, this monotonicity in `Q` is [judgement]. Counting the branch and its four arms as five branches (an over-count), `k = 35` for every fixed `Q7`. The map takes `Q7 = 19`. A larger fixed `Q7` costs no further branch and only a larger absolute `c_q`: for `Q7 <= 1021`, `125 c_eff <= 2^4148` ([x7-q3-506.md](x7-q3-506.md) Theorem 5.1, [x7-residual-506.md](x7-residual-506.md) Theorem 2.5). Every constant below increases with `k`, so a smaller count only helps. Notes merged after this map add branches: `TWIN` and `TWIN0` of [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md) give `k = 37`, well within `128`.

**Definitions.** For `k >= 2` let

* `a_c(k) = (1.005 + (1/2) ln(64k) + ln(8k))/3 + (3/2) ln 2`, the cheap-phase requirement per unit of `t`, and `a*(k) = max(4.52, a_c(k))`. Exactly, `a_c(k) <= 4.52` iff `k <= 33`, `a_c(16) <= 4.148` and `a_c(128) <= 5.188`;
* `kappa_k` the near-twin constant defined by `C c_B kappa_k = 4 a*(k)`. For `k <= 33` this is the merged `kappa = 18.08/(C c_B)` of [tournament-bgl-506.md](tournament-bgl-506.md);
* `R(k) = 4.02/ln 2 + 42 + 6 log2 k` (§3.3);
* `C_SEP(k) = sup_{t >= 3} 2 ceil(ln(8k/delta)/0.0162)/(10^-8 t)`. It is at most `2.9 x 10^10` for `k <= 16` (the merged SEP guard) and at most `3.72 x 10^10` for `k <= 128`;
* `C_LO(k) = max(3 x 10^14 a*(k)/4.52, 17500 k K_M, C_SEP(k), R(k), 52 + 4 log2 k, R_3b(k))`, with `R_3b(k) = 4(ln 64k + 1 + 2 ln 8k)/ln 2 + 36` (`137.8` at `k = 16`, `173.8` at `k = 128`; step 7), where `K_M` is the membership constant of Lemma M of [tournament-bgl-506.md](tournament-bgl-506.md), which is not quantified there.

[proved, exact rationals, verifier [M]] At `K_M = 10^9`, `C_LO(k) = 3 x 10^14` for `k <= 17`, and `C_LO(k) = 1.75 x 10^13 k` for `18 <= k <= 128`: `6.125 x 10^14` at the map's `k = 35` and `2.24 x 10^15` at `k = 128`. The first term is at most `3.443 x 10^14` for `k <= 128`, so at `K_M = 10^9` the guard term is the one that grows. This is the smallest constant that the steps below allow on the record. Each of the six terms is one step's requirement; the last four are far below the first. The first term also carries the requirements of the merged LO-F and the `C`-proportional thresholds of the menu items (R-LK-2), which the record checks at `C c_B = 5.716 x 10^9` (`C = 3 x 10^14`) and which only get easier as `C` grows, and it keeps every merged numerical bound on `kappa`.

**Proposition LC-K.** [proved] Let `2 <= k <= 128`, and let `LOTOUR-F` run with a family of `k` branches. Its code is unchanged. It uses `k` in `eta_c = 1 + ln(64k/delta)`, in `theta = ln(64k/delta)`, in the Type C check against `ln(8k/delta)`, in `m_1` and in the guards, and it does not use `C`. Then Theorem LO-F (items 1–3) holds at every `C >= C_LO(k)`, with two changes: a near-twin at scale `|S|` is defined with `kappa_k` in place of `kappa`, and the menu targets `delta/(8k)` are read at this `k`. The error budget is at most `0.920 delta` (`0.904 delta` without step 3b). Proposition LO-CP (§3.3), Corollary BL-τ0 and Corollary LIST-END hold at family size `k` with the same `C`. Since `C_LO(k)` is far below `18 max_q c_q + 1` for the table's family (for every `K_M <= 2^4123`), the family's constant `C = max(18 max_q c_q + 1, C_LO(k))` does not change.

*Proof.* Read the proof of Theorem LO-F ([length-ordered-tournament-506.md](length-ordered-tournament-506.md) §4.2) step by step. Only the following steps depend on `k`.

1. *Budget.* Each rival has five soundness events: the cheap and table wins (`e^{1 - eta_c} = delta/(64k)` each), the step-3b win (`delta/(64k)`, Lemma TS with `theta = ln(64k/delta)`), the menu win (`delta/(8k)`, by the run-time check), and the exact win (`1/Q`). `Q = 2^{s+10}` does not depend on `k`, so `1/Q <= delta/1024`. That is at most `delta/(64k)` only for `k <= 16`, and the merged budget used `delta/(64k)`. With `delta/1024` the budget is `1/2 + (k-1)(3/(64k) + 1/1024 + 1/(8k)) + (k-1)/(8k) + (k-1)/(16k^2)`. It increases in `k`. It equals the merged `0.7966` at `k = 16` and `0.9191` at `k = 128`, and it stays at most `1` exactly up to `k = 210` (verifier [M], exact).
2. *Cheap phase.* Against a rival that is not a near-twin at scale `|S|`, completeness needs `m' D_B >= (eta_c + 1.01)/2 + ln(8k/delta) = 1.005 + (1/2) ln(64k/delta) + ln(8k/delta)`. The `0.01` covers the grid rounding of `eta_c`, as in §3.3. The right side is at most `a_c(k) t` for every `t >= 3`, because its constant part is positive. TOUR2's computation at `B := |S|` gives `m' >= (C c_B/4) |S|^3 t/L` (it needs only `C c_B >= 16/3`). Such a rival has `D_B >= kappa_k L/|S|^3`, so `m' D_B >= a*(k) t >= a_c(k) t`. The merged proof has `4.52` in place of `a*(k)`, and that fails for `k >= 34`. Because `C >= 3 x 10^14 a*(k)/4.52`, `kappa_k <= 18.08/(3 x 10^14 c_B) < 3.2 x 10^-9`, which is the merged value at `C = 3 x 10^14`. So every merged statement that uses a bound on `kappa` still holds: Corollary 1 of [near-twin-narrow-506.md](near-twin-narrow-506.md) (`kappa < 98/225`), the step-3b abort argument (`7 sqrt(2 kappa) <= 10^-3`) and the DP abort argument. The near-twins at scale `|S|` are a subset of the merged ones at `C = 3 x 10^14`.
3. *Per-candidate Guard M.* `S` passes it at `|S| > L` when `nL >= C c_B |S|^4 t >= K_M k |S|^4` (by `X5(2)` at `B := |S|`), that is, when `3 C c_B >= K_M k`. With `c_B >= 1/52500` this holds for `C >= 17500 k K_M`. At `k = 16` this is the merged guard term, `2.80 x 10^14` at `K_M = 10^9`.
4. *SEP guard at `|S| = L`.* SEP\* runs only if `n >= 2 m_1 L` with `m_1 = ceil(ln(8k/delta)/0.0162)`. Under `X5(3)`, `n >= C 10^-8 L (t + ln L) >= C 10^-8 L t`, which is at least `2 m_1 L` when `C >= C_SEP(k)`.
5. *Tables.* Lemma 2(b), (c), with `n_2 D_B >= C (t - 2) ln 2/4` against the rounded threshold `eta_c`, need `C >= R(k)`. `R(16) = 71.80 <= 72` is the merged requirement.
6. *Exact phase* (used only in the alternative of item 2). As in Theorem LO-P, `C >= 52 + 4 log2 k` (LC-K in §1.1).
7. *Menu items and step 3b.* Their completeness bounds are the cited ones at target `delta/(8k)`, now at this `k`, and "resolved by a menu item" in LO-F(3)(b) is read at this target. The numerical ranges of these items move with `ln(8k/delta)`. For the one-marginal range, `ln(8k/delta) + 1/2 <= a_8(k) t` with `a_8(k) = (ln(8k) + 1/2)/3 + ln 2` (`2.478` at `k = 16`, `3.171` at `k = 128`), so the range is `(49/225) C c_B/(a_8(k) + 0.004)`. That is `5.0 x 10^8` at `k <= 16`, `C = 3 x 10^14`, and `2.9 x 10^9` at `k <= 128`, `C = C_LO(128)`. The DP and step-3b abort terms are at most `exp(-n_2/(3(log2(2|S|) + 1)))` and `exp(-0.11 n_2/|S|)`, with `n_2/|S| > 10^9 t`. Both are far below `delta/(16k^2)` for every `k <= 128`. Step 3b's completeness bound `exp(theta/2 + 1/2 - n_2 D_B/2)`, with `theta = ln(64k/delta)` rounded up, is at most `delta/(8k)` when `n_2 D_B >= ln(64k/delta) + 1 + 2 ln(8k/delta)`, which Lemma 2(c) gives for `C >= R_3b(k)`.
8. *Time.* `O(k^2 nL)` plus the branch calls, as before. Per phase at family size `k`:
   * membership: at most `nL` (per-candidate Guard M);
   * cheap phase: `O(k n_2 L + k^2 n_2)`;
   * tables: `O(k nL + k^2 n_2)`;
   * menu: `O(k^2 B^3)` set-up inside `K_M k B^4 <= nL`, plus `O(k^2 n_2 L)` for the reads;
   * SEP\*: `O(k^2 m_1 L^2) <= O(k^2 nL)`;
   * step 3b: `O(B_n^3 log^4 B_n) = O(nL/(K_M k))` per pair for the structures (the LO note's `O(nL/k^2)` is loose by a factor `k`, harmlessly), so `O(k nL)` in all, plus `8 c_g k^2 n_2 L` for the capped reads;
   * exact phase: capped at `K nL`.

   The constant grows like `k^2` and is absolute for `k <= 128`.

The other steps do not use `k` beyond the per-rival targets above. These are the first half (event `E`, as in Theorem LO-P), Lemma 1 on `U2`, Lemma R's word size and the Type C soundness of the menu. The proof of LO-CP uses only the requirement of step 2, with LO-CP's own read count, and has `R(k)` in place of `71.7996` (§3.3). BL-τ0 uses LO-F(3)(c) with `m_1` at this `k` (step 4). LIST-END is LO-CP together with LO-F(2). ∎

*Menu thresholds at family size `k`.* [proved, exact rationals, audit checker [M] of [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md); verifier [M]] The numerical sufficient conditions behind LO-F(3)(b) move with `ln(8k/delta)`. Each is worst at `t = 3` and monotone in `k`, so the `k = 128` values hold for every `k <= 128`. Theorem G's floor is `G0'(k) = C ln 2/(4((225/98)(3 ln 2 + ln 8k + 1/2) + 1/8))`: `0.0100 C` at `k = 16`, `0.00789 C` at `k = 128`. Corollary A's thresholds are `Q_LC'(k) = C c_A ln 2/(4(3 ln 2 + ln 8k))` (`3.85 x 10^-4 C` and `2.96 x 10^-4 C`) and `Q_B'(k) = C c_B c_A/(2(ln 2 + ln(8k)/3))` (`1.46 x 10^7` at `k = 128`, `C = 3 x 10^14`, linear in `C`). Lemma TP's threshold is `rho_LC'(k) = 4(3 ln 2 + ln 8k + 0.001)/(C ln 2)`: `40.01/C` and `52.01/C`. Corollary CF1's range `m <= 5.2 x 10^6` stays valid for every `k <= 128` and every `C >= C_LO(k)`, and so does `B L > 1.377 x 10^8` of [near-twin-narrow-506.md](near-twin-narrow-506.md) Corollary 2, because `kappa_k` is at most the merged `kappa`. With these values, "resolved by a menu item" in LO-F(3)(b) is read at family size `k`. The map itself uses only LO-CP's range and the one-marginal range (step 7). The `TOUR2_B` bound `(k - 1) delta'' <= delta/8` belongs to the `B`-known tournament and is not used by `LOTOUR-F`.

## 4. Inconsistencies and stale status lines

1. **[blcheap-506.md](blcheap-506.md) status and Epistemic class** say "not independently audited". [blcheap-506-review.md](blcheap-506-review.md) is a PASS with repairs R-BLC-1..4, and the gap map NOTE (2026-12-24, blcheap-506 audit) records it.
2. **[nearpercontest-506.md](nearpercontest-506.md) status (line 4) and Ledger** say "not independently audited" and "no independent audit". [nearpercontest-506-review.md](nearpercontest-506-review.md) is a PASS with repairs R-NPC-1..4, and the gap map NOTE records it.
3. **[sepgen-506.md](sepgen-506.md) §6 and Ledger** say "unaudited". The status line records the audit PASS with repairs R-SEPG-1..5.
4. **[tournament-composition-506.md](tournament-composition-506.md) Ledger** says "Not audited". The status line records the audit (R-TC-1..8).
5. **tournament-composition §4.3 and the gap map NOTE (2026-12-23) on it** say the length-blind version needs `X5(5)`. This is superseded by LO-P. The later gap-map NOTE (2026-12-24, LO) says so, but the earlier NOTE is not marked superseded.
6. **tournament-composition §4.2** lists "`X10'` on the decoder remainder (O4)" as open. Under raw completeness only `NP0(L)` is open there (§2.2). The `tau_0`-separated part is closed by sepgen, which was merged after it.
7. **tournament-composition §1** cites "the `X9'` subclasses listed in [knownb-506.md](knownb-506.md) §3.1". knownb §3.1 lists none explicitly ("several subclasses are h-correct without a certificate"). §2.1 above is the explicit list.
8. **blcheap §5 and nearpercontest §6** give the open `B = L` contest case as near-twins with `D_B < 2.76 x 10^-6`, with no size bound. Corollary CP and `TOUR2'_L` of [subsampled-exact-contest-506.md](subsampled-exact-contest-506.md) settle every same-length pair for `L <= 4.19 x 10^12`. So that subcase is non-empty only beyond that `L`. The gap map NOTE for blcheap ("large-L near-twin band below D_thr(L,t) remains OPEN") does not mention this bound.
9. **Gap map E30** carries the label PROVED-UNAUDITED, while its own `AUDIT-STATUS` quotes "Theorem I16 ... **PASS**" from [x10-decoder-half-audit-506.md](x10-decoder-half-audit-506.md) §0.
10. **Gap map header, §1, dependency tree, Summary and §5 Ledger** date from 2026-12-13. Three problems:
    * the top node `T` is "CONDITIONAL on `X6'`–`X10'` promise certification";
    * the Summary says M2 closes "if O1, O2, O3, O4 and O5 are all proved (each on its full home class, with the certificate interface), or if O7 supplies the `(P-sound)` halves";
    * the Ledger's next packet is "attack the shared `(P-sound)` self-check (O7) first".

    Under TC + LO, O5 and O7 are not needed, O8 is off the head-to-head path, and O1–O4 are completeness-only (§1). A proposed replacement tree is in §5.
11. **Gap map §3 O4 statement** still requires "a `VERIFY_u` certificate". **O3** still says "currently only `(P-complete)` on `W_R1` is proved (E17), with no `(P-sound)`". Both are certificate-era framings. Under raw completeness, O3 is also served by the separated, bounded-ambiguity and marker classes (session-44/45/46, audited partial) and by Theorem WS.
12. **[separated-alignment-506.md](separated-alignment-506.md) §3** says "no selection rule among wrong proposed lengths is proved". This is superseded twice: by [separated-length-certificate-506.md](separated-length-certificate-506.md) (single output on (A)), and by the tournament. The tournament's list-size bound (LC-K) still rules out the `~L/5`-candidate list as stated.
13. **The `R1` overload** (gap map §4 item 9) affects the O3 section itself. Several O3 "progress" paragraphs (`x10-r1-bounded`, `x10-r1-fast`, `x10-r1-pass`) are about the `h = L` word family `R1`, not the near-full regime of O3.

## 5. Proposed replacement dependency tree (head-to-head route)

```
- M2 target T, length-blind O(nL)                         [CONDITIONAL on LC + FC]
  - Theorem LO-P (polynomial time, length-blind)           [PROVED-AUDITED]
  - Theorem LO-F (O(nL) on resolved truths, k <= 16)       [PROVED-AUDITED]
  - LC: list completeness on C_506(L)                      [OPEN]
    - L < 400 (SHORT), R4 (G*)                             [PROVED-AUDITED]
    - LC-O4 (R0): NP0(L) minus near-periodic/rigid rows    [OPEN]
      - tau_0-separated (sepgen)                           [PROVED-AUDITED]
      - bounded rotation ambiguity, 2 <= Q <= 6            [PROVED-AUDITED]
    - LC-O3 (R1): {dmin < tau_W} minus listed rows         [OPEN]
      - dmin >= tau_W, L < h < 2L (Theorem WS)             [PROVED-AUDITED]
    - LC-O2 (R2): R2_open minus H_WS, D1, markers          [OPEN]
      - D1 (Proposition D1)                                [PROVED-AUDITED]
    - LC-O1 (R3): Res400 and the tail Q > Q7 (any fixed Q7: one branch)  [OPEN]
    - LC-K: absolute family size (LO-P: k <= 128; LO-F/LO-CP: k <= 16 audited,
      k <= 128 by Proposition LC-K; map family k = 35, 37 with TWIN, TWIN0)
      [PROVED-AUDITED: LO-P and k <= 16 as merged; LO-F at 16 < k <= 128 by LC-K, audited PASS with repairs R-LK-1..R-LK-6]
  - FC: every listed truth resolved                        [OPEN]
    - |S| <= C/71.8 at k <= 16 (Proposition LO-CP)         [PROVED-AUDITED]
    - |S| <= C/89.8 at k <= 128 (LO-CP with LC-K)          [PROVED-AUDITED, LC-K audit]
    - |S| = L, tau_*-separated (SEP*)                      [PROVED-AUDITED]
    - L <= 5.0 x 10^8 at k <= 16; 2.9 x 10^9 at k <= 128, C = C_LO(128) (menu, R-LO-5)
      [PROVED-AUDITED, imported; threshold numerical]
  - not needed: O5 (E23), O7 (E27), O8 (E08), E20, E21, E26, E40-E43, X1' (E03) as a schedule, X3' (E05); the (P-sound) halves in E12, E31, E33, E35, E37
```

## 6. Verifier

[verify_506_list_completeness_map.py](verify_506_list_completeness_map.py) (standard library, `python3 -I`) prints `OK: 1269382 checks passed (...)` in about 9 s, with the computed `R(16) = 71.7996`, `max_{k <= 128} R(k) = 89.7996`, `k_map = 35` (`37` with `TWIN`, `TWIN0`) and the LO-F budget `0.9191` at `k = 128` in its last line. `--mutate` makes every block fail (`13/13`) and exits 1. It also checks that every relative link of this note resolves in `docs/research/` when the repository clone is next to it, or when the script sits in `docs/research/` (block [L]). Its blocks:

* **[A]** `tau_W(L)`: the Bernstein condition and minimality of `Delta` in exact integers, the cross margin `lambda^2 tau_W >= 2 Delta`, `ell >= ln(192 M^2)`, the crossover (holds for every `303 <= L <= 10^6`, fails at 302, first at 285), the large-`L` chain, the table, `tau_W/tau_0`, the `H_gamma3` tiers (tiers B and C for `1000 <= L <= 10^6`; tier A fails exactly on `400 <= L <= 443`, `L != 435`) and the `filtered-spectrum` scale.
* **[B]** `m1` against `10 ln(384 L^2)` and `8 ln(384 L)`, the (E2)/(E3) union bounds, the block budget `5/384 <= 1/64`, the amplification `(2 sqrt p)^g <= 2^-u` (also by exact binomial tails), and a Chernoff spot check.
* **[C]** The read constant `c_WS = 6 x 10^6` (`7 x 10^4` at `L >= 400`) and `ceil(u/2)/u <= 2/3`.
* **[D]** The Bernstein bound against exact binomial and Poisson-binomial tails (`L <= 320`), and the channel identities `p0`, `q1`, `q1 - p0 = lambda^2`.
* **[E]** Brute force over all binary words with `h <= 11` and all DNA words with `h <= 7`, `L <= 5`: `dmin >= 2` implies primitive, a singleton fibre and a unique successor (a cyclic shift). Also `dmin >= D - (h - L)` on random words.
* **[F]** A pipeline sanity run of `WSEP`'s leader, majority and assembly steps on six random words at `L = 60` [numerical; the threshold uses the word's own `dmin`, so this checks the code path, not the theorem].
* **[G]** The explicit member at `L = 1000`, `h = 1100`; the averaging identity `sum_{s != 0} D_s = h^2 - sum_a c_a^2` on random words; emptiness of class (A) for `h < 9962` (exact first value), of the bounded-ambiguity classes for `h < 9.6 x 10^5` (`Q = 1` exhaustively, `Q >= 2` by domination), and of the bounded-rotation-ambiguity classes for `L < 22666` (exact first values for `Q = 2, ..., 6`, divisor-aware); `C_2 = 237568`, `A_2 = 34`, `A_1 = 26`; and `5 a_1 >= tau_0(L)` (exhaustive to `2 x 10^5`, grid to `10^18`).
* **[H]** `R(k)` for every `2 <= k <= 128` with rational brackets of `ln` (width below `10^-40`): the closed form `4.02/ln 2 + 42 + 6 log2 k`, `R(k) <= 89.8`, the values at `k = 16, 32, 64, 128`, `R(16) <= 71.8` and agreement with a `t`-grid at `k = 16`; the ranges `4.178 x 10^12` (`k <= 16`, `C = 3 x 10^14`) and `2.494 x 10^13` (`k <= 128`, `C = 2.24 x 10^15`); the `10^-6` slack.
* **[I]** The LO-P second-half suprema `52 + 4 log2 k` (`56, ..., 80` at `k = 2, ..., 128`), exact rationals per integer interval, not attained (the value at `t = 3` is smaller); the bound `80` for every `k <= 128`; the budget for `k <= 128`, which fails at `k = 130`.
* **[J]** The D1 constant, the variance proxy, and the rounding lemma in exact arithmetic.
* **[K]** `tau_0 >= tau_*`: exhaustive for `2 <= L <= 10^5`, and the analytic step beyond.
* **[L]** Every relative link of this note resolves in `docs/research/` (93 links).
* **[M]** Proposition LC-K in exact arithmetic: the LO-F budget for every `k <= 128` (increasing, `<= 0.9191`, `<= 1` exactly up to `k = 210`, `> 1` on `211..999`), that `1/Q <= delta/(64k)` holds only for `k <= 16`, `a_c(k) <= 4.52` iff `k <= 33` (upper brackets for `k <= 33`, lower brackets for `34 <= k <= 128`), the cheap requirement on a `t`-grid, the merged uses of `kappa` at `kappa_k <= 18.08 x 52500/(3 x 10^14)` (`< 98/225`, `7 sqrt(2 kappa) <= 10^-3`, Theorem A's `(16/3) sqrt(2 kappa) <= 4.25 x 10^-4`, the DP factor at `B = 3`, `B L > 1.377 x 10^8` at the exact `c_B`), the guard identity `17500 = 52500/3` and Guard M at the exact `c_B = ln 2/(684 v5)`, the SEP guard and its lower side `C_SEP(128) >= 3.71 x 10^10`, `R_3b(k) <= 174` above `R(k)` and `52 + 4 log2 k`, `C_LO(k)` at `K_M = 10^9` for every `k <= 128` (and `6.125 x 10^14` at `k = 35`), the abort exponents, the one-marginal ranges `5.0 x 10^8` and `2.9 x 10^9`, `K(L) > 2.494 x 10^13` exactly from `L = 906` (to `1000`, `K` increasing, with an exact upper end for the search), the family count computed from the §2.1 table (`k = 35` for every fixed `Q7`, `37` with `TWIN`, `TWIN0`) with `(C_Q) => (C_{Q+1})` exhaustively on small cases, the menu thresholds of §3.6 at `k = 16` and `k = 128` (`c_A`, `G0'`, `Q_LC'`, `Q_B'`, `rho_LC'`, monotone in `k`), Corollary CF1's range for every `k <= 128`, and the list-size limits (LO-P total budget `<= 1` exactly up to `k = 385`, split `< 1/4` failing from `130`).

Not checked: the merged theorems imported in §2 (by reading), the probabilistic steps of Theorem WS beyond the Bernstein spot checks, Proposition D1's Bernstein step, `WSEP` at its own threshold `theta = p0 L + Delta` on a member (see the audit checker [D]), and the reading of LO-F's proof behind Proposition LC-K (which steps depend on `k`; re-derived independently by the LC-K audit).

## Audit

Independent audit: [list-completeness-map-506-review.md](list-completeness-map-506-review.md), verdict **PASS with repairs R-LC-1..R-LC-12** (Theorem WS and Proposition D1 correct; Proposition LO-CP and Corollaries BL-τ0 and LIST-END correct for `k <= 16`; the stale-line list accurate), audit checker [verify_506_list_completeness_map_audit.py](verify_506_list_completeness_map_audit.py). All repairs are applied above:

* **R-LC-1 (major; family size).** The review's text would have relabelled the fast results "`k <= 16` only, open beyond". Instead the `k`-dependence of Theorem LO-F was re-derived. Proposition LC-K (new §3.6) proves LO-F, LO-CP, BL-τ0 and LIST-END for every `k <= 128`. It counts the table's fast branches (`k = 125` with the `R3` schedule `Q <= 19`; corrected to `k = 35` by R-LK-1 below). It finds the one place where the merged LO-F proof silently used `k <= 16`, the exact-phase soundness `1/Q <= delta/(64k)`, and replaces it by `delta/1024`, so the budget is `<= 0.920 delta`. It moves the near-twin constant to `C c_B kappa_k = 4 max(4.52, a_c(k))`, since the merged cheap requirement `4.52 t` fails from `k = 34` on. It states the contest constant `C_LO(k)`, `1.75 x 10^13 k` for `18 <= k <= 128` at `K_M = 10^9`. Proposition LO-CP is restated for `k <= 128` with `R(k) = 71.7996 + 6 log2(k/16) <= 89.8`; LC-K in §1.1, the plain-words summary, §2.2, §2.6, Corollaries BL-τ0 and LIST-END, the tree and the Ledger use it. Nothing in the map's argument stays at `k <= 16`; the merged menu thresholds are recomputed at family size `k` in §3.6 (R-LK-2 below). Verifier blocks [H], [I] and [M] check the constants.
* **R-LC-2 (moderate).** The tree's "not needed" line is the review's text (E22 and the strip half of E35 removed); the §1.2 table's first row names only the (P-sound) half of E35.
* **R-LC-3 (moderate).** §2.6's false closing sentence is replaced by the review's text, with the ranges of R-LC-1 (`2.49 x 10^13`; one-marginal range `2.9 x 10^9`; `K(L) > 2.49 x 10^13` from `L = 906`, verifier [M]) in place of the `k <= 16` values (`4.17 x 10^12`, `5.0 x 10^8`, `L >= 842`).
* **R-LC-4 (low).** The `L <= 5.0 x 10^8` statement carries one label in §2.6 and the tree ([proved, imported], threshold numerical) and is removed from the Ledger's [judgement] list; its `k <= 128` value is numerical, verifier [M].
* **R-LC-5 (low).** §3.3 states LO-CP for every `C >= C_LO(k)`, including the table's actual `C >= 18 * 2^4140 + 1`, because `LOTOUR-F` does not use `C`; §2.6 and §3.3 give the range as `(1 - 10^-6)(1 - 1/C) C/R(k)`, growing with `C`; LO-CP is named as the new sufficient condition LO-F(3)(d). §1.1 states the family's `C`.
* **R-LC-6 (low).** The comparison paragraph of §3.1 is split; the `H_gamma3` sentence is the review's (`L = 435` and `444 <= L <= 10^6`; fails on `400..443` except `435`), and verifier [A] now checks tier A exactly.
* **R-LC-7 (low).** Class (A) is empty for `h < 9962` and the bounded-ambiguity classes for `h < 9.6 x 10^5` (averaging), in §2.1 and §3.1; the witness is outside the bounded-ambiguity classes; verifier [G] checks both.
* **R-LC-8 (low).** `SHORT` cites Theorems 2.5–2.6; the folding row states the audited home class; the `W_band` row gives `215040000` (`B*`).
* **R-LC-9 (low).** §0 states `tau_0 >= tau_*` as proved for `L >= 10^5` with the analytic step, exhaustive below (verifier [K] now exhaustive to `10^5`); §3.1 bounds `m1/L` by its decreasing envelope.
* **R-LC-10 (low).** §2.2: "not listed except by the rigid and near-periodic rows of §2.1".
* **R-LC-11 (low).** The plain-words sentence is the review's.
* **R-LC-12 (low).** The verifier's last line prints the computed `R(16)` and `max R(k)`; the `0.6993` comment reads `0.6987`; block [I] is exact (suprema `52 + 4 log2 k`, not attained); block [H] checks `R(k)` for every `k <= 128`, including `77.80, 83.80, 89.80`; §6 lists `WSEP` at its own threshold as not checked (audit checker [D]).

Also repaired, after a later note found the gap: the `R0` rows lacked the audited full-length bounded-rotation-ambiguity generator of [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md). It is now a row of §2.1 (`2 <= Q <= 6`, `c_q = 3 x 10^8 (C_Q + 1)`, empty for `L < 22666`, with `Q = 1` inside the sepgen row) and part of the family count; the `R0` open row subtracts it, and verifier [G] checks its constants and its emptiness.

Audit checker: two changes, both recorded here. (i) Block [P] tested the finding R-LC-2 against this note's text ("the tree says `E20-E23`, which includes E22"). After the repair it tests that the "not needed" line names neither `E22` nor `E20-E23` and names `E20, E21` (the gap-map facts it checks, E22 OPEN and E35's strip half, are unchanged). (ii) Its default merged-note directory falls back to the script's own directory when `repo/docs/research` is not next to it, so blocks [P] and [Q] also run in `docs/research/`. No other repair changes a claim that it tests: its [G], [H], [J] and [L] blocks check the arithmetic behind the findings (for example that `71.8` fails at `k > 16`), which stays true. It prints `OK: 814264 checks passed`, and `--mutate` fails all 14 blocks (`14/14`, exit 1).

### Audit of Proposition LC-K

Independent audit of §3.6 and its uses: [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md), verdict **PASS with repairs R-LK-1..R-LK-6** (Proposition LC-K correct; every place where `k` enters Theorem LO-F re-derived at a symbolic `k`, and the constants hold exactly; Proposition LO-CP and Corollaries BL-τ0 and LIST-END follow at `k <= 128`; enlarging `C` breaks no merged inequality), audit checker [verify_506_lc_k_audit.py](verify_506_lc_k_audit.py). All repairs are applied above:

* **R-LK-1 (moderate; family count).** `H7^Q` is nondecreasing in `Q` and the arms sit inside the same extended branch, so one branch `out_7^{(Q7)}` at one fixed `Q7` covers every `Q <= Q7`: the family is `k = 35` for every fixed `Q7` (`37` with `TWIN`, `TWIN0` of [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md)), not `125`, and "`Q7 = 19` is the largest schedule with `k <= 128`" is withdrawn. §3.6's family count is the review's text, with the arms' monotonicity in the multi-cycle class `H7M^Q` marked [judgement]. The §2.1 `R3` rows, the open `R3` row and the family note, §1.1, the status line, the plain-words summary, §3.3 (`k = 35` gives `C/78.6`), the `C_LO` values (`6.125 x 10^14` at `k = 35`), the tree and the Ledger use it. Verifier [M] computes the count from a table of the §2.1 rows and checks `(C_Q) => (C_{Q+1})` exhaustively on small cases.
* **R-LK-2 (low).** The paragraph "What stays at `k <= 16`" is replaced by the menu thresholds at family size `k` (Theorem G floor `0.00789 C`, Corollary A `2.96 x 10^-4 C` and `1.46 x 10^7`, Lemma TP `52.01/C` at `k = 128`; `3.85 x 10^-4 C` at `k = 16`), with Corollary CF1's `m <= 5.2 x 10^6` and `B L > 1.377 x 10^8` still valid; verifier [M] checks them.
* **R-LK-3 (low).** `C_LO(k)` gains step 3b's own term `R_3b(k)` (`137.8` at `k = 16`, `173.8` at `k = 128`), step 7 derives it, the sentence on the terms names the menu thresholds, and the last sentence of the proposition carries the caveat `K_M <= 2^4123`. No value of `C_LO(k)` changes.
* **R-LK-4 (low).** §1.1 gives the binding reason for excluding lists that grow with `L`: with the code unchanged, LO-F's budget exceeds `delta` from `k = 211` and LO-P's from `k = 386` (split from `130`) at every `C`; verifier [M] and [I] check it.
* **R-LK-5 (low).** Step 8 gives the time per phase; step 3b's structures cost `O(nL/(K_M k))` per pair, so `O(k nL)` in all.
* **R-LK-6 (low).** Verifier [M]: the count from the table, the lower bracket of `a_c(34)`, the merged uses of `kappa` in place of an identity, `R_3b`, the menu thresholds, CF1, Guard M at the exact `c_B`, the lower side of `C_SEP`, and an exact upper end in the search for `K(L)`; §6 describes them.

The verifier now prints `OK: 1269382 checks passed`, and `--mutate` still fails all 13 blocks. Audit checker: no change. It tests the arithmetic behind the findings (for example both the old count `30 + 5 x 19 = 125` and the single-branch count `35`), which stays true, and it reads no repository file, so it runs unchanged from `docs/research/`. It prints `OK: 22477 checks passed`, and `--mutate` fails `167` checks in all ten blocks (exit 1). The first audit's checker is unchanged (`OK: 814264`, `14/14`).

## Update: merge/pending record (2026-12-26, merges 577-585)

Factual bookkeeping only (source-fact record; not a new proof, not an audit, not a closure claim). No leaf label is changed. The map's mathematical content remains as written against `6c9c1931`; this section records later repository state on `origin/optimal-noisy`.

**Merged on `origin/optimal-noisy` (merges 577-580).**
- Merge 577 (four integration commits): `4a64ae25` Integrate Lemma PC merge-prep (042272dd); `5ba6fbdd` Integrate Lemma UNIT Euler half fix merge-prep (31217548); `7e79ee4f` Integrate BAL/TWO meters integration prep (02ce2a24); `f7a105a8` Integrate paper Section 8 part 3 integration prep (890e6976). (Packet summary label: "Lemma PC/UNIT Lean modules, BAL/TWO meters, paper sec8 part3".)
- Merge 578: `3c5ee40b` Integrate paper Section 8 part 4 + audit (8382f236,b3985eb4) (paper sec8 part4 + audit).
- Merge 579: `550f8b71` Integrate periodicrunh repair chain integration (89270bb7) (periodicrunh repair chain).
- Merge 580: `e57703ea` Integrate periodicrunh chain integration audit PASS (8bf443ae) (periodicrunh chain integration audit).

**Merged on `origin/optimal-noisy` (merges 581-585).**
- Merge 581: `3f84ee47` Integrate gap-map update for merges 577-580 (`0262a5ff`) (gap-map 577-580 record).
- Merge 582: `c5b8f14a` Integrate gap-map 577-580 update audit PASS (`ce38aaa2`) (audit of the 577-580 gap-map record).
- Merge 583: `88e7fa3e` Integrate three-block-next repair (`d7f30c6d`) (three-block-next repair).
- Merge 584: `c134a5a5` Integrate three-block-next repair audit PASS (`e3580620`) (three-block-next repair audit PASS).
- Merge 585: `a80b2dad` Integrate row-constants repair merge-prep (`882b37a8`) (row-constants repair merge-prep). Current `origin/optimal-noisy` head at time of this record.

**Pending (not merged into `origin/optimal-noisy`) — reported audit status, not re-verified here.**
- `87d92331` (`research/506-s51-row29const-20261226`): "docs: explicit constants for session-44/45/46 rows and K_M (#506)". Original branch tip remains unmerged; related repaired/integrated row-constants work merged in 585 (`882b37a8`). Packet-reported status: PASS with minor repairs. Source note status remains as in note (`not audited; not Lean-checked`).
- `1fc2e688` (`research/506-s51-threeblocknext-20261226`): "research: 3-block row-inheritance Full_3 cost and DA obstruction (#506)". Original branch tip remains unmerged; related repair/audit merged in 583-584 (`d7f30c6d`, `e3580620`). Packet-reported status: PASS with minor repairs. Source note status remains as in note (`not independently audited; not Lean-checked`).
- `75a50ba0` (`o2dominantnext`): "Add order-2 pair meter narrowing for dominant-run truths (#506)". Pending repair (audit PASS with repairs reported; audit note `921051cd` exists but is not merged into `origin/optimal-noisy`). Not re-verified here.
- `1cbf7ebb` (`papersec8part5`): "research: reference three-block-next O3 narrowing in Section 8 (#506)". Pending audit (not merged into `origin/optimal-noisy`). Not re-verified here.

These items are recorded for completeness of the M2 working map; they do not by themselves close LC-O1..LC-O4/FC or milestone 2.

## Update: merge/pending record (2026-12-26, merges 586-593)

Factual bookkeeping only (source-fact record; not a new proof, not an audit, not a closure claim). No leaf label is changed. Records repository state on `origin/optimal-noisy` after the 577-585 record above.

**Merged on `origin/optimal-noisy` (merges 586-589).**
- Merge 586: `39b2a143` Integrate paper Section 8 part 5 three-block-next refs (`1cbf7ebb`) (paper sec8 part 5 / three-block-next refs; resolves the 1cbf7ebb pending item above).
- Merge 587: `dd541aa7` Integrate paper Section 8 part 5 audit PASS (`98be11d5`) (paper sec8 part 5 audit).
- Merge 588: `5fe0b30d` Integrate o2-dominant-next repair (`834e18a6`) (o2-dominant-next repair; relates to the o2dominantnext pending item above).
- Merge 589: `cfaf6662` Integrate o2-dominant-next repair audit PASS (`a738abce`) (o2-dominant-next repair audit PASS).

**Merged on `origin/optimal-noisy` (merges 590-593).**
- Merge 590: `57d754a2` Integrate gap-map update for merges 581-585 (`0f03741a`) (the 581-585 gap-map record above).
- Merge 591: `b55971c0` Integrate gap-map 585 update audit PASS (`93231359`) (audit for the 581-585 gap-map record; see [gapmap-585-506-audit.md](gapmap-585-506-audit.md)).
- Merge 592: `23bc84a5` Integrate primary-regime O2/dominant EA narrowing (`55795575`) (adds [primary-regime-next-506.md](primary-regime-next-506.md) / verifier; O2/dominant band EA narrowing, no closure claim).
- Merge 593: `44be0e00` Integrate primary-regime next audit PASS (`6abff9d7`) (audit for primary-regime-next; see [primary-regime-next-506-audit.md](primary-regime-next-506-audit.md)). Current `origin/optimal-noisy` head at time of this record.

**Pending (not merged into `origin/optimal-noisy`) — reported/in-progress status, not re-verified here.**
- `75a50ba0` (`o2dominantnext`): "Add order-2 pair meter narrowing for dominant-run truths (#506)". Pending repair (audit PASS with repairs reported; audit note `921051cd` exists but is not merged into `origin/optimal-noisy`). Not re-verified here.
- `87d92331` (`research/506-s51-row29const-20261226`): "docs: explicit constants for session-44/45/46 rows and K_M (#506)". Original branch tip remains unmerged; related repaired/integrated row-constants work merged in 585 (`882b37a8`) and 594-595 (`b6b253a9`, `c8e18872`). Packet-reported status: PASS with minor repairs. Source note status remains as in note (`not audited; not Lean-checked`).
- `1fc2e688` (`research/506-s51-threeblocknext-20261226`): "research: 3-block row-inheritance Full_3 cost and DA obstruction (#506)". Original branch tip remains unmerged; related repair/audit merged in 583-584 (`d7f30c6d`, `e3580620`). Packet-reported status: PASS with minor repairs. Source note status remains as in note (`not independently audited; not Lean-checked`).

The `0f03741a`, `55795575` and `5d11b70f` pending items are resolved by merges 590, 592 and 594-595 respectively. The gapmapupdate589 record is subsumed by the merged 586-593 record above. The 1cbf7ebb pending item is resolved by merges 586-587. This record does not close LC-O1..LC-O4/FC or milestone 2.


## Update: merge/pending record (2026-12-26, merges 600-605)

Factual bookkeeping only (source-fact record; not a new proof, not an audit, not a closure claim). No leaf label is changed. Records repository state on `origin/optimal-noisy` after the 586-593 record above.

**Merged on `origin/optimal-noisy` (merges 600-601).**
- Merge 600: `107e6e73` Integrate band-end-anchor next (`100d3aea`) (adds [band-end-anchor-next-506.md](band-end-anchor-next-506.md) and verifier; BEA-OBS obstruction note, no closure claim).
- Merge 601: `bf465a4f` Integrate band-end-anchor next audit PASS (`c77b119b`) (audit for band-end-anchor-next; see [band-end-anchor-next-506-audit.md](band-end-anchor-next-506-audit.md)).

**Merged on `origin/optimal-noisy` (merges 602-603).**
- Merge 602: `85eb0be5` Integrate gap-map 589 repair (`9f9097e3`) (gap-map 589 repair packet; resolves the `gapmapupdate589` pending item).
- Merge 603: `3527d346` Integrate gap-map 589 repair audit PASS (`0dd36260`) (audit for gap-map 589 repair; see [gapmap-589-repair-506-audit.md](gapmap-589-repair-506-audit.md)).

**Merged on `origin/optimal-noisy` (merges 604-605).**
- Merge 604: `5cb8a6f4` Integrate paper Section 8 part 6 merge-prep (`c82eb2f8`) (paper Section 8 part 6 primary-regime-next reference merge-prep; adds [paper-section8-part6-506-audit.md](paper-section8-part6-506-audit.md), [paper-section8-part6-merge-prep.md](paper-section8-part6-merge-prep.md), [paper-section8-part6-primaryregimenext-506.md](paper-section8-part6-primaryregimenext-506.md), verifier; no closure claim).
- Merge 605: `70272eb1` Integrate paper Section 8 part 6 merge-prep audit PASS (`59a7eeab`) (audit for paper Section 8 part 6 merge-prep; see [paper-section8-part6-mergeprep-506-audit.md](paper-section8-part6-mergeprep-506-audit.md)). Current `origin/optimal-noisy` head at time of this record.

**Pending (not merged into `origin/optimal-noisy`) — reported/in-progress status, not re-verified here.**
- `75a50ba0` (`o2dominantnext`): "Add order-2 pair meter narrowing for dominant-run truths (#506)". Pending repair (audit PASS with repairs reported; audit note `921051cd` exists but is not merged into `origin/optimal-noisy`). Not re-verified here.
- `87d92331` (`research/506-s51-row29const-20261226`): "docs: explicit constants for session-44/45/46 rows and K_M (#506)". Original branch tip remains unmerged; related repaired/integrated row-constants work merged in 585 (`882b37a8`) and 594-595 (`b6b253a9`, `c8e18872`). Packet-reported status: PASS with minor repairs. Source note status remains as in note (`not audited; not Lean-checked`).
- `1fc2e688` (`research/506-s51-threeblocknext-20261226`): "research: 3-block row-inheritance Full_3 cost and DA obstruction (#506)". Original branch tip remains unmerged; related repair/audit merged in 583-584 (`d7f30c6d`, `e3580620`). Packet-reported status: PASS with minor repairs. Source note status remains as in note (`not independently audited; not Lean-checked`).

The `o2dominantnext`/`1cbf7ebb` pending items from earlier records are resolved by merges 586-589. The `gapmapupdate589` pending item is resolved by merges 602-603. The `5d11b70f`/`paperrowconstref` pending item is resolved by merges 594-595. The `gapmapupdate593` audit pending item is resolved by merge 597 (`84fa07cd`). This record does not close LC-O1..LC-O4/FC or milestone 2.


## Update: merge/pending record (2026-12-29, merges 673-687)

Factual bookkeeping only (source-fact record; not a new proof, not an audit, not a closure claim). No leaf label is changed. Records repository state on `origin/optimal-noisy` after the 600-605 record above (intermediate merge records 606-672 are covered by the merged notes and integration commits already on `origin/optimal-noisy`; this packet records the 673-687 integration cycle only).

**Merged on `origin/optimal-noisy` (merges 673-677).**
- Merge 673: `d574a9ad` Integrate B=L balanced D>=2 orbit audit PASS (`f3312de`) (audit for the B=L balanced D>=2 orbit-deficit real-case note; see [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md), [bl-balanced-d2-orbit-506-audit.md](bl-balanced-d2-orbit-506-audit.md), verifier [verify_506_bl_balanced_d2_orbit.py](verify_506_bl_balanced_d2_orbit.py)).
- Merge 674: `0ee06682` Integrate cross-length log-det audit PASS R-LDCL-1..R-LDCL-2 (`21f86b1`) (audit for the cross-length log-det geometric obstruction note; see [logdet-crosslength-506.md](logdet-crosslength-506.md), [logdet-crosslength-506-audit.md](logdet-crosslength-506-audit.md), verifier [verify_506_logdet_crosslength.py](verify_506_logdet_crosslength.py)).
- Merge 675: `55e056c0` Integrate equal-length log-det repair+re-audit PASS (`517489a`) (re-verification of the repaired B=L logdet-equalL note R-LDEQ-1..R-LDEQ-2; see [logdet-equalL-506.md](logdet-equalL-506.md), [logdet-equalL-506-reaudit.md](logdet-equalL-506-reaudit.md)).
- Merge 676: `0bcc7b88` Integrate orbit-polar repair+re-audit PASS R-BBOP-1..R-BBOP-4 (`61a093c`) (re-audit of the repaired balanced B=L orbit-polarization note; see [bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md), [bl-balanced-orbit-polar-506-reaudit.md](bl-balanced-orbit-polar-506-reaudit.md), verifier [verify_506_bl_balanced_orbit_polar.py](verify_506_bl_balanced_orbit_polar.py)).
- Merge 677: `b25eae21` Integrate neartwin g0=1 general-k audit PASS R-BLNTGK-1 (`f3b9d3a`) (independent audit of the g0=1 general-k near-twin drift note; see [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md), [bl-neartwin-g01-generalk-506-audit.md](bl-neartwin-g01-generalk-506-audit.md)). Current `origin/optimal-noisy` tree stabilizes here.

**Merged on `origin/optimal-noisy` (merges 678-682).**
- Merge 678: `237b354b` Integrate B=L balanced D>=2 orbit audit PASS (`f3312de`) (re-integration of the B=L balanced D>=2 orbit-deficit audit).
- Merge 679: `a75e88d7` Integrate cross-length log-det audit PASS R-LDCL-1..R-LDCL-2 (`21f86b1`) (re-integration of the cross-length log-det audit).
- Merge 680: `13a8e043` Integrate equal-length log-det repair+re-audit PASS (`517489a`) (re-integration of the equal-length log-det repair+re-audit; commit present on integration branch `s51-integrate-680`, same tree as 677).
- Merge 681: `04eecb18` Integrate orbit-polar repair+re-audit PASS R-BBOP-1..R-BBOP-4 (`61a093c`) (re-integration of the orbit-polar repair+re-audit; commit present on integration branch `s51-integrate-681`, same tree as 677).
- Merge 682: `b9808b34` Integrate neartwin g0=1 general-k audit PASS R-BLNTGK-1 (`f3b9d3a`) (re-integration of the neartwin g0=1 general-k audit).

**Merged on `origin/optimal-noisy` (merges 683-687).**
- Merge 683: `df109ac1` Integrate B=L balanced D>=2 orbit audit PASS (`f3312de`) (re-integration of the B=L balanced D>=2 orbit-deficit audit).
- Merge 684: `832678ae` Integrate cross-length log-det audit PASS R-LDCL-1..R-LDCL-2 (`21f86b1`) (re-integration of the cross-length log-det audit; commit present on integration branch `s51-integrate-684`, same tree as 677).
- Merge 685: `e7348c00` Integrate equal-length log-det repair+re-audit PASS (`517489a`) (re-integration of the equal-length log-det repair+re-audit; commit present on integration branch `s51-integrate-685`, same tree as 677).
- Merge 686: `2451b86e` Integrate orbit-polar repair+re-audit PASS R-BBOP-1..R-BBOP-4 (`61a093c`) (re-integration of the orbit-polar repair+re-audit; commit present on integration branch `s51-integrate-686`, same tree as 677).
- Merge 687: `a7ec73d3` Integrate neartwin g0=1 general-k audit PASS R-BLNTGK-1 (`f3b9d3a`) (re-integration of the neartwin g0=1 general-k audit). Current `origin/optimal-noisy` head at time of this record.

**Pending (not merged into `origin/optimal-noisy`) — reported/in-progress status, not re-verified here.**
- `75a50ba0` (`o2dominantnext`): "Add order-2 pair meter narrowing for dominant-run truths (#506)". Pending repair (audit PASS with repairs reported; audit note `921051cd` exists but is not merged into `origin/optimal-noisy`). Not re-verified here.
- `87d92331` (`research/506-s51-row29const-20261226`): "docs: explicit constants for session-44/45/46 rows and K_M (#506)". Original branch tip remains unmerged; related repaired/integrated row-constants work merged in 585 (`882b37a8`) and 594-595 (`b6b253a9`, `c8e18872`). Packet-reported status: PASS with minor repairs. Source note status remains as in note (`not audited; not Lean-checked`).
- `1fc2e688` (`research/506-s51-threeblocknext-20261226`): "research: 3-block row-inheritance Full_3 cost and DA obstruction (#506)". Original branch tip remains unmerged; related repair/audit merged in 583-584 (`d7f30c6d`, `e3580620`). Packet-reported status: PASS with minor repairs. Source note status remains as in note (`not independently audited; not Lean-checked`).

No new pending items are introduced by merges 673-687. The re-integration commits 680, 681, 684, 685 and 686 are not ancestors of `origin/optimal-noisy` (they live on `s51-integrate-680`..`s51-integrate-686`) but carry the same tree as merge 677; they are recorded here as part of the 673-687 integration cycle, not as new content. This record does not close LC-O1..LC-O4/FC or milestone 2.


## Ledger

**Question.** Under Theorem TC and the length-ordered rule, what exactly remains of the open leaves O1–O4 as list-completeness obligations? Which certificate obligations drop out? For each regime of the truth, which merged branch is raw-complete there (read count, time, source), and which regimes have none? Can the smallest, nearest open regime be closed?

**Result.**

1. LC-O1..LC-O4, LC-K and FC (§1.1). O5, O7, O8, the guards, the certificates and `VERIFY_u` are not needed (§1.2).
2. The regime table (§2.1). With no fast raw-complete branch: `R0` near-periodic truths `NP0(L)` outside the rigid and near-periodic rows; near-full truths with an `L`-window near-repeat (`dmin < tau_W`); `R2_open` minus the new rows; `Res400` and the growing-`Q` tail in `R3`. `R4` and `L < 400` are listed.
3. New: **Theorem WS**, a raw-complete `O(nL)` generator for every truth with `L < h < 2L` and `dmin >= tau_W(L) = Theta(sqrt(L log L))`, `c = 6 x 10^6`. It contains `W_R1` and, below `2L`, `W_band` for `L >= 303`, and it reduces the `R1` remainder to near-repeat truths (Corollary WS-1). **Proposition D1**, raw completeness of `a^{h-1}c` at every `h > L` (the `R2_open` witnesses). **Proposition LO-CP**, every truth with `|S| <= (1 - 10^-6)(1 - 1/C) C/R(k)` is resolved in `LOTOUR-F` (`R(k) <= 89.8` at `k <= 128`; `2.49 x 10^13` at `C = C_LO(128)`, `4.178 x 10^12` at `k <= 16`, `C = 3 x 10^14`), so below that size the fast target is list completeness (Corollary LIST-END). **Corollary BL-τ0**, `tau_0`-separated truths at `|S| = L` are closed end to end at every `L`. LC-K holds for `k <= 128`: for LO-P as audited, and for LO-F, LO-CP, BL-τ0 and LIST-END by **Proposition LC-K** (repair R-LC-1), with `C_LO(k) = 1.75 x 10^13 k` at `K_M = 10^9`, `18 <= k <= 128`. The map's family has `k = 35` fast branches (one extended branch `out_7^{(19)}` in `R3`, R-LK-1; `37` with `TWIN` and `TWIN0` of the near-repeat note). The `R0` rows include the audited bounded-rotation-ambiguity generator.
4. Thirteen stale or inconsistent statements (§4).

**Epistemic class.**

* [proved]: §1 restatements and the dropped-obligation table (by reading TC/LO-P/LO-F); Theorem WS; Corollary WS-1; the containments; Proposition D1; Proposition LO-CP; Corollaries BL-τ0 and LIST-END; LC-K, including Proposition LC-K, the family count, the menu thresholds at family size `k`, `R_3b(k)` and the list-size limits (`k = 211`, `386`); the emptiness bounds by averaging; `tau_0 >= tau_*`; the `L <= 5.0 x 10^8` contest range (imported, threshold numerical).
* [numerical]: the `tau_W` table and ratios, the `H_gamma3` comparison, the explicit witness, the `filtered-spectrum` containment, the moved one-marginal range at `k <= 128`.
* [judgement]: raw constants of the session-44/45/46 notes, the amplification caveat, which `x10-o3-*` packets matter, the transfer of the Sidon obstruction, and the monotonicity in `Q` of the multi-cycle arm class `H7M^Q` (§3.6).

Independently audited ([list-completeness-map-506-review.md](list-completeness-map-506-review.md), PASS with repairs R-LC-1..R-LC-12, applied). The bounded-rotation-ambiguity row is a repair, covered by the verifier and not re-audited line by line. Proposition LC-K, a repair of the first audit, is independently audited ([lc-k-family-size-506-review.md](lc-k-family-size-506-review.md), PASS with repairs R-LK-1..R-LK-6, applied). Not Lean-checked.

**Evidence.** The proofs above; the merged notes cited per row; the verifier (`1269382` checks, `13/13` mutations); the audit checker (`814264` checks, `14/14` mutations); the LC-K audit checker (`22477` checks, `167` failed checks in ten blocks under `--mutate`).

**Failed approaches.**

* *A single sweep at `h > L` with the threshold scaled by the unknown `h`.* The union bound must not depend on `n`, which is unbounded, and a ceiling `H` independent of `h` is needed for the threshold. This is why Theorem WS fixes `H = 2L`, and why the extension to `h >= 2L` is open (§2.4).
* *Leader clustering with noisy seeds at the `tau_*` scale* (§3.5).
* *Treating the session-45 candidate lists (one per length) as a tournament family.* Their list size grows with `L` (LC-K).

**Recommended next packet.** The near-full near-repeat bootstrap. Truths with `L < h < 2L`, `dmin < tau_W(L)`, whose close window pairs all come from one near-period `s` (Corollary WS-1), for a start those with `gcd(s, h) = 1`. Prove a raw-complete `O(nL)` generator that first builds a clean reference from a separated part of the circle and then classifies reads against clean references at the `tau_*` scale. The same packet at `h = L` is sepgen's packet (a). Either would also give the length-adaptive form of Theorem WS beyond `2L`. In parallel, an independent check of Proposition LC-K (which steps of LO-F depend on `k`), and the gap-map edits of §4–§5.
