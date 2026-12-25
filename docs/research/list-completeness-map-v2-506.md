# List-completeness map, version 2: the fast family of 46 branches, its containment lattice, a reduced family of 39, the exact open sets of both parts, and milestone 2 in conditional form (#506, exactly `epsilon = 1/20`)

> **Repair status (2026-12-25):** independently audited (PASS with repairs R-V2-1..R-V2-10; review [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md)); all repairs applied and merged into `origin/optimal-noisy` (commit `8222bdab`). A further repair pass (R-MV2R-1, monotone-lap phrase alignment) and this audit (R-MV2-1, repair-status wording) are also applied. Main effects: renamed the 39-branch family to reduced family and stated the `NPOW0` caveat (R-V2-1); G3/G4 dropped and G14 keeps the old sentence plus an update so both `verify_506_m2_gap_map.py` and `verify_506_list_completeness_map_audit.py` pass on the patched copy (R-V2-2); contest residual `U(b)(n, delta)` (R-V2-3); `FMARK` merged and counted at `9b85b6e` (R-V2-4); row 29 and `K_M <= 2^4123` in the equality caveats (R-V2-5); status/G10/G13 label wording (R-V2-6); RET-A(ii) constant (R-V2-7); SPREAD proved including `H_ACAG^bal` and the `a^k` count (R-V2-8); `HIGH-P` `dmin = 149` (R-V2-9); TR/step-1 citations and verifier coverage (R-V2-10). Checkers: `python3 -I verify_506_list_completeness_map_v2.py` (and `--mutate`) and `python3 -I verify_506_list_completeness_map_v2_audit.py --repo "$PWD"` pass; milestone 2 is not claimed. Main effects: renamed the 39-branch family to reduced family and stated the `NPOW0` caveat (R-V2-1); G3/G4 dropped and G14 keeps the old sentence plus an update so both `verify_506_m2_gap_map.py` and `verify_506_list_completeness_map_audit.py` pass on the patched copy (R-V2-2); contest residual `U(b)(n, delta)` (R-V2-3); `FMARK` merged and counted at `9b85b6e` (R-V2-4); row 29 and `K_M <= 2^4123` in the equality caveats (R-V2-5); status/G10/G13 label wording (R-V2-6); RET-A(ii) constant (R-V2-7); SPREAD proved including `H_ACAG^bal` and the `a^k` count (R-V2-8); `HIGH-P` `dmin = 149` (R-V2-9); TR/step-1 citations and verifier coverage (R-V2-10). Checkers: `python3 -I verify_506_list_completeness_map_v2.py` (and `--mutate`) and `python3 -I verify_506_list_completeness_map_v2_audit.py --repo "$PWD"` pass; milestone 2 is not claimed.

Status: research note; independently audited (PASS with repairs R-V2-1..R-V2-10, R-MV2R-1, R-MV2-1; review [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md)); repairs applied and merged; not Lean-checked. 2026-12-24, rebased 2026-12-25 on `origin/optimal-noisy` at `9b85b6e` (`FMARK` merged). It consolidates the merged and audited [list-completeness-map-506.md](list-completeness-map-506.md) (the map, version 1, with its LC-K audit [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md)) and every proposer note merged after it, up to and including [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md). The landmark proposer [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md) (`FMARK`) and its review [full-length-marker-proposer-506-review.md](full-length-marker-proposer-506-review.md) (PASS with repairs R-FM-1..R-FM-7) are merged and counted at `9b85b6e`. Of the two Lean pieces, `AssemblyP1/LengthOrderedRule.lean` is merged ([lean-506-length-ordered-rule-506.md](lean-506-length-ordered-rule-506.md)); `LikelihoodRatioMarkov.lean` (note `lean-506-lr-markov-506.md`, branch `research/506-s51-leanmarkov-20261224`) is pending. This note proves five small statements (Propositions RET-A, RET-D, TR, SPREAD and GP-LM), composes one conditional theorem (Theorem M2-C), and gives exact replacement text for the stale lines of the [M2 gap map](m2-gap-map-506.md). No existing leaf label is changed; five new entries (E44–E48) are proposed; no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical], [judgement] or [imported: note, statement]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

The method has two halves. A fixed set of "proposers" each suggests one genome from half of the reads. Then the suggestions compete in pairs on the other half, and the shortest suggestion that no other suggestion beats is the answer. Milestone 2 needs two things: (a) for every true genome, at least one proposer is proved to suggest it; (b) the contests are proved to pick it, fast.

**How many proposers.** 46 are merged, including the landmark proposer merged and counted at `9b85b6e`. Seven of them are redundant: every genome each one handles lies in the class of another kept proposer. For the genomes one read long that two of them handle, that other proposer is `NPOW0`, whose guarantee is checked by computer, not proved, for reads longer than 2000 letters. Three of the seven rest on small new arguments given here (for example, the proposer for "one letter changed in a long run of one letter", `A...AC`, is covered by the newest run proposer). Dropping the seven gives a **reduced family of 39**. Five more could go (34), but only by leaning on a step that is checked by computer, not proved, for reads longer than 2000 letters; this note keeps them.

**What is still not covered**, by genome length `h` (reads have length `L`; below `L = 400` and for astronomically long genomes nothing is left):

* `h = L`. Genomes that nearly repeat with a shift that has no common factor with `L`, and that have no landmark (a short stretch that is unique and far from all others). A clean example: a long run of one letter with two letters changed far apart, at a prime read length above 262,144 (`SPREAD`). The two-run word `A...AC...C`, named as hard in an earlier note, is in fact covered by an older proposer that counts 9-letter words (Proposition TR).
* `L < h < 2L`. Genomes with two read-length stretches that differ in fewer than about `sqrt(L log L)` letters and that also fail every structured proposer. No explicit example at `L >= 400` is on record.
* `2L <= h` below the dense range. Six named examples: a medium run lined up with another run exactly one read earlier (`SHADOW`), long and medium runs with the same 60 letters after them (`SAMECTX`), a dominant run with the same letter shares as the rest (`BAL`), two runs that together use every letter (`TWO`), a "mosaic" of overlapping copies with no short unique pattern (`O2`), and a periodic stretch whose period is between a quarter and a half of the read (`HIGH-P`).
* The dense-intermediate range: the old residual `Res400`, minus what the long-genome proposers cover. Which part is left is not worked out; no named example is open.

**The contests.** They are proved to pick the truth, fast, for every genome shorter than about `2^4137.8` letters, because the method's constant is huge (at least `18 x 2^4140`, set by the short-read proposer) and the cheap first round handles every genome up to that constant divided by about 80. Beyond that size two rare kinds of rival are not excluded; no example is known. If a future family had only small constants, the cheap round alone would reach about `8.6 x 10^12` letters.

**The statement.** Theorem M2-C: the shortest-unbeaten tournament over the 39 proposers uses at most a constant times the best possible number of reads, runs in time proportional to the input in the worst case, and is right with the required probability, for every true genome outside the two open sets.

**Highest-value next steps** (§6): a placement-free proposer for nearly periodic genomes one read long (hard; the main conceptual gap); two-block certificates for the run proposers (removes `SHADOW`, `SAMECTX`, probably the mosaics); pair-count and multi-run length meters (removes `BAL`, `TWO`); adding the two already proved high-period variants (removes `HIGH-P`, two more branches).

## 0. Conventions

As in the map §0. `L >= 2` is the read length, `S in C_506(L)` a truth of length `h = |S| >= L`, `W_x` its cyclic `L`-windows, `F_x` its cyclic `(L-1)`-windows, `D(S, s) = Hamming(S, rot_s S)`, `D(S) = min_{0<s<h} D(S, s)`, `dmin(S) = min_{x != y} Hamming(W_x, W_y)`. Regimes ([composition3-promise-506.md](composition3-promise-506.md) §X4): `R0 = {h = L}`, `R1 = {L < h < 6L/5}`, `R2 = {6L/5 <= h < K}`, `R3 = {K <= h < K4}`, `R4 = {h >= K4}`, `K = ceil(L sqrt(V^L))`, `V = 3307/3136`. Here also the *band* `{L < h < 2L}` and the *long range* `{2L <= h < K}`. `P_L` is the set of primitive words of length `L` (at `h = L`, `C_506(L) = P_L`).

Raw completeness (B1)–(B4) is as in the map §0: a branch `q` with home class `H_q` and read constant `c_q` receives only `n`, `L`, `u` and the reads, returns a rotation of every `S in H_q` with probability at least `1 - 2^-u` when `n >= c_q N*(|S|, L, 2^-u)`, and runs in worst-case `O(nL)` (or `O(nL + L)`) work on every input. A truth is **listed** if it lies in some home class of the family, and **resolved** if Theorem LO-F(2) applies to it ([length-ordered-tournament-506.md](length-ordered-tournament-506.md) §4.2, at family size `k` through Proposition LC-K, map §3.6, and with Proposition LO-CP, map §3.3, as item (d)).

`k` is the family size. `R(k) = 4.02/ln 2 + 42 + 6 log2 k`, `a_c(k) = (1.005 + (1/2) ln(64k) + ln(8k))/3 + (3/2) ln 2`, `C_LO(k)` and the menu thresholds are as in map §3.6. `klog(x)` is the largest `j >= 0` with `5^j <= 4^j x`; `k_S(h) = min(klog(h), floor(L/2))`; `p_R(L) = floor((L - 1 - floor(L/2))/2)`. `tau_0`, `tau_*` are those of [sepgen-506.md](sepgen-506.md) §1, `tau_W` that of map §3.1, `tau_LW(L, h)` that of [long-genome-separated-proposer-506.md](long-genome-separated-proposer-506.md) §2, `tier(L)` the `H_gamma3` threshold. `U(a)` and `U(b)` are defined in §3 and §4.

## 1. The family

### 1.1 Table

"State": **M** merged and counted at `9b85b6e`; **R** retired in the reduced family (§2.3); **opt** retirable at a numerical cost (§2.3). The extended `R3` branch and its four arms are counted as five, as in map §3.6 (an over-count; every constant increases with `k`, so over-counting is safe). Every row is [imported: the source note and statement given, at the audit state given]; the read constants of rows 17–24 and 29 are [judgement], as in map §2.1 "Conversions".

| # | Branch | Home class (property of `S`) | `h` range | `L` range | `c_q` (units of `N*`) | Time | Source, statement (audit) | State |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `SHORT` tag 10 | every truth | `h < K4` | `L < 400` | `2^4140` | `O(nL)` | [short-read-shared-verify-506.md](short-read-shared-verify-506.md) Theorems 2.5–2.6 (audited) | M |
| 2 | `G*` dense prefix | every truth | `R4` | all | `2^42` | `O(nL)` | [dense-long-read-sound-506.md](dense-long-read-sound-506.md) Theorem 6.1 (E09, audited) | M |
| 3 | `V` | `H_V` | `h = L` | all | `<= 3 x 10^12` | `O(nL)` | [x10-decoder-506.md](x10-decoder-506.md) §6.1 (audited imports) | M |
| 4 | `ACAG` | `H_ACAG^bal` | `h = L` | all | `<= 3 x 10^12` | `O(nL)` | the same | M |
| 5 | `ANCHOR` | `A_dag` (empty for `L > 4^9`) | `h = L` | all | `<= 3 x 10^12` | `O(nL)` | the same | M |
| 6 | `out12` | `H_R1` (`R1mult` on `G9`) | `h = L` | `L >= 10` | `<= 3 x 10^12` | `O(nL)` | the same | M |
| 7 | `out_inv16` | `{k* <= 15}` | `h = L` | all | `10^18` | `O(nL)` | [x10-decoder-half-506.md](x10-decoder-half-506.md) Theorem I16 (audited, E30) | M |
| 8 | `out_eu16` | `E_16` | `h = L` | all | `5 x 10^18` | `O(nL)` | [x10-t16-506.md](x10-t16-506.md) Theorem E16 (audited) | M |
| 9 | `k`-mer decoder | 9-mer rigid: every Euler circuit of `G_9(S)` spells a rotation of `S` | `h = L` | all | `1.4 x 10^12` | `O(nL)` | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Theorem A2 (audited) | M |
| 10 | folding | `q \| L`, `2q <= L`, `q <= sqrt(L/ln L)`, `S` off a `q`-periodic `V` of minimal period `q` at exactly one position | `h = L` | `L >= 2000` | `2.448 x 10^11` | `O(nL)` | [near-periodic-literal-506.md](near-periodic-literal-506.md) §4 (audited, modulo audited Theorems F/B/C) | M |
| 11–15 | `BRA_Q`, `Q = 2..6` | `D(S, s) >= 5 a_Q` off a subgroup of order `<= Q` | `h = L` | nonempty only `L >= 22666` | `3 x 10^8 (C_Q + 1)` | `O(nL)` | [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1 (audited) | opt |
| 16 | `B_R1*` | `W_R1`: `dmin >= 2L/5 - 1` | `R1` | `L >= 400` | `215040000` | `O(nL)` | E17, [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) (audited) | R |
| 17 | separated length certificate | class (A): `D(S) >= 2(h - L) + 5 a_h` | `L <= h < 6L/5`; nonempty at `h > L` only for `h >= 9962` | all | about `2^20/c_B` | `O(nL)` | [separated-length-certificate-506.md](separated-length-certificate-506.md) §1 (session-45 audit) | R |
| 18 | `BALC_1` (bounded-ambiguity length certificate, `Q = 1`) | `D(S) >= 2(h - L) + 24 a_h` | `L <= h < 6L/5`; nonempty at `h > L` only for `h >= 9.6 x 10^5` | all | absolute | `O(nL)` | [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) §1 (session-45 audit) | R |
| 19–23 | `BALC_Q`, `Q = 2..6` | `D(S, s) >= 2(h - L) + 12(Q + 1) a_h` off a subgroup of order `<= Q` | the same | all | absolute | `O(nL)` | the same | M |
| 24 | `GEM` gap-elimination markers | a unique marker of at most 3 points | `L < h < 4L/3` | all | absolute (`n >= C L^3 t`) | `O(nL)` | [gap-elimination-markers-506.md](gap-elimination-markers-506.md) §1 (session-46 review) | M |
| 25 | `WSEP` | `H_WS`: `dmin >= tau_W(L)` | band | all | `6 x 10^6` (`7 x 10^4` at `L >= 400`) | `O(nL)` | map Theorem WS (audited) | M |
| 26 | `B*` | `W_band`: `dmin >= 2L/5 - 1` | `R2` | `L >= 400` | `215040000` | `O(nL)` | E14, [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md) Theorem 2.1 (audited) | R |
| 27 | `B_gamma3` | `H_gamma3`: `dmin >= tier(L)` (`8L/25 - 1`, `29L/100 - 1`, `13L/50 - 1` by tier) | `R2` | `L >= 400` | `1.4 x 10^13` (tag-5 envelope) | `O(nL)` | E15, [r2-low-distance-next-506.md](r2-low-distance-next-506.md) Theorem 3.3 (audited) | M |
| 28 | `ONEDEF` | `D1`: `S = a^{h-1} c` | `h > L` | all | `10^6` | `O(nL)` | map Proposition D1 (audited) | R |
| 29 | monotone lap | `(D)+(A)-(E)` | `R3` | `L >= 400` | absolute | `O(nL)` | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) §1 (E11, audited) | M |
| 30–34 | `out_7^{(19)}` and its four arms | `H7^Q` for `Q <= 19`; the span-`p`, strip, single-cycle and multi-cycle arm classes | `R3` | `L >= 400` | `105000 C_Q(19)` | `O(nL)` | [x7-q3-506.md](x7-q3-506.md) Theorem 4.1; [x7-residual-506.md](x7-residual-506.md) Theorem 2.4; [x7-tail-506.md](x7-tail-506.md) Theorems 2.4, 3.4; [x7-multi-506.md](x7-multi-506.md) Theorem 3.2 (E32–E38, audited) | M |
| 35–37 | `MR_0`, `MR_1`, `MR_2` | `H_MR,j`: strictly largest letter, anchor rule and closure (H1)–(H2), one sub-band `(4/3)^j L < h <= (4/3)^{j+1} L` each | band | all | `5 x 10^10` | `O(nL)` | [almost-constant-proposer-506.md](almost-constant-proposer-506.md) Theorem MR (audited) | M |
| 38 | `ONEDEF0` | `S = a^{L-1} c` | `h = L` | `L >= 3` | `10^9` | `O(nL)` | [almost-constant-proposer-506.md](almost-constant-proposer-506.md) Proposition D1-0 (audited) | M |
| 39 | `NPOW` | `H_NP(L, 16)`: near `p`-th powers, `p <= 16`, gap `[2 tau_N, 3 tau_N)` and transitivity | band | `L >= 456` | `2.3 x 10^8` | `O(nL)` | [near-power-proposer-506.md](near-power-proposer-506.md) Theorem NP (audited) | M |
| 40 | `NPOW0` | `H_NP0`: `D(S, g) >= tau_0(L)` off a subgroup of order `<= P0(L)` (`P0 = 2..8`) | `h = L` | `L >= 31` | `2.05 x 10^11` | `O(g m L^2) <= O(nL)` | [near-power-proposer-506.md](near-power-proposer-506.md) Theorem NP0 (audited; rests on sepgen's per-comparison bound, numerical beyond `L = 2000`, R-SEPG-4) | M |
| 41 | `SEEDR` | `H_SR`: condition (K) | band | all | `1.6 x 10^9` | `O(nL)` | [gradual-near-repeat-506.md](gradual-near-repeat-506.md) Theorem SR (audited) | R |
| 42 | `LWSEP` | `H_LW`: `dmin >= tau_LW(L, h)` | `h > L` | all | `1.6 x 10^6` (`6.5 x 10^4` at `L >= 400`) | `O(nL)` | [long-genome-separated-proposer-506.md](long-genome-separated-proposer-506.md) Theorem LW (audited) | M |
| 43 | `LMARK` | `H_LM`: condition (KR) | `h > L` | `L >= 400` | `10^10` | `O(nL + L)` | [long-genome-marker-proposer-506.md](long-genome-marker-proposer-506.md) Theorem LM (audited) | R |
| 44 | `XREP-RMs` | `H_RMs`: (R1), (R2), (R3M), (R5), (R6+), and (R4) if `J >= 1` | `h > L` | `L >= 400` | `6 x 10^10` | `O(nL + L)` | [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) Theorem RM (audited; `O(nL)` uses R-MD-1's `k`-mer memo) | M |
| 45 | `XREP-RMm` | `H_RMm`: (R1), (R2), (R3M), (R5), (R6+), and `J = 0` or (L\*) | `h > L` | `L >= 400` | `6 x 10^10` | `O(nL + L)` | the same | M |
| 46 | `FMARK` | `H_FM`: some once-occurring `klog(L)`-window `a` with `D1(a) = sum_{y != x0} d_y 57^{-d_y} <= 1/32` | `h = L` | `L >= 400` | `1.25 x 10^12` | `O(nL + L)` (literal constant 3, R-FM-5) | [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md) Theorem FM (audited, PASS with repairs R-FM-1..R-FM-7; [review](full-length-marker-proposer-506-review.md)) | M |

### 1.2 Retired earlier, and proved but not counted

| Branch | Class | Why not in the family | Source |
| --- | --- | --- | --- |
| sepgen | `D(S) >= tau_0(L)`, `h = L` | `⊆ H_NP0` (`G` trivial) | [sepgen-506.md](sepgen-506.md) §4.1; retired by [near-power-proposer-506.md](near-power-proposer-506.md) §10 item 1 |
| `TWIN`, `TWIN0` | `H_NS`, `H_NS0` | `H_NS ⊆ H_NP(L, 2)`; `H_NS0 = H_NP0` with `G = {0, L/2}` | [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md) Theorems NS, NS0; retired by the near-power note |
| `XREP′` | `H_XR′` | `⊆ H_RR` (Proposition CONT) | [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) Theorem XR′; replaced by `XREP-R` |
| `XREP-R` | `H_RR` | `⊆ H_RMs` (Proposition CONT′) | [periodic-run-counts-506.md](periodic-run-counts-506.md) Theorem RR; replaced by `XREP-RMs`, `XREP-RMm` |
| `XREP` | `H_XR` | sub-case of `XREP′` with (U); never a family branch | [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) Theorem XR |
| `XREP-R+`, `XREP-RMs+`, `XREP-RMm+` | the same classes at threshold `floor((L-1)/2)` with (R7) | proved, not added | [periodic-run-counts-506.md](periodic-run-counts-506.md) Proposition HI; [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) Proposition HI′ |
| `SUPERLIN` pair decoders | pieces of `H_10` | `O(nL log L)`, not fast | [x10-decoder-506.md](x10-decoder-506.md) §7 |

### 1.3 The count and the family-size arithmetic

[proved, by counting the table; verifier [F]] The merged fast family at `9b85b6e` has **`k = 46`** (rows 1–46; it was **`k = 45`** at `0ca670fe`, rows 1–45). History: `35` (map, after R-LK-1) `-> 37` (`TWIN`, `TWIN0`) `-> 41` (`MR_0..2`, `ONEDEF0`) `-> 40` (`NPOW`, `NPOW0` in; `TWIN`, sepgen, `TWIN0` out) `-> 41` (`SEEDR`) `-> 42` (`LWSEP`) `-> 43` (`LMARK`) `-> 44` (`XREP′`) `-> 44` (`XREP-R` for `XREP′`) `-> 45` (`XREP-RMs`, `XREP-RMm` for `XREP-R`) `-> 46` (`FMARK`). The `FMARK` note, merged at `9b85b6e`, also counts 46 [proved].

[proved, exact rationals and rational brackets of `ln`; verifier [K]] At `K_M = 10^9`, `C_LO(k) = 1.75 x 10^13 k` for `18 <= k <= 128` (map §3.6), so:

| `k` | `R(k)` | `a_c(k)` | `C c_B kappa_k = 4 a*(k)` | LO-F budget / `delta` | `C_LO(k)` |
| --- | --- | --- | --- | --- | --- |
| 34 (optional) | 78.3244 | 4.5242 | 18.097 | 0.8222 | `5.950 x 10^14` |
| 39 (reduced) | 79.5120 | 4.5928 | 18.371 | 0.8279 | `6.825 x 10^14` |
| 45 (merged) | 80.7508 | 4.6643 | 18.657 | 0.8346 | `7.875 x 10^14` |
| 46 (with `FMARK`) | 80.9410 | 4.6753 | 18.701 | 0.8357 | `8.050 x 10^14` |

All are far inside Proposition LC-K's `k <= 128`. The family's constant is `C = max(18 max_q c_q + 1, C_LO(k)) >= 18 x 2^4140 + 1` for every family that contains `SHORT`, with equality unless one of the judgement-level constants of rows 17–24 and 29 exceeds `2^4140`, or `K_M > 2^4123` [imported: map §1.1; proved: `C_LO(k) <= 2.24 x 10^15` for `k <= 128`, and every other stated `c_q` is below `2^4140`; judgement: rows 17–24 and 29].

## 2. Containment lattice and the reduced family

### 2.1 Proved containments

`A ⊆ B` means: as sets of truths, at the stated `L` and `h`.

```
de Bruijn rebuilders, h > L, L >= 400:
  H_SR ⊆ H_LM ⊆ H_XR ⊆ H_XR′ ⊆ H_RR ⊆ H_RMs            (H_SR lives in the band)
  H_XR′ = H_RR ∩ {J = 0} ⊆ H_RMs ∩ H_RMm
  D1 ⊆ H_RMm                                             (new: Proposition RET-D)
  S_GP = A^{L-2} C A^{L-2} G  in  H_LM                   (new: Proposition GP-LM)
band, L < h < 2L:
  W_R1 ⊆ H_WS (L >= 303)      W_band ∩ {h < 2L} ⊆ H_WS (L >= 303)      H_LW ∩ {h < 2L} ⊆ H_WS
  class (A) ∩ {h > L} ⊆ H_WS   BALC_1 ⊆ class (A)        (new: Proposition RET-A)
  H_NS ⊆ H_NP(L, 2) ⊆ H_NP(L, 16)                        D1 ∩ band ⊆ H_MR
middle band R2:
  W_band ⊆ H_gamma3
h = L:
  {D >= tau_0} ⊆ H_NP0     H_NS0 ⊆ H_NP0     BRA_Q ∩ P_L ⊆ H_NP0 (2 <= Q <= 6)
  BALC_Q ∩ {h = L} ⊆ BRA_Q     class (A) ∩ {h = L} ⊆ {D >= tau_0}   (new: RET-A)
  E_9 ⊆ E_16 ⊆ ... (E_k ⊆ E_{k+1})       {a^{L-1} c} ⊆ Fold (L >= 2000, q = 1)
  A^x C^{L-x} in E_9 (x, L - x >= 9)                     (new: Proposition TR)
```

Sources, all audited: [imported: long-genome-marker-proposer-506.md, Proposition CT] (`H_SR ⊆ H_LM`); [imported: long-exact-repeat-proposer-506.md, Lemma XR2 and Theorem XR′] (`H_LM ⊆ H_XR ⊆ H_XR′`); [imported: periodic-run-counts-506.md, Proposition CONT] (`H_XR′ ⊆ H_RR`, `H_RR ∩ {J = 0} = H_XR′`); [imported: medium-and-dominant-runs-506.md, Proposition CONT′] (`H_RR ⊆ H_RMs`, `H_XR′ ⊆ H_RMs ∩ H_RMm`); [imported: map, Theorem WS, "Comparison with the merged classes"] (`W_R1`, `W_band` below `2L`, `L >= 303`); [imported: long-genome-separated-proposer-506.md, §3 Containments] (`H_LW` in the band); [imported: near-power-proposer-506.md, §2 and §5] (`H_NS`, sepgen, `TWIN0`, `BRA`); [imported: almost-constant-proposer-506.md, Proposition C1] (`D1` in the band: a singleton defect letter); [imported: long-read-branches-shared-verify-506.md, §2 Remark 2] (`W_band ⊆ H_gamma3`); [imported: bounded-ambiguity-length-certificate-506.md, §5, the `h = L` fallback inequality `12(Q+1) a_h > 5 a_full`] (`BALC_Q ∩ {h = L} ⊆ BRA_Q`); [imported: x10-t16-506.md, Proposition 2.1] (`E_k ⊆ E_{k+1}`); [imported: near-periodic-literal-506.md, §4] (folding at `q = 1` is the one-defect class). Verifier [C] re-checks the combinatorial cores on every binary word with `h <= 10`: (KR) with any cap `k <= L - 1` gives (W1) (Lemma KR1), and (KR) gives the certificate clause of (KRμ) (Lemma XR2) [numerical].

Not comparable, or not known [judgement, as stated in the sources]: `H_LM` and `H_LW`; `H_SR` against `H_WS`, `H_NP`, `H_MR`; `H_MR` against the marker class (the almost-constant note §7 item 3 keeps both); `H_FM` against the `x10` rows.

### 2.2 New statements

**Proposition RET-A (the separated length certificates are inside `WSEP`'s and `NPOW0`'s classes).** [proved; verifier [W]] Let `a = ceil(sqrt(16 L ceil(log2 L)))` and `a_h = ceil(sqrt(16 h ceil(log2 h)))`. (i) If `L < h < 6L/5` and `D(S) >= 2(h - L) + 5 a_h` (class (A) of [separated-length-certificate-506.md](separated-length-certificate-506.md) §1), then `dmin(S) >= tau_W(L)`, so `S in H_WS(L)`. (ii) If `h = L` and `D(S) >= 5a`, then `D(S) >= tau_0(L)`, so `S in H_NP0(L)` for `L >= 31`. (iii) The `Q = 1` class of [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) §1 is contained in class (A).

*Proof.* (i) `dmin >= D - (h - L)` [imported: map §0] gives `dmin >= (h - L) + 5 a_h >= 5a`, since `a_h >= a` for `h > L`. Claim: `5a >= tau_W(L)` for every `L >= 400`. Exhaustively for `400 <= L <= 2 x 10^5` in exact integers [numerical; verifier [W]]. For `L > 2 x 10^5`: `bitlen(384 L^2) <= 3 log2 L`, so `m1 <= 21 log2 L` and `M = 2L m1 <= L^2`; then `192 M^2 <= L^5`, `ell <= 0.7(5 log2 L + 1) + 1 <= 4 log2 L`. The least `D` with `D^2 >= 2 ell(sigma2 L + D/3)` is at most `1 + ell/3 + sqrt(ell^2/9 + 2 ell sigma2 L) <= 1 + (2/3) ell + sqrt(2 ell sigma2 L)`, and `tau_W <= (225/98) Delta + 1`. With `8 sigma2 = 0.69858`, `tau_W <= (225/98)((8/3) log2 L + 0.8359 sqrt(L log2 L) + 1) + 1`, that is `tau_W/sqrt(L log2 L) <= 1.920 + (6.123 log2 L + 3.296)/sqrt(L log2 L) < 2` for `L > 2 x 10^5` (the last term decreases and is `0.059` at `2 x 10^5`), while `5a >= 20 sqrt(L log2 L)`. Below `L = 400` there is nothing to prove for the family, because `SHORT` lists every truth. (ii) For `L >= 2`, `4L + 4 <= 8L <= L^4`, so `tau_0(L) <= sqrt(4 L ln L/0.4355) + 4 ln L/1.255 + 2 <= 3.031 sqrt(L ln L) + 3.188 ln L + 2`. Since `sqrt(L ln L) >= max(ln L, 0.83)` for `L >= 2`, this is at most `(3.031 + 3.188 + 2/0.83) sqrt(L ln L) <= 8.7 sqrt(L ln L)`, while `5a >= 20 sqrt(L log2 L) = 24.02 sqrt(L ln L)`. With the trivial subgroup, `D(S) >= tau_0` is the class of `H_NP0` with `G = {0}` [imported: near-power-proposer-506.md, §5, home class], and `D(S) >= 1` gives primitivity. (iii) At `Q = 1` the subgroup is trivial and the premise is `D(S) >= 2(h - L) + 24 a_h'` with `a_h' = ceil(sqrt(A_1 h ceil(log2 h)))`, `A_1 = 47 >= 16` (the near-full `A_Q` of that note §5), so `24 a_h' >= 5 a_h`. ∎

**Proposition RET-D (one-defect words are in branch `m`'s class).** [proved; verifier [D]] For every `L >= 400` and every `h > L`, `S = a^{h-1} c` (`a != c`) lies in `H_RMm(L)`.

*Proof.* `S in C_506(L)` [imported: map, Proposition D1]. Let `lambda = L - 1`. The `lambda`-windows are `a^lambda` and the `lambda` windows `a^i c a^{lambda-1-i}`; a word with exactly one `c` and `i` letters before it has smallest period at least `max(i + 1, lambda - i) >= ceil(lambda/2) > p_R(L)`, so the only run window is `a^lambda`, `J = 1`, `P_1 = a`. (R1): every non-run window contains the pattern `c` of length `1 <= k_S`, and `c(c) = 1 = c(F)`. (R2): every non-run window occurs once. (R3M): the only maximal `a`-match is the arc of length `h - 1 >= L > lambda - 1`, which is long, so there is no medium match and nothing is shadowed. (R5): the non-cycle arrows are the `L` windows that contain `c`, each of count 1, gcd 1. (R6+): one class, vacuous. (L\*): `c` occurs in `S` and not in `P_1 = a`. ∎ [imported: medium-and-dominant-runs-506.md, Proposition DOM-COV, second bullet, gives the same for every one-homopolymer-class truth meeting the other clauses.] So `ONEDEF` is redundant: at `L >= 400` by this proposition, at `L < 400` and `h < K4` by `SHORT`, and at `h >= K4` by `G*` [proved].

**Proposition GP-LM (the pooling counterexample is listed).** [proved; verifier [C]] For every `L >= 400`, `S_GP(L) = A^{L-2} C A^{L-2} G` lies in `H_LM(L) ⊆ H_RMs(L)`.

*Proof.* `h = 2L - 2 > L`. (KR) asks, for every `x`, for a once-occurring pattern of at most `k_S(h)` letters inside `S[x + 1, x + L)`, which spans `L - 1` positions. Both `A`-runs have `L - 2` letters, so every such arc contains `C` or `G`, and each occurs once. ∎ So Proposition GP of [gradual-near-repeat-506.md](gradual-near-repeat-506.md) obstructs pooled extension only; its word is not open.

**Proposition TR (two-run words are 9-mer rigid).** [proved; verifier [H]] Let `L >= 18` and `S = A^x C^{L-x}` with `9 <= x <= L - 9`. Then `S` is 9-mer rigid, so the `k`-mer decoder (row 9) lists it. Also `S notin H_NP0(L)` for `L > 8`, and `S notin H_FM(L)` for `L >= 400` when `klog(L) + 1 <= x <= L - klog(L) - 1`.

*Proof.* In the order-8 de Bruijn multigraph `G_9(S)`, every vertex other than `A^8` and `C^8` has in- and out-degree 1. `A^8` has a loop of multiplicity `x - 8`, one out-arrow `A^8 C` and one in-arrow `C A^8`; `C^8` likewise. An Euler circuit therefore runs once around the one non-loop cycle and uses all loops at a vertex consecutively; the loops at a vertex are identical arrows, so every circuit spells the same cyclic word, a rotation of `S`. `D(S, 1) = 2 < tau_0(L)` with `gcd(1, L) = 1` [imported: near-power-proposer-506.md, Proposition COP]. A once-occurring `klog(L)`-window must contain a boundary; next to it are windows at Hamming distance 1, so `D1 >= 2/57 > 1/32`. ∎ So the two-run words given in the near-power note as examples outside `H_NP0` are listed by an older row (also by `out12`: [x10-decoder-506.md](x10-decoder-506.md) §6.3 shows `R1mult`); they are not open witnesses.

**Proposition SPREAD (spread near-constant words at `h = L`).** [proved; verifier [H]] Let `L > 4^9` be prime and `k = klog(L)`. Let `S` be `a^L` with `f >= 2` positions changed, all to one letter `c != a`, with every cyclic gap between consecutive changed positions at least `k`, and with `2f < tau_0(L)` and `f(ceil(ln L) + 2) < 9L/10`. Then `S in C_506(L)` and `S` lies outside every `h = L` home class of the family, so `S in U(a)`. Example (`SPREAD2`): `L = 262147` (prime, `k = 55`, `tau_0 = 2901`), `S = C A^{x1 - 1} C A^{L - x1 - 1}` with `x1 = 131000`.

*Proof.* `S` is not constant and `L` is prime, so `S` is primitive; at `h = L` that is membership.

* `H_NP0`, `BRA_Q`, `BALC_Q ∩ {h = L}`: `D(S, 1) <= 2f < tau_0(L)` and `gcd(1, L) = 1`, so `S notin H_NP0` (Proposition COP); `BRA_Q ∩ P_L` and `BALC_Q ∩ {h = L}` lie in `H_NP0` (§2.1).
* `H_FM`: every `k`-window holds at most one changed position, and all changed positions carry `c` with at least `k - 1` letters `a` on each side. So every `k`-window holding a `c` occurs `f >= 2` times, and `a^k` occurs `L - fk >= 2` times, because `fk < (tau_0(L)/2) klog(L) < L - 1` for `L > 4^9`. So no `k`-window occurs once. (Also Lemma 1.2 of the `FMARK` note: an anchor needs `d_FM(L) = 5` changed positions at `L = 262147`.)
* `E_16` and `E_9`: the gaps are at least `k >= 55 > 15`, so the multiset of 16-windows is `f` copies of each of the 16 windows `a^i c a^{15-i}` plus `L - 16f` copies of `a^16`; it depends only on `f` and `L`. Changing one gap by `+1` and another by `-1` (choosing the pair so the multiset of gaps changes) gives a word with the same 16-spectrum whose multiset of gaps differs, which is not a rotation. So `S` is not 16-mer Euler-unique, and by `E_9 ⊆ E_16` not 9-mer rigid.
* `{k* <= 15}`: `a^15` repeats. `H_R1`: the arrow `a^8 c` out of the vertex `a^8` of `G_9` has multiplicity `f >= 2`, so `R1mult` fails. `H_V`: at least `L - f(ceil(ln L) + 2) > L/10` positions start `ceil(ln L) + 1` letters `a`, so (H) fails, as in the `FMARK` note's Proposition OUT. `A_dag`: empty for `L > 4^9`. Folding: `L` is prime, so only `q = 1`, whose class is the one-defect words. `ONEDEF0`: `f >= 2`. `H_ACAG^bal`: its members use three letters (`A`, `C`, `G`), and `S` uses two.
* The rows at `h > L` do not apply. ∎

At `L = 262147` the conditions allow every `2 <= f <= 1450` with gaps at least 55 [proved: `2f < 2901`, `f(13 + 2) < 9L/10`]. By Proposition OB of the `FMARK` note, an oracle that knows `S` places a single read correctly with probability at most `(3.7736 f + 0.6932)/ln L` [imported: full-length-marker-proposer-506.md, Proposition OB], which is below 1 only for `f <= 3` at this `L`; for larger `f` single reads can in principle be placed, but no short landmark exists.

### 2.3 The reduced family

[proved, from §2.1–§2.2; verifier [F]] The following seven branches are redundant: every truth of their home class lies in the home class of a kept branch, whose read constant is also far below `SHORT`'s, so `C` does not change.

| Retire | Because | Status of the containment |
| --- | --- | --- |
| `B_R1*` (16) | `W_R1 ⊆ H_WS` (`L >= 303`; `W_R1` needs `L >= 400`) | audited (map) |
| separated length certificate (17) | class (A) `⊆ H_WS` at `h > L`; `⊆ H_NP0` at `h = L`, so at `h = L` it is then listed through `NPOW0` (numerical beyond `L = 2000`, R-SEPG-4) unless `FMARK` or `BRA` lists it; `SHORT` at `L < 400` | Proposition RET-A (unaudited) |
| `BALC_1` (18) | `⊆` class (A) (the same `h = L` caveat) | Proposition RET-A (unaudited) |
| `B*` (26) | `W_band ⊆ H_gamma3` (same `h` and `L` range) | audited |
| `ONEDEF` (28) | `D1 ⊆ H_RMm` at `L >= 400`; `SHORT`, `G*` elsewhere | Proposition RET-D (unaudited) |
| `SEEDR` (41) | `H_SR ⊆ H_LM ⊆ ... ⊆ H_RMs`; `SHORT` at `L < 400` | audited (CT, XR2, CONT, CONT′) |
| `LMARK` (43) | `H_LM ⊆ H_XR ⊆ H_XR′ ⊆ H_RR ⊆ H_RMs` | audited |

The **reduced family** `F_min` is rows 1–15, 19–25, 27, 29–40, 42, 44–46: **`k = 39`** (35 distinct algorithms, counting the `R3` branch once). It is not minimal: `BRA_Q ∩ P_L ⊆ H_NP0` is also a proved containment, and the five `BRA` rows are kept only because `NPOW0` is numerical beyond `L = 2000`. Without `FMARK` it is `38`. The retirements also remove two of the judgement-level read constants (rows 17, 18). Retiring only the four audited ones (16, 26, 41, 43) gives `k = 42`.

[judgement] Optional: retire `BRA_2..6` (rows 11–15; `BRA_Q ∩ P_L ⊆ H_NP0`), giving `k = 34`. The near-power note keeps them (its repair R-NP-2), because `NPOW0` rests on sepgen's per-comparison bound, checked only numerically beyond `L = 2000` ([sepgen-506-review.md](sepgen-506-review.md), R-SEPG-4), while the `BRA` generators are analytic. This note agrees. Proving that bound for every `L` (§6 item 6) retires them. Already in `F_min`, the `h = L` parts of class (A) and of `BALC_1` are listed only through `H_NP0` (and `FMARK` or `BRA` where they apply), with the numerical caveat of R-SEPG-4 for `L > 2000`. This is the same trade that keeps the `BRA` rows. They are nonempty there: a random word of length 20000 has `D(S) >= 5a`, while every `BRA_Q` class is empty below `L = 22666`. Retiring `BRA` adds `BALC_Q ∩ {h = L}` (`Q >= 2`) to this set.

[judgement] Optional additions: `XREP-RMs+`, `XREP-RMm+` (Proposition HI′) list `HIGH-P` (§3.4) for two more branches (`k = 41`).

[judgement] Not retired, though plausible: the `k`-mer decoder inside `out_eu16` (`E_9 ⊆ E_16`, but row 8's class is stated inside the `H_10`/`T_16` frame of the `x10` notes); `ONEDEF0` inside folding (only for `L >= 2000`); the markers inside `H_MR` (the almost-constant note says no).

## 3. Open set, part (a): truths no branch lists

`U(a)` is the set of truths in `C_506(L)` that lie in no home class of `F_min`. By (B4) it is the intersection of the complements of the home classes; retiring redundant branches does not change it. Each regime below is simplified with §2 and the emptiness facts of the sources. The displayed sets are exact (equalities), unless they are marked "⊆". `U(a)` is nonempty, so list completeness is open: `SPREAD2` (proved) and `SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P` (membership in `C_506` numerical) are members. Here "member of `U(a)`" means that no branch is *proved* to list the truth; no truth is known on which the whole family fails.

### 3.1 `L < 400`, and `R4`

`U(a) ∩ {L < 400} = ∅` (`SHORT` on `h < K4`, `G*` on `h >= K4`) and `U(a) ∩ R4 = ∅` (`G*`) [imported: map §1.1].

### 3.2 `h = L`, `L >= 400`

[proved, set algebra on the table and §2]

```
U(a) ∩ R0 = P_L \ ( H_NP0 ∪ H_FM ∪ H_V ∪ H_ACAG^bal ∪ A_dag ∪ H_R1 ∪ {k* <= 15} ∪ E_16 ∪ E_9 ∪ Fold ∪ {a^{L-1} c} ),
```

because `BRA_Q ∩ P_L`, `BALC_Q ∩ {h = L}`, class (A) `∩ {h = L}` and sepgen's class lie in `H_NP0`. `A_dag = ∅` for `L > 4^9`, and `Fold = ∅` for `L < 2000` [imported]. So `U(a) ∩ R0 ⊆ NP0(L) = {D(S) < tau_0(L)}`, and more precisely every member has near shifts `N(S) = {g != 0 : D(S, g) < tau_0(L)}` that generate a subgroup of order above `P0(L)` (`P0 = 2` from `L = 31`, `6` from `12746`, `8` from at most `2^27 + 1`) [imported: near-power-proposer-506.md, §5]; in particular every truth with a near shift coprime to `L` (Proposition COP).

Named witnesses at `h = L`:

| Witness | In `C_506`? | Fails | Status |
| --- | --- | --- | --- |
| `SPREAD2`, and Proposition SPREAD's family (prime `L > 4^9`, `f >= 2` equal defects, gaps `>= klog(L)`) | yes, proved | `H_NP0` (COP), `H_FM` (no once-occurring window), `E_16`, `E_9`, every other `h = L` row | **open** [proved] |
| spread near-constant words with fewer than `d_FM(L)` defects (`3` at `L = 400`, `5` at `262147`, `9` at `10^12`) in every `klog(L)`-window | yes | `H_FM` (Lemma 1.2 of the `FMARK` note); `H_NP0` when a near shift is coprime to `L` | open where also outside `E_16` and `Fold` [judgement for the general family] |
| COP near powers `V^q` with defects isolated at the `klog(L)` scale | yes | `H_NP0` (COP, Proposition CAP), `H_FM` | open [judgement] |
| odd-length near squares with spread differences | yes | `H_NP0` at prime `L`; `H_FM` | open [judgement: the `FMARK` note §7.6] |
| two-run words `A^x C^{L-x}` | yes | `H_NP0`, `H_FM` | **listed** by the `k`-mer decoder (Proposition TR) |
| the `FMARK` note's Proposition OUT words (two clusters at `L = 262147`) | yes | every older row | listed by `FMARK` [imported] |
| the near-power note's near 4th power at `L = 1020` | yes | older rows | listed by `NPOW0` [imported] |

In words: at `h = L` the open truths are near-periodic words (a long constant or periodic pattern with a few changes) whose changes are too spread out for a landmark and whose near shifts generate too many shifts.

### 3.3 `L < h < 2L`, `L >= 400`

[proved, set algebra on the table and §2]

```
U(a) ∩ band = { S in C_506 : L < h < 2L, dmin(S) < tau_W(L) }
              \ ( H_NP(L, 16) ∪ H_MR ∪ H_GEM ∪ BALC_{2..6} ∪ H_gamma3 ∪ H_RMs ∪ H_RMm ).
```

`H_WS` gives `dmin < tau_W`, and `H_SR`, `H_LM`, `H_XR`, `H_XR′`, `H_RR`, `H_LW ∩ band`, `W_R1`, `W_band`, class (A), `BALC_1` and `D1` are absorbed (§2). Further: `BALC_Q ∩ band = ∅` for `h < 9.6 x 10^5` [imported: map §2.1]; `H_GEM` matters only for `h < 4L/3`; `H_NP` needs `L >= 456`; `H_gamma3 ∩ {h < 2L} ⊆ H_WS` for `L = 435` and every `444 <= L <= 10^6` [imported, numerical: map verifier [A]], so there it adds nothing. By Corollary WS-1 every member has a near-period: `D(S, s) < tau_W(L) + (h - L)` for some `s != 0` [imported: map, Corollary WS-1].

In words: two read-length stretches differ in fewer than `tau_W(L)` places, and the truth is not a gapped near power with at most 16 copies, not closed by the almost-constant relays, not rebuilt by the run proposers (some non-run stretch has no short certificate, a window has more than four copies, a medium run is shadowed, a dominant run has no meter, or (R5)/(R6+) fails), and has no short unique marker.

Named witnesses in the band:

| Witness | In `C_506`? | Status |
| --- | --- | --- |
| `E4` (900-letter exact repeat, `h = 1900`, `L = 1000`) | yes | outside `H_SR`; listed by `LMARK`, hence `XREP-RMs` [imported: long-genome-marker-proposer-506.md, §5.1] |
| `S_GP = A^{L-2} C A^{L-2} G` | yes | **listed** (Proposition GP-LM) |
| `E1`, `E3` (gray, no gap) | yes | listed by `SEEDR`, hence `XREP-RMs` [imported] |
| four-defect words at `{0, d, 2d, 4d}` and their mirrors | yes (at `L <= 24`) | outside `H_MR` at `L = 7, 8, 10..24`, listed by `SHORT` there; at `L >= 400` not computed [judgement: likely open when `d > k_S`, since then (R1) and (KR) fail around the repeated defect contexts] |
| `HOM` pair (`h = 40`, `L = 30`) | yes | listed by `H_MR` and `SHORT` [imported] |

No explicit band truth at `L >= 400` outside every row is on record [judgement: none is exhibited in the merged notes or in the `FMARK` note].

### 3.4 `2L <= h < K`, `L >= 400`

[proved, set algebra]

```
U(a) ∩ {2L <= h < K} = { S in C_506 : 2L <= h < K, dmin(S) < min(tau_LW(L, h), tier(L)) } \ ( H_RMs ∪ H_RMm ),
```

since `W_band ⊆ H_gamma3 = {dmin >= tier(L)}` inside `R2` and `D1 ⊆ H_RMm` [imported: long-genome-separated-proposer-506.md, §1.1 and Corollary LW-1; this note, Proposition RET-D]. In words: a read-length approximate repeat below both cut-offs, together with a failure of the run proposers' clauses.

Named witnesses (all at `L = 1000`; membership in `C_506` numerical, by the compacted BEST count in the cited verifiers; all have `dmin <= 149` (`0` for the five with a run of at least `L` letters, `81` for `O2`, `149` for `HIGH-P`), below `tau_LW(1000, h) = 223` and `tier(1000) = 289`, so they are outside `H_LW`, `H_gamma3`, `W_band`, and none is `a^{h-1} c`):

| Witness | `h` | Fails | Status |
| --- | --- | --- | --- |
| `SHADOW`: `A^1002 C A^600` in a random word | 6603 | (R3M) (a shadowed medium match), so both branches; also (R1) | **open** [imported: medium-and-dominant-runs-506.md §7, Lemma TB] |
| `SAMECTX`: `A^1002 C X`, `A^600 C X`, same 60-letter `X` | 7724 | (R1) at the long run's exits | **open** [imported, numerical] |
| `BAL`: `(AC)^2475` plus 50 shuffled letters | 5000 | (L\*) (`delta_b = 0`, no absent letter) and (R4) (`Omega = 57.1 > 23`) | **open** [imported: Lemma LM(4)] |
| `TWO`: `A^4500` and `(CGT)^400` with spacers | 6000 | (L\*) (`J = 2`, every letter used by a run word) and (R4) (`Omega = 47.9`) | **open** [imported] |
| `O2` mosaic | 7000 | (KR); (R1) (a count-1 window with no short certificate); `dmin = 81 < tau_LW = 223` | **open** [imported: long-genome-marker-proposer-506.md, Proposition OB item 3; long-exact-repeat-proposer-506.md §7 "Mosaics"] |
| `HIGH-P`: a 1100-letter stretch of period 300 | 5100 | (R1) at threshold `p_R(1000) = 249` | **open in `F_min`**; listed by the `+` instances (§2.3) [imported: periodic-run-counts-506.md §8] |
| `O1` (one `(L-1)`-window repeated twice) | 5000 | (KR) | listed by `XREP-RMs` (`O1 in H_XR`) [imported: long-exact-repeat-proposer-506.md §6] |
| `MED`, `MED3`; `DOM`, `DOM2`, `DOM4` | 7602–8602; 5000–5060 | GAP; (R4) | listed by `XREP-RMs`/`XREP-RMm` [imported: medium-and-dominant-runs-506.md §6] |
| `M1`–`M3`; `X1`–`X4`; `RUN` | 5002–12002 | (KRμ) or (U) | listed by `XREP-RMs` (through `H_RR`, `H_XR′`) [imported] |
| `LWSEP`'s near square (`h = 2500`) and planted local repeat (`h = 5000`) | 2500, 5000 | `dmin` between `tau_LW` and `tier` | listed by `LWSEP` [imported] |
| more than 4 copies of a non-run `(L-1)`-window; (R5) or (R6+) failures | — | (R2); (R5); (R6+) | not excluded; no member of `C_506` built [judgement] |
| `IL`, `N2` (interleaved repeats; one-mismatch repeat) | — | — | **not in `C_506`**, so they need no branch [imported: long-exact-repeat-proposer-506.md, Theorem CH, Corollary NR] |

### 3.5 `R3`, `L >= 400`

[proved, set algebra] `U(a) ∩ R3 = (R3 ∩ C_506) \ (H7^{<=19} ∪ arms ∪ H_LAP ∪ H_LW ∪ H_RMs ∪ H_RMm)`. It is contained in `Res400 ∪ {truths needing Q > 19}` of [x7-q3-506.md](x7-q3-506.md) §6.1. One branch at any fixed design value `Q7` costs one unit (map §3.6), so the second part can be shrunk to `{truths needing Q > Q7}` for any fixed `Q7` without changing `k`; no fixed `Q7` removes it [imported: map §2.1]. `Res400` contains listed members (the counter words of the `LMARK` note's Proposition R3M and of the `XREP` note's Proposition R3X) and the period-201 residual truth of [x7-q3-506.md](x7-q3-506.md) §7.6, whose membership in `H_RMs ∪ H_LW` was not checked [judgement]. No named open witness in `R3` is on record.

### 3.6 Summary of part (a)

[proved, §3.1–§3.5] `U(a) ⊆ {L >= 400} ∩ (R0 ∪ R1 ∪ R2 ∪ R3)`, equal on each regime to the set displayed there, and nonempty at `h = L` (proved) and at `2L <= h < K` (numerical membership). Whether it is nonempty in the band and in `R3` is not known [judgement].

## 4. Open set, part (b): the contests

`U(b) = U(b)(n, delta)` is the set of listed truths (`S in C_506 \ U(a)`) that are not resolved at family size `k`, read count `n` and confidence `delta` (resolution depends on `n` through LO-F(3)(a) and (c) and on `(n_2, delta)` through the menu certificates): some rival `g in C_{|S|}`, not a rotation of `S`, with `|g| <= |S|`, meets none of the sufficient conditions of Theorem LO-F(3) and Proposition LO-CP [imported: length-ordered-tournament-506.md, Theorem LO-F; map, Propositions LO-CP and LC-K]. Below, `C` is the family's constant; values are given at `C = 18 x 2^4140 + 1` (a lower bound for the constant of every family containing `SHORT`; every range below increases with `C`) and at the smallest admissible contest constant `C = C_LO(k)`, which is what a family with small `c_q` would have. Values at `k = 39`; at `k = 46` in brackets [numerical, exact rational brackets; verifier [K]].

**Fast for every truth below a constant size (cheap phase, LO-CP).** [imported: map, Proposition LO-CP at family size `k <= 128`] Every truth with `|S| <= (1 - 10^-6)(1 - 1/C) C/R(k)` is resolved by the cheap phase alone: `|S| <= 2^4137.857` (`2^4137.831`) at the family constant; `8.58 x 10^12` (`9.95 x 10^12`) at `C_LO(k)`. At `|S| = L` this is `L <= C/R(k)`.

**Subsampled exact contest.** `TOUR6_B` of [subsampled-exact-contest-506.md](subsampled-exact-contest-506.md) is a `B`-known tournament and is not a menu item of `LOTOUR-F`; its cheap-phase content (Corollary CP, `B <= C/71.6` at `k <= 16`) is what LO-CP moves to the length-ordered rule with `R(k)` in place of `71.6` [imported: map §3.3]. Its residual condition (R0) (`h > Psi_4 = floor(C/38.9)` and the FFT condition) therefore does not enter `U(b)`; inside `LOTOUR-F` its role is played by `|S| > C/R(k)` [proved, by reading the two algorithms].

**Fast at every size, by kind.** [imported: Theorem LO-F(3) at family size `k`]

* `|S| = L`: resolved if `S` is `tau_*(L)`-separated, or more generally if every length-`L` rival has `beta^(S, g) <= 0.405` (SEP\*, `m_1 = ceil(ln(8k/delta)/0.0162)` votes, guard `C >= C_SEP(k) <= 3.72 x 10^10`); and whenever the promise holds at some `B' > L`.
* `|S| > L`: same-length rivals are never near-twins (settled by the cheap phase); shorter rivals with `D_B >= kappa_k L/|S|^3` (`C c_B kappa_k = 18.371`, `[18.701]`) are settled by the cheap phase; near-twins are settled by the `TOUR5_B` menu: Theorem G when the gain is `Gamma <= G0'(k) = 0.00901 C` (`[0.00884 C]`); the one-marginal contest for every pair when `L <= (49/225) C c_B/(a_8(k) + 0.004)`, which is `1.02 x 10^9` (`[1.18 x 10^9]`) at `C_LO(k)` and `2^4124.82` (`[2^4124.79]`) at the family constant; Corollary A's aggregated items at `Q_LC'(k) = 3.41 x 10^-4 C` (`[3.34 x 10^-4 C]`) and `Q_B'(k) = 5.63 x 10^-8 C` (`[5.51 x 10^-8 C]`); Lemma TP at `rho_LC'(k) = 45.15/C` (`[46.10/C]`); Corollary CF1's defect-pattern item at `m <= 5.2 x 10^6`; and the shifted ELL item of step 3b when both words are ELL-cheap for the pair. Formulas: map §3.6, "Menu thresholds at family size `k`", with `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `c_A = 0.0154`.

**The residual.** [imported: length-ordered-tournament-506.md §7; uniform-near-twin-contest-506.md, Theorem 5 and its residual class; near-twin-residual-506.md, Theorem R; tournament-bl-logsep-506.md, Lemma S] A listed truth is in `U(b)` only if `|S| > (1 - 10^-6)(1 - 1/C) C/R(k)` and one of the following holds.

* (`B = L` type, `|S| = L`.) `L > (1 - 10^-6)(1 - 1/C) C/R(k)` (so `L > 2^4137.857` at the family constant); `4^L (|S| + 1) > n` (LO-F(3)(a)); no `B' > L` has `n >= C N*(B', L, delta)`; `S` is not `tau_*`-separated; and some length-`L` rival has `beta > 0.405`. By Lemma S of the logsep note both words then agree except at fewer than `ln(L/0.40)/1.255` positions [imported].
* (near-twin type, `|S| > L`.) `4^L (|S| + 1) > n` (LO-F(3)(a)); some shorter rival `g` is a near-twin at scale `|S|` with (R1) gain `Gamma(S, g) > G0'(k)`; (R2) `L lcm(|S|, |g|)^2/|S|^4 > Lambda(k, C) := (49/225) C c_B/(a_8(k) + 0.004)`, hence `L > Lambda(k, C)`; (R3) every aggregated menu item, every product contrast, the DP item and the step-3b item fail their certificates. With `Lambda` in place of `5.5 x 10^8`, Theorem R(1) gives `gcd(|S|, |g|) < sqrt(L/Lambda)` and both length quotients above `sqrt(Lambda L)` [proved: the same argument, from `lcm = |S| |g|/gcd`, `L <= |g| <= |S|`]; items (2)–(5) of Theorem R hold with the same substitution [judgement: their proofs use (R2) only through this bound and (R3) through Corollary A at the moved threshold, R-LO-10].

[judgement] For reference, at `k <= 16`, `C = 3 x 10^14` and target `delta/(4k)` the merged thresholds were (R1) `G0 = 3.3 x 10^12`, (R2) `5.5 x 10^8`, (R3) `Q_B = 2.1 x 10^7`, and `TOUR6_B`'s (R0) `Psi_4 = 7.71 x 10^12` [imported]; all of them scale linearly with `C`. Both residuals are **not excluded**, and none is known to be nonempty: no truth is exhibited in either, and a failure of every sufficient condition does not mean the tournament fails. So the fast-contest obligation FC is open. Listed truths that are not `tau_*`-separated exist at every `L >= 400`: the members `A^{L-k} U_k` of Proposition NE of the `FMARK` note have `D(S, 2) = 4 < tau_*(L)` [proved: shifting by 2 maps the alternating block onto itself, and only the two letters on each side of the block differ; verifier [H] at `L = 400, 1000, 10^4`]. So the first residual's emptiness turns on the log-close rival condition alone. Because `U(b)` lies beyond `2^4137` letters at the family constant, it is irrelevant at every physical size; it is part of the uniform statement only.

## 5. Theorem M2-C: milestone 2 in its current conditional form

Let `F_min` be the reduced family of §2.3 (`k = 39`) and `C = max(18 max_{q in F_min} c_q + 1, C_LO(39)) >= 18 x 2^4140 + 1` (equality unless a judgement-level constant of rows 19–24 and 29 is larger, or `K_M > 2^4123`). `C` is absolute because every `c_q` is and `K_M` (Lemma M of [tournament-bgl-506.md](tournament-bgl-506.md)) is, although `K_M` is not quantified there.

**Theorem M2-C.** [proved, composed from the cited audited statements, with the inputs listed below] For every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every `S in C_506(L)` with `|S| <= B` and every `n >= C N*(B, L, delta)` with `S notin U(a) ∪ U(b)(n, delta)`, the length-ordered tournament `LOTOUR-F` run with `F_min` outputs a rotation of `S` with probability at least `1 - delta`. On every input it uses worst-case `O(nL)` word-RAM work for `n >= 1` (`O(nL + L)` at `n = 0`), including the branch calls, the membership filter and writing the output, and it receives only `n`, `L`, `delta` and the reads. So `LOTOUR-F` over `F_min` is `(C, delta)`-optimal in worst-case `O(nL)` for every truth outside `U(a) ∪ U(b)(n, delta)`. An `n`-free superset is obtained by dropping the conditions on `n`.

*Proof, each step against its cited statement.*

1. *Admissible branches.* Each row of `F_min` satisfies (B1) and (B3) and is raw-complete on its home class [imported: the source of each row, §1.1], through the conversions of [list-completeness-map-506.md](list-completeness-map-506.md) §2.1 ("Conversions": drop the certificate, TC §1; `X5(2)`–`X5(4)`, R-TC-3; raw completeness, R-TC-8). Checked: rows 44–45 in their audited form (`XREP-RM` with R-MD-1's per-block `k`-mer memo; without it (B3) is not proved), row 46 with work at most `3 W_blk` per block under the guard `g W_blk <= nL` (R-FM-5, so the `O(nL + L)` bound holds with constant 3), row 40 with its numerical per-comparison bound. (B2) at every `B >= |S|` is equivalent to (B2) at `|S|` [imported: length-ordered-tournament-506.md §6].
2. *First half.* `S notin U(a)` gives some `q in F_min` with `S in H_q` (definition of `U(a)`). Run as in Theorem LO-P's first half on `floor(n/2)` reads, `q` returns a rotation of `S` with probability at least `1 - delta/2`, since `n >= (18 c_q + 1) N*(B, L, delta)` and `N*(|S|) <= N*(B)` [imported: length-ordered-tournament-506.md, Theorem LO-P and §6; m2-plugin Lemma 1(b)]. The membership filter keeps `S` (Lemma M of [tournament-bgl-506.md](tournament-bgl-506.md)), and the per-candidate Guard M keeps it because `C >= 17500 k K_M` [imported: map, Proposition LC-K, step 3]. Checked: Theorem LO-P's first half is stated for every family of raw-complete branches with `C >= 18 max c_q + 1`; nothing in it depends on `k` beyond the union budget, which LC-K re-derives.
3. *Second half.* `S notin U(b)(n, delta)` and `S` listed means `S` is resolved. Theorem LO-F(2) holds at family size `k = 39 <= 128` for every `C >= C_LO(39)` [imported: map, Proposition LC-K], with total error at most `0.8279 delta` including the first half's `delta/2` [proved arithmetic; verifier [K]]. LO-CP is one of the sufficient conditions for resolution (item (d)) [imported: map §3.3]. So the output is a rotation of `S` with probability at least `1 - delta`. Checked: LC-K's statement covers exactly LO-F items 1–3 with `kappa_k` and the menu targets `delta/(8k)` at this `k`, which is how §4 reads them.
4. *Time.* `LOTOUR-F` costs `O(k^2 nL)` plus the branch calls [imported: Theorem LO-F(1); map §3.6 step 8]; each branch call costs `O(nL + L)` on every input by (B3); `k = 39` is absolute. ∎

Theorem M2-C is milestone 2 in conditional form: it holds for every truth outside `U(a) ∪ U(b)(n, delta)`. Milestone 2 itself is the same statement with `U(a) = U(b) = ∅`. By §3, `U(a)` is nonempty; by §4, `U(b)` lies beyond `2^4137.8` letters and is not excluded [proved, from §3–§4].

**Inputs that are not fully proved.** [judgement on their weight]

* `NPOW0` (row 40) rests on sepgen's per-comparison bound, numerical beyond `L = 2000` (R-SEPG-4). It matters for the `h = L` truths listed only by `NPOW0`: the `tau_0`-separated ones (among them, since rows 17 and 18 are retired, the `h = L` parts of class (A) and of `BALC_1`) and the near powers off small subgroups. For `L >= 22666` the `BRA` rows list their part analytically.
* The read constants of the session-44/45/46 rows kept in `F_min` (rows 19–24), and the monotone lap (row 29, "a sufficiently large fixed integer `C = C_Q`"), are stated as "sufficiently large absolute" in their notes; their raw conversions are judgement (map §2.1).
* The monotonicity in `Q` of the multi-cycle arm class `H7M^Q` inside `out_7^{(19)}` is judgement (map §3.6).
* `K_M` is not quantified; `C_LO(k)` is quoted at `K_M = 10^9` (map §3.6).
* Propositions RET-A, RET-D (used for three retirements) are unaudited. Without them use the merged family: Theorem M2-C holds verbatim at `k = 45` (budget `0.8346 delta`, `C_LO = 7.875 x 10^14`) and `k = 46` (budget `0.8357 delta`, `C_LO = 8.05 x 10^14`), and `U(a)` is unchanged except that without `FMARK` the `FMARK`-listed `h = L` truths join it.

**For milestone 3 (Lean).** Merged: Lemma 1 of the LO note (`shortest_unbeaten_eq_truth`, `AssemblyP1/LengthOrderedRule.lean`). Pending: the finite likelihood-ratio Markov lemma behind LO Lemma 2(a) (`lr_markov`, `lr_markov_pi`, in `LikelihoodRatioMarkov.lean`, note `lean-506-lr-markov-506.md`). The next layers in order of size: (1) the arithmetic of LC-K at `k = 39` (budget, `C_LO`, `R(k)`); (2) the combinatorial containments of §2 (KR1, XR2, CT, CONT, CONT′, RET-A, RET-D, GP-LM, TR), all elementary; (3) the step-by-step composition above, with each branch's raw completeness as an axiom.

## 6. Next steps

Ordered by how much each would remove, with a difficulty estimate [judgement throughout].

1. **Placement-free proposer at `h = L` for near-periodic words** (`SPREAD`, COP near powers, odd near squares). It removes the whole proved part of `U(a) ∩ R0`. Proposition OB rules out per-read placement for the sparsest words; the known placement-free route counts letter pairs at all gaps in `O(nL log L)`. Wanted: an `O(nL)` statistic that finds the defect positions of a near-constant or near-periodic word, for example pair counts at `O(1)` well-chosen gaps once the period is known, or gapped markers found by a sparse correlation and certified like `FMARK`'s test B. Hard; the main conceptual gap.
2. **Two-block certificates for non-run windows, and a start-anchored two-block test** (`SAMECTX`, `SHADOW`, probably `O2` and many band near-repeats). Replace (R1)'s "short contiguous certificate" by "the first `k` and last `k` letters of the window, with the same count", reusing Lemma TB and the head-flow bookkeeping. It attacks the clause that most long-genome failures share, in all of `R1`–`R3`. Moderate.
3. **Meters for dominant runs**: pair statistics for `BAL` (Lemma LM for contiguous 2-mers, about 5 times the meter's cost) and a weight vector vanishing on every run word's composition for `TWO` (exists for `J <= 3`). Moderate; close to Lemma LM.
4. **Add `XREP-RMs+` and `XREP-RMm+`** (`HIGH-P`; already proved, Proposition HI′): two branches, `k = 41`. Easy; a bookkeeping decision.
5. **A census of the band at `L >= 400`**: sample band truths with `dmin < tau_W` (near-constant with repeated contexts, near powers with extra shifts, `SHADOW`-like, the four-defect mirror shapes) and test every band class mechanically. Says whether §3.3 is nonempty in practice. Easy (numerical).
6. **Proof hygiene for milestone 3**: an analytic proof of sepgen's per-comparison bound for every `L > 2000` (then `BRA` retires, `k = 34`); explicit raw constants for rows 19–24, or their retirement by a containment; a quantified `K_M`; an audit of RET-A and RET-D. Easy to moderate; high value for Lean.
7. **`R3`**: check which part of `Res400` the long-genome classes cover, starting with the period-201 residual truth of x7-q3 §7.6. Easy to moderate.
8. **Contests (part (b))**: matters only beyond `2^4137` letters; for the uniform statement, the emptiness of the near-twin residual (Theorem R) and the `B = L` log-close contest. Hard; lowest practical priority.

## 7. Stale lines of the gap map, with replacement text

The [M2 gap map](m2-gap-map-506.md) dates from 2026-12-13: its §1 paragraph on `T`, its tree, its summary and its ledger describe the certificate route, and two NOTE lines carry family counts (`125`, `127`) that the LC-K audit corrected. Below, each `gapmap-old` block is an exact substring of the merged gap map at `0ca670fe` that occurs exactly once, and the `gapmap-new` block is its replacement. Together they add five entries (E44–E48); G3 and G4 are dropped, so E30's label is left unchanged: the merged map audit checker `verify_506_list_completeness_map_audit.py` line 557 expects `LABEL: PROVED-UNAUDITED`, and changing that label requires editing that checker too. Applied together, and with this note merged next to the gap map (E44, E47 and E48 cite it), they keep [verify_506_m2_gap_map.py](verify_506_m2_gap_map.py) and the merged map audit checker `verify_506_list_completeness_map_audit.py` passing: every tree entry is used once, every label agrees with its entry and its quoted status, and every cited note and section exists. Verifier [G] applies them to a copy and runs both.

**G1** (§1, the last paragraph):

~~~gapmap-old G1
part of `T`. `T` is **CONDITIONAL** on the five branch obligations
`X6'`-`X10'` being promise-certified on their full home classes
(Theorem 3.1''); `X6'` is now proved, and the newer shared-verifier
composition states the remaining condition as `X7'`-`X10'` plus the named
`R2` and near-periodic bands, with an explicit absolute constant (E02).
~~~

~~~gapmap-new G1
part of `T`. `T` is **CONDITIONAL** on the five branch obligations
`X6'`-`X10'` being promise-certified on their full home classes
(Theorem 3.1''); `X6'` is now proved, and the newer shared-verifier
composition states the remaining condition as `X7'`-`X10'` plus the named
`R2` and near-periodic bands, with an explicit absolute constant (E02).

Update (2026-12-24, head-to-head route). The certificate route above is
superseded for M2 by the length-ordered tournament
([length-ordered-tournament-506.md](length-ordered-tournament-506.md),
[list-completeness-map-506.md](list-completeness-map-506.md)): no
certificate, `(P-sound)` clause, `VERIFY_u` tag or guard half is needed,
only raw completeness of a fixed family of fast branches (list
completeness, LC) and resolution of every listed truth by the fast
contests (FC). `T` by this route is CONDITIONAL on LC and FC (E44); the
current family, its open sets and the conditional theorem are in
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md). The
entries E01-E43 keep their labels as statements, but O5, O7, O8 and the
guard and certificate entries are not on the head-to-head path.
~~~

**G2** (tree, insert the head-to-head nodes above the certificate route):

~~~gapmap-old G2
- M2 target `T` (on `X6'`-`X10'` promise certification) [CONDITIONAL] (E01)
~~~

~~~gapmap-new G2
- M2 target `T` by the head-to-head route, on list completeness and fast contests (supersedes the certificate-route node below for M2) [CONDITIONAL] (E44)
  - Theorem LO-P, length-ordered tournament in polynomial time [PROVED-AUDITED] (E45)
  - Theorem LO-F at family size `k <= 128` (Proposition LC-K) [PROVED-AUDITED] (E46)
  - LC: list completeness on `C_506(L)`, part (a) of the open set [OPEN] (E47)
  - FC: every listed truth resolved by the fast contests, part (b) [OPEN] (E48)
- M2 target `T` (on `X6'`-`X10'` promise certification) [CONDITIONAL] (E01)
~~~

**G5** (settling entries for the new nodes, inserted before E01):

~~~gapmap-old G5
```
ENTRY E01
~~~

~~~gapmap-new G5
```
ENTRY E44
NODE: M2 target T by the head-to-head route (length-ordered tournament over the fast family), conditional on the open sets U(a) and U(b)
LABEL: CONDITIONAL
NOTE: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §5
STATUS: <<Theorem M2-C is milestone 2 in conditional form>>

ENTRY E45
NODE: Theorem LO-P, length-ordered tournament in polynomial time
LABEL: PROVED-AUDITED
NOTE: [length-ordered-tournament-506.md](length-ordered-tournament-506.md) §3
STATUS: <<**Theorem LO-P.** [proved]>>
AUDIT: [length-ordered-tournament-506-review.md](length-ordered-tournament-506-review.md) §Verdict
AUDIT-STATUS: <<**PASS with repairs R-LO-1..R-LO-10.**>>

ENTRY E46
NODE: Theorem LO-F at family size k <= 128 (Proposition LC-K)
LABEL: PROVED-AUDITED
NOTE: [list-completeness-map-506.md](list-completeness-map-506.md) §3.6
STATUS: <<**Proposition LC-K.** [proved]>>
AUDIT: [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md) §Verdict
AUDIT-STATUS: <<**PASS with repairs R-LK-1..R-LK-6.** Proposition LC-K is correct.>>

ENTRY E47
NODE: LC, list completeness on C_506(L) (part (a) of the open set)
LABEL: OPEN
NOTE: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3
STATUS: <<`U(a)` is nonempty, so list completeness is open>>

ENTRY E48
NODE: FC, every listed truth resolved by the fast contests (part (b) of the open set)
LABEL: OPEN
NOTE: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §4
STATUS: <<So the fast-contest obligation FC is open.>>

ENTRY E01
~~~

**G6–G9** (the four open-leaf headings O1–O4; a head-to-head paragraph after each):

~~~gapmap-old G6
### O1. `X7'` on the general dense-intermediate regime `R3` (E10)
~~~

~~~gapmap-new G6
### O1. `X7'` on the general dense-intermediate regime `R3` (E10)

**Head-to-head form (2026-12-24).** Under the length-ordered tournament
only list completeness is needed on `R3`, `L >= 400`: no certificate and
no `(P-sound)`. Listed there: `H7^Q` for `Q <= 19` with the four arms,
the monotone lap, `LWSEP`, `XREP-RMs` and `XREP-RMm`. Open: the rest of
`Res400` and the truths needing `Q` above any fixed design value
([list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3).
~~~

~~~gapmap-old G7
### O2. `X8'` on the residual middle band `R2_open` (E13)
~~~

~~~gapmap-new G7
### O2. `X8'` on the residual middle band `R2_open` (E13)

**Head-to-head form (2026-12-24).** Only list completeness is needed. At
`2L <= h < K`, `L >= 400`, the unlisted truths are exactly those with
`dmin < min(tau_LW(L, h), tier(L))` outside the two `XREP-RM` classes;
named open members are `SHADOW`, `SAMECTX`, `BAL`, `TWO`, the `O2` mosaic
and `HIGH-P`. For `6L/5 <= h < 2L` see the band entry of
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.
~~~

~~~gapmap-old G8
### O3. `X9'` on the full near-full band `R1` (E16)
~~~

~~~gapmap-new G8
### O3. `X9'` on the full near-full band `R1` (E16)

**Head-to-head form (2026-12-24).** Only list completeness is needed. In
the band `L < h < 2L`, `L >= 400`, the unlisted truths have
`dmin < tau_W(L)` and lie outside the near-power, almost-constant, marker,
bounded-ambiguity, `H_gamma3` and `XREP-RM` classes; no explicit member is
on record ([list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3).
~~~

~~~gapmap-old G9
### O4. `X10'` decoder remainder at `B = L` (E22)
~~~

~~~gapmap-new G9
### O4. `X10'` decoder remainder at `B = L` (E22)

**Head-to-head form (2026-12-24).** No `VERIFY_u` certificate and no
`(P-sound)` are needed, only list completeness at `h = L`, `L >= 400`.
The unlisted truths are primitive words outside `H_NP0`, `H_FM` and the
`x10`, rigid, folding and one-defect rows; their near shifts generate a
subgroup of order above `P0(L)`. A proved member is a long run of one
letter with two equal letters changed far apart at a prime read length
above `4^9` ([list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3).
~~~

**G10** (the summary):

~~~gapmap-old G10
M2 closes if O1, O2, O3, O4 and O5 are all proved (each on its full home
class, with the certificate interface), or if O7 supplies the `(P-sound)`
halves while O1-O4 supply `(P-complete)`. O6 is closed and only helps
O4's `E_15` piece.
O8 is not on the critical path. No single leaf closes M2.
~~~

~~~gapmap-new G10
Head-to-head route (2026-12-24, E44): M2 closes when the fixed fast
family lists every truth (LC, E47) and the fast contests resolve every
listed truth (FC, E48). The family has 46 fast branches (46 merged), 39
after removing branches whose classes are contained in others (three of the
seven removals rest on this note's unaudited Propositions RET-A and RET-D);
the open sets of both parts and the conditional theorem are in
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md). O5,
O7 and O8 are not needed on this route, and O1-O4 become completeness-only.

Certificate route (2026-12-13, superseded for M2): M2 closes if O1, O2,
O3, O4 and O5 are all proved (each on its full home class, with the
certificate interface), or if O7 supplies the `(P-sound)` halves while
O1-O4 supply `(P-complete)`. O6 is closed and only helps O4's `E_15`
piece. O8 is not on the critical path. No single leaf closes M2.
~~~

**G11** (NOTE line of 2026-12-24 on the map; the count `125` was corrected by R-LK-1):

~~~gapmap-old G11
which covers the map's own `k = 125` fast branches (`R3` schedule `Q <= 19`)
~~~

~~~gapmap-new G11
which covers the map's own fast family (`k = 35` after the LC-K audit's repair R-LK-1; the earlier count `125` assumed one branch per `Q <= 19`)
~~~

**G12** (NOTE line of 2026-12-24 on the bootstrap note):

~~~gapmap-old G12
The fast family becomes `k = 127 <= 128`, inside Proposition LC-K of the map (one more branch fits; beyond 128 LC-K's cheap phase and `C_LO(k)` need re-deriving).
~~~

~~~gapmap-new G12
The fast family becomes `k = 37 <= 128` (the map's `35` after the LC-K audit's repair R-LK-1, plus `TWIN` and `TWIN0`), inside Proposition LC-K of the map.
~~~

**G13** (a NOTE line for this note, after the last NOTE line of the summary section):

~~~gapmap-old G13
## 4. Inconsistencies found (proposed corrections only; no note edited)
~~~

~~~gapmap-new G13
NOTE (2026-12-24): [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (audited with repairs) consolidates the head-to-head route: the fast family is `k = 46` (46 merged), a reduced family of `k = 39` by containments (`SEEDR`, `LMARK` in `XREP-RMs`; `B_R1*` in `WSEP`; `B*` in `B_gamma3`; and, by its unaudited Propositions RET-A and RET-D, the two near-full separated certificates and `ONEDEF`), not minimal since `NPOW0` is numerical beyond `L = 2000`, the exact open set of list completeness per regime with named witnesses, the contest residual `U(b)(n, delta)` (beyond `2^4137` letters, not excluded), and Theorem M2-C, milestone 2 conditional on both open sets. No existing leaf label is changed; five new entries (E44–E48) are proposed; milestone 2 not claimed.

## 4. Inconsistencies found (proposed corrections only; no note edited)
~~~

**G14** (the ledger's next packet):

~~~gapmap-old G14
**Recommended next packet.** Attack the shared `(P-sound)` self-check (O7)
first, with a `B`-scaled separation lemma and the `(O3)`/`|g| <= B` items;
in parallel, the `X10'` remainder pieces have the most audited infrastructure
(`H_R1` slice, `Psi_long` guard, `x10-np1` obstruction), so the next concrete
decoder target is `RES \ H_R1` or the `NP1-home \ VC` certificate. `X7'` at
`Q >= 3`, `X8'` on `R2_open` and `X9'` on `R1 \ W_R1` each still need a
correct general branch before a certificate.
~~~

~~~gapmap-new G14
**Recommended next packet.** Attack the shared `(P-sound)` self-check (O7)
first, with a `B`-scaled separation lemma and the `(O3)`/`|g| <= B` items;
in parallel, the `X10'` remainder pieces have the most audited infrastructure
(`H_R1` slice, `Psi_long` guard, `x10-np1` obstruction), so the next concrete
decoder target is `RES \ H_R1` or the `NP1-home \ VC` certificate. `X7'` at
`Q >= 3`, `X8'` on `R2_open` and `X9'` on `R1 \ W_R1` each still need a
correct general branch before a certificate.

**Update (2026-12-24, head-to-head route).** The packet above targets the
certificate route, which is superseded for M2. The highest-leverage open
piece is list completeness at `h = L` for near-periodic words with spread
defects: an `O(nL)` placement-free proposer. Next, two-block certificates
and length meters for the run proposers at `h >= 2L` (`SHADOW`, `SAMECTX`,
`BAL`, `TWO`). The ranked list is in
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §6.
~~~

## 8. Verifier

[verify_506_list_completeness_map_v2.py](verify_506_list_completeness_map_v2.py) (standard library, `python3 -I`; it looks for `docs/research/` next to itself, then in `repo/docs/research/` beside it) prints `OK: 644471 checks passed (9 blocks: F K W D C H L T G)` in about 25 s and exits 0; on any failure it prints the failing check and exits 1. `--mutate` replaces one claim in each block by a false variant and must make every block fail; it then exits 1. Blocks:

* **[F]** The family table: parses §1.1, counts `46` rows (46 merged), the reduced family `39` (rows retired: 16, 17, 18, 26, 28, 41, 43), the optional `34`, the count history, the reduced-family non-minimality caveat, and that every retired row names a containment in §2.3.
* **[K]** Family-size arithmetic in exact rationals with rational brackets of `ln 2` and `ln k`: `R(k)`, `a_c(k)`, `4 a*(k)`, the LO-F budget and `C_LO(k)` at `k = 34, 39, 45, 46` against the §1.3 table; the LO-CP ranges at `C_LO(k)` and at `18 x 2^4140 + 1` (`log2` values); the one-marginal range `Lambda`, `G0'`, `Q_LC'`, `Q_B'`, `rho_LC'` at `k = 39, 46` against §4; and the note wording for `U(b) = U(b)(n, delta)`, both `4^L (|S| + 1) > n` bullets, the `B = L` residual threshold, the Theorem M2-C quantifier with `S notin U(a) ∪ U(b)(n, delta)`, the `n`-free superset sentence, row 29's judgement list, and the `K_M > 2^4123` equality caveats.
* **[W]** Proposition RET-A: `tau_W(L)` computed exactly from map §3.1 for every `400 <= L <= 2 x 10^5`, `5a >= tau_W(L)` and `tau_W(L) <= 2L/5 - 1` there; the tail inequality on a grid to `10^60`; `5a >= tau_0(L)` for `2 <= L <= 2 x 10^5` with margin, and the analytic constants; `24 a_h' >= 5 a_h` for `A_1 = 47`; the repaired RET-A(ii) bound `(3.031 + 3.188 + 2/0.83) sqrt(L ln L) <= 8.7 sqrt(L ln L)`, with no false bound.
* **[D]** Proposition RET-D: the clauses (R1), (R2), (R3M), (R5), (L\*) and `J = 1` computed from their definitions for `a^{h-1} c` on every `12 <= L <= 40` and every third `h` in `(L, 3L]` (small analogues; the class needs `L >= 400`, so this checks the combinatorics, not the class), and at `L = 400`, `h in {401, 799, 1600}`; and, so that the (R3M) test has teeth, a small `SHADOW` analogue at `L = 100` that fails it (under `--mutate` the check is disabled so that analogue catches).
* **[C]** Lemma KR1 and the certificate core of Lemma XR2 on every binary word with `h <= 10` and every `L < h`, cap `k <= L - 1`; Proposition GP-LM: (KR) for `S_GP(L)` at `L = 400` and on small `L`.
* **[H]** Propositions TR and SPREAD: Euler-circuit enumeration of `G_9` for `A^x C^{L-x}` (`18 <= L <= 30`, every `9 <= x <= L - 9`), and for a spread two-defect word (at least two cyclic words with its 9-mer spectrum); the 16-spectrum identity for gap sequences with `f = 2, 3` at small `L` and for `SPREAD2` at `L = 262147`, by enumeration; no once-occurring 55-window in `SPREAD2`; `D(S, 1) = 4`; the `H_V` count; primality of `262147`, `klog(262147) = 55`, `tau_0 = 2901`, `tau_* = 23`, `d_FM`, and the bound `f <= 1450`; `D(S, 2) = 4` for Proposition NE's members at `L = 400, 1000, 10^4`; the BEST count `Phi_16 = prod_{j=1}^{f-1}(L - 16f + j)/f!` checked for `f = 2, 3, 5, 17` at `L = 400` against the direct BEST determinant and for every `f = 2..1450` at `L = 262147`; and the SPREAD wording that `a^k` occurs `L - fk >= 2` times and that `H_ACAG^bal` members use three letters.
* **[L]** Every relative link of this note resolves in `docs/research/` (this note itself may sit next to the script), every `note.md §N` section citation names an existing heading (126 links and section citations), and no unmerged note is linked (the `FMARK` files are merged and linked).
* **[T]** Every theorem, proposition or lemma name cited in §1–§5 occurs in its source note (106 name/source pairs, plus 34 content checks), and the `FMARK` names are read from `docs/research/` only.
* **[G]** The gap-map replacements: each `gapmap-old` block occurs exactly once in the merged gap map; all are applied to a copy of `docs/research/` (other files linked, this note copied in); the merged gap-map verifier passes on the copy (`OK: 1909 gap-map checks passed`) and the merged map audit checker `verify_506_list_completeness_map_audit.py --repo <copy>` passes (OK: 814264 checks passed).

Not checked: the merged theorems imported in §1–§5 (by reading); the probabilistic content of any branch; the numerical membership facts of the long-range witnesses (they are the cited notes' verifier outputs); the reading of Theorem R's items (2)–(5) at the moved threshold.

## Ledger

**Question.** Give an exact, current map of list completeness for #506 milestone 2 (the fast family, its containments, a reduced family, the open sets of both parts, the conditional M2 statement, next steps, and the stale gap-map lines), as the reference for milestones 3 and 4.

**Result.** (1) The fast family has `k = 46` branches (46 merged at `9b85b6e`: 45 at `0ca670fe` plus `FMARK`); `C_LO(46) = 8.05 x 10^14`, `R(46) = 80.941`. (2) Seven branches are retired in the reduced family, four of them by audited containments (`B_R1*`, `B*`, `SEEDR`, `LMARK`) and three by the new Propositions RET-A and RET-D (separated length certificate, `BALC_1`, `ONEDEF`); the reduced family has `k = 39`, `C_LO(39) = 6.825 x 10^14`, budget `0.8279 delta`; it is not minimal because `BRA_Q ∩ P_L ⊆ H_NP0` is a proved containment and the five `BRA` rows are kept only because `NPOW0` is numerical beyond `L = 2000`; `k = 34` with the five `BRA` generators at a numerical cost. (3) `U(a)` is exact per regime; it is empty for `L < 400` and in `R4`; at `h = L` it is the set of primitive words outside `H_NP0 ∪ H_FM` and the `x10`, rigid, folding and one-defect rows, with a proved member family (Proposition SPREAD); in the band it has no known member; at `2L <= h < K` it has six named members (`SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P`); in `R3` it is part of `Res400` and the large-`Q` tail. Two named "open" examples are in fact listed (Propositions TR, GP-LM). (4) `U(b)(n, delta)` lies beyond `2^4137.8` letters at the family constant (beyond `8.6 x 10^12` at `C_LO(39)`), and is not excluded. (5) Theorem M2-C: `LOTOUR-F` over the 39 branches is `(C, delta)`-optimal in worst-case `O(nL)` for every truth outside `U(a) ∪ U(b)(n, delta)`. (6) Twelve exact gap-map replacements (G1, G2, G5–G14).

**Labels.**

* [proved]: the count and its history; the containment lattice as composed; Propositions RET-A, RET-D, GP-LM, TR and SPREAD; the set algebra of §3; the reading of `TOUR6_B`'s (R0) in §4; the Theorem R(1) substitution; Theorem M2-C as a composition; the family-size arithmetic.
* [numerical]: the exhaustive ranges in RET-A (`400 <= L <= 2 x 10^5`); `C_506` membership of the long-range witnesses (imported verifier outputs); the menu values in §4.
* [imported]: every row of §1.1 and every containment of §2.1 at its source's audit state; Theorems LO-P, LO-F, Propositions LO-CP, LC-K; Theorem 5 and Theorem R; Proposition OB of the `FMARK` note.
* [judgement]: the read constants of rows 17–24 and 29; the monotonicity of `H7M^Q`; the general spread, COP and odd-square families; the band and `R3` nonemptiness questions; Theorem R items (2)–(5) at the moved threshold; "not excluded" for `U(b)`; the ranking of §6.

Audited: PASS with repairs R-V2-1..R-V2-10 (review [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md)); repairs applied on branch `research/506-s51-mapv2fix-20261225`; not merged; not Lean-checked.

**Evidence.** The notes cited per row and per containment; the reviews `medium-and-dominant-runs-506-review.md` (merged) and `full-length-marker-proposer-506-review.md` (merged); the review [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md); the verifier (9 blocks, `--mutate` fails all 9); the independent audit checker `verify_506_list_completeness_map_v2_audit.py` (10 blocks, `--mutate` fails all 10).

**Failed approaches.**

* *Retiring the `k`-mer decoder into `out_eu16`:* `E_9 ⊆ E_16` holds, but row 8's class is stated inside the `H_10` frame of the `x10` notes, and that matching was not done. Kept.
* *Using the subsampled-exact range `C/38.9` for `LOTOUR-F`:* `TOUR6_B` is `B`-known; inside `LOTOUR-F` the cheap phase gives `C/R(k)`, about half as much at the same `C`.
* *Treating the two-run words and `S_GP` as open witnesses:* both are listed (Propositions TR, GP-LM).
* *Changing E30's label with the gap-map patch (old G3/G4):* the merged map audit checker `verify_506_list_completeness_map_audit.py` asserts `LABEL: PROVED-UNAUDITED` (line 557), and no existing leaf label is changed by the patch.

**Recommended next packet.** §6 item 1, a placement-free `O(nL)` proposer for spread near-periodic words at `h = L`, starting from Proposition SPREAD's family; in parallel §6 item 2 (two-block certificates for the run proposers) and the cheap items 4 and 5.
