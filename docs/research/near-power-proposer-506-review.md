# Independent audit: near-power-proposer-506.md (hierarchical read partition: `NPOW` for `L < h < 2L` (Theorem NP), `NPOW0` at `h = L` (Theorem NP0), Proposition ST-P, Lemmas HP and S, Propositions HOM-4, CAP and COP; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `near-power-proposer-506.md` (sha256 `d157f4f42c1598a983bc948d3cf703d3a2efe1e2b939cfe17635926df1c3cc91`) and `verify_506_near_power_proposer.py` (sha256 `8b7729b0e3056d7efd5a7e51825a5bd1a088785c1f36eb66d7c06a2e13c8f71e`), intended for `docs/research/`. They were read against a read-only clone of `origin/optimal-noisy` at `1fe5ef4` (depth 80), where the map, the near-repeat bootstrap note (`TWIN`/`TWIN0`, audited, repairs R-NB-1..11 applied) and the bounded-rotation-ambiguity note are merged. The originals were copied, not edited.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_near_power_proposer_audit.py` (standard library, no shared code). It prints `OK: 2297680 checks passed (10 blocks, ...)` in about 40–50 s. `--mutate` is caught by all 10 blocks (`MUTATION: 10/10 blocks caught`) and exits 1; it exits 2 if any block misses its mutation.
**Target verifier rerun:** `OK: 1459314 checks passed (11 blocks, 27s)`, exit 0, with the five simulation lines quoted in §11 of the note. `--mutate` prints `MUTATION: 11/11 blocks caught` and exits 1.

## 0. Verdict

**PASS with repairs R-NP-1..R-NP-6.** Both new proposers are correct at their stated scope, once the band class is cut at `L >= 456` as the note intends (R-NP-1).

* **Theorem NP (`NPOW`).** Every step checks: the leader pass makes exactly the coset classes, with the union taken only over (read, first read of a class) pairs, so `TWIN`'s `tau_N` can be reused at the much larger block size (`2 m_P <= m_N^2` from `L = 8`); the window counts; the depth-dependent presence threshold and its Hoeffding gap; Lemma HP(a) on each class; the assembly; the vote; the work; and `c_NP`. The audit ran the leader pass at `theta_N` on the `p = 4` member (400 classes exactly) and `PARTITION` at the `P = 16` thresholds on one of its classes (4 windows exactly).
* **Theorem NP0 (`NPOW0`).** The alignment event, the near-offset sets `A_i`, the frame argument and the union over the subgroups of `G` are correct. Counting each aligned read once per element of `G'` makes every count frame-blind, so no conditioning is needed. The audit ran full groups (`m = 990`) on the `h = L` member and on both HOM-4 words; all three returned `canon(S)` with `d = 4`.
* **Small results.** Proposition ST-P, Lemmas HP and S, the `P0` table, the explicit members, HOM-4, CAP and COP are correct.

No finding is major. Two are moderate:

* The band class as written does not exclude `L <= 15`, where it is not empty and where `c_NP` is not derived (R-NP-1).
* Retiring the five bounded-rotation-ambiguity branches for `NPOW0` replaces an analytic guarantee by one that rests on sepgen's per-comparison bound, which is numerical beyond `L = 2000`; every BRA truth has `L >= 22666` (R-NP-2).

The other four are low: read-count wording, a primitivity qualifier, stale provenance and links, and verifier coverage. No leaf label changes, and milestone 2 is not claimed.

## 1. Findings

### R-NP-1 (moderate): `H_NP(L, P)` is not empty below `L = 456` as defined, and Theorem NP is not proved there

*Location:* §2 "Home class of `NPOW`" (bullets (W1), (G), (T), (P)) and "Range of `L`"; §4 proof ("Assume `L >= 456` (otherwise the class is empty)"); §10 table row.

*Problem.* "Range of `L`" says "By definition `H_NP(L, P)` is empty for `L < 456`", but the definition is the four bullets only, and they admit words at `L <= 15`. Example (audit [B]): `S = CAGATTTTCATATTAT`, `h = 16`, `L = 15`. Its 14-windows are distinct, so (W1) holds. `tau_N(15) = 51`, so every window distance is below `2 tau_N = 102`. That makes (G) and (T) vacuous, and the single class of 16 windows meets (P) at `P = 16`. So the proof's "otherwise the class is empty" is false there. The read constant is not derived there either: the need `(8/3) m_P L^3/(c_B h^4)` is `3.46 x 10^9 > 2.3 x 10^8` at `(L, h) = (15, 16)`. For `16 <= L < 456` the note's argument is right (`h > 16 >= p` forces a cross-coset pair, and `3 tau_N(L) > L` for every `L < 456`; audit [B], exact). The parenthesis "at `L <= 16`" should read `L <= 15`. Coverage is unaffected, because `SHORT` lists every truth with `L < 400`.

*Required fix.*

1. Add a first bullet to the home class: "* (L) `L >= 456`;".
2. Replace the "Range of `L`" paragraph by: "**Range of `L`.** (L) makes `H_NP(L, P)` empty for `L < 456`. Lengths below 400 are covered by `SHORT`. For `16 <= L < 456`, (W1), (G), (T) and (P) leave nothing anyway [proved]: `h > 16 >= p` gives at least two cosets, so some cross-coset pair exists, and its distance is at most `L`. So (G) with a cross-coset distance `>= 3 tau_N` needs `3 tau_N <= L`, which first holds at `L = 456` (bootstrap note; verifier [B]). (L) removes only the one-class words at `L <= 15` (`h <= 16`, `tau_N > L`), which the other four conditions admit and for which `c_NP` is not derived."
3. In §4, replace "Assume `L >= 456` (otherwise the class is empty)." by "By (L), `L >= 456`."
4. In the §10 row, replace "`L < h < 2L`, (W1) + (G) + (T) + (P) at `tau_N`" by "`L >= 456`, `L < h < 2L`, (W1) + (G) + (T) + (P) at `tau_N`".

### R-NP-2 (moderate): retiring the bounded-rotation-ambiguity branches downgrades an analytic guarantee to a numerical one

*Location:* §5 "Containments" and the paragraph after it ("So `NPOW0` replaces seven branches ..."); §10 item 1; Ledger, Result 5 and 8; plain-words summary ("So 7 existing branches can be retired for 1").

*Problem.* The containments hold. But Theorem NP0's alignment event uses sepgen's per-comparison bound `p_cmp(L, tau_0) <= 1/(1000 L)`, which is proved only for `31 <= L <= 2000` and is numerical beyond (sepgen review R-SEPG-4; the note says so in its theorem label). The audit's float recheck agrees with it on `31 <= L <= 5000` and on a grid to `10^12` (worst `p_cmp L = 0.000266` at `L = 35`, audit [C]), but that is still numerical. Every BRA class is empty below `L = 22666`. So after the replacement, every BRA truth is listed only by a [numerical] guarantee, while the five BRA generators are analytic and audited. For sepgen's own class and for `TWIN0` nothing is lost, since both already rest on the same bound. The family has room to keep the BRA branches: `127 - 3 + 2 = 126 <= 128`.

*Required fix.*

1. After the containment bullets in §5, add: "[proved containment; the guarantee on the contained classes is that of Theorem NP0, which for `L > 2000` rests on sepgen's per-comparison bound, numerical there (sepgen review R-SEPG-4). Every BRA class is empty below `L = 22666`, so replacing the five analytic BRA generators by `NPOW0` moves their truths from a proved to a numerical guarantee. Sepgen and `TWIN0` already rest on the same bound.]"
2. Replace §10 item 1's first two sentences by: "1. **Replacements.** [proved containments, §2 and §5] `NPOW` contains `TWIN`'s class, and `NPOW0` contains the classes of sepgen, `TWIN0` and the five bounded-rotation-ambiguity generators. Retiring `TWIN`, sepgen and `TWIN0` for the two new branches gives 126 branches, with no change of epistemic status. Retiring the five BRA generators as well gives 121, but then the BRA truths (all at `L >= 22666`) are listed only through sepgen's per-comparison bound, which is numerical beyond `L = 2000` [numerical]. Either count stays within `k <= 128`."
3. In the Ledger, Result 8, replace "8 branches can be replaced by 2 (127 to 121)" by "3 branches can be replaced by 2 at no cost in status (127 to 126); retiring the 5 BRA generators too (121) makes their classes' guarantee numerical beyond `L = 2000`". Change the plain-words sentence "So 7 existing branches can be retired for 1." to "So 7 existing branches can be retired for 1, although for the five bounded-rotation-ambiguity branches this trades a fully proved guarantee for one that is numerical above `L = 2000`."

### R-NP-3 (low): the read-count statements say "uses" for the guard, and "far below `N*`" is not proved

*Location:* §1 (Lemma R0, the [proved] paragraph); Ledger, Result 1.

*Problem.*

* "`NPOW` uses at most `(8/3) u m_P L^2` reads ..., far below the band's `N*`." `NPOW` reads only the first `g M <= (4/3) u m_P L` reads. `(8/3) u m_P L^2` bounds its guard `g M H`. And the guard is not below the proved part of `N*`: `X5(2)` gives only `N* >= c_B h^4 u/L > L^3 u/52500`. The guard is above that bound for every `L` up to about `3 x 10^11` (`L >= (8/3) 52500 m_P(L)` first holds near `2.95 x 10^11`), by a factor of up to `c_NP = 2.2 x 10^8`. What is proved is "guard `<= c_NP N*`", which is the theorem's read budget. An upper bound on `N*` in the band (`X5(5)`) is open.
* "`NPOW0` uses at most `2048 L (u + ln L)` reads." It reads `m g <= 2048 (u + ln L)` reads and needs `n >= m g L <= 2048 L (u + ln L)`, for the `O(nL)` work bound.

*Required fix.* Replace the [proved] paragraph of §1 by: "[proved] `NPOW` reads its first `g M <= (4/3) u m_P L` reads and needs `n >= g M H <= (8/3) u m_P L^2` (§4), which is at most `c_NP c_B L^3 u <= c_NP N*` with `m_P = O(ln L)`. `NPOW0` reads its first `m g <= 2048 (u + ln L)` reads and needs `n >= m g L <= 2048 L (u + ln L)` (§5), which is within a constant factor of the lower side of the `h = L` sandwich. So at `h = L` the branch is rate-optimal for its class." In Ledger Result 1, replace "Reads are never scarce in the band." by "In the band the guard is paid by `X5(2)` with constant `c_NP` [proved]; reads per window are never the obstruction [judgement]."

### R-NP-4 (low): the BRA containment needs primitivity, which BRA's class does not include

*Location:* §5 "Containments", third bullet; §10 item 1.

*Problem.* [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1 says that its class (A) "does not even require primitivity". `H_NP0(L)` requires `S` primitive. A non-primitive word in (A), such as `V^2` with `V` well separated, is not in `H_NP0`. Only truths in `C_506(L)` matter for the family, and they are primitive, so the replacement is unaffected.

*Required fix.* In the third bullet, replace "The class of [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1 for `Q <= 6`" by "The primitive words of the class of [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1 for `2 <= Q <= 6` (its class (A) intersected with `C_506(L)`)". Replace "So the class lies in `H_NP0(L)`." by "So its primitive part, which is all the family needs, lies in `H_NP0(L)`."

### R-NP-5 (low): stale provenance and links that resolve only in working folders

*Location:* status line; §11 [K]; `verify_506_near_power_proposer.py` `block_K`.

*Problem.* The note says it is "written against `origin/optimal-noisy` at `ce7488c9`", that the bootstrap note is "unmerged ... being repaired", and that its links "resolve once they are merged". At `1fe5ef4` the bootstrap note and its audit are merged, with repairs R-NB-1..11 applied. The facts imported here (`tau_N`, `theta_N`, `TWIN` step (a), `H_NS`, `H_NS0`, family 127) are unchanged by those repairs, as the audit checked. [almost-constant-proposer-506.md](almost-constant-proposer-506.md) is still unmerged, so its link does not resolve in `docs/research/`. Block [K] resolves links against the hard-coded folders `/home/user/w13`, `/home/user/w14` and `/home/user/audit14`. So its pass is not reproducible from the repository, and its mutation (adding `no-such-note-506.md`) is a placeholder.

*Required fix.*

1. Replace the status line's provenance by: "2026-12-24, written against `origin/optimal-noisy` at `ce7488c9` and checked against `1fe5ef4`, where the map, the near-repeat bootstrap note (audited, PASS with repairs R-NB-1..R-NB-11) and its audit are merged. It also uses the unaudited, unmerged [almost-constant-proposer-506.md](almost-constant-proposer-506.md), whose link resolves once it is merged."
2. In `block_K`, resolve links only against `docs/research/` plus the note's own folder, list `almost-constant-proposer-506.md` as an expected unmerged link, and mutate by deleting a link that the note does contain from the set of resolvable files.

### R-NP-6 (low): verifier coverage

*Location:* `verify_506_near_power_proposer.py`; note §11.

*Problem.*

* [F] ends with `if mut: raise Fail(...)`, so it reports "caught" whether or not the corrupted oracle is detected. In the rerun the real check caught it first, but the mutation test cannot fail.
* [J]'s mutation replaces the asserted inequality by its negation (`need[10] < need[7]`) instead of corrupting an input, so it only shows that an `assert False` fails.
* [C] checks `5 a_2 >= tau_0` at only six lengths. It computes `ceil(sqrt(x))` as `isqrt(x) + 1`, which is one too large when `x` is a square. The audit checks every `22666 <= L <= 3 x 10^5` with exact ceilings and a rigorous float upper bound on `tau_0`, plus exact values on a grid to `10^15` (audit [C]).
* [D] checks ST-P(1)–(2) but not (3) (`S` not a `p`-th power and `D(S, k s0) <= 2(kappa - 1)`). The audit checks (3) on every gap case with distinct windows (audit [D]).
* [B] checks the (E3) union in floats at four lengths. The audit checks `e_P m_P >= 0.6932 bitlen(3072 L^2)` in exact rationals for `456 <= L <= 20000` and on a grid to `10^18`.

*Required fix.* Remove the unconditional `raise` at the end of [F]. Replace [J]'s mutation by a semantic one (for example "`d = 7` is never admitted at `b = 40`", which must fail). In [C], use exact ceilings and check `5 a_2 >= tau_0` exhaustively on `[22666, 3 x 10^5]`. Add ST-P(3) to [D]. Check (E3) in exact rationals. In §11, describe [C] as "on `[22666, 3 x 10^5]` and a grid".

## 2. What holds

**Constants (exact).** `p0 = 29/300`, `q1 = 871/900 = p0 + lambda^2`, `sigma2 = p0(1 - p0)`, and `ln 2 < 0.6932` (rational series bound). `g_16 = (19/20)^15 x 91/9600 = 0.00439161`. `e_16 = 2.89294 x 10^-5`, and `23962 = ceil(0.6932/e_16)` is the least `K` with `K e_16 >= 0.6932`. The integer forms of both thresholds equal the stated midpoints. The half-gaps are at least `g_P` (band, depth `<= P - 1`) and `gamma_d` (`h = L`, depth `<= d - 1`). The band gap is positive exactly for `P <= 34`. `e_1..e_8` match the note to 4 significant figures, and `e_d` decreases for `d <= 20`. `m_P = 718860, 766784, 1246024` at `L = 456, 1000, 10^6` (audit [A], [B]).

**Lemma S.** Correct. (a) and (b) are checked by enumerating the noisy letters on the constrained columns, independent of the product formula. That covers 250 band instances (up to 5 haplotypes, depth `<= 3`, unequal weights) and 200 symmetrised instances (`d` in `{1, 2, 3, 4, 6}`). (c) is a re-indexing of the coset `G' + f` (audit [A]).

**Lemma HP.** Correct. The invariant is the partition `{K(B)}` of the haplotypes, and each split strictly refines one block, which bounds both the parts and the signature lengths. Audit [F] runs `PARTITION` and `PATH` with an exact oracle on 600 haplotype sets: sparse-defect sets of up to 16 haplotypes, coset classes of windows of small near powers, and rotation sets of order up to 8. It also runs `PARTITION` with the `P = 16` threshold applied to exact expectations, with shares at least `3N/(5P)`, and gets the haplotype set every time.

**Proposition ST-P.** Correct. (1) is the ±1-step walk of `d_s` across an empty band of width 1. (2): transitivity closes `N ∪ {0}` under addition, and `d_{-s}(x) = d_s(x - s)` closes it under negation. The classes of `~` are its cosets. (3) holds by the two-window cover. Audit [D] checks (1)–(3), with classes equal to cosets, on 4792 gap cases: binary `h <= 10`, ternary `h <= 7`, and 120 random near-periodic quaternary words with `h <= 11`. It also checks the non-transitive word `AAACCAACCC` (`N = {1, 4, 5, 6, 9}`). The reformulation of `H_NP` as "(W1), cosets of order `<= P`, within `< 2 tau_N`, across `>= 3 tau_N`" holds in both directions.

**Membership and (W1).** (W1) gives a primitive word with a singleton fibre. Audit [E] checks this on every binary word with `h <= 12` and every `L` in the band, with full fibre enumeration and no subsampling: over 1000 cases. The near cube `ACCAGT ACCAGT ACGAGT` at `L = 12` has (W0) but not (W1). The containment `H_NS(L) ⊆ H_NP(L, 2)` holds: (P) with one partner gives (T), and the membership argument of the bootstrap note gives (W1).

**Theorem NP.**

* *(E1).* The union is over at most `M h < M H` (read, first read of a class) pairs, and each is wrong with probability at most `e^{-ell_N} <= 1/(192 M_N^2)` (`TWIN`'s Bernstein step; margin `lambda^2 tau_N/2 >= Delta_N`, `ell_N >= ln(192 M_N^2)`). The total is `m_P/(192 m_N^2) <= 1/384`, because `2 m_P <= m_N^2` (exhaustive `8 <= L <= 10^5`, a grid to `10^18`, and analytic from `bitlen(4608 L^2) >= 19`, that is `L >= 8`). By induction over the reads, the seeds are the first reads of the classes and the clusters are the class read sets. `theta_N`'s integer form is exact.
* *(E2).* Chernoff with `eta = 1/4` gives `e^{-mu/32}` and `e^{-mu/48}` with `mu > m_P`. The shares are at least `3N/(5p)`, and `N > 3 m_P/4`.
* *(E3).* Lemma S(a) with the midpoint threshold gives the Hoeffding exponent `2 N g_P^2 >= e_P m_P >= 0.6932 bitlen(3072 L^2) > ln(3072 L^2)`, over at most `4hL < 8L^2` queries on the correct runs.
* *Conditioning.* The statistics are taken on the class read sets, which depend only on the starts. The three-term bound is right, and the block fails with probability at most `1/128`.
* *Assembly and wrap.* Each cluster yields exactly its `p` distinct windows, at most 16 parts. With (W1), the `h > L` words chain into the `h`-cycle, which restores the cyclic order of the copies. Reads are cyclic windows, so wrap-around needs no special case.
* *Vote.* With `g = ceil(u/2)`, `Pr[#fail >= ceil(g/2)] <= 2^-u` in exact rationals for `3 <= u <= 160`.
* *Read budget.* `c_NP = 2.3 x 10^8`. The largest need is `2.207 x 10^8` at `L = 456`, in exact rationals over `456 <= L <= 2 x 10^5`. Beyond that `bitlen(3072 L^2) <= 2 log2 L + 12.6`, and the envelope decreases. The need is `1.07 x 10^8` at `L = 1000`. All of this is in units of `N*(|S|, L, 2^-u)`, through `X5(2)` with `c_B = 1/52500` and `ceil(u/2) <= 2u/3`.

**Work (item (iii)).**

* `NPOW`: the leader pass costs at most `g M H L <= nL` under the guard. `PARTITION` costs `O(N L)` per cluster, because the part lists are disjoint and there are at most 64 threshold tests per column. A test has `r <= 15` and operands of `O(log n)` bits. Assembly over at most `32L` words costs `O(L^3) <= O(M H L)`.
* `NPOW0`: the `O(L^2)`-per-read cost is the alignment (all `L` shifts), and it is paid by the guard `n >= m g L`, because only `m g = n/L` reads are touched. The symmetrised counting is `O(d L) <= O(8 L)` per read, not `O(L^2)`: each read enters as `d = |G'| <= P0 <= 8` pairs `(i, g)`, and each pair costs `O(1)` per column by index arithmetic. `A_i` reuses the alignment scores (`L` comparisons per read), and `G'` costs at most `m P0` gcds.
* Both bounds are unconditional, because of the guards and the caps on seeds, parts, `|A_i|`, `d` and depth.

**Theorem NP0.**

* *Alignment event.* Sepgen's `p_cmp` is taken at the fixed threshold `T0 = p0 L + lambda^2 tau_0/2`, which is the integer test `900 Sc <= 87 L + 392 tau_0`. The wrong-shift tail at a fixed threshold decreases in `D` by coupling. The audit recomputed it in floats: it is decreasing in `D`, and `p_cmp L <= 2.66 x 10^-4`.
* *Frames.* Off `Bad_i`, the frame `f_i` lies in `G`, `A_i ⊆ G` and `-f_i ∈ A_i`. So `G' ⊆ G` and every frame lies in `G'`.
* *Statistics.* The union is over the at most `P0` subgroups of `G`, using `e_d` decreasing and the definition of `P0`. The alignment term is `(m - 1)/(1000 L) <= 1/(32 sqrt L)`, from `1024 (m - 1)^2 <= 10^6 L`, checked exhaustively on `[31, 3 x 10^5]`. So `p_group <= 1/(16 sqrt L)`.
* *Amplification.* `g (b + 3) >= 4u`, for `5 <= b <= 120` and `u <= 200`. The exact binomial tails are below `2^-u` at the worst `L` of each `b <= 30`.
* *Read budget (item (iv)).* `m g <= 4Ku + Kb <= 2048 u + 512 b <= 2048 (u + ln L)`, using `b <= 4 ln L` (exhaustive on a 1-in-7 sample of `[31, 3 x 10^5]`, analytic in general). Then `n >= 2.05 x 10^11 N*(L, L, 2^-u) >= 2050 L (u + ln L) >= m g L` by `X5(3)` and `X5(1)`. So yes: needing at most `2048 L (u + ln L)` reads at `h = L` is within the guarantee, with `c_NP0 = 2.05 x 10^11` (the need is `2.048 x 10^11`).

**`P0(L)` (item 8).** The audit recomputed it independently and exhaustively on `[31, 3 x 10^5]`. The thresholds are `L_d = 31, 145, 886, 3775, 12746, 36668` for `d = 2..7`, each the first `L` after which `P0 >= d` always holds, and `P0(1020) = 4`. Beyond `3 x 10^5` the argument is analytic: `K = 512` on every `(2^{b-1}, 2^b]` with `b >= 19`, and `bitlen(16384 d^2 L^3) <= 3b + 21`. The `d = 7` condition holds for every `b >= 19`, and the `d = 8` condition for `b >= 28`. The analytic `d = 8` bound fails at `b = 27`, so `2^27 + 1` is only an upper bound for `L_8`, as stated (`P0 = 8` already at `10^8`).

**Containments (item 5).**

* Sepgen: `G = {0}`, and the class is empty for `L <= 30` (`tau_0 > 3L^2/(4(L - 1))`).
* `TWIN0`: `G = {0, L/2}`, and `P0 >= 2` from `L = 31`.
* BRA: `C_2 = 237568`, `A_2 = 34`, and `A_Q` increases in `Q`. `5 a_2 >= tau_0` holds on all of `[22666, 3 x 10^5]` and on a grid to `10^15`. `tau_0 <= 2 sqrt(L ln L)`, and `P0 >= 6` from `12746`.
* `NPOW`: `NPOW ⊇ TWIN`'s class.
* Up to R-NP-2 (status) and R-NP-4 (primitivity), the hypotheses are implied.

**Class definitions and explicit members (item 6).** Both classes are properties of `S` (and `L`), and both are non-empty.

* *Band, at `L = 1000`* (`tau_N = 214`): the three words have within-class ranges `[6, 8]`, `[5, 7]`, `[6, 10]` and cross-class minima `700`, `679`, `665`, with (W1). Each window has `p - 1 >= 2` partners, `dmin <= 10`, `3h >= 4L` and `5h >= 6L`, and each uses at least 3 letters. So they are outside `WSEP` (`tau_W(1000) = 200`), `W_band` (`>= 399`), `H_gamma3` (`>= 259`), the markers, the `R1` rows, `ONEDEF` and `TWIN`. The leader pass at `theta_N` on the `p = 4` member returns exactly its 400 classes (audit [H]).
* *`h = L`, at `L = 1020`*: the LFSR from `x^8 + x^4 + x^3 + x^2 + 1` has period 255 and `D(U, t) = 128`. `D(S, g) >= 504` off `G`, with minimum `513`. `D(S, 255k) = 8`, `S` is primitive, `P0(1020) = 4` and `tau_0(1020) = 148`.
  * Its 36 unique 9-mers are exactly those that cover a defect. Each has at least three partners at distance 1, and `min W = 0.0583 > 1/20`, so `S` is outside `A_dag`.
  * `R1mult` fails, and the 15-windows are not distinct.
  * `U_0 U_2 U_1 U_3` has the same 16-mer and 9-mer spectra and is not a rotation.
  * The near cube at `L = 765` is in `A_dag`.

**Proposition HOM-4.** Correct and exact. Both words are in `H_NP0(1020)` with `|G| = 4`, and they are not rotations of each other. All 1020 one-column and all 519690 two-column `G`-symmetrised multisets agree. The three-column count separates them, and the codes are the even- and odd-weight codes. `PATH` separates them in practice: full `NPOW0` groups return `canon(S1)` and `canon(S2)` (audit [H]).

**Propositions CAP and COP.** `1024 e_9 = 1.781 < 2.0796`, and with `bitlen(16384 x 81 L^3) >= 3b + 18`, `d = 9` is never admitted for any `b <= 500`. `P0 <= 8` holds on a grid to `10^30`. The needed group size increases in `d`. Two-run words have `D(S, k) = 2k`, so a near shift of 1 generates `Z_L`.

**Verifier (item 9).** It tests what §11 says, with the gaps of R-NP-6. Its simulations run at the theorems' thresholds but, as stated, far below `N >= 3 m_P/4` in the band.

## 3. Memory and process notes

Nothing in user memory bore on the mathematics. No push, PR, comment or post was made. The clone at `/home/user/audit17/repo` was used read-only. The originals in `/home/user/w15` were not edited; copies are in `/home/user/audit17`.
