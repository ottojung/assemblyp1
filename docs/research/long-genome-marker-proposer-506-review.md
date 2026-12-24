# Independent audit: long-genome-marker-proposer-506.md (long-genome marker relay `LMARK` for every `h > L` (Theorem LM), condition (KR), Lemmas KR1, TS, TL, Propositions SC, SL, CV, CT, R3M, OB, explicit members `M1`–`M4`, `E4`, `C_20`, witnesses `O1`, `O2`; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `long-genome-marker-proposer-506.md` (sha256 `de022be674abcefd69b2962b73a3b0b6919b380840ebacfc38bed62dc7b7942c`) and `verify_506_long_genome_marker_proposer.py` (sha256 `a02cc274e8d269501fdf8a1fa32e31467fbe8f6301079f6ad102498260f4f5ae`), intended for `docs/research/`. They were read against a read-only clone of `origin/optimal-noisy` at `cb7f6336` (depth 80). At that commit the map, the near-repeat bootstrap note, the almost-constant (marker-relay) note and the near-power note (`NPOW`, `NPOW0`; `TWIN`, sepgen and `TWIN0` retired; fast family `k = 40`) are merged and audited. The seed-relay note (`SEEDR`) and the `LWSEP` note are audited but not merged; their classes and thresholds were taken from their texts. The originals were copied, not edited.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_long_genome_marker_proposer_audit.py` (standard library, no shared code; the only shared inputs are the seeded constructions of `M1`, `M2`, `O1`, `O2` and `E4`, re-implemented from the note's words and the seed-relay note). It prints `OK: 119153 checks passed (9 blocks; ...)` in about 20 s. `--mutate` is caught by all 9 blocks (`MUTATION: 9/9 blocks caught`) and exits 1; it exits 2 if any block misses its mutation and never prints `OK`.
**Target verifier rerun:** copied next to the clone (it looks for `repo/docs/research` beside itself, or for the map in its own folder); `OK: 62339 checks passed (10 blocks); c_LM max need 9.6027e+09 at (L, j) = (404, 1); majorant 5.163e+09 at k = 39; oracle runs 246; ...; links 22` in about 20 s, exit 0, every printed value as in the note. `--mutate` prints `MUTATION: 10/10 blocks caught` and exits 1. Run from a folder without the clone or the map, block [L] fails (`files found`); that is a layout requirement, not an error.

## 0. Verdict

**PASS with repairs R-LM-1..R-LM-8.** Theorem LM is correct as stated, with `c_LM = 10^10`, block failure `2^-9`, total failure `2^{-3.5 ceil(u/2)} <= 2^-u`, and worst-case `O(nL)` work on every input. No finding is major or moderate, and none changes the truth of a theorem, a lemma or a membership claim.

The five points the audit was asked to try hardest to break all hold:

* **Reading the scale off `n` (Proposition SC).** `X5(2)` is a lower bound on the yardstick itself: `N*(B, L, delta) >= c_B B^4 t/L` for every `B > L`, where `N*(B)` is the minimax requirement over all truths of length at most `B`. It does not depend on which truth is present. (B2) is stated at `B = |S|`, so for every truth `S` of the class, however easy, the promise gives `n >= c_LM c_B |S|^4 u/L`. That makes `H_0` (the least `2^j L >= |S|`) affordable, so the largest affordable scale `H` is at least `|S|`. When `n` is far larger than needed, `H` is large too, but every parameter of the block is then taken at that `H`, the correctness proof uses only `H >= h`, and the work is at most `g W_blk <= nL` by the affordability test itself. So the work is `O(nL)` for every `n`, also on inputs where the promise holds only for `|S|` or not at all. The only inaccuracy is that `W_blk` undercounts one small term (R-LM-1); `O(nL)` is not affected.
* **The count test with `k` up to `log_{5/4} H`.** The per-read variance is at most `rho^k` (Lemma S, re-derived by full noise enumeration for arbitrary column sets). `(20/19) rho` per column appears only in the candidate cost `N_c m_T`, never in a variance. The read and time budgets hold at every `(L, j)`: exactly for `400 <= L <= 20000`, `j <= 3` (all of `H < 6400`), and by an independent majorant beyond, at every `H/h` ratio. The maximum need is `9.6027 x 10^9` at `L = 404`, `j = 1`.
* **One shared sample and adaptive relays.** The relay choices are adaptive: which patterns are tested depends on the relay sample (through the usability tests) and on the reveal sample (through `V`). A per-query Bernstein bound would therefore be invalid. The note does not use one. (G_R) and (G_E) are events about a **fixed** set fixed by `S` alone (every `S[x, x + j)` and every one-point extension), drawn before the sample is seen. On `G_c ∩ G_T ∩ G_E`, `V` is correct by induction, so every adaptively chosen query lies in that fixed set, and the uniform event covers it. This is sound (R-LM-5 asks for one explicit sentence).
* **Relays, Lemma TS and the reappearance.** Each relay test looks only at anchors that end inside the known part (`y + j - 1 <= hi`). The reveal from the chosen anchor reaches `y + L - 1 > hi`, so no gap is left. Lemma TS holds, in fact on every run and not only on the good event: the relay statistics are fixed per pattern, `V` is never overwritten, and a pair usable at relay `i + 1` that ends at or before `hi_i` was already usable at relay `i`. The first anchor occurs once, so `V[o, o + k) = v` iff `h | o`: no false reappearance, and the first one is at `o = h`, reached within `2 ceil((h + k - L)/(L - k)) <= J` relays and below `H + 2L`.
* **Class, members and witnesses.** Lemma KR1, Lemma TL and Proposition CT are correct. Every number the note gives for `M1`–`M4`, `E4`, `O1`, `O2` and `C_20` was reproduced exactly, with an independent (KR) test.

Findings (all low):

* `W_blk` undercounts the reappearance checks on some inputs (R-LM-1);
* Proposition SL item 2's cost constants are labelled [proved] but are off by a factor of up to 3.4 (R-LM-2);
* "at least ... reads per position" is a mean, not a guarantee (R-LM-3);
* the cyclic wording of (KR) is ambiguous (R-LM-4);
* adaptivity and the scope of Lemma TS should be said in words (R-LM-5);
* labels and one stale row name (R-LM-6);
* `4^{k+1} > h^{6.21}` is cited to a check of `h^6` (R-LM-7);
* verifier coverage (R-LM-8).

No leaf label changes, and milestone 2 is not claimed.

## 1. Findings

### R-LM-1 (low): `W_blk` undercounts the reappearance checks

*Location:* §2, the definition of `W_blk` ("`... + (k + 1)(H + 2L) + (H + 2L)^2`, a bound on the elementary steps of one block"); §3, *Work (B3)* ("reappearance checks `(k + 1)(H + 2L)`"; "That is `W_blk`").

*Problem.* The stopping test `hi > H + 2L` runs after the reappearance checks of an iteration. So on an input where no reappearance is found (for example a truth longer than `H`, or any input that violates the promise), the last relay can raise `hi` to `H + 3L - 2`. The reappearance checks then reach `o = hi - k + 1`, which costs up to `k (H + 3L - k)` letter comparisons. That exceeds `(k + 1)(H + 2L)` whenever `kL > H + 2L`, for example at the least scale `H = 2L`. The audit checker [E] shows this on an exact-oracle run: `L = 48`, a member of length `576` at `H = 96`, the block stops at the cap after `4080` comparisons, against `(k + 1)(H + 2L) = 4032`. The excess is at most `kL`, and `W_blk >= H^3`, so `O(nL)` and every constant are unaffected: with the corrected term, the largest need moves by less than `10^-9` of its value (audit [C]).

*Required fix.* In §2 replace "`+ (k + 1)(H + 2L) + (H + 2L)^2`" by "`+ (k + 1)(H + 3L) + (H + 2L)^2`". In §3, *Work (B3)*, replace "reappearance checks `(k + 1)(H + 2L)`" by "reappearance checks `(k + 1)(H + 3L)` (the spelled sequence ends before `H + 3L`, and each offset costs at most `k + 1` comparisons)". In Proposition SC's majorant list replace "and `H + 2L <= 2H`" by "`H + 2L <= 2H` and `H + 3L <= 5H/2`". In the verifier, change the same term in `params` and replace `(k + 1) * 2 * H` by `(k + 1) * F(5, 2) * H` in `majorant`. The printed values (`9.6027 x 10^9` at `(404, 1)`, `5.163 x 10^9` at `k = 39`) do not change at the digits shown.

### R-LM-2 (low): Proposition SL item 2's cost constants are labelled [proved] but are inaccurate

*Location:* §4.1, Proposition SL item 2: "`k N_c m_T`, about `1.1 x 10^3 k L H^2 (q rho)^k log2 H`, and `2 k J L m_R`, about `1.1 x 10^3 k H^3 rho^k log2 H`".

*Problem.* The logarithmic factor of `m_T` is `bitlen(4096 N_c)`, about `log2 L + 0.074 k + 17`, not `log2 H`. At the theorem's own parameters the exact count term is `2.2` to `3.4` times the stated expression (`3.44` at `(L, j) = (400, 1)`, `3.25` at `(1000, 1)`, `2.18` at `(1000, 7)`; audit scratch run). The relay term is within a factor `0.70`–`0.90`. The conclusion of the item, that both costs are `o(h^4)`, is right and is what Proposition SC uses. But the displayed constants are not proved.

*Required fix.* Replace that sentence by: "Its two dominant costs are `k N_c m_T`, at most about `1.36 x 10^3 k L H^2 (q rho)^k (log2 L + 0.075 k + 17)`, and `2 k J L m_R`, at most about `710 k H^3 rho^k (log2 H + log2 k + 13)` (leading terms; the `R^k` and `+1` parts of the sample sizes are of lower order; the exact `W_blk` is bounded in verifier [C])." These two forms bound the exact terms for `L in {400, 404, 1000, 4000, 10^5}` and `j <= 24`, with ratios at most `0.991` and `0.665` (audit scratch run).

### R-LM-3 (low): reads per position are a mean, not a guarantee

*Location:* plain-words summary item 2 ("Each position is the start of at least `8 c c_B L^2 u` reads at `h >= 2L`, and in fact of `c c_B h^3 u/L`"); Ledger item 3 ("Reads per start are at least `c c_B h^3 u/L`").

*Problem.* Proposition CV states it correctly as the mean of `Bin(n, 1/h)`. The summary and the Ledger turn the mean into a sure lower bound. `LMARK` never needs it (it uses averages over the whole sample).

*Required fix.* Summary item 2: replace "Each position is the start of at least `8 c c_B L^2 u` reads at `h >= 2L`, and in fact of `c c_B h^3 u/L`." by "Each position is, on average, the start of at least `8 c c_B L^2 u` reads at `h >= 2L`, and in fact of `c c_B h^3 u/L`." Ledger item 3: replace "Reads per start are at least `c c_B h^3 u/L`" by "The mean number of reads per start is at least `c c_B h^3 u/L`".

### R-LM-4 (low): the cyclic wording of (KR) is ambiguous

*Location:* §1, definition of (KR): "there are `j` with `1 <= j <= k_S(h)` and `y` with `x < y` and `y + j - 1 <= x + L - 1` (cyclically)".

*Problem.* "`x < y` ... (cyclically)" has no fixed meaning on `Z_h`. The proofs, the verifier and the audit checker all use the offset form: `y = x + t` with `t >= 1` and `t + j <= L`.

*Required fix.* Replace the sentence by: "`S` satisfies **(KR)** if for every `x in Z_h` there are integers `t` and `j` with `1 <= j <= k_S(h)`, `t >= 1` and `t + j <= L` such that the pattern `S[x + t, x + t + j)` (indices mod `h`) occurs exactly once in `S`." In the plain-words summary the wording is fine as it is.

### R-LM-5 (low): say in words why adaptive relays are covered, and that Lemma TS needs no good event

*Location:* §3, (G_R) ("a union bound over this fixed set, which depends on `S` only"); Lemma TS ("On the good event of the proof below").

*Problem.* The argument is right, but the step a reader is most likely to doubt is left implicit. The patterns the relays query are chosen using the same relay and reveal samples, so they are not fixed in advance. Separately, Lemma TS is stated only on the good event, but its proof never uses the good event. That matters for (B3): the relay count bound then holds on every input.

*Required fix.* After the (G_E) bullet add: "The relays choose their queries adaptively from these same samples, so no per-query bound is used. (G_R) and (G_E) are events about the fixed set of all patterns of `S` (and their one-point extensions), defined before the samples are drawn. On `G_c ∩ G_T ∩ G_E`, `V` agrees with `S` by induction, so every pattern that a relay or a reveal queries lies in that set." In Lemma TS replace "On the good event of the proof below, the relay starts satisfy" by "On every run (the relay statistics are fixed per pattern, and `V` is never overwritten), the relay starts satisfy".

### R-LM-6 (low): labels, one stale row name and one misplaced citation

*Location:* §5.1, fourth bullet ("[proved] A generic exact repeat ..."); §6, Proposition OB item 2, last sentence; §5.2, paragraph after the table ("`WSEP`, `SEEDR`, `TWIN`, `MR`, `NPOW`"); Corollary LM-1, last sentence; §5.2 table, column "relays (oracle run)".

*Problem.*

* "Generic" is not defined, so the bullet is not a [proved] statement as written. It is true under an explicit hypothesis on the four flanking `k_S`-mers.
* "A branch for such truths needs a de Bruijn branch-resolution step, not a better seed" is a judgement about methods, inside a [proved] item.
* `TWIN` was retired by the near-power merge at `cb7f6336`. Its band is within `NPOW` and the other band rows, so the outside-row conclusion is unchanged.
* The band half of Corollary LM-1 follows from Theorem LM itself. Proposition CT says that `SEEDR` adds nothing, which is a different statement.
* The relay counts depend on the oracle's candidate draw and perturbations; the audit's own oracle gives `6` relays for `M2`, not `7`. That is no error, but the count is not a property of the word.

*Required fix.*

* §5.1: replace the bullet by: "[proved] An exact repeat `S[a, a + r) = S[b, b + r)` with `r <= L - 2` does not break (KR) when the `k_S`-mers starting at `a - 1`, `b - 1`, `a + r - k_S + 1` and `b + r - k_S + 1` occur once (for example, when both flanks differ and the rest of the word has no other repeat of length `k_S`). The non-unique starts inside each copy then form a run of `r - k_S + 1`, and consecutive unique starts are at most `r - k_S + 2 <= L - k_S` apart, which is (K\*). That is the same limit `r <= L - 2` as (W1)."
* Proposition OB item 2: replace the last sentence by: "[judgement] A branch for such truths needs a de Bruijn branch-resolution step, not a better seed."
* §5.2: replace "(`WSEP`, `SEEDR`, `TWIN`, `MR`, `NPOW`, the markers)" by "(`WSEP`, `SEEDR`, `MR`, `NPOW`, the markers; `TWIN` is retired at `cb7f6336`)".
* Corollary LM-1: replace "In the band, the same holds with the band rows in place of `LWSEP` (Proposition CT)." by "In the band, the same holds with the band rows in place of `LWSEP` (Theorem LM; by Proposition CT, `SEEDR` adds no truth)."
* §5.2 table: rename the column "relays (oracle run)" to "relays (one oracle run, seed-dependent)".

### R-LM-7 (low): `4^{k+1} > h^{6.21}` is cited to a check of `h^6`

*Location:* §5.1, first bullet ("`4^{k+1} > h^{6.21}`, verifier [I]"); §8, bullet [I] ("`4^{k+1} > h^6`"); verifier `block_I`.

*Problem.* The bound `2 h^{-4.21}` needs the exponent `6.21`, but the verifier checks only `h^6`. The statement is true, and it has a one-line proof.

*Required fix.* In §5.1 replace "(`4^{k+1} > h^{6.21}`, verifier [I])" by "(`k + 1 > log_{5/4} h`, so `4^{k+1} > h^{ln 4/ln(5/4)} = h^{6.2126}`)". In §8 [I] replace "`4^{k+1} > h^6`" by "`4^{k+1} > h^{6.21}`", and in `block_I` test `(kk + 1) * math.log(4) > 6.21 * math.log(h)`. The audit checker [H] tests exactly this, on a grid up to `10^12`.

### R-LM-8 (low): verifier coverage

*Location:* `verify_506_long_genome_marker_proposer.py`, blocks [C], [D], [E], [G]; §8.

*Problem.* The verifier tests what §8 says, with these gaps:

* [C]: the loop "every `(L, j)` with `H < 6400`" over `j >= 4` never runs, since `16 L >= 6400` at `L >= 400`. That is harmless: `H < 6400` means `j <= 3`, which the first loop covers. But §3 and §8 describe a check that does not exist.
* [D]: the first mutant line (`elif MUT and k == L - 1 and w1(S, L)`) can never fire, because (W1) implies (KR) at cap `L - 1`. The block is still caught by its other mutants.
* [D], [E]: the oracle draws a new perturbation at each query. So it does not model one fixed relay sample, which is the mechanism behind Lemma TS. Lemma TS passes there only because, inside the tolerances, usable means unique.
* No block checks the work bound.
* [E] checks `M2`'s profile only as `min <= 5`, `max >= 600`, while the note states `[2, 755]`.
* [G] checks that `O2` violates (KR) somewhere, not at `x = 0` as stated.

*Required fix.* In [C], drop the empty loop, and in §3 and §8 say "for every `(L, j)` with `400 <= L <= 20000` and `j <= 3` (this includes every scale `H < 6400`)". In [D], drop the dead mutant line. In the oracle, memoize one estimate per (pattern, sample), so that a pattern always gets the same estimate, as with a real sample. Add a work counter checked against `W_blk` (with R-LM-1's term). Check `(min, max) == (2, 755)` for `M2`. Check the violation at `x = 0` for `O2`. The audit checker does all of these ([E], [F]).

## 2. What holds

**Channel (Lemma S).** Solving `K M = I` gives `M = 59/56` on the diagonal and `-1/56` off it. The second moments are `rho = 3307/3136` and `59/3136`, and `R = 59/56 < rho`. `E[X_P | s] = 1[P at s]`, `E[X_P^2 | s] <= rho^{|P|}` and `E X_P = c(P)/h` hold by full enumeration on 60 random small words, for arbitrary non-contiguous column sets of up to three columns (audit [A]).

**Theorem LM, block correctness.**

* *(G_c).* (KR) puts a unique-pattern start in each of `floor(h/(L - 1)) >= h/(2L)` disjoint arcs. Its extension to `k(H) >= k_S(h)` letters stays unique. `exp(-7.6252) < 2^-11`.
* *(G_T), (G_R), (G_E).* Bernstein two-sided, with variance `rho^r`, increment bound `R^r + 1` and sample size `(2 rho^r + 2 (R^r + 1) e/3) e^{-2} ln X`, gives at most `2/X` per estimate. The unions are `N_c`, `hk <= Hk` and `4hkL <= 4HkL` estimates, so each event fails with probability at most `2^-11`, and the block with at most `2^-9`.
* *Decisions.* With `t = 1/h >= 8 eps` and `eps_E = 2 eps`: count 0 vs `>= 1` (`t - eps > 2 eps`); selection forces count 1 (`2t - eps > t + 3 eps`, which needs only `t > 4 eps`); usable iff unique (`(2t - eps) - (t + eps) > 2 eps`); the reveal argmax (`t - eps_E > eps_E`).
* *Relays, length and vote.* Relays and reappearance are as in §0. The vote bound holds exactly: the binomial tail at `p = 2^-9` is at most `2^-u` for `3 <= u <= 80` (audit [B]).

**Proposition SC and `c_LM`.** `X5(2)` (composition3 §X5 item 2) is a lower bound on `N*(B)`, valid at every `B > L`. With `B = |S|` (map §0, (B2)) it gives `n >= c_LM c_B h^4 u/L` for every truth. `g <= 2u/3`. Exact `Need(L, j)` for every `400 <= L <= 20000`, `j <= 3` has its maximum `9602693770.24` at `(404, 1)`, where `k(808) = 30` while `k(800) = 29`; that is the note's `9.6027 x 10^9`. For `H >= 6400` the audit used its own majorant. It needs only:

* `JL <= 4H`, from `J <= 2H/(L - k)` and `L - k >= L/2`;
* `(J + 1)(k + 2L) <= 11.25 H` and `L(J + 1) <= 4.5 H`;
* `bitlen(X) <= log2 X + 1` and `N_c <= 7.6252 H q^k + 1`.

These are tighter than the note's `6H` and `16.25 H`. Each term has the form `a H^{-e}(b + c log2 H)` with `e >= 1`, so the majorant decreases in `H` at fixed `k`. Its values at `H = max(6400, (5/4)^k)`: `4.863 x 10^9` at `k = 39`, `4.724 x 10^9` at `k = 40`, below `5 x 10^9` on `39 <= k <= 400`. For `k > 400` the audit's own coefficient bounds give `Need <= 5.6 x 10^11 k^2 theta^k` with `theta = (4/5) q rho < 0.8881`: below `10^-6` at `k = 400`, and decreasing from there (audit [C]). The note's own majorant (`5.163 x 10^9` at `k = 39`, decreasing from `k = 40`, tail ratio `(401/400)^4 x 1.001 x 0.8881 < 1`) is also right. The pre-check `2^{3j} L^3 <= nL` does not bind, because `W_blk >= H^3` (checked on a range of `(L, j)`). Every parameter is nondecreasing in `H`, so affordability is monotone. That is not even needed: the algorithm scans every scale.

**Work (B3).** Every loop is bounded by the parameters on every input:

* at most `J` relays, each with `L - 1` positions `y` (`hi - y_i = L - 1` always);
* reveals of at most `L - 1` new letters each;
* `V` shorter than `H + 3L`;
* the scale search has `O(log n)` scales with `O(log(nL))`-word parameters.

With R-LM-1's term, `g W_blk <= nL` bounds the block work. The vote is `O(gH) = O(nL)`. The audit oracle's counters stayed within `J (L - 1)` relay positions and `(J + 1) L` revealed letters, on members and non-members alike (audit [E]).

**Oracle runs.** The audit wrote its own exact-oracle `LMARK`: count tables, one memoized estimate per (pattern, sample), and every estimate pushed to the worst end of its tolerance (unique counts down in relays and up in the count test, repeats towards `z*`, true letters down) or placed at random inside it. It returned `canon(S)` in all 516 member runs at `L in {10, 14, 20, 32, 48}`. These include planted exact repeats of up to `L - 2` letters and scales `H = H_0`, `4 H_0` and `64 H_0` (so large `H/h` ratios). It did the same for `M1`–`M4` and `E4` at `L = 1000` (scales `H_0` and `4 H_0`) and for `C_8` at `L = 400`. Lemma TS and the relay count `<= 2 ceil((h + k - L)/(L - k)) <= 4h/L + 2` held in every run. A small real-noise run (reduced samples, `L = 10`) also returned `canon(S)` [numerical].

**Lemma KR1 and (W1).** Brute force, with an own (KR) test (minimal unique length from suffix-order longest common prefixes, then an interval cover): (KR) at any cap `k <= L - 1` implies (W1) on all binary words with `h <= 10` (18294 triples, the note's count) and all ternary words with `h <= 7`. (W1) is equivalent to (KR) at cap `L - 1`. The proof is right: (KR) at `x - 1` puts a unique pattern inside the `(L - 1)`-window at `x`.

**Lemma TL.** On all primitive binary words with `5 <= h <= 12` (5738 words, the note's count) and all ternary words with `h <= 8`: if exactly one `(L - 1)`-window is repeated, exactly twice, the fibre is a singleton. 964 binary words with two repeated windows have a larger fibre, as stated. The de Bruijn proof is right: a repeated `L`-mer would force a third occurrence of the `(L - 1)`-window, so the graph is two simple cycles through one vertex, and both Euler orders spell the same cyclic word.

**Proposition CT.** `SEEDR`'s (K) gives a marker start in `[x + 1, x + ell_SR]`. It ends by `x + L - Delta <= x + L - 1`, and `k_SR = klog(L) <= k_S(h)`, `2 k_SR <= L`. This was checked for every `400 <= L <= 20000` and on a grid to `10^5`. The audited `SEEDR` class (`gradual-near-repeat-506.md`, with review R-GR-1..7) is unchanged by its repairs.

**Members and witnesses** (exact, audit [F], [G]):

* `M1`: `(h, k_S, run, d, tau_LW) = (5000, 38, 863, 74, 223)`. `M2`: `(6000, 38, 362, 2, 223)`. `M3`: `(12288, 42, 0, 84, 230)`. `M4`: `(3952, 37, 269, 4, 216)`. All have (W1) and (KR), `2L <= h < K(1000) = 338119681065086`, two or more non-majority letters, and `d < min(tau_LW, 289, 399)`.
* Profiles: `d_2500(M1)` fills `[73, 745]`; `d_3000(M2)` fills `[2, 755]`; `d_6144(M3)` is `{83, 84}`; `M4` is `98.7%` `A`.
* `E4`: `h = 1900`, (W1), non-unique runs 875 (30-mers) and 872 (33-mers), in `H_LM(1000)`.
* `O1`: exactly one `(L - 1)`-window repeated, twice; primitive; not (W1); `d = 1`; `d_2500` in `[1, 743]`.
* `O2`: (W1), primitive, `k_S = 39`, (KR) fails at `x = 0` (no unique pattern of at most 39 letters ends inside `[1, 999]`), run 1164, `d(W_4450, W_5750) = 81 < 223`, `d_1300` in `[72, 764]`.
* Outside rows: the rows listing `R2` truths at `h >= 2L` are `W_band`, `H_gamma3`, `ONEDEF` and (unmerged) `H_LW`; `MR`, `NPOW`, `WSEP` and the markers stop below `2L`. So every word above is outside every existing row, as claimed.
* `tau_LW` was recomputed from the `LWSEP` note's §2 formulas.

**Proposition R3M.** `C_20` was built in full (`h = 23068672`):

* `G` occurs only at positions `0, 1 mod 22`, and `GG` exactly once per block, cyclically too;
* every 43 consecutive letters contain a whole block, so (KR) holds with `j <= 43 <= k_S = 75`;
* `K(400) = 16356417 <= h < 64 K <= K4(400)`;
* `h^4 < L 4^L`, so not (D);
* `d(W_0, W_{h/2}) = 19 < tier(400) = 127 < tau_LW(400, h) = 200`.

`C_6`, `C_8` and `C_10` pass the generic (KR) test at `L = 400`. In `x7-q3-506.md` §6.1, the `not (D)` part of `Res400` is "characterized but uninstantiated". `C_20` is an explicit instance of it.

**Numbers of §4.** Every entry of the §4.2 table is right to the digits shown (for example `m_T = 6.259 x 10^10`, `m_E = 2.333 x 10^10` at `h = 2000`). In §4.1 item 5: `(log2 K, log2 h_typ, log2 K4, log2 empty) = (24.0, 203.3, 208.2, 409.1)` at `L = 400`, and `(48.3, 504.0, 514.6)` at `L = 1000`. The Markov step, the pigeonhole bound and `R(43) <= 80.36` are right. The family count (`k = 40` at `cb7f6336`; 41, 42 or 43 as stated) is right.

## 3. Memory and process notes

Nothing in user memory bore on the mathematics. No push, PR, comment or post was made. The clone at `/home/user/audit20/repo` was used read-only. The originals in `/home/user/w18` were not edited; the copies are in `/home/user/audit20`, and the target verifier was rerun from `/home/user/audit20/run` (a copy, with the clone linked as `repo`).
