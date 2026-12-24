# Independent audit: list-completeness-map-506.md (list completeness under the length-ordered tournament; Theorem WS, Proposition D1, Proposition LO-CP; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `list-completeness-map-506.md` (sha256 `6d47e031b11b0e5f799c7fc4095762aa41bc9d23786c6995be2a0e082b1ec51e`) and `verify_506_list_completeness_map.py` (sha256 `657b9924745e3eb97be7bcbb195a01ae053b4aed3b8826df5f024a7ca5e0bd54`), intended for `docs/research/`, read against a read-only clone of `origin/optimal-noisy` at `6c9c1931` (depth 80). The originals were copied, not edited.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)` uniformly; worst-case word-RAM `O(nL)`).
**Audit checker:** [verify_506_list_completeness_map_audit.py](verify_506_list_completeness_map_audit.py) (standard library, no shared code). It prints `OK: 814264 checks passed` in about 16 s; `--mutate` fails all 14 blocks (`14/14`) and exits 1.
**Target verifier rerun:** `OK: 1258595 checks passed` in 7.4 s; `--mutate` reports `12/12` and exits 1. Its block [L] resolves all 65 relative links against the clone.

## 0. Verdict

**PASS with repairs R-LC-1..R-LC-12.** The three new mathematical statements hold at their stated scope. Theorem WS is correct: the threshold, its error bound, the cluster-to-window correspondence, the wrap, the chaining, the read count and the `O(nL)` work all check (§2 below). Proposition D1 is correct. Proposition LO-CP is correct for families of at most 16 branches, and so are Corollaries BL-τ0 and LIST-END. The stale-line list (§4 of the note) is accurate in all 13 items.

The repairs concern how the map assembles these pieces:

* **One major problem (R-LC-1).** The family that the regime table assembles has at least 25 fast branches. Theorem LO-F, Proposition LO-CP, Corollary LIST-END, Corollary BL-τ0 and the range `4.178 x 10^12` are all proved only for `k <= 16`. LC-K extends only the polynomial-time Theorem LO-P. As written, the fast half of the map does not apply to the map's own family.
* **Two moderate problems.** The tree's "not needed: ... E20-E23" includes E22, the open decoder remainder. That is a completeness obligation, the note's own LC-O4 (R-LC-2). And the last sentence of §2.6 ("at every size where list completeness is open, the contests are settled") is false. The note's own preceding sentence contradicts it (R-LC-3).
* **Nine low problems.** Labels, citations, a weak emptiness bound that can be strengthened, and verifier coverage (R-LC-4..R-LC-12).

No leaf label changes, and milestone 2 is not claimed.

## 1. Findings

### R-LC-1 (major): family size: the fast results are proved for `k <= 16`, the map's family has `k >= 25`

*Location:* §1.1 LC-K; §2.6; §3.3 (Proposition LO-CP, "Let `k <= 16`"); §3.4 (Corollaries BL-τ0, LIST-END); §5 tree (`LC-K ... k <= 128 via LO-P`, `|S| <= C/71.8`); plain-words summary.

*Problem.* Theorem LO-F is stated in the setting "`k <= 16` raw-complete branches" ([length-ordered-tournament-506.md](length-ordered-tournament-506.md) §1). Its proof uses numerics fixed at `k <= 16`: the budget `<= 0.797`, and the cheap requirement `1 + (1/2) ln(64k/delta) + ln(8k/delta) <= 4.2 t <= 4.52 t` (verifier [F] there). Proposition LO-CP takes `k <= 16` explicitly. The regime table lists these fast branches: SHORT, `G*`, sepgen, `V`, `ACAG`, `ANCHOR`, `out12`, `out_inv16`, `out_eu16`, the `k`-mer decoder, folding, `B_R1*`, the separated and bounded-ambiguity length certificates, the markers, `WSEP`, `B*`, `B_gamma3`, `ONEDEF`, at least one `out_7^{(Q)}`, four `R3` arms and the monotone lap. That is at least 25 branches (audit checker [J]). LC-K re-derives only LO-P's second-half constant (correctly, see §2.6 below). It says nothing about LO-F or LO-CP.

The `k`-dependence is real:

* `R(3) = 71.7996 + 6 log2(k/16)`, that is `77.80`, `83.80` and `89.80` at `k = 32, 64, 128` (audit [G]). The range `C/71.8` becomes `C/77.8`, which is `3.856 x 10^12` at `C = 3 x 10^14`.
* LO-F's cheap-phase requirement at the `C = 3 x 10^14` constants still holds at `k = 32` (`13.48 <= 13.56` at `t = 3`) but fails at `k = 64` (`14.52 > 13.56`) (audit [G]).

Both are fixable by enlarging `C`, since `LOTOUR-F`'s code does not depend on `C`. But neither re-derivation is on record.

*Required fix.*

1. Append to LC-K: "Theorem LO-F, Proposition LO-CP and Corollaries BL-τ0 and LIST-END are proved only for `k <= 16`. The family of §2.1 has at least 25 branches. For `k <= 32`, Proposition LO-CP holds with `71.8` replaced by `77.8`, because `R(3) = 71.7996 + 6 log2(k/16)` at `k = 2^j`. Theorem LO-F at `k > 16` needs its budget (`<= 0.797`) and its cheap requirement (`<= 4.52 t`, which fails at `k = 64` with the `C = 3 x 10^14` constants) re-derived, or `C` enlarged accordingly. This is not done here [open]."
2. In Proposition LO-CP, replace "Let `k <= 16`" by "Let `k <= 16` (for `k <= 32` replace `71.8` by `77.8` throughout)".
3. In Corollary LIST-END, insert "with `|F| <= 16`" after "raw-complete branches".
4. In the §5 tree, replace `LC-K: absolute family size (k <= 128 via LO-P) [PROVED-UNAUDITED]` by `LC-K: absolute family size (LO-P: k <= 128; LO-F/LO-CP: k <= 16 only) [PROVED-UNAUDITED for LO-P; OPEN for LO-F at k > 16]`.
5. In the tree, replace `|S| <= C/71.8 (Proposition LO-CP) [PROVED-UNAUDITED]` by `|S| <= C/71.8 at k <= 16 (Proposition LO-CP) [PROVED-UNAUDITED]`.

### R-LC-2 (moderate): the "not needed" list contains completeness obligations

*Location:* §5 tree, last line `not needed: O5, O7, O8, E20-E23, E26, E27, E40-E43, X1', X3'`; §1.2 table, first row (`E12, E31, E33, E35, E37 (proved, now unused)`).

*Problem.*

* The range `E20-E23` includes **E22**, the gap-map node "`X10'` decoder remainder", which is OPEN (audit [P]). That is the completeness part at `h = L`, restated by the note itself as LC-O4. It is needed. The §1.2 table correctly lists only E20, E21 and E23.
* **E35** is "`X7'` extended strip arm, (P-sound) **and strip (P-complete)**" (audit [P]). Its `(P-complete)` half is the strip arm that §2.1's `R3` arms row uses. So E35 is not "now unused".

*Required fix.*

1. Replace the tree line by `- not needed: O5 (E23), O7 (E27), O8 (E08), E20, E21, E26, E40-E43, X1' (E03) as a schedule, X3' (E05); the (P-sound) halves in E12, E31, E33, E35, E37`.
2. In the §1.2 table, first row, replace `E12, E31, E33, E35, E37 (proved, now unused)` by `E12, E31, E33, E37 (proved, now unused); the (P-sound) half of E35 (its strip (P-complete) half is still used, §2.1)`.

### R-LC-3 (moderate): §2.6's closing judgement is false

*Location:* §2.6, last sentence: "This agrees with the big-picture review: at every size where list completeness is open, the contests are settled."

*Problem.* The sentence just before it says that an unresolved truth exists only if `L > 5.0 x 10^8` and `|S| > 4.17 x 10^12`, or if `|S| = L > 4.17 x 10^12` and the truth is not `tau_*`-separated. List completeness is open in both of those places:

* At `|S| = L`, `LC-O4` is open on `NP0(L)` for every `L >= 400`, and `tau_*`-non-separated truths lie in `NP0(L)` (`tau_* <= tau_0`). So for `L > 4.17 x 10^12` both questions are open on the same truths.
* In `R3`, `K(L) > 4.178 x 10^12` for every `L >= 842` (audit [L]). So for `L > 5.0 x 10^8` every `Res400` truth is unlisted and not shown resolved.

The two open areas therefore overlap at large `L`. The ranges are constants proportional to `C` (repair R-SX-1 of the subsampled note), so they say nothing uniform.

*Required fix.* Replace the sentence by: "So, for `|S| <= 4.17 x 10^12` (at `k <= 16`, R-LC-1), and for `|S| > L` with `L <= 5.0 x 10^8`, the fast target reduces to list completeness. Outside these constant-size ranges, both list completeness and the contests stay open on the same truths: near-periodic full-length truths with `L > 4.17 x 10^12`, and `Res400` truths with `L > 5.0 x 10^8` (`K(L) > 4.18 x 10^12` once `L >= 842`) [proved arithmetic; judgement on relevance]."

### R-LC-4 (low): inconsistent label for the `L <= 5.0 x 10^8` range

*Location:* §2.6, second paragraph `[judgement, imported numbers]`; Ledger, Epistemic class ("[judgement] ... the `L <= 5.0 x 10^8` contest range (imported)"); §5 tree `L <= 5.0 x 10^8 (menu, R-LO-5) [PROVED-AUDITED, imported]`.

*Problem.* The same statement carries two different labels. On the record it is the residual condition (R2) of Theorem 5 of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md), which is proved and audited. Its moved value `5.0 x 10^8` at target `delta/(8k)` is [numerical] in the audited LO note (LO verifier [F], audit checker [K], review §6), and it is used through LO-F(3)(b).

*Required fix.* Use one label in all three places: "[proved, imported: LO-F(3)(b) with Theorem 5's residual condition (R2) of uniform-near-twin-contest, both audited; the moved value `5.0 x 10^8` is numerical, LO verifier [F] and audit checker [K]]". Remove the item from the Ledger's [judgement] list. In the tree write `[PROVED-AUDITED, imported; threshold numerical]`.

### R-LC-5 (low): the stated value of `C` contradicts the table's own constants

*Location:* §1.1 (`C = max(18 max_q c_q + 1, C_LO)`); §2.6 and §3.3 ("`4.178 x 10^12` at `C = 3 x 10^14`"); §3.3 "Let `k <= 16` and `C >= 3 x 10^14` be the constant of Theorem LO-F".

*Problem.* The table lists `c_q = 2^4140` (SHORT) and `5 x 10^18` (`out_eu16`), so the family's own `C` is at least `18 * 2^4140 + 1`, not `3 x 10^14`. Since the range grows with `C`, the quoted `4.178 x 10^12` is a valid but conservative lower bound. It is not "the" range. Separately, LO-F states `C < 3 x 10^14` as an upper bound on its constant, "enlarged if necessary". Writing "`C >= 3 x 10^14` be the constant of Theorem LO-F" reads as a different statement.

*Required fix.*

1. In §3.3, replace "Let `k <= 16` and `C >= 3 x 10^14` be the constant of Theorem LO-F." by "Let `k <= 16`, and let `C >= max(C_LO, 3 x 10^14)`. Theorem LO-F holds for every such `C`, because `LOTOUR-F` does not use `C`."
2. After the first `4.178 x 10^12` in §2.6, add: "(at `C = 3 x 10^14`; the range is `(1 - 10^-6)(1 - 1/C) C/71.8` and grows with `C`, and with the table's constants `C >= 18 * 2^4140 + 1`)."
3. Add a sentence to the end of Proposition LO-CP: "This is a new sufficient condition for resolution: item (d) of LO-F(3), proved by the cheap-phase completeness step of LO-F(2)'s proof applied to every rival."

### R-LC-6 (low): the comparison paragraph mixes labels and understates the `H_gamma3` range

*Location:* §3.1, "Comparison with the merged classes. [proved]".

*Problem.* The paragraph is labelled [proved], but its `H_gamma3` part is labelled [numerical] inside it. The tier-A range is also stated only as "at `L = 400` it fails". In fact `tau_W(L) <= 8L/25 - 1` fails exactly for `400 <= L <= 443` with `L != 435`, and holds for `L = 435` and for every `444 <= L <= 999`. Tiers B and C hold for every `1000 <= L <= 2 x 10^5` (audit [A]), in agreement with the target verifier's run to `10^6`.

*Required fix.* Split the paragraph. Keep "[proved] For `L >= 303`, `H_WS(L) ⊇ W_R1(L) ∩ {h < 2L}` and `H_WS(L) ⊇ W_band(L) ∩ {h < 2L}` ...". Replace the `H_gamma3` sentence by: "[numerical: verifier [A], exhaustive] `H_WS(L) ⊇ H_gamma3 ∩ {h < 2L}` for `L = 435` and every `444 <= L <= 10^6`. It fails for `400 <= L <= 443`, `L != 435`; at `L = 400` the tier `8L/25 - 1 = 127` is below `tau_W = 131`."

### R-LC-7 (low): class (A) and the bounded-ambiguity class are empty far beyond what is stated

*Location:* §2.1 row "class (A)" ("empty for `h < 5200`"); §3.1 ("Class (A) ... is empty for every `h < 5200`"; "Its membership in the bounded-ambiguity and marker classes is not checked").

*Problem.* The averaging identity `sum_{s != 0} D_s(S) = h^2 - sum_a c_a^2 <= 3h^2/4` gives much stronger emptiness:

* Class (A) needs `(h - 1)(2k + 5 a_h) <= 3h^2/4`, which first holds at `h = 9962`.
* The bounded-ambiguity premise (`D_s >= 2k + 12(Q+1) a_h` outside a subgroup of order `<= Q`) needs `(h - Q)(2k + 12(Q+1) a_h) <= 3h^2/4`. That fails for every `h < 9.6 x 10^5` and every `Q <= 6` (audit [I]).

So the witness `L = 1000`, `h = 1100` is also outside the bounded-ambiguity class. Only the marker class is left unchecked. The `5200` bound is true but needlessly weak.

*Required fix.*

1. Replace "empty for `h < 5200`" (both places) by "empty for `h < 9962` (averaging: `sum_{s != 0} D_s <= 3h^2/4`; audit checker [I])".
2. Add to §3.1: "The bounded-ambiguity class is empty for every `h < 9.6 x 10^5` by the same averaging (audit checker [I]), so the witness is outside it too; only the marker class is not checked [judgement]".
3. Add to the §2.1 bounded-ambiguity row: "(empty for `h < 9.6 x 10^5`)".

### R-LC-8 (low): citations and class descriptions in the table

*Location:* §2.1 table and §1.1.

*Problem and required fix.*

* **SHORT row.** It cites "Thm 5.2". That is the composition theorem. The raw-completeness source is Theorem 2.5 (`(P-complete)` on `H(L) = R0 u R1 u R2 u R3` at `L < 400`, `c_q = 2^4140`) with Theorem 2.6. Replace "Thm 5.2" by "Thms 2.5–2.6" in the row and in §1.1.
* **Folding row.** It says "one defect off a divisor period `q`". The audited home class is `{L >= 2000, q | L, 2q <= L, q <= sqrt(L/ln L), S_x = V_{x mod q} off exactly one position, V of minimal period q}`. Replace the row's class by that text.
* **`W_band` row.** It says "absolute (`C B^4 t/L`)". The raw constant on record is `c_8 = 215040000` (branch `B*`, [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) §2, audited). Replace "absolute (`C B^4 t/L`)" by "`215040000` (`B*`)".

### R-LC-9 (low): two steps labelled [proved] rest only on a finite grid, and one stated monotonicity is false

*Location:* §0 (`tau_0 >= tau_*` "[numerical, verifier [K]]", used by Corollary BL-τ0, which is [proved] "for every `L >= 2`"); §3.1 Read budget ("`m1/L` decreases").

*Problem.*

* Verifier [K] checks `tau_0 >= tau_*` only for `L < 5000` and at powers of ten. Corollary BL-τ0 needs every `L`.
* `m1 = 7 bitlen(384 L^2)` makes `m1/L` a sawtooth: it increases at 25 steps below `10^5` (audit [C]). The conclusion still holds, because the envelope `7(log2(384 L^2) + 1)/L` decreases and the exact values below `2 x 10^5` are checked exhaustively (audit [C]).

*Required fix.*

1. In §0 add: "[proved for `L >= 10^5`: `tau_0 >= sqrt(L ln L/0.4355)`, `tau_* <= 2 ln(8.7 L)/1.255 + 1`, and the ratio increases; exhaustive below, audit checker [K]]".
2. In §3.1 replace "`m1/L` decreases" by "`m1/L <= 7(log2(384 L^2) + 1)/L`, which decreases; exhaustive below `2 x 10^5`".

### R-LC-10 (low): §2.2 overstates "not listed"

*Location:* §2.2, second bullet ("Truths that are `tau_*`-separated but not `tau_0`-separated: resolved (SEP\*), not listed.").

*Problem.* Some of these truths are listed by the rigid rows, for example the 9-mer-rigid row, `H_V`, `H_ACAG^bal` and `H_R1`.

*Required fix.* Replace "not listed" by "not listed except by the rigid and near-periodic rows of §2.1".

### R-LC-11 (low): the plain-words summary overstates the old near-full proposers

*Location:* plain-words summary, second bullet ("The old proposers there needed `0.4 L` places.").

*Problem.* This is true of `W_R1`. The bounded-ambiguity, separated and marker classes have other premises. The first two are empty below `9.6 x 10^5` and `9962` letters (R-LC-7).

*Required fix.* Replace that sentence by: "The old window-separated proposer there needed `0.4 L` places; the other old near-full proposers need premises that no genome below about ten thousand letters (separated) or a million letters (bounded ambiguity) can meet, or a short unique marker."

### R-LC-12 (low): verifier coverage and cosmetics

*Location:* `verify_506_list_completeness_map.py`.

*Problem.*

* Block [F] runs `WSEP` with a threshold taken from the word's own `dmin`, `30 h` reads and `L = 60`. It never tests the theorem's `theta = p0 L + Delta` on a member of `H_WS`. The note says so. The audit checker [D] fills the gap: `L = 400`, `h = 440`, `theta = p0 L + Delta`, 24 reads per window, every read clustered to its window, exact majorities, correct assembly, and the mutation `theta = p0 L - Delta` fails.
* The final line hard-codes "`sup R=71.77<=71.8`", while block [H] computes `71.7996`.
* Block [A]'s comment says `0.6993`, while the code and the note use `0.6987`.
* Block [I] tolerates `c <= claim + 0.01`. That is harmless, because the suprema are not attained, but it is not exact.
* Block [H] checks only `k = 16`, which is how R-LC-1 escaped.
* Block [K] is grid-only.

*Required fix.*

1. Print the computed `sup R` in the final line.
2. Fix the `0.6993` comment.
3. Make block [I] exact. The suprema are `4(13 + log2 k)` at `t -> 3+`, not attained.
4. Add to block [H] the values `R(3) = 77.80, 83.80, 89.80` at `k = 32, 64, 128`.
5. Add to the §6 list of what is not checked: "`WSEP` at its own threshold on a member (see the audit checker [D])".

## 2. What holds

**Theorem WS.** Every step was checked.

* **Threshold and error.** Same-window read distances are `Bin(L, p0)`. Cross-window distances are Poisson-binomial with mean `p0 L + lambda^2 d`. The per-position variances are bounded by `sigma2 = p0(1 - p0) > q1(1 - q1)`. Bernstein with range 1 gives `exp(-Delta^2/(2(sigma2 L + Delta/3))) <= e^{-ell} <= 1/(192 M^2)`. The audit checks the exponent and `ell >= ln(192 M^2)` in exact rationals with a rational upper bound on `ln 2`, for `L < 3000` and powers of ten to `10^12` (audit [B]). The union over the `M^2/2` pairs is `1/384`.
* **Clusters are windows.** On (E1) a first read of a window is more than `theta` from every other window's seed, and every later read of it is within `theta` of its own seed only. So the leader pass makes one seed per window, never reaches the cap `H = 2L > h`, and each cluster is exactly one window's reads. This holds at the real threshold on a real member (audit [D]). The bounds (E2) and (E3) are unconditional union bounds over the true origin groups, so the conditioning on (E1) is harmless.
* **Wrap.** Reads are cyclic windows `W_x`, `x in Z_h`, and `dmin` ranges over all cyclic windows, so reads that cross the origin need no special case. The audit's exhaustive noiseless check includes such windows (audit [D]).
* **Chaining.** `dmin >= 2` makes the `(L-1)`-prefixes distinct, so `W_{x+1}` is the unique successor of `W_x` and the map is one `h`-cycle. This holds for `h = L + 1` (`r = h > L`) up to `h = 2L - 1` (`h < H`). With `dmin = 1` the assembly can fail, so `tau_W >= 2` is used (audit [D]).
* **Membership.** `dmin >= 2` implies primitive and a singleton own-length fibre (audit [E], with its own fibre enumeration). It also implies `dmin >= D - (h - L)`.
* **Amplification.** The exact binomial tails in rationals are `<= 2^-u` for `3 <= u < 200` (audit [B]).
* **Read count.** `X5(2)` with `c_B = 1/52500` is audited (composition3 §X5; b-gt-l audit item 4). The guard `ceil(u/2) m1 4L^2 <= c c_B L^3 u` holds for every `L <= 2 x 10^5` with `c = 6 x 10^6`, and for `L >= 400` with `7 x 10^4` (audit [C]).
* **Work.** The `O(n^2 L)` of naive pairwise comparison is avoided in three ways. Only the first `gM` reads are used. Each read is compared only with at most `H` seeds. The guard `n >= g M H` gives `g M H L <= nL`. The other steps are `O(g H^2 L) <= O(g M H L)`.
* **Containments and the witness.** `W_R1` and `W_band` are `WinSep(2/5 - 1/L)` classes, i.e. `dmin >= 2L/5 - 1` ([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) §1.4). With the crossover `tau_W <= 2L/5 - 1` for every `L >= 303` (exhaustive to `10^6`, last failure 302, audit [A]; analytic chain beyond), both containments hold. The witness `L = 1000`, `h = 1100` has `dmin = 353` by an independent prefix-sum computation (audit [I]).
* **Corollary WS-1.** Correct.

**Proposition D1.** Correct. The audit checks the exact mean `L(1/60 + lambda f_x)` and the variance bound `<= L/5` exhaustively on small cases (audit [F]). The Bernstein exponent `n lambda^2 L/(7.68 h^4)` and the constant `c_D1 c_B lambda^2/7.68 = 2.16 >= 2 ln 2` hold. The rounding window `(h - 1/4, h + 1/3.5)` is checked at its exact endpoints. The argmax gaps exceed `2 eps`. The output length `<= nL` keeps (B3). Membership follows from r2-open Theorem 2.2's loop-plus-path argument, which holds for every `h > L`.

**Proposition LO-CP versus Corollary CP and LO-F.** Correct at `k <= 16`.

* *Per-pair length.* The cheap phase of `LOTOUR-F` uses `m' = floor(n_2/|g'|)` with `|g'| >= |g|`. Against a shorter-or-equal rival this is `floor(n_2/|S|)`. That is the per-pair replacement of Corollary CP's `floor(n_2/B)` with `B := |S|`.
* *Threshold.* `eta_c = 1 + ln(64k/delta)` with `+-1` rounding gives failure `exp((eta_c + 1)/2 - m' D_B)` by LO Lemma 2(b).
* *`delta` budget.* The target `delta/(8k)` per rival is LO-F(2)'s completeness budget.
* *Two-point floor.* Lemma BUD's `n_2 D_B >= (1 - 1/C) C (t - 2) ln 2/4` applies in `C_{|S|}`.
* *Slack.* The `10^-6` slack holds under `X5(2)` and `X5(4)`.
* *Constants.* `R` decreases in `t`, with `R(3) = 71.7996` at `k = 16`; Corollary CP's `71.5416` is reproduced (audit [G]). The move from `71.6` to `71.8` comes from `eta_c` replacing `ln(8ek/delta)`.

**Corollaries BL-τ0 and LIST-END.** Correct as compositions at `k <= 16`.

**LC-K for LO-P.** The suprema are exactly `68, 72, 76, 80` at `k = 16, 32, 64, 128`, approached as `t -> 3+` and not attained (exact rationals per integer interval, audit [H]). The budget `(k - 1)(1/1024 + 1/(8k)) < 1/4` holds for every `k <= 128`. So "72, 76, 80" is right for LO-P.

**Regime table.** Apart from R-LC-1, R-LC-7 and R-LC-8, every row's class, constant, audit state and time matches its source as cited: sepgen Theorem 4.1 (audited, `10^11`, `O(nL)`); the `x10-decoder` §6.1 slice cover (`<= 3 x 10^12`); `out_inv16` (`10^18`); `out_eu16` (x10-t16 §3.2, audited); the `k`-mer decoder (`1.4 x 10^12`); the folding branch (`2.448 x 10^11`, `O(nL)`); `B_R1*` (`215040000`); the session-45/46 classes (audited partial, `O(nL + L)`, constants [judgement] as the note says); E14, E15, E09, E11, E32, E34–E38. The `A^83 C` refutations are off-premise, i.e. soundness only ([long-read-soundness-506.md](long-read-soundness-506.md) §2.3, §3), so they no longer block anything under TC.

**Obligations no longer needed.** Every item in §1.2's table is right except the E35 nuance (R-LC-2): E12, E31, E33, E37, E23 = O5, E27 = O7, E20, E21, E40–E43, E26, E05, E03 as a schedule, E08 = O8, and (O3) with `|g| <= B`.

**Stale lines.** All 13 are accurate (audit [P] and [Q] check the quotes):

* blcheap and nearpercontest status lines against their PASS reviews;
* the sepgen §6 and Ledger, and the tournament-composition Ledger;
* tournament-composition §4 items 2–3 (cited as "§4.2", "§4.3");
* the knownb §3.1 wording;
* the `2.76 x 10^-6` band against Corollary CP and `TOUR2'_L`;
* E30's label against its PASS;
* the 2026-12-13 Summary and Ledger of the gap map;
* the O3 and O4 statements;
* separated-alignment §3;
* the `x10-r1-*` paragraphs.

**Target verifier.** It runs as stated (`1258595` checks, `12/12` mutations, exit 1).

## 3. Memory and process notes

Nothing in user memory bore on the mathematics. No push, PR, comment or post was made. The clone at `/home/user/audit13/repo` was used read-only.
