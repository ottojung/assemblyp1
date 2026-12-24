# Independent audit: full-length-marker-proposer-506.md (full-length marker proposer `FMARK` at `h = L` (Theorem FM), class `H_FM(L)`, Lemmas 1.1, 1.2, W, Z, C, SEL, Propositions D, NE, OUT, PA, OB, RB; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `full-length-marker-proposer-506.md` (sha256 `18330b32f256343bd3bdacf5a85821518d2c82febc752b85d0a32bb91cb9ee64`) and `verify_506_full_length_marker_proposer.py` (sha256 `531678d7f518ae42cfe99a61558fd8fb99878e9b1d5c3843cba8cc6c4f326e99`), intended for `docs/research/`. They were read against a read-only clone of `origin/optimal-noisy` at `100b4e4` (depth 80). That commit contains `8e35858`, the commit the note was written against; the only later commit adds the Lean length-ordered rule and its review and changes none of the notes the note cites. The originals were copied, not edited.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_full_length_marker_proposer_audit.py` (standard library, no shared code; the only shared inputs are the seeded constructions of Proposition OUT, re-implemented from the note's words). It prints `OK: 47118 checks passed (9 blocks; ...)` in about 45 s, including one independent full-size `FMARK` block at `L = 400`; `--nosim` skips that block (about 17 s). `--mutate` is caught by all 9 blocks (`MUTATION: 9/9 blocks caught`) and exits 1; it exits 2 if any block misses its mutation and never prints `OK`.
**Target verifier rerun:** copied next to the clone; `OK: 116205 checks passed (10 blocks); worst Gamma ratio 0.97204 (k = 26, E3, 51.518); c_FM need max 1.2070e+12 at L = 414; L=400 (k, N_c, m_T, m_V) = (26, 32, 118971, 1910); majorant(2e5) = 7.423e+10; oracle (8, 1861); members D1 6.33e-52, 1.82e-20, D(S,1) 84, 49, D(S) 80, 47, tau_0 2901, tau_* 23, defects 120, 30; MAP 1/80, 47/80; simulation random, two-cluster, stress all recovered ([135, 246] in the stress word); R(45) = 80.7508; random members 40/40; links 26` in 3 min 41 s, exit 0. Every printed value is as in the note. `--mutate` prints `MUTATION: 10/10 blocks caught` and exits 1. With `--mutate --quick` it prints `9/10 (missed: ['H'])`, because `--quick` skips block [H] (R-FM-7).

## 0. Verdict

**PASS with repairs R-FM-1..R-FM-7.** Theorem FM is correct as stated: `FMARK` is raw-complete on `H_FM(L)` for every `L >= 400` at `c_FM = 1.25 x 10^12`, with block failure `2^-10`, total failure `2^{-4g} <= 2^-u`, and worst-case `O(nL + L)` work on every input. No finding is major or moderate, and none changes the truth of a theorem, a lemma or a membership claim. Two findings correct wrong reasons or wrong locations that come with right conclusions (R-FM-1, R-FM-2); one corrects an over-claim inside Proposition PA (R-FM-4); one corrects the literal work constant, not `O(nL)` and not `c_FM` (R-FM-5).

The points the audit was asked to try hardest to break all hold:

* **Read budget at `h = L` (focus 1).** This was the most likely failure point and it is not one. The worry was that the per-column requirement `pT n >= const (u + ln L)` grows like `L^{0.23}(u + ln L)` while `N*` is only `Theta(L(u + ln L))`. That is not the shape of the requirement. `FMARK` reads only `g N_blk` reads, and `N_blk = N_c + m_T + m_V` is about `Gamma(k) ell k L^{0.23} + 33 ln(6144 L) L^{0.23}`, that is `L^{0.23}` times a power of `ln L`, which is `o(L)`: `N_blk/L` is `302` at `L = 400`, `2.47` at `10^6`, `0.025` at `10^9` and `2 x 10^-6` at `10^15` (audit [E]). `X5(3)` (composition3 §X5, `t = log2(1/delta) = u`, so the units match) gives `n >= 10^-8 c_FM L u = 12500 L u`, which pays the reads with room at every `L`. Per block, the aligned clean vote reads per column are `pT m_V >= 33 x 0.6932 bitlen(6144 L)`, which is what the per-column Bernstein bound needs for a block failure of `2^-11`; the `u` dependence is carried by the `g = ceil(u/2)` independent blocks, not by the per-column count. The binding constraint is the work guard `g W_blk <= nL`, and `W_blk/L^2` tends to 1 (the naive canonical rotation term `L^2`; the other terms are `O(L^{1.23} (ln L)^4)`), so `Need(L)` tends to `(2/3) 10^8` and is largest at small `L`. Exact integer arithmetic for every `400 <= L <= 2 x 10^5` gives the maximum `1.20697 x 10^12` at `L = 414` (the first length with `k = 27`), exact evaluation on a geometric grid to `10^60` stays below `c_FM`, and an independent majorant is `6.13 x 10^10` at `2 x 10^5` and decreasing to `10^80` (audit [E]). So `c_FM = 1.25 x 10^12` covers the `L^{0.23}` factor uniformly.
* **Lemma W, Corollary W, Lemma Z, Lemma SEL (focus 2).** `P(w~ = v) = pT 57^-d` and `P(Hamming(w~, v) = 1) = pT 57^-d ((k - d)/19 + 59 d)` hold exactly (full noise enumeration, every `d <= k <= 5`); `59 - 1/19 = 1120/19` gives the mean `pT((k/19) Phi + (1120/19) D1)`; `c(v) = 0` gives `D1 >= Phi`. In SEL(ii), `(1 - eps4)(k + 1120) = k + 980` for every `k`, so a phantom's `19 N1 - k N` is at least `(980 Phi - 140) norm > 350 norm`; in SEL(i) the anchor's is at most `(k Phi + 35 + 76 - k Phi + k e_a) norm <= 181 norm` (117.5 at `k = 26`). The `k Phi` own-copy terms cancel exactly. The full-size audit block (independent code, a period-5 stress word with a 28-letter cluster, not the note's words) had 175 phantoms pass test A; the smallest phantom statistic was `1375 norm`, the selected slot's `47.9 norm`, and the block returned `canon(S)`.
* **Lemma C (focus 3).** (i) Given `R`, the `B` class windows are disjoint, so the product form is exact; `1 + p x <= e^{p x}` holds for both signs of `x = e^theta - 1`; `g(R) = sum_j p_{z_j} <= mu` because the `z_j` are distinct; the chord bound `e^{g x} <= 1 + (g/mu)(e^{mu x} - 1)` on `[0, mu]` is convexity in `g`; `E g(R) = B mu/L`. Checked by exact enumeration of the class MGF on 10 small words, 7 values of `theta` of both signs (worst ratio `1 - 1.3 x 10^-10`). (ii) and the three closed forms (U), (L'), (Abs) were re-derived, and each closed rate is at most the optimised compound-Poisson Chernoff exponent on a grid (audit [B]).
* **False anchor hits (focus 4).** A read with exactly one hit at the wrong place is the event `F \ T`, and the vote proof charges it in full: `E Z >= pT(14/15) - P(F) >= pT/3` with `P(F) <= pT W(v) < (3/5) pT`. On an exact enumeration of every noise pattern and rotation of an 8-letter word (`k = 2`), `P(F) = 0.0702 pT <= pT W(v)`, `E Z >= pT(14/15) - P(F)` at every column and wrong letter, and `P(Z != 0) <= P(T u F)` (audit [A]).
* **Worst-case time (focus 5).** Candidate testing is `N_c L (3k + 1)` binary searches of `bitlen(m_T k B) + 1` steps over `k`-letter keys, that is `O(N_c L k^2 log L) = O(L^{1.23} (ln L)^3)`, not `#candidates x n x k`: the test reads are sorted once (`k` radix passes over `m_T k B` windows) and every slot is looked up, never rescanned. KMP plus voting is `O(L)` per vote read. All of it is `O(L^2)` per block, and the guard keeps `g W_blk <= nL` on every input. `W_blk` itself undercounts some steps by a factor below 2 (R-FM-5), which changes neither `O(nL)` nor `c_FM`.
* **The members (focus 6).** `L = 262147` is prime and `k = 55`. Re-implemented from the note's words, `S_1` has 120 non-`A` letters and `D1 = 6.33 x 10^-52`, `S_2` has 30 and `D1 = 1.82 x 10^-20`; `D(S) = 80, 47` and `D(S, 1) = 84, 49` from the difference histogram; `tau_0 = 2901`, `tau_* = 23`. Membership in no other `h = L` row holds: `Z_L` has no subgroup of order `2..8`, so `H_NP0` needs `D(S) >= tau_0` (also Proposition COP); `R1mult` fails at `A^8`; `(H)` fails (`W_1 > L/10` from the `A`-runs with `k_a = ceil(ln L) = 13`); `A^15` repeats; `A^{x2} U_1 A^{x1} U_2` has the same 16-mer spectrum and is not a rotation; `A_dag` is empty above `4^9`. The folding bullet's stated reason is wrong (R-FM-2), but the conclusion holds.
* **Proposition OB (focus 7).** `I(R; Y, Z) = I(R; Y) <= E_R D(P_{Y|R} || Q) = f (14/15) ln 57` with `Q` the noisy `a^L`, and list-Fano gives the stated bounds. For `f = 1` the optimal (MAP) placement probability has a closed form (three likelihood levels: `57`, `1`, `1/57`); it is `0.0142` at `L = 4000` (the note's Monte Carlo: `1/80`), `0.142` at `L = 400`, `6 x 10^-4` at `10^5`, always below the bound (audit [G]). The summary words "cannot place single reads at all" over-state the proposition (R-FM-6).
* **The verifier (focus 8).** It tests what it claims at the stated scope, and every block has a real mutation except [H], whose mutation flips the result instead of a claim, and [I], whose density check is looser than the note's constant (R-FM-7).

Findings (all low):

* Proposition D's maximum is at `L = 413`, not `400` (R-FM-1);
* Proposition OUT's folding bullet gives a false reason (R-FM-2);
* the plain-words threshold for "no landmark" is not Lemma 1.2's `d_FM` (R-FM-3);
* Proposition PA (1) says the averaged variance is "of order `rho^r`", which fails on the near-constant words it is about (R-FM-4);
* `W_blk` undercounts steps, so "work `<= nL`" is not literal (R-FM-5);
* two summary sentences over-state Proposition OB (R-FM-6);
* verifier coverage and one off-by-one in a reported count (R-FM-7).

## 1. Findings

### R-FM-1 (low): Proposition D's maximum is at `L = 413`, not at `L = 400`

*Location:* Proposition D, proof ("This is at most `1.46 x 10^-11` on `400 <= L < 5000` (exact rationals, maximum at `L = 400`) and at the grid points to `10^9`"); verifier block [I].

*Problem.* `klog(L) = 26` on `331 <= L <= 413` and the bound `32(L - 1)(3k/228)(60/228)^{k-1} + (L - 1) 4^{-k}` increases with `L` at fixed `k`. So on `[400, 5000)` its maximum is at `L = 413`: `1.4533 x 10^-11`, against `1.4075 x 10^-11` at `L = 400` (audit [I], exact rationals). The constant `1.46 x 10^-11` is right. The verifier checks only `<= 10^-10`, its comment writes `(61/228)` for `60/228`, and its "grid to `10^9`" is three points (`10^5, 10^6, 10^9`); the decay beyond `5000` is the analytic step, which holds (`ln(228/60)/ln(5/4) = 5.983 > 5.98`).

*Required fix.* In the proof replace "(exact rationals, maximum at `L = 400`) and at the grid points to `10^9`, and it decreases beyond" by "(exact rationals, maximum `1.4533 x 10^-11` at `L = 413`, the last length with `klog(L) = 26`), and beyond `5000` it is below `10^-16` and decreasing". In verifier [I] replace `worst <= F(1, 10 ** 10)` by `worst <= F(146, 10 ** 13)`, record the arg-max, and change the comment `(61/228)` to `(60/228)`.

### R-FM-2 (low): the folding bullet of Proposition OUT gives a false reason

*Location:* §6, Proposition OUT, bullet "**Folding row.** No divisor `q` of `L` has `2q <= L`."

*Problem.* `q = 1` divides every `L`, has `2q <= L` and `q <= sqrt(L/ln L)`. For `q = 1` the folding class is the set of words that are constant off exactly one position, `a^{L-1} c`. The members are outside it because they have 120 and 30 non-`A` letters, not because no divisor exists.

*Required fix.* Replace the bullet by: "**Folding row.** `L` is prime, so the only divisor with `2q <= L` is `q = 1`, whose folding class is the one-defect words `a^{L-1} c`. `S_1` and `S_2` have 120 and 30 letters other than `A`, so they are not in it."

### R-FM-3 (low): the plain-words threshold for "no landmark" is not Lemma 1.2's

*Location:* Plain-words summary, "What is not covered", item 1 ("fewer than about `log_57(32 L k)` defects in every stretch of `k` letters; 3 at `L = 400`, 5 at `L = 262147`").

*Problem.* Lemma 1.2 proves: an anchor window of a near-constant member (`f <= L/(2k)`) carries at least `d_FM(L)` defects, the least `d` with `16 L d <= 57^d`. `d_FM(400) = 3` and `d_FM(262147) = 5`. The summary's `log_57(32 L k)` is `3.145` at `L = 400` and `4.934` at `L = 262147` (audit [I]). Read literally, "fewer than 3.145" counts a window with 3 defects as too sparse, but at `L = 400` a 3-defect window can be an anchor (`16 x 400 x 3 <= 57^3`). At `L = 262147` the two happen to agree (both rule out at most 4 defects). The formula is not the lemma's, and the parenthetical numbers are `d_FM`, not the formula's values.

*Required fix.* Replace "(fewer than about `log_57(32 L k)` defects in every stretch of `k` letters; 3 at `L = 400`, 5 at `L = 262147`)" by "(fewer than `d_FM(L)` defects in every stretch of `k` letters, where `d_FM(L)`, the least `d` with `16 L d <= 57^d`, is about `log_57(16 L d)`: fewer than 3 at `L = 400`, fewer than 5 at `L = 262147`; Lemma 1.2, for words with at most `L/(2k)` defects)".

### R-FM-4 (low): Proposition PA (1) over-states the averaged variance

*Location:* §7.2, Proposition PA (1): "The variance is thus of order `rho^r`, not `L rho^r` as for one fixed placement."

*Problem.* The proved bound is `(r^2 - r + 1) rho^r sum_y (0.017841...)^{d_y}`, and the constant `0.017841... = (3540/188160)/(3307/3136)` is right. But `sum_y 0.017841^{d_y}` is `O(1)` only when few placements are close to the pattern. On the near-constant words that §7.2 discusses, a pattern that holds `j` defects has `d_y = j` at almost all `L` placements over the `A`-runs, so the sum is about `L 0.017841^j`: for the two-point marker `j = 2` it is `3.18` at `L = 10^4` and `318` at `L = 10^6` (audit [I]). The comparison with the single-placement statistic is right (rescaled to mean `c(P)`, one placement has the bound `L rho^r sum_y 0.017841^{d_y}`, so averaging saves a factor `L/(r^2 - r + 1)`); the absolute claim is not.

*Required fix.* Replace "The variance is thus of order `rho^r`, not `L rho^r` as for one fixed placement." by "Its variance bound is a factor `L/(r^2 - r + 1)` below that of one fixed placement rescaled to the same mean. It is of order `rho^r` only when `sum_y (0.017841...)^{d_y} = O(1)`; on a near-constant word, a pattern holding `j` defects has `d_y = j` at almost every placement, and the sum is about `L (0.017841...)^j`."

### R-FM-5 (low): `W_blk` undercounts the elementary steps, so "work `<= nL`" is not literal

*Location:* §4, the definition of `W_blk` ("a bound on the elementary steps of one block"); §5, *Work (B3)* ("That is `W_blk`"); Ledger, Result item 1 ("work `<= nL`").

*Problem.* The list omits three costs of the algorithm as written: copying the `m_T k B` test windows of `k` letters before sorting (`k m_T k B`, as large as the radix term), the second sweep of each LSD pass (counting and distributing; one more `k m_T k B`), and building the `3k` neighbours of each slot (`3 k^2` letters per slot, `3 k^2 N_c L`). With them the steps are at most `3 W_blk` at every `L` (audit [E]; `1.92 W_blk` at `L = 414`, tending to 1 as the `L^2` term takes over). The guard compares the algorithm's own formula `W_blk` with `nL`, so whether it passes, and therefore `c_FM` and Proposition RB, does not change; the work is `O(nL)` with constant 3, not `<= nL`. Counting the omitted terms inside the guard instead would raise the need to `2.32 x 10^12` at `L = 414`, so the repair is to the wording, not the formula.

*Required fix.* In §4 replace "a bound on the elementary steps of one block" by "which bounds the elementary steps of one block up to a factor 3 (the formula omits copying the test windows, the second sweep of each radix pass and the construction of the `3k` neighbour words of each slot; these add at most `2 k m_T k B + 3 k^2 N_c L + N_c L <= 2 W_blk`)". In *Work (B3)* replace "That is `W_blk`." by "Up to the omitted terms named in §4, that is `W_blk`, and the block's steps are at most `3 W_blk`." In the Ledger replace "and work `<= nL`" by "and work at most `3 nL`".

### R-FM-6 (low): two summary sentences over-state Proposition OB

*Location:* Plain-words summary, "What is not covered", item 2 ("For such genomes with few defects in total, no method can place single reads at all"); §7.3, first bullet of the consequences ("no proposer can rely on placing single reads, even after it has learnt `S`").

*Problem.* Proposition OB bounds the probability of placing one read correctly by `(3.7736 f + 0.6932)/ln L`. That is small, not zero: for `f = 1` the optimal placement probability is `0.142` at `L = 400` and `0.014` at `L = 4000` (audit [G]). A rule that keeps only the placeable fraction is excluded only when it keeps a constant fraction, as the note itself says in the next bullet. The second sentence is labelled [judgement] and is acceptable there; the summary states it as fact.

*Required fix.* In the summary replace "no method can place single reads at all: by an information argument (Proposition OB), even someone who knows the genome exactly places a read correctly with probability at most" by "single reads can rarely be placed: by an information argument (Proposition OB), even someone who knows the genome exactly places a read correctly with probability at most". In §7.3 replace "no proposer can rely on placing single reads" by "no proposer can rely on placing a constant fraction of single reads".

### R-FM-7 (low): verifier coverage and one reported count

*Location:* §10 (the `--mutate` sentence and block [H]); plain-words summary, last item of "What is proved"; verifier blocks [H], [E], [I].

*Problem.*

* `--mutate` prints `10/10` only without `--quick`; with `--quick` block [H] is skipped and its mutation is missed (`9/10, missed: ['H']`).
* Block [H] counts a slot in `npassA` before test B, so the printed `[135, 246]` include the selected slot. 134 and 245 slots passed test A and failed test B. The note says "135 and 246 slots passed test A and failed test B before the selected slot" (§10) and "135 and 246 candidates ... passed the first test and were removed by the second" (summary).
* [H]'s mutation sets the result to false instead of replacing a claim; [I]'s density check is `<= 10^-10` (R-FM-1); [E]'s "monomials decreasing" test uses `5/(1 - c0)`, while the note's argument needs `q ln L > j + 1` with `j <= 6`, `q >= 0.77`, that is `ln L > 9.1` (true at `2 x 10^5`, `12.2`); [C]'s second "E5 tail" conjunct (`1.296 <= 1.5`) does not encode the stated form `0.0088 k + 2`.

None of these hides an error: the audit re-derived each item independently.

*Required fix.* In §10 replace "`--mutate` replaces one claim per block with a false variant; every block then fails, it prints `MUTATION: 10/10 blocks caught` and exits 1." by "`--mutate` replaces one claim per block with a false variant; every block then fails, it prints `MUTATION: 10/10 blocks caught` and exits 1 (without `--quick`; with `--quick` block [H] is skipped and reported as missed)." In §10 [H] and in the summary replace "135 and 246" by "134 and 245" (the verifier's printed `[135, 246]` count the selected slot too). In the verifier: [H] mutate a claim (for example require the stress word's selected slot to fail test B); [I] as in R-FM-1; [E] replace `5.0 / (1 - 0.229869)` by `7.0 / 0.77`; [C] replace the second "E5 tail" conjunct by a check of `V(mu5*)/(8 pT) <= 0.0088 k + 2` at `k = 3000` with `pT <= 10^-66`.

## 2. What holds

**Conventions and parameters.** `klog(L) <= ln L/ln(5/4) = 4.4814 ln L`, so `k <= L/3` at `L >= 400`; `klog(L) = 26` exactly on `331..413`. `(20/19)^k <= L^{ln(20/19)/ln(5/4)} = L^{0.22987}`. `X5(3)` is stated with `t = log2(1/delta)`, the note's `u`. At `L = 400`: `k = 26`, `N_c = 32`, `m_T = 118971`, `m_V = 1910`, `N_blk = 120913`, `W_blk = 2.63 x 10^9`.

**Class.** Lemma 1.1 (a)–(c) are correct: a once-occurring window forces primitivity; extending a once-occurring window can only raise each `d_y >= 1`, and `d 57^-d` decreases on `d >= 1`; `W(a) <= D1(a)` because every other `d_y >= 1`. Lemma 1.2 is correct for `f <= L/(2k)` (each changed position lies in exactly `k` windows), with `d_FM = 3, 5, 5, 9, 19` at `L = 400, 262147, 10^6, 10^12, 10^30` and `f_place = 1, 3, 8, 30` at `10^6, 10^12, 10^30, 10^100` (audit [G]). Proposition D: the comparison graph of `w_0` and `w_y` is a forest for `k < L/2` (a cycle would need a coset of order `r >= 2` inside an interval of length `k`, hence `k > L/2`), `d_y ~ Bin(k, 3/4)`, `E[d 57^-d] = (3k/228)(60/228)^{k-1}`, and the bound holds with R-FM-1's location. Proposition NE: even shifts give `d = s`, odd shifts `d = k`, the rest `d = k`; exact `D1 < 1.3 x 10^-3` at `L = 400, 413, 414, 999, 4^9 + 3, 200003` (audit [F]).

**Theorem FM, block correctness.**

* *(G_c).* `N_c pT >= 8.32 > 12 ln 2 = 8.3178`, so `(1 - pT)^{N_c} < 2^-12`.
* *(G_T).* Each `gamma_i` was recomputed from the generic Lemma C rate, not from the note's displayed formulas: `pT/rate_U(pT/2, 1/2)`, `pT/rate_L(8pT/5, 3/16)`, `pT/rate_U(33pT/32, 43/165)`, `max_{Phi in {1, 33/32}} pT/rate_L(Phi pT, e_a/Phi)`, `pT/rate_Abs(pT(33k + 1120)/608, 4pT)`, `pT/rate_L(pT(k + 1120)/38, 140/(k + 1120))` and `pT/rate_Abs(8pT/5, 140 pT/k)`, with rigorous rational `exp` bounds and an upward-rounded `pT`. They agree with the note's closed forms; E6's rate increases in `Phi` and E4's decreases, so the worst cases are `Phi = 1/2` and `Phi = 33/32`; each `gamma_i` is nondecreasing in `pT`. `Gamma(k) >= gamma_i(k)` for `26 <= k <= 3000`, worst ratio `51.518/53 = 0.97204` (E3, `k = 26`), and on the tail `k > 3000` (audit [C]). The event count `k(2 N_c L + 3) = Y/2^12` and `ell = 0.6932 bitlen(Y) > ln Y` give `P(not G_T) <= 2^-12`.
* *Lemma SEL.* As in §0. The selected slot occurs once and has `W(v) < 3/5`. SEL(ii) does not use membership, so on any truth a block that selects a slot selects a once-occurring window.
* *(G_V).* `E Z >= pT/3`, `Var Z <= (8/5) pT`, `|Z - E Z| <= 2`; Bernstein gives the rate `(1/9)/(2(8/5 + 2/9)) = 1/32.8` per unit `m_V pT`, and `m_V` makes each (column, letter) pair fail with probability at most `1/(3L 2^11)` (audit [D]).
* *Amplification.* `2^-12 + 2^-12 + 2^-11 = 2^-10`; the exact binomial tail of `ceil(g/2)` failures among `g = ceil(u/2)` blocks is at most `2^-u` for `3 <= u <= 160`, and `2^g 2^{-5g} <= 2^-u` analytically; `g/u <= 2/3`.

**Proposition RB and `c_FM`.** As in §0: exact maximum `1.20697 x 10^12` at `L = 414`; the note's majorant `7.42 x 10^10` at `2 x 10^5` and the audit's own `6.13 x 10^10` both decrease beyond. `18 c_FM + 1 = 2.25 x 10^13`, far below `SHORT`'s `18 x 2^4140`.

**Family count.** The merged family is `44` (`XREP′` counted beside `LMARK`, long-exact-repeat note §8); with `FMARK` it is `45 <= 128`, and `R(45) = 71.7996 + 6 log2(45/16) = 80.7508 <= 89.8`.

**Proposition OUT, fast contests.** As in §0. Both members are `tau_*`-separated (`80, 47 >= 23`), so §9's resolution claim holds for them.

**Propositions PA (2), (3) and OB.** The inverse-channel weights are `15/14 [Y = b] - 1/56`, with second moments `3307/3136` and `3540/188160`; the work argument of (2) and the truncation argument of (3) are right. Proposition OB and its periodic-background variant (`D(P || mixture) <= D(P || P_phase) + ln p`) are right.

**Links.** All 26 relative links resolve in `docs/research/` at `100b4e4`.

## 3. Memory and process notes

Nothing in user memory bore on the mathematics. No push, PR, comment or post was made. The clone at `/home/user/audit24/repo` was used read-only. The originals in `/home/user/w22` were not edited; the copies are in `/home/user/audit24`, and the target verifier was rerun there, next to the clone.
