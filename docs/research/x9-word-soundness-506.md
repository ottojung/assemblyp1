# X9' word-level verdicts at `L >= 400` and X7' (P-complete) at `Q = 2` (#506 milestone 2)

Status: **research note, new proofs and exact witnesses here, conditional on the audited imports named below; independently audited at `5f68198` (`x9-word-soundness-audit-506.md`): all six items pass, with four non-blocking findings (F1: the bounded-ambiguity abstention reads the #536 group fallback as an abstain path while the length-stage fallbacks feed forward, so the wrap's fallback inventory should be stated; F2: the `C_Q(2)` absorption step is cited, not derived; F3: the inherited X8' bullet is conservative; F4: the minimizer convention `h >= L` versus `h >= L+1`).** Session 49, 2026-12-12, branch `research/506-s49-x9word-20261212`, based on `origin/optimal-noisy` at `bb8baed`. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate; no Lean; no manuscript change. Milestone 2 is **not** claimed.

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite check: [`verify_506_x9_word_soundness.py`](verify_506_x9_word_soundness.py) (standard library only; exact integers and `Fraction`s; no floating point, no randomness). It checks the finite claims of Sec. 7; it does not check any analytical proof.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| (a1) | X9' separated: word-level (P-sound) of the Lemma-4.1 shared-tag branch | **REFUTED here** (Sec. 2): deterministic wrong verified emission (probability 1) on `S* = A^478 C` at `L = 400`, `h = 479`, for every proposed finite `C_0`. |
| (a2) | X9' gap-elimination markers: word-level (P-sound) of the Lemma-4.1 branch | **REFUTED here** (Sec. 3): wrong verified emission with probability `> 1/8` at `u = 3` on `S = A^533 C` at `L = 400`, `h = 534`, for every proposed finite `C_0`. |
| (a3) | X9' bounded ambiguity `Q0 = 1..6`: word-level (P-sound) | **Partial** (Sec. 4): at `L = 400` the branch abstains with probability 1 on every truth (premise vacuous; generator alignment tolerance exceeds 1, so the inferred subgroup is always full and the wrapped fallback fires). General `L >= 400`: **OPEN**, exact gap stated. |
| (a4) | X9' partial rotation ambiguity | **Does not fit** (restated, Sec. 4.3): candidate list, no proved selector. No change. |
| (b) | X7' (P-complete) at `Q = 2` on `(C2)` | **PROVED here** (Sec. 5): with `C_Q(2) = 626502316 < G = 10^9`, `C_{0,7}(2) = 32891371590000`, `c_7(2) = 65782743180000`, on `H7^2` (audited (P-sound) at the same constants, [long-read-soundness-506.md](long-read-soundness-506.md) Theorem 5.1). |
| 6 | Restated composition | **PROVED here** (Sec. 6): `out_7^{(2)}` **replaces** `out_7` (`Q = 1`) in the schedule; unconditional set grows by `H7^2`; final constant `C = 2^4149` unchanged. X9' branches are not scheduled (two refuted as defined, one open). |
| 7 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

Reading note: the refutations in Secs. 2-3 are of the specific Lemma-4.1 abstain-discipline branches built from the audited estimators ([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 4). They are not impossibility proofs for other branches or selectors; no lower bound is claimed anywhere below.

## 1. Setting, shared verifier, and imports

### 1.1 Benchmark (source facts)

As in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and [composition3-promise-506.md](composition3-promise-506.md) Secs. 0-1: `epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, `lambda = 14/15`; `C_506 = C_506(L)` the primitive circular DNA words of length `h >= L >= 2` with singleton own-length `L`-spectrum fibre; reads `n` iid uniform-start oriented length-`L` windows with per-coordinate substitution; the estimator receives `n, L, delta` and the reads, never `h` or `B`. `N*(B,L,delta)` is the minimax requirement whose comparator knows `B` but not `h`. Regimes `R0`-`R4`, thresholds `K`, `K4`, `V = 3307/3136`, `D = 4^L` as in [composition3-promise-506.md](composition3-promise-506.md) Sec. 0.3 and Sec. 4 (`X4`, audited). Yardstick facts used are `X5(2)` (`N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`, `c_B = 1/52500`), `X5(3)` (`N*(L,L,2^-u) >= 10^-8 L(u + ln L)`), `X2'(c)` (`N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)`), and `N* >= 1` (all audited).

### 1.2 Definition P/V and the shared `VERIFY_u` (source facts)

Definition V and Definition P are quoted in [short-read-shared-verify-506.md](short-read-shared-verify-506.md) Sec. 1.2 (from [composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2; audited PASS in [composition3-audit-506.md](composition3-audit-506.md) and [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)). The shared verifier of [shared-verify-composition-506.md](shared-verify-composition-506.md) Sec. 2 (audited Theorem 2.2: fixed, deterministic, worst-case `O(nL)` on every input) is: envelope (saturated, before any payload read), shared core (`STRUCT`, Lemma 2.1: accept iff `c` is the length-`L` window multiset of `g`), dispatch to `check_tag` (tag 0 adds nothing). No soundness is assumed of `VERIFY_u`. Transfer facts used are Theorem 3.1 and Corollary 3.2 there (audited): a branch that always tags its certificate `tag_q` keeps the same `(H_q, N_q, c_q)` and output/acceptance events under the shared verifier; (P-complete) transfers verbatim, and any (P-sound) proof for the branch's own tag transfers to the shared tag.

The X9' branches below are the Lemma-4.1 wraps (`out_q` emits `(g, (0,g,spectrum(g),()))` iff the audited estimator `E` completes on its main path; internal fallback paths — distinguished token in the wrap — become `ABSTAIN`) of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 4.1 (audited Lemma 4.1 there), applied to the separated joint estimator of [separated-length-certificate-506.md](separated-length-certificate-506.md) (with the `#533` generator of [separated-alignment-506.md](separated-alignment-506.md)), the gap-elimination estimator of [gap-elimination-markers-506.md](gap-elimination-markers-506.md), and the six bounded-ambiguity sub-branches `out_{9,Q0}` of Sec. 4.2 there (length certificate of [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md), generator `#536` of [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)). All source estimators are audited at their stated subclass scopes; where a note and its audit disagree, the audit's corrected statement is used. The length-stage defeats of [long-read-soundness-506.md](long-read-soundness-506.md) Secs. 2-3 (audited, including the `L = 400`, `h = 479` instance) concerned the length stage only; Secs. 2-4 here analyse the **generator** stage off-premise to word level.

Finiteness used in Secs. 2-3: for fixed `(B,L)`, `C_506(B)` is finite (words of length `<= B` over a 4-letter alphabet), so `N*(B,L,2^-u)` is a finite integer; any proposed `(P-sound)` constant `C_0` is finite, hence `ceil(C_0 N*)` is finite and `n` below can be chosen larger than every deterministic guard threshold of the fixed estimator at fixed `(L,u)`.

## 2. X9' separated: word-level (P-sound) refuted (deterministic)

**Theorem 2.1 (proved here).** Let `out_sep` be the Lemma-4.1 branch wrapping the separated joint estimator at exponent `u` under tag 0. Then `out_sep` satisfies (P-sound) for no finite constant `C_0`: at `L = 400`, `B = 479`, `u = 3`, the truth `S* = A^478 C` in `C_506` (off-premise for `(A)`), and every
`n >= max(ceil(C_0 N*(B,L,2^-3)), n_min)` with `n_min` finite and explicit below,
`Pr[ out_sep returns a tag-0-verified wrong word ] = 1 > 2^-3`.

*Proof.* All numerals are in verifier blocks A and C.

1. `S* in C_506`, off-premise. `S*` is primitive (one `C`) with loop-plus-path `L`-spectrum (verifier block A: `79` all-`A` windows, `400` distinct one-`C` windows, balance; singleton fibre by the audited loop-plus-path argument of [long-read-soundness-audit-506.md](long-read-soundness-audit-506.md) Sec. 1.2). `D_s(S*) = 2` for all `s != 0` (block A), while premise `(A)` of [separated-length-certificate-506.md](separated-length-certificate-506.md) needs `D(S) >= 2k + 5 a_h = 158 + 5*263 = 1473` (`k = 79`, `a_h = 263`; block C). So `S*` is off-premise: a legitimate (P-sound) test truth.
2. Length stage outputs `400` with probability 1. At `L = 400`: `b = 9`, `a = ceil(sqrt(16*400*9)) = 240`, success threshold `p0 L + 2a = 1556/3 > 400 >=` every Hamming score (block C). Hence every indicator is 1, `z = 1` exactly in every group (any anchor, any reads), `round(1/z) = 1` lies outside `[L, 6L/5)`, each group outputs the fallback `L = 400`, and Boyer-Moore selects `hhat = 400 != 479` with probability 1 whenever guard `(G)` passes. Choose `n_min` so `(G)` passes; possible since `(m+1)g` at `(L,u) = (400,3)` is a fixed finite number.
3. The `#533` generator at `hhat = 400` completes on its main path with probability 1. The joint estimator runs the single-proposed-length near-full generator of [separated-alignment-506.md](separated-alignment-506.md) Sec. 2 at exponent `u+2 = 5` on the independent second block: `b_{400} = 9`, group size `m = 96 b_h = 864`, groups `g_h = ceil(5/9) = 1` (block C). Its guard `(m+1) g_h hhat = 346000` is passed by choice of `n`. Within the single group: a minimizer placement always exists (finite set, fixed tie rule), the most-frequent observed letter exists at every position (`A` if uncovered), so the length-400 consensus word and its canonicalization are always defined; Boyer-Moore over one group returns it (counter `1 != 0`, not a fallback path). This holds for *every* read tuple, with no concentration assumption.
4. The wrap emits `(g, (0,g,spectrum(g),()))` with `|g| = 400 != 479 = |S*|`; `g` is not a rotation of `S*`, and the shared core accepts tag 0 (envelope: `|g| = 400 <= n+L+1` for the chosen `n`). Hence the wrong-verified probability is exactly 1, contradicting (P-sound) `<= 2^-3` at the stated `n` for every finite `C_0`. `[]`

Scope: this refutes (P-sound) for `out_sep` as defined (Lemma-4.1 wrap). It does not prove that no separated-subclass branch can be (P-sound); a modified branch would have to suppress the length-`L` fallback-to-generator main path (e.g. abstain when the length stage reports its fallback value). No such branch is constructed or audited here.

## 3. X9' gap-elimination markers: word-level (P-sound) refuted

**Theorem 3.1 (proved here).** Let `out_gap` be the Lemma-4.1 branch wrapping the gap-elimination estimator of [gap-elimination-markers-506.md](gap-elimination-markers-506.md) at exponent `u`. Then `out_gap` satisfies (P-sound) for no finite constant `C_0`: at `L = 400`, `B = 534`, `u = 3`, the truth `S = A^533 C` in `C_506` (outside the premise band `3h < 4L`), and every `n >= max(ceil(C_0 N*(B,L,2^-3)), n_min)` with `n_min` the estimator's fixed reserved-block total at `(L,u) = (400,3)`,
`Pr[ out_gap returns a tag-0-verified wrong word ] > 1/8 = 2^-3`.

*Proof.* All numerals are in verifier blocks A and B. The estimator's stages use disjoint reserved blocks whose sizes depend only on `(L,u)` (source Sec. 6); on the guard-passing path the stage failure probabilities below are independent of `n`, so `n_min` exists and is finite.

1. Truth and good arms. `S in C_506` (block A, same loop-plus-path argument), `h = 534`, `3h = 1602 > 1600 = 4L`: off-premise. The single-`C` labelled pattern has count `c = 1` (block A), so the good arm set of the discovery stage (source Sec. 3) is nonempty.
2. Discovery still finds a count-one pattern (probability `>= 1/4`). Discovery tests empirical masses against `[11/(16L), 5/(4L)]` and the source halving lemma (Sec. 2 there) needs only: nonempty good set, and separation whenever the estimate is within `u' = (263/267)u` of its mean, `u = 1/(16L)` (block B: good margin `1/h - 11/(16L) = 263u/267` exactly; `c = 0` rejected since `u' < 11/(16L)`; `c >= 2` rejected since `2/h - u' > 5/(4L)`). The source block sizes `m_j >= ceil(2R^2/u^2)(t+j+8)` (`R = 8`, `t = 3`) and Hoeffding at tolerance `u'` give per-arm failure `p_j <= 2 exp(-(t+j+8)(263/267)^2) <= 2^{1-(t+j+8)/2}` (block B: `(263/267)^2 >= 1/2`, `e^-x <= 2^-x`). With `K = 4141444` arms and `J = 22` rounds, `sum_j p_j <= 1/4` (block B: `2^{-1/2} <= 3/4`, geometric sum). The halving lemma's conditional round failure `<= 3 p_j` (source Sec. 2) gives discovery failure `<= 3/4`; the survivor has `c = 1` with probability `>= 1/4`.
3. Certification returns the wrong in-band length `L = 400` (majority failure `< 1/100`). For a count-one survivor of span `d <= 360`, `q = L-d >= 40`, the placement-averaged statistic `Z` has mean `1/h` and `Var(Z) <= 9R^2/q + 1/q^2 <= 5860/L` (source Sec. 4 derivation uses only `c = 1`, so it applies at `h = 534`; block B grids `q = 40..400`). Groups of `m = 2^14 * 5860 * L^3` reads (`g = 7`) satisfy Chebyshev at `1/(16L^2)` with failure `<= 1/64`; on that event `|1/z - h| < (1/8)/(1-1/(8h)) < 1/2` (block B: `2L^2 > h^2`), so `round(1/z) = 534`, which lies outside the accepted band `[400, 4L/3)` since `3*534 = 1602 > 1600`: every group outputs the fallback `L = 400`. Majority failure `<= sum_{i>=4} C(7,i) 64^-i < 1/100` (block B exact).
4. Letter recovery at the wrong length `H = 400 = L` completes (failure `< 1/20`). At `H = L` every translation is admissible (the observed window is all of `Z_H`). Each extension query (survivor pattern extended by one letter; degree `r <= 4`) has mean `c_ext/h in {0, 1/h}` (survivor count one, any `H`): the correct letter has margin `1/534 - 1/(2L) = 133/213600` above the `1/(2L)` threshold, wrong letters have margin `1/(2L)` below it (block B). Per-coordinate `E[M^2] <= V = 3307/3136` (match; mismatch `59/3136 < V`), so `Var <= V^4 < 2`; with the source recovery block `m_rec = 482344960000` reads, Chebyshev and a union over `<= 1600` queries bound failure by `< 1/20` (block B exact fraction). On the good event exactly one letter exceeds the threshold at every offset: recovery completes on its main path and emits a length-400 word.
5. Assembly. Stages use independent reserved blocks (source Sec. 6), so conditional success probabilities multiply:
   `Pr[wrong emission] >= (1 - 3/4)(1 - 1/100)(1 - 1/20) = 1881/8000 > 1/8` (block B computes the sharper exact product `> 0.247`). The emitted word has length `400 != 534`, is tag-0 verified by the shared core, and is a main-path completion (no fallback path taken), so the wrap emits it. This contradicts (P-sound) at `u = 3` for every finite `C_0`. `[]`

Scope: as in Sec. 2, this refutes the Lemma-4.1 branch as defined. The mechanism is exact: at `h = 534`, just above `4L/3`, count-one discovery still separates (margin `263u/267`), certification aliases to the band edge `L`, and recovery completes below `2L`. A repaired branch (e.g. refusing to recover at a fallback-certified length, or certifying `h < 4L/3` before recovery) is not constructed here.

## 4. X9' bounded ambiguity: exact `L = 400` abstention; general case open

### 4.1 At `L = 400` the branch never emits (proved here)

**Theorem 4.1.** For every design `Q0 = 1..6`, every truth `S in C_506` with `|S| <= B`, every exponent `u >= 3` and every `n`, the branch `out_{9,Q0}` abstains with probability 1 at `L = 400`. In particular word-level (P-sound) holds at `L = 400` for trivial reasons (wrong-emission probability 0), and (P-complete) is vacuous there (premise class empty).

*Proof.* All numerals in verifier block D.

1. Premise `(A_{Q0})` is vacuous at `L = 400` on the band: for `h in [401,480)` and every `Q0`, `2k + 12(Q0+1) a_h > h >= D_s` (`A_Q` near-full table `47,51,53,56,56,57`; block D grid). At `h = 400` likewise (`a_400 >= 412`, `12*2*412 > 400`).
2. Main path (`(G)` passes): the length stage selects some `hhat in [400,480)` (on `S* = A^478 C` of Sec. 2 the `z = 1` minimizer is `(Q0,400)`, unique, block D; the abstention argument needs only `hhat` in band). The `#536` near-full generator at proposed length `hhat` computes near-minimum placement sets `N_j` with tolerance `2 a_{hhat}/hhat`. Block D checks `2 a_{hhat} > hhat` for every `Q0 = 1..6` and every `hhat in [400,480)`: the tolerance exceeds 1, while every mismatch fraction lies in `[0,1]`, so `N_j = Z_{hhat}` for every read tuple deterministically. The generated subgroup is therefore all of `Z_{hhat}` (`d = 1`, `q = hhat > Q0`), the generator takes its group fallback on every group, and the Lemma-4.1 wrap abstains. Probability 1, no concentration used.
3. Guard-failure path: the wrapped full-length `#536` generator at `h = L = 400` has `2a > 400` for every `Q0` (full-length table from `26`: `a >= ceil(sqrt(26*400*9)) = 306`; block D), so its near-minimum sets are again all rotations, `q = 400 > Q0`, fallback fires, wrap abstains. `[]`

Remark: the minimizer `(Q0,400)` (source enumeration includes `h = L`) differs from the `(Q0,401)` recorded in [long-read-soundness-audit-506.md](long-read-soundness-audit-506.md) Sec. 1.3 (enumeration over `h >= L+1` there). Both are wrong lengths on `S*`, and Theorem 4.1 is independent of which is selected.

### 4.2 General `L >= 400`: open, exact gap

For larger `L` the premise is nonempty and `2 a_h/h < 1`, so step 2 above fails. Word-level (P-sound) for `out_{9,Q0}` at general `L >= 400` remains **OPEN**. The exact gap: truths (in band or out) for which the length stage selects a wrong `hhat`, the `#536` alignment at `hhat` infers a subgroup of order `q <= Q0`, and the greedy orbit-count consistency checks (integers in `[0,q]`, sums to `c`) pass spuriously, completing with a wrong word. No realisable witness of this form is exhibited, and no candidate-only separation is proved. A failed route in this packet: the `S*` length-stage witness of [long-read-soundness-506.md](long-read-soundness-506.md) does **not** extend to a word-level witness for bounded ambiguity, by Theorem 4.1 at `L = 400` (and the same full-subgroup mechanism whenever `2 a_{hhat} >= hhat`).

### 4.3 Partial rotation ambiguity: does not fit (restated)

The source [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md) (session-45 audit, `Q <= 31`) outputs a guarded **candidate list**, one word per proposed length, with correct inclusion at the true length and **no selector** (its Secs. 1, 5: "candidate inclusion only"). Lemma 4.1 of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) does not apply (no single-output main path); any single-output reduction must select one list entry from the reads alone, and no `O(nL)` selection rule with a proved error bound is known (the likelihood selector is the open `(LOW-ML'-ALG)`/`(LOW-D)` problem). Verdict unchanged: **(P-complete) not proved; no scheduling**. Not an impossibility claim. Filtered-spectrum remains skipped (unaudited), as in the prior packets.

## 5. X7' (P-complete) at `Q = 2` on `(C2)`

### 5.1 The subclass and constants (exact)

Fix `Q = 2`. With `P(S)`, `(D)`, `(A)`, `(B)`, `(E)` as in [long-read-soundness-506.md](long-read-soundness-506.md) Sec. 5.1 and
```
(C2)  |P(S)| <= 2 and every p in P(S) satisfies 4p+2 <= L
H7^2  = {S in C_506 : L >= 400, K <= |S| < K4, (D) holds, and
         at least one of (A), (B), (C2), (E) holds},
```
let `out_7^{(2)}` be the branch of Sec. 5.1 there (the [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) estimator at exponent `u` with `C_Q = C_Q(2)`, every `A^L` fallback replaced by `ABSTAIN`, the group-size guard `m >= 2^14 K_Q U^4/L` added, tag-0 emission). Constants (verifier block E): `R = 2^{2Q} = 16`, `K_Q = 8Q^2R^2+2 = 8194`, and
```
C_Q(2) = 626502316   (least integer with 12 C_Q - 56*2^14*K_Q >= 7; slack 16)
C_{0,7}(2) = C_Q(2)*52500 = 32891371590000,  c_7(2) = 2*C_Q(2)*52500 = 65782743180000,
```
with `C_Q(2)/9 >= 16384` (training guard) and `C_Q(2) = 626502316 < 10^9 = G` (dispatch envelope) — the `C_Q < G` check. (P-sound) for `out_7^{(2)}` at these constants is Theorem 5.1 of [long-read-soundness-506.md](long-read-soundness-506.md) (audited), and is not repeated.

### 5.2 (P-complete) on `H7^2` (proved here)

**Theorem 5.2.** With `N_7(B,L,u) = ceil(C_Q(2) B^4 u/L)`, for every `S in H7^2`, `B >= |S|`, integer `u >= 3` and `n >= N_7(B,L,u)` (so `N_7 <= c_7(2) N*(B,L,2^-u)`), `out_7^{(2)}` returns a tag-0-verified rotation of `S` with probability at least `1 - 2^-u`.

*Proof.* Assembly as in Theorem 3.2 of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) (`Q = 1`), with `K_Q = 8194`, `C_Q = C_Q(2)`. On `H7^2`, `B >= h > L`, so `X5(2)` gives `N_7 <= c_7(2) N*` (ceil factor 2; block E). At `n >= N_7`: `U >= B >= h`; `D <= h^4/L <= n/(C_Q u) <= n/4` by `(D)`; training guard passes (`C_Q(2)/9 >= 16384`, `a <= 3Lu`, `U >= h >= K` from `(D)` second clause); group-size guard passes by the Sec. 5.1 absorption (block E). On the training event `E` (failure `<= 2^{-u-7}`) at least one fine method fires; each is correct except with probability `<= 2^{-u-4}` by the audited (P-sound) assembly. The subclass arms:

* `(A)`: eligible list is the singleton `{h}` — as at `Q = 1`.
* `(E)`: every nonzero eligible difference contains a lap on a cycle of length `>= sqrt(L V^L)`; large-gap method fires — as at `Q = 1`.
* `(B)`: lcm pattern construction succeeds — as at `Q = 1` (no `Q` dependence).
* `(C2)`: let `p_1,...,p_J` (`J <= 2`) be the distinct varying periods, `W = floor(L/2)`. Since `4p_i+2 <= L`, `p_i <= floor((L-2)/4)`, hence every pair satisfies `p_i + p_j <= 2 floor((L-2)/4) <= floor(L/2) - 1 = W-1` (block E grids `L = 400..5000`; algebra: even `L` is equality, odd `L` uses `floor((L-2)/4) = floor((L-3)/4)`). The audited extension argument of [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Sec. 4 (consecutive `p_i`-periodic extensions agree on `>= p_i+p_j` symbols, hence coincide; primitivity contradiction) yields a length-`W` substring of `S` with none of the periods `p_i`. For each `i` take a mismatch at offsets `a_i, a_i+p_i` in that substring; the union pattern (degree `r <= 2J <= 4 = 2Q`, span `<= W-1`) occurs in `S`, and contains an unequal pair at distance `p_i` for every `i`, so it annihilates every varying cycle at any placement. The branch's fixed-placement scan therefore succeeds on `E`. The invariant `d_H = d >= 1` (source Sec. 4) holds, `Var(Z) <= K_Q d^2/L` with `K_Q = 8194` (block E grid: `r <= 4`, `q >= L/2`, `R = 16`), and under the group-size guard Chebyshev at `d/(16U^2)` gives per-group failure `256 K_Q U^4/(mL) <= 256/2^14 = 1/64`; majority over `g = u+4` groups fails with `<= 2^{-2g} <= 2^{-u-4}`.

The branch order (singleton, large-gap, pattern) is safe as at `Q = 1`: whichever fires first is correct on `E`, and `(C2)` guarantees the pattern construction fires if reached. Total failure `<= 2^{-u-7} + 2^{-u-4} < 2^-u` (block E). `[]`

Together with audited Theorem 5.1 of [long-read-soundness-506.md](long-read-soundness-506.md), `out_7^{(2)}` is promise-certified on `H7^2` under tag 0 with `C_{0,7}(2)`, `c_7(2)`. `Q >= 3` remains outside the `G`-envelope on the displayed sufficient condition (audited Sec. 5.4 there; exact: minimal `C_Q(3) >= 22548731222 > 10^9`).

## 6. Restated composition (delta only)

### 6.1 What changes

Exactly one change from [long-read-soundness-506.md](long-read-soundness-506.md) Sec. 6: the scheduled branch `out_7` (`Q = 1`, home `H7^0`) is **replaced** by `out_7^{(2)}` (`Q = 2`, home `H7^2 ⊇ H7^0`, since `(C1)` implies `(C2)`). Same tag 0, same `U >= K` gate, `k = 5` at `L >= 400` unchanged (`k+1 = 6 <= 16`). Bookkeeping (verifier block F): `125 * c_7(2) < 2^4148` and `125 * C_{0,7}(2) < 2^4148`, so Lemma 6.1 there is unaffected with `C_0^comp = 2^4148`. The X9' branches of Secs. 2-4 are **not scheduled**: `out_sep` and `out_gap` have (P-sound) **refuted** (Secs. 2-3), and `out_{9,Q0}` is open in general (Sec. 4).

### 6.2 Unconditional composition

**Theorem 6.1 (unconditional on `U_aud'''`; proved here from audited imports).** Let
```
U_aud''' = {L < 400}  union  R4  union  W_R1  union  H_gamma3
           union  W_band  union  H7^2.
```
For every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every `S in C_506` with `|S| <= B` and `S in U_aud'''`, and every `n >= 2^4148 N*(B,L,delta)`, the selector of Sec. 6.1 returns a rotation of `S` with probability at least `1 - delta`, in worst-case `O(nL)` word-RAM work. Hence `N_A <= ceil(2^4148 N*) <= 2^4149 N*`, final absolute constant **`C = 2^4149`** (unchanged).

*Proof.* Repeat of Theorem 6.2 of [long-read-soundness-506.md](long-read-soundness-506.md) (audited), with `out_7^{(2)}` in place of `out_7`: on `H7^2 subset R3`, affordability `N_7 <= 125 c_7(2) N*(B,L,t) <= 2^4148 N* <= n` by Lemma 6.1 bookkeeping (`X2'(c)`), (P-complete) Theorem 5.2, (P-sound) at the true `(S,B,n,u)` by audited Theorem 5.1 there (threshold `C_{0,7}(2) N*` likewise `<= n`). Every other branch and the union bound `(k+1) 2^{-u} <= 16 * 2^{-ti-4} = 2^{-ti} <= delta` are unchanged. `[]`

### 6.3 Conditional completion and remaining open list (exact)

Unchanged from [long-read-soundness-506.md](long-read-soundness-506.md) Sec. 6.3 except the following two bullets, which replace theirs:

* **`X7'` residual:** `R3 \ H7^2` at `L >= 400` — truths violating `(D)`, or violating all of `(A)`, `(B)`, `(C2)`, `(E)` (including `(C)` with `|P(S)| >= 3` at `Q = 2`). At `Q >= 3`, the soundness-scale constant exceeds `G` on the displayed sufficient condition (audited Sec. 5.4 there). Covering all `Q` uniformly is open.
* **`X9'`:** the Lemma-4.1 branches for separated and gap-marker subclasses have word-level (P-sound) **refuted** (Theorems 2.1, 3.1 here) and cannot be scheduled as defined; a repaired branch (suppressing fallback-length recovery / fallback-length generation) with both halves proved is open. Bounded ambiguity: (P-sound) open in general (Sec. 4.2; at `L = 400` the branch never emits, Theorem 4.1). Partial-rotation selector open; filtered-spectrum skipped (unaudited); a branch covering all of `R1 \ W_R1` (none exists).

All other bullets (`X8'` residual, `X10'` at `L >= 400`, near-periodic route, shared verifier not sound by itself, Lean/manuscript/audit unaudited) are unchanged from Sec. 6.3 there.

## 7. Finite verifier

`python3 docs/research/verify_506_x9_word_soundness.py` (exact integers and `Fraction`s; no floating point, no randomness; runs in seconds) checks:

* **A** Witness words at `L = 400`: `S = A^533 C` (`h = 534`) and `S* = A^478 C` (`h = 479`): primitivity/one-`C`, window multisets (`h-L` all-`A` windows, `L` distinct one-`C` windows), de Bruijn balance, `D_s = 2` for all `s != 0`, count-one `C` pattern; band facts `3*534 > 4*400`, `5*479 < 6*400`.
* **B** Gap-marker chain: good margin `263u/267`, `c>=2` separation, `(263/267)^2 >= 1/2`, `2^{-1/2} <= 3/4`, `K = 4141444`, `J = 22`, discovery sum `<= 1/4`; certification variance `9R^2/q + 1/q^2 <= 5860/L` for `q = 40..400`, reciprocal `< 1/2`, `534` outside band, majority sum `< 1/100`; recovery `V^4 < 2`, `m_rec = 482344960000`, margin `133/213600`, union `< 1/20`, total emission `> 1/8`.
* **C** Separated at `L = 400`: `b = 9`, `a = 240`, threshold `1556/3 > 400`; premise failure `263`, `1473 > 2`; generator `m = 864`, `g_h = 1`, guard product `346000`.
* **D** Bounded at `L = 400`: `2 a_h > h` for all `Q0 = 1..6`, all `h = 400..479` (near-full `A_Q` table) and full-length `2a > 400` (`A_Q` table); premise vacuity grid `h = 401..479`; `z = 1` minimizer `(Q0,400)` by enumeration.
* **E** X7' `Q = 2`: `R = 16`, `K_Q = 8194`; minimal `C_Q(2) = 626502316` (slack 16, fails at `C_Q-1`), conditions (i) and `C_Q < 10^9`; `C_{0,7}(2)`, `c_7(2)` values; envelope `125 c_7(2) < 2^4148`; failure budget; `W`-inequality grid `L = 400..5000`; variance grid (`r <= 4`, `q >= ceil(L/2)`).
* **F** Composition: `125 * c_7(2) < 2^4148`; `k+1 <= 16`.

The script checks finite arithmetic and small instances; the analytical steps are the proofs above and the audited branch theorems.

## Ledger

* **Question.** (a) For at least one X9' subclass, analyse the generator off its premise and prove word-level (P-sound) under the shared `VERIFY_u`, or give a concrete realisable word-level aliasing witness (preferably covering the whole class; `L = 400` instance where needed). (b) X7' (P-complete) at `Q = 2` on `(C2)`, with explicit constants and the `C_Q < G` check. Restate the composition only if it changes.
* **Result.** (a) Separated: word-level (P-sound) **refuted** for the Lemma-4.1 branch (deterministic wrong emission, probability 1, `S* = A^478 C` at `L = 400`; Theorem 2.1). Gap-marker: **refuted** (wrong emission `> 1/8` at `u = 3`, `S = A^533 C` at `L = 400`; Theorem 3.1). Bounded ambiguity: at `L = 400` the branch abstains with probability 1 on every truth (Theorem 4.1); general (P-sound) **OPEN** with exact gap (Sec. 4.2). Partial rotation: does not fit (restated). (b) X7' (P-complete) at `Q = 2` on `(C2)` **proved** (Theorem 5.2), `C_Q(2) = 626502316 < 10^9` checked exactly; with audited (P-sound) at the same constants, `out_7^{(2)}` is promise-certified on `H7^2`. Composition: `out_7^{(2)}` replaces `out_7`; unconditional on `U_aud'''` with unchanged `C = 2^4149` (Theorem 6.1). No milestone completion, no lower bound, no Lean, no manuscript change.
* **Epistemic class.** New analytical proofs/refutations (Theorems 2.1, 3.1, 4.1, 5.2, 6.1) conditional on audited imports at their scopes; exact finite computations (companion script, 41840 checks); explicitly labelled opens (bounded-ambiguity general (P-sound), repaired separated/gap branches, `Q >= 3` envelope, Sec. 6.3 list). The refutations target the named Lemma-4.1 branch definitions only. Not an audit, not a Lean result.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; single-strand oriented uniform-start common-length reads; `N*` comparator knows `B` not `h`; `t, u >= 3`; Definition P with Definition V; audited branch statements at corrected scopes; `s = 4` design exponent; Lemma-4.1 abstain wrap for X9' branches as in [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 4.1.
* **Evidence.** Proofs in Secs. 2-6; audited notes of Sec. 1.2; `verify_506_x9_word_soundness.py`.
* **Failed approaches.** Extending the `S*` length-stage witness to a word-level witness for bounded ambiguity (generator abstains deterministically at `L = 400`, Theorem 4.1). Proving word-level (P-sound) for separated/gap branches from their on-premise analyses (off-premise main paths complete wrongly, Theorems 2.1/3.1). Scheduling refuted or open X9' branches (voids the union bound).
* **Recommended next packet.** (i) Independent audit of this note, especially Theorem 3.1's discovery/Chebyshev constants and Theorem 4.1's generator-tolerance step. (ii) Repaired separated/gap branches suppressing fallback-length generation/recovery, with both (P-) halves. (iii) Bounded-ambiguity word-level analysis at `L > 400` (wrong-length completion region) or a witness there. (iv) X7' residual beyond `(C2)` (`|P(S)| >= 3` at `Q = 2`).
* **Branch and commit.** `research/506-s49-x9word-20261212`, based on `origin/optimal-noisy` at `bb8baed`; this note and its verifier are committed on the branch (signed).
