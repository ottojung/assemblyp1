# Long-read soundness half for the near-full and dense-intermediate groups at L >= 400 (#506 milestone 2)

Status: **research note, new proofs and exact witnesses here, conditional on the audited imports named below; independently audited in [long-read-soundness-audit-506.md](long-read-soundness-audit-506.md) (all items pass; precision findings: the witness is at `L = 71`, the same construction checks at `L = 400`, `h = 479`; the bounded-ambiguity numeral 72 assumes `h >= L+1`; Lemma 4.1's literal `round(1/z) = h/c` fails when `c` does not divide `h`, and its `1/64` bound for `c >= 2` is not the source's rare-marker bound; the `X8'` open bullet is out of date); no Lean; no manuscript change.** Session 49, 2026-12-12, branch `research/506-s49-x9sound-20261212`, based on `origin/optimal-noisy` at `784542a` (newest tip pulled at start). Exactly `epsilon = 1/20` symmetric substitution; no other noise rate. Milestone 2 is **not** claimed.

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite check: [`verify_506_long_read_soundness.py`](verify_506_long_read_soundness.py) (standard library only; exact integers and `Fraction`s; no floating point, no randomness). It checks the finite claims of Sec. 7; it does not check any analytical proof.

## 0. Verdicts

| # | Item (packet order) | Verdict |
|---|---|---|
| 1a | X9' bounded ambiguity `Q0 = 1..6`: length-stage aliasing witness | **PROVED here** (Sec. 2): one explicit truth `S* = A^83 C` at `L = 71`, `h = 84` defeats the length-recovery stage of all six sub-branches deterministically (probability 1 whenever the stage runs). Word-branch (P-sound) under shared `VERIFY_u`: **OPEN** (generator off-premise gap stated exactly). |
| 1b | X9' separated: length-stage aliasing witness | **PROVED here** (Sec. 3): the same `S*` defeats the reciprocal-rounding stage deterministically (probability 1). Word-branch (P-sound): **OPEN** (generator `#533` off-premise gap stated exactly). |
| 1c | X9' gap-elimination markers | **Partial** (Sec. 4): in-band denominator soundness lemma proved (conditional on selection/concentration stated); off-band alias `h = 2L`, `c = 2` exact; explicit `C_506` words with count-2 patterns exhibited; selection-survivor and recovery steps **OPEN**. |
| 1d | X9' partial rotation ambiguity | **Does not fit** (restated, Sec. 4.4): candidate list, no proved selector. No change. |
| 2 | X7' residual at fixed `Q >= 2` | **PROVED here** (Sec. 5): (P-sound) for every truth at `Q = 2` with explicit `C_Q(2) = 626502316 < G = 10^9`, `C_{0,7}(2) = 32891371590000`, `c_7(2) = 65782743180000`. `Q >= 3` exceeds the `G`-envelope on the displayed sufficient condition (exact). (P-complete) at `Q = 2` **OPEN** (not attempted). |
| 3 | Restated composition, final constant, remaining open list | **PROVED here** (Sec. 6): unconditional on `U_aud''` (unchanged), `C = 2^4149` (unchanged); exact remaining list in Sec. 6.3. |
| 4 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

Reading note on item 1: a failed (P-sound) construction below is an exact obstruction to the stated proof route, not an impossibility proof; no lower bound is claimed anywhere. Length-stage defeat does not by itself violate word-level (P-sound); the word-level verdicts stay **OPEN** with the exact gap named.

## 1. Setting, shared verifier, and imports

### 1.1 Benchmark (source facts)

As in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and [composition3-promise-506.md](composition3-promise-506.md) Secs. 0-1: `epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, `lambda = 14/15`; `C_506 = C_506(L)` the primitive circular DNA words of length `h >= L >= 2` with singleton own-length `L`-spectrum fibre; reads `n` iid uniform-start oriented length-`L` windows with per-coordinate substitution; the estimator receives `n, L, delta` and the reads, never `h` or `B`. `N*(B,L,delta)` is the minimax requirement whose comparator knows `B` but not `h`. Regimes `R0`-`R4`, thresholds `K`, `K4`, `V = 3307/3136`, `D = 4^L` as in [composition3-promise-506.md](composition3-promise-506.md) Sec. 0.3 and Sec. 4 (`X4`, audited). Yardstick facts used are `X5(2)` (`N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`, `c_B = 1/52500`), `X5(3)` (`N*(L,L,2^-u) >= 10^-8 L(u + ln L)`), `X2'(c)` (`N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)`), and `N* >= 1` (all audited).

### 1.2 Definition P/V and the shared `VERIFY_u` (source facts)

Definition V and Definition P are quoted in [short-read-shared-verify-506.md](short-read-shared-verify-506.md) Sec. 1.2 (from [composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2; audited PASS in [composition3-audit-506.md](composition3-audit-506.md) and [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)). The shared verifier of [shared-verify-composition-506.md](shared-verify-composition-506.md) Sec. 2 (audited Theorem 2.2: fixed, deterministic, worst-case `O(nL)` on every input) is: envelope (saturated, before any payload read), shared core (`STRUCT`, Lemma 2.1: accept iff `c` is the length-`L` window multiset of `g`), dispatch to `check_tag` (tag 0 adds nothing). No soundness is assumed of `VERIFY_u`. Transfer facts used are Theorem 3.1 and Corollary 3.2 there (audited): a branch that always tags its certificate `tag_q` keeps the same `(H_q, N_q, c_q)` and output/acceptance events under the shared verifier; (P-complete) transfers verbatim, and any (P-sound) proof for the branch's own tag transfers to the shared tag. The `SHORT` tag 10 of [short-read-shared-verify-506.md](short-read-shared-verify-506.md) Sec. 2 (audited PASS in [short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md)) extends the tag set to `{0,...,10}`.

### 1.3 Sources read on `origin/optimal-noisy` at `784542a`

[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) with [long-read-branches-shared-verify-audit-506.md](long-read-branches-shared-verify-audit-506.md) (X9' subclasses have (P-complete) only; aliasing/generator obstructions; X7' fitted only at `Q = 1` on `H7^0`); [shared-verify-composition-506.md](shared-verify-composition-506.md) with [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md) (`VERIFY_u`, tags, Definition P/V); [short-read-shared-verify-506.md](short-read-shared-verify-506.md) with [short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md) (SHORT-tag fitting pattern); [dense-long-read-sound-506.md](dense-long-read-sound-506.md) with [dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md) (how `G*` gave (P-sound) for `R4`: training event, prefix certificate, holdout ML, `C_0 = 2^42`); [full-read-bl-certificate-506.md](full-read-bl-certificate-506.md) with [full-read-bl-certificate-audit-506.md](full-read-bl-certificate-audit-506.md) (per-truth TV separation, `G*` completeness obstruction at `B = L`, `(GUARD_BL)` fixed-candidate gap); the X9' branch notes [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) (session-45 PR #538 audit: no defect; design `1 <= Q <= 6`; premise `(A)`: subgroup `H0 <= Z_h` of order `<= Q` with `D_s >= 2k + 12(Q+1)a_h` outside `H0`, `5h < 6L`), [separated-length-certificate-506.md](separated-length-certificate-506.md) (session-45 PR #538 audit: no defect; premise `(A)`: `D(S) >= 2k + 5 a_h`, `5h < 6L`), [gap-elimination-markers-506.md](gap-elimination-markers-506.md) (session-46 PR #543 audit: no blocking defect; premise `3h < 4L` plus a unique labelled pattern on `r <= 3` offsets); [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) (two audits of `631eacf`, both PASS within scope; premises `(D)+(A)-(E)` quoted in Sec. 5.1 below). Where a note and its audit disagree, the audit's corrected statement is used.

## 2. X9' bounded ambiguity: a realisable length-stage witness for every `Q0 = 1..6`

### 2.1 The witness

Fix `L = 71`, `h_true = 84`, `hhat = 72`, and `S* = A^83 C` (83 A's then one C, circular, length 84). Then:

1. `L < hhat < h_true < 6L/5`: `71 < 72 < 84` and `5*84 = 420 < 426 = 6*71` (exact, verifier block A).
2. `S*` is primitive (exactly one C, so no nontrivial period) and `S* in C_506`: its length-71 windows are 13 copies of `A^71` (starts `0..12`) and 71 distinct one-C windows (starts `13..83`), forming the loop-plus-path spectrum of Lemma 3.3 of [short-read-shared-verify-506.md](short-read-shared-verify-506.md) (audited); the verifier block B re-checks the window multiset, balance, connectivity and primitivity of this instance.
3. `D_s(S*) = 2` for every `s != 0` (rotating moves the single C: the two words differ exactly at the old and new C positions; verifier block B checks all 83 rotations). With `k = h - L = 13` and `a_h = ceil(sqrt(A_Q h ceil(log2 h))) >= 167` for every design `Q0` (the near-full table `A_Q = 47,51,53,56,56,57`; verifier block B), the premise threshold satisfies `2k + 12(Q0+1)a_h >= 26 + 24*167 = 4034 > 2` for every `Q0 = 1..6`. Since `|H0| <= 6 < 84`, every candidate `H0` leaves some `s != 0` outside it with `D_s = 2` far below threshold: premise `(A)` **fails** for every `Q0`. (So `S*` is a legitimate off-premise truth for (P-sound).)
4. The exact alias: `7/84 = 6/72 = 1/12` (verifier block A). More is true (Sec. 2.2): the estimator never even sees a near-miss.

Remark on `Q0 <= 5`. Exact aliasing `c_big/h_true = c_small/hhat` with `c_small <= Q0 < c_big` needs `h_true/hhat = c_big/c_small >= (Q0+1)/Q0 >= 6/5`, while two band lengths have ratio strictly below `6/5`; hence exact aliasing is possible only at `Q0 = 6` (here `7/6 < 6/5`). The witness below does not need exact aliasing: it defeats the stage for every `Q0 = 1..6` alike.

### 2.2 Deterministic defeat of the length-recovery stage

The estimator of [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) Secs. 2-4 uses `b = ceil(log2 L) = 7`, `a = ceil(sqrt(16 L b)) = 90` (`16*71*7 = 7952`, `89^2 < 7952 <= 90^2`; block A), central thresholds `T_j = p0 L + (8j+4)a` with `p0 = 29/300`, compared against integer mismatch scores in `[0, L]`. The lowest acceptance threshold is `T_0^- = T_0 - 2a = p0 L + 2a = 56059/300 ~ 186.86 > 71 >= L` (exact, block A). Hence **every** read score passes **every** threshold pair, for **every** anchor: all empirical frequencies are `z_j^pm = 1` exactly (no randomness). The first pair (`j = 0`, gap `0 <= 4e`) is selected and `z = 1` exactly.

Length recovery enumerates pairs `(c,h)` with `1 <= c <= Q0` in the band and takes the least minimizer of `|c/h - z| = |c/h - 1|`. Since `h >= L+1 = 72`, `c/h <= Q0/72` with equality iff `(c,h) = (Q0,72)` (both band endpoints attained: `5*72 < 6*71`), the unique minimizer is `(Q0,72)` for every `Q0`, regardless of tie order (block A checks the enumeration for each `Q0`). Every group outputs length 72 deterministically; Boyer-Moore majority over `g = t+2` identical outputs selects `hhat = 72 != 84 = h_true`.

**Theorem 2.1 (length-stage defeat; proved here).** For `L = 71`, the truth `S* = A^83 C in C_506` (off-premise for every `Q0 = 1..6`), the bounded-ambiguity length-recovery stage outputs `72 != 84` with probability exactly 1 whenever its guard `(m+1)g <= floor(n/2)` passes (and the joint estimator then runs its second stage at the wrong length 72). The rational alias `7/84 = 6/72` is the `Q0 = 6` instance of the same mechanism.

*Proof.* Sec. 2.1 items 1-4 (all exact finite checks in blocks A-B) plus the paragraph above: `z = 1` exactly since `T_0^- > L >= score`; unique minimizer `(Q0,72)`; all groups agree. `[]`

### 2.3 What this does and does not defeat

It defeats the **length certificate** of [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md): that note's length stage provably mis-reports on a realisable singleton-fibre truth. It does **not** by itself violate word-level (P-sound) of the Lemma-4.1 shared-tag branch (`out_{9,Q0)` of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 4.2): after selecting `hhat = 72`, the near-full bounded-ambiguity single-proposed-length generator runs at the wrong length on the independent second half, and its off-premise behaviour (completion with a wrong word vs. guard-failure abstention) is uncontrolled by any audited statement. Hence:

**Word-branch (P-sound) for bounded ambiguity `(A_{Q0})`, `Q0 = 1..6`: OPEN.** The exact gap is the off-premise completion behaviour of the `#536` near-full generator at a wrong proposed length. A failed construction is not an impossibility proof; no lower bound is claimed.

## 3. X9' separated: the same witness defeats reciprocal rounding

The estimator of [separated-length-certificate-506.md](separated-length-certificate-506.md) Secs. 2-3 tests `Hamming(R,Y) <= p0 L + 2a` with the same `p0, a = 90` at `L = 71`. Since `p0 L + 2a = 56059/300 > 71 >=` every score, the success probability is exactly 1 for every anchor and every latent start: `p = 1`, `z = 1` exactly in every group. Reciprocal rounding gives `1/z = 1`, outside `[L, 6L/5) = [71, 85.2)`, so every group outputs the fallback `L = 71`; Boyer-Moore majority selects `hhat = 71 != 84`.

Premise failure: `D(S*) = 2` (Sec. 2.1 item 3) while `(A)` needs `D(S) >= 2k + 5 a_h = 26 + 5*97 = 511` (`a_h = ceil(sqrt(16*84*7)) = 97` since `96^2 < 9408 = 16*84*7 <= 97^2`; block B). `S* in C_506` is Sec. 2.1 item 2.

**Theorem 3.1 (length-stage defeat; proved here).** For `L = 71`, the truth `S* = A^83 C in C_506` (off-premise), the separated length stage outputs `71 != 84` with probability exactly 1 whenever guard `(G)` passes.

*Proof.* The paragraph above; all numerals in blocks A-B. `[]`

**Word-branch (P-sound) for separated `(A)`: OPEN.** The exact gap is the off-premise behaviour of the `#533` single-proposed-length generator at wrong length 71 (its alignment proof needs `(A)` itself; no candidate-only separation is proved). Same epistemic status as Sec. 2.3.

## 4. X9' gap-elimination markers: denominator lemma, off-band alias, opens

### 4.1 In-band denominator soundness (conditional lemma; proved here)

Consider the certification stage of [gap-elimination-markers-506.md](gap-elimination-markers-506.md) Sec. 4 at any `L >= 2`, with selected marker of degree `r <= 3`, span `d`, `q = L - d >= L/10`, on truth `h` with `L <= h < 4L/3` (the premise band). Let the selected pattern have true count `c >= 0` in `S`.

**Lemma 4.1.** Conditional on (i) the selected pattern occurring (`c >= 1`) and (ii) the group mean estimate satisfying `|mean Z - c/h| < 1/(16L^2)` (the imported per-group Chebyshev event, failure `<= 1/64`), reciprocal rounding returns `round(1/z) = h/c` exactly when `z > 0`; in particular if `c >= 2` then `h/c < 2L/3 < L` lies outside the accepted band `[L, 4L/3)`, so the group does **not** certify a wrong in-band length (it returns `L`).

*Proof.* `|z - c/h| < 1/(16L^2) <= 1/(8h^2)` since `h < 4L/3` gives `16L^2 > 8h^2` (`2L^2 > h^2` as `h^2 < 16L^2/9 < 2L^2`). Hence `|1/z - h/c| < (1/8)/(1-1/(8h)) < 1/2` for `z > 0` by the same algebra as the source Sec. 4. If `c >= 2`, `h/c <= h/2 < 2L/3 < L`. `[]`

So inside the premise band, the denominator stage is sound **for every truth and every selected occurring pattern**: `c = 1` recovers `h`, `c >= 2` is rejected, `c = 0` gives mean 0. The remaining gaps are exactly: (a) the discovery survivor off-premise (no count-one marker: the halving lemma needs a nonempty good arm set, so which pattern survives, or failure token, is uncontrolled); (b) concentration (ii) for a data-dependent survivor (no union over all arms is proved); (c) letter recovery at a wrong length (its threshold analysis assumes the correct `H` and unique anchor).

### 4.2 Off-band alias (exact)

Outside the premise band, `c = 2` with `h = 2L` gives `h/c = L`, inside the accepted band: denominator certification at the wrong length `L` passes its rounding check exactly (verifier block F checks the arithmetic `h/c = L` and the in-band rejection `(4L/3)/2 < L`). A concrete primitive singleton-fibre witness with `h = 2L`, no unique `r <= 3` pattern, and a `c = 2` discovery survivor whose recovery completes is **not exhibited**; the aliasing arithmetic is proved, the witness is open. This matches and sharpens obstruction Sec. 4.4 of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md).

**Word-branch (P-sound) for gap-marker subclass: OPEN** with gaps (a)-(c) above.

### 4.3 Explicit `h = 2L` singleton-fibre words with count-2 patterns (exact instances)

The verifier block F exhibits, at `L = 12`, `h = 24`, explicit primitive words in `C_506` (primitivity plus spectrum balance/connectivity checked exactly; fibre-1 by the BEST count `ec = 1`, i.e. a unique Euler circuit, checked exactly) carrying labelled `r <= 3` patterns of count exactly 2 with `h/c = L`, e.g. `S = AACGAAAATAAAATAAAAAAAAAA` (length 24; two T's at positions 8 and 13; single-`T` count 2 so `h/c = 12 = L`). These realise the **denominator arithmetic** of Sec. 4.2 on genuine `C_506` truths (the census may also contain unique markers, so the words can be home; they are not claimed off-premise). Whether the discovery stage selects such a pattern (gap (a)) and whether recovery emits (gap (c)) is open: the instances are aliasing-arithmetic witnesses, not end-to-end certificate defeats.

### 4.4 Partial rotation ambiguity: does not fit (restated)

The source [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md) (session-45 audit, `Q <= 31`) outputs a guarded **candidate list**, one word per proposed length, with correct inclusion at the true length and **no selector** (its Secs. 1, 5: "candidate inclusion only"). Lemma 4.1 of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) does not apply (no single-output main path); any single-output reduction must select one list entry from the reads alone, and no `O(nL)` selection rule with a proved error bound is known (the likelihood selector is the open `(LOW-ML'-ALG)`/`(LOW-D)` problem). Verdict unchanged: **(P-complete) not proved; no scheduling**. Not an impossibility claim. Filtered-spectrum remains skipped (unaudited), as in the prior packet.

## 5. X7' residual at fixed `Q = 2`: (P-sound) numerals with `C_Q < G`

### 5.1 The subclass and the branch

Fix the design constant `Q = 2`. Let `P(S)` be the set of lengths of simple directed cycles of heavy edges (multiplicity at least two) of the length-`L` spectrum graph, as in [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Sec. 1, and define

```
(D)   h^4 >= L D  and  h^2 >= L^2 V^L        (D = 4^L, V = 3307/3136)
(A)   P(S) is empty
(B)   all elements of P(S) divide some integer p <= floor(L/2)
(C2)  |P(S)| <= 2 and every p in P(S) satisfies 4p+2 <= L
(E)   every p in P(S) satisfies p^2 >= L V^L
H7^2  = {S in C_506 : L >= 400, K <= |S| < K4, (D) holds, and
         at least one of (A), (B), (C2), (E) holds}
```

(`(D)` second clause is `h >= K` exactly, as in [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 3.) The branch `out_7^{(2)}` is defined exactly as `out_7` there (Sec. 3.1: run the deterministic estimator of [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Secs. 2-6 at exponent `u` with `C_Q = C_Q(2)` below; replace every `A^L` fallback by `ABSTAIN`; add the group-size guard `m >= 2^14 K_Q U^4/L`; on success emit `(g, (0,g,c,()))` with `c` the sparse spectrum of `g` under tag 0), with the `Q = 2` constants `R = 2^{2Q} = 16`, `K_Q = 8Q^2R^2 + 2 = 8194`.

Work is worst-case `O(nL)` with an absolute (`Q = 2` fixed) constant on every input, by the same accounting (source `O_Q(nL+L)` with `Q` fixed, two `O(1)` guards, `O(|g|L)` spectrum computation; envelope `|g| <= U <= n+L+1`, `support(c) <= |g|` as in the `Q = 1` case). `VERIFY_u` accepts every emitted pair by the shared core; tag 0 adds nothing.

### 5.2 The constant `C_Q(2)` (exact)

Conditions from the proof (all checked in verifier block C): (i) `C_Q/9 >= 16384` (training guard); (ii) the group-size guard passes at the promise scale; (iii) `C_Q < G = 10^9` (dispatch envelope of Sec. 6.1).

For (ii): `m = floor(n2/g) >= n/(2g) - 1` with `g = u+4 <= 7u/3` (`u >= 3`), and `n >= C_Q U^4 u/L`, so `m + 1 >= 3 C_Q M/14` where `M = U^4/L >= L^3 >= 8` (since `U >= L >= 2`). Requiring `m >= 2^14 K_Q M` follows from `3 C_Q M/14 >= 2^14 K_Q M + 1`, i.e. `(3 C_Q/14 - 2^14 K_Q) M >= 1`, which holds when `12 C_Q - 56*2^14 K_Q >= 7` (using `M >= 8`; exact integer form, block C). This tightens the displayed `C_Q >= 2^14 K_Q * 28/3` of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 3.4 (which absorbs the `-1` by doubling) and matches the `(14/3) 2^14 K_Q` form recorded in the audit Sec. 2.3. With `K_Q = 8194`:

```
C_Q(2) = 626502316, since 12*626502316 - 56*16384*8194 = 16 >= 7
(and 626502316 is minimal: one less gives 4 < 7; block C).
```

Conditions: (i) `626502316/9 >> 16384` ✓; (iii) `626502316 < 10^9 = G` ✓ (block C). Set `C_{0,7}(2) = C_Q(2) * 52500 = 32891371590000` and `c_7(2) = 2 * C_Q(2) * 52500 = 65782743180000` (block D). Envelope: `125 * c_7(2) ~= 8.2 x 10^15 << 2^4148` and `125 * C_{0,7}(2) << 2^4148` (block D), so the Sec. 6.1 bookkeeping is unaffected.

### 5.3 (P-sound) for every truth at `Q = 2`

**Theorem 5.1 ((P-sound); proved here).** With `C_{0,7}(2)` above, for every `L >= 2`, `B >= L`, `S in C_506` with `|S| <= B`, every integer `u >= 3` and every `n >= C_{0,7}(2) N*(B,L,2^-u)`,

```
Pr[ out_7^{(2)} returns a tag-0-verified (g,C) with g not a rotation of S ]
    <= 2^-u.
```

*Proof.* Identical assembly to Theorem 3.1 of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 3.2 (which uses neither `(D)` nor `(A)-(E)`), with `K_Q = 8194`, `C_Q = C_Q(2)`: guard failures abstain (probability 0); otherwise `U >= h` (`B > L`: `nL >= C_{0,7}(2) c_B B^4 u = C_Q(2) B^4 u` since `C_{0,7}(2) c_B = C_Q(2)`; `B = L`: `h = L <= U` by guard). Training event `Pr[E^c] <= 2^{-u-7}` (Bernstein; guard `n1 >= 16384 U^2 V^L a` follows from `C_Q(2)/9 >= 16384` and `a <= 3Lu`, as in the `Q = 1` case). Conditional on `E`, exactly one fine method fires, each sound for every truth: singleton (eligible singleton is `h`, Euler spelling is a rotation by singleton fibre); large-gap (`Delta^2 >= L V^L`: per-group `16 V^L U^4/(m Delta^2) <= 16 U^4/(mL) <= 16/(2^14 K_Q) <= 1/64` since the guard gives `m >= 2^14 K_Q U^4/L`); short-pattern (`Var(Z) <= K_Q d^2/L` with `K_Q = 8194`; Chebyshev at `d/(16U^2)` gives `256 K_Q U^4/(mL) <= 256/2^14 = 1/64` exactly under the guard; `d >= 1` as in the `Q = 1` case). Majority over `g = u+4` groups fails with `<= 2^{-2g} <= 2^{-u-4}`. Total `2^{-u-7} + 2^{-u-4} = 2^-u(1/128+1/16) < 2^-u` (block D). `[]`

No hypothesis `(A)-(E)` or `(D)` is used; they enter only completeness, which is **not** proved here: **(P-complete) on `(C2)`/`H7^2` is OPEN** (the firing argument needs rechecking at `J <= 2` and is not attempted). Hence `out_7^{(2)}` is **not scheduled** in Sec. 6 (scheduling needs both halves).

### 5.4 `Q >= 3` exceeds the dispatch envelope (exact)

`K_Q = 8Q^2 4^Q + 2` is strictly increasing in `Q`, so the minimal sufficient `C_Q` of Sec. 5.2 is increasing. At `Q = 3`: `R = 64`, `K_Q = 8*9*4096 + 2 = 294914`, and `12 C_Q - 56*16384*294914 >= 7` forces `C_Q >= 22548731222 > 10^9 = G` (exact, block E). Hence no `Q >= 3` fits the `G = 10^9` dispatch envelope on the displayed sufficient condition. This is a property of this proof route (the sufficient guard-absorption), not an impossibility proof; tighter guard accounting or a larger dispatch envelope is not attempted here.

## 6. Restated composition

### 6.1 Family, dispatch, constants

The selector is that of [shared-verify-composition-506.md](shared-verify-composition-506.md) Sec. 4.1 as restated in [short-read-shared-verify-506.md](short-read-shared-verify-506.md) Sec. 5.1 and [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 5.1 (independent gates, first verified certificate in fixed order, else `A^L`; design `s = 4`, `u = ti + 4`), with the shared verifier (tags `0`-`5`, `10`) and dispatch constants `G = 10^9`, `G_ = 10^5`. The **unconditional** family is unchanged:

```
G* (tag 0, R4),  B_R1* (tag 1, W_R1),  B* (tag 2, W_band),
B_gamma3 (tag 5, H_gamma3),  out_7 (tag 0, H7^0, Q = 1)
```

(`k = 5` at `L >= 400`; at `L < 400`: `G*`, `SHORT`, `k = 2`.) The X9' branches of Secs. 2-4 are **not scheduled** (word-level (P-sound) open; scheduling them would void the union bound), and `out_7^{(2)}` is **not scheduled** ((P-complete) open). Constants (`C_0`, `c_q`): `G*` `2^42`, `2^42`; `B_R1*` `10^8`, `215040000`; `B*` `10^8`, `215040000`; `B_gamma3` `10^13`, `1.4 x 10^13`; `out_7` (Q=1) `2^25 * 52500`, `2^26 * 52500`; `SHORT` `2^4096`, `2^4140`.

**Lemma 6.1 (bookkeeping; exact, block G).** `C_0^comp = 2^4148` dominates `125 C_{0,q}` and `125 c_q` for every scheduled branch, `(4/3)G/c_B = 7 x 10^13`, and `4 G_ / c_ = 4 x 10^13` (binding term `SHORT`: `125 * 2^4140 < 2^4147 < 2^4148`).

### 6.2 Unconditional composition (unchanged set and constant)

**Theorem 6.2 (unconditional on `U_aud''`; proof as in [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Theorem 5.2, unchanged).** Let

```
U_aud'' = {L < 400}  union  R4  union  W_R1  union  H_gamma3
           union  W_band  union  H7^0 (Q = 1).
```

For every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every `S in C_506` with `|S| <= B` and `S in U_aud''`, and every `n >= 2^4148 N*(B,L,delta)`, the selector returns a rotation of `S` with probability at least `1 - delta`, in worst-case `O(nL)` word-RAM work. Hence `N_A <= ceil(2^4148 N*) <= 2^4149 N*`, final absolute constant **`C = 2^4149`** (unchanged).

*Proof.* Repeat of the audited proof (union bound `(k+1)2^-u <= 16 * 2^{-ti-4} = 2^{-ti} <= delta`; work `k` branch calls plus `k` verifications, `O(nL)`). No new branch is scheduled, so no new case arises. `[]`

### 6.3 Conditional completion and remaining open list (exact)

**Theorem 6.3 (conditional).** Assume at every `L >= 400` the following are supplied by branches fitting the shared verifier with constants in the envelope of Lemma 6.1: `X7'` on `R3 \ H7^0` (including (P-complete) at `Q = 2` on `(C2)`); `X8'` on `R2_open`; `X9'` on `R1 \ W_R1` (word-level (P-sound) for the three subclasses, or a proved selector for partial-rotation lists); `X10'` on `R0`. Then the selector achieves `N_A <= 2^4149 N*` for every truth. No part of the assumption is proved here.

Remaining open list (exact; nothing hidden in "etc."):

* **`X7'` residual:** `R3 \ H7^0` at `L >= 400` — truths violating `(D)`, or violating all of `(A)`, `(B)`, `(C1)`, `(E)` (including `(C)` with `|P(S)| >= 2` at `Q = 1`). At `Q = 2`, (P-sound) is proved here (Theorem 5.1) but (P-complete) on `(C2)` is open. At `Q >= 3`, even the soundness-scale constant exceeds `G` on the displayed sufficient condition (Sec. 5.4). Covering all `Q` uniformly is open.
* **`X8'` residual:** `R2_open` (tiers as in [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 5.3), `(LOW-D)`, `(LOW-D-C1)`, `(LOW-ML'-ALG)`; the `L >= 410` tier-B retune.
* **`X9'`:** word-level (P-sound) for bounded-ambiguity `(A_{Q0})` (length defeated here, Theorem 2.1; generator gap open), separated (length defeated here, Theorem 3.1; generator gap open), and gap-marker subclasses (denominator lemma here, Lemma 4.1; selection/recovery gaps open); a proved selector for partial-rotation candidate lists; filtered-spectrum (skipped, unaudited); a branch covering all of `R1 \ W_R1` (none exists).
* **`X10'` at `L >= 400` (`R0`):** unchanged — only slices audited; no `O(nL)` decoder for all primitive length-`L` words (`G*` provably not complete at the `B = L` scale).
* **Near-periodic route** (`H_q^NP cap R0`): marginal band, high-frequency total `>= 2`, `R2` concentration/bias control, full (P-sound) — unchanged, inside `R0`.
* **The shared verifier is not sound by itself** (tag 0 accepts every spectrum-consistent word); each branch keeps its own (P-sound).
* **Lean / manuscript / audit of this note:** nothing formalized or changed; this note is unaudited.

## 7. Finite verifier

`python3 docs/research/verify_506_long_read_soundness.py` (exact integers and `Fraction`s; no floating point, no randomness; runs in seconds) checks:

* **A** X9' witness arithmetic: `7/84 = 6/72 = 1/12`; band `71 < 72 < 84`, `5*84 < 6*71`; `b = 7`, `a = 90` (`89^2 < 7952 <= 90^2`); `T_0^- = 56059/300 > 71`; least-minimizer uniqueness `(Q0,72)` for each `Q0 = 1..6` by full enumeration of `(c,h)` with `1 <= c <= Q0`, `72 <= h <= 85`; `(Q0+1)/Q0 >= 6/5` for `Q0 <= 5` (no exact alias).
* **B** witness words: `S* = A^83 C` windows (13 `A^71` + 71 distinct one-C), primitivity, `D_s = 2` for all `s != 0`, premise-threshold failures per `Q0` (`A_Q` table `47,51,53,56,56,57`), separated `a_h = 97`, `2k + 5a_h = 511 > 2`; singleton-fibre instance structure (balance, connectivity, loop-plus-path).
* **C** X7' `Q = 2`: `R = 16`, `K_Q = 8194`, guard-absorption `12*C_Q - 56*2^14*K_Q >= 7` at `C_Q = 626502316` with minimality (fails at `C_Q - 1`), conditions (i) and (iii) `C_Q < 10^9`.
* **D** `C_{0,7}(2)`, `c_7(2)` values; failure budget `1/128 + 1/16 < 1`; per-group `256/2^14 = 1/64`; large-gap `16/(2^14 K_Q) <= 1/64`; envelope `125 * c_7(2) < 2^4148`, `125 * C_{0,7}(2) < 2^4148`.
* **E** `Q >= 3` exceedance: `K_Q(3) = 294914`, minimal sufficient `C_Q >= 22548731222 > 10^9`; monotonicity of `K_Q` in `Q`.
* **F** gap-marker: `h/c = L` at `h = 2L, c = 2`; in-band `h/2 < 2L/3 < L` for `h < 4L/3` (grid); explicit `L = 12, h = 24` words with count-2 patterns (primitivity, window counts, pattern census).
* **G** composition: `125 * c_q < 2^4148` for every scheduled branch; `(k+1) <= 16`; `2^4148 + 1 <= 2^4149`; dispatch terms; `K >= 6L/5` spot checks.

The script checks finite arithmetic and small instances; the analytical steps are the proofs above and the audited branch theorems.

## Ledger

* **Question.** For the near-full (X9') and dense-intermediate (X7') groups at `L >= 400`: for at least one audited X9' subclass prove (P-sound) for every truth under the shared `VERIFY_u` or exhibit a concrete realisable aliasing witness defeating that certificate (then the others as far as possible); give the X7' residual at fixed `Q >= 2` with explicit numerals, rechecking `C_Q < G`, and the (P-sound) half; restate the composition (unconditional set, constant, open list).
* **Result.** X9' bounded ambiguity (`Q0 = 1..6`) and separated: length stages defeated deterministically (probability 1) by the realisable witness `S* = A^83 C` at `L = 71` (Theorems 2.1, 3.1); word-level (P-sound) stays OPEN (exact generator gaps). X9' gap-marker: in-band denominator lemma proved (Lemma 4.1), off-band alias exact, `C_506` count-2 instances exhibited; selection/recovery OPEN. Partial rotation: does not fit (restated). X7' at `Q = 2`: (P-sound) proved with `C_Q(2) = 626502316 < 10^9` (Theorem 5.1); (P-complete) OPEN; `Q >= 3` exceeds `G` on the sufficient condition. Composition: unconditional on `U_aud''` with unchanged `C = 2^4149`; exact open list in Sec. 6.3. No milestone completion, no lower bound, no Lean, no manuscript change.
* **Epistemic class.** New analytical proofs (Theorems 2.1, 3.1, 5.1; Lemma 4.1) conditional on audited imports at their scopes; exact finite computations (companion script); explicitly labelled opens (word-level X9' (P-sound)s, X7' (P-complete) at `Q = 2`, `Q >= 3` envelope, selection/recovery for gap-marker, Sec. 6.3 list). Not an audit, not a Lean result.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; single-strand oriented uniform-start common-length reads; `N*` comparator knows `B` not `h`; `t, u >= 3`; Definition P with Definition V; audited branch statements at corrected scopes; `s = 4` design exponent.
* **Evidence.** Proofs in Secs. 2-6; audited notes of Sec. 1.3; `verify_506_long_read_soundness.py`.
* **Failed approaches.** Proving word-level X9' (P-sound) from the length stage alone (generator off-premise uncontrolled). Exact aliasing at `Q0 <= 5` (band ratio forbids it; the witness works without aliasing). Fitting `Q >= 3` in the dispatch envelope (sufficient constant exceeds `G`). Scheduling (P-complete)-only or soundness-only branches (voids the union bound / adds no coverage).
* **Recommended next packet.** (i) Independent audit of this note, especially Theorems 2.1/3.1 enumerations and Sec. 5.2 guard absorption. (ii) Off-premise generator analysis for one X9' subclass (bounded `Q0 = 6` at wrong length 72), or a full word-level witness. (iii) (P-complete) at X7' `Q = 2` (`J <= 2` scan firing). (iv) Gap-marker discovery analysis off-premise.
* **Branch and commit.** `research/506-s49-x9sound-20261212`, based on `origin/optimal-noisy` at `784542a`; this note and its verifier are committed on the branch (signed).
