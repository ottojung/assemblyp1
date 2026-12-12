# X9' fallback inventory and repaired branches (#506 milestone 2, `L >= 400`)

Status: **research note, new proofs and exact witnesses here, conditional on the audited imports named below; independently audited at `d273d7a` (`x9-branch-repair-audit-506.md`): all six items pass, no fatal error. One substantive repairable finding: Lemma 3.2's `theta` is the anchor-to-clean-window threshold, so the displayed `e^{-480}` far-shift bound does not follow; with the corrected threshold `390910/49` the exponent is `242.8` (`126.4` at the safe McDiarmid constant `c = 4`), so the conclusion stands. Seven minor findings are listed in the audit.** Session 49, 2026-12-12, branch `research/506-s49-x9repair-20261212`, based on `origin/optimal-noisy` at `208f4e8` (newest tip). The object of study is [x9-word-soundness-506.md](x9-word-soundness-506.md) (commit `d1cbde5`) and its independent audit [x9-word-soundness-audit-506.md](x9-word-soundness-audit-506.md) (commit `5f68198`), especially the audit's finding F1. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate. No Lean; no manuscript change. Milestone 2 is **not** claimed.

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite check: [`verify_506_x9_branch_repair.py`](verify_506_x9_branch_repair.py) (standard library only; exact integers and `Fraction`s; no floating point in any assertion; no randomness). It checks the finite numerals and inequalities of this note; it does not check the analytical steps.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Explicit wrap fallback inventory; re-check of Theorems 2.1, 3.1, 4.1 of the X9' note | **PROVED here** (Secs. 1-2): under one reading of the wrap, Theorems 2.1 and 3.1 hold and Theorem 4.1 fails (its "abstention" is actually an emission); under the other, Theorem 4.1 holds and the two refutation witnesses produce abstention instead. The audited note mixes the two readings. |
| 2a | Repaired separated branch `out_sep^abst` | **(P-complete) on its home class:** PROVED (Sec. 3.2), `N_sep = 2^21 L^3 u`, `c_sep = 2^21*52500`, `O(nL)`. **Full (P-sound): REFUTED for the repair** (Theorem 3.3): a realisable `S in C_506` with `h = 32000` at `L = 16000` makes the repaired branch emit a tag-0 verified wrong word with probability `> 1/8` at `u = 3`, for every finite `C_0`. Soundness on the home class only: PROVED. |
| 2b | Repaired gap-marker branch `out_gap^abst` | **(P-complete) on its home class:** PROVED (Sec. 4.2), `N_gap = 2^30 L^3 u`, `c_gap = 2^30*52500`, `O(nL)`. **Full (P-sound): OPEN** (Sec. 4.3): the `L = 400` fallback refutation is blocked by the repair, and the remaining wrong-emission event is exactly "a marker of true count `c >= 2` is selected and recovery completes at `H = h/c in [L,4L/3)`"; no witness is exhibited here. Soundness on the home class only: PROVED. |
| 3 | Composition (`U_aud'''`, final constant) | **UNCHANGED** (Sec. 5): neither repaired branch is scheduled (one refuted, one open), so `U_aud'''` and `C = 2^4149` are as in [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1. Nothing open is called proved. |
| 4 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

Reading note: the counterexample of Sec. 3 defeats the repaired separated branch, not linear time and not the separated estimator on its home class. The gap-marker verdict is an open item with an exact gap, not an impossibility claim. No lower bound is claimed anywhere.

## 1. The wrap's fallback inventory (explicit)

### 1.1 Sources and notation

The X9' branches are the Lemma-4.1 wraps of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Sec. 4.1: run the audited estimator `E`; emit `(g, (0,g,spectrum(g),()))` iff `E` completes on its **main path**; otherwise `ABSTAIN`. The source estimators are:

* separated: [separated-length-certificate-506.md](separated-length-certificate-506.md) Sec. 4, using the near-full generator of [separated-alignment-506.md](separated-alignment-506.md) Sec. 2 and the full-length generator of Sec. 1;
* gap-marker: [gap-elimination-markers-506.md](gap-elimination-markers-506.md) Secs. 2-6;
* bounded ambiguity: [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) Sec. 5, using the `#536` generator of [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md).

A source estimator returns a **word**, not a distinguished token, on most fallback paths (audit F1). The inventory below therefore marks each fallback path explicitly and gives its classification under the two readings:

* **FF (feed forward):** the fallback value is an ordinary output of the stage and is used by the next stage (this is the reading used by Theorems 2.1 and 3.1 of the X9' note);
* **AB (abstain):** the fallback path is a non-main path and the wrap returns `ABSTAIN` (this is the reading needed by Theorem 4.1 of the X9' note, and the repaired branches of Secs. 3-4).

### 1.2 Inventory

| # | Stage (source) | Fallback object | FF | AB |
|---|---|---|---|---|
| S1 | separated joint, guard `(G)` fails (Sec. 4) | run the full-length separated estimator on all reads | branch switch, used | abstain |
| S2 | separated length stage, per group (Sec. 3) | `z = 0` or `round(1/z)` outside `[L,6L/5)`: group value `L` | fed to Boyer-Moore | mark `L`; abstain if the final winner is marked |
| S3 | separated length stage, Boyer-Moore (Sec. 3) | no strict majority: whatever counter value remains | selected as `hhat` | abstain |
| S4 | separated full-length generator, work guard (Sec. 1) | `A^L` | fed forward | abstain |
| S5 | separated generators (Secs. 1-2), Boyer-Moore | counter ends at zero: arbitrary word | fed forward | abstain |
| S6 | separated second-half generator at `hhat` (Sec. 4) | S4/S5 at `hhat` | fed forward | abstain |
| G1 | gap-marker, total reserved block does not fit `n` (Sec. 6) | `A^L` | fed forward | abstain |
| G2 | gap-marker discovery, no arm passes (Sec. 2) | failure token | already abstain | abstain |
| G3 | gap-marker certification, per group (Sec. 4) | `z <= 0` or `round(1/z)` outside `[L,4L/3)`: group value `L` | fed to majority | mark `L`; abstain if the winner is marked |
| G4 | gap-marker certification, majority (Sec. 4) | no strict majority: counter value | fed forward | abstain |
| G5 | gap-marker recovery, per coordinate (Sec. 5) | not exactly one estimate `> 1/(2L)`: fallback word | fed forward | abstain |
| G6 | gap-marker, `n = 0` or very small (Sec. 6) | `A^L` | fed forward | abstain |
| B1 | bounded length stage, no threshold pair (Sec. 3) | length fallback `L` | fed to enumeration | abstain |
| B2 | bounded joint, `(m+1)g > floor(n/2)` (Sec. 5) | full-length `#536` generator at `h = L` | branch switch, used | abstain |
| B3 | bounded `#536` generator, per group (source Sec. 2) | group fallback word `A^hhat` | emitted as `A^hhat` | abstain |
| B4 | bounded generators, Boyer-Moore | counter zero: arbitrary word | fed forward | abstain |

Notes. (i) S2/S3 and G3/G4 are *value* fallbacks: the path is not syntactically distinguished in the source, so the wrap must carry a one-bit mark per group to implement AB. (ii) B3 is the F1 item: the source `#536` group fallback is the word `A^hhat`, so under FF the wrap emits it, and under AB the wrap must recognise it. (iii) The marks cost `O(1)` per group, hence no change to worst-case `O(nL)` work.

## 2. Re-check of Theorems 2.1, 3.1 and 4.1 under one inventory

**Theorem 2.1 of the X9' note (separated).** Its steps 1-2 (the truth `S* = A^478 C` is in `C_506` and off premise; the length stage returns `400` in every group) are independent of the inventory. Steps 3-4 (the `#533` generator completes and the wrap emits) use S1/S2/S3/S5/S6 under **FF**. Under **AB** the five length groups are all marked fallback `L` (since `z = 1` and `1/z = 1` is outside `[400,480)`), so the winner is marked and the wrap abstains before the generator. Re-checked verdict: **the theorem is true under FF and false under AB**; the `L = 400` witness no longer produces an emission under AB.

**Theorem 3.1 of the X9' note (gap markers).** Its discovery and recovery estimates are independent of the inventory. Certification uses G3/G4: under FF every successful group returns the fallback `L` and the majority feeds `L` into recovery; under AB the winner is marked and the wrap abstains. Re-checked verdict: **true under FF, false under AB** (the probability estimates for discovery and recovery remain valid, but there is no emission under AB).

**Theorem 4.1 of the X9' note (bounded ambiguity, `L = 400`).** Its step 2 concludes abstention from the `#536` group fallback B3 under **AB**. Under **FF** the group fallback emits `A^hhat` with `hhat in [400,480)`; on the witness `S* = A^478 C` (`h = 479`) the length-stage minimizer is `(Q0,400)` (or `(Q0,401)` under the `h >= L+1` convention), so `hhat != h`; `A^hhat` is not a rotation of `S*`, and tag 0 verifies its spectrum. Re-checked verdict: **true under AB; under FF it is a (P-sound) refutation at `L = 400`, with wrong-verified probability 1** (exactly the audit's alternative). Step 3 (guard path B2/B4) is subsumed under AB; under FF it has the same alternative.

**Dichotomy (proved here).** Under a single inventory, either FF is used and Theorems 2.1 and 3.1 hold while Theorem 4.1 fails, or AB is used and Theorem 4.1 holds while the witnesses of Theorems 2.1/3.1 produce abstention. The audited note states 2.1/3.1 under FF and 4.1 under AB, so its three verdicts are not simultaneously statements about one wrap. No verdict about the underlying estimators changes; the refutations of Secs. 2-3 remain refutations of the FF wrap, and the repaired AB wrap must be analysed separately.

## 3. Repaired separated branch

### 3.1 Definition

`out_sep^abst` is the separated Lemma-4.1 wrap with the AB inventory of Sec. 1.2 made part of its definition:

1. every fallback path S1-S6 returns `ABSTAIN`;
2. the length stage emits a value only if it comes from a non-fallback group and has a strict Boyer-Moore majority;
3. both generators must end with a strict Boyer-Moore majority (counter nonzero);
4. on success it emits `(g, (0,g,spectrum(g),()))` under tag 0.

It is deterministic, uses only `(n,L,u)` and the reads, and has worst-case `O(nL)` work (source accounting plus `O(1)` marks and the `O(|g|L)` spectrum).

### 3.2 (P-complete) on the home class, and home-class soundness

**Proposition 3.1 (proved here from audited imports).** Let `H_sep` be the source home class: `S in C_506`, `L >= 400`, `L < h < 6L/5`, `5h < 6L`, and premise `(A)` of [separated-length-certificate-506.md](separated-length-certificate-506.md). With

```
N_sep(B,L,u) = 2^21 L^3 u,   c_sep = 2^21 * 52500 = 110100480000,
C_{0,sep}^H = 2^21 * 52500,
```

for every `S in H_sep`, `B >= |S|`, `u >= 3` and `n >= N_sep(B,L,u)`: `out_sep^abst` returns a tag-0 verified rotation of `S` with probability `>= 1 - 2^-u`, and `N_sep <= c_sep N*(B,L,2^-u)`. Moreover, for `S in H_sep` and `n >= C_{0,sep}^H N*(B,L,2^-u)`, its wrong-verified probability is `<= 2^-u`.

*Proof.* On the source good event (probability `>= 1 - 2^-u` after the `delta/2` split) the length certificate returns `h` and the `#533` generator returns a rotation of `S`; no fallback path is taken, so the AB marks do not change the output. This is Lemma 4.1 of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) with the inventory made explicit. The constant is the generous domination recorded in Sec. 4.3 there: `(m+1)g` with `m = 2^18 L^3` is below `2^21 L^3 u`, and `X5(2)` gives `N_sep/N* <= 2^21/c_B = 2^21*52500` since `B >= h > L`. Work is the source `O(nL)`. `[]`

The second sentence is soundness only on `H_sep`; it is not Definition P's (P-sound), which quantifies over all truths.

### 3.3 Full (P-sound) is refuted for the repair

**Lemma 3.2 (existence; proved here by a union bound).** Let `L = 16000`, `b = 14`, `a = 1894`, `theta = L/20 + 30a/14 = 34010/7`, and `h = 2L = 32000`. Let `X` be a uniform word of length `L` over the four-letter alphabet and let `X'` be `X` with its first letter changed to a different fixed letter, `S = X X'`. Then with probability at least `1/32` over `X`, `S` is primitive, `S in C_506`, and for every start `a0`:

* exactly one shift `s != 0` has length-`L` window Hamming distance `<= theta`, namely `s = L` (equivalently `s = -L` mod `h`);
* every other shift has `d_s >= theta + L/10`, hence success probability at most `e^{-480}`.

*Proof.* (i) *Primitivity.* A circular period `p` has probability `4^{-(h-gcd(p,h))} <= 4^{-(h-p)}`; summing over `p <= h/2` gives at most `h 4^{-h/2}`.

(ii) *`C_506`.* The windows are `W_i = X[i:]X'[:i]` and `W_{i+L} = X'[i:]X[:i]` (indices on the `2L` circle). Their length-`(L-1)` prefixes agree in the first `L-i` letters and differ at the changed position except for the single index `i = t+1` (where `t = 0` is the changed position); the suffixes behave symmetrically with the single exception `i = t`. Every other pair of windows collides with probability `4^{-(L-1)}`, so the union bound over `h^2` pairs gives `h^2 4^{-(L-1)}`. The resulting spectrum graph has all vertices of outdegree and indegree one except one vertex of outdegree two and one of indegree two; the BEST theorem then gives exactly two Euler circuits, and they spell the same circular word unless a second independent collision occurs, which is charged to the same `h^2 4^{-(L-1)}` bound. Hence the fibre up to rotation is a singleton with probability `1 - h^2 4^{-(L-1)}`.

(iii) *Close starts.* For `0 < s < h`, `d_s = Hamming(W_{a0}, W_{a0+s})` is a function of the `h` iid letters, and changing one letter changes `d_s` by at most `2` (each position occurs in at most two of the `L` aligned pairs). Also `E d_s = 3L/4` exactly, since every aligned pair consists of two distinct positions. McDiarmid's inequality at `t = 3L/4 - (theta + L/10)` gives

```
Pr[d_s <= theta + L/10] <= exp(-t^2/(2h)) <= e^{-480}  at L = 16000,
```

uniformly in `s != 0` (the verifier checks `t > 0` and `t^2/(2h) > 200`). For `s = L`, the split identity gives `Hamming(W_i, W_{i+L}) = Hamming(X,X') = 1 <= theta`. The union over the `h` starts and the `h` shifts gives `h^2 e^{-480}`, so the stated properties hold with probability at least `1/32`. `[]`

**Theorem 3.3 (the repaired separated branch is not (P-sound); proved here from Lemma 3.2).** Let `L = 16000`, `u = 3`, and let `S = X X'` be a word supplied by Lemma 3.2 (`h = 32000`, `B >= h`). There is a finite explicit `n_min` (the length-stage guard `(m+1)g <= floor(n/2)` with `m = 2^18 L^3`, `g = 5`, plus the full-length generator work guard `m_gen g_h L <= n` with `m_gen = 32 b`, `g_h = 1`, plus `L`) such that for every finite `C_0` and every `n >= max(C_0 N*(B,L,2^-3), n_min)`, `out_sep^abst` returns a tag-0 verified word that is not a rotation of `S` with probability at least `1/8`.

*Proof.* Fix `S` from Lemma 3.2 and condition on it.

1. *Length stage.* For every group anchor, the success probability of one fresh read is `p = 2/h = 1/L` up to `h^2 e^{-480} < 2^{-100}` (the close shift contributes `1 - o(1)`, every other start at most `e^{-480}`). The group estimate `z` over `m = 2^18 L^3` reads has `Var(z) <= p/m`, so Chebyshev at `e = p/(4h)` gives `|z - p| <= p/(4h)` with failure at most `16 h^2/(m p) = 64 L^3/m = 1/4096`. Hence `1/z` is within `1/8` of `1/p = h/2 = L`, and the group outputs exactly `L`, which lies in the band `[16000,19200)`.
2. *Majority.* All five groups output `L` with probability at least `1 - 5/4096 > 0.99`.
3. *Generator.* At `hhat = L`, the full-length generator of [separated-alignment-506.md](separated-alignment-506.md) Sec. 1 runs at confidence `u+2 = 5` with `b = 14`, `m_gen = 32 b`, `g_h = ceil(5/b) = 1`, and work guard `m_gen g_h L <= n`; Boyer-Moore ends with counter one and returns the group word. No fallback path is taken. It emits `g` with `|g| = L`.
4. *Wrongness and verification.* `h = 32000 != 16000`, so no rotation of `S` has length `|g|`; `g` is not a rotation of `S`. The shared core accepts `(g,spectrum(g))` under tag 0, and the envelope `|g| = L <= n + L + 1` holds for the stated `n`. The wrong-verified probability is therefore at least `1 - 5/4096`, which is `> 1/8 = 2^-3`. `[]`

**What this shows.** The repair "fallback becomes abstain" removes the `L = 400` refutations but does not give (P-sound) for the separated branch: the length certificate only estimates the close-start count divided by `h`, and at a truth of length `2L` with two close starts it certifies `L`, an in-band wrong length, and the full-length generator then completes with a verified wrong word. It defeats this repaired branch (and any repair that still trusts the length certificate); it does not defeat linear time, and it says nothing about the home class `H_sep`, where Proposition 3.1 stands. A further repair could abstain whenever `hhat = L`; then the certificate is either wrong at some `hhat > L` (the same mechanism with a different in-band value is not constructed here) or the remaining gap is the off-premise generator gap of Sec. 4.3 of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md), for which no candidate-only separation is proved.

## 4. Repaired gap-marker branch

### 4.1 Definition

`out_gap^abst` is the gap-marker Lemma-4.1 wrap with the AB inventory G1-G6: every fallback path abstains, a per-group mark distinguishes the fallback `L`, the certification majority and all Boyer-Moore amplifications must be strict, and recovery must succeed at every coordinate. It is deterministic, uses only `(n,L,u)` and the reads, and is worst-case `O(nL)`.

### 4.2 (P-complete) on the home class, and home-class soundness

**Proposition 4.1 (proved here from audited imports).** Let `H_gap` be the source home class: `S in C_506`, `L >= 400`, `L < h < 6L/5`, `3h < 4L`, and a labelled pattern on `r <= 3` offsets occurs exactly once. With

```
N_gap(B,L,u) = 2^30 L^3 u,   c_gap = 2^30 * 52500 = 56371445760000,
C_{0,gap}^H = 2^30 * 52500,
```

for every `S in H_gap`, `B >= |S|`, `u >= 3` and `n >= N_gap(B,L,u)`: `out_gap^abst` returns a tag-0 verified rotation of `S` with probability `>= 1 - 2^-u`, `N_gap <= c_gap N*(B,L,2^-u)`, and for `n >= C_{0,gap}^H N*(B,L,2^-u)` its wrong-verified probability is `<= 2^-u`.

*Proof.* Same transfer as Proposition 3.1: on the source good event no fallback is taken (discovery finds the unique marker, certification returns `h`, recovery succeeds), so the AB marks do not change the output. `N_gap = 2^30 L^3 u` is the generous domination recorded in Sec. 4.4 of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md), and `X5(2)` gives the `c_gap` comparison on `R1`. `[]`

Again the soundness sentence is only on `H_gap`.

### 4.3 Full (P-sound): exact remaining gap, open

**Lemma 4.2 (structural; proved here).** On the source certification good event, if the selected marker has true count `c = 1`, then `out_gap^abst` returns a rotation of `S`. If it returns a tag-0 verified word that is not a rotation of `S`, then the selected marker had true count `c >= 2`, the certified length satisfied `H = h/c` (up to the rounding event) with `H >= L`, hence `h >= 2L`, and recovery completed at `H`.

*Proof.* For `c = 1`, the certification mean is `1/h`, reciprocal rounding returns `h` (source Sec. 4), and recovery at `H = h` returns a rotation (source Sec. 5). For `c >= 2`, the mean is `c/h` and the rounded value is `H = h/c`; the accepted band is `[L,4L/3)`, so `H >= L` gives `h = cH >= 2L`. If recovery did not complete, the AB inventory abstains. `[]`

The `L = 400` refutation of Theorem 3.1 used the *fallback* `L` of certification under FF; under AB that path abstains, so the repair blocks it. The remaining wrong-emission event of Lemma 4.2 needs a truth where discovery selects a count-`c >= 2` marker (there is no count-one marker, or the selection rule misses it) and recovery completes at `H = h/c`. No such truth is exhibited in this note or in the audited notes: the aliasing arithmetic `h/c = L` at `h = 2L`, `c = 2` is exact ([long-read-soundness-506.md](long-read-soundness-506.md) Sec. 4.2) and count-2 patterns on explicit `C_506` words exist at `L = 12` (Sec. 4.3 there), but selection and recovery are not proved. **Full (P-sound) for `out_gap^abst`: OPEN.** This is not an impossibility claim and no lower bound is implied.

## 5. Composition

Nothing changes. `out_sep^abst` is not promise-certified (full (P-sound) is refuted by Theorem 3.3), and `out_gap^abst` is not promise-certified (full (P-sound) is open, Sec. 4.3). Therefore neither branch is scheduled, and the composition remains that of [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1:

```
U_aud''' = {L < 400} union R4 union W_R1 union H_gamma3
           union W_band union H7^2,
C = 2^4149   (unchanged).
```

The repaired branches add no truths to the unconditional set and change no constant. Scheduling either one would void the union bound, since Definition P requires both halves.

## 6. Finite verifier

`python3 docs/research/verify_506_x9_branch_repair.py` (exact integers and `Fraction`s; no floating point in any assertion; no randomness) checks:

* **A** `L = 400` numerals: the separated threshold `1556/3 > 400`; the gap witness `h = 534`, `3h > 4L`; the bounded near-full tolerance grid `2a_h > h` for `Q0 = 1..6`, `h = 400..479`.
* **B** Repaired-branch constants: `N_sep`, `c_sep`, `N_gap`, `c_gap`; the `X5(2)` comparisons; `125 c_sep < 2^4148` and `125 c_gap < 2^4148`; `k+1 <= 16`.
* **C** Counterexample numerals at `L = 16000`: `b = 14`, `a = 1894`, `theta = 34010/7`, `theta < 3L/4`, `h = 32000`, `h/2 = L in [L,6L/5)`, `g_h = 1`, the Chebyshev failure `64 L^3/m = 1/4096`, the `C_506` and primitivity union bounds, and the final lower bound `1 - 5/4096 > 1/8`.
* **D** Gap-marker structure: `h/c = L` at `h = 2L, c = 2`; for `c >= 2`, `H = h/c >= L` implies `h >= 2L`; the in-band rejection `(4L/3)/2 < L` on a grid.
* **E** Composition: `125 c_q < 2^4148` for the two repaired constants and the unchanged `k = 5`.

## Ledger

* **Question.** (1) State the X9' wrap's fallback inventory explicitly and re-check Theorems 2.1, 3.1, 4.1 of the X9' note under it. (2) Give repaired separated and gap-marker branches that never emit from a fallback length, with (P-sound) proved at `L >= 400` (or a concrete realisable counterexample for the repaired branch) and (P-complete) on the home class with explicit constants and `O(nL)` work. (3) Restate the composition only if it changes.
* **Result.** (1) Inventory of sixteen fallback paths (S1-S6, G1-G6, B1-B4 in the table of Sec. 1.2). Re-check: Theorems 2.1 and 3.1 of the X9' note hold under the feed-forward reading (FF) and fail under abstention (AB); Theorem 4.1 holds under AB and under FF becomes a `(P-sound)` refutation at `L = 400` (dichotomy, Sec. 2). (2a) `out_sep^abst`: (P-complete) on `H_sep` with `N_sep = 2^21 L^3 u`, `c_sep = 2^21*52500`, home-class soundness, `O(nL)`; full (P-sound) **refuted** by Theorem 3.3: a `C_506` truth at `L = 16000`, `h = 32000` makes it emit a tag-0 verified wrong word with probability `> 1/8` at `u = 3` for every `C_0` (existence of the truth is Lemma 3.2, a union bound). (2b) `out_gap^abst`: (P-complete) on `H_gap` with `N_gap = 2^30 L^3 u`, `c_gap = 2^30*52500`, home-class soundness, `O(nL)`; full (P-sound) **OPEN** with the exact gap of Lemma 4.2 (a selected marker of count `c >= 2` plus recovery at `H = h/c`); no witness exhibited. (3) Composition unchanged: `U_aud'''` and `C = 2^4149`; neither branch scheduled. No milestone completion, no lower bound, no Lean, no manuscript change.
* **Epistemic class.** New analytical proofs (inventory and dichotomy in Sec. 2, Propositions 3.1 and 4.1, Lemma 3.2, Theorem 3.3, Lemma 4.2) conditional on audited imports at their scopes; exact finite computations (companion script); explicitly labelled opens (full (P-sound) for `out_gap^abst`, the generator gap after an `m_a = 1` check, `Q >= 3`, the composition residuals). The counterexample targets the repaired separated branch, not linear time. Not an audit, not a Lean result.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; single-strand oriented uniform-start common-length reads; `N*` comparator knows `B` not `h`; `t, u >= 3`; Definition P with Definition V; audited branch statements at corrected scopes; the AB inventory of Sec. 1.2 for the repaired branches.
* **Evidence.** Proofs in Secs. 1-5; the audited notes of Sec. 1.1; `verify_506_x9_branch_repair.py`.
* **Failed approaches.** Treating the audited note's three verdicts as statements about one wrap (they use different inventories). Proving full (P-sound) for the separated repair: the length certificate only certifies `m_a/h`, and the `h = 2L` counterexample passes it. Proving full (P-sound) for the gap-marker repair: selection of a count-`c >= 2` marker is not witnessed and not excluded. Scheduling either repaired branch.
* **Recommended next packet.** (i) Independent audit of this note, especially Lemma 3.2's union bounds and Theorem 3.3's concentration step. (ii) The `m_a = 1` check plus a candidate-only gap lemma for the `#533` generator (then separated would be promise-certified at long reads). (iii) A gap-marker truth with a selected count-`c >= 2` marker and completed recovery, or a proof that discovery always selects a count-one marker off premise. (iv) Adopt one inventory in the X9' note and re-issue its theorems under it.
* **Branch and commit.** `research/506-s49-x9repair-20261212`, based on `origin/optimal-noisy` at `208f4e8`; this note and its verifier are committed on the branch (signed).
