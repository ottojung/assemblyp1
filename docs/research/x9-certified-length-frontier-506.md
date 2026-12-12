# Separated certification after the `L`-abstention repair, and the count frontier for gap markers (#506 milestone 2, `L >= 400`)

Status: **research note, independently audited** in `x9-certified-length-frontier-audit-506.md` (`59f4e60`), with repairs: `theta_c = 390910/49` and the exponents pass (`126.4` is `126.394` rounded up; the bound still holds); Lemma 2.1's displayed `h >= m(hhat - 1/2)` is false (counterexample `h = 41`, `m = 10`) and the correct bound is `h >= m(hhat - 1) + 1`, with the same consequences; the "exact remaining event" must include the rounding good event; the `c >= 3` sentence omits the `cH/8` margin (counterexample `L = 300`, `c = 100`, `k = 67`, `H = 399`). Both full (P-sound) questions left open here are settled as refuted in `x9-certified-length-frontier2-506.md`. Earlier status: **research note, new structural lemmas and exact arithmetic here, conditional on the audited imports named below; not independently audited.** Session 49, 2026-12-12, branch `research/506-s49-x9fin-20261212`, based on `origin/optimal-noisy` at `55a9e05` (newest tip pulled at start). It continues [x9-branch-repair-506.md](x9-branch-repair-506.md) (`bb35252`) and its audit [x9-branch-repair-audit-506.md](x9-branch-repair-audit-506.md) (`d273d7a`). Exactly `epsilon = 1/20` symmetric substitution; no other noise rate. No Lean; no manuscript change. Milestone 2 is **not** claimed.

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite check: [`verify_506_x9_certified_length_frontier.py`](verify_506_x9_certified_length_frontier.py) (standard library only; exact integers and `Fraction`s; no floating point in any assertion; no randomness). It checks the finite numerals and grids of this note, including a small spectrum probe; it does not check the analytical steps.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma 3.2 of the branch-repair note, with the corrected threshold of audit finding F1 | **CORRECTED here** (Sec. 1): the displayed `theta = 34010/7` is the anchor-to-clean-window threshold; the far-shift threshold is `theta_c = 390910/49`. The success-margin exponent is `242.8` and the distance-event exponent is `126.4` at the safe McDiarmid constant `c = 4`. The lemma's conclusion and Theorem 3.3's conclusion stand. |
| 2a | Separated branch with the additional rule "abstain if the certified length is `L`" | **PARTIAL** (Sec. 2): the `h = 2L` refutation is blocked (proved); any remaining wrong in-band certification has `h >= 2L+1` (proved). Full (P-sound) is **OPEN** with the exact remaining event. (P-complete) on `H_sep` and `O(nL)` are unchanged from the repair note. No counterexample is exhibited. |
| 2b | `out_gap^abst`: count frontier in the remaining wrong-emission event | **PARTIAL** (Sec. 3): the gap is sharpened from "recovery completes at `H = h/c`" to the exact per-offset multiplicity criterion `2 k L > c H`. For `c = 2`, identical occurrences at separation `H` are impossible in a primitive truth; only identical overlapping occurrences could still guarantee an emission (proved). At `h = 2L` the discovery interval admits only `c = 2`. Full (P-sound) remains **OPEN**; no witness is exhibited. |
| 3 | Composition (`U_aud'''`, final constant) | **UNCHANGED** (Sec. 4): neither branch is scheduled, so `U_aud'''` and `C = 2^4149` are as in [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1. Nothing open is called proved. |
| 4 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

Reading note: the results below are statements about the named repaired branches and their length/recovery stages. They are not impossibility proofs for other branches or selectors, and no lower bound is claimed.

## 1. The `theta` correction (audit F1) applied

Audit finding F1 of [x9-branch-repair-audit-506.md](x9-branch-repair-audit-506.md) Sec. 2.2 observes that the test statistic in Lemma 3.2 of [x9-branch-repair-506.md](x9-branch-repair-506.md) is `Hamming(R,Y)`, whose conditional mean given the anchor is `p0 L + lambda^2 d_s`, not `p0 L + lambda d_s`. The displayed

```
theta = L/20 + 30a/14 = 34010/7   (L = 16000, a = 1894)
```

is exactly the threshold satisfying `eps L + lambda theta = p0 L + 2a`, i.e. the anchor-to-clean-window threshold. At `d = theta + L/10` the worst-case good-anchor margin for the actual test is only

```
lambda^2 d - lambda a - 2a = 352/5 = 70.4,
```

so Hoeffding gives `e^{-0.62}`, not `e^{-480}`.

The corrected far-shift threshold is

```
theta_c = (2 + lambda) a / lambda^2 + L/10 = 390910/49 = 7977.76...
```

At `d = theta_c` the margin is

```
lambda^2 d - lambda a - 2a = lambda^2 L/10 = 12544/9 = 1393.8,
```

and Hoeffding gives exponent `2 * margin^2 / L = 242.8` (verifier block A). For the *distance* event `d_s <= theta_c`, the deviation is `t = 3L/4 - theta_c = 197090/49`, and McDiarmid with the safe Lipschitz constant `c = 4` over the `L` independent letters of `X` (audit F2) gives exponent `t^2/(8L) = 126.4`; the union bound is `h^2 e^{-126.4} < 1/32` since `h^2 2^{-126} < 1/32` (exact integer check). The close shift `s = L` has `d_L = 1 <= theta_c`.

Conclusion of the correction: Lemma 3.2's conclusion (`S in C_506`, the only nonzero close shift is `s = L`) and Theorem 3.3's refutation of `out_sep^abst` stand with the corrected threshold. The displayed `e^{-480}` bound in the repair note is superseded by the two exponents above.

## 2. Separated branch after the `L`-abstention repair

### 2.1 The repair and its arithmetic

Let `out_sep^{abst,L}` be `out_sep^abst` of [x9-branch-repair-506.md](x9-branch-repair-506.md) Sec. 3.1 with one added rule: if the length stage certifies `hhat = L`, return `ABSTAIN`. (Equivalently, mark `L` as a fallback value in the S2/S3 sense even when it is a genuine majority value.) The branch remains deterministic, uses only `(n,L,u)` and the reads, and remains worst-case `O(nL)`.

The length stage of [separated-length-certificate-506.md](separated-length-certificate-506.md) Secs. 2-3 computes a success frequency `z = M/m` and certifies `hhat = round(1/z)` when `hhat in [L, 6L/5)`. Conditional on the anchor-good event, the one-read success probability is `p = m_a/h`, where `m_a` is the number of starts whose clean window is close to the anchor's in the sense of the actual test. Write `m = m_a`.

**Lemma 2.1 (rounding; proved here).** Suppose `z > 0`, `hhat = round(1/z)`, and `|1/z - h/m| < 1/2` for an integer `m >= 1`. If `hhat != h`, then `m >= 2`, and

```
h >= m (hhat - 1/2).
```

In particular, if `hhat in [L, 6L/5)` and `hhat >= L+1`, then `h >= 2L+1`.

*Proof.* `m = 1` would give `|h - 1/z| < 1/2`, hence `round(1/z) = h`, contradicting `hhat != h`. For `m >= 2`, `|hhat - 1/z| <= 1/2` (nearest integer) and the hypothesis give `h/m >= hhat - 1/2`. Finally `h >= m(L+1/2) >= 2L+1`. `[]`

Consequences (verifier block B):

* `h = 2L` with `m = 2` gives `hhat = L` exactly; the repair abstains. This blocks the `L = 16000` refutation of Theorem 3.3 as a refutation of the repaired branch.
* Any wrong in-band certification under the repair has `h >= 2L+1` and `hhat >= L+1`.
* The case `h < 2L` is safe: if `m >= 2` then `h/m < L`, so `hhat < L` (fallback/abstain), and if `m = 1` then `hhat = h`.

Thus the exact remaining event for full (P-sound) of `out_sep^{abst,L}` is:

```
h >= 2L+1,   m = m_a >= 2,   hhat = round(h/m) in [L+1, 6L/5),
generator completes at hhat on the main path.
```

No truth of this form is exhibited, and no proof that the event is empty is given: **full (P-sound) is OPEN**.

### 2.2 What would refute it, and a finite obstruction

The natural construction is `S = X X'` with `|X| = hhat in (L, 6L/5)` and `X'` equal to `X` with one letter changed. It has the two close starts `s = 0` and `s = hhat` (`d_hhat <= 1`), so `m_a = 2` if no other start is close, hence `hhat = h/2` certifies. The known `L = 16000` truth of Lemma 3.2 is the special case `hhat = L`.

At `hhat > L` this construction is not certified unique by a structural reason: since `hhat >= L`, a window of length `L` meets at most one of the two positions `i` and `i+hhat`. For every start `i` with `1 <= i` and `i+L <= hhat`, the windows `W_i` and `W_{i+hhat}` are equal words, because the only changed letter lies at position `0` (or `hhat`) outside both. A repeated window at a nonzero shift makes the spectrum graph carry parallel edges (the edge-labelled Euler count exceeds one). This is not by itself a proof of a non-singleton fibre; the finite probe below finds no unique edge-labelled Euler circuit for sparse two-defect words of this form at `L = 4..12`. This is finite evidence, not a proof that no `C_506` truth of the remaining form exists (spectrum uniqueness can survive parallel edges when the graph is otherwise forced, as it does for `A^h`-like words).

## 3. Gap-marker branch: the count frontier

### 3.1 The structural gap (restated and sharpened)

For `out_gap^abst` of [x9-branch-repair-506.md](x9-branch-repair-506.md) Sec. 4, Lemma 4.2 there says: on the certification good event, a tag-0 verified non-rotation requires the selected marker to have true count `c >= 2`, certified length `H = h/c` (up to rounding) in `[L, 4L/3)`, and recovery to have completed at `H`. The audit's F5 sharpens the length bound: with `H >= L` and `c >= 2`, the premise band `h < 4L/3` would give `H = h/c < 2L/3 < L`, so in fact

```
h >= 4L/3
```

(verifier block C). At `h = 2L` and `c = 2` this is `H = L`; at `H = L` every translation is admissible in the recovery stage.

### 3.2 Discovery at `h = 2L`: only count two passes

The discovery stage of [gap-elimination-markers-506.md](gap-elimination-markers-506.md) Sec. 3 accepts an empirical mass `z` only when

```
11/(16L) <= z <= 5/(4L).
```

At `h = 2L` a pattern of true count `c` has mean `c/h = c/(2L)`. Therefore (verifier block C):

* `c = 1`: mean `1/(2L) < 11/(16L)`, rejected by the lower threshold;
* `c = 2`: mean `1/L` is in the interval, accepted on the concentration event;
* `c >= 3`: mean `3/(2L) > 5/(4L)`, rejected by the upper threshold.

So at `h = 2L` a selected survivor has `c = 2` (if any passes). This is consistent with the exact aliasing `h/c = L` recorded in [long-read-soundness-506.md](long-read-soundness-506.md) Sec. 4.2.

### 3.3 Recovery at `H`: the exact letter-multiplicity criterion

Let the selected marker have `c` occurrences in `S` and certified length `H = h/c` in `[L, 4L/3)`. In recovery at `H`, for an offset `x` and letter `a`, the translated inverse statistic has mean `k_{x,a}/h`, where `k_{x,a}` is the number of the `c` occurrences whose letter at offset `x` is `a` (the sum over translations runs over every occurrence). The per-query acceptance threshold is `1/(2L)` (source Sec. 5, with `m_rec` fresh reads and Hoeffding tolerance `1/(16L)`).

**Lemma 3.1 (multiplicity criterion; proved here).** At offset `x` with letter multiplicity `k = k_{x,a}`:

* if `2kL > cH`, then `k/h > 1/(2L)`, and the estimate exceeds the threshold on the Hoeffding good event whenever the margin is at least `1/(16L)`;
* if `2kL < cH`, then `k/h < 1/(2L)`, and the estimate stays below the threshold on the good event under the same margin condition;
* if `2kL = cH`, then `k/h = 1/(2L)` exactly (borderline; no guarantee).

*Proof.* `h = cH`, so `k/h - 1/(2L) = (2kL - cH)/(2LcH)`. The sign is that of `2kL - cH`; Hoeffding at tolerance `1/(16L)` separates from the threshold whenever `|2kL - cH| >= cH/8`. `[]`

**Corollary 3.2 (guaranteed wrong emission).** If at every offset `x` some letter has `2 k_{x,a} L > cH` with margin at least `1/(16L)`, then on the recovery good event exactly one estimate exceeds `1/(2L)` at every offset (two letters cannot both exceed, since their multiplicities sum to at most `c` and `2(cH/(2L)) = cH/L <= c`), recovery completes, and it emits a word of length `H < h`: a wrong verified emission.

**Corollary 3.3 (`c = 2`: disjoint identical occurrences are impossible; overlapping ones are not excluded; proved here).** Let the two occurrences start at `p` and `q`. If the two length-`H` extensions agree at every offset, then they are equal words on two arcs of length `H = h/2`. If the arcs are disjoint (`q - p = H mod h`), they cover the circle, and the equality forces `S` to be periodic with period `H`, contradicting primitivity. If the arcs overlap (`0 < |q-p| mod h < H`), there is a gap and no contradiction: the primitive word `AABA` at `H = 2` has equal overlapping windows at starts `0` and `3`. If the two extensions differ at some offset, then `k = 1` there and `2kL = 2L <= 2H = cH` (equality only at `H = L`), so there is no positive margin.

Thus a `c = 2` marker can meet Corollary 3.2 only when its two occurrences are identical *overlapping* `H`-windows. At `h = 2L` (where Sec. 3.2 forces `c = 2` and `H = L`) this is not excluded by the argument above. A wrong emission would need the noise to put exactly one of two borderline estimates above the threshold at every differing offset; no such event is proved, and its probability is not bounded below here.

For `c >= 3`, Corollary 3.2 is certainly met if at every offset some letter carries more than `2c/3` of the occurrences (since `H < 4L/3` and `k > 2c/3` give `2kL > cH`). The remaining gap for full (P-sound) is therefore:

```
discovery selects a count-c >= 3 marker with H = h/c in [L, 4L/3)
and, at every offset x, some letter has 2 k_{x,a} L > cH
(or a c = 2 borderline noise event, not analysed).
```

No `C_506` truth with a selected marker of this form is exhibited, and no proof that none exists is given: **full (P-sound) is OPEN**. Finite probe (not proof): no sparse two-defect `h = 2L` word over `{A,C}` with the two defects separated by `L` had a unique Euler circuit for `L = 4..12`.

## 4. Composition

Nothing changes. `out_sep^{abst,L}` has full (P-sound) open and `out_gap^abst` has full (P-sound) open, so neither is promise-certified and neither is scheduled. The composition remains that of [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1:

```
U_aud''' = {L < 400} union R4 union W_R1 union H_gamma3
           union W_band union H7^2,
C = 2^4149   (unchanged).
```

The branch constants of [x9-branch-repair-506.md](x9-branch-repair-506.md) are untouched; the verifier re-checks their composition envelopes.

## 5. Finite verifier

`python3 docs/research/verify_506_x9_certified_length_frontier.py` (exact integers and `Fraction`s; no floating point in any assertion; no randomness) checks:

* **A** The `theta` correction: `theta = 34010/7`, the identity `eps L + lambda theta = p0 L + 2a`, `theta_c = 390910/49`, the success margin `12544/9` with exponent `> 242`, the distance deviation and exponent `> 126` at `c = 4`, and `h^2 2^{-126} < 1/32`.
* **B** Rounding and band: Lemma 2.1 on a grid of `(h, m, hhat)` with exact nearest-integer arithmetic; `h = 2L` implies `hhat = L`; wrong in-band `hhat >= L+1` implies `h >= 2L+1`.
* **C** Gap markers: `h >= 4L/3` from `H = h/c >= L`, `c >= 2`, `h < 4L/3`; the discovery interval at `h = 2L` for `c = 1,2,3`; the multiplicity sign grid; the `c = 2` exclusion for differing letters (`k = 1` gives `2L <= 2H`); the `c >= 3` sufficient condition `3k > 2c`; and the finite check that two equal *disjoint* half-windows in a circular word force non-primitivity (with the overlapping `AABA` exception).
* **D** Composition: `125 c_sep < 2^4148`, `125 c_gap < 2^4148`, `k+1 <= 16`, and `C = 2^4149`.
* **E** Small spectrum probe (finite evidence only): for `L = 4..12`, sparse words of length `2L` with two equal defects separated by `L` have Euler-circuit count `> 1` (no singleton fibre found).

## Ledger

* **Question.** (1) Repair the separated branch so that it abstains at certified length `L` (or add an `O(nL)` check), and prove full (P-sound) over all `C_506` truths of every length `h >= L`, keep (P-complete) on a home class with explicit constants and `O(nL)`, or give a realisable counterexample. (2) For `out_gap^abst`, give a truth where a count-`c >= 2` marker is selected and recovery at `H = h/c` emits a wrong verified word, or prove that discovery selects a count-one marker (or abstains) with high probability. (3) Restate the composition only if it changes.
* **Result.** (1) The `L`-abstention repair blocks the known `h = 2L` refutation; every remaining wrong in-band certification has `h >= 2L+1` (Lemma 2.1). Full (P-sound) remains **OPEN** with the exact event stated; (P-complete) on `H_sep` and the constants are unchanged; the natural `h = 2hhat` construction is not certified unique in the finite probe. (2) The gap is sharpened to the exact per-offset criterion `2kL > cH`; for `c = 2`, identical occurrences at separation `H` are impossible in a primitive truth and only identical overlapping occurrences could still guarantee an emission (Corollary 3.3); at `h = 2L` discovery can only keep `c = 2`. Full (P-sound) remains **OPEN**; no end-to-end witness is exhibited. (3) Composition unchanged: `U_aud'''`, `C = 2^4149`. The `theta` correction (audit F1) is applied: `theta_c = 390910/49`, success exponent `242.8`, distance exponent `126.4` at `c = 4`; Lemma 3.2's and Theorem 3.3's conclusions stand. No milestone completion, no lower bound, no Lean, no manuscript change.
* **Epistemic class.** New analytical lemmas (2.1, 3.1, Corollaries 3.2-3.3) conditional on audited imports at their scopes; exact finite arithmetic (companion script); explicitly labelled opens (full (P-sound) for both repaired branches) and finite evidence (the spectrum probe). Not an audit, not a Lean result.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; single-strand oriented uniform-start common-length reads; `N*` comparator knows `B` not `h`; `t, u >= 3`; Definition P with Definition V; the AB inventory of [x9-branch-repair-506.md](x9-branch-repair-506.md) Sec. 1.2; the audited source statements at their corrected scopes.
* **Evidence.** Proofs and reductions in Secs. 1-4; the audited notes of Secs. 0-1; `verify_506_x9_certified_length_frontier.py`.
* **Failed approaches.** Extending the `h = 2L` refutation to the `L`-abstention repair: the certificate returns exactly `L` and the repair abstains. Using `S = X X'` with `|X| = hhat > L` as a new truth: the repeated far windows defeat the edge-labelled uniqueness probe. Treating the count-2 gap marker at `h = 2L` as a guaranteed emission: at an offset where the two occurrences differ, the recovery mean is exactly the threshold, not above it.
* **Recommended next packet.** (i) Independent audit of this note, especially the multiplicity criterion and the `theta` correction. (ii) A `C_506` truth of the form `h >= 2L+1` with an in-band wrong certificate and a main-path generator completion, or a structural proof that `C_506` plus a close start forces `h <= 2L` (then the `L`-abstention repair is (P-sound)). (iii) A gap-marker truth where the selected count-`c` marker has `2kL > cH` at some offset, or a proof that discovery at `h >= 4L/3` selects only count-one markers / abstains.
* **Branch and commit.** `research/506-s49-x9fin-20261212`, based on `origin/optimal-noisy` at `55a9e05`; this note and its verifier are committed on the branch (signed).
