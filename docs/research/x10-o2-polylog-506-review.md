# Independent audit of the O2 polylog note (`x10-o2-polylog-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-21, branch
`research/506-s50-o2polylogaudit-20261221`, based on
`origin/research/506-s50-o2polylog-20261221` at `0adb5d50` with
`origin/optimal-noisy` (`51f45589`) merged in (already an ancestor). The
auditor wrote neither the audited note nor its verifier. The audited objects
are [x10-o2-polylog-506.md](x10-o2-polylog-506.md) and
[verify_506_x10_o2_polylog.py](verify_506_x10_o2_polylog.py). Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(P-complete)` and `(P-sound)` on
`R2_open`, `(PSOUND)`, `X8'`, `O2` and milestone 2 remain open; no leaf is
upgraded.**

Notes read first on `origin/optimal-noisy` (accepted state):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock); the `O2` and `E13` entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with all their `AUDIT-STATUS` paragraphs;
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) with
[x10-o2-threshold-506-review.md](x10-o2-threshold-506-review.md)
(`R-O2T-1..9`); [x10-o2-qs-506.md](x10-o2-qs-506.md) with
[x10-o2-qs-506-review.md](x10-o2-qs-506-review.md) (`R-O2Q-1..10`);
[x10-o2-mid-506.md](x10-o2-mid-506.md) with
[x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) (`R-O2M-1..7`);
[x10-o2-agg-506.md](x10-o2-agg-506.md) with
[x10-o2-agg-506-review.md](x10-o2-agg-506-review.md) (`R-O2A-1..8`);
[x10-o2-sup-506.md](x10-o2-sup-506.md) with
[x10-o2-sup-506-review.md](x10-o2-sup-506-review.md) (`R-O2S-1..4`);
[x10-o2-win-506.md](x10-o2-win-506.md) with
[x10-o2-win-506-review.md](x10-o2-win-506-review.md) (`R-O2W-1..8`);
[r2-pos-506.md](r2-pos-506.md) with
[r2-pos-506-review.md](r2-pos-506-review.md) (`R-O2P-1..9`);
[r2-open-506.md](r2-open-506.md) with
[r2-open-audit-506.md](r2-open-audit-506.md) (`R1-R4`); and
[r2-sup3-506.md](r2-sup3-506.md), [r2-sup5-506.md](r2-sup5-506.md),
[composition3-promise-506.md](composition3-promise-506.md) for `R2_small`,
`R2_open`, `N*` and `(DET)`/`(MAR)`. Where a note and its audit disagree, the
audited (repaired) statement is used.

**The packet's repair prefix `R-O2P-n` is already in use** by the
`r2-pos-506.md` audit (`R-O2P-1..9`, quoted in the `E13` entry and in
[x10-o2-threshold-506.md](x10-o2-threshold-506.md)). To keep the two
unambiguous this audit uses **`R-O2PL-n`**.

Companion checker written for this audit:
[verify_506_x10_o2_polylog_audit.py](verify_506_x10_o2_polylog_audit.py)
(standard library only; exact `int`/`Fraction`; no floating point in any
decision; no randomness; every block fatal; no code shared with the audited
verifier, which is executed only as a black box; `649` independent exact
checks in about `0.04` s at `12.7` MB peak).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2PL-1..5 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The main claim: "closed up to constants" is exactly what the proof gives; the block length, the cost `O(h^alpha (log h)^{1-alpha})`, the success `1 - 9e^{-8} - o(1)`, the query count and the answer size | **PASS with repairs.** The block length is exactly the lower-bound witness; the cost exponent arithmetic and the answer-size and query-count statements are correct. The success constant `9e^{-8}` is correct but the displayed proof reaches only `9e^{-7}`; two displays of Theorem 2.4 are false as written (the conclusion survives). | R-O2PL-2, R-O2PL-3, R-O2PL-4 |
| 2 | The matching lower-bound side: the imported audited statement at its scope; is the polylog closed or only up to constants on one side | **PASS.** The lower bound is Lemma 2.1 of [x10-o2-threshold-506.md](x10-o2-threshold-506.md) in its `R-O2T-1` form, at the `SQ`/uniform-truth scope of `R-O2M-4`; the polylog factor is closed on both sides up to constants, not on one side only. | -- |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with your own code | **PASS.** `verify_506_x10_o2_polylog.py` reruns `OK: 105 exact checks passed` in about `0.17` s; the audit checker recomputes the constants, the sharp maximum on a wider range with exact brackets for both irrational powers, `BLK-SHARP` at different instances, and the exact binomial tails, with independent code. | -- |
| 4 | Imports at their audited scope, in repaired form; no claim removed earlier reintroduced | **PASS with observations.** Every import is at its repaired scope (`R-O2M-1/4`, `R-O2Q-6`, `R-O2T-1..6`, `R-O2Q-1..4`, `R1-R4`); no withdrawn claim is used. The header lists `R-O2P-1..9` as in force without using an `r2-pos` statement, which is harmless. | -- |
| 5 | Failed approaches recorded, not used | **PASS.** The note lists the eleven recorded approaches plus the fixed-truth and adaptive union-bound routes; none is constructed or used as a positive result. | -- |
| 6 | Scope: `O2` OPEN, `E13` OPEN, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS.** Both entries stay `OPEN`, no branch is constructed, only `19/20` and `1/60` appear as channel constants, and the packet touches documentation only (no Lean file). | -- |
| 7 | The verifier: counts pinned, every block fatal, exact parsing (not substring), non-vacuous; at least ten further mutations including statement-level ones | **PASS with observations.** The count `105` is asserted, every block is fatal and the blocks are real computations; there is no parsing at all, so statement-level mutations of the note survive by construction. Of `16` further mutations, `10` were killed and `6` survived as slack weakenings. One `h < K` certificate is mislabelled. | R-O2PL-5 |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded; add the `AUDIT-STATUS` | **PASS.** The delivered paragraph is `UNAUDITED`, upgrades no label and its statements match the note at its repaired scope. The `AUDIT-STATUS` quote of Section 0 is added. | -- |

No item FAILs. The repairs are applied in
[x10-o2-polylog-506.md](x10-o2-polylog-506.md) and in the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) with dated notes.

## 1. The main claim (item 1)

**Block length.** The note uses `p = floor(s) - r`, `r = floor(log_4 s)`,
`s = log_4 h`. This is exactly the witness (`2.2`) of the proof of the
audited sharp-maximum Lemma 2.1, so the algorithm and the lower bound are
evaluated at the same `p`. I re-derived Lemma 2.2 (`p` in range) from
scratch: `h in R2` gives `h >= 6L/5 >= 480`, `s > 4`; `r <= log_4 s` gives
`p >= s - 1 - log_4 s >= 0` because `4^{s-1} >= s` for `s >= 2`; and
`p <= floor(s) <= s <= d` is Lemma 2.2 of the threshold note (`R-O2T-2`).
My Block A checks `4^{s-1} >= s` for `s = 2..300` (and the function is
increasing for `s >= 2`), and Block B checks `0 <= p <= s` for
`s = 2..40`.

**Cost `O(h^alpha (log h)^{1-alpha})`.** Recount: the answer size is
`E|A_i| <= h4^{-p} + p^2 2^{-p} + (19/20)^p`. With `h4^{-p} <= 4s`
(`4^{s-p} <= 4s`, Lemma 2.3) and `p^2 2^{-p} + (19/20)^p <= 2` the answer
size is at most `4s + 2`; my Block A checks the polynomial over
`p = 0..300` exactly (maximum `15859/8000` at `p = 3`). Then
`p + 4s + 2 <= 6s` for `s >= 2` (`p <= s`), `t <= 9(20/19) h^alpha
s^{-alpha}`, so the cost is at most `54(20/19) h^alpha s^{1-alpha}`
(`54*(20/19) = 56.84... <= 57`). And
`h^alpha s^{1-alpha} = (ln 4)^{1-alpha} h^alpha (log h)^{1-alpha}` with
`(ln 4)^{1-alpha} < 1`, so `O(h^alpha (log h)^{1-alpha})` is exactly what
the proof gives. My Block C checks all of this at `(s,L) = (16,10^6)`,
`(64,10^{12})`, `(256,10^{14})` (not the audited instances): `h in R2`,
`r`/`p`/`t` pins, `mu >= 8`, `tp <= d`, the two-block union bound, the
answer size and `cost <= 57 h^alpha s^{1-alpha} <= L`.

**`9e^{-8}`.** Re-derived: with `mu = t(19/20)^p >= 8` and
`q = (19/20)^p`, the exact source-vote tail is
`(1-q)^{t-1}(1-q+tq) <= e^{-mu+q}(1+mu)`. Since `mu < 8 + q` and
`q = mu/t -> 0`, this is `9e^{-8}(1+o(1))`, and
`e^{-8}(1+8) = 9e^{-8}` is the right constant in the limit. It is not
`9e^{-7}`: the audited note's own display `e^{-(mu-1)}(1+mu) <= 9e^{-7}`
is all that the delivered chain shows (R-O2PL-2). Both are `> 0.99` after
subtraction: `9e^{-8} < 1/100` (exact: `900*100^8 < 271^8`, using
`e > 2.71`), and `9e^{-7} = 0.0083`. My Block D checks the exact tail
against `9/2.72^8` at `p = 2..20` and `p = 61`, that `9/2.71^7 > 9/2.72^8`,
and that `(1+mu)e^{-mu} <= 9e^{-8}` for `mu = 8..29`.

**The false two-vote term.** With `t^2 <= 64(20/19)^{2p+2}` (false at
`p = 1, 3, 5, 8, 11`; my Block E checks `p = 1`: `81*19^4 > 64*20^4`) the
conclusion still holds: the correct general bound is
`t^2 <= 81(20/19)^{2p}` and then the first display is
`648 h^{2alpha-1} s^{2-2alpha} -> 0` (as `2alpha < 1`). The second display
drops a factor `(20/19)^2`; the term is
`32(20/19)^2 p^2 (100/361)^p -> 0`. This is R-O2PL-3 and R-O2PL-4.

**Query count and answer size.** `t <= 9(20/19)h^alpha s^{-alpha}` while the
audited algorithm has `t >= 8(20/19)^s = 8h^alpha` (Remark 2.5), so the
query count drops by a factor `(9/8) s^{-alpha}`, i.e. by `(log h)^{-alpha}`
up to the fixed `(ln 4)^{alpha}`. At the grid `s = 4^j`, where
`s^alpha = (20/19)^j` is rational, my Block C checks this exactly. The
answer size `4s + 2` is `O(log h)`.

**Is "closed up to constants" exactly what is proved?** Yes for the
`Theta` statement, and no more: the note says the exact constants
(Remark 3.3) and the minimax/worst-case threshold (Remark 3.4) are open,
and its positive side is average-case over the uniform ensemble. The one
place where the proof did not give the stated statement was the lower side
of the `Theta` (R-O2PL-1).

**R-O2PL-1, the lower-bound witness.** In Theorem 3.2's proof,
`h = floor((L/(57 s_L^{1-alpha}))^{1/alpha})` is huge, not `h <= L`: at
`L = 10^30` (with `49 < s_L < 50` and `alpha < 1/27`),
`(L/s_L)^{1-alpha} > 57`, so `h > L` (exact integers:
`10^{780} > 57^{27} 50^{26}`). Hence `s = log_4 h <= s_L, since h <= L` is
false (in fact `s ~ s_L/alpha`), and the cost bound
`57 h^alpha s^{1-alpha} <= L` does not follow. The theorem statement is
true and is repaired: `u = floor((1/alpha)(s_L - log_4 57
- (1-alpha) log_4 s_L - 3))`, `h = 4^u`, gives
`57 h^alpha u^{1-alpha} <= (L/57)(1/alpha)^{1-alpha}/64 * 57 < L`
(as `(1/alpha)^{1-alpha} < 28`), `h in R2` for large `L`, and
`h >= c_1 (L/s_L^{1-alpha})^{1/alpha}` with
`c_1 = 4^{-3/alpha-1} 57^{-1/alpha}`. My Block E certifies
`L = 10^30`, `u = 1100` exactly. The same proof also uses
`t p <= t(p+4s+2) <= L` for `t p <= d = L-2`; the missing step is
`t p <= t(p+4s+2) - (4s+2) <= L - 2`.

## 2. The matching lower-bound side (item 2)

**The imported statement at its scope.** The lower bound is `(5.3)` of
[x10-o2-mid-506.md](x10-o2-mid-506.md) Theorem 5.3, in the subset-query
model of Definition 5.1 (`R-O2M-4`: query-only access, oblivious query
positions, cost `|P|` plus answer size), for a uniformly random circular
truth `g` of length `h`. Its maximum is Lemma 2.1 of the threshold note with
`R-O2T-1`: for `h >= 16` and `d >= floor(log_4 h)`,
`(1/8) h^{-alpha} s^{alpha-1} <= max f_h <= 2 h^{-alpha} s^{alpha-1}`. The
side condition `d >= floor(log_4 h)` is exactly Lemma 2.2 of the threshold
note (`R-O2T-2`), and the polylog note uses it that way. The impossibility
Theorem 3.1 there is used with `R-O2T-2`. All three are at their recorded
repaired scope.

**Is the polylog closed on both sides?** Yes, up to constants. The lower
bound forces `C >= (1/4) h^alpha s^{1-alpha}(1-o(1))` for success `1/2`
(using the upper constant `2`), and `BLK-SHARP` achieves
`57 h^alpha s^{1-alpha}`. Both sides carry the same power `s^{1-alpha}`, so
`h*(L) = Theta((L/s_L^{1-alpha})^{1/alpha})`, i.e. the `log L` exponent is
`(1-alpha)/alpha = 1/alpha - 1`, which lies in `(26, 27)` by
`1/28 < alpha < 1/27` (my Block A). It is a `Theta` with explicit but far
apart constants (the note's window `285` from the sufficient form `(1/5)`;
the impossibility constant `(1/4)` of the upper bound alone gives about
`228`, up to the `1/h` term): the polylog **power** is closed, the constant
is not. The note says exactly this.

I re-checked both constants of Lemma 2.1 independently at `h = 4^s`,
`s = 2..40`: the maximum over `p` of `f_h` is bracketed with exact rational
powers by `(8 max)^{27} s^{26} > (19/20)^{27s}` (lower, using
`alpha < 1/27`) and `max^{28} s^{27} < (2(19/20)^s)^{28}` (upper, using
`alpha > 1/28`), and the witness `p = floor(s) - r` reaches
`1/(5*4^alpha) = 19/100` of the scale. All hold.

## 3. Exact computations (item 3)

* `python3 docs/research/verify_506_x10_o2_polylog.py` reruns
  `OK: 105 exact checks passed` in about `0.17` s (standard library, exact
  `int`/`Fraction`, no randomness, fatal blocks, count asserted).
* `python3 docs/research/verify_506_x10_o2_polylog_audit.py` runs
  `OK: 649 exact audit checks passed` in about `0.04` s at `12.7` MB peak.
  It recomputes, with separate code:
  * the exact constants `1/28 < alpha < 1/27`,
    `4^{1/60} < V < 4^{1/25}`, `5*(20/19) < 8`, `54*(20/19) < 57`,
    `p^2/2^p + (19/20)^p <= 2`, `4^{s-1} >= s`, and `e` in `(2.71, 2.72)`;
  * the sharp maximum at `h = 4^s` for `s = 2..40` (the audited note checks
    only `s = 4^j`) with exact brackets for both irrational powers, and the
    exact certificate that `f_h` decreases for `p >= s + 10`;
  * `BLK-SHARP` at `(16,10^6)`, `(64,10^{12})`, `(256,10^{14})` with
    `h < K` through `V > 4^{1/60}` and `s < floor(log_4 L) + L/120`;
  * the exact binomial tails and the `e` consequences of Block D;
  * the counterexample `p = 1` to the `t^2` display, the `h > L`
    counterexample to the delivered witness, and the corrected witness
    `L = 10^30`, `u = 1100`.

## 4. Imports (item 4)

Every import is used at its repaired scope:

* `C_506`, `R2`, `K`, `N*`, Definitions V/P: composition3 Section 1 and
  3.2, audited;
* `R2_open = R2 \ (W_band u H_gamma3)`: [r2-open-506.md](r2-open-506.md)
  Section 1.2, `R1-R4`;
* `R2_small = R2_tri^m` (components of `G_tau` of size at most 3 and
  diameter at most 2, `tau = 8L/25 - 1`, arbitrary `m_w >= 1`):
  [r2-sup3-506.md](r2-sup3-506.md) Section 1.1,
  [r2-sup5-506.md](r2-sup5-506.md) Section 1.2, audited with repairs;
* `Q_s`: `R-O2M-1`; `SQ` (query-only access): `R-O2M-4`;
* `(5.3)` and its `+1/h`: Theorem 5.3, `R-O2M-4`, `R-O2Q-6` (used as
  audited, not improved);
* Lemma 2.1 with `R-O2T-1`, Lemma 2.2 with `R-O2T-2`, Theorem 3.1 with
  `R-O2T-2`, the agreement and answer-size bounds `R-O2T-4..6`, the
  Chernoff bound `R-O2T-3`;
* `Q_s` unbounded on `R2_small`: Section 3 of [x10-o2-qs-506.md](x10-o2-qs-506.md),
  after `R-O2Q-1..4`; the planted witness caveat `R-O2Q-8`.

**No removed claim is reintroduced.** The withdrawn fixed-truth Theorem 4.1
of [x10-o2-qs-506.md](x10-o2-qs-506.md) is explicitly not used
(`R-O2Q-6`); the note does not use the `h^{-alpha}/log h` maximum
(`R-O2Q-7`), the `h/4^s` floor (`R-O2M-1`), the unqualified `c_z <= 3`
(`R-O2A-8`), the withdrawn primitivity exponent or the `(L-1)`-profile
implication (`R-O2Q-3`, `R-O2Q-5`). The header lists `R-O2P-1..9` as in
force; no `r2-pos` statement is used in a proof, which is harmless (the same
observation the threshold audit made).

## 5. Failed approaches (item 5)

Checked one by one: the fixed-point contraction, the constant-cap mass
interface, the two non-search interfaces, the sub-read branches, the score
self-check, the marginal-Eulerian interface, the Eulerian support step, the
A-family exact-window search (inconclusive, not refuted, `R-O2A-5`), the
exact-lookup middle interface, the distance-query exact normalizer, the
capped range-DFS trie, the fixed-truth averaging route (`R-O2Q-6`) and the
adaptive union-bound route. None is retried or used as a positive result.
The note records no new failed approach of its own; that is accurate for
this packet.

## 6. Scope (item 6)

* `O2` and `E13` stay **OPEN** in the note and in the gap map; no leaf is
  upgraded; milestone 2 is not claimed complete. `(SUP')` on `R2_open`,
  `(P-complete)`, `(P-sound)`, `(PSOUND)` and `X8'` are untouched.
* Exactly `epsilon = 1/20`: the only channel constants in the note are
  `19/20` and `1/60`.
* No new axiom, `sorry` or `admit`: the target commit touches three
  documentation files only (`x10-o2-polylog-506.md`,
  `verify_506_x10_o2_polylog.py`, `m2-gap-map-506.md`); no Lean file.
* The goal is not changed and no other noise rate is considered; the note is
  explicit that its positive side is average-case on the uniform ensemble in
  the query-only model.

## 7. The verifier (item 7)

Rerun: `105` exact checks, about `0.17` s, standard library only, exact
`int`/`Fraction`, no floating point in any decision, no randomness, every
block fatal.

* **Count pinned?** Yes: `PINNED = 105` and the final assertion compares it
  with the executed count (this is stronger than the threshold verifier,
  whose count was display-only).
* **Every failure fatal?** Yes: the blocks are plain assertions, with
  `try/except` only inside the mutation helper.
* **Exact parsing (not substring)?** There is no parsing: the verifier never
  reads the note (no `open(`, `Path(` or `read_text`). Statement-level
  mutations of the note therefore survive by construction -- a coverage
  limit, not a false claim. My own verifier has the same limit.
* **Non-vacuous?** Yes overall: real computations of real inequalities at
  pinned instances. Two checks are weak: Block D's constant-window check
  `57 h_alpha s/s_alpha <= 285*5*h_alpha s/s_alpha` is trivially true, and
  Block C's `h < K` certificate `L >= 50(s+1)` is mislabelled (R-O2PL-5);
  the instances are in `R2` anyway.
* **Further mutations.** I ran `16` black-box mutations with my own drivers
  (no shared code; `14` of the audited verifier, `2` of my audit verifier).
  Killed (`10`): the alpha bracket `4 -> 5`; the answer-size polynomial
  `< 2` to `< 1.9`; an empty `s` loop (killed by the pinned count); the `e`
  upper bound `2.72 -> 2.71`; the `9e^{-8}` margin `900 -> 4000`; `t`
  minimality at `t` instead of `t-1`; the cost constant `57 -> 30`; `V`
  against `25*3136^60`; and, of my own verifier, the witness
  `u = 1100 -> 1200` and the pin `649 -> 650`. Survived (`6`), all in the
  audited verifier and all slack weakenings: `V` against `3*3136^60`
  (weaker than the true `V^60 = 24.1`), the sharp lower constant `8 -> 7`,
  the tail certificate `140 -> 100`, the union margin `1/100 -> 1/10`, the
  answer size `4s+2 -> 4s+1`, and the query-drop constant `9 -> 8`. Each
  corresponding statement is still true with margin; none is a false check.
* **Coverage limits.** One instance per block, no note pins, and the
  mutation block checks only a handful of named inequalities.

## 8. The gap-map update (item 8)

The delivered `O2` paragraph is headed **UNAUDITED**, says it upgrades no
label, and keeps `O2`/`E13` `OPEN`: the labelling is correct. Its content
matches the note at its repaired scope: the sharp-scale block length, the
cost `O(h^alpha (log h)^{1-alpha})`, success `1 - 9e^{-8} - o(1) > 0.99`, the
`Theta` pin of `h*(L)`, the exponent `(1-alpha)/alpha = 26.0268...`, the
narrowed sandwich, and the open exact constants, minimax threshold,
adaptive and comparison-augmented models. The `AUDIT-STATUS` quote of
Section 0 is added. `O2` and `E13` remain **OPEN**; no label changes.

## 9. Repairs (R-O2PL-1..5)

| Repair | Where | Change |
|---|---|---|
| R-O2PL-1 | [x10-o2-polylog-506.md](x10-o2-polylog-506.md) Theorem 3.2 proof | The witness `h` does not satisfy `h <= L` (`h > L` at `L = 10^30` is exact), so `s <= s_L` is false. Replaced by `u = floor((1/alpha)(s_L - log_4 57 - (1-alpha) log_4 s_L - 3))`, `h = 4^u`, with `57 h^alpha u^{1-alpha} <= L` and `h >= c_1 (L/s_L^{1-alpha})^{1/alpha}`, `c_1 = 4^{-3/alpha-1}57^{-1/alpha}`; the `t p <= d` step is supplied. The theorem statement is unchanged. |
| R-O2PL-2 | Theorem 2.4 proof | The chain gives `9e^{-7}`; the stated `9e^{-8}` needs `(1-q)^{t-1} <= e^{-mu+q}` with `q = mu/t -> 0`. The statement (and `> 0.99`) is unchanged. |
| R-O2PL-3 | Theorem 2.4 proof | `t^2 <= 64(20/19)^{2p+2}` is false at `p = 1, 3, 5, 8, 11`; the correct bound is `t^2 <= 81(20/19)^{2p}`, and the conclusion is still `-> 0` (`648 h^{2alpha-1}s^{2-2alpha}`). |
| R-O2PL-4 | Theorem 2.4 proof | The pair display drops a factor: `32 p^2 (100/361)^p` should be `32(20/19)^2 p^2 (100/361)^p`. The conclusion is unchanged. |
| R-O2PL-5 | Section 6, Block C | `L >= 50(s+1)` does not give `h < L V^{L/2}` (`V < 4^{1/25}` makes `V^{L/2} < 4^{L/50}`). Corrected to `V > 4^{1/60}` with `s < floor(log_4 L) + L/120`; the instances are still in `R2`. |

## 10. What this audit does not do

It does not re-audit the imported machinery (`C_506`, `R2`, `R2_small`,
`R2_open`, the one-read law, Theorem 5.3 and its `+1/h` term, the
Eulerian structure, the `Q_s` refutation); it takes them at their recorded
repaired status. It constructs no branch, proves no lower bound for
general `O(nL)` algorithms, and does not touch `(PSOUND)`, `X8'`, `O2` or
milestone 2. It does not decide the exact constants of `h*(L)`, the minimax
threshold, or the adaptive and comparison-augmented lower bounds.

## Ledger

**Question.** Is the O2 polylog note `x10-o2-polylog-506.md` (session 50,
`research/506-s50-o2polylog-20261221`) correct at exactly
`epsilon = 1/20`, does it respect the scope lock, and does it claim only
what it achieves?

**Result.** PASS with repairs R-O2PL-1..5, applied. The core results hold:
`BLK-SHARP` at the lower-bound witness `p = floor(log_4 h) - floor(log_4 log_4 h)`
has expected cost `O(h^alpha (log h)^{1-alpha})` and success
`1 - 9e^{-8} - o(1) > 0.99` on the uniform ensemble, and with the audited
impossibility this gives `h*(L) = Theta((L/(log L)^{1-alpha})^{1/alpha})`,
so the `log L` exponent `(1-alpha)/alpha = 26.0268...` is exact up to
constants. The repairs correct the lower-bound witness of Theorem 3.2
(which overshoots `L`), the missing `q -> 0` step behind the `9e^{-8}`
constant, two false intermediate displays of Theorem 2.4, and a
mislabelled `h < K` certificate. No theorem statement is false after the
repairs; `O2` and `E13` stay **OPEN** and no leaf is upgraded.

**Epistemic class.** Independent audit of a research note: hand
re-derivations plus an independent exact finite verifier. Agreement is not
a proof promotion.

**Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400` for
the `R2` statements; the subset-query model with query-only access
(`R-O2M-4`); the uniform-truth ensemble for the positive side and for
`h*(L)`; `Q_s` as defined.

**Evidence.** [verify_506_x10_o2_polylog_audit.py](verify_506_x10_o2_polylog_audit.py)
(`649` exact checks, about `0.04` s, `12.7` MB peak, no shared code); the
audited verifier `OK: 105 exact checks passed`; the re-derived arguments of
Sections 1-2 and the mutation matrix of Section 7.

**Failed approaches.** None of my own against the note's claims. My own
intermediate errors are recorded for completeness: I first wrote a wrong
query-drop inequality in my verifier (it mixed up `t` with `19^j`; the
correct exact form is `t 20^j 19^{s+1} <= 9 19^j 20^{s+1}`), and I first
read the `9e^{-8}` constant as plainly wrong before deriving that it is the
correct `q -> 0` limit while the note's displayed chain reaches only
`9e^{-7}`.

**Recommended next packet.** (a) The exact constant of `h*(L)` (or a better
constant on either side), still in `SQ` on the uniform ensemble.
(b) The minimax/worst-case threshold: a `Q_s`-aware middle-index structure
or a lower bound covering large `Q_s`. (c) An adaptive `SQ` lower bound or
an adaptive algorithm beating `h^alpha (log h)^{1-alpha}`. (d) The
support-recovery half `(DET)`/`(MAR)`/guard/`(I)`.

**Branch and commit.** `research/506-s50-o2polylogaudit-20261221`, based on
`origin/research/506-s50-o2polylog-20261221` (`0adb5d50`) with
`origin/optimal-noisy` (`51f45589`) merged; see the tip commit for this
review, the independent verifier and the repairs.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2PL-1..5 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
