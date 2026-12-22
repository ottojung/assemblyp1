# Independent audit of the O2 identification-window note (`x10-o2-window2-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-22, branch
`research/506-s50-o2window2audit-20261222`, based on
`origin/research/506-s50-o2window2-20261222` at `de485908` with
`origin/optimal-noisy` (`4e6eebca`) merged in. The auditor wrote neither the
audited note nor its verifier. The audited objects are
[x10-o2-window2-506.md](x10-o2-window2-506.md) and
[verify_506_x10_o2_window2.py](verify_506_x10_o2_window2.py); the packet
verifier is unchanged. The repairs below are applied to the note and to the
`O2` entry of the gap map on this audit branch only. Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`,
`(PSOUND)`, `X8'`, `O2` and milestone 2 remain open; no leaf is upgraded.**

Notes read first on `origin/optimal-noisy` (accepted state):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2` and `E13` entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with all their `AUDIT-STATUS` paragraphs,
[x10-o2-weightI-506.md](x10-o2-weightI-506.md) with
[x10-o2-weightI-506-review.md](x10-o2-weightI-506-review.md) (`R-O2WI-1..4`),
[x10-o2-selrule-506.md](x10-o2-selrule-506.md) with
[x10-o2-selrule-506-review.md](x10-o2-selrule-506-review.md) (`R-O2SR-1..10`),
[x10-o2-supclose-506.md](x10-o2-supclose-506.md) with
[x10-o2-supclose-506-review.md](x10-o2-supclose-506-review.md)
(`R-O2SC-1..10`), [x10-o2-uniform-506.md](x10-o2-uniform-506.md) with
[x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md) (`R-O2U-1..7`),
[x10-o2-polylog-506.md](x10-o2-polylog-506.md) with
[x10-o2-polylog-506-review.md](x10-o2-polylog-506-review.md) (`R-O2PL-1..5`),
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) with
[x10-o2-threshold-506-review.md](x10-o2-threshold-506-review.md)
(`R-O2T-1..9`), [x10-o2-constant-506.md](x10-o2-constant-506.md) with
[x10-o2-constant-506-review.md](x10-o2-constant-506-review.md)
(`R-O2C-1..8`), and the earlier `O2` notes
[x10-o2-qs-506.md](x10-o2-qs-506.md) with
[x10-o2-qs-506-review.md](x10-o2-qs-506-review.md) (`R-O2Q-1..10`),
[x10-o2-agg-506.md](x10-o2-agg-506.md) with
[x10-o2-agg-506-review.md](x10-o2-agg-506-review.md) (`R-O2A-1..8`),
[x10-o2-sup-506.md](x10-o2-sup-506.md) with
[x10-o2-sup-506-review.md](x10-o2-sup-506-review.md) (`R-O2S-1..4`),
[x10-o2-win-506.md](x10-o2-win-506.md) with
[x10-o2-win-506-review.md](x10-o2-win-506-review.md) (`R-O2W-1..8`) and
[r2-pos-506.md](r2-pos-506.md) with [r2-pos-506-review.md](r2-pos-506-review.md)
(`R-O2P-1..9`). Where a note and its audit disagree, the audited (repaired)
statement is used.

Companion checker written for this audit:
[verify_506_x10_o2_window2_audit.py](verify_506_x10_o2_window2_audit.py)
(standard library only; exact `int`/`Fraction`; certified rational intervals
with explicit remainder bounds; no floating point in any decision; no
randomness; every block fatal; the count pinned at `104`; no code shared with
the packet verifier, which this audit runs only as a black box in its
mutation matrix; about `35`-`65` s and `16` MB peak RSS).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2W2-1..9 (applied on this audit branch); after the repairs the note is a correct partial result (the `SQ_cb` upper bound and the circular-model obstruction), the identification lower bound and the exact constant of `SQ_cb` stay **OPEN**, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The matching upper and lower bounds (or the narrowed side) for the constant of `h*(L)`: exact statement, proof line by line, exact constants; the new window endpoints | **FAIL as delivered for the `SQ_cb` identification lower bound; PASS for the algorithm side and for the full-model window.** The upper side in `SQ_cb` is the imported audited `OPT-BLK` at `mu0` (Theorem 3.5). The lower side is Theorem 3.4, whose proof passes from the posterior mass at `x*` to the success probability through Lemma 2.3, which is false: exact enumeration gives success `419/640` against `E[R_{x*}/sum R] = 157459/249400` at `h = 4`, `d = 2`. The exact constant of `SQ_cb` is therefore not established; the full-model window `[0.508, 1.233]` is unchanged and correctly imported. The endpoints `phi*/mu0 > 0.508`, `phi*/mu0 < 0.509`, `phi*/ln 2 < 1.233`, `phi*/ln 2 > 1.229` recompute exactly. | R-O2W2-1..4, R-O2W2-8 |
| 2 | Whether the exact constant is or is not reached: check exactly and that nothing is overclaimed | **PASS with repairs.** The full-model exact constant is not claimed (it stays **OPEN**), and the note says so. The `SQ_cb` closure is overclaimed: it rests on the unproved Theorem 3.4 and on a normal-form reduction from all `SQ` algorithms to disjoint-block ones that is not supplied. | R-O2W2-3, R-O2W2-4 |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with your own code | **PASS with observations.** The packet verifier reruns `OK: 217 exact checks passed` in about `3` s. My independent checker recomputes the constants, the sharp maximum at other `s`, the posterior identity by full enumeration, the cluster rational and the separated constant. It also exhibits two exact discrepancies the packet verifier does not test (the cluster averaging formula against the hypergeometric expectation, `R-O2W2-6`) and one arithmetic slip (`h beta = 1` is outside the Chebyshev range, `R-O2W2-8`). | R-O2W2-6 |
| 4 | Imports: every imported statement at its audited scope, in repaired form; no claim removed by an earlier audit reintroduced | **PASS with repairs.** `SQ` and `(5.3)` (`R-O2M-4`, `+1/h` as `R-O2Q-6`), the sharp maximum (`R-O2C-1`), `OPT-BLK` (`R-O2C-2`, `R-O2C-3`), the window (`R-O2C-4`), `h*(L)` (polylog Definition 3.1) and the sandwich (`R-O2T-7`) are at their repaired scope, and the withdrawn fixed-truth Theorem 4.1 of `x10-o2-qs-506.md` is explicitly not used. Two violations: `R-O2T-7` is applied to `h*_cb` although it is a statement about `h*(L)` of `SQ`, and Theorem 3.5's success `1/2 - o(1)` is used as `1/2`. | R-O2W2-4 |
| 5 | The failed approaches are recorded, not used | **PASS with observation.** The recorded approaches (Section 1.4 and the Ledger) are listed and none is used as a positive result. The note's new remark that the second-moment ratio `Psi` is astronomically large is not computed anywhere in the note or in the verifier, so it is an unverified remark, not evidence. | -- |
| 6 | Scope: `O2` stays OPEN, `E13` stays OPEN, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom, sorry or admit | **PASS.** The note and the gap map keep `O2`, `E13`, `X8'`, `(SUP')`, `(P-complete)`, `(P-sound)` and milestone 2 `OPEN`; no branch is constructed; the channel constants are exactly `19/20` and `1/60`; the target touches three documentation files only (no Lean); there is no `axiom`, `sorry` or `admit`. | -- |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations including statement-level ones | **PASS with observations.** `PINNED = 217` is asserted after `main()`, every `check` raises, all decisions are exact `Fraction`/`int`, there is no randomness and no parsing (it never reads the note, so statement-level mutations of the note survive by construction). Two checks are arithmetic on the definition (`2*(L-2) == 796`, `(L-2)-j == L-2-j`), and nothing checks Lemma 2.3. My `16` black-box mutations: `12` killed (including statement-level changes of `rho`, the kernel, the cluster pin, the separated count), `4` survived as slack weakenings or the removed count assertion. | -- |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repairs.** The delivered Progress paragraph is labelled `UNAUDITED` and upgrades no label, but it asserted the `SQ_cb` closure and the exact constant `phi*/mu0`. Narrowed in place; the `AUDIT-STATUS` quote is added; `O2` and `E13` stay `OPEN`. | R-O2W2-9 |

No item is a bare PASS for the central new claim. Theorem 3.4 (the identification
lower bound in `SQ_cb`) is **not proved**, and with it the closure claimed in
Corollary 3.6. The repairs are listed in Section 9 and are applied in
[x10-o2-window2-506.md](x10-o2-window2-506.md) and in the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) with dated notes.

## 1. The identification constant (item 1)

**What is imported and stands.** The full-model window is the audited Theorem
3.3 of [x10-o2-constant-506.md](x10-o2-constant-506.md) (`R-O2C-*`):
`liminf c(L) >= phi*/mu0 > 0.508`, `limsup c(L) <= phi*/ln 2 < 1.233`, with
`phi* = alpha^alpha (1-alpha)^{1-alpha}`, `alpha = log_4(20/19)` and `mu0` the
root of `(1+mu)e^{-mu} = 1/2`. The note does not change it and says so.

**The algorithm side in `SQ_cb`.** `OPT-BLK` at `t = ceil(mu0/q)` disjoint
`p`-blocks has cost `(mu0 + O(log s/s + h^{-alpha}s^alpha))
h^alpha s^{1-alpha}/phi*` and success `1/2 - o(1)` (Theorem 3.1 of the
constant note at `R-O2C-2`, `R-O2C-3`). Its analysis uses only
`P(x* in A_i) = q_i` for the source (true in `SQ_cb` with the canonical
`w_i = m|_{P_i}`, by the product posterior), `P(y in A_i) = beta_i` and
independence of the blocks, so it transfers verbatim; Theorem 3.5's import is
correct. This gives `h*_cb(L)^alpha (log_4 h*_cb(L))^{1-alpha}/L >=
phi*/mu0 - o(1)`.

**The claimed lower side does not follow.** The delivered Theorem 3.4 wants
the reverse: every algorithm of success `>= 1/2` costs at least
`(mu0-o(1)) h^alpha s^{1-alpha}/phi*`. Its chain is

```
P(success) <= P(N=0)/h + P(N>=2) + sum_{p_i<=s} P(N=1,hit i) 6/(h beta_i) + (long)
           <= P(N>=2) + o(1),
```

and the one-hit term uses Lemma 2.3, `P(success) = E[R_{x*}/sum R]`, together
with Lemma 3.1. Lemma 2.3 is **false**: success given a transcript `T` is
`R_out/sum R` for the algorithm's deterministic output, while
`E[R_{x*}/sum R | T] = sum_x (R_x/sum R)^2`; the posterior-maximizing output
gives `max_x R_x/sum R`, which is larger unless the posterior is uniform on its
support. Exact enumeration at `h = 4`, `d = 2`, `m = (0,1)`, one query
`P = {0}`, `w = (0)` gives `P(success) = 419/640` and
`E[R_{x*}/sum R] = 157459/249400`; at `h = 2`, `d = 1` it is `17/20` against
`243/290`. So bounding the posterior mass at `x*` from above does not bound
the success probability from above, and the short sum is not controlled by
`6/(h beta_i)`.

Two further slips in the same proof: `q_i/(h beta_i) = h^{-alpha-1}
4^{(1-alpha)p_i}` is at most `h^{-alpha}` (not `h^{-2alpha}`) for `p_i <= s`,
which still leaves the short sum `6 M e^{-M} h^{-alpha} = o(1)`; and the
theorem is stated for pairwise disjoint block queries only, whereas `h*_cb`
ranges over all `SQ` algorithms, so even a proof of Theorem 3.4 would not give
Corollary 3.6 without a normal-form reduction.

The identification lower bound in `SQ_cb` is therefore **OPEN**. It is not
refuted here: I found no algorithm beating `mu0`, and the heuristic case
analysis (one hit gives at most about `1/(t h beta)` under a single-scale
design, because every single-hit index outside `A_{i1}` ties at the same
weight) is consistent with `mu0`. But that is a research direction, not a
proof, and the note's recommended next packet (a) remains the right one.

## 2. Is the exact constant reached? (item 2)

In the full model the note claims nothing: Section 4 says the transfer is
blocked and the window stays `[0.508, 1.233]`, and the exact constant stays
**OPEN**. That is accurate.

In `SQ_cb` the note claimed the exact constant `phi*/mu0` is reached (the
window is "the single point"). That is an overclaim for the reasons of
Section 1: only the algorithm side is proved. After R-O2W2-4 the note says
that the left endpoint is established and the exact constant is **OPEN**.
Nothing else is overclaimed: the note never says the full-model constant is
known, and the obstruction is explicitly a statement about the circular
ensemble, not a lower bound for general `O(nL)` algorithms.

## 3. Exact computations (item 3)

* The packet verifier reruns `OK: 217 exact checks passed` (about `3` s),
  with `PINNED = 217` asserted and fatal blocks.
* [verify_506_x10_o2_window2_audit.py](verify_506_x10_o2_window2_audit.py)
  runs `OK: 104 exact audit checks passed` in about `35`-`65` s at `16` MB
  peak, with no shared code. It recomputes with its own series and interval
  code: `37/1000 < alpha < 1/27` (and `alpha > 1/28`), `0.853 < phi* < 0.854`,
  `1.67834 < mu0 < 1.67836` by sign checks, `0.693 < ln 2 < 0.694`,
  `4^{-c*} in (1/27,1/26)`, `47/20 < c* < 12/5`, the four window displays,
  `mu0/ln 2 < 2.422`, the separated constant in `(0.117,0.119)`, the sharp
  maximum at `s = 18, 27, 40, 64` (not the packet's `16, 24, 32`), the
  posterior identity by full enumeration at `h = 4`, `d = 2`, the exact
  success/posterior-mass counterexamples, the Chebyshev factor, the cluster
  rational `48204694267564097/1278278045691904` and the hypergeometric
  mismatch `11/32` against `25/64` at `d = 4`, `p = 2`, `j = 1`.
* What is exact and what is not: the pinned cluster rational is the exact
  value of the displayed averaging formula `sum_j (1-3j/(2d))^p`, not of the
  model expectation for a uniform `p`-subset (`R-O2W2-6`); the `0.118` limit
  is evaluated on a one-hit transcript with disjoint queries (`R-O2W2-5`);
  and `|Y| = 1` at `h = 1200` is the lower bound `floor((h-2L)/L)`, not the
  size of a maximal separated set (which can be `2`).
* Neither verifier checks an analytical proof; both say so.

## 4. Imports (item 4)

Checked one by one against the repair tables of the accepted audits:

* at their repaired scope: the benchmark and `N*` (composition3 §1); `R2`,
  `R2_open` (r2-open `R1-R4`); `R2_small` and `G_tau` (r2-sup3 §1.1,
  r2-sup5 §1.2); `SQ` with query-only access and `(5.3)` with its `+1/h`
  (`R-O2M-4`, `R-O2Q-6`); the sharp maximum (`R-O2C-1`, with the
  `d >= s + C_0` side condition, satisfied in `R2`); `OPT-BLK` (`R-O2C-2`,
  `R-O2C-3`); the window (`R-O2C-4`, `R-O2C-5`); `h*(L)` (polylog Definition
  3.1); the sandwich (`R-O2T-7`);
* **not** at the audited scope: `R-O2T-7` is cited in Corollary 3.6 for
  `L/h*_cb(L) -> 0`, but it is a sandwich for `h*(L)` of `SQ`, not for
  `h*_cb` (`R-O2W2-4`); Theorem 3.5's `1/2 - o(1)` is used as `1/2`
  (`R-O2W2-4`);
* no removed claim is reintroduced: not the withdrawn fixed-truth Theorem
  4.1 (`R-O2Q-6`), not the `h^{-alpha}/log h` maximum (`R-O2Q-7`), not the
  `h/4^s` floor (`R-O2M-1`), not the unqualified `c_z <= 3` (`R-O2A-8`), not
  `R-O2T-3` in a stronger form (the note explicitly says it is the weaker
  `e^{-(mu-1)}(1+mu)`), not the answer-size equality removed by `R-O2T-6`
  (the audited upper bound is used), not the `s^2 K_1` general-mixture
  coefficient or the attainment of `s = 1/h` (`R-O2U-1`, `R-O2U-7`), not the
  identity `kappa = KL_1` (`R-O2SC-4`).

## 5. Failed approaches (item 5)

The recorded approaches of Section 1.4 and the Ledger (the fixed-point
contraction, the constant-cap mass interface, the two non-search interfaces,
the sub-read branches, the score self-check, the marginal-Eulerian interface,
the Eulerian support step, the A-family exact-window search as inconclusive,
the exact-lookup middle interface, the distance-query exact normalizer, the
capped range-DFS trie, the fixed-truth averaging route and the adaptive
union-bound route) are listed and none is used as a positive result. The
withdrawn fixed-truth Theorem 4.1 is explicitly not used. The note's own new
failed remark (the direct second-moment route on the weighted candidate sum)
is recorded; its quantitative claim (`Psi` astronomically large) is not
computed in the note or the verifier, so I record it as unverified.

## 6. Scope (item 6)

* `O2` and `E13` stay **OPEN** in the note and in the gap map; no leaf is
  upgraded; milestone 2 is not claimed complete.
* Exactly `epsilon = 1/20`: the only channel constants are `19/20` and
  `1/60`.
* No new axiom, `sorry` or `admit`: the target commit `de485908` touches three
  documentation files only (`x10-o2-window2-506.md`,
  `verify_506_x10_o2_window2.py`, `m2-gap-map-506.md`); no Lean file.
* The goal is not changed; the note is explicit that its positive side is the
  uniform-truth ensemble in the query-only model `SQ`, not a minimax
  algorithm, and it constructs no branch.

## 7. The verifier (item 7)

Rerun: `217` exact checks, about `3` s, standard library only, exact
`int`/`Fraction`, no floating point in any decision, no randomness.

* **Count pinned?** Yes: `PINNED = 217` and `assert CHECKS == PINNED` after
  `main()`.
* **Every block failure fatal?** Yes: plain `raise AssertionError` outside the
  mutation helper.
* **Exact parsing (not substring)?** There is no parsing at all: the verifier
  never reads the note. Statement-level mutations of the note survive by
  construction -- a coverage limit, not a false claim.
* **Non-vacuous?** Mostly yes: real exact inequalities at pinned instances.
  Weak spots: `2*(L-2) == 796` and `(L-2)-j == L-2-j` are arithmetic on the
  definitions; the mutation block contains self-contained false assertions
  rather than mutations of the verifier's own inputs; and nothing checks
  Lemma 2.3, the step that fails.
* **Further mutations.** `16` black-box mutations of the packet verifier
  (my own driver, the verifier executed as a subprocess, never imported).
  Killed (`12`): the count pin; the `phi` floor; the upper window endpoint;
  the `mu0` pin swap; the `ln 2` pin; the `alpha` power; the cluster rational;
  the cluster `> 37`; the separated count; the block count; the posterior
  `rho`; the kernel `19/20 -> 19/21`. Survived (`4`, explained): removing the
  final count assertion (then nothing is pinned); weakening the window floor
  `0.508 -> 0.500`; relaxing `h beta > 4` to `> 3`; doubling the efficiency
  upper bound. The survivors are slack weakenings or a removed pin, the same
  weakness class recorded in `R-O2SC-8`.

## 8. The gap-map update (item 8)

The delivered Progress paragraph is labelled `UNAUDITED`, upgrades no label
and keeps `O2`/`E13` `OPEN`. It is not accurate on the `SQ_cb` closure: it
asserted the cost lower bound (Theorem 3.4), "the exact constant of `SQ_cb` is
`phi*/mu0`" and the single-point window. Those sentences are narrowed in
place (`R-O2W2-9`); the exact cluster rational is labelled as the value of
the averaging formula; and this audit's `AUDIT-STATUS` quote is added. No
label changes: `O2` and `E13` stay **OPEN**.

## 9. Repairs (R-O2W2-1..9)

| Repair | Where | Change |
|---|---|---|
| R-O2W2-1 | [x10-o2-window2-506.md](x10-o2-window2-506.md) Lemma 2.1 | The displayed factorization `P(m) Xi R_x` is false; the exact identity carries `prod_i (1-lam_i)/(1-beta_i)`. The posterior consequence `R_x/sum R` is correct. |
| R-O2W2-2 | Lemma 2.3 | `P(success) = E[R_{x*}/sum R]` is false; the correct statements are `P(success) = E[R_out/sum R]` and, for posterior sampling only, `E[R_{x*}/sum R]`. Exact counterexamples `419/640` against `157459/249400` and `17/20` against `243/290`. |
| R-O2W2-3 | Theorem 3.4 | Not proved as delivered (uses R-O2W2-2); the identification lower bound in `SQ_cb` is **OPEN**. Also `q_i/(h beta_i) <= h^{-alpha}` (not `h^{-2alpha}`), and the theorem covers only disjoint-block queries while `h*_cb` covers all `SQ` algorithms. |
| R-O2W2-4 | Corollary 3.6, Remark 3.7, §1.3 window import | Only `c_cb >= phi*/mu0 - o(1)` is proved; the reverse side is **OPEN**. `R-O2T-7` does not apply to `h*_cb` (the needed bound follows from Theorem 3.5); Theorem 3.5 gives `1/2 - o(1)`, so `h*_cb` is controlled at cost `(1+o(1))L`. |
| R-O2W2-5 | Theorem 4.2 | The product formula `Phi` needs pairwise disjoint `P_i`; the limit is at a one-hit transcript (`P = p*`); the Jensen step gives `E[1/(1+sum_Y)] >= 0.894`, not `E[R_{x*}/sum R] >= 0.894`, and the latter would contradict Lemma 3.1 (`6/(h beta) < 0.618 < 0.894` at `s = 262`). |
| R-O2W2-6 | Theorem 4.3 | `E_P[4^{-|P cap ends(j)|}] = (1-(3/2)j/d)^p` is exact with replacement, not for a uniform subset (exact `11/32` against `25/64` at `d=4,p=2,j=1`); `d = L = Theta(s)` is false in `R2` (use `d >= s`); the pinned rational is the formula's value, not the model expectation. |
| R-O2W2-7 | Obstruction 4.4 | The overlapping indices are `2(L-3)+1 = 2L-5 = 795`, not `2(L-2) = 796`; the packet verifier's `2*(L-2) == 796` is arithmetic on the definition. |
| R-O2W2-8 | Lemma 3.1 | The Chebyshev ratio `<= 4/(h beta)` needs `h beta >= 4` (it fails at `h=1200`, `beta=1/1200`); for `h beta <= 4` the conclusion is trivial. The lemma bounds the posterior mass at `x*`, not success. |
| R-O2W2-9 | `O2` entry of [m2-gap-map-506.md](m2-gap-map-506.md) | The Progress paragraph's `SQ_cb` closure sentences are narrowed to the proved upper side and the open lower bound; the cluster rational is labelled as the formula's value; the `AUDIT-STATUS` quote is added; no label changes. |

## 10. What this audit does not do

It does not re-audit the imported machinery (`C_506`, `R2`, `R2_small`,
`R2_open`, the one-read law, Theorem 5.3 and its `+1/h` term, `h*(L)`'s
definition, the constant note's window); it takes them at their recorded
repaired status. It does not prove the identification lower bound in `SQ_cb`
and does not close the exact constant of `h*(L)`, the minimax threshold, the
adaptive or comparison-augmented lower bounds, or the branch. It constructs
no branch and proves no lower bound for general `O(nL)` algorithms.

## Ledger

**Question.** At exactly `epsilon = 1/20`, under the #506 scope lock, in the
`O2`/`E13` setting: is the O2 window2 note `x10-o2-window2-506.md`
(`research/506-s50-o2window2-20261222`) correct in its identification-window
claims for the constant of `h*(L)`, and does it claim only what it achieves?

**Result.** PASS with repairs R-O2W2-1..9, applied; the central new lower
bound does not survive. What stands: the imported full-model window
`[0.508, 1.233]`; in the codebook model `SQ_cb` the algorithm side
`OPT-BLK` at `mu0` (Theorem 3.5), hence `c_cb >= phi*/mu0 - o(1)`; the
posterior identity `R_x/sum R`; the one-hit posterior-mass bound; and the
circular-model obstruction (separated-set mean `0.118` at a one-hit
transcript with disjoint queries, `Omega(1)` cluster count of the averaging
formula, non-product near ratios). What does not stand: Theorem 3.4's
identification lower bound `(mu0)` in `SQ_cb`, and with it the claimed exact
constant `phi*/mu0` of `SQ_cb`. The gap is Lemma 2.3 (the posterior mass at
`x*` is not the success probability), with exact counterexamples. `O2` and
`E13` stay **OPEN** and no leaf is upgraded.

**Epistemic class.** Independent audit of a research note: hand
re-derivations plus an independent exact finite verifier and a black-box
mutation matrix. Agreement is not a proof promotion.

**Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400` for
the `R2` statements; the subset-query model with query-only access
(`R-O2M-4`); the uniform-truth ensemble for the positive side and for
`h*(L)`; `h in R2`; `s >= 16` where stated; `SQ_cb` only where named.

**Evidence.** [verify_506_x10_o2_window2_audit.py](verify_506_x10_o2_window2_audit.py)
(`104` exact checks, about `35`-`65` s, `16` MB peak, no shared code); the
packet verifier rerun `OK: 217 exact checks passed`; the re-derived arguments
of Sections 1-8 and the mutation matrix of Section 7.

**Failed approaches.** None of my own against the note's claims; two of my
initial expectations did not survive checking and are recorded for
completeness: I first took the cluster identity
`E_P[4^{-|P cap ends(j)|}] = (1-(3/2)j/d)^p` to be exact (it is exact only
with replacement; the hypergeometric value at `d=4, p=2, j=1` is `11/32`),
and I first took the Chebyshev factor `4/(h beta)` to hold for all `h beta`
(it needs `h beta >= 4`; the exact ratio at `h=1200`, `beta=1/1200` is
larger).

**Recommended next packet.** (a) A correct identification lower bound for
`SQ_cb`: bound `E[max_x R_x/sum R]` for disjoint-block algorithms, e.g. by
splitting one-hit transcripts into `|A_{i1}|` ties plus an `o(1)` event of a
second hit, and prove the normal form from general `SQ` queries to disjoint
blocks (or drop `h*_cb` to the disjoint-block class). (b) Prove `(NEAR)` in
the circular ensemble using the exact joint factor
`4^{-|P_i \ shared(y,y')|}` on the near cluster. (c) The support-recovery half
`(DET)`/`(MAR)`/guard/`(I)`.

**Branch and commit.** `research/506-s50-o2window2audit-20261222`, based on
`origin/research/506-s50-o2window2-20261222` (`de485908`) with
`origin/optimal-noisy` (`4e6eebca`) merged; see the tip commit for this
review, the independent verifier and the repairs.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2W2-1..9 (applied on this audit branch); after the repairs the note is a correct partial result (the `SQ_cb` upper bound and the circular-model obstruction), the identification lower bound and the exact constant of `SQ_cb` stay **OPEN**, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
