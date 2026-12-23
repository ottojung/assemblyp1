# Independent audit: x10-o7-agg-506 (O7/E27 endpoint aggregate, ZC structure and reversal boundary)

Status: **independent audit note.** Session 50, 2026-12-23. Branch
`research/506-s50-o7aggaudit-20261223`, based on
`origin/research/506-s50-o7agg-20261223` at
`7a0781e21c14b1456360e61b37240d15876b83ea`. `origin/optimal-noisy` was at
`6d3a74d8` when the target was written and has since moved; the audit branch
merges it at `d03e2f5b` (clean auto-merge, both sides of the gap map kept).
The target commit touches only the note and its verifier.

Target (read from scratch; I did not write it):
- [x10-o7-agg-506.md](x10-o7-agg-506.md)
- [verify_506_x10_o7_agg.py](verify_506_x10_o7_agg.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`,
worst-case word-RAM `O(nL)` for `n>=1`).

References read (repaired/audited forms, on `origin/optimal-noisy`): the
O7/E27 entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-off-506.md](x10-o7-off-506.md) and
[x10-o7-off-506-review.md](x10-o7-off-506-review.md) (R-O7OF-1--4);
[x10-o7-proj-506.md](x10-o7-proj-506.md) and
[x10-o7-proj-506-review.md](x10-o7-proj-506-review.md) (R-O7PR-1);
[x10-o7-sep-506.md](x10-o7-sep-506.md) and
[x10-o7-sep-506-review.md](x10-o7-sep-506-review.md) (R-O7SEP-1--4, Theorem
ZC);
[x10-o7-widthl-506.md](x10-o7-widthl-506.md) and
[x10-o7-widthl-506-review.md](x10-o7-widthl-506-review.md);
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 (Theorem R, Corollary R1);
[psound-wide-506.md](psound-wide-506.md) (Section 4.2 pair (J5), Lemma
Upoly); [composition3-promise-506.md](composition3-promise-506.md) and
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition P/V).

Independent audit verifier (new, stdlib only, no shared code with the target
verifier): [verify_506_x10_o7_agg_audit.py](verify_506_x10_o7_agg_audit.py).
It uses integers and `Fraction`s only (no floating point in any decision)
and independently recomputes: Lemma 0's exact window multiplicities and
Theorem 1's `p`/`q` differences, likelihood ratio and endpoint marginals at
`L = 2..5` by brute force (the marginals by a direct window sum, not the
note's closed form); the pinned rational chain at `L = 19362` (cell masses,
`a > p > 0`, `z >= 102/100`, `4m^4(m+3) >= 128 L^5`, the `10^14` exponent);
the two repair witnesses (the unordered upper bound fails at `L = 2`,
`x = AC`; the `exp(-10^14)` display is not uniform, `L = 19`, and `a > p`
fails at `L = 29674`); the reversal pushforward and blindness at `L = 5..7`;
the `h = L` fibre census at `L = 2..6`; the non-`W_r(g)` witness with
explicitly realisable samples; and the `L = 2`, `g = ACG`, `r = 1`
counterexample to Lemma 2. Run: `OK (x10-o7-agg-506 audit, 28762 checks)`,
`OK (... 28768 checks)` with `--mutate`; about 2.7 s, a few MB.

Packet verifier:
- `python3 docs/research/verify_506_x10_o7_agg.py` -> `OK (x10-o7-agg-506, 27586 checks)`
- `python3 docs/research/verify_506_x10_o7_agg.py --mutate` -> `OK (x10-o7-agg-506, 27592 checks)`

These counts are unchanged by R-O7AG-4 (the `[D]` block keeps its five checks).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Main claims (exact ZC endpoint structure, large-mass endpoint separation, reversal-invariant per-read aggregate boundary) correctly stated and proved at the stated scope; no overclaim | **PASS with repairs** (R-O7AG-1--R-O7AG-3) |
| 2 | ZC/proj/sep/off facts used within audited scope; not a retry of `W_r(g)`/`T(g)`-projection, `BTAG`, Lemma SEP, fixed-order or sub-`L/8` | **PASS** (R-O7AG-5 attribution only) |
| 3 | O7/E27 remains OPEN; no leaf/milestone upgrade; exactly `epsilon = 1/20`; no new axiom/sorry/admit | **PASS** |
| 4 | Verifier runs; pinned and non-vacuous; independent audit verifier provided | **PASS with repairs** (R-O7AG-4) |

AUDIT-STATUS: <<Independent audit `o7aggaudit-20261223` (2026-12-23), [x10-o7-agg-506-review.md](x10-o7-agg-506-review.md) §0. Verdicts (target verifier `OK (x10-o7-agg-506, 27586 checks)` and `--mutate` `OK (x10-o7-agg-506, 27592 checks)`; audit verifier [verify_506_x10_o7_agg_audit.py](verify_506_x10_o7_agg_audit.py), `OK (x10-o7-agg-506 audit, 28768 checks)` with `--mutate`, no shared code): overall **PASS with repairs** (R-O7AG-1--R-O7AG-5; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`): item 1 **PASS with repairs** (Theorem 1 and Theorem 3 correct; R-O7AG-1: Theorem 2's `exp(-10^14)` soundness display is not uniform in `L` - at `L = 19` the exponent is 2389974 < 10^14, and `a > p` fails at `L = 29674`, so the theorem is restricted to the pinned instance; R-O7AG-2: Lemma 1's unordered upper bound is false - at `L = 2`, `x = AC`, `q_x({A,C}) = 65/72 > (19/20)^2`; R-O7AG-3: Lemma 2 needs the complement condition - at `L = 2`, `g = ACG`, `r = 1`, `W_1(g)` is all of `Sigma^2` except `TT`); item 2 **PASS** (ZC used only for scope/budget membership, J5 and PV at their audited scopes; R-O7AG-5: Theorem 3's general form is the audited Corollary R1 of b-gt-l-lemmaw2 §0 and is now cited); item 3 **PASS** (O7/E27 stay OPEN, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`); item 4 **PASS with repairs** (R-O7AG-4: the packet verifier's `[D]` used the clean window-endpoint law instead of Definition 1's noisy `q_g`; fixed with `n0 = 10^6` and the exact noisy masses, count unchanged; `[B]` pins only the ordered cells and only at `L = 19362`, both consistent with the repaired note)>>

## 1. Item 1: the main claims

**PASS with repairs.**

**Theorem 1 (exact ZC structure) - correct.** I re-derived it from scratch:
Lemma 0's multiplicities (`6 delta_{A^L} + sum_t delta_{w_t}` for `S`,
`13 delta_{A^L} + 2 sum_{1<=t<=L-2} delta_{w_t} + delta_{w_0} +
delta_{w_{L-1}} + delta_{w_*}` for `g`, summing to `h` and `m`), the
`p`-difference `(1/(2h))[-delta_{A^L}+delta_{w_0}+delta_{w_{L-1}}-
delta_{w_*}]`, the `q`-difference
`-(1/(2h))(alpha-gamma) (x) alpha^{(x)(L-2)} (x) (alpha-gamma)`, the
eigenvector identity `alpha-gamma = (14/15)(delta_A-delta_C)`, and the
likelihood ratio `2(6+T)/(13+2T+P-rho_0-rho_{L-1})` (by expanding
`q_g = alpha^{(x)L}(13+2T+P-rho_0-rho_{L-1})/m` over the windows). The
endpoint marginals also check out by a direct window sum for `L = 2..5`,
including `P_S = P_g + delta` on `{A,C}^2`. The support statement
(`(Y_0,Y_{L-1}) in {A,C}^2`) is exact because `alpha, gamma > 0`.

**Theorem 2 (large-mass endpoint separation).** At the pinned instance
`L = 19362`, `n = C_0 4 m^4 (m+3)` the theorem is correct. The completeness
chain is
`20 exp(-3n/(2440*3600)) <= 32 exp(-L^5/22875)`, using only
`n >= 128 L^5` and `P >= 1/3600`; the soundness chain needs
`a := (19/20) P_g(C,C) > p := P_S(C,C) = P_g(C,C) - 98/(225h)` and gives
`exp(-n p (z-1)^2/(2z))`, `z = a/p`. At `L = 19362` I confirm exactly
`p = 487/1743120`, `a = 16663/58104000`, `z = 49989/48700 = 1.0264...`,
`4m^4(m+3) >= 128 L^5` (ratio `350510686873146432/349940998776604907`),
and the exponent `>= 10^14` (it is about `3.33 x 10^16`).

But the theorem is stated for every `L >= 19`, and the soundness display
`Pr_S <= exp(-10^14) <= 2^-95` is **not** uniform in `L`:

- at `L = 19`, `n = 128 L^5`: `a > p` but the exponent is `2389974.9... < 10^14`
  (it is still `>= 95 ln 2 = 65.84`, so `2^-95` itself holds);
- `a > p` fails from `L = 29674` on (the last length with `a > p` is
  `29673`, where `z = 1.0000016...`; at `L = 29674`, `z <= 1`). There the
  event `N_{C,C}/n >= a` has probability near `1` under `S`, so the claimed
  bound is not merely unproved but **false**.

The same defect appears in the proof's first line ("`n >= C_0 128 L^5`",
with `C_0` not in the theorem's hypotheses) and in Result item 2. Repaired as
R-O7AG-1: the soundness half is now stated with the exact exponent under
`a > p`, and the `exp(-10^14)` pin is stated at the pinned instance only.
The ZC instance used by the scope lock is unaffected.

**Theorem 3 (reversal boundary) - correct.** Lemma 3's pushforward
`q_{reverse(x)}(y) = q_x(reverse(y))` follows from `p_{reverse(x)}` being
the reversed window multiset and `K` symmetric; for a reversal-invariant
feature the law of `{phi(Y_i)}` is the same under `x` and under any rotation
`x'` of `reverse(x)`. The explicit family `ACAG A^{L-4}` vs `GAC A^{L-3}` is
in class (primitive, length `L`, and at `h = L` the own-length fibre is the
rotation class), non-rotation for `L >= 5` (cyclic `C->G` distances `2` vs
`L-2`), and the `(P-complete)`/`(P-sound)` impossibility at error `1/4` is
immediate from the equal probabilities. The note correctly does not claim
that orientation-sensitive or interaction statistics are sufficient.

**Lemma 1 - the unordered upper bound is false.** The note stated
`1/3600 <= q_x({a,b}) <= (19/20)^2` for the *unordered* pair, but the proof
only establishes the bound for the *ordered* pair `q_x(a,b)`. At `L = 2`,
`x = AC`, `q_x({A,C}) = q_x(A,C)+q_x(C,A) = (19/20)^2 + (1/60)^2 = 65/72 >
(19/20)^2`. The lower bound does survive for the unordered sum, and the
upper bound is not used anywhere (the completeness union bound uses only
`P >= 1/3600`). Repaired as R-O7AG-2.

**Lemma 2 - false as stated.** The proof needs two words outside `W_r(g)`
with different unordered endpoint pairs, but this need not exist. At
`L = 2`, `g = ACG`, `r = 1`, `W_1(g)` is the whole of `Sigma^2` except
`TT` (`T(g) = {AC,CG,GA}` and every other word is at Hamming distance `<= 1`
from one of them). Then the `W_1` counts determine the sample (the `TT`
count is `n` minus the others), so every statistic, `V_end` included, *is* a
`W_1(g)`-projection. Repaired as R-O7AG-3 by adding the complement
condition and recording the counterexample; the specific `L = 4` witness of
the verifier is a genuine non-projection.

## 2. Item 2: use of ZC/proj/sep/off facts

**PASS.** (ZC) is used only for the scope and budget membership of the
pinned instance, exactly as audited (the `BTAG` band is not used); (J5) is
used only for `C_506(L)` membership and non-rotation at `L >= 10`; (PV) is
the pairwise reading of `(P-complete)`/`(P-sound)`. The note does not retry
`BTAG`, Lemma SEP, the `T(g)`-projection or the `W_r(g)`-projection: it
defines a non-`W_r(g)` statistic (the endpoint aggregate), and its Lemma 2
(repaired above) is the only projection-type statement. The endpoint
aggregate is a span-`(L-1)` order-2 statistic, so it lies in the Span-2
neighborhood already explored by psound-lag; what is new is the
`C_0 N*`-level pair separation (psound-lag's top-lag cell needed `2^43 N*`)
and the general reversal boundary, and the note claims no uniform
`(P-sound)`. No fixed-order or sub-`L/8` retry is made.

One attribution point (R-O7AG-5): Theorem 3's general principle is the
reflection identity already proved and audited in
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 (Theorem R, Corollary R1).
A per-read aggregate of a reversal-invariant feature is a profile statistic
at the symmetric full-window shape `J = [0,L-1]` invariant under read
reversal, which is exactly Corollary R1's hypothesis. Theorem 3 is a correct
specialisation; the note now cites it and claims only the per-read-aggregate
form, the explicit family and the concrete aggregates as added.

## 3. Item 3: O7/E27, epsilon, axioms

**PASS.** O7 and E27 are stated OPEN in the status line, Result items 3 and
5, Section 5 and the ledger; the label is not upgraded anywhere. Exactly
`epsilon = 1/20` is used (no other rate appears). The note is not Lean and
contains no `axiom`, `sorry` or `admit`; the target commit touches only the
note and the verifier.

## 4. Item 4: the verifiers

**PASS with repairs.** The packet verifier reruns as stated (27586 /
27592) and is largely non-vacuous: `[A]` brute-forces every read at
`L = 2..5` for the `p`/`q` differences, the likelihood ratio and the
endpoint marginals; `[B]` pins the exact rationals at `L = 19362`; `[C]`
checks the pushforward over every read at `L = 5..7`, the aggregate
blindness and the `h = L` fibre census; `[E]` has genuine mutations.

Two defects:

1. **`[D]` did not test `V_end`.** Its `endpoint_probs` computed the *clean*
   window-endpoint distribution of `g` (three cells at `L = 4`), whereas
   Definition 1's `P_g` is the *noisy* read-endpoint marginal `q_g` (ten
   cells). At `n0 = 10000` the true `V_end` rejects every sample anyway:
   the `{G}` cell has noisy mass `1/3600` and band `1/72000 < 1/10000`, so
   no integer count can lie in it. The displayed accept/reject witness was
   therefore for a different rule. Fixed as R-O7AG-4: the noisy masses are
   computed from Theorem 1's closed form and `n0 = 10^6` (every band exceeds
   `1/n0`); the five checks and the counts are unchanged.
2. **Docstring/counts.** The docstring said the mutation checks are "always
   run"; they run only with `--mutate`. Fixed in R-O7AG-4.

`[B]` checks only the 16 *ordered* cell masses and only at `L = 19362`;
that is consistent with the repaired Lemma 1 and Theorem 2, but it does not
pin the `L >= 19` claims. My audit verifier supplies the missing pins
(`L = 19` exponent, `a > p` boundary) and the unordered bound.

## 5. Repairs

- **R-O7AG-1 (note, Theorem 2 and Result item 2).** The soundness display
  is now the exact `exp(-n p (z-1)^2/(2z))` under `a > p`, with the
  `exp(-10^14)` pin at the pinned instance `L = 19362`,
  `n = C_0 4 m^4 (m+3)`; the failure of the uniform display at `L = 19`
  and of `a > p` at `L = 29674` is recorded. The completeness display stays
  uniform in `L >= 19`.
- **R-O7AG-2 (note, Lemma 1).** The upper bound is now stated for ordered
  pairs; the unordered sum keeps only the lower bound and the exact
  counterexample `L = 2`, `x = AC`, `65/72`.
- **R-O7AG-3 (note, Lemma 2).** Added the complement hypothesis; recorded
  the counterexample `L = 2`, `g = ACG`, `r = 1`, `W_1(g) = Sigma^2 \ {TT}`.
- **R-O7AG-4 (target verifier).** `[D]` now uses Definition 1's noisy
  endpoint masses and `n0 = 10^6`; the docstring no longer claims the
  mutations always run. Check counts unchanged (`27586` / `27592`).
- **R-O7AG-5 (note, Theorem 3).** Cited the audited reflection identity
  (b-gt-l-lemmaw2 §0) and scoped the novelty to the per-read-aggregate form,
  the explicit in-class family and the concrete aggregates.

## 6. Gap-map / docs checks

- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1681 gap-map checks passed`.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## 7. Scope / epistemic boundary

The audited result is a pair-level separation on the explicit ZC family plus
a boundary for reversal-invariant per-read aggregates, at exactly
`epsilon=1/20`. It is not a shared certificate, not a uniform `B`-scaled
separation lemma, not a certificate or lower bound for O7, and it does not
close O7/E27 or milestone 2; it says nothing about other noise rates.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7AG-1--R-O7AG-5: Theorem 2 scope, Lemma 1 unordered bound, Lemma 2 hypothesis, `[D]` statistic and Theorem 3 attribution; no change to the pinned ZC separation). O7/E27 remain OPEN.**
