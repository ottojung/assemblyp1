# Independent audit of the R2 low-distance final note (`r2-low-distance-final-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-r2l3audit-20261212`, based on `origin/optimal-noisy` at
`4bd54f3`. The auditor wrote neither the audited note nor its verifier nor
the repaired next note. The audited objects are
`docs/research/r2-low-distance-final-506.md` and
`docs/research/verify_506_r2_low_distance_final.py`, fetched from
`origin/research/506-s49-r2low3-20261211` at `e5a018c8`, together with the
repaired `docs/research/r2-low-distance-next-506.md` and
`docs/research/verify_506_r2_low_distance_next.py` at `58a3c657` (the
Holder display was corrected again at `d6c885b`, and `e5a018c8` adds the
final note). The audited branch was not edited. No Lean, no manuscript
change, no milestone completion. Exactly `epsilon = 1/20` throughout; no
other noise rate is considered.

Context read on `origin/optimal-noisy` (newest tip pulled):
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) with
[r2-low-distance-next-audit-506.md](r2-low-distance-next-audit-506.md);
[r2-low-distance-506.md](r2-low-distance-506.md) with
[r2-low-distance-audit-506.md](r2-low-distance-audit-506.md);
[r2-gamma-band-506.md](r2-gamma-band-506.md) with
[r2-gamma-band-audit-506.md](r2-gamma-band-audit-506.md);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md) (`LenCert`,
`(C1)`); [composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P/V,
`X5(2)`, `X5(3)`, `X2'(c)`); and
[r2-residual-band-506.md](r2-residual-band-506.md) with
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md) (`F_L`,
the `theta`-gap lemma); the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion finite verifier:
[verify_506_r2_low_distance_final_audit.py](verify_506_r2_low_distance_final_audit.py)
(standard library only; 5021 exact integer/`Fraction` checks; no Monte
Carlo; it imports neither the audited verifier nor any shipped
verifier).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The four repairs from the next-note audit applied correctly, no new claims; Holder/BC direction decided | **PASS with one repair** (Sec. 2): repairs 1, 2 and 4 are applied correctly; repair 3 was applied at `58a3c657` in the audit's *reversed* direction and corrected at `d6c885b`. The correct direction is `BC_s(fine) <= BC_s(coarse)`, i.e. the final note's, not the audit's. No branch theorem was strengthened. |
| 2 | Sharp tail `m q2 <= 2^{-9}` for `L >= 410` and tier B lowered to `L >= 410` | **PASS** (Sec. 3): Theorem 3.2 re-derived (Robbins bounds, tangent divergence, geometric tail, `m` factor); the finite range `410..599` re-checked exactly; the tier-B endpoint and budget lines at `L0 = 410` re-checked. One display nit (`alpha' > alpha0 + 1/L` is `>=` when `23L/100` is an integer; conclusion unchanged). |
| 3 | `(LOW-D-FL)` with `c_D = 3/16` via the lag-pair statistic; mgf and lag-separation proof | **PASS** (Sec. 4): Lemmas 4.1-4.3 and Theorem 4.4 re-derived; the mgf colouring, the mean expansion and the separation case analysis are correct; finitely corroborated independently. |
| 4 | Partial `(LOW-D)`/`(LOW-D-C1)` results; residual open, no counterexample | **PASS** (Sec. 5): Theorem 5.2 with constants `1/5, 3/16, 1/7` is correct; the lcm quantisation remark is correct; the residual is stated as open and no counterexample is claimed. |
| 5 | `(LOW-ML'-ALG)` honestly open, obstructions exact, running times, `F_L` P3 `O(nL)` decoder | **PASS with minor repairs** (Sec. 6): honestly open and no impossibility claimed; `O(4^{Bcap} n Bcap L)`, `O(4^h n h L)` and P3 `O(nL)` are correct; one constant in an obstruction heuristic is wrong (`#C >= L/30` w.h.p. is false; `#C >= L/100` is the true form) and the SNR figure is heuristic, not exact. |
| 6 | Verifier runs, exact where claimed, checks what it says, Monte Carlo labelled | **PASS with minor repairs** (Sec. 7): it runs in about 1.2 s and ends with 1206 checks; all arithmetic is exact except the two labelled Monte Carlo sanity checks; the `m = 1` lag check has a too-weak second disjunct, three checks are `check(True)`, and the 1206 count includes the two Monte Carlo checks. |
| 7 | Merge safety | **PASS** (Sec. 8): the branch is a fast-forward of the current tip `4bd54f3`; `git merge-tree` is clean; `git log origin/optimal-noisy..e5a018c8 \| grep -c 'Merge pull request'` is `0`. |

Headline: **no mathematical error was found in the final note's proved
statements.** The sharp duplicate tail, the tier-B lowering, `(LOW-D-FL)`,
and the partial `(LOW-D)`/`(LOW-D-C1)` theorems survive independent
re-derivation. The residual cases, `(LOW-ML'-ALG)`, full `X8'` and
milestone 2 remain open.

## 1. Method

I re-derived the analytic claims of the final note's Sections 2-6 from
the definitions and the cited audited statements, ran the audited verifier
and the repaired next verifier separately, and wrote an independent exact
verifier for the finite constants and endpoint inequalities. In
particular I did not trust the audited verifier's `m = 1` lag check: I
re-ran that census with the correct frequency condition (counts, not the
script's weaker disjunct). No verdict rests on agreement between agents:
each is either a re-derivation recorded below or an exact computation in
[verify_506_r2_low_distance_final_audit.py](verify_506_r2_low_distance_final_audit.py).

## 2. Item 1: the four repairs

The audit at `02af1ee` requested four repairs (its Sec. 9). What
`58a3c657` changed in the next note and its verifier:

### 2.1 Repair 1: the two pruning constants

Applied in Sec. 2.1 of the next note: with
`log2 Kguard = L/25 + log2 L + log2 3` (`Kguard <= 3L 2^{L/25}` for
`L >= 25`), the displays are
`-(183/2000)L + log2 L + (273/40 + 1 - log2 3) <= -11` and
`-(29/125)L + 2 log2 L + (6 + 8/5 - log2 3) <= -11`. I re-derived both
constants: `273/40 + 1 - log2 3 = 6.2400...` and
`6 + 8/5 - log2 3 = 6.0150...`. The first is the note's `6.24`; the second
is **not** the `6.34` printed in the final note (and in the audit): the
correct value is `6.015`, so `6.34` is a loose but still valid display
(the true expression is smaller). The inequalities are true either way,
with enormous slack at `L = 400`.

The repaired next verifier's forms:
`(2*400/3)^{40} 2^{273} <= 2^{1024}` is exactly equivalent to the first
endpoint (after taking logarithms and multiplying by `40`:
`log2(400/3) <= 711/40`). The second form
`(20*400^2)^5 2^8 <= 2^{409}` is true but **strictly weaker** than the
second endpoint: it is equivalent to `400^10 <= 2^{401}/20^5`, whereas
the endpoint is exactly `400^10 <= 3^5 2^{371}`, and
`2^{401}/20^5 > 3^5 2^{371}` (checked exactly in my verifier block D).
The exact form `400^10 <= 3^5 2^{371}` holds with about 292 bits to
spare.

### 2.2 Repair 2: the tier thresholds

Applied: the "exactly where the Chernoff budgets close" sentence is
replaced by the computed thresholds. I re-checked every displayed fact
exactly:

* tier-B duplicate line `-(317/5000)L + 2 log2 L + 8 <= -10` fails at
  `L = 572` and holds at `L = 573` (`L^{10000} 2^{90000} <= 2^{317L}`);
* tier-B gap endpoint `(6L^2)^{20} 2^{29} <= 2^{20ML}`, `M = 209/4000`,
  fails at `L = 409` and holds at `L = 410`;
* exact `m q2` (`m = 60L Kguard`, `q2 = P(Bin(L,29/300) > ceil(23L/100))`)
  is `2^{-10.1743}` at `L = 400`, is `2^{-9.9596}` at `403` and
  `2^{-9.7146}` at `404` (both above `2^{-10}`), and `2^{-10.9942}` at
  `405`.

The note also correctly changed `q2` from a "two-binomial convolution" to
the single binomial `Bin(L,29/300)`; `q1` is the two-binomial law. I
checked the per-position mismatch probabilities exactly (my verifier
block H): same window `2(1/20)(19/20) + (1/20)^2(2/3) = 29/300`, and
different windows `1 - [2(19/20)(1/20)(1/3) + (1/20)^2(2/9)] = 871/900`.

### 2.3 Repair 3: the Holder/BC direction (decided)

At `58a3c657` the next note's display was changed from
`BC_s(fine) <= BC_s(coarse)` to `BC_s(fine) >= BC_s(coarse)`, following
the audit's Sec. 4 text. At `d6c885b` it was changed back to
`BC_s(fine) <= BC_s(coarse)` with "Holder per group: coarse-graining
increases ...". **The final note (and `d6c885b`) is right; the audit's
display is reversed.**

Proof: with `BC_s(P,Q) = sum_y P(y)^{1-s} Q(y)^s` and a grouping `g`,
`sum_{i in g} p_i^{1-s} q_i^s <= (sum_{i in g} p_i)^{1-s}
(sum_{i in g} q_i)^s` is Holder with exponents `1/(1-s)` and `1/s`.
Summing over groups gives `BC_s(fine) <= BC_s(coarse)`, hence
`C(coarse) <= C(fine)`. Counterexample: `P = (1,0)`, `Q = (0,1)`,
`s = 1/2`: fine `0`, constant coarse graining `1`. The audit's own
parenthetical ("coarse-graining increases `sum P^s Q^{1-s}`") and its
own example agree with `<=`, not with its displayed `>=`. My verifier
block A checks Cauchy-Schwarz (`s = 1/2`) and Holder for `s = 1/3, 2/3`
exactly on integer vectors and groupings, plus the counterexample.

Consequence: the repair as requested was applied **incorrectly** at
`58a3c657` and corrected only at `d6c885b`. The final note's statement
that the four repairs are applied "with no new claim" is true of the
branch at `e5a018c8` for the conclusions, but the repair history is two
commits, not one, and the Holder repair at `58a3c657` was the wrong
direction.

### 2.4 Repair 4: the verifier

Applied: `f10^20 <= 2^29` (I confirm `f10(s=1) = 2.699... <=
2^{29/20} = 2.732...`; the old `f10^5 <= 2^29` tested `2^{29/5}`), the
displayed uniqueness constants `87` (tier B) and `231` (tier C), the
sharp pre-seed endpoints, and the repeated-`u` loop replaced by the
endpoint `4*3 >= 3*4` plus monotonicity (`4u - 3(u+1) = u - 3 >= 0`).
The repaired next verifier runs and ends
`r2-low-distance-next checks passed (171 exact checks + labelled Monte
Carlo)` (about 3 s here). The drop `2169 -> 171` is accounted for:
`-1996` from the loop, `-2` because two two-check `budget()` calls became
two single checks, plus the `f10`/uniqueness edits with unchanged counts.

### 2.5 No new claims

The `58a3c657` diff changes displays, the tier remark, one header forward
reference, and the verifier. No constant, home class or branch conclusion
is strengthened. Two remarks: the header reference says the final note
proves `(LOW-D-FL)` "for the `m >= 2` block alternatives", which
**understates** the final note (Lemma 4.3 and Theorem 4.4 cover `m = 1`
too); and the tier remark now states new computed facts, all of which are
true (Sec. 2.2).

## 3. Item 2: the sharp duplicate tail and tier B at `L = 410`

### 3.1 Theorem 3.2

I re-derived the proof. `k' = k_L + 1`, `alpha' = k'/L` satisfies
`alpha' >= alpha0 + 1/L` (`alpha0 = 23/100`; equality is possible when
`23L/100` is an integer, where the note prints `>`), `alpha' < 24/100`
for `L >= 410`, and `alpha'(1-alpha') > 437/2500`.

* Single term: Robbins' bounds give
  `P(X=k') <= exp(-L D(alpha'||p))/sqrt(2 pi L alpha'(1-alpha')) e^{1/(12L)}`;
  the `e^{1/(12k'+1)}`, `e^{1/(12(L-k')+1)}` factors of the denominator
  factorials are `> 1` and are dropped, and `k' < L` for `L >= 410`.
  `2*3*437/2500 > 1` gives half a log, and `e^{1/(12L)} <= 2` one bit.
* Divergence: the tangent at `alpha0` has slope
  `ln(alpha0(1-p)/((1-alpha0)p)) = ln(6233/2233) >= 1/2` nat
  (`10*6233^2 >= 28*2233^2`), and
  `D(alpha0||p)/ln2 = (23/100)log2(69/29) + (77/100)log2(231/271)
  >= 1027/10000 >= 1/10` using `69^4 >= 32*29^4` and
  `271^{25} <= 64*231^{25}`. The extra term is at least
  `(1/L)(1/2)` nats, i.e. `1/(2 ln 2) >= 5/7` bits after multiplying by
  `L` (`ln 2 <= 7/10`).
* Geometric tail: the ratio is decreasing in `j`, so
  `rho < (77/23)(29/271) = 2233/6233`, and `1/(1-rho) <= 6233/4000 <= 2`.
* `m`: `log2 m <= L/25 + 2 log2 L + log2 180 <= L/25 + 2 log2 L + 8`.

Collecting gives `log2(m q2) <= -(3/50)L + (3/2)log2 L + 65/7`; at
`L = 600` this is `-36 + 15 + 65/7 = -11.71 <= -9`, and the right side is
decreasing for `L >= 600` since
`(3/2)log2(1+1/L) <= (3/2)(3/(2L)) <= 9/2400 < 3/50`. The finite range
`410 <= L <= 599` is the exact integer inequality
`[sum_{j>k_L} C(L,j) 29^j 271^{L-j}] * m * 2^9 <= 300^L`; my verifier
re-checks all 190 values independently, all pass. So Theorem 3.2 is
correct.

### 3.2 Theorem 3.4

The tier table changes only tier B (`L0: 1000 -> 410`, duplicate budget
`2^{-10} -> 2^{-9}`); tier A shrinks to `400 <= L < 410`, a sub-range of
the audited tier A, and tier C is unchanged. I re-checked at `L0 = 410`:

* the five displayed budget lines (product factor, pre-seed,
  misassignment, `M2`, `h q1`) with `log2 410 <= 9` and the increment
  `c > 3a/(2*410)`;
* uniqueness `(29/100 - 2*101/1000)*410 - 1 = 877/25 > 0`, the increment,
  and `theta^2 L + theta = 4.283... >= 2`;
* the gap `eps` endpoint `((6*410^2)^{20} 2^{29})^{200} <= 2^{209*410}`,
  the range endpoint `((300*410^2)^5 64)^{10} <= 2^{6314}` and the TV
  endpoint `(((9*410^2)/theta*1000)^5 64)^{10} <= 2^{5494}`;
* `3tau` margin `400000*410 >= 900*200^2`, `m'` chain
  `400000^4 202^3 <= 6^4 150^3 (10^8)^3`, `C0 c_B/10^8 = 40/21 >= 1`,
  `c_q = 2*10^8*(4/3)*52500 = 1.4*10^13`;
* the DEC total `6/1000 + 1/512 < 1/48` and, with purity `3/256`,
  the per-block complete failure `< 1/24`.

All hold. `R2_open'` is the exact complement and the newly covered set
`{410 <= L < 1000, 29L/100 - 1 <= dmin < 8L/25 - 1}` is correct. Minor
display: the home class `H'` in Theorem 3.4 is written as a union of
`dmin` conditions without the `S in R2` qualifier; the branch guards
supply it.

## 4. Item 3: `(LOW-D-FL)` with `c_D = 3/16`

I re-derived the three ingredients.

* **Lemma 4.1 (mgf).** Given the start, `Z_i = 1{Y_i=u, Y_{i+d}=v}` shares
  a position only with `Z_{i+-d}`, so colouring by
  `floor((i-1)/d) mod 2` makes each class independent; Hoeffding gives
  `N s^2/8` over the two classes. The conditional mean `mu` has range
  `< N` (`3248N/3600`), giving `N^2 s^2/8`. Hence `A = (N+N^2)/8`. The
  argument is symmetric in `s -> -s`.
* **Lemma 4.2 (mean).** Averaging `K(u|.)K(v|.)` over the uniform start
  and `N` positions and expanding gives
  `N[(1/60)^2 + (lambda/60)(freq_u + freq_v) + lambda^2 freq_{u,v,d}]`.
* **Lemma 4.3 (separation).** The `F_L` counts `(C,G) = 1` at `d = 1`,
  `(T,C) = 1` at `d = L-2`, `(C,C) = 0` for `d < L` are correct, and so is
  the block count list. I checked the case analysis: `(C,G)` forces
  `b_i >= L-2`; `(T,C)` then forces `a_i = L-3`; `(C,C)` forces
  `b_i >= L-1`; `sum b_i = m(L-1)` forces all blocks `(L-3,L-1)`, so
  `T = F_L^m` is imprimitive, contradicting `T in C_506`.
* **Theorem 4.4.** With letter frequencies equal,
  `Delta = N lambda^2 |freq diff|`, and `|m c_F - c_T|/(2Lm) >= 1/h_T`;
  `C >= Delta^2/(16A) >= lambda^4/(4h_T^2)`, and
  `lambda^4/4 = 9604/50625 >= 3/16` (`9604*16 = 153664 >= 151875`).

Finite corroboration in my verifier: for `m = 1` I checked **every**
`a != L-3` at `L = 6..40, 50, 400` with the correct condition
`count_S != count_T` (all separated), plus sampled `m = 2` blocks at
`L = 27, 50`. The audited verifier's `m = 1` condition
`cs != ct or 2cs != ct` is logically too weak (it accepts `cs = ct = 1`),
although no checked instance actually fails. So `(LOW-D-FL)` is proved.

## 5. Item 4: the partial `(LOW-D)`/`(LOW-D-C1)` results

**Theorem 5.2.** Checked: for equal lengths the frequency quantisation is
`1/h`; the three statistics give
`C >= lambda^2/(4h^2)`, `lambda^4/(4h^2)`, `lambda^6/(4h^2)` with
`lambda^2/4 = 49/225 >= 1/5`, `lambda^4/4 >= 3/16`,
`lambda^6/4 = 1882384/11390625 >= 1/7`. The pattern-size-`k` mgf
(`k(k-1)`-degree dependency, `(k(k-1)+1)`-colouring, `A <= N^2/4`) and
the mean expansion over subsets `J` are correct; cancellation of the
`|J| <= 2` terms in the triple case needs exactly the letter and
lag-pair equality assumed by the case order. The Holder direction used
for `C(fine) >= C(coarse)` is the correct one (Sec. 2.3).

**Corollary 5.3.** Correct: the minimum of the three constants is `1/7`,
and the residual case (all letter, lag-pair and triple-offset frequencies
equal) is explicitly left open.

**Unequal lengths.** The lcm remark is correct and I checked its key step:
a nonzero difference is `|c_S h_T - c_T h_S|/(h_S h_T)`, and the numerator
is divisible by `gcd(h_S,h_T)`, so the difference is `>= 1/lcm`. Hence
`C >= const/lcm^2`, which gives `c_D/h_T^2` exactly when
`h_S/gcd(h_S,h_T)` is bounded. The note says exactly this and neither
proves nor refutes the general case.

**Residual honesty.** The note states `(LOW-D)` and `(LOW-D-C1)` remain
open, names the residual marginal-equality case, and claims no
counterexample; the abandoned exhaustive search is recorded as a failed
approach, not evidence. Correct.

## 6. Item 5: `(LOW-ML'-ALG)`

* **Honestly open.** The note says "open - neither proved nor refuted",
  gives no impossibility, and explicitly says failed constructions are
  not lower bounds. The trivial-verifier packaging is correctly said to
  satisfy the probability clauses only conditionally and to violate the
  `O(nL)` work clause. Correct.
* **Running times.** `sum_{h<=Bcap} 4^h <= (4/3)4^{Bcap}` words, each
  `O(n h L)`, gives `O(4^{Bcap} n Bcap L)`; at certified `(C1)` length
  `h` this is `O(4^h n h L)`. Both are correct (naive evaluation of
  `ell_n`).
* **P3 decoder.** The bounded-defect note gives, for fixed `Q`,
  `O_Q(nL+L)` work and error `2^-t` at `n >= C_Q h^4 t/L` for genomes with
  at most `Q` non-background positions. `F_L` has exactly 4 non-`A`
  positions and `h = 2L`, so `Q = 4` applies at `C_4 h^4 t/L = 16 C_4 L^3 t`,
  which is `C_4/c_B` times the `X5(2)` lower bound `16 c_B L^3 t` at
  `B = h`. Competitive at constant factor, `O(nL)` for fixed `Q`, decoder
  only, no certificate. Correct.
* **Obstructions.** (a) The nearest-distance collapse is exact:
  `dmin(F_L) = 2` and `sum delta = 1` (Proposition 4.2 of the residual
  note). (b) All-lag GoF: one lag `Theta(nL)`, all lags naively
  `Theta(nL^2)`, FFT `Theta(nL log L)` per read set, and pair enumeration
  has `Theta(L^2)` expected pairs per read under `F_L`. (c) Universal
  exact ML has `sum_{h<=Bcap} 4^h` candidates at `O(nhL)` each; no
  `O(nL)` shortcut is known. These are obstruction statements, not lower
  bounds, and the note labels them so.
* **Two repairs.** In (b), the text says "by Chernoff `#C >= L/30`
  w.h.p.", but under `F_L` the mean number of `C` per read is
  `L/60 + 14/15`, so `#C >= L/30` is a factor-two upper-tail event with
  exponentially small probability, not w.h.p. The true statement is
  `#C >= L/100` w.h.p. (lower tail), which still gives `Theta(L^2)`
  pairs and the same abstention conclusion. The "signal-to-noise per
  read `Theta(1/(L^3 h^2))`" is a heuristic, not an exact computation;
  the exact statements next to it (variance `Theta(L^3)`, `Theta(L^2)`
  expected pairs, FFT cost) are correct.

## 7. Item 6: the audited verifier

`python3 verify_506_r2_low_distance_final.py` runs in about 1.2 s and
ends `r2-low-distance-final checks passed (1206 exact checks + labelled
Monte Carlo)`. Every proof-related check uses `int`/`Fraction`; the only
floating-point checks are the two Monte Carlo sanity checks
`kl > 0 and best > 0`, and block H is labelled corroboration. The block C
exact tail over `410..599` uses integer binomial sums, and block B
reproduces the thresholds exactly. Findings:

* the `m = 1` lag check uses `cs != ct or 2*cs != ct`, which would accept
  `cs = ct = 1` (no separation); I re-ran the census with `cs != ct` and
  all instances do separate, so this is a verifier weakness, not a false
  mathematical claim;
* three `check(True, ...)` executions (one line inside a three-iteration
  loop);
* the `1206` count includes the two Monte Carlo checks, so "1206 exact
  checks" is off by two;
* the repaired next verifier's second pre-seed integer form is true but
  does not encode the displayed endpoint (Sec. 2.1);
* the uniqueness and `f10` checks now test the displayed constants.

None of the checks is false.

## 8. Item 7: merge safety

The audited branch is three commits on the current tip:
`git merge-base origin/optimal-noisy e5a018c8 = 4bd54f3` (the tip),
`git rev-list --count origin/optimal-noisy..e5a018c8 = 3`,
`git log origin/optimal-noisy..e5a018c8 | grep -c 'Merge pull request' = 0`,
and `git merge-tree --write-tree origin/optimal-noisy e5a018c8` exits `0`
with no conflicts (fast-forward). PASS.

## 9. Repairs requested (all non-blocking)

1. Holder: keep `BC_s(fine) <= BC_s(coarse)` (the `d6c885b` form) and do
   not restore the audit's `>=`.
2. Next note Sec. 2.1: the second constant is `6 + 8/5 - log2 3 =
   6.015...`, not `6.34`; the next verifier's second integer form should
   be the endpoint form `400^10 <= 3^5 2^{371}`.
3. Theorem 3.2: write `alpha' >= alpha0 + 1/L` (equality is possible).
4. `(LOW-ML'-ALG)` obstruction text: replace `#C >= L/30` by a true
   lower-tail constant (`#C >= L/100`) and label the SNR figure as
   heuristic.
5. Final verifier: use `count_S != count_T` in the `m = 1` block, drop or
   justify the `check(True)` lines, and say "1204 exact checks + 2
   labelled Monte Carlo sanity checks" (or keep the count but say it
   includes them).
6. Next note header: the final note covers all block alternatives
   (`m = 1` included), not only `m >= 2`.

## Ledger

* **Question.** Independently audit the R2 low-distance final note and its
  verifier: the four repairs from the next-note audit (Holder direction
  decided), the sharp `q2` tail and tier B at `L >= 410`, `(LOW-D-FL)`
  with `c_D = 3/16`, the partial `(LOW-D)`/`(LOW-D-C1)` results and their
  residual, `(LOW-ML'-ALG)` honesty and running times, the verifier, and
  merge safety.
* **Result.** No mathematical error found. Item verdicts: 1 PASS with one
  repair (Holder was applied reversed at `58a3c657`, corrected at
  `d6c885b`; the final note's `BC_fine <= BC_coarse` is correct); 2 PASS;
  3 PASS; 4 PASS; 5 PASS with two text repairs; 6 PASS with minor verifier
  repairs; 7 PASS.
* **Epistemic class.** Independent audit: analytic re-derivations
  conditional on the audited imports at their repaired scopes, exact
  finite computations in my 5021-check verifier, and separate runs of the
  audited and repaired verifiers. No Lean, no lower bound, no milestone
  completion.
* **Assumptions.** `#506` scope lock; exactly `epsilon = 1/20`;
  Definition P/V (audited); `X5(2)` with `c_B = 1/52500`; `X5(3)`;
  `X2'(c)`; `Clust` Lemma 5.2 (audited); `LenCert` at `L >= 2^40`,
  `h <= L^2`; P3 at fixed `Q` (source fact, audited); Robbins' Stirling
  bounds as quoted analytic input.
* **Evidence.** The re-derivations in Secs. 2-6;
  [verify_506_r2_low_distance_final_audit.py](verify_506_r2_low_distance_final_audit.py)
  (5021 exact checks, no Monte Carlo); the audited
  `verify_506_r2_low_distance_final.py` (1206 checks + labelled Monte
  Carlo) and the repaired `verify_506_r2_low_distance_next.py` (171
  checks + labelled Monte Carlo), both run separately; the notes cited in
  the header.
* **Failed approaches.** Trusting the audit's displayed Holder direction
  (it contradicts its own example). Trusting the audited verifier's
  `m = 1` disjunct (too weak; the census was rerun with count equality).
  Reading `6.34` as the sharp second pruning constant (it is `6.015`).
  Reading the next verifier's second pre-seed integer form as the endpoint
  (it is weaker).
* **Recommended next packet.** (i) The `(LOW-D)` residual: equal-length
  pairs agreeing in all `<=3`-position frequencies, and unequal lengths
  with unbounded `h_S/gcd`. (ii) `F_L` mismatch rivals: remove Lemma
  5.4's `L^{-2}` loss or exhibit a rival. (iii) `(LOW-D-C1)` residual.
  (iv) `(LOW-ML'-ALG)`: an `O(nL)` certificate for the P3 `F_L` decoder
  with (P-sound), or a hardness result. (v) Tier C below `4000` and tier
  B at `400 <= L < 410`.
* **Branch and commit.** `research/506-s49-r2l3audit-20261212`, based on
  `origin/optimal-noisy` at `4bd54f36`; this note and its verifier are
  committed on the branch (signed commits). Not merged; pushed to origin.
