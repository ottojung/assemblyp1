# Independent audit of the R1 adaptive-refinement note before merge into `optimal-noisy` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-r1nextaudit-20261213`, based on
`origin/research/506-s50-r1next-20261213` at `6544e3ed` (unaudited;
itself based on `origin/optimal-noisy` at `523ece11`, which includes the
audited R1 anchored-profile note and its audit). The audited packet is
[`x10-cand3-r1-next-506.md`](x10-cand3-r1-next-506.md) with verifier
[`verify_506_x10_cand3_r1_next.py`](verify_506_x10_cand3_r1_next.py).
**This audit wrote none of it.** Headline: Theorem ADAPT survives
independent checking. The class `ADAPT-UC(J,K)` is precise and, within
its two defining constraints (first pass is the uniform-`C` top-`K`
vote, second pass outputs a shortlisted lag), maximally strong: the
second pass is arbitrary, the anchor is gratis, all `n0` reads are used
and every tie-break is allowed. It covers route (a) exactly (`K = 1` is
`UC(J)`) and only a delimited two-pass shortlist form of route (b),
which the note itself states in Sections 0.2 and 6. My own exact
recomputation confirms the weighted moments, the `>= 7/8` good event,
the conditional signal-to-noise bound `<= 1/8` for every lag of the
`10K` subfamily, the Berry–Esseen step and the Markov shortlist step
`275/384` (exactly `165/256` at `K = 1`). `L0` covers every threshold
use, the two mirror truths lie in `R1` at the slice `B = L`, and failure
there at `u = 3` refutes `(P-complete)` for the class. Two minor repairs
are recorded and applied as separate signed commits: **R-B1** the finite
`[C]` check covers only `S`'s `C`-set, not the mirror's; **R-B2** the
title parenthetical equates `ADAPT-UC` with route (b). No headline
bound, no `L0` term and no open-set statement changes. No general
word-RAM lower bound is claimed, and no milestone completion.

Companion finite verifier (this audit's own, independent):
[`verify_506_x10_cand3_r1_next_audit.py`](verify_506_x10_cand3_r1_next_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness;
exhaustive or deterministic checks labelled finite evidence for the
listed instances only). 192 checks.

## 0. Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | Imports vs merged R1 note/audit, remainder/audit, composition3 | PASS (§1) |
| 2 | Class definition precise; not a straw man; covers route (a) and route (b) as the R1 audit described it | PASS with repair (R-B2; route (b) only in the stated two-pass shortlist form) |
| 3 | Weighted per-read moments; Cauchy–Schwarz and Chernoff steps; constants | PASS (§3) |
| 4 | Conditional SNR `<= 1/8` and `P(G) >= 7/8` for every lag in the `10K` subfamily | PASS (§4) |
| 5 | Berry–Esseen step; per-lag beat probability `91/256` | PASS (§4) |
| 6 | Markov shortlist step `275/384` (and `165/256` at `K = 1`) | PASS (§5, exact recomputation) |
| 7 | `L0` enough at every step where it is used | PASS (§6) |
| 8 | Mirrors inside `R1` at the slice; refuting there refutes `(P-complete)` | PASS with repair (R-B1, finite evidence only; the proof is general) |
| 9 | Status honesty: class obstruction, not a lower bound for all `O(nL)` algorithms | PASS (§8) |

**Merge recommendation:** merge the note with Theorem ADAPT as stated,
after applying R-B1 and R-B2. No mathematical statement changes.

## 1. Imports and interface (Item 1: PASS)

Checked against composition3-promise §1/§1.2/§3.2 (Definition P/V,
`C_506`, `N*`), the merged repaired
[x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) and its
[audit](x10-cand3-remainder-audit-506.md), the merged
[x10-cand3-r1-506.md](x10-cand3-r1-506.md) and its
[audit](x10-cand3-r1-audit-506.md), and
[x10-cand3rest-506.md](x10-cand3rest-506.md) at its repaired scope:

- (I-P) Definition P `(P-complete)`/`(P-sound)`, Definition V, `C_506`,
  `N*`: quoted correctly (composition3-promise §3.2 for Definition P/V,
  §1.2 for `N*`). `(P-complete)` requires success `>= 1 - 2^-u` for every
  `u >= 3`, every `B >= |S|` and every `n >= N_q` with
  `N_q <= c_q N*`; the note uses exactly this quantifier at `B = L`,
  `u = 3`.
- (I-NUP) `N*(L,L,delta) <= 15000 L(t + ln L)`, `t = log2(1/delta)`:
  matches `full-read-nstar-sharp-506.md` §0/§7 (`14000` rounded up to
  `15000`), audited.
- (I-C3) Lemma 4.1 mean formula, Corollary 4.2 `P(g) <= 6`, Lemma 4.3
  `N_3(g) = 1` iff `g` is a rotation of `S`: I re-read the statements in
  x10-cand3rest §4.1–§4.2. Lemma 4.1 is for any truth with `|C_S| = 3`
  and `g` with three distinct offsets; Corollary 4.2 and Lemma 4.3 are
  for `S in C_506^AC` primitive `A`-else three-`C`. Both mirror truths
  are `A`-else three-`C` and primitive (§7 below). One pedantic scope
  point, not a defect: Lemma 4.1/Corollary 4.2 are phrased for distinct
  offsets and (I-VAR) for distinct *positive* offsets, while the note
  uses `{0,9,9+a}` containing `0`. `F_g` depends only on the rotation
  class of the offset set, so translating by `+1` gives
  `{1,10,10+a}` with the same `F_g`; the imported hypotheses are met by
  translation invariance of the read law.
- (I-VAR) `Var(F_g) <= 500 L`, hence `Var(F_g ± F_h) <= 2000 L`: used
  for both `F_a` and `F_a*` and for their difference
  (`Var(X-Y) <= 2VarX + 2VarY`). Correct.
- (I-REM) `R1` definition and `Pk`: `R1` is the primitive `A`-else
  three-`C` family with `L > L1 = 5000` and cyclic gaps
  `(x,a,L-x-a)`, `1 <= x <= B0 = 2000`, `B0 < a, L-x-a < L-B0`; the
  remainder note proves `R_rem = R1 ∪ R0` and that `R1` members have
  `Pk = {x}`. The note's mirror pair meets this (§7).
- (I-R1) The R1 note's slot logic and its open set: the audit's §7
  confirms that an obstruction at `B = L`, `u = 3` refutes
  `(P-complete)`. The note quotes this correctly.
- Standard theorems: (S1) Berry–Esseen with constant `1`, (S3)
  `Phi(-1/8) >= 7/16`, Chebyshev, Markov, Cauchy–Schwarz, and the
  inline Chernoff/MGF argument. Each is used in its elementary form; I
  rechecked every constant in §3–§4 below. No unaudited premise is used.

## 2. The class definition (Item 2: PASS with repair R-B2)

**Precision.** `ADAPT-UC(J,K)` is fully specified: fixed integers
`J,K >= 1`; anchor `x = 9`; per read one `O(L)` scan listing
`C_r = {t : y_t = C}` and `A_r = {t : y_t = y_{t+9} = C}`; for each
`t in A_r`, `J` independent uniform draws `S` from `C_r` (estimator
coins, independent across anchors/reads/draws), a draw voting for lag
`a = S-(t+9) mod L`; `Cnt(a)` the total; shortlist the `K` largest
(any tie-break); stage 2 arbitrary with output in the shortlist. The
randomness, the tie-break freedom and the output constraint are all
explicit. The cost statement (`O(nL)` for fixed `(J,K)` for the natural
exact-refinement instance) is correct: one scan plus `J|A_r| <= JL`
draws per read, and `O(KL)` per read for stage 2 with `K` fixed.

**Not a straw man, within its form.** Stage 2 is arbitrary (any
computation, reuse of reads, randomized), all `n0` reads are used in
stage 1, all anchors are enumerated, the anchor is gratis and every
tie-break is allowed. Giving the anchor gratis and allowing arbitrary
in-shortlist stage 2 only strengthen the estimator, so the obstruction
is stronger than needed. A member that ignores the gratis anchor is
still in the class, so length-blind procedures are covered a fortiori
when they are of this form.

**Route (a): covered exactly.** `K = 1` makes the shortlist a single
lag and stage 2 trivial: `UC(J)` is precisely "sample the third position
uniformly among the read's observed `C` positions, `J` draws per
anchor, argmax vote", which is the uniform-`C` variant listed as open in
the R1 note §0.3(a) and in the R1 audit §2 ("uniform-`C` sparse
sampling").

**Route (b): covered only in a delimited form.** The R1 audit §2
describes route (b) broadly: "adaptive/data-dependent refinement: e.g. a
coarse-to-fine lag search whose later sampling distribution depends on
earlier reads, or data-dependent block partitions". `ADAPT-UC(J,K)` is
the sub-route in which (i) the first pass is the uniform-`C` vote over
all `n0` reads with a fixed `J`, (ii) the shortlist is top-`K` by that
vote, and (iii) the second pass must output a shortlisted lag. The note
states exactly this restriction in §0.2 (items 1–4: `n1 < n0`, growing
`K(L)`, non-top-`K` first-pass rules, output outside the shortlist) and
§6. So the class is not a straw man for the form it names, but it is not
the whole of route (b) as loosely described; the remaining subcases stay
open. The only wording defect is the title parenthetical
"(ADAPT-UC, route (b))", which equates the class with the whole route;
repair R-B2 qualifies it. The body already says "Route (b) in the form
`ADAPT-UC(J,K)` fails" (ledger) and lists the rest as open.

## 3. Weighted per-read moments (Item 3: PASS)

At the slice `h = L` a read covers every truth position once, so given
its rotation the indicators are independent Bernoulli with three
parameters `x0 = 19/20` and `L-3` parameters `y0 = 1/60`. I recomputed:

- `mu_C = E|C_r| = 3x0 + (L-3)y0 = L/60 + 14/5` (exact identity).
- **Chernoff (Lemma W(iii)).** For `t > 0`,
  `P(|C_r| <= mu_C/2) <= e^{t mu_C/2} E[e^{-t|C_r|}]`
  (Markov) and `E[e^{-t|C_r|}] = prod_i(1-p_i+p_i e^{-t})
  <= exp(-(1-e^{-t})mu_C)`. At `t = ln 2` the exponent is
  `-(1/2-(ln 2)/2) mu_C <= -(3/20) mu_C` using `ln 2 < 7/10`
  (my verifier checks `ln 2` by the Taylor series
  `sum_{k>=1} 1/(k 2^k)` truncated at `k = 10` plus the rational tail
  `(1/11)2^-10`, giving a value `< 7/10`). Hence
  `P <= exp(-3mu_C/20) <= exp(-L/400)` since `mu_C >= L/60`.
- **Lemma W(i).** `E[W_r] <= 2/mu_C + P(|C_r| < mu_C/2) <= 120/L +
  exp(-L/400) <= 121/L`, using `exp(-L/400) <= 1/L` (from
  `L/400 >= 2 ln L`, `ln L <= 2 sqrt L`, `sqrt L >= 1600`).
- **Lemma W(ii).** `Var(W_r) <= E[(W_r-1/mu_C)^2]`; on
  `{|C_r| >= mu_C/2}`, `(W-1/mu)^2 <= 4(mu-|C|)^2/mu^4`, so the
  expectation is `<= 4 Var(|C_r|)/mu^4 <= L/mu^4 <= 12960000/L^3`
  (using `Var(|C_r|) <= L/4`, `mu^4 >= L^4/60^4`, `60^4 = 12960000`);
  on the complement `(W-1/mu)^2 <= 4` and the probability is
  `<= exp(-L/400) <= 1/L^3` (`L/400 >= 3 ln L`, `sqrt L >= 2400`).
  Sum `12960004/L^3`.
- **Lemma H.** `E[H] = Cov(F_a-F_a*, W_r) + E[F_a-F_a*] E[W_r]`;
  `|Cov| <= sqrt(2000L * 12960004/L^3) = sqrt(25920008000)/L <=
  161000/L` (`161000^2 = 25921000000 >= 25920008000`);
  `|E diff| <= 3038/3375 < 1`; `E[W] <= 121/L`. Total `<= 161121/L`.
- **Lemma VarH/G.** On `{|C_r| >= mu_C/2}`, `W <= 120/L`:
  `E[H^2 1_good] <= (14400/L^2)(2000L+1) <= 28814400/L`; complement
  `<= 1/L`; so `Var(H) <= 28814401/L <= 30000000/L`
  (`14400*2001 = 28814400`). For `G`: Cauchy–Schwarz on
  `F_a = sqrt(F_a W_r) sqrt(F_a |C_r|)` gives
  `(E F_a)^2 <= E[F_a W_r] E[F_a |C_r|] <= E[F_a W_r] L E[F_a]`, hence
  `E[F_a W_r] >= E[F_a]/L >= 1/216000`; adding the `a*` term,
  `E[G] >= 1/108000`.

All constants check; the `1/|C_r|` weighting is fully accounted for.

## 4. Good events, conditional SNR, beat probability (Items 4–5: PASS)

For each `a` in `A' = {4000,...,4000+M'-1}`, `M' = 10K`, define
`G_W: sum_r W_r <= 242 n0/L`, `G_G(a): sum_r G_{a,r} >= n0/216000`,
`G_H(a): |sum_r H_{a,r} - E sum_r H_{a,r}| <= D_H`,
`D_H^2 = n0/(256*432000*J)`, and `G` their intersection.

- **Chebyshev for `G_W`:** `Var(sum W) <= n0 E[W] <= 121 n0/L`, the
  threshold deviation is `>= 121 n0/L`, so
  `P(G_W^c) <= (121 n0/L)/(121 n0/L)^2 = L/(121 n0) <= 1/363`
  (`n0 >= 3L`).
- **Chebyshev for `G_G(a)`:** `Var(G) <= E[G^2] <= 2E[G] <= 4`
  (`G in [0,2]`), `E sum G >= n0/108000`, deviation `>= n0/216000`:
  `P <= 4 n0/(n0/216000)^2 = 4*216000^2/n0 = 186624000000/n0
  <= 62208000000/L`.
- **Chebyshev for `G_H(a)`:** `P <= n0(30000000/L)/D_H^2
  = 30000000*256*432000*J/L = 3317760000000000 J/L`.
- **Union bound:** over `M' = 10K` lags,
  `10K(62208000000 + 3317760000000000 J)/L <= 10/160 = 1/16`
  once `L >= 160K(62208000000 + 3317760000000000 J)`. Hence
  `P(G^c) <= 1/363 + 1/16 = 379/5808 < 1/8`, i.e. `P(G) >= 7/8`.
- **Conditional variance on `G`:**
  `sigma_a^2 = J sum_r (G_{a,r} - R_{a,r}) >= J(n0/216000 -
  242 n0/L) >= J n0/432000` when `242/L <= 1/432000`
  (`L >= 242*432000 = 104544000`). Then
  `sigma_a >= 64` since `J n0/432000 >= 3*10^9/432000 > 4096`
  (`432000*4096 = 1769472000`).
- **Conditional mean on `G`:**
  `|mu_a| <= J(n0*161121/L + D_H)`.
  - Second term: `J D_H = sqrt(J n0/432000)/16 <= sigma_a/16`.
  - First term: `J n0 161121/L / sigma_a
    <= 161121 sqrt(432000) sqrt(J n0)/L
    <= 212035236 sqrt(J C_s)/L^{1/4}`, using
    `n0 <= (4/3)C_s L(3+ln L)`, `3+ln L <= 3 sqrt L` (`L >= 9`),
    so `sqrt(J n0) <= 2 sqrt(J C_s) L^{3/4}`, and `sqrt(432000) <= 658`.
    With `L >= 10^40 (J C_s)^2`, this is
    `<= 212035236/10^10 <= 1/16` (indeed
    `(16*212035236)^4 <= 10^40`).
  Hence `|mu_a|/sigma_a <= 1/16 + 1/16 = 1/8` on `G`, for **every**
  `a in A'`.
- **Berry–Esseen:** given `Y`, `D_a - mu_a` is a sum of independent
  centred summands with `|xi - mu| <= 2`, so `sum rho_i <= 2 sigma_a^2`
  and the error is `<= 2/sigma_a <= 1/32`. Therefore
  `P(D_a <= 0 | Y) <= Phi(-mu_a/sigma_a) + 1/32 <= Phi(1/8) + 1/32
  <= 9/16 + 1/32 = 19/32`, i.e. `P(D_a > 0 | Y) >= 13/32` on `G`.
  Unconditioning, `P(D_a > 0) >= (7/8)(13/32) = 91/256`.

The mirror argument under `S'` is identical with `a* := c0`; the
per-read bounds are truth-independent and the mean formula is applied
with `N_3(c0) = 1`, `N_3(a) = 0` for `a in A'` (checked in §7).

## 5. The shortlist Markov step (Item 6: PASS, exact recomputation)

`N_beat = #{a in A' : D_a > 0}`; if `N_beat >= K` then `K` lags have
`Cnt(a) > Cnt(a*)`, so `a*` has rank `> K` and is excluded from the
top-`K` shortlist under every tie-break. Hence
`P(success) <= P(N_beat <= K-1)`. With
`E[N_beat] >= M' 91/256 = 10K*91/256`, Markov on the nonnegative
integer `M'-N_beat` gives

```
P(success) <= E[M'-N_beat]/(M'-K+1)
           <= 10K*(165/256)/(9K+1)
           = 1650K/(256(9K+1)).
```

Cross-multiplying against `275/384`:
`1650K*384 = 633600K` and `275*256*(9K+1) = 633600K + 70400`, so the
inequality holds strictly for every `K >= 1` (my verifier sweeps
`K = 1..10000` and the algebraic identity is exact for all `K`). At
`K = 1` the value is `1650/2560 = 165/256`. Also
`P(N_beat >= K) >= 1 - 275/384 = 109/384 > 1/8`, which is the note's
"at least `K` lags beat the spike with probability `> 1/8`" claim. All
correct.

## 6. `L0` sufficiency (Item 7: PASS)

Every lower bound on `L` used in the proof, and where it comes from in
`L0 = max{10^9, 8000+10K, 160K(62208000000+3317760000000000 J),
10^40 (J C_s)^2}`:

| Use | Threshold needed | Covered by |
|---|---|---|
| `exp(-L/400) <= 1/L` | `sqrt L >= 1600` | `10^9` (`1600^2 = 2560000`) |
| `exp(-L/400) <= 1/L^3` | `sqrt L >= 2400` | `10^9` (`2400^2 = 5760000`) |
| `mu_C >= 1`, `3+lnL <= 3 sqrt L` | `L >= 9` | `10^9` |
| `242/L <= 1/432000` | `L >= 242*432000 = 104544000` | `10^9` |
| `sigma >= 64` | `3L >= 432000*4096` | `10^9` (`3*10^9 >= 1769472000`) |
| `A'` inside `A_9`, `A'` disjoint from `c0`, offsets distinct | `4000+10K-1 < L-2000` and `L-3009 > 4000+10K-1` | `8000+10K` (`L > 7008+10K` suffices) |
| union bound `<= 1/16` | `L >= 160K(A+B)` | the third term |
| ratio `<= 1/16` | `L >= 10^40 (J C_s)^2` | the fourth term |

The `n0` bounds (`n0 >= 3L`, `n0 <= (4/3)C_s L(3+lnL)`) hold for all
`L >= 2`, `C_s >= 1`, as in the remainder note §7 (the ceiling argument).
All the threshold inequalities are monotone in `L`, so the maximum
suffices. My verifier checks them at `L = L0` for
`(C_s,J,K) = (1,1,1), (7,3,5), (1000,17,100), (10^6,1,10^5)`.
Nothing is missing.

## 7. The R1 mirrors and the refutation of `(P-complete)` (Item 8: PASS with repair R-B1)

**Membership.** For `L >= L0`, `c0 = L-3009`, `S = (9,3000,c0)`,
`S' = (9,c0,3000)`: `9 <= B0 = 2000`; `B0 < 3000 < L-B0`; and
`B0 < c0 < L-B0` for `L > 5009` (lower: `c0 > 2000` iff `L > 5009`;
upper: `c0 < L-2000` iff `3009 > 2000`). Both truths are `A`-else
three-`C` words with pairwise distinct gaps for `L > 6009`
(`9, 3000, L-3009` pairwise distinct unless `L in {3018, 6009}`).
Primitivity: a period of an `A`-else word preserves its `C`-set, and a
translation preserving a 3-element set has orbits of size `ord(tau)`
dividing 3; a nontrivial period would force `ord = 3` and the `C`-set to
be a coset of the order-3 subgroup, i.e. all gaps equal, contradicting
distinctness. `Pk = {9}` for both: the directed distances of
`C_S = {0,9,3009}` are `{9, 3000, 3009, L-3000, L-3009, L-9}`, and of
`C_{S'} = {0,9,L-3000}` are `{9, 3000, 3009, L-3000, L-3009, L-9}` (the
same multiset); only 9 is `<= B0`. So both are in `R1` at the slice.

**Anchoring.** With `O = {0,9,9+a}`, `a in A'`: `N_3(a) = 0` (no
`x` with `x+O subset C_S` or `C_{S'}` since the only distance-9 C-pair
is `(0,9)`), and `N_3(a*) = 1` (`a* = 3000` under `S`, `a* = c0` under
`S'`, both realized at `x = 0`). My verifier also recomputes the exact
mean formula against the direct read-law sum at `L = 6010` and
`L = 7000` for both truths and lags `{a*, c0, 4000, 4001}`, and a full
brute-force over all reads at `L = 5`: all agree exactly.

**Slice logic.** At `B = L`, `h <= B` and `h >= L` give `h = L`, and the
estimator gets neither `h` nor `B`. At `u = 3`, `delta = 1/8`. Let a
hypothetical `ADAPT-UC(J,K)` procedure satisfy `(P-complete)` with
constant `c_q`, and set `C_s = max(1, 15000 c_q)`. Then
`n0 = ceil(C_s L(3+ln L)) >= c_q * 15000 L(3+ln L) >= c_q N*(L,L,1/8)
>= N_q(L,L,3)` by (I-NUP), so `(P-complete)` would require success
`>= 1-2^-3 = 7/8` at `n0`. Theorem ADAPT gives success
`<= 275/384 < 7/8` on each of `S, S'` (both in `R1`). Contradiction.
Giving the anchor gratis and fixing `h = L` only strengthen the
estimator, so this also covers length-blind members of the class. The
argument is the audited slice logic of the R1 audit §7, applied to a
different class; it is correct.

**R-B1 (finite check).** §2 writes "no nontrivial shift preserves the
C-set `{0,9,3009}` (checked at the finite instances, verifier [C])"
for both truths, but `C_{S'} = {0,9,L-3000}` is a different set, and
`verify_506_x10_cand3_r1_next.py` checks only `[0,9,3009]`. The general
orbit argument above covers both, so the proof is unaffected; the finite
evidence is just mislabelled. Repair R-B1 extends the verifier to both
`C`-sets and the text accordingly.

## 8. Status honesty (Item 9: PASS)

The note claims a class obstruction only: no general lower bound, no
completeness on `R1`/`R0`/`N_rem`, no milestone completion. §0.2 says
"Everything outside the named class remains exactly as open as in the
audited R1 note Section 0.3" and lists the four uncovered route-(b)
subcases plus route (c); §6 repeats them; the ledger says "No general
lower bound claimed; milestone 2 not achieved". The open set
`R_rem ∪ N_rem` matches the remainder note Theorem 6.2. The title's
"cannot decode R1" is scoped by the subtitle and the status line; R-B2
tightens it.

## 9. Repairs (exact)

Applied as separate signed commits on this branch after the audit
commit.

- **R-B1 (finite `[C]` evidence covers both mirror `C`-sets).** In
  `verify_506_x10_cand3_r1_next.py` block `[C]`, for each
  `L in (10000, 20000)` also check the mirror `C`-set
  `[0, 9, L-3000]`: `Pk = {9}` and no nontrivial shift preserves it.
  In the note §2, replace "the C-set `{0,9,3009}`" by "either mirror
  C-set (`{0,9,3009}` for `S`, `{0,9,L-3000}` for `S'`)"; in §7,
  "C-set non-invariance" by "C-set non-invariance for both mirror
  C-sets"; update the recorded check count.
- **R-B2 (title wording).** Replace the title parenthetical
  "(ADAPT-UC, route (b))" by "(ADAPT-UC, a two-pass shortlist form of
  route (b))". The body already states the exact scope; no claim
  changes.

## 10. Finite verifier

`python3 docs/research/verify_506_x10_cand3_r1_next_audit.py`
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness). It
checks: [A] channel/signal constants, `E|C_r| = L/60+14/5`,
`Var(|C_r|) <= L/4`; [B] `ln 2 < 7/10` by a rational Taylor bracket and
the `sqrt` thresholds `1600^2, 2400^2 <= 10^9`; [C] a tiny-`L`
brute-force over all reads at `L = 5` validating the direct read-law mean
against Lemma 4.1, and the same formula against the direct sum at
`L = 6010, 7000` for both mirror truths with `P(g) <= 6`, `N_3 in
{0,1}`; [D] `R1` membership, `Pk = {9}` and `C`-set non-invariance for
both mirror `C`-sets at `L = 10000, 20000` (exhaustive) and at
`L = 10^9+7, 10^9+8, 2*10^9+3` (candidate shifts, exhaustive because
any invariant shift is a difference of two `C` positions), plus the
`A'` separation inequalities; [E] every Chebyshev/Markov/Cauchy–Schwarz/
Chernoff constant in exact polynomial form; [F] the Markov bound for
`K = 1..10000`, the coefficient identity and `P(N_beat >= K) > 1/8`;
[G] `L0` sufficiency at `L = L0` for four parameter tuples; [H] the
Berry–Esseen fractions. 192 checks.

Recorded output 2026-12-13 (192 checks, all passing):

```
OK: all x10-cand3-r1-next audit checks passed (192 checks)
```

## 11. Ledger

- **Question.** Independent audit of `x10-cand3-r1-next-506.md` at
  `6544e3ed` (Theorem ADAPT on the class `ADAPT-UC(J,K)`, #506
  milestone 2, exactly `eps = 1/20`): is the class precise and not a
  straw man, does it cover routes (a)/(b), are the weighted moments,
  good events, conditional SNR, Berry–Esseen and Markov steps exact,
  is `L0` enough, are the mirrors in `R1` and the slice refutation
  valid, and is the status honest?
- **Result.** All headline content survives: `P(G) >= 7/8`, SNR
  `<= 1/8` for every lag in the `10K` subfamily, beat probability
  `91/256`, shortlist bound `275/384` (`165/256` at `K = 1`), `L0`
  covers every threshold use, both mirrors are in `R1` at `B = L`,
  and `(P-complete)` fails for the class. Route (a) is covered
  exactly; route (b) only in the stated two-pass shortlist form.
  Two minor repairs: R-B1 (finite `[C]` check for the mirror
  `C`-set), R-B2 (title wording).
- **Epistemic class.** Independent audit note; recomputation here from
  the audited imports at their audited (repaired) scopes plus
  standard theorems as cited; finite verifier evidence for listed
  instances only; no kernel check; no milestone completion.
- **Assumptions.** The #506 scope lock (exactly `eps = 1/20`;
  primitive singleton-fibre truths; branching; `n` iid uniform-start
  oriented reads; estimator blind to `h`/`B`; `N_A <= C N*` uniformly
  in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`);
  Definition P/V and `N*` as in composition3; the word-RAM model as
  stated in the audited note §0.
- **Evidence.** Sections 1–8 above; my verifier (§10, 192 exact
  checks, integers/Fraction only); the audited note's own verifier
  (49 checks) re-run and passing; `scripts/check-research-docs.py`
  passes on this branch.
- **Failed approaches (in this audit).** I tried to break the proof at:
  the random denominator `1/|C_r|` (the Cauchy–Schwarz covariance step
  and the Chernoff lower tail close with the stated constants); the
  `K >= L` corner (excluded by `L >= 8000+10K`, since then
  `10K < L`); the mirror's `C`-set (it is different from `S`'s, but the
  orbit argument covers it and the finite check is repaired); the
  `10K` subfamily separation (holds at `L = L0`); and the Markov
  coefficient (exact for every `K`). No headline gap was found.
- **Recommended next packet.** Merge the note with R-B1/R-B2. Then
  either (i) the `n1 < n0` first-stage subcase of route (b) (in
  particular `n1 = O(1)` localisation, where the Berry–Esseen error
  does not close), or (ii) route (c) growing-class exact sums with the
  argmax-over-many-blocks analysis, or (iii) a delimited word-RAM lower
  bound separating `O(nL)` from `O(nL log L)`.
- **Branch and commit.** `research/506-s50-r1nextaudit-20261213`, based
  on `origin/research/506-s50-r1next-20261213` at `6544e3ed`; commits
  signed (Otto Jung, GPG `-S`, co-authored-by the managed agent
  identity); pushed to origin (verified with `git ls-remote`); no merge
  into `main`; no GitHub post.
