# Independent re-audit of the repaired Theorem PSK* packet (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent re-audit**, session 50, 2026-12-13, branch
`research/506-s50-r1pskfixaudit-20261213`, based on
`origin/research/506-s50-r1pskfix-20261213` at `f1d4162b` (itself
based on the pass-audit branch at `15428018`, which already contains
`optimal-noisy` at `e20fe384`), with `origin/optimal-noisy`
(current tip at fetch time `17617c73`) merged in first (merge
commit `2c5a2fd6`). The audited repair is the restatement of
Theorem PSK as Theorem PSK* in [x10-r1-pass-506.md](x10-r1-pass-506.md)
§4.3, the dated repair record §11 of
[x10-r1-pass-audit-506.md](x10-r1-pass-audit-506.md), the O3
paragraph of [m2-gap-map-506.md](m2-gap-map-506.md), and the repair
verifier [verify_506_x10_r1_psk_fix.py](verify_506_x10_r1_psk_fix.py).
**This re-audit wrote none of the audited repair.** Small repairs
found necessary are listed in §8 and applied as signed commits on
this branch.

Headline: the first part of PSK* (the read-count lower bound for
the Horvitz-Thompson sketch on the stated sub-range) survives a
hard re-derivation, modulo the named Berry-Esseen standard fact
and two small repairs. The consequence paragraph as written at
`f1d4162b` contains a real algebraic slip (the `216000` term was
factored through `C C_W/b` where the correct term is
`216000 C_W`); the stated threshold is nevertheless salvaged by a
corrected proof that uses (H-N) at `N_A`, applied below. The
original Theorem PSK remains FAIL; its history is preserved.

Companion finite verifier (this re-audit's own, independent):
[verify_506_x10_r1_psk_fix_audit.py](verify_506_x10_r1_psk_fix_audit.py)
(standard library and `fractions.Fraction` only; exact
integer/Fraction arithmetic; no floating point in any decision; no
randomness; 232855 checks, mostly finite exhaustive instances;
it reuses no code from the repair verifier and recomputes every
constant from the channel primitives).

Labels: **proved here** (in this re-audit), **imported audited**
(from a merged note with an independent audit), **standard**
(named external theorem), **checked** (exact finite computation
in the companion verifier; listed instances only), **gap** (claim
not proved as written), **open**.

## 0. Verdict summary

| # | Item | Verdict |
|---|---|---|
| 0 | Original Theorem PSK (Gaussian proof) | FAIL (unchanged; history kept, §7) |
| 1 | PSK* single-pair conditioning on the reads; realized-gap event `G` | PASS |
| 2 | Berry-Esseen form, constant `3/5`, applicability, third-moment ratio | PASS |
| 3 | Pair arithmetic `2603227/12000000 > 1/8` | PASS |
| 4 | Upper gap `(10/3) g` from `pairsum_J <= 12`; comparability | PASS with repair (EX upper bound, §2) |
| 5 | Original counterexample excluded by (H-MU)/(Theta range) | PASS |
| 6 | Work algebra and the `n` lower-bound constants | PASS |
| 7 | Consequence: exclusion of `(P-complete)` at `L >= 2^64 C C_W/b` | PASS with repair (algebra slip in `(*)`, §5; proof repaired on this branch) |
| 8 | R-P5 (`2^58` sentence) | PASS with repair (withdrawn; threshold proof repaired under item 7) |
| 9 | R-P6 (`y_{q-x}` in `Q_r`) | PASS |
| 10 | R-P7 (`t >= 3`, `delta = 1/8`) | PASS |
| 11 | R-P8 (exact constants replacing `1.194e11`) | PASS |
| 12 | R-P9 (§5 obstruction sentence qualified) | PASS |
| 13 | Scope: sub-range only, HT only, ties = failure, no general lower bound | PASS with repair (stage-2 / `N_A`-in-sub-range wording, §7) |
| 14 | History in the pass-audit file (FAIL kept, repair appended) | PASS |
| 15 | §4.1 balanced partition | PASS |
| 16 | `Tbar` work lower bound (§4.2) | PASS with repair (equality was false on a truth; lower bound suffices, §2.3) |
| 17 | Lemma GAP at general anchor `x` | PASS with repair (citation scope, §2.2) |

## 1. Theorem PSK* end to end (items 1-3, 5-6)

Notation is that of the source note §4.3. I re-derived each step
independently; verifier section references are to the companion
verifier above unless a source verifier is named.

### 1.1 Conditioning and the pair (item 1)

Fix a truth `S in R1` with small gap `x` (§4.1 setting; see §2.2
for why the `R1` gap ranges matter), the balanced partition of
`A_x`, and the HT sketch at fixed `p`, `n`. Conditional on all
reads `Y`, the revealed counts `N_J` in disjoint classes are
independent `Bin(S_J^tot, p)`, since the token sets are disjoint
and thinning is independent per token. The errors
`e_J = Xhat_J - X_J` are therefore conditionally independent,
centred, with `s_J^2 = (1-p) S_J^tot/(p n^2 |J|^2)`, and
`sigma_J^2 = E s_J^2 = (1-p) E X_J^{(1)}/(p n |J|)`. This is the
correct conditioning: independence is used only conditionally,
unlike the original product step. The competitor `J1` is
determined by the (deterministic, truth-dependent) variances
`sigma_J`, not by the realized reads, so there is no selection
bias in fixing the pair `(J1, J*)` before conditioning.

One notation slip at `f1d4162b`: `J1` was described as attaining
the global `sigma_+` among competitors, which need not exist if
`J*` is the unique global maximizer. The argument only needs
`J1` to attain `max_{J != J*} sigma_J` and
`sigma_{J1} <= sigma_+`; repaired in the source text (§8). No
constant changes.

### 1.2 Good reads event

`hat_gap = X_{J*} - X_{J1}` is the realized average gap;
`gap_{J1}` is its mean. The event `G` bounds the *realized* gap
by `gap_{J1} + g` and the two class totals below by half their
means. This is the repair of the original defect (mean gap
applied to realized sums): the mean gap is now used only through
its expectation, and the realization is controlled on `G`.

- Gap event: `Var(hat_gap) <= 2000L/n` from (I-VARDIFF)
  (`Var(F_a) <= 500L` per lag; the per-read class average has
  standard deviation at most the average of per-lag standard
  deviations, and a competitor difference at most
  `sqrt(500L) + sqrt(500L)`, squared `2000L`; averaging over `n`
  iid reads divides by `n`). Chebyshev at deviation `g`:
  `2000L/(n g^2) = 50000 L b_max^2/(9n) <= 50000/(9*22224) <= 1/4`
  under (H-N), using `b_max <= b` (verifier [D]:
  `200000 <= 9*22224 = 200016`).
- Scale events: `Var(S_J^{(1)}) <= |J| sum_{a in J} Var(F_a)
  <= 500 L |J|^2` by Cauchy-Schwarz, and
  `E S_J^tot >= n|J|L/216000`, so Chebyshev at half the mean
  gives at most `4 * 500 n L |J|^2 / (n|J|L/216000)^2
  = 93312000000000/(nL) <= 1/1000` under (H-N) and `L >= 10^8`
  (verifier [D], with slack). Union bound:
  `P(G) >= 1 - 1/4 - 2/1000 = 187/250`. PASS.

### 1.3 The standardized threshold

On `G`, `tau^2 = s_{J1}^2 + s_*^2 >= (sigma_{J1}^2 + sigma_*^2)/2
>= sigma_-^2`, using `s_J^2/sigma_J^2 = S_J^tot/E S_J^tot >= 1/2`
for the pair (valid since `p <= 1/2` from the work bound, §3, and
`p > 0` from (H-MU), so `sigma_J > 0`; also `tau > 0` on `G`).
Under the contrary assumption `sigma_+ >= 13g`, with
`gap_{J1} <= (10/3) g` (§2),

```
Theta = hat_gap/tau <= (gap_{J1} + g)/sigma_-
      <= (13/3) g/sigma_- <= (13/2) (g/sigma_+) <= 1/2,
```

using comparability `sigma_- >= (2/3) sigma_+` (§2) and
`g/sigma_+ <= 1/13` (verifier [F]). The first inequality holds
also when `hat_gap < 0` (then `Theta < 0 < 1/2 <=` the bound's
right side after the chain, since `gap_{J1} + g > 0`). PASS.

### 1.4 Berry-Esseen (item 2)

The cited form (source §1) is the standard independent,
non-identical Berry-Esseen bound: for independent centred
summands with finite third moments and total variance
`tau^2 > 0`,

```
sup_x |P(D/tau <= x) - Phi(x)| <= C_BE (sum_i E|xi_i|^3)/tau^3.
```

The constant `C_BE <= 3/5` is a safe published bound for this
form (the Korolev-Shevtsova bound `0.56 < 3/5` cited in the
source). Applicability conditional on `Y in G`: `D = e_{J1} - e_*`
is a sum of independent centred scaled Bernoulli variables
(coefficients `1/(p n |J1|)` and `-1/(p n |J*|)`), finite third
moments, `tau > 0` as above. No identical-distribution or
Gaussian assumption is used.

Third-moment ratio, recomputed: for a scaled centred Bernoulli
`a(B-p)`, `E|a(B-p)|^3 = a^3 p(1-p)[(1-p)^2 + p^2]` (verifier
[M], exact identity on a grid, and the two-line algebra in the
text). Hence, with `a_max/a_min = b_max/b_min <= 2` (§2) and
`[(1-p)^2 + p^2] <= 1`,

```
(sum E|xi_i|^3)/tau^3 <= a_max/tau
  <= 2/sqrt(p(1-p)(S_{J1}^tot + S_*^tot))
  = 2/sqrt(mu_tot (1-p)) <= 3/sqrt(mu_tot),
```

where the last step uses `p <= 1/2`, i.e. `2/sqrt(1-p) <= 3`
squared as `4 <= 9(1-p)` (at `p = 1/2`, `9/2 >= 4`), and
`mu_tot = p(S_{J1}^tot + S_*^tot) >= 10^4` on `G` by (H-MU) and
the scale events: each `E S_J^tot >= n b_min L/216000`, halved
and summed, times `p`, gives `mu_tot >= p n b_min L/216000
>= 10^4` (verifier [M] checks the squared ratio bound on a grid
of section 4.3 parameters; the general step is the algebra
above). The use for a lower tail at a possibly negative
`Theta`, including the atom subtlety, is correct:
`P(D >= hat_gap | Y) = 1 - P(D < hat_gap | Y)
>= 1 - P(D/tau <= Theta | Y) >= Phi(-Theta) - C_BE * ratio
>= Phi(-1/2) - (3/5)(3/sqrt(mu_tot))`, since
`P(D < hat_gap) <= P(D/tau <= Theta)` and `Phi` is increasing.
PASS.

### 1.5 The Gaussian value and the pair arithmetic (item 3)

`Phi(-1/2) >= 2957/9600` is proved in the source by
`e^{-t} <= 1 - t + t^2/2` (`t >= 0`; the difference vanishes at
`0` and has derivative `-1 + t + e^{-t} >= 0` there) integrated
against the density on `[-1/2, 1/2]`, with `sqrt(2 pi) >= 5/2`
from `pi >= 25/8`. Recomputed exactly (verifier [B]):
`2*(1/2 - (1/2)^3/6 + (1/2)^5/40) = 1843/1920`, times `2/5`
gives `1843/4800`, and `(1 - 1843/4800)/2 = 2957/9600`.

Pair tail: `2957/9600 - 9/500 = 13921/48000` (denominator
48000: `14785 - 864`). Pair failure:
`(187/250)(13921/48000) = 2603227/12000000` (numerator
`187 * 13921 = 2603227`; verifier [C]), and
`2603227/12000000 > 1/8` since `8 * 2603227 = 20825816
> 12000000`. Pair failure (`Xhat_{J1} >= Xhat_*`, ties counted
as failure) implies overall identification failure, so success
at least `7/8` is contradicted under `sigma_+ >= 13g`. Hence
`sigma_+ < 13g`. PASS.

### 1.6 The audit counterexample against PSK* (item 5)

The original counterexample (`Z ~ Bin(1,1/100)`, exact tail
`1/100` at five standard deviations, versus `Phi(-5) < 1/100`)
is excluded twice over, and neither excluded feature can occur
in the PSK* application:

- standardized threshold `5 > 1/2`: PSK* applies Berry-Esseen
  only at `Theta <= 1/2`;
- revealed mean `mu = 1/100 < 10^4`: (H-MU) forces
  `mu_tot >= 10^4` on `G`. For the counterexample distribution
  itself the Berry-Esseen error bound exceeds 1 (verifier
  [I],[M]: `(3/5)^2` times the squared third-moment ratio is
  `> 1`), so PSK*'s lower tail bound is vacuous there, not
  false; the old proof's error was asserting the Gaussian value
  as a uniform bound, which PSK* no longer does.

The opposite regime from the audit (tail far below Gaussian for
`p -> 1`) is also excluded: the work bound and
`L >= 432000 C_W` give `p <= 1/2`, which the third-moment step
uses essentially. PASS.

## 2. Upper gap, comparability, and the mean bounds (items 4, 15, 17)

### 2.1 `pairsum_J <= 12` and the `(10/3) g` upper gap

`pairsum_J = sum_{a in J} (N_pair(a) + N_pair(x+a))`. The sum of
`N_pair(d)` over *nonzero* `d` is 6 (six ordered pairs of
distinct `C`-positions; including `d = 0` it is 9, since
`N_pair(0) = 3` — verifier [L] checks both sums exhaustively at
`L <= 9`). Since `a in A_x` excludes `a = 0` and `a = -x`, both
`sum_{a in J} N_pair(a)` and `sum_{a in J} N_pair(x+a)` run over
nonzero lags and are each at most 6; hence `pairsum_J <= 12`.
Then, cancelling `common` and dropping the nonnegative
competitor terms,

```
gap_J <= y0 d0^2 * 12/|J*| + d0^3/|J*|
      <= 3332/(3375 b_min) <= 1/b_min <= 2/b_max = (10/3) g,
```

with `12*49 + 2744 = 3332 < 3375` (verifier [A]) and
`b_min >= b_max/2` for the balanced partition. This is a bound
on the *mean* gap, as required; the realized gap is handled by
`G` (§1.2). PASS.

### 2.2 Lemma GAP at general anchor, and why the R1 ranges matter

At `f1d4162b` the margin `g` was cited as "imported through
(I-C3)". Lemma GAP as stated in the bounded note is at anchor
`9`; the general-anchor version is the adaptation recorded in
the fast note's Lemma BSTAT-X proof (i) (`9` replaced by `x`;
`common` cancels; `P(a) <= 6` by Corollary 4.2 at
`{0, x, x+a}`). Citation repaired in the source text (§8).
Finite-exactness note from this re-audit's verifier [N]: outside
the R1-shaped range the lower gap bound is *false* — at
`L = 4`, `C`-set `{0,1,2}`, `x = a0 = 1`, the mirror lag
competitor has `gap_J = 0` — because a repeated small gap makes
the mirror candidate a rotation of the truth. On `R1`
(`x <= 2000 < a0, c0`) this cannot happen, and verifier [N]
checks `gap_J >= (3/5)/b_max` and `gap_J <= 2/b_max` plus the
`E X_J` bounds on all R1-shaped instances at `L <= 9`. PASS
with the citation repair.

### 2.3 The `E X_J` upper bound and `Tbar` (repairs found here)

Two displays at `f1d4162b` were false as written (though the
conclusions drawn from them are true):

1. `E X_J^{(1)} <= L/216000 + 3038/3375` omitted the anchor terms
   in `common = L/216000 + 9 y0^2 d0 + y0 d0^2 N_pair(x)`.
   With the trivial `N_pair(x) <= 3` the extra is
   `9 y0^2 d0 + 3 y0 d0^2 = 413/9000`, and
   `413/9000 + 3038/3375 = 25543/27000 < 1`, so the used bound
   `E X_J <= L/216000 + 1` holds (verifier [A],[N]); repaired.
2. §4.2 stated `Tbar = L(L-2) y0^3 + 2L y0^2` as an identity on
   a truth. Finite exact enumeration (verifier [O]) gives, e.g.
   at `L = 4`, `C`-set `{0,1,2}`, `E|T_r| = 3287/600`, far above
   the displayed sum `61/27000`; the sum is the all-A reference
   value. Since every factor `K(letter, C) >= y0`, the sum is a
   lower bound on a truth, and `>= L^2/216000` as used for
   `p <= 216000 C_W/L` and in (TV); repaired to `>=`, no
   constant changes.

Comparability then follows as written:
`sigma_+^2/sigma_-^2 <= (b_max/b_min)(1 + 216000/L) <= 2.00432
<= 9/4` for `L >= 10^8` (verifier [E]). The balanced partition
itself (sizes differ by at most one, `b_max <= b`,
`b_max/b_min <= 2`, and `b_max > b/2` when `b < L-2` via
`M = ceil((L-2)/b) < 2(L-2)/b`) is as stated in §4.1; verifier
[J] checks the grid `L-2 <= 200`. PASS with repairs.

## 3. Work algebra (item 6)

From `sigma_+ < 13g` and `g^2 = 9/(25 b_max^2) <= 36/(25 b^2)`
(using `b_max > b/2`), `sigma_+^2 < 6084/(25 b^2)`. HT equality
in Lemma THIN at `J1`, with `E S_{J1}^{(1)} >= |J1| L/216000`
and `|J1| <= b`, gives
`sigma_{J1}^2 >= (1-p) L/(216000 p n b)`, hence
`(1-p)/p <= 6084*216000 n/(25 b L) = 52565760 n/(bL)`
(`6084*216000 = 1314144000`, divided by 25). With
`p Tbar <= W/n <= C_W L` and `Tbar >= L^2/216000` (§2.3),
`p <= 216000 C_W/L`, and eliminating `p`,

```
n >= b L^2/(11354204160000 C_W) - b L/52565760,
```

since `52565760 * 216000 = 11354204160000` (verifier [G],
derived from primitives). The expectation step
`E[#reveals] = p n Tbar <= C_W n L` uses the §4.2 cost model
(each reveal costs at least one unit in every realization, so
the expected reveal count is at most the worst-case work
budget); this is a property of the named sketch family, and
PSK* claims nothing beyond it. PASS.

## 4. Repairs R-P5..R-P9 (items 8-12)

| Repair | Audit requirement | Disposition at `f1d4162b` |
|---|---|---|
| R-P5 | `2^58` sentence needs a bound on `C C_W/b` (or a larger multiple) | Withdrawn and recomputed at `2^64` with `ln(C C_W/b) <= 60`; `2^58` shown insufficient at the new constants. The threshold *proof* had the `(*)` slip of §5; repaired here. |
| R-P6 | Replace `y_{q+x}` by `y_{q-x}` in `Q_r` | Applied (§4.1 line: `Q_r = {q : y_{q-x} = y_q = C}`); verifier [K] rechecks exhaustively at `L <= 7` (the `+x` version disagrees somewhere, the `-x` version nowhere). |
| R-P7 | `t >= 3`, strongest instance at `delta = 1/8` | Applied in the consequence paragraph. |
| R-P8 | Exact constants in place of truncated `1.194e11` | Applied: `52565760`, `11354204160000`, `K0` are exact (verifier [G]); the repaired consequence adds the exact `K1` increment (item 7). |
| R-P9 | Qualify the §5 "obstructed by Theorem PSK" sentence | Applied: §5 now states the HT obstruction on the PSK* sub-range only, complementary regimes open. No unqualified "obstructed by Theorem PSK" remains in the note. |

## 5. The consequence threshold (item 7): slip found and repaired

At `f1d4162b` the consequence derived

```
L <= (C C_W/b) [K0 (3 + ln L) + 216000],   K0 = 170313062400000000.  (*)
```

This does not follow from the preceding display. Writing
`Q = C C_W/b`, `R = 52565760`, `D = 11354204160000 = 216000 R`,
the lower and upper bounds on `n` are equivalent (after
cancelling `L > 0`) to

```
L <= Q * K0 * (3 + ln L) + 216000 C_W.                          (A)
```

The factored form `(*)` replaces the last term by `216000 Q`;
that step needs `216000 C_W <= 216000 Q`, i.e. `b <= C`, which
is not assumed. Coefficient counterexample to the implication
as written: `C = C_W = 1`, `b = 10` gives `Q = 1/10`, correct
term `216000`, factored term `21600` (verifier [R]); the
function `h(L) = L - Q K0 (3 + ln L)` is eventually increasing
(`h'(L) = 1 - Q K0/L`) and crosses `216000 C_W`, giving an `L`
satisfying (A) with equality and violating `(*)`. So the
derivation of `(*)` was a genuine gap at `f1d4162b`. (The
repair verifier's check `[H]` verifies only the arithmetic
`2^64 > K0 * 107.8 + 216000` for the factored form; it does not
check the factoring step.)

The stated threshold is nevertheless true under the intended
sub-range reading, by a corrected proof now in the source text
(and checked in verifier [R]): take `N_A` at `delta = 1/8`
itself satisfying (H-N) (§7 on the clarified quantifier).
Then `22224 L b^2 <= N_A <= 15000 C L S` gives
`b/C <= 15000 S/(22224 b) <= (625/926) S`. Dividing (A) by
`Q S` gives `L/(Q S) <= K0 + 216000 (b/C)/S
<= K0 + 67500000/463 := K1`, i.e. `K1` exceeds `K0` by only
about `1.46 * 10^5`. With `L1 = max{10^8, 2^64 Q}` and
`L/(3 + ln L)` increasing for `L >= 1`,
`L/(Q S) >= L1/(Q (3 + ln L1)) >= 2^64/(539/5)` in both cases
(`L1 = 2^64 Q`: denominator
`3 + 64 ln 2 + ln Q <= 539/5` using `ln 2 <= 7/10`,
`ln Q <= 60`; `L1 = 10^8 > 2^64 Q`: the ratio exceeds
`2^64/(3 + ln 10^8) >= 2^64/(539/5)` since `10^8 < 2^64`).
Exact cross-multiplication gives `2^64 > (539/5) K1`
(verifier [R]; the margin over `(539/5) K0` alone is about
`8.7 * 10^16`, dwarfing the `K1` increment), a contradiction.
The `2^58` insufficiency is unchanged: at `Q = 1` the correct
and factored forms coincide, and
`2^58 <= K0 * (218/5) + 216000` (verifier [H]).

Verdict: **PASS with repair** — the repair is applied on this
branch; the consequence at `f1d4162b` as written was not
proved.

## 6. Scope (item 13)

Checked against the proved statement: PSK* is for the HT
member only (other unbiased `TOKEN-THIN(p)` members are covered
by Lemma THIN's variance bound but not by the Berry-Esseen
step, marked open), strict argmax with ties as failure (marked
open for tie-favourable rules), the explicit sub-range
(H-N)/(H-MU) with complementary regimes open, slice `B = L`,
`u = 3`, anchor `x` gratis, `L >= 10^8`, `L >= 432000 C_W`,
`b < L-2`. No general lower bound is claimed anywhere in the
repaired text, the ledger, or the gap map. Two quantifier
points were implicit at `f1d4162b` and are now explicit in the
theorem statement, the header summary, and the gap-map O3
paragraph: stage 2 confined to the selected class (so
`(P-complete)` success forces `J*` identification), and `N_A`
at `delta = 1/8` itself in the sub-range (the source of the
`b/C` bound in §5). The gap-map O3 entry otherwise matches the
proved statement, keeps **O3 OPEN**, and keeps `ASM-COND`
conditional. PASS with repairs.

## 7. History (item 14)

In [x10-r1-pass-audit-506.md](x10-r1-pass-audit-506.md) at
`f1d4162b`: the headline FAIL for Theorem PSK (§§0/4) is intact,
the verdict-table row 4 cell reads FAIL with the dated repair
appended, and §11 was added at the end. A diff against
`15428018` shows the only deleted line in that file is the
row-4 cell extended by the repair clause; no part of the
original FAIL argument was overwritten. (This re-audit appends
a dated §12 there recording the present repairs; history above
it is untouched.) PASS.

## 8. Repairs applied on this branch

All in signed commits on
`research/506-s50-r1pskfixaudit-20261213` (Otto Jung, GPG `-S`,
co-authored by the managed agent identity; merge of
`origin/optimal-noisy` first, commit `2c5a2fd6`):

1. Source note §4.3: corrected consequence `(*)` to (A) with
   the (H-N)-at-`N_A` proof of §5 (`K1`, `L1` case split);
   clarified stage-2 confinement and `N_A` in the sub-range in
   the theorem statement and header summary; included the
   anchor terms in the `E X_J` upper bound (`413/9000`);
   cited Lemma GAP at general anchor via BSTAT-X (i); fixed
   the `J1`/`sigma_+` notation.
2. Source note §4.2: `Tbar` equality corrected to the lower
   bound of §2.3.
3. Gap map O3 paragraph: `N_A`-in-sub-range and stage-2
   wording added (no leaf status change).
4. This note and its verifier; §12 appended to the pass-audit
   file.
5. New independent verifier
   [verify_506_x10_r1_psk_fix_audit.py](verify_506_x10_r1_psk_fix_audit.py)
   (232855 exact checks).

## 9. Failed approaches in this re-audit

- Searched for a counterexample to the single-pair tail inside
  the sub-range (small `mu`, `p` near 1, negative `hat_gap`,
  `J*` the global variance maximizer, `b = 1`, `b` near `L`):
  none; each regime is excluded by (H-MU), `p <= 1/2`, the
  `Theta <= 1/2` chain, or the comparability step, as detailed
  in §1.
- Finite exhaustive mean/gap checks first *failed* outside the
  R1-shaped range (mirror-lag gap 0 at `L = 4`); restricting to
  `x` below both other gaps — exactly the `R1` hypotheses —
  all instances pass. This confirms the range restriction is
  load-bearing and satisfied, not a gap in PSK*.
- Finite `Tbar` identity checks failed on truths (passed only
  for the all-A reference); the lower-bound form needed
  downstream holds on every instance tested.
- The factored-`216000` step of `(*)` was refuted at the
  coefficient level (`C = C_W = 1`, `b = 10`); the threshold
  statement itself survived via the (H-N) bound on `b/C`.

## 10. Ledger

- **Question.** Independent re-audit of the repaired, unmerged
  #506 milestone-2 packet (exactly `eps = 1/20`) at
  `origin/research/506-s50-r1pskfix-20261213` (`f1d4162b`):
  Theorem PSK* end to end, the Berry-Esseen use, the original
  counterexample, the final constants, repairs R-P5..R-P9,
  scope, and history — before merge into `optimal-noisy`.
- **Result.** Original PSK stays FAIL. PSK* first part (HT
  lower bound on (H-N)/(H-MU)) **PASS** modulo the named
  Berry-Esseen standard fact. Consequence threshold **PASS
  with repair**: the `(*)` factoring slip is repaired using
  (H-N) at `N_A`; `2^64 C C_W/b` with `ln(C C_W/b) <= 60`
  stands in the clarified sub-range. R-P6, R-P7, R-P9 PASS;
  R-P5, R-P8 PASS with the repaired constants. Two further
  small defects (`E X_J` upper-bound display, `Tbar` identity)
  repaired with no constant changes. Verdict: **PASS with
  repairs** (applied on this branch). O3 stays OPEN;
  `ASM-COND` stays conditional; no general lower bound.
- **Epistemic class.** Independent re-audit: proof checking
  against named audited imports and the named Berry-Esseen
  standard theorem, plus this re-audit's own exact finite
  verifier (232855 checks). Finite instances are evidence at
  the listed instances only; the general steps are the
  algebra in §§1-5. No Lean; no milestone completion.
- **Assumptions.** #506 scope lock at exactly `eps = 1/20`;
  imported audited statements at their scopes ((I-C3),
  (I-VARDIFF), (I-NUP), Lemma GAP via BSTAT-X adaptation,
  Definition P); Berry-Esseen standard fact as stated in the
  source §1; `h = L`, `B = L` slice; anchor `x` gratis at the
  class stage.
- **Evidence.** This note; companion verifier (232855 checks)
  and the repair/source verifiers re-run on this branch;
  `verify_506_m2_gap_map.py`; `python3
  scripts/check-research-docs.py`; `git merge-tree` against
  `origin/optimal-noisy` (recorded at commit time, clean).
- **Failed approaches.** §9.
- **Recommended next packet.** (a) The complementary PSK*
  regimes: small `n` below (H-N) and tiny revealed mean below
  (H-MU) for HT, and non-HT unbiased `TOKEN-THIN(p)` members
  or tie-favourable selection; (b) a lower bound for the
  coarse block-sum problem outside sampling, or the `O(nL)`
  kind supplying `ASM-COND`; (c) `B > L` completeness for
  bounded branches; (d) `X9'` on `R1reg \ W_R1` (O3 proper).
- **Branch and commit.** `research/506-s50-r1pskfixaudit-20261213`,
  based on `origin/research/506-s50-r1pskfix-20261213` at
  `f1d4162b` with `origin/optimal-noisy` merged in first
  (`2c5a2fd6`); commits signed (Otto Jung, GPG `-S`,
  co-authored by the managed agent identity); pushed to
  origin (verified with `git ls-remote`); no merge into
  `main`; no GitHub post.

## Repair record (2026-12-14, packet r1gapfix; earlier verdicts kept above)

- **Earlier verdict (unchanged):** item 17, "Lemma GAP at general anchor
  `x`", PASS with repair (citation scope, §2.2).
- **Follow-up:** the citation is now backed by a proof. Lemma GAP-R of
  [x10-r1-gap-fix-506.md](x10-r1-gap-fix-506.md) proves the margin
  `gap_J >= (3/5)/b_max` for every `b` and every `x`; the merged proof's
  `/b_J` step (which needed `pairsum_J <= 6`) is replaced by a case split on
  `b_max` (`verify_506_x10_r1_gap_fix.py`, exact `Fraction`s).
- **Branch/commit:** `research/506-s50-r1gapfix-20261214`.
