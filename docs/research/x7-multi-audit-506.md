# Independent audit of the multi-cycle separation packet: `(P-sound)`, the `H7M^Q` home slice, and the pair-balance obstruction (leaf O1) (#506, milestone 2)

Status: **independent audit; PASS with repairs XA1-XA4, applied on this
branch to [x7-multi-506.md](x7-multi-506.md); no Lean; no manuscript
change.** Session 50, 2026-12-13, branch
`research/506-s50-x7multiaudit-20261213`, based on
`origin/research/506-s50-x7multi-20261213` at `df5d9fef` (base
`origin/optimal-noisy` at `98f790a2`, merge 153) with `origin/optimal-noisy`
merged first. Audited object: [x7-multi-506.md](x7-multi-506.md) with
[verify_506_x7_multi.py](verify_506_x7_multi.py), against leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md),
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[x7-tail-506.md](x7-tail-506.md) and its audit
[x7-tail-audit-506.md](x7-tail-audit-506.md),
[x7-residual-506.md](x7-residual-506.md) and its audit
[x7-residual-audit-506.md](x7-residual-audit-506.md),
[x7-q3-506.md](x7-q3-506.md) and its audit
[x7-q3-audit-506.md](x7-q3-audit-506.md), and the imported
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md).
Exactly `epsilon = 1/20`; milestone 2 is **not** claimed and O1 stays
**OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion independent verifier (own code, standard library only; exact
integers and `Fraction`s; no floating point in any decision; shares no
function with the note's verifier):
[`verify_506_x7_multi_audit.py`](verify_506_x7_multi_audit.py) (104
checks). It recomputes the constants from their definitions (`C'`,
`K_Q(2)`, `C_Q(2)`, `C_eff`, the exact `Qmax = 1021` boundary, the
`14336` threshold and its `L <= 87381` cutoff on both sides, the exact
`Var_P` supremum), re-derives the guard algebra and the 2-tolerance
separation, contains its own run-based ring engine validated against
brute force, checks the full Lemma 7.1 ring hypotheses (heavy out/in
uniqueness, vertex-disjoint heavy cycles, light paths with one in/out per
cycle, every edge heavy or light) on the three `L = 400` instances,
recomputes their numerals and the alternative `J = 1` numerators,
re-derives the adjacent-pair identity and the pair-balance equivalence,
searches exhaustively for a counterexample to Theorem 5.1, reproduces the
small-`L` census, checks the note's minimal census example, checks Lemma
2.4 algebra on concrete rings, and checks the imported variance lemma by
exact enumeration on `S = AACG` at `L = 3` plus the majority bound. The
note's own verifier was also rerun in full and passes (all blocks
`[A]`-`[F]`, about 21 s).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `(P-sound)` of the multi-cycle arm for every truth, including truths the guard was not built for; uniform in `B >= L`, `0 < delta <= 1/8`; estimator blind to `h`, `B` | **PASS** (Sec. 2) |
| 2 | The separation guard, the variance bound used in it, and every constant recomputed from definitions | **PASS with cosmetic repair** XA1 (Secs. 3) |
| 3 | Worst-case `O(nL)` including undersampled inputs | **PASS** modulo the audited source accounting (Sec. 9) |
| 4 | Tag 0, no new selector call, `Q <= 1021`, `C = 2^4149`, composition without double counting | **PASS** (Sec. 10) |
| 5 | The three explicit `L = 400` instances recomputed | **PASS with repair** XA2 (Sec. 5) |
| 6 | Theorem 5.1 (pair balance forces `gcd(p, h - mp) > 1`) | **PASS** (Sec. 6) |
| 7 | Corollary 5.2 and the `L <= 87381` cutoff (audited tail repair RA2 applied correctly) | **PASS** (Sec. 7) |
| 8 | The open-case list is exactly the complement | **PASS with repair** XA4 (Sec. 8) |
| 9 | Every statement no broader than proved; the `H7M^Q` definition | **PASS with repair** XA3 (Sec. 4) |
| 10 | Part (iv) `D > n/4` | no claim to audit (NOT DONE in the note) |

Overall: **PASS with repairs** XA1-XA4 below, all applied to
[x7-multi-506.md](x7-multi-506.md) on this branch. No FAIL. The
mathematics of Theorem 2.2 is correct as a `(P-sound)` statement for
every truth; Lemma 2.4, Theorem 5.1 and Corollary 5.2 are correct modulo
the audited imports at their stated scopes; Theorem 3.2 is correct once
its home-slice definition is read with the `J = 1` condition on the
general single-cycle clause (XA3). Every finite numeral I recomputed
agrees with the note.

### Repairs (all applied)

* **XA1 (Sec. 2.1 separation display).** The note writes that each
  adjacent mean gap is at least
  `16 sqrt(Var_P/m)/(H_i H_{i+1}) >= 16 sqrt(Var_P/m)/(H H')`. The
  correct adjacent-gap bound is `16 sqrt(Var_P/m)` with **no**
  denominator: guard (M2)(b) is
  `m (d_H H' - d_{H'} H)^2 >= 256 Var_P (H H')^2`, and dividing by
  `(H H')^2` gives `|mu_H - mu_H'| >= 16 sqrt(Var_P/m)` exactly. The
  printed second inequality can fail (e.g. `H = 10`, `H' = 100` with the
  adjacent pair `99, 100`: `H_i H_{i+1} = 9900 > 1000 = H H'`). The
  conclusion used in Theorem 2.2 is true by the sum argument: every
  adjacent gap is at least `2 tol`, and there is at least one gap between
  `h` and any other eligible `H`, so every pair is separated by at least
  `2 tol`. Repaired as a one-line display; no decision changes.
* **XA2 (Sec. 4 instances, `J = 2`).** `J` is defined in Sec. 2.1 as the
  number of *varying* cycles of `c_{H+} - c_{H-}`, not the number of
  heavy cycles. The ring checks establish **two heavy cycles**; the
  varying cycles are a data-dependent subset and `J in {0,1,2}`. The
  decoding conclusion holds in every case: `J = 0` means a singleton
  eligible chain (the singleton method outputs `h`); `J = 1` means a
  single varying cycle, and the general single-cycle arm's numerator for
  the same letter is `39900` (instance (a), `p = 400`), `159201` /
  `159600` (instance (b), `p = 399` / `400`), `22743` / `2793`
  (instance (c), `p = 57` / `7`), all above the `L = 400` threshold
  `14336*400/C'` (verifier [C]); `J = 2` is the multi-cycle case
  described. What the note does not prove is `J = 2` itself, so the
  instances exercise the multi-cycle arm only conditionally. Repaired
  with this case split; the ring, `R3`, `(D)`, length-proportional and
  numerator facts are unchanged and independently verified.
* **XA3 (Definition 3.1, `H7M^Q`).** The clause "or the general
  single-cycle arm's threshold passes" is not conditioned on `J = 1`.
  The general arm needs `(G1)`, a single varying cycle, and its numerator
  `N_P = |p d_h - e_P h|` is defined only then. A `J >= 2` truth with
  some letter/pair pattern above the pure threshold but not
  length-proportional would satisfy the clause as written while neither
  the general arm (inapplicable) nor the multi-cycle arm (guard not
  guaranteed) need fire. Repaired to "`J = 1` and the general
  single-cycle arm's threshold passes"; the proof then covers it by
  Theorem 3.4 of [x7-tail-506.md](x7-tail-506.md) together with the
  [x7-tail-audit-506.md](x7-tail-audit-506.md) observation that the same
  proof uses only `J = 1` (not unique heavy cycle).
* **XA4 (Sec. 5.2 open list).** The complement of what is proved for part
  (iii) at `L > 87381` is not only "`gcd > 1`": there the threshold is at
  least one, so "below threshold" no longer means pair-balanced, and a
  sub-threshold truth with some nonzero numerator is not covered by
  Corollary 5.2. (Theorem 5.1 itself has no `L` restriction, so the
  *pair-balanced* case at `L > 87381` still has `gcd > 1`; only the
  "below threshold implies balanced" step needs `L <= 87381`.) Repaired
  by adding that case to the open list.

Cosmetic, not repaired: Corollary 5.2 says `W` is nonempty because `S`
is primitive and `C^m` is not; for `m = 1` the reason is wrong, but if
`W` were empty then `S = C`, `w = 0` and `gcd(p, 0) = p > 1`, so the
conclusion holds. Also the imported Lemma 7.1 says the light paths are
vertex-disjoint, but consecutive paths can share a cycle vertex (the
entry and exit of a cycle may coincide; for instance (b) the entry and
exit of the 400-cycle do, so two light paths share that vertex), so the
literal wording is too strong. The note's verifier and mine check
internal disjointness, which is what the lemma's proof uses. This is a
wording issue of the audited import, not of this packet.

## 1. Quantifiers, uniformity, blindness

PASS. Theorem 2.2 is stated for every fixed `Q`, every `L >= 2`,
`B >= L`, every truth `S in C_506` with `|S| <= B`, every integer
`u >= 3` and every `n >= C_{0,7}^{eff} N*(B,L,2^-u)`; it assumes no
`(D)`, no `R3`, no arm and no property of `P(S)`. Theorem 3.2 is stated
on the home slice `H7M^Q` at `n >= N_7(B,L,u)` with `D <= n/4`. The
selector supplies `u = ti + 4 >= 7` for `0 < delta <= 1/8`, so uniformity
in `delta` is inherited from the audited composition. `U` is a function
of `n, L` and the fixed constants; every new guard (`J`, `p_j`, `e_j`,
`d_H`, `Var_P`, `m`, `N_P`) is computed from the training block. `h` and
`B` occur only in the proofs, through `U >= B >= h` (at the soundness
scale for `B > L` from `nL >= C_{0,7}^{eff} c_B B^4 u = C_eff B^4 u`, and
for `B = L` from the audited `U >= L` guard). The estimator is
deterministic given the reads.

## 2. `(P-sound)` of the multi-cycle arm for every truth

PASS. I re-derived the argument from the definitions:

* Off the training event `E` (failure `<= 2^{-u-7}`, audited Bernstein)
  anything may happen and is charged there. On `E` the support, the
  eligible chain (containing `h`), the varying cycles and the counts are
  the true ones.
* If `(M1)` or `(M2)` fails the arm abstains (probability zero of
  emission). Suppose they pass for the selected `P`. By the imported
  monotonicity, `c_H = c_{H-} + sum_j k_j(H) 1_{C_j}` with `k_j(H) >= 0`
  integers, and `d_H(P) = d_{H-}(P) + sum_j k_j(H) e_j(P)`.
* `(M2)(a)` makes `mu_H = d_H/H` strictly monotone; `(M2)(b)` makes each
  adjacent gap at least `2 tol` with `tol = 8 sqrt(Var_P/m)` (XA1).
  Hence for every other eligible `H`, `|mu_h - mu_H| >= 2 tol`. If
  `|zbar - mu_h| < tol` then
  `|zbar - mu_H| >= |mu_h - mu_H| - |zbar - mu_h| > tol > |zbar - mu_h|`,
  so `h` is the unique nearest candidate and the group outputs `h`.
* `zbar` is the mean of `m` fresh independent reads, so its mean is
  `d_h/h` and its variance is at most `Var_P/m`; Chebyshev at `tol`
  gives `Pr[wrong group] <= 1/64`. The majority over `g = u+4` groups
  fails with probability at most `2^{-2g} <= 2^{-u-4}` (checked exactly
  for `7 <= g <= 120` in my verifier). Total
  `2^{-u-7} + 2^{-u-4} < 2^-u`.

No property of the truth is used beyond `h` being eligible on `E`, so a
truth the guard was not built for is covered by the same bound. The arm
never uses `Delta`, `(D)`, `R3` or single-cycle structure.

## 3. The separation guard, the variance, and the constants

PASS with XA1. Recomputed from the definitions (my verifier [A], [F]):

* `C' = 1252698796` is the least `C` with `12C - 56*2^14*2^14 >= 7`
  (slack 16 at `C'`, 4 at `C'-1`); `K_Q(2) = 8194`,
  `C_Q(2) = 626502316`, `C_eff = max(C_Q(2), C') = C'` at `Q = 2`.
* `125*105000*C' = 16441671697500000 <= 2^4148`, and the exact boundary
  is `Qmax = 1021`: `125*105000*C_Q(1021) <= 2^4148 <
  125*105000*C_Q(1022)`.
* `Var_P = r^2 alpha^{2r}/q + 1` has supremum `4 alpha^4 + 1 =
  14575985/2458624 < 6` at `r = 2`, `q = 1`; I also checked the mean and
  variance bound by exact enumeration on the small word `AACG` at
  `L = 3` for letter and pair patterns (all noisy reads, exact `5%`
  weights).
* Guard algebra: with mean gap `Delta/(H H')`,
  `gap >= 2 tol <=> m Delta^2 >= 256 Var (H H')^2` (exact grid over
  `Fraction`s).
* Threshold: per-group failure `<= Var_P 112 L/(3 C_eff N_P^2)` from
  `m >= 3 C_eff U^4/(28L)`, so `N_P^2 >= 14336 L/C'` suffices; exactly
  `14336*87381 = 1252694016 < C' < 1252708352 = 14336*87382`, so the
  `L <= 87381` cutoff is exact and not off by one.

## 4. `(P-complete)` on `H7M^Q`: the home slice

PASS with XA3. On `E`, at `n >= N_7(B,L,u)` with `B >= |S|` one has
`U >= B >= h`; absorption (`12 C_eff - 56*2^14 K' >= 7`, `U >= L`)
gives `m >= 3 C_eff U^4/(28L)`. For a length-proportional `P` with
`N_P(S)^2 >= 14336 L/C'`, Lemma 2.4 gives monotonicity and

```
m N_P^2 >= (3 C_eff U^4/(28L))(14336 L/C') = 1536 (C_eff/C') U^4
         >= 1536 U^4 = 256*6*U^4 >= 256 Var_P U^4,
```

so `(M2)` passes and the arm fires; Theorem 2.2 then returns `h` except
with probability `<= 2^{-u-4}`. The `H7M^Q` clauses for the old arms,
`lcm P(S) <= 127L/128` (which implies `L0 <= 127L/128` since
`L0 | lcm P(S)`), the strip guard and the general single-cycle threshold
are the audited tail completeness, with the `J = 1` scope of the last
one made explicit (XA3). If an earlier arm fires, its soundness gives the
same conclusion; if none fires, the multi-cycle case above fires. The
home slice is a definitional slice, not a maximal one (single eligible
chains are decoded by the singleton method whether or not they are in
`H7M^Q`).

## 5. The three `L = 400` instances

PASS with XA2. My own run-based ring engine (validated against brute
force on scaled instances) recomputes, on independent code:

* `K(400) = 16356417`, `H1(400) = ceil((400*4^400)^{1/4})`,
  `K4 = max(64K, ceil((D K L)^{1/4}))`.
* For each instance the window multiset sums to `h`; heavy windows are
  exactly the pure windows (two cycles of lengths `400/400`, `399/400`,
  `57/7`), each cycle vertex has one heavy out and one heavy in, the
  heavy cycles are vertex-disjoint, the light edges form one in/out path
  per cycle with internal vertices off the cycles and pairwise disjoint,
  and a count-one window exists (primitivity witness by the RA6
  argument). Hence by Lemma 7.1 the truth has singleton fibre.
* `(D)` first clause `h^4 >= L 4^L` and `K <= h < K4` hold; `h` is
  `800m+399`, `799m+399`, `64m+399`.
* The chosen letters are length-proportional: `A` with `e_j/p_j = 1/4`
  (`p_0 = 4`, `e_0 = 1`) in instance (a), `T` with `e_j = 0`
  (`p_0 = 1`, `e_0 = 0`) in (b) and (c). The exact numerators are
  `399 = |W|` in all three, so the threshold holds.
* `lcm(400,400) = 400`, `lcm(399,400) = 159600`, `lcm(57,7) = 399`, and
  `399 in (127*400/128, 399]`, so instance (c) is exactly the strip
  territory where the `Delta` guard may fail.
* The ring data determine the number of heavy cycles, not `J`; the
  alternative `J = 1` numerators are in XA2.

## 6. Pair balance: Theorem 5.1

PASS. Re-derived: for `S = C^m W` circular with `h = mp + w`, counting
adjacent pairs gives as integer matrices
`M_1(S) = m M_1(C) - R + G`, where `R = (C_{p-1}, C_0)` is the wrap pair
counted `m-1` instead of `m` times and `G` collects the `w+1` junction
pairs. Balance at `t = 1` is `M_1(S)/h = M_1(C)/p`, i.e.
`G - R = (w/p) M_1(C)`. If `gcd(p,w) = 1` the left side is integral, so
`p | M_1(C)(a,b)` for every pair; the entries are nonnegative and sum to
`p`, so one is `p` and the rest are zero, forcing `C = a^p`, impossible
for primitive `C` with `p >= L >= 2`. I checked the identity, the
equivalence, and the divisibility step by brute force, and searched
exhaustively (`p <= 7`, `|W| <= 6` coprime, `m <= 2`, primitive `S`) for
a pair-balanced counterexample with `gcd = 1`: none. The census in the
note's range reproduces exactly (697690 words, 216 pair-balanced, all
with `gcd = 4`, including the note's `AAABAABA` example).

## 7. Corollary 5.2 and the `L <= 87381` cutoff

PASS. In a ring Euler word each heavy cycle is one contiguous run, so
after a rotation `S = C^m W` holds for the varying cycle `C` (checked on
an explicit two-cycle ring; this is the decomposition the theorem
needs). For `400 <= L <= 87381` the general arm's threshold satisfies
`14336 L/C' < 1` (the audited tail repair RA2, recomputed here on both
sides), so "all degree-`<=2` numerators below threshold" means all are
zero, i.e. `M_t(S)/h = M_t(C)/p` for every `t <= L-1` and every pair
(the letter patterns give `t = 0`). Theorem 5.1 at `t = 1` then gives
`gcd(p, h - mp) > 1`. No step uses `87481` or any other off-by-one
variant of the cutoff. As noted in XA4, Theorem 5.1 itself has no `L`
restriction.

## 8. The open-case list

PASS with XA4. What is proved for part (iii): at `400 <= L <= 87381`,
every `J = 1`, `p >= L` truth with all degree-`<=2` numerators below
threshold is pair-balanced and has `gcd(p, h - mp) > 1`. What remains:
`gcd(p, h - mp) > 1` (whether such a pair-balanced truth exists at
`L >= 400` is open; the census is a word phenomenon only, with no
singleton-fibre check), and at `L > 87381` the sub-threshold truths with
some nonzero numerator. The note's row 6 lists the first and not the
second; repaired.

## 9. Worst-case work

PASS modulo the audited source accounting. Inside the fine stage, after
the imported training guards pass, `U >= L` and `C_eff U^4 u <= nL`, so
`U^3 <= n` and `U <= n`; the support has `s <= h <= U` (on `E`) and the
eligible list has at most `U` lengths. The new work is: pattern search
`O(sL)` counter increments; for each of the `16(L-1)+4` patterns `O(U)`
for the candidate means (the rounding events total `O(U)` by the
monotone sweep) and `O(U)` for the exact integer guard over adjacent
pairs; `O(gU)` selection; `O(gmL) = O(nL)` statistics. With
`s, U <= n` and `gU = O(n)` from the fine assembly guard this is
`O(nL)`. On undersampled inputs the saturated guards abstain before the
fine stage, within the imported `O(nL)` accounting; exact rationals have
denominators dividing fixed powers of `56` times powers of group sizes.

## 10. Scheduling, tag 0 and composition

PASS. The arm is appended inside the tag-0 branch `out_7^{(Q)}` after the
strip and general single-cycle arms; the selector `X3'` keeps `k = 5`
branches at `L >= 400` ([x9-word-soundness-506.md](x9-word-soundness-506.md)
Sec. 6), so no call is added or hidden: the arm is one more fine method
inside an existing call. The branch constants are unchanged
(`C_eff`, `C_{0,7}^{eff} = 52500 C_eff`, `c_eff = 105000 C_eff`), and
`125 c_eff <= 2^4148` at `Q <= 1021`, so `C = 2^4149` is unchanged. No
union bound over methods is taken: conditional on the training block and
`E`, the first firing method is deterministic and each method's
certification failure is at most `2^{-u-4}`, so the branch budget is
`Pr[E^c] + 2^{-u-4}`. The arm reuses the training block, the groups and
the tag-0 emission, so there is no double counting of reads or calls.

## 11. Imports and epistemic labels

PASS with XA3. The note imports the dense coarse stage and monotone
chain (audited), the fixed-`Q` assembly and selector (audited), the
absorption (audited), the general pattern statistic of Lemma 3.1
(audited in the tail audit; independently spot-checked here), and the
tail arms (audited with RA1-RA6). The only over-broad use I found is the
`H7M^Q` general single-cycle clause (XA3). The note's labels ("PROVED
here", "verified finite", "OPEN", "NOT DONE") are used consistently; no
lower bound and no milestone completion is claimed.

## 12. Gap-map consequences

O1 stays **OPEN**. Recorded as audited progress: the multi-cycle
separation arm is `(P-sound)` for every truth at the unchanged
`52500 C_eff` scale, and `(P-complete)` on `H7M^Q` (with XA3). The
pair-balance obstruction (Theorem 5.1) and its `L <= 87381` consequence
(Corollary 5.2) are recorded for part (iii), with the `gcd > 1` and
`L > 87381` sub-threshold cases open. Part (iv) is unchanged. No other
leaf changes status.

## Verifier

`python3 docs/research/verify_506_x7_multi_audit.py` (104 checks, all
pass) checks: `[A]` the constants from definitions (`C'`, `K_Q(2)`,
`C_Q(2)`, `C_eff`, exact `Qmax`, the `14336` threshold and the
`L <= 87381` cutoff on both sides, `Var_P` supremum, the guard algebra,
exhaustive 2-tolerance separation, and the counterexample to the printed
per-gap display); `[B]` the independent run-based ring engine against
brute force and the full Lemma 7.1 hypotheses; `[C]` the three `L = 400`
instances, their `R3`/`(D)`/lcm/pattern/numerator facts and the
alternative `J = 1` numerators; `[D]` the adjacent-pair identity, the
balance equivalence, the exhaustive `gcd = 1` counterexample search, the
census (697690 / 216 / all `gcd = 4`), the minimal example, and the
`S = C^m W` decomposition; `[F]` the variance lemma by exact enumeration
and the majority bound.

## Ledger

**Question.** Independently audit the unmerged multi-cycle packet for
leaf O1 of #506 at exactly `epsilon = 1/20`: `(P-sound)` of the
multi-cycle separation arm for every truth, uniformly in `B >= L` and
`0 < delta <= 1/8` with a length-blind estimator; the variance bound and
every constant; worst-case `O(nL)` including undersampled inputs; tag 0
and no new selector call in the current composition; the three explicit
instances; Theorem 5.1 and Corollary 5.2 (with the audited `L <= 87381`
cutoff); and whether the open-case list is exactly the complement.

**Result.** PASS with repairs XA1-XA4, all applied. The arm is
`(P-sound)` for every truth: the exact guard makes adjacent candidate
means `2 tol` apart and monotonicity extends this to all pairs, so
Chebyshev plus majority gives the `2^-u` budget without any truth
property. Constants recomputed: `C' = 1252698796`, `C_Q(2) = 626502316`,
`C_eff = C'`, `Qmax = 1021`, `14336*87381 < C' < 14336*87382`,
`4 alpha^4 + 1 = 14575985/2458624`. The instances recompute (two heavy
cycles `400/400`, `399/400`, `57/7`; exact numerators `399`), with the
correction that `J` is not determined by the ring and the decoding holds
for every `J in {0,1,2}` (alternative numerators `39900`, `159201`,
`159600`, `22743`, `2793`). Theorem 5.1 is correct; Corollary 5.2 is
correct with RA2 applied exactly; `H7M^Q` needed the `J = 1` condition;
the open list needed the `L > 87381` sub-threshold case. O1 remains
OPEN; no milestone completion, no lower bound.

**Epistemic class.** Independent audit of analytical proofs modulo named
audited imports; independent exact finite computations (104 checks) as
evidence for the finite claims and for the break attempts only. Repairs
applied to the note are covered by my verifier's checks of the repaired
numerals, not re-audited line by line.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`;
Definition P/V; the imports of the note's Sec. 1.2 at their audited
scopes.

**Evidence.** This note; `verify_506_x7_multi_audit.py` (104 exact
checks, passes); rerun of `verify_506_x7_multi.py` (passes).

**Failed approaches.** Trying to break the separation by making
`H_i H_{i+1} > H H'`: the printed per-gap display fails but the sum
argument does not (XA1). Trying to force `J = 2` from the ring data: the
varying cycles are a data-dependent subset of the heavy cycles; only
`J in {0,1,2}` is structural (XA2). Trying to make the `J >= 2` case with
a non-length-proportional pure-threshold pattern decode through
`H7M^Q` as written: no arm is guaranteed to fire (XA3). Trying to find a
pair-balanced `S = C^m W` with `gcd = 1`: none in the exhaustive range,
and the census has only `gcd = 4`.

**Recommended next packet.** Either (a) prove `J = 2` (or an eligible
chain visiting both heavy cycles) for an explicit instance, e.g. by
exhibiting the eligible list for a deterministic training configuration,
so the multi-cycle arm is exercised unconditionally; or (b) extend
Theorem 5.1 to `gcd > 1`, or exhibit a home-slice pair-balanced truth
with `gcd > 1`; or (c) a sparse coarse stage for `D > n/4`. Then
integration of the multi-cycle packet into `optimal-noisy` with the full
selector call count rechecked.

**Branch and commit.** `research/506-s50-x7multiaudit-20261213`, based on
`origin/research/506-s50-x7multi-20261213` at `df5d9fef` with
`origin/optimal-noisy` merged first; this note, the audit verifier, the
XA1-XA4 repairs to [x7-multi-506.md](x7-multi-506.md) and the O1 update
of [m2-gap-map-506.md](m2-gap-map-506.md) are committed on it (signed).
