# Independent audit of the long-read soundness note (`X9'` length stages, `X7'` at `Q = 2`) (#506, milestone 2)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-x9saudit-20261212`, based on `origin/optimal-noisy` at
`d9308494` (the newest tip was pulled at the start; the audited branch itself
is based on `784542a`, an ancestor of the tip). The audited objects are
`docs/research/long-read-soundness-506.md` (219 lines) and
`docs/research/verify_506_long_read_soundness.py` (208 lines), fetched from
`origin/research/506-s49-x9sound-20261212` at
`90974d06da07b7f200a51c92018a31f55e5a38d5` (one commit on top of `784542a`). I did not write the audited
note, and I did not edit the audited branch. Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate is considered. No Lean, no
manuscript change, and no milestone completion is claimed here (the audited
note claims none either).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Context read on `origin/optimal-noisy` at `d9308494`:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
with
[long-read-branches-shared-verify-audit-506.md](long-read-branches-shared-verify-audit-506.md),
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) with
[short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md),
[dense-long-read-sound-506.md](dense-long-read-sound-506.md) with
[dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md),
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md),
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
[separated-length-certificate-506.md](separated-length-certificate-506.md),
[gap-elimination-markers-506.md](gap-elimination-markers-506.md),
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md), and
the newest-tip R2 closure material
[r2-low-distance-closure-506.md](r2-low-distance-closure-506.md) with
[r2-low-distance-closure-audit-506.md](r2-low-distance-closure-audit-506.md)
and [r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md).

Companion finite check:
[`verify_506_long_read_soundness_audit.py`](verify_506_long_read_soundness_audit.py)
(standard library only; exact integers and `Fraction`s; no floating point,
no randomness, and no import of the audited verifier or of any shipped
verifier). It prints `OK: 842096 long-read-soundness audit checks passed` in
about five seconds.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorems 2.1/3.1: `S* = A^83 C` at `L = 71`, `h = 84` is in `C_506`; `T_0^- = 56059/300`; every score below it; length stages pick 72 and 71 with probability 1; exact reading of what this shows | **PASS with two precision findings**: the length-stage conclusions are exact, but the witness is at `L = 71`, outside the note's own `L >= 400` title (the same construction checks at `L = 400`, `h = 479`), and the numeral 72 uses `h >= L+1`, while the source's written band is `L <= h`, under which the bounded-ambiguity stage outputs 71; both readings still defeat the stage (Sec. 1) |
| 2 | Gap-marker in-band denominator lemma (Lemma 4.1), off-band alias `h = 2L`, `c = 2`, count-2 instances | **PASS with one justification repair**: the substantive rejection conclusion holds on an exact grid, but the literal `round(1/z) = h/c` is false when `c` does not divide `h`, and the `1/64` failure for `c >= 2` is not the source's rare-marker bound (Sec. 2) |
| 3 | Theorem 5.1: `X7'` (P-sound) at `Q = 2`, `C_Q(2) = 626502316 < G = 10^9`, `C_{0,7}(2)`, `c_7(2)`; `Q = 3` forces `C_Q >= 22548731222 > G` | **PASS**: every numeral recomputes exactly and the variance constant `K_Q = 8Q^2R^2+2` is valid at general `Q`; one wording remark on the training-guard sentence; (P-complete) is correctly left open (Sec. 3) |
| 4 | Composition restatement: unconditional set and `C = 2^4149` unchanged; Sec. 6.3 open list complete; nothing open called proved | **PASS for the set and constant; one stale bullet**: the `X8'` bullet predates the newest tip `d9308494`, where equal-length `(LOW-D-C1)` is proved and the `L >= 410` tier-B retune is integrated. The list is conservative, not an overclaim; update it on merge (Sec. 4) |
| 5 | Verifier runs and is exact; merge safety | **PASS**: the shipped verifier prints `OK: 42069 ...` in 0.14 s using only exact integers/`Fraction`s, with no float and no randomness; my independent verifier reproduces the load-bearing numerals. `git merge-tree --write-tree origin/optimal-noisy 90974d06` exits 0; `git rev-list --merges origin/optimal-noisy..90974d06` is empty; the range adds exactly two files (Sec. 5) |

No fatal error was found. The findings are a scope label, a justification
repair, a stale open-list bullet and two minor wording points; none changes a
conclusion of the audited note.

## 1. Item 1: Theorems 2.1 and 3.1, the length-stage witnesses

### 1.1 What I re-derived and recomputed

* **The witness word.** `S* = A^83 C` is primitive (exactly one `C`), and its
  length-71 windows are 13 copies of `A^71` and 71 distinct one-`C` words.
  The spectrum graph is the loop `A^70 -> A^70` with multiplicity 13 plus one
  simple 71-edge cycle through it. `D_s(S*) = 2` for every `s != 0`: rotating
  moves the single `C`, so the two words differ exactly at the old and the new
  `C` position (all 83 rotations checked).
* **The threshold.** At `L = 71`, `b = ceil(log2 71) = 7` and
  `a = ceil(sqrt(16*71*7)) = 90` (`89^2 = 7921 < 7952 <= 8100 = 90^2`), so the
  lowest acceptance threshold is
  `T_0^- = p0 L + (8*0+4)a - 2a = (29/300)*71 + 180 = 56059/300 ~ 186.86 > 71`.
  Every direct mismatch score is an integer in `[0, L] = [0, 71]`, hence every
  score passes every threshold pair `(T_j^-, T_j^+)` for every anchor. The
  empirical frequencies are exactly `z_j^- = z_j^+ = 1`, with no randomness
  involved.
* **Bounded-ambiguity stage.** The first pair (`j = 0`, gap `0 <= 4e`) is
  selected, so `z = 1`. Enumerating `1 <= c <= Q0` and `72 <= h <= 85` with
  `5h < 6L`, the unique maximizer of `c/h` is `(Q0, 72)` for every
  `Q0 = 1..6`; the least minimizer of `|c/h - 1|` is therefore `(Q0, 72)`
  regardless of tie order. All `g = t+2` groups output 72, so Boyer-Moore
  yields `hhat = 72 != 84`. **Convention dependence:** the step `h >= L+1`
  is not in the source's written band. The bounded-ambiguity note states its
  band as `L <= h` (`2 <= L <= h`, `5h < 6L`) in Secs. 1 and 4, and its own
  verifier enumerates `h` from `L`. Under that convention the minimizer at
  `z = 1` is `(Q0, L)`, and the stage outputs `71`, not 72. Either numeral is
  a wrong length for `h = 84`, so the defeat conclusion is unchanged, but
  the exact output (and hence which generator runs next) depends on an
  unstated enumeration convention. `S*` is off the premise `(A)` for every
  `Q0`: `A_Q(Q0) >= 47` gives `a_h >= 167`, so the threshold
  `2k + 12(Q0+1)a_h >= 26 + 24*167 = 4034` exceeds `D_s = 2`, while
  `|H0| <= 6 < 84` leaves an `s != 0` outside any candidate subgroup.
* **Separated stage.** The same `p0 L + 2a = 56059/300 > 71` makes the
  success probability exactly 1, so `z = 1`, `1/z = 1`, and `round(1) = 1` is
  outside `[L, 6L/5) = [71, 85.2)`: every group returns the fallback
  `L = 71`, and the majority selects 71. The premise needs
  `D(S) >= 2k + 5a_h = 26 + 5*97 = 511` (`a_h = ceil(sqrt(16*84*7)) = 97`),
  while `D(S*) = 2`.

So both theorems' substantive conclusion holds: the length stages
deterministically mis-report. Theorem 2.1's specific numeral `72` is correct
under the `h >= L+1` convention and becomes `71` under the source's written
`L <= h` band; Theorem 3.1's `71` is unambiguous.

### 1.2 `S*` is in `C_506` (checked independently)

`C_506` requires the own-length `L`-spectrum fibre to be a singleton **up to
rotation** ([composition3-promise-506.md](composition3-promise-506.md)
Sec. 1.1). The note cites Lemma 3.3 of
[short-read-shared-verify-506.md](short-read-shared-verify-506.md), which
states `A^{h-1}C in C_506`. I rechecked the underlying argument rather than
the citation: in the spectrum graph every edge label contains one `C` at
most, exactly one edge ends in `C` (the first path edge), and all other edges
end in `A`. An Euler circuit spells a linearisation of length `L+h-1` with
exactly one `C`, whose length-`h` prefix has `h-1` `A`s and one `C`, i.e. is a
rotation of `S*`. The prefix is a rotation for every possible number
`k = 0..h-L` of loops traversed before the path. My verifier checks this
structure exactly (loop multiplicity, simple path, unique `C`-ending edge,
`L-1`-periodicity at the seam) and validates the reasoning against brute-force
enumeration of the full fibre for nine small instances
`(h,L) = (3,2),...,(8,5)`. The conclusion holds.

Two remarks on this sub-item, neither blocking. First, the shipped verifier's
block B checks primitivity, the window multiset, balance and connectivity, but
not the fibre property itself; the fibre rests on the analytical loop-plus-path
argument (as the note's wording "singleton-fibre instance structure" suggests).
Second, the proof of the cited Lemma 3.3 says "exactly one circuit up to
rotation", which undercounts Euler circuits: there are `(h-L)!` interleavings
of the identical loops. Its conclusion is nevertheless correct for the reason
above (all circuits spell rotations of the same word). This is a pre-existing
expository point in an audited note, not a defect of the audited note.

### 1.3 Scope finding: `L = 71` versus the title's `L >= 400`

The note is titled "at `L >= 400`", but the witness is at `L = 71`. At
`L < 400` the composition is covered by `SHORT`, and the X9' branches are
scheduled (conditionally) only at `L >= 400`, so the instance as written is
outside the regime the title names. This does not invalidate the theorems
(they are statements about the estimators, which are defined for `L >= 2`),
and the note itself is careful not to schedule X9'. But the mechanism should
be exhibited in scope. My verifier checks the same construction at `L = 400`,
`h = 479`:

* `b = 9`, `a = 240`, `T_0^- = 11600/300 + 480 = 1556/3 > 400`;
* `5h = 2395 < 2400 = 6L` and `h < 2L`;
* the minimizer is `(Q0, 401)` for every `Q0 = 1..6`, and the separated
  fallback is 400;
* `D_s = 2`, `a_h >= 451`, so both premises fail;
* the fibre is singleton by the same loop-plus-path check.

So the finding is about the label and the chosen instance, not about the
mathematics; adding the `L = 400` instance (or stating a general-`L` family)
would remove it.

### 1.4 What this does and does not show

It defeats the **length stage** of the bounded-ambiguity and separated
candidates. It does not defeat their word-level (P-sound): after the wrong
length is selected, the second-half generator runs at a length that is not
the truth's, and none of the audited statements controls its off-premise
completion (the note names this exact gap). It is also not an impossibility
proof for linear time or for any branch: a failed construction is not a lower
bound. The audited note says all of this explicitly, and I agree with its
reading.

## 2. Item 2: the gap-marker denominator lemma, the alias, count-2 instances

### 2.1 Lemma 4.1: what holds

Let `L <= h < 4L/3`, `q = L-d >= L/10`, `c >= 1`, and assume
`|z - c/h| < 1/(16L^2)`. Since `h^2 < 16L^2/9 < 2L^2`, we have
`1/(16L^2) <= 1/(8h^2)`, and inversion gives
`|1/z - h/c| < 1/7 < 1/2` for `z > 0` (the source's algebra, using `c >= 1`).
Hence:

* `c = 1`: `round(1/z) = h`;
* `c >= 2`: `round(1/z) < h/c + 1 <= h/2 + 1 <= 2L/3 + 1 <= L` for `L >= 3`
  (and directly for `L = 2`), so the rounded length is below the accepted
  band `[L, 4L/3)` and the group returns `L`.

My verifier checks the inversion bound and both conclusions exactly for every
`L = 2..100`, every `h < 4L/3`, every `c = 1..h` and perturbations
`+/-1/(32L^2)`.

### 2.2 One literal defect and one justification repair

* **Literal `round(1/z) = h/c`.** `round(1/z)` is an integer, while `h/c`
  need not be. Example: `L = 10`, `h = 12`, `c = 5`, `z = 12/5` exactly
  satisfies the hypothesis, but `round(5/12) = 0 != 12/5`. The substantive
  conclusion (`round(1/z) < L`, hence rejection) still holds. The lemma should
  say "returns `h` when `c = 1`, and a value below `L` when `c >= 2`".
* **The `1/64` failure for `c >= 2`.** The source's variance bound
  `9R^2/q + 1/q^2` is derived for a **count-one** marker ("a variance bound
  for a rare marker, not for arbitrary patterns",
  [gap-elimination-markers-506.md](gap-elimination-markers-506.md) Sec. 4).
  For general `c` the conditional mean lies in `[0, min(c,q)/q]`, and the
  elementary bound is `9R^2/q + 1/4`; with the source group size
  `m = 2^14 * 5860 * L^3` this is exactly `1/64` at `L = 400` and exceeds
  `1/64` at `L = 1000` (my verifier: `1/64` exactly at 400, larger at 1000 and
  4000). So hypothesis (ii) for `c >= 2` is an additional assumption, not an
  imported consequence of the source's Chebyshev event. The lemma is stated
  conditionally, so it remains valid; moreover rejection for `c >= 2` needs a
  much weaker downward deviation (about `1/(4L)`, since `c/h >= 1/h > 3/(4L)`
  while in-band rounding needs `z < 1/L`), which the crude variance bound does
  give with huge margin. This is a justification repair, not a gap in the
  rejection conclusion.

### 2.3 The off-band alias and the count-2 instances

The alias arithmetic is exact: for `h = 2L` and `c = 2`, `h/c = L` lies in
the accepted band `[L, 4L/3)`, while inside the premise band `h < 4L/3` a
count `c >= 2` gives `h/c < 2L/3 < L`. Note `h = 2L` is outside the source's
premise `3h < 4L`, which is exactly why the alias is called off-band.

I independently verified the exhibited word
`W1 = AACGAAAATAAAATAAAAAAAAAA` at `L = 12`, `h = 24`: it is primitive, its
BEST Euler-circuit count is exactly 1 (my own exact determinant, so the
spectrum fibre is a singleton), and the single-`T` labelled pattern has total
cyclic count 2 (`sum over windows of #T = 24 = 2*12`), so `h/c = 12 = L`. The
note correctly labels these as aliasing-arithmetic witnesses, not end-to-end
certificate defeats: whether discovery selects such a pattern and whether
recovery completes at the wrong length remain open (gaps (a)-(c) in the note).

## 3. Item 3: Theorem 5.1, `X7'` (P-sound) at `Q = 2`

### 3.1 Numerals, recomputed

* `R = 2^{2Q} = 16`, `K_Q = 8Q^2R^2 + 2 = 8*4*256 + 2 = 8194`.
* The group-size absorption is `m >= 2^14 K_Q M` with `M = U^4/L`, using
  `m+1 >= 3C_Q M/14` (`m >= n/(2g)-1`, `g = u+4 <= 7u/3`). With `M >= 8` it
  suffices that `12C_Q - 56*2^14 K_Q >= 7`. At `C_Q = 626502316` the left
  side is 16; at `C_Q - 1` it is 4. So `626502316` is exactly the least
  integer, since `(7+56*2^14*8194+11)//12 = 626502316`.
* Conditions (i) `626502316/9 >= 16384` and (iii) `626502316 < 10^9` hold.
* `C_{0,7}(2) = 626502316*52500 = 32891371590000` and
  `c_7(2) = 2*626502316*52500 = 65782743180000`; `125*c_7(2) ~ 8.22*10^15`
  and `125*C_{0,7}(2) ~ 4.11*10^15` are far below `2^4148`.
* Failure budget: `1/128 + 1/16 = 9/128 < 1`; short-pattern per group
  `256*8194/(2^14*8194) = 1/64`; large-gap needs `16*64 <= 2^14*8194`.
* `Q = 3`: `K_Q = 8*9*4096 + 2 = 294914`, and the minimal sufficient
  constant is `(7+56*2^14*294914+11)//12 = 22548731222 > 10^9`. `K_Q` is
  strictly increasing in `Q`, so no `Q >= 3` fits the `G` envelope on this
  sufficient condition. This is a statement about this proof route, as the
  note says; it is not an impossibility.

### 3.2 The variance constant at general `Q`

From the source: the pattern degree is `r <= 2Q`, each summand is bounded by
`R = 2^{2Q}` (indeed by `(59/56)^{2Q} < 2^{2Q}`), `q >= L/2`, and `d >= 1`.
Then `r^2R^2/q <= 8Q^2R^2/L` and `d^2/q^2 <= 2d^2/L` for `L >= 2`, so
`Var(Z) <= K_Q d^2/L` with `K_Q = 8Q^2R^2 + 2`; at `Q = 2` this is 8194. My
verifier checks the inequality on a grid in `Q, L, q, r, d`. This is the one
place where the `Q = 2` extension could have failed, and it does not.

### 3.3 The (P-sound) assembly

I re-derived the assembly of
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
Theorem 3.1 with `K_Q = 8194` and `C_Q = C_Q(2)`. Guard failures abstain; on
the training event `E` (failure `2^{-u-7}`) each of the three fine methods is
sound for every truth (the singleton uses the singleton-fibre promise; the
large-gap method uses `Delta^2 >= L V^L` and the count-one word; the
short-pattern method uses only the annihilation invariant and `Var(Z)`), and
the majority fails with `2^{-2g} <= 2^{-u-4}`. The total is
`2^{-u}(1/128 + 1/16) < 2^{-u}`. Nothing uses `(D)` or `(A)-(E)`, so the
theorem quantifies over all truths as claimed.

One wording remark: the parenthetical in the proof derives the training guard
`n1 >= 16384 U^2 V^L a` from `C_Q(2)/9 >= 16384` and `a <= 3Lu`. That also
needs `U >= L sqrt(V^L)` (supplied by `(D)` in the completeness setting), and
it can fail for an arbitrary truth with `U = L`. For (P-sound) this is
harmless: the proof assumes all guards pass, and a failed training guard
means abstention. It matters only for the (P-complete) half, which is
correctly left **OPEN**: the firing argument on `(C2)` at `J <= 2` is not
attempted, and the note says so.

## 4. Item 4: the restated composition

The unconditional set
`U_aud'' = {L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^0 (Q = 1)` and the
constant `C = 2^4149` are exactly those of the preceding audited note
([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
Theorem 5.2); no new branch is scheduled, so Theorem 6.2 is a repeat of an
audited proof and I found no change. The bookkeeping `125 c_q < 2^4148` for
every scheduled branch, the ceiling `2^4148 + 1 <= 2^4149`, and the dispatch
terms `(4/3)G/c_B = 7*10^13`, `4G_=/c_= = 4*10^13` all recompute exactly; the
binding term is `SHORT` (`125*2^4140 < 2^4147`).

The Sec. 6.3 conditional theorem is correctly labelled conditional, and
nothing open is called proved: `H7^2` (P-complete) at `Q = 2`, all three X9'
word-level (P-sound) statements, the partial-rotation selector, the `Q >= 3`
X7' envelope, `X8'` on `R2_open`, `X10'` on `R0`, and the near-periodic pieces
are all marked open.

The one stale bullet is `X8'`. It lists `(LOW-D-C1)` as open and "the
`L >= 410` tier-B retune" as pending. At the newest tip `d9308494`, the
equal-length case of `(LOW-D)` and `(LOW-D-C1)` are proved by
[r2-low-distance-closure-506.md](r2-low-distance-closure-506.md) (audited in
[r2-low-distance-closure-audit-506.md](r2-low-distance-closure-audit-506.md);
unequal-length `(LOW-D)` remains open), and the tier-B retune is integrated by
[r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md). The bullet
is conservative (it names more open than is actually open), so it is not an
overclaim, but it is no longer "exact" at the tip; it should be refreshed when
the branch is merged.

## 5. Item 5: the verifier and merge safety

### 5.1 The shipped verifier

`python3 verify_506_long_read_soundness.py` prints
`OK: 42069 long-read-soundness checks passed` in 0.14 s. It imports only
`fractions`, `itertools`, `math` and `collections` (the `combinations` import
is unused), uses exact integers and `Fraction`s, and contains no floating
point, no randomness and no external data. I read every block: the arithmetic
comparisons are exact, and the witness instances are small enough to be
exhaustive. One documentary mismatch: the note's Sec. 7 says block G checks
`(k+1) <= 16`, but the script does not literally check it (it is trivially
true for `k = 5`); everything load-bearing is checked. My independent
verifier re-derives the key numerals (`T_0^-`, the minimizers, `D_s`, the
`A_Q` table from the partial-rotation formula, `K_Q`, the minimal `C_Q` and
`C_Q(3)`, `C_{0,7}(2)`, `c_7(2)`, the variance algebra, the gap-marker grid
and the BEST count of `W1`) without importing any shipped script.

### 5.2 Merge safety

At `origin/optimal-noisy = d9308494` (the newest tip):

* `git merge-base origin/optimal-noisy 90974d06` is `784542a`, an ancestor of
  the tip; the audited branch does not contain the tip, which is expected.
* `git merge-tree --write-tree origin/optimal-noisy 90974d06` exits 0 (clean;
  the two added files do not exist on the tip).
* `git rev-list --merges origin/optimal-noisy..90974d06` is empty: no merge
  commits. The range is one commit adding exactly
  `docs/research/long-read-soundness-506.md` and
  `docs/research/verify_506_long_read_soundness.py` (427 lines).
* The audited branch was not edited by this audit.

## 6. Finite verifier

`python3 docs/research/verify_506_long_read_soundness_audit.py` (842096 exact
checks, about five seconds) checks:

* **A** the X9' stage witnesses at `L = 71` and `L = 400`: `T_0^- > L`, band
  inequalities, unique length minimizer per `Q0`, reciprocal fallback, and the
  exact `7/84 = 6/72` alias;
* **B** `C_506` membership of `A^{h-1}C`: the loop-plus-path structure, the
  unique `C`-ending edge, the seam periodicity, and brute-force fibre
  enumeration on nine small instances; `A_Q` computed from the
  partial-rotation formula and the premise thresholds for all `Q0`;
* **C** `X7'` at `Q = 2`: `K_Q`, guard absorption, minimality, conditions
  (i)/(iii), `C_{0,7}(2)`, `c_7(2)`, failure budget, the `Q = 3` exceedance,
  monotonicity, and the variance algebra at general `Q`;
* **D** gap-marker: the in-band rejection grid for Lemma 4.1, the literal
  counterexample, the crude `c >= 2` Chebyshev values, and the explicit
  `L = 12`, `h = 24` count-2 instance (BEST count 1, `T` count 2);
* **E** composition: `125 c_q < 2^4148` for every scheduled value, the
  ceiling, the dispatch terms, and `K >= 6L/5` for all `L = 2..500` plus
  `L = 1000, 4000`.

## Ledger

* **Question.** Independent audit of `long-read-soundness-506.md` at
  `90974d06`: are Theorems 2.1/3.1 (X9' length-stage witnesses from
  `S* = A^83 C`, `T_0^-`, `S* in C_506`) correct and correctly read; is
  Lemma 4.1 (gap-marker denominator) sound with the alias and count-2
  instances; is Theorem 5.1 (X7' (P-sound) at `Q = 2`) correct with
  `C_Q(2) = 626502316 < G`, `C_{0,7}(2)`, `c_7(2)` and the `Q = 3`
  exceedance; is the composition restatement unchanged with a complete open
  list and nothing open called proved; does the verifier run and is it exact;
  does the branch merge cleanly into the newest tip?
* **Result.** Yes to all items, with findings that do not change a
  conclusion. Item 1 PASS with two precision findings: the witness is at `L = 71`
  while the note's title says `L >= 400` (the same construction checks at
  `L = 400`, `h = 479`), and the bounded-ambiguity numeral `72` presumes
  `h >= L+1` whereas the source's written band is `L <= h` (then `71`). Item 2 PASS with a
  justification repair: the literal `round(1/z) = h/c` fails for `c` not
  dividing `h` (explicit example), and the `1/64` failure for `c >= 2` is an
  extra assumption, not the source's rare-marker bound; the rejection
  conclusion holds. Item 3 PASS: all numerals recompute and the `Q = 2`
  variance constant is valid; (P-complete) is correctly open. Item 4 PASS for
  the set and `C = 2^4149`; the `X8'` bullet is stale relative to
  `d9308494`. Item 5 PASS: exact verifier, clean merge, no merge commits.
* **Epistemic class.** Independent audit: re-derived analytical steps, exact
  finite checks, documentary cross-checks against the audited sources. No new
  estimator, no lower bound, no Lean, no milestone completion.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; oriented
  uniform-start common-length reads; primitive circular truths with
  singleton own-length spectrum fibre; `N*` with a comparator that knows `B`
  but not `h`; Definition P with Definition V; the audited branch statements
  at their corrected scopes.
* **Evidence.** The audited note and verifier at `90974d06`; the context
  notes and audits at `origin/optimal-noisy = d9308494`; the re-derivations
  of Secs. 1-4; `verify_506_long_read_soundness_audit.py` (842096 exact
  checks); the merge-tree and merge-commit checks of Sec. 5.2.
* **Failed approaches.** Reading a length-stage defeat as a word-level
  (P-sound) violation or as an impossibility (the generator's off-premise
  behaviour is uncontrolled; the note says so). Reading `S* in C_506` from
  balance and connectivity alone (the fibre needs the loop-plus-path
  argument). Taking the `1/64` Chebyshev event for `c >= 2` from the
  rare-marker variance bound. Treating `C_Q < G` as an impossibility for
  `Q >= 3` (it is a property of this sufficient condition). Using the
  `L = 71` witness as if it were already an `L >= 400` instance (the
  mechanism extends, but the instance should be checked there). Reading
  `hhat = 72` without the `h >= L+1` convention (the source's band is
  `L <= h`, which gives 71).
* **Recommended next packet.** (i) Add the `L = 400`, `h = 479` instance (or
  a general-`L` family) to the audited note, state whether the length
  enumeration includes `h = L`, and restate Lemma 4.1 as
  "`c = 1` recovers `h`; `c >= 2` rounds below `L`". (ii) Prove the rejection
  for `c >= 2` from the weaker deviation bound so the `1/64` parenthetical is
  not needed. (iii) (P-complete) at `X7'` `Q = 2` on `(C2)` (`J <= 2` firing).
  (iv) Off-premise generator analysis for one X9' subclass, or a full
  word-level witness. (v) Refresh the `X8'` bullet after merging the newest
  tip.
* **Branch and commit.** `research/506-s49-x9saudit-20261212`, based on
  `origin/optimal-noisy` at `d9308494`; this note and its verifier are
  committed on the branch (signed).
