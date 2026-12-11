# Independent audit of the `B = L` pairwise-guard note: the transfer, the composite negative findings and the reduction stand, with repairs to the test constant and to two population statements (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-bpaudit-20261211`, based on `origin/optimal-noisy` at
`5d05a00` (newest tip; the audited note was based on `8bb17e9`). The
auditor did not write the audited note. The audited object is
`docs/research/full-read-pairwise-guard-506.md` together with
`docs/research/verify_506_full_read_pairwise_guard.py` on
`origin/research/506-s49-blpair-20261211` at `0f1db52`. The audited branch
was not edited. This audit settles no milestone, makes no Lean claim and
changes no goal.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506, milestone 2; exactly `epsilon = 1/20`
symmetric substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output). Nothing outside that lock is considered: no other
noise rate, no general lower bound, no milestone claim.

Context notes read and used, at their audited statements:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V/`VERIFY_u`, `X10'`, yardstick `X5` items 1-4, `X2'`);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md) (the
two-point bound Theorem 2.6, Corollary 2.7 at `6N*`, Proposition 2.8,
Theorem 4.2, the GLR cost);
[r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)
(`Bcap`/`Kguard`, the `40/21` repair, the `WinSep` gap lemma);
[r1-length-composite-506.md](r1-length-composite-506.md) with
[r1-length-composite-audit-506.md](r1-length-composite-audit-506.md) (the
same ported to R1 with `J >= L+1`);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(spike lemma, exact-match and order-`L` refutations, doubled family,
polynomial bounds `36L^5`/`160L^5`, the placement-average repair);
[full-read-coupled-guard-506.md](full-read-coupled-guard-506.md) with
[full-read-coupled-guard-audit-506.md](full-read-coupled-guard-audit-506.md)
(the exact `d_g` gaps, McDiarmid repair, `WinSep`-conditional slice with the
`B > L` scope repair);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) with
[full-read-blocks-abstain-audit-506.md](full-read-blocks-abstain-audit-506.md)
(now integrated on the newest tip: Theorem A PASS with repairs, Claim 5
FAIL; the cyclic-estimator spectrum repair and the `x = 0` lag repair);
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with
[nstar8-audit-506.md](nstar8-audit-506.md) (cross-length `(US)` OPEN,
Proposition 4.1 `p_S != p_T`);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(§7, the adjacent-length lower bound behind `X5(2)`);
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
§6.5 (`(O3)` open, precision unstated).

Companion independent verifier:
[verify_506_full_read_pairwise_guard_audit.py](verify_506_full_read_pairwise_guard_audit.py)
(standard library only; exact `Fraction`/integer arithmetic except lines
labelled NUMERIC; `67` checks). Recorded output is in §6.

Labels: **proof** (re-derived here), **imported** (audited note),
**verified finite** (exact bounded computation, evidence only), **numeric**,
**open**.

## 0. Summary of verdicts

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | Theorem 1: at `B = h`, `n0 D(q_g,q_S) >= ((u-2)ln2)/2` and `n0 minKL >= (u-2)ln2` with `n0 = N*(h,L,2^-u)`; oracle Bayes test at `6N*`; `KL` necessary but not sufficient | **PASS** (§1) |
| 2 | Theorem 2: enumeration/GLR is `Omega(MnL)` under `(O3)` with `M` exponential in `Bcap`, per-pair exponent `u + ceil(log2 M)`, exponential sufficient `C0`; absolute `C0` only for `M = O(1)` | **PASS with a precision repair** (§2.1) |
| 3 | Theorem 3: the nearest-window uniform gap does not transfer to `|g| = L` (negative for `A^LC` from `L = 24`; exponentially small for the doubled family) | **PASS** (§2.2) |
| 4 | §5.2: fixed-span/fixed-order marginals have exactly zero gap on the doubled family; exact-match counts have exponentially small gap; the inverse-law form fails completeness by the spike lemma | **PASS** (§2.3) |
| 5 | §5.4: the blocks rounded spectrum/pair statistics have zero population gap on `S_a` | **PASS with stated repairs** (§2.4): the `lambda` spectrum is not the branch's cyclic population (the rounded parse survives); the zero is a population-rounding statement, and a scalar admissible coordinate is needed |
| 6 | §5.4: explicit `D` bound times `X5(2)` and "therefore" the oracle test separates `S_a` from `g_a` at `6N*` | **PASS with a repair** (§2.5): the explicit product is `~1.6e-8`, far below `((u-2)ln2)/2`; the separation is Theorem 1's, not the display's |
| 7 | Lemma 4.1: `(BL-GAP)` implies a `P`-sound `O(nL)` guard | **PASS with stated repairs** (§3.2): the displayed `t = sqrt(8(u+3)/m')` does not close uniformly in `u` for fixed `C0`; an absolute `t = sqrt(C/m')` does |
| 8 | `(BL-GAP)`/`(GUARD_BL)` statements; `(BL-GAP)` sufficient, not necessary; no impossibility claimed | **PASS with a quantifier repair** (§3.1, §3.3) |
| 9 | The 100-check companion verifier tests the claims it names | **PASS with minor repairs** (§4) |

No central claim of the audited note is a **FAIL**. The two substantive
repairs are the constant in Lemma 4.1's proof and the population/pair
wording in §5.4; both leave the conclusions intact.

## 1. Claim 1: the pairwise separation transfers at `B = h`

### 1.1 Re-derivation of the two-point bound

Fix `L >= 2`, `u >= 3`, `g, S in C_506(L)` with `|g| = L` and
`|S| = h > L`, and put `n0 = N*(h,L,2^-u)`. At ceiling `h` the class
`{T in C_506 : |T| <= h}` contains both words, and by definition of `N*`
an estimator `A*` (allowed to depend on `B = h`) has
`sup_T Pr[output not a rotation of T] <= 2^-u`.

Induce the pair test "declare `g` iff `A*` outputs a rotation of `g`".
Under `S` this errs only when `A*` fails on `S`, probability `<= 2^-u`.
Under `g` it errs when `A*` outputs the `S`-class; since `S` is not a
rotation of `g` (lengths differ), this is contained in `A*`'s failure
event on `g`, again `<= 2^-u`. So the minimax pair error satisfies
`e_{n0} <= 2^-u`.

The necessity chain (r2-composite-check Lemmas 2.1 and 2.3, audited) is,
with `D = D(q_g,q_S)` and `TV_n` the tensor total variation,

```
e_{n0} <= 2^-u  =>  TV_n >= 1 - 2^{1-u}
                =>  e^{-2n0 D} <= 1 - TV_n^2
                   <= 1 - (1 - 2^{1-u})^2
                   = 2^{2-u}(1 - 2^-u) <= 2^{2-u},
```

so `n0 D >= ((u-2) ln 2)/2`. Every direction is correct: the first step is
`e_n >= (1-TV_n)/2` (not an equality), the second is
Bretagnolle-Huber `TV <= sqrt(1-rho^2)` with `rho^n = e^{-nD}`, and the
last is the exact dyadic identity, which my verifier checks for
`u = 3..300` together with `2^{2-u}(1-2^-u) <= 2^{2-u}`.

The `KL` form follows from `D <= min(KL(P||Q),KL(Q||P))/2` (Jensen on the
affinity, r2 Lemma 2.4): `n0 minKL >= 2 n0 D >= (u-2) ln 2`. Correct.

Sufficiency at `6N*`: at `n >= 6n0`,
`nD >= 6 * ((u-2)ln2)/2 = 3(u-2) ln 2 >= u ln 2` iff `2u >= 6`, i.e.
`u >= 3`. The Bayes test `declare g iff q_g >= q_S` has both errors
`<= e^{-nD} <= 2^-u` (Lemma 2.2, whose statement has `P`/`Q` interchanged
but whose proof is correct; audit repair, not a mathematical error).
`C0 = 6` is the minimal integer threshold: the sharp value of
`2u ln2 / ((u-2)ln2 - ln(1-2^-u))` at `u = 3` is `5.0308...` (NUMERIC in my
verifier; the note's displayed `2u/(u-2)` is a non-sharp lower bound, as
the source audit says).

Finally `B >= h` and `N*` is nondecreasing in `B` (`X5(1)`), so
`n >= 6 N*(B,L,2^-u)` implies `n >= 6n0`: the honest-budget statement at
`B = h` is the weakest one and is enough. The note's use of the
truth-forced budget `B = h` is exactly right.

Verdict: **PASS**.

### 1.2 `KL` is necessary, not sufficient

`(2.B)` is a necessary condition. The abstract three-point family of
r2-composite-check Proposition 2.8 has `minKL -> 1` while `D ~ 1/M`, so
`minKL/D -> infinity`: a lower bound on `minKL` alone does not give a
lower bound on `D` at the same scale. The source audit passes the
proposition (its sketch calls a `Theta(p)` term `o(p)`; the conclusion is
correct), and the audited note is explicit that the family is not a
read-law pair and that boundedness of `minKL/D` over read-law pairs is
neither proved nor needed. The audited note's verdict is therefore
carefully scoped. My verifier reproduces `KL(S||g) = 0.5094...` for the
`L = 2` score witness (`g = AACC`, `S = AC`), where the `T_g` law is
identical, so `KL > 0` while the score is blind.

Verdict: **PASS**.

## 2. Claim 2: the negative findings for the composite `O(nL)` route

### 2.1 Theorem 2 (enumeration/GLR): exponential in `Bcap`, conditional on `(O3)`

Re-derived. With `Bcap = max{L, max{b : 1000 b^4 u <= nL}}`, the number of
rival words of length at most `Bcap` is `M = sum_{h<=Bcap} 4^h`, and
`4^{Bcap} <= M <= (4/3)4^{Bcap}` (my verifier, exact). The union bound with
per-pair error `2^{-u'}` needs `M 2^{-u'} <= 2^{-u}`, i.e.
`u' >= u + ceil(log2 M)`; converting `N*(B,2^{-u'})` to `N*(B,2^{-u})` by
`X2'(c)` costs `5^{ceil((u'-u)/2)}`, exponential in `Bcap`. Theorem 4.2 of
the composite-check note is the `M = O(1)` list case with
`C0 = 6 * 5^{ceil(ceil(log2 M)/2)}`, and the GLR cost
`O(4^{Bcap} nL)` under `(O3)` (`O(4^{Bcap} n Bcap L)` without) is an upper
bound only.

Precision repair. If rivals are counted as **rotation classes** (the
natural count, since `q_S` is rotation invariant), the number is
`Theta(4^{Bcap}/Bcap)`, so `ceil(log2 M) = 2Bcap - O(log Bcap)`, not
`2Bcap - O(1)`; my verifier checks the `O(log B)` loss exactly
(`ceil(log2(M/B)) >= 2B - ceil(log2 B) - 1`). The `O(1)` form is correct
for the word count, which is a legitimate (wasteful) union bound. The
qualitative conclusion - exponential `C0` for this route - is unchanged.

Also, `(O3)` is stated in the sources for branch-produced `g` with
`|g| <= B`; applying it to every rival `R` of length `<= Bcap` is a
stronger assumption. The note labels `(O3)` open (correctly, middle-band
certified audit §6.5) and proves no lower bound, so this is a scope remark,
not an error: `O(MnL)` is the cost of the literal enumeration under that
assumption, and no `O(nL)` lower bound for all composite tests is claimed.

Verdict: **PASS with the precision repair** (state the rival count; the
exponent is `2Bcap - O(log Bcap)` for classes).

### 2.2 Theorem 3 (nearest-window `d_g`): both directions fail

Re-derived at fresh parameters. For `T = A^{L-1}C` and `S_1 = A^L C` my
independent exact enumeration of the read laws at `L = 2..6` reproduces
the formula

```
E_{S_1}[d_T] - E_T[d_T] = (14/15)/(L+1) * [(59/60)^{L-1} + (19/20)^{L-1} - 1],
```

and the bracket is positive at `L = 23` and negative from `L = 24` (exact,
checked up to `L = 200` for monotonicity). For the doubled family with
`b = 3` (a fresh `b`) at `L = 5,6,7` the enumeration reproduces

```
E_S[d_T] - E_T[d_T] = ((L-b-1)/(2L)) * (196/225) * [(59/60)^{L-2} + (19/20)^{L-2}],
```

and for `b = 8` the exact bound `<= (392/225)(59/60)^{L-2} < 1/8` holds at
`L = 100,200,300`. The needed test-read count `m' >> 400L/gamma^2` exceeds
`160 C0 L^5` at `L = 1500` for `C0 = 10^6` (exact), so no fixed `C0`
resolves the doubled family through the mean. The `WinSep` hypothesis is
exactly what the r2len gap lemma buys (audited), and `T` is not `WinSep`
(minimum window distance `2`). The two-sided-variant remark and the
`C0 = Omega(L)` correction are the coupled audit's.

The note also correctly says that `d_g/L` costs `O(L^2)` per read naively,
so it is not even admissible; the refutation is of the proposed statistic,
as the note states in §4. Scope honest.

Verdict: **PASS**.

### 2.3 §5.2: fixed-span, fixed-order and exact-match gaps

Re-derived. Lemma 4.2 of the length-guard note (audited PASS) gives exact
equality of every clean pattern frequency of span `<= b` between
`S_{L,b} = A^{2L-2-b} C A^b C` and `T = A^{L-1}C`; hence every read
marginal on coordinates of span `<= b` is equal (the channel is
coordinate-wise and identical), and any `phi_g` measurable with respect to
such a marginal has `gamma = 0` exactly. My fresh exact counts at
`(L,b) = (22,8)` and `(30,9)` confirm: `k`-mer laws agree for `k <= b+1`,
the `(C,C)` pair frequency differs only at lag `b+1`, and all
`5988`/`8440` span-`<= b` patterns of size `<= 3` agree.

Exact-match counts: for every truth and window `w`, `q(w) <= (19/20)^L`
(every channel factor is at most `19/20`), so both per-read means are
`<= L(19/20)^L` and `|gamma| <= L(19/20)^L`; with
`N*(L+1,L,1/8) <= 36L^5` (audited) the product
`gamma^2 N*/u -> 0`. Correct.

Inverse-law form: the spike lemma (audited) makes every inverse statistic
exponentially small except on exponentially rare spike reads, so the
threshold forms `tau <= 1/(2L)` fail completeness. The note correctly says
this is a variance failure, not a `(BL-GAP)` failure. Correctly scoped to
the stated threshold forms.

Verdict: **PASS**.

### 2.4 §5.4: the blocks rounded statistics on `S_a`

Independently recomputed at a fresh member `a = 210` (the note's verifier
runs the family loop for every `a in [200,223]` and the fibre distinctness at
`a = 200,221,223`; the blabst audit's verifier checks all 24):

* `S_210` has length `1601`, is primitive, and its cyclic `9`-mer counts are
  `(A^9,C^9,G^9) = (407,967,195)` plus `32` unit boundary windows.
* The `lambda = 1600/1601` model gives rounded counts parsing to
  `(S_A,m_2,m_4) = (423,974,203)` with minimum half-integer margin
  `333/3202 > 1/10`.
* The branch's actual cyclic-estimator population (§2.1 of the blabst
  audit: `(L-8)` unwrapped offsets plus the eight wrapped ones, divided by
  `h`) gives `(651184,1547192,311992)/1601`, also parsing to `(423,974,203)`
  with minimum margin `349/3202 > 1/10`; the two models round identically
  for every window.
* The inverse-channel pair population `((L-d)Q_d(G,C) + d Q_{d+1}(G,C))/h`
  (formula (2.4); I re-derived the mixture identity by exact read
  enumeration on small words, using the inverse-channel estimate, which is
  the quantity the branch forms) rounds to the candidate's exact pair
  vector at the grid lags `x = 0,100,...,1300`, every value is more than
  `1/4` from a half-integer, and the split search matches uniquely at
  `s = a = 210`.

The audited note labels the blabst note **unaudited**; at the newest tip it
is audited (`Theorem A` PASS with repairs, `Claim 5` FAIL). That update
strengthens rather than weakens the note's use, but the label is now
outdated.

Two stated repairs:

1. The spectrum population displayed in the note is the `lambda` model,
   not the branch's cyclic-estimator mean. The rounded parse and the
   margins survive (audit repair), so the finite facts used are true, but
   the word "population" should name the cyclic model.
2. "Gap zero after rounding" is a statement about rounded expectations.
   The actual rounded statistic is concentrated on the candidate vector
   under both `S_a` and `g_a`, so its mean gap is exponentially small
   rather than exactly zero; that still refutes `(BL-GAP)` at the required
   polynomial scale. Also, `(BL-GAP)` is a scalar template: the pair
   vector must be reduced to a scalar admissible coordinate (e.g. one
   normalized coordinate, or the indicator that the rounded vector equals
   the candidate's) for the refutation to instantiate it.

Verdict: **PASS with these repairs**.

### 2.5 The explicit-`D` display in the `S_a` paragraph

The note writes `D >= (98/225)/(1600^2 1601^2) ~ 6.7e-14` and
`N* >= c_B 1601^4 u/1600`, then "The oracle pairwise test therefore
separates `g_a` from `S_a` at six times the truth-forced budget". The
conclusion is true by Theorem 1, but it does not follow from the displayed
bounds: their product at `u = 3` is `1.56e-8` (exact, my verifier), many
orders below `((3-2)ln2)/2 = 0.3466`. The display only proves `D > 0`
explicitly. Repair: attribute the `6N*` separation to Theorem 1 alone, and
present the explicit bounds as a positivity check.

Verdict: **PASS with this repair**.

## 3. The reduction

### 3.1 The `(BL-GAP)` statement

The boxed form in §0 and the displayed form in §7 are equivalent:

```
gamma(g,S) := E_S[phi_g] - E_g[phi_g],
gamma(g,S)^2 N*(h,L,2^-u)/u >= c_*  for all L>=2, u>=3, g in C_506, |g|=L,
S in C_506, h=|S|>L,
```

for admissible `phi_g` (`[0,1]`-valued, `O(L)` per read after `O(L^2)`
preprocessing) and one absolute `c_*`. `gamma` is written signed but the
inequality forces it positive. This is the correct relative separation at
the truth-forced budget.

Quantifier repair. `phi_g` is defined before `u`, so the note demands one
statistic working for every `u` simultaneously. The branch is run at a
given `u`, and the test of Lemma 4.1 only needs `(BL-GAP)` at that `u`;
allowing `phi_g` to depend on `u` gives a strictly weaker (and arguably
more exact) scalar-mean statement. The note's stronger version is
sufficient, so this is a formulation repair, not a soundness gap.

### 3.2 Lemma 4.1 (mean-gap sufficiency)

The skeleton is correct and I re-derived it. Split the reads into
`nb = u+1` blocks, use `m'` test reads and `m'` simulated reads from `q_g`
per block, accept a block iff `Dbar <= Ehat + 2t`, and take a strict
majority.

* If both means are within `t` of their expectations and
  `gamma >= 4t`, then `Dbar - Ehat >= gamma - 2t >= 2t`, so a wrong
  acceptance forces a deviation `>= t` in one of the two means.
* Hoeffding for `[0,1]` variables gives deviation probability
  `2e^{-2m't^2}` per mean.
* Majority: per-block wrong acceptance `< 1/20`, and
  `D(1/2||1/20) >= ln 2` (exactly `4p(1-p) = 19/100 <= 1/4` at `p=1/20`),
  so the failure probability is `<= 2^{-(u+1)} <= 2^-u`.
* Completeness: under a rotation of `g` the two means have the same
  expectation, and the same Hoeffding bound applies.
* Work: `O(nL)` for the statistic plus `O(m'L)` simulation per block,
  provided `n >= L` (preprocessing `O(L^2) <= O(nL)`); add a guard
  `n < L -> abstain`, which costs nothing at the completeness and
  soundness scales.

The constant repair. The displayed `t = sqrt(8(u+3)/m')` is
`u`-dependent, while `gamma^2 m' >= c_* C0 u/(2(u+1))` is bounded below
independently of `u` (using `m' ~ n/(u+1)` and `(BL-GAP)`). So
`gamma >= 4t` would require

```
C0 >= 256 (u+3)(u+1)/(c_* u),
```

which grows without bound in `u`: no fixed `C0` closes the displayed proof
for all `u` (my verifier checks the exact fraction and its monotonicity).
The statement is nevertheless true: choose `t = sqrt(C/m')` with an
absolute `C` (e.g. `C = 2`). Then `gamma >= 4t` follows from
`gamma^2 m' >= c_* C0/4 >= 16C` once `C0 >= 64C/c_*`, and the per-block
error is `2e^{-2C} <= 1/20` for `C = 2` (`2e^{-4} < 1/20`, exact via
`e > 27/10`). With `C = 2`, `C0 = 128/c_*` suffices.

Verdict: **PASS with these repairs**.

### 3.3 Honesty of the reduction

The reduction is sound and honestly scoped:

* it states `(BL-GAP)` as sufficient, explicitly not necessary, and does
  not claim `(GUARD_BL)` is equivalent to it;
* it states `(GUARD_BL)` as the general `O(nL)` test form and lists the
  boundary facts (B known and unrestricted: `C0 = 1`; known pair:
  `C0 = 6`; conditional on `(O3)` plus an `O(1)` list: absolute `C0`);
* it claims no impossibility: §6 says "a failed construction record ... not
  an impossibility theorem", and §8 says no `O(nL)` lower bound is proved;
* the only hidden assumptions are the two repairs above (the absolute
  threshold constant and the `n < L` guard), plus the quantifier order in
  `(BL-GAP)`.

Verdict: **PASS**.

## 4. The companion verifier

`python3 docs/research/verify_506_full_read_pairwise_guard.py` runs in about
five seconds and prints `OK: 100 full-read-pairwise-guard checks passed`. I
read every check against the claim it names:

* `[A]` tests the exact arithmetic behind `6N*` and the dyadic necessity
  identity - correct.
* `[B]` tests the explicit `D` lower-bound specializations, the `X5(2)`
  product at `u = 3` (below `(ln2)/2`) and the polynomial upper-bound
  exponent inequalities - correct, though the product is only tested at
  `u = 3` (the qualitative claim is `O(u/L)`, so that is adequate).
* `[C]` tests normalization, primitivity, singleton fibre among binary
  rivals with the forced `C`-count (exhaustive for spectrum-sharing
  rivals, since a circular `L`-window multiset determines the total
  `C`-count and forces a binary word), the `d_T` closed form by exhaustion,
  the gap formulas and NUMERIC divergence signs - correct; the `d_T`
  formula is checked only at `L = 4..6` but is used through `e_of_dT`,
  which is a finite corroboration, not a proof.
* `[D]` tests the exact sign threshold `24`, the `b = 8` gap bound `< 1/8`
  and the needed-`m'` comparison - correct; the "bracket terms decrease"
  check is the trivial `59/60 < 1`, `19/20 < 1`, which is logically enough
  for monotonicity of the bracket.
* `[E]` tests the marginal equalities by exact counting - correct; the
  pattern census is a spot parameter `(L,b) = (25,8)`, and the `5988`
  nonempty patterns are the length-guard verifier's `5989` minus the empty
  pattern.
* `[F]` tests the `S_a` family at `L = 1600` in the `lambda` model -
  correct arithmetic, but the spectrum is the `lambda` model, not the
  branch's cyclic population (see §2.4). The family assertions are Python
  `assert`s aggregated into a single `[ok]` line; they do run, and an error
  would abort, but the check count understates them.
* `[G]` tests the score witnesses (exact laws; NUMERIC values) - correct.
* `[H]` tests the rival-count bound and the bit-length inequality - correct
  for the word count.
* `[I]` tests `T`'s minimum window distance `2` - correct.
* `[J]` tests `Bcap >= L` vacuity and the work-cap equivalence - correct.

No check is load-bearing for a false claim. The verifier's exact core
reproduces, and its labels are honest except for the `lambda`-model
spectrum called population. Verdict: **PASS with minor repairs**.

## 5. Corrected statements collected

1. **Theorem 2 rival count.** If `M` is the number of rotation classes,
   `ceil(log2 M) = 2Bcap - O(log Bcap)`, not `2Bcap - O(1)`; the word count
   gives the `O(1)` form. The `C0` supplied by `X2'(c)` is exponential in
   `Bcap` either way.
2. **Lemma 4.1.** Replace the displayed `t = sqrt(8(u+3)/m')` by
   `t = sqrt(C/m')` with an absolute `C` (e.g. `C = 2`), and `C0` by
   `64C/c_*`; add the `n < L` abstention guard. The lemma statement stands.
3. **`(BL-GAP)`.** State the quantifier order; allowing `phi_g` to depend
   on `u` gives the weaker statement the branch actually needs.
4. **§5.4 spectrum.** Name the cyclic-estimator population; the `lambda`
   values are the non-wrapping placement model. The rounded parse
   `(423,974,203)` and the margins `> 1/10` hold in both.
5. **§5.4 gap.** "Zero after rounding" is a population statement; the mean
   gap of the rounded statistic is exponentially small. Reduce the vector
   statistic to a scalar admissible coordinate before calling it a
   `(BL-GAP)` refutation.
6. **§5.4 explicit `D`.** The display's product does not establish the
   `6N*` separation; Theorem 1 does.

## 6. Finite verifier

`python3 docs/research/verify_506_full_read_pairwise_guard_audit.py`
(standard library only, independent implementation, `67` checks). It
reaches fresh parameters rather than the audited verifier's: `b = 3` for
the doubled gap, `(L,b) = (22,8)` and `(30,9)` for the marginal equality,
`a = 210` for `S_a` (in both population models and with `x = 0`), `L = 1500`
with `C0 = 10^6` for the needed-`m'` comparison, and the exact threshold
constant of Lemma 4.1.

Recorded output 2026-12-11 (all lines; exact unless labelled NUMERIC):

```
[ok] ln2 bracket inside (0.693147,0.693149) (exact)
[ok] 6N* sufficiency needs 3(u-2)>=u, all u=3..2000 (exact)
[ok] necessity chain 1-(1-2^{1-u})^2 = 2^{2-u}(1-2^-u) (exact)
[ok] 2^{2-u}(1-2^-u) <= 2^{2-u}, so 2nD >= (u-2)ln2 (exact)
[ok] NUMERIC sharp C0 threshold max at u=3, value 5.0308; C0=6 is the minimal integer
[ok] family-1 d-gap formula, L=2 (exact enumeration)
[ok] family-1 d-gap formula, L=3 (exact enumeration)
[ok] family-1 d-gap formula, L=4 (exact enumeration)
[ok] family-1 d-gap formula, L=5 (exact enumeration)
[ok] family-1 d-gap formula, L=6 (exact enumeration)
[ok] doubled b=3 primitive, L=5 (exact finite)
[ok] doubled b=3 d-gap formula, L=5 (exact enumeration)
[ok] doubled b=3 primitive, L=6 (exact finite)
[ok] doubled b=3 d-gap formula, L=6 (exact enumeration)
[ok] doubled b=3 primitive, L=7 (exact finite)
[ok] doubled b=3 d-gap formula, L=7 (exact enumeration)
[ok] family-1 sign threshold exactly L=24 (23 positive, 24 negative; exact)
[ok] family-1 bracket strictly decreasing (exact, 2..200)
[ok] doubled b=8: 0<gap2<=(392/225)(59/60)^(L-2)<1/8, L=100 (exact)
[ok] doubled b=8: 0<gap2<=(392/225)(59/60)^(L-2)<1/8, L=200 (exact)
[ok] doubled b=8: 0<gap2<=(392/225)(59/60)^(L-2)<1/8, L=300 (exact)
[ok] doubled b=8: needed m' > 160 C0 L^5 at C0=1e6, L=1500 (exact)
[ok] marginals: k-mer laws equal for k<=9, L=22, b=8 (exact counts)
[ok] marginals: pair (C,C) differs only at d=9, L=22 (exact)
[ok] marginals: all 5988 span<=8 patterns of size<=3 equal, L=22 (exact counts)
[ok] marginals: k-mer laws equal for k<=10, L=30, b=9 (exact counts)
[ok] marginals: pair (C,C) differs only at d=10, L=30 (exact)
[ok] marginals: all 8440 span<=9 patterns of size<=3 equal, L=30 (exact counts)
[ok] inverse-channel pair mean = mixture formula (2.4), h=5, L=4, d=2 (exact)
[ok] inverse-channel pair mean = mixture formula (2.4), h=6, L=5, d=2 (exact)
[ok] inverse-channel pair mean = mixture formula (2.4), h=5, L=4, d=3 (exact)
[ok] S_210: length 1601 and primitive (exact finite)
[ok] S_210: 9-mer spectrum (407,967,195) plus 32 unit boundary windows (exact)
[ok] S_210: lambda-model parse (423,974,203), min margin 333/3202>1/10 (exact; not the branch population)
[ok] S_210: cyclic-estimator parse also (423,974,203), min margin 349/3202>1/10 (exact)
[ok] S_210: the two population models round identically (exact)
[ok] S_210: rounded population pair vector = candidate g_a exact vector, x=0..1300 (exact)
[ok] S_210: every pair population value > 1/4 from a half-integer (min 0.3670) (exact)
[ok] S_210: split search matches uniquely at s=a (exact)
[ok] S_210: candidate spectrum equals rounded cyclic population (exact)
[ok] rivals over lengths 2..B: 4^B <= M <= (4/3)4^B at B=2 (exact)
[ok] word count ceil(log2 M) >= 2B-1 at B=2 (exact)
[ok] class count loses at most ceil(log2 B): ceil(log2(M/B)) >= 2B-ceil(log2 B)-1 at B=2 (exact)
[ok] rivals over lengths 2..B: 4^B <= M <= (4/3)4^B at B=10 (exact)
[ok] word count ceil(log2 M) >= 2B-1 at B=10 (exact)
[ok] class count loses at most ceil(log2 B): ceil(log2(M/B)) >= 2B-ceil(log2 B)-1 at B=10 (exact)
[ok] rivals over lengths 2..B: 4^B <= M <= (4/3)4^B at B=100 (exact)
[ok] word count ceil(log2 M) >= 2B-1 at B=100 (exact)
[ok] class count loses at most ceil(log2 B): ceil(log2(M/B)) >= 2B-ceil(log2 B)-1 at B=100 (exact)
[ok] rivals over lengths 2..B: 4^B <= M <= (4/3)4^B at B=1600 (exact)
[ok] word count ceil(log2 M) >= 2B-1 at B=1600 (exact)
[ok] class count loses at most ceil(log2 B): ceil(log2(M/B)) >= 2B-ceil(log2 B)-1 at B=1600 (exact)
[ok] Bcap promise arithmetic: C0*c_B/1000 = 40/21 >= 1 (exact, audit repair)
[ok] Bcap(n,L,u) >= L always, so J=L passes the cap vacuously (exact)
[ok] brute-force d_g cap m'JL<=nL at J=L iff m'<=n/L (exact)
[ok] displayed t: required C0 = 256(u+3)(u+1)/u > 256u for every u (exact)
[ok] displayed t: the required C0 is strictly increasing in u, hence unbounded (exact)
[ok] displayed t: C0=10 fails at u=3 (exact)
[ok] displayed t: C0=1000 fails at u=3 (exact)
[ok] displayed t: C0=10000 fails at u=35 (exact)
[ok] 2e^{-4}<1/20 via e>(27/10) (exact integer comparison)
[ok] repaired t=sqrt(2/m'): C0=128 suffices (gamma^2 m' >= C0/4 = 32 = 16C) (exact)
[ok] majority: 4p(1-p)=19/100<=1/4 at p=1/20, so D(1/2||1/20)>=ln2 (exact)
[ok] S_a explicit bounds: X5(2)*Dlb at u=3 is far below ((u-2)ln2)/2 (exact ln2 bracket)
[ok] S_a explicit product < 1e-6 (1.56e-08); the display alone does not give 6N* separation
[ok] NUMERIC L=2 score witness: KL(S||g)=0.5094 ~ 0.5094 while the T_g law is identical (float)
[ok] NUMERIC read-length-3 score witness: KL=3.97e-08<1e-6, |score gap|=0.000267<1/8 (float)
OK: 67 pairwise-guard audit checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs and imports above.

## 7. Ledger

- **Question.** Independent audit of `full-read-pairwise-guard-506.md` at
  `0f1db52`: (1) does the pairwise Bhattacharyya separation transfer at
  `B = h` with the right constants and the `6N*` oracle test, and is `KL`
  only necessary? (2) are the negative findings for the composite
  `O(nL)` proposals (enumeration/GLR, nearest-window, fixed-span,
  exact-match, blocks rounded statistics) correct and correctly sourced?
  (3) is `(BL-GAP)` stated exactly, sufficient for `(GUARD_BL)`, tested on
  the known hard families, and honest about hidden assumptions and
  impossibility? (4) do the verifier's 100 checks test what they name?
- **Result.** (1) PASS: the transfer is Theorem 2.6/Corollary 2.7 at
  ceiling `h`; `(2.A)`, `(2.B)` and the `6N*` test are correct, and `KL`
  alone is insufficient. (2) PASS with repairs: enumeration is exponential
  in `Bcap` under `(O3)` (class count loses `O(log Bcap)`); the
  nearest-window gap fails by sign from `L = 24` and by exponential scale;
  fixed-span marginals coincide and exact-match gaps are exponentially
  small; the blocks rounded statistics have zero population rounding gap
  on `S_a` in both population models. (3) PASS with repairs: `(BL-GAP)`
  implies `(GUARD_BL)` via Lemma 4.1 once the threshold is an absolute
  `sqrt(C/m')` and the `n < L` guard is added; the quantifier order in
  `(BL-GAP)` should be stated. No impossibility is claimed. (4) PASS with
  minor repairs: the 100 checks run and test their named finite claims,
  with the `lambda`-model spectrum being the one mislabelled population.
- **Epistemic class.** Independent audit (re-derivation) of a research
  note, with exact bounded computations as supplementary evidence. No
  Lean, no formalization, no milestone claim.
- **Assumptions.** Exactly `epsilon = 1/20`; scope lock as in the header;
  Definitions P/V and `X10'` as audited; `X5` items 1-4 and the polynomial
  `N*` upper bounds at `B <= 2L` as audited; `(O3)` treated as open;
  standard Hoeffding/Chernoff/Bretagnolle-Huber inequalities.
- **Evidence.** Re-derived proofs in §§1-3; my verifier's 67 exact checks
  in §6 (fresh parameters, both `S_a` population models, the
  inverse-channel pair-mixture identity, the Lemma 4.1 threshold); the
  audited verifier re-run read-only: 100 checks pass.
- **Failed approaches.** In the audited note: `KL`-only sufficiency;
  enumeration at absolute `C0`; nearest-window without `WinSep`; fixed-span
  and exact-match guards; the `m' >= 100 Bcap^3/L` guard at `B = L`;
  length-only discrimination; treating the `S_a` rounding as a gap. In
  this audit: my first pair-mixture check used the raw noisy pair count
  instead of the inverse-channel estimate (fixed: the identity is for the
  reconstructed count); my first `S_a` population loop was `O(h^2 L)` per
  window (replaced by the stationarity count plus the eight wrapped
  offsets).
- **Recommended next packet.** Either (i) construct an admissible
  `phi_g` meeting `(BL-GAP)` uniformly over non-`WinSep` length-`L`
  candidates (the `WinSep` slice shows the shape of the proof), or prove
  `(BL-GAP)` false for every admissible `phi_g` by a uniform argument (not
  by instance); or (ii) resolve `(O3)` for branch-produced length-`L`
  candidates plus a uniform entropy-term bound for the score route; or
  (iii) attack `(GUARD_BL)` with a non-mean `O(nL)` statistic (e.g.
  all-lag autocorrelations inside the word budget), stating its exact
  separation analogue of `(BL-GAP)`. A separate small packet could
  re-derive the Lemma 4.1 threshold with the repaired absolute constant and
  close the `u`-quantifier in `(BL-GAP)`.
- **Branch and commit.** `research/506-s49-bpaudit-20261211`, based on
  `origin/optimal-noisy` at `5d05a00`; this note and
  `verify_506_full_read_pairwise_guard_audit.py` at the commits shown by
  `git log` on the branch. Not merged.
