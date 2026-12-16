# Independent audit of `lemmaw-mu-506.md` (#506, milestone 2, O7): PASS with repairs R-MU-1--R-MU-9

Status: **audit review**. Session 50, 2026-12-16, branch
`research/506-s50-o7muaudit-20261216`, based on
`origin/research/506-s50-o7mu-20261216` (tip `10f70868`) with
`origin/optimal-noisy` (`33044be5`) merged in. Audited: the note
[lemmaw-mu-506.md](lemmaw-mu-506.md) (530 lines as received), its finite
verifier [verify_506_lemmaw_mu.py](verify_506_lemmaw_mu.py), and the O7
gap-map entry in [m2-gap-map-506.md](m2-gap-map-506.md).

Scope of this audit: exactly `epsilon = 1/20`, the #506 milestone-2 scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Nothing here closes O7, upgrades a leaf or proves a general lower bound;
E27 keeps its `OPEN` label.

Method: line-by-line proof reading; the audited imports read at their
recorded scopes; every finite and numerical claim recomputed from scratch
in [verify_506_lemmaw_mu_audit.py](verify_506_lemmaw_mu_audit.py)
(standard library only, exact integers and `Fraction`s, no code shared
with the packet verifier, no floating point in any decision). The
transcendental constants are bounded in exact rational interval
arithmetic (`atanh`/Taylor series with explicit remainders).

## 0. Verdicts

| item | claim | verdict |
| --- | --- | --- |
| 1 | Lemmas 2.1--2.4 and Theorem 2.5: `E_x[T_w] = p_x(w)`, the weighted alternating window-spectrum formula for `mu_x(w)`, and `mu` not proportional to `p_x(w)` (exact ratio `> 2` at `L = 4..24`) | **PASS with repairs** (R-MU-6 remark narrowed, R-MU-9 arithmetic) |
| 2 | Theorem MU: `|E_x[T_w 1_far]| <= e^{-gamma L}` and `|mu_x(w)| <= e^{-gamma L}/(1 - e^{-L/1250})`, `gamma = ln 56 - (24/25) ln 59`, and `gamma >= 11/100` | **PASS with repairs** (R-MU-1, R-MU-2, R-MU-3, R-MU-8) |
| 3 | Corollary MU-obs: the `mu`-separation condition fails for every pair and window at `C N* <= n'`, `B <= 4L`, `L >= 5000`, verified `C <= 10^13`; quantifiers, role of `N*`, and the conclusion confined to route (a) | **PASS with repairs** (R-MU-4) |
| 4 | Blind pairs and order-2-equal pairs (Lemma 5.1, Theorem Blind, the `AACACC`/`AACCAC` order-2 equality, exact far means at `L = 4,5`) | **PASS with repairs** (R-MU-5) |
| 5 | Scope: Section 6 labelled open, O7 stays OPEN, no leaf upgraded, scope lock respected | **PASS** |
| 6 | The packet verifier: rerun, 10,426 checks test the stated claims and are not vacuous | **PASS with repairs** (R-MU-1; guard note) |

AUDIT-STATUS: <<items 1 **PASS with repairs** (Lemmas 2.1-2.4, Theorem 2.5 and the L=4..24 ratios independently recomputed; R-MU-6: the spectral remark is narrowed, R-MU-9); item 2 **PASS with repairs** (Theorem MU and gamma correct; R-MU-1: E20^2304 >= 10^1000, not >= 10; R-MU-2: margin 16.0048, not 16.0057; R-MU-3: gamma < 0.11092; R-MU-8: the numerical limit is not computed); item 3 **PASS with repairs** (Corollary 4.1 correct under (E-obs); R-MU-4: (E-obs) omitted in §0, the `n <=` line is an `N*`-interval statement, `<=` not `<`, explicit L >= 2880; the conclusion is confined to the mu-route, not Lemma W); item 4 **PASS with repairs** (Lemma 5.1 and the exact means correct; R-MU-5: B=L+1 and the order-2 pairs at L=4,5 overstate the uniform conclusion); item 5 **PASS** (O7 stays OPEN, E27 unchanged, Section 6 labelled open, scope lock respected); item 6 **PASS with repairs** (packet verifier reruns OK (10,426 exact checks) and is not vacuous overall, but one check does not test its claim and two guards would skip silently; independent audit verifier 10,676 exact checks, no shared code)>>

No item is a FAIL.

## 1. Item 1 - Lemmas 2.1--2.4 and Theorem 2.5

**Lemma 2.1 (channel inverse).** `K = (14/15)I + (1/60)J` and
`M = (15/14)I - (1/56)J` multiply to the identity in both orders; the
entries `M(a,a) = 59/56`, `M(a,b) = -1/56` and
`T_w(Y) = (59/56)^L(-1/59)^{k(Y,w)}` are correct. The proof's display has
an arithmetic slip, `4(1/56)(1/60) = 1/210` instead of `1/840`
(R-MU-9); the conclusion is unaffected and the exact matrix product is
checked independently.

**Lemma 2.2 (mean identity).** Correct. The one-read marginal is
`q_x(y) = (1/h) sum_r prod_i K(x_{r+i}, y_i)`, and summing over `y` gives
`prod_i (K M^T)(x_{r+i}, w_i) = 1[x_{r..r+L-1} = w]` because `M = K^{-1}`
and `K` is symmetric. The audit verifier does not use the closed form: it
evaluates `sum_i sum_b K(v_i,b) M(w_i,b)` as a double sum over every clean
window of the two-run family and compares with `D_w/h`.

**Lemma 2.3 (window decomposition).** Correct: conditioned on the clean
window, mismatches are independent Bernoulli with parameters `1/20`
(match) or `59/60` (mismatch).

**Lemma 2.4 (alternating transform).** Correct: the probability generating
function at `z = -1/59` is `56/59` at a match position and `0` at a
mismatch position.

**Theorem 2.5.** Correct: `T_w 1_far = (59/56)^L(-1/59)^k 1[k > K_L]` and
exchanging the finite sums gives
`E_x[T_w 1_far] = e^{aL} sum_v p_x(v) G_v`. Note `k > L/25` for integer
`k` is exactly `k > floor(L/25)`. The decomposition is re-evaluated
exactly, window by window, on 42 instances (`L = 4..24`, both members of
the two-run family), against the direct mismatch-law computation.

**The ratio claim.** Independently recomputed at `L = 4..24` for
`S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`, `w = A^L`: the ratio
`mu_x(w)/(p_x(w) R_L/Pr[k>L/25])` ranges over `3.28..4.31` and exceeds `2`
for every instance; the ratios of the two family members differ at every
`L` (e.g. `4.282` vs `3.279` at `L = 4`). The difference matters: two
ratios both above 2 would not refute a single proportionality constant.
So `mu` is not proportional to `p_x(w)` on this family. What is *not*
proved (R-MU-6) is the stronger sentence "not a function of `p_x(w)`
alone"; the note now states only non-proportionality and leaves
function-of-`p` open. The same remark's termwise-domination claim is
false in general - at `L = 24`, `v = w`, `P(0) = 0.292 < P(1) = 0.369`
because `K_L < L/20` is below the mode - and is now labelled heuristic.

Verdict: **PASS with repairs** for the lemmas and theorem; R-MU-6 and
R-MU-9 are repairs, not withdrawals.

## 2. Item 2 - Theorem MU and `gamma`

Proof, line by line:

- `|G_v| <= sum_{k>K_L} P_v(k) 59^{-k} <= 59^{-(K_L+1)}`: correct, since
  `59^{-k} <= 59^{-(K_L+1)}` on the range and `sum_k P_v(k) = 1`.
- `aL - (K_L+1) ln 59 = -gamma L + (L/25 - K_L - 1) ln 59` with
  `gamma = ln 59/25 - ln(59/56) = ln 56 - (24/25) ln 59`: correct.
- `L/25 - K_L - 1 <= 0` from `K_L >= L/25 - 24/25`: correct.
- Denominator: `Pr_x[k > L/25] = 1 - Pr_x[k <= L/25] >= 1 - e^{-L/1250}`
  is exactly the imported Lemma Typ (J10), audited PASS with repairs
  R-SPAN-1..R-SPAN-6 in [lemmaw-span-506-review.md](lemmaw-span-506-review.md);
  the Lemma Typ statement is used as stated, and the review's repairs do
  not change it.

So the two displayed inequalities of Theorem MU are correct.

**Numerical value of `gamma`.** Exact rational interval arithmetic based
on `gamma = (1/25) ln(56^25/59^24) = (4/25) ln 2 + (1/25) ln(1+s)`,
`s = 56^25/(16*59^24) - 1`:
`0.110915744585658560765...`; in particular `gamma > 11/100` and
`gamma < 0.11092`. The proof of `gamma >= 11/100` is correct: it reduces
to `56^25/59^24 >= e^{11/4}`, and `e^{11/4} <= 16` is certified by a
Taylor partial sum with geometric remainder while
`56^25 >= 16 * 59^24` is exact integer arithmetic. The exact margin is
`56^25/59^24 = 16.004879...` (R-MU-2: the note printed `16.0057...`).

**The `(10/9)` corollary.** `1 - e^{-L/1250} >= 9/10` at `L >= 2880`
needs `e^{2.304} >= 10`. The note's certificate `E20^{2304} >= 10` is
true but does not imply it: it gives only `e^{2.304} >= 10^{1/1000}`
(R-MU-1). The correct exact certificate `E20^{2304} >= 10^{1000}` holds
(`E20^{2304} = 10^{1000.614...}`) and is now stated and checked.

**The `0.11092` sentence.** Since `gamma < 0.11092`,
`(10/9)e^{-gamma L} > e^{-0.11092 L}` for every `L`, so `mu` is *not*
"at most `e^{-0.11092 L}`"; the note now says `gamma > 0.11091` and keeps
the `10/9` prefactor (R-MU-3).

**Remark 3.3.** The claim `ln|R_L|/L -> -gamma`, approached "from above",
is not computed and is not supported by exact values: `-0.471` (`L=10`),
`-0.160` (`24`), `-0.128` (`400`), `-0.120` (`800`), `-0.116` (`1600`),
all below `-gamma` and still increasing. The limit is not computed; the
remark is now labelled evidence with those finite values (R-MU-8).

Verdict: **PASS with repairs**. The theorem itself passes; the repairs are
in the numerical corollary and the sharpness remark.

## 3. Item 3 - Corollary MU-obs

**Quantifiers.** `C >= 1` is fixed (the note verifies `C <= 10^13`), `u >= 3`
with `delta = 2^{-u}` (general `delta` via `u = ceil(log2(1/delta))` and
monotonicity of `N*`), `B >= L`, `B <= 4L`, and `L` large. The statement
now also carries `L >= 2880` (R-MU-4(iv)): the proof uses
`1 - e^{-L/1250} >= 9/10` and the `(10/9)` factor from Corollary 3.2,
which need it. The applications use `L >= 5000`, where (E-obs) is
certified.

**Role of `N*`.** `N*` is the minimax requirement with an unrestricted
comparator that knows `B` but not `h` (composition3 §1.2). Lemma Upoly
(audited, PASS with repair R-W4 in
[psound-wide-audit-506.md](psound-wide-audit-506.md)) gives
`N* <= 4B^4(B+u)`, hence `C N* <= 4 C B^4(B+u)`: the interval is
nonempty. It does **not** give an upper bound on an arbitrary sample size
`n >= C N*`; the note's line `n <= 4 C B^4(B+u)` was therefore wrong as a
statement about `n`, and the note now says `C N* <= 4 C B^4(B+u)` and
keeps the `n'` interval `[C N*, 4 C B^4(B+u)]` (R-MU-4(ii)). The
obstruction is in the direction that makes the top of the interval the
worst case: `sqrt(32/n')` decreases with `n'`, so proving the inequality
at the top proves it on the whole interval; beyond the top it is not
claimed (a larger sample makes `mu`-separation easier, not harder).

**The comparison.** `2(10/9)e^{-gamma L} <= 2e^{-L/10}e^{-L/100}` and
`LHS <= (20/9)e^{-gamma L}`; with (E-obs) this gives
`(20/9)e^{-gamma L} <= 2e^{-L/10}sqrt(32/n')`, so the strict
(mu-sep) inequality cannot hold. At exact equality in (E-obs) only `<=`
follows; that is still enough because (mu-sep) is strict (R-MU-4(iii)).

**(E-obs) in the verified range.** Exact integer arithmetic at
`L = 5000` confirms `(50^50/50!)^2 >= (3200/81) C L^4 (4L+u)` for
`(C,u) = (1,3), (10^6,3), (10^13,3), (1,10^24)`, using
`e^{50} >= 50^50/50!`; the log-derivative `1/100 - 2/L - 2/(4L+u)` is
positive, so the ratio is increasing in `L` for fixed `u`. The exact
`u`-ceiling at `L = 5000`, `C = 1` from this Taylor bound is about
`3.45 x 10^24`, so `u = 10^24` is a genuine instance with margin.

**The conclusion.** The note now says exactly what is proved: the stated
sufficient `mu`-separation condition fails. It does not say DF checks
fail, nor that Lemma W is false: `mu` is sufficient, not necessary, and
Section 6 keeps the near-event route open. The exact constant of the
`mu`-condition is not claimed (R-NEAR-3 of the NearDF audit). If a sharper
sufficient `mu`-condition with a much smaller constant were proved, this
corollary would not automatically obstruct it; with the constant `2` as
stated it does.

Verdict: **PASS with repairs**.

## 4. Item 4 - Blind pairs and order-2-equal pairs

**Lemma 5.1.** Correct. If `p_S = p_g` then `q_S = q_g` because
`q = K^{tensor L}p` and `K` is invertible; `p_S = p_g` means `g` lies in
the own-length `L`-spectrum fibre of `S`, which is the singleton `[S]` by
`C_506(L)`, contradicting distinct rotation classes. Consequently
`|p_S(w) - p_g(w)| >= 1/h` at some `w`.

**Theorem Blind.** Used at its audited scope (`L >= 32`, prime `h` with
`2^{L-2} < h < 2^{L-1}`, both words in `C_506(L)`, distinct rotation
classes, identical order-`<=4` profiles): audited PASS in
[lemmaw-select-506-review.md](lemmaw-select-506-review.md) item 1. The
`>= 1/h` gap follows from the integer spectra, not from the theorem.

**Order-2 equality.** `AACACC`/`AACCAC` at `L = 4,5` are both in
`C_506(L)` with all lag-pair marginals equal and minimal subset-size order
`3`; this is the audited statement of
[psound-lag-audit-506.md](psound-lag-audit-506.md) item 5 (PASS with
repair R-L2, which concerned a proof sentence, not these facts). The
audit verifier independently confirms for both `L`: all 15 clean
two-coordinate marginals agree (hence all noisy pair marginals, by
`K^{tensor 2}`), and the `{0,1,3}` triple differs. Calling them
"order-2-equal" in the subset-size sense is correct; they are not equal
at order 3.

**Exact far means at `L = 4,5`.** Recomputed independently (complete
Parikh-fibre enumeration for class membership; exact mismatch laws and
far-conditional means):
`max_w |mu_g(w) - mu_S(w)| = 15718167180000/3033026146748213` at `L = 4`
and `33702772026060000/15446834841206775503` at `L = 5`, matching the
recorded values; at `L = 4`, `w = AACC`,
`mu_g = -95882661697/110136746897408` and
`mu_S = -2303110453187/380495991328768` match the note. The width-4
spectra differ at 8 of the 10 union windows, the width-5 spectra at all
12.

**Repair (R-MU-5).** Two sentences overstated the quantifiers: at
`B = L+1` the Blind pair (`h = Theta(2^L)`) is not in the Lemma W class
`|S| <= B`, so it cannot be an instance there; and the `AACACC`/`AACCAC`
instances are at `L = 4,5`, below Corollary 4.1's `L >= 2880`, so no
uniform obstruction follows from them. The note now says: the Blind
pairs give no `mu`-route on the polynomial-`B` slice, and a `mu`-route at
`B >= h` is undecided.

Verdict: **PASS with repairs**.

## 5. Item 5 - Scope

- Section 6 is explicitly labelled not proved, separated from
  Sections 2--5, and its criterion is marked a heuristic conjecture.
- O7 stays **OPEN**; the gap-map entry says so, E27 keeps its `OPEN`
  label, and no other leaf is upgraded.
- The note claims no general lower bound and no milestone completion; it
  derives a negative result about one sufficient criterion, not about DF
  checks.
- The scope lock is respected: exactly `epsilon = 1/20`, no other noise
  rate, unknown `h` and `B`, uniformity in `B >= L` and
  `0 < delta <= 1/8`, no runtime claim (none is needed for this
  statistical obstruction), and the primitive-singleton-fibre class is
  unchanged.

Verdict: **PASS**.

## 6. Item 6 - The packet verifier

`python3 docs/research/verify_506_lemmaw_mu.py` prints
`OK (10426 exact checks)` in about 6 s. Blocks [A]--[F] all run, and no
block is empty; the checks are exact `Fraction`/integer computations and
every decision is exact. The independent audit verifier
(`verify_506_lemmaw_mu_audit.py`) prints `OK (10676 exact audit checks)`
in about 24 s and shares no code with it.

Defects found (none makes the verifier vacuous overall):

- **One check does not test its stated claim** (R-MU-1): block [B]'s
  `E20 ** 2304 >= 10` is labelled `e^{2.304} >= 10`, but it only gives
  `e^{2.304} >= 10^{1/1000}`. The claim is true and is now certified by
  the stronger exact inequality `E20^{2304} >= 10^{1000}`.
- **Two silent guards:** block [C] runs its sign check under
  `if mu != 0` and its ratio check under `if p != 0`. The audit verifier
  proves `mu != 0` and `p > 0` at all 42 instances, so nothing is skipped
  on the tested range, but a future instance with `mu = 0` would be
  skipped silently instead of failing.
- **Minor:** six monotonicity checks in block [E] are trivial arithmetic;
  block [D]'s `max(...) >= 1` is weak; block [F] checks the sufficient
  form `|R|^10 65^L <= 24^L` of `|R| < e^{-L/10}` (correct, since
  `e >= 65/24`).

Verdict: **PASS with repairs**.

## 7. Repairs applied

All applied in the note's new Section 9 ("Audit repairs (2026-12-16)"),
and summarized here:

- **R-MU-1** `E20^{2304} >= 10` -> `E20^{2304} >= 10^{1000}` (§3.2, §7 [B]).
- **R-MU-2** `56^25/59^24 = 16.0057...` -> `16.004879...` (§3.2).
- **R-MU-3** `|mu| <= e^{-0.11092 L}` -> `|mu| <= (10/9)e^{-gamma L}`,
  `gamma > 0.11091` (§0).
- **R-MU-4** (E-obs) carried in the §0 summary; `n <= ...` -> the correct
  `n'` statement; `<` -> `<=`; `L >= 2880` explicit; `|S|, |g| >= L`
  (Corollary 4.1, §0).
- **R-MU-5** Blind-pair `B = L+1` and order-2-at-`L = 4,5` sentences
  narrowed to the actual quantifiers (§5).
- **R-MU-6** §2 remark: termwise domination removed (explicit
  counterexample), `d(v,w)` decay labelled heuristic, "not a function of
  `p_x(w)` alone" narrowed to "not proportional to `p_x(w)`".
- **R-MU-7** §1 import list completed with (J12) Theorem NearDF,
  (J13) Theorem Blind, (J14) the `AACACC`/`AACCAC` order-2 equality.
- **R-MU-8** Remark 3.3 numerical limit claim narrowed to exact finite
  values with the limit uncomputed.
- **R-MU-9** Lemma 2.1 arithmetic `-1/210` -> `-1/840`.

No mathematical claim of the note is withdrawn: the two inequalities of
Theorem MU, Lemmas 2.1--2.4, the ratio obstruction and Lemma 5.1 stand.
The repaired statements are the numerical certificates, the quantifier
range of Corollary MU-obs, and several explanatory sentences.

## 8. Epistemic summary

- Independently re-proved here: Lemmas 2.1--2.4, Theorem 2.5, the proof of Theorem MU, Lemma 5.1 (proof reading plus exact recomputation of finite instances).
- Relied on as audited imports at their recorded scopes: Lemma Typ, Lemma Upoly, Theorem NearDF's window statement, Theorem Blind, the `AACACC`/`AACCAC` order-2 equality. I read their audits; I did not re-prove them.
- Not verified, labelled open: near-event DF separation (Section 6), the sharpness of `gamma` as a lower bound, the limit in Remark 3.3, and any `mu`-route at `B >= h` for the Blind pairs.
- Finite evidence only: the `L = 4..24` ratios, the `L = 4,5` far means, the constants at `L = 5000`.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-MU-1--R-MU-9 applied in the note; no FAIL, no claim withdrawn).
