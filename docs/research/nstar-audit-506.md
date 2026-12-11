# Independent audit of the session-49 N* notes (#506)

Status: **independent audit**, session 49. The auditor wrote neither
audited note. Audited sources, fetched from
`origin/research/506-s49-nstar2-20261211` at `ceeb21a`:

* `docs/research/nstar-scale-506.md` (commits `224af9d`, `847c9bd`), with
  `docs/research/verify_506_nstar_scale.py`;
* `docs/research/nstar2-separation-506.md` (commit `ceeb21a`), with
  `docs/research/verify_506_nstar2_separation.py`.

Scope is the lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
exactly epsilon = 1/20 symmetric substitution
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; primitive circular truths
with singleton own-length L-spectrum fibre, unknown length
`L <= h <= B`, `L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator receives neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`,
with worst-case word-RAM `O(nL)`. No other noise rate is considered, and
no milestone completion is claimed. Accepted notes on `main` were read
first; the recorded adjacent-length lower bound used for comparison is in
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) Sec. 7
and [gap-elimination-markers-506.md](gap-elimination-markers-506.md) Sec. 6.

Finite verifier (independent code, imports neither session-49 verifier):

    python3 docs/research/verify_506_nstar_audit.py

It ends with `OK` (about 6 seconds). All verdicts below are per claim.

## 0. Verdict summary

| # | Claim | Verdict |
| --- | --- | --- |
| 1a | One-C KL bracket `0.9 L v5/(2h^4) <= KL <= 1.1 L v5/(2h^4)`, `h >= 1000L`, `v5 = 45472/855` | **PASS with stated repairs** (explicit remainders supplied in Sec. 1; deviation is in fact < 0.03) |
| 1b | `N* >= (t-2) ln2 (2/(1.1 v5)) B^4/L` at `h = B` | **PASS with stated repairs** (the pair is `(B-1, B)`, giving `(B-1)^4`; exact `B^4` form needs a 0.998 factor / `B >= 1000L+1`) |
| 1c | One-C optimal to leading chi-square order among adjacent-length primitive pairs | **PASS with stated repairs** (normalization `(hh')^2` restored; equality is a Delta condition under `q_A`, not a literal word form or an exact-KL ordering) |
| 2 | Frequency pre-filter at `O(B^4 t/L)` reads pins `pi` to `1/(100B^2)`, survivors are multiples of `d`, degree-one term vanishes | **FAIL as stated at `O(B^4 t/L)`**; the conditional integer lemma and the vanishing are correct, but the letter-frequency cost is `O(B^4 t)` by the argument given (Sec. 3) |
| 3 | Same-length separation refuted by `A^{h-1}B / A^{h-1}C`, `KL = (L alpha/h^2)(1+o(1))`, `0.7 L alpha/h^2 <= KL <= 4 L alpha/h^2` for `h >= 112L` | **PASS with stated repairs** (upper bound and refutation are clean; the 0.7 lower bound needs the explicit degree-4/tail repair in Sec. 4; the shipped tilted verifier has a wrong fourth-letter weight) |
| 4 | Theorem B `KL >= 2 lambda^{2k*}/h'^2`, consequences for `k* = 2` and `L <= 5 + 7.25 ln B`, `k* = L` example at `L = 4` | **PASS with stated repairs** (scaling wording in the proof and the constant `2 lambda^4 = 1.518`, not `1.417`; implication proof supplied) |
| 5 | Neither note claims more than it proves; uniform-in-`L` `N* = O(B^4 t/L)` is open | **Headline PASS, absolute statement FAIL**: both notes state the uniform bound is open and claim no milestone, but there are local overclaims (chiefly the pre-filter rate in claim 2) listed in Sec. 6 |

Notation: `Z_a(y) = K(y|a)/K(y|A) - 1` for a fixed reference letter `A`,
under `q_A`. Exact moments (re-derived, Sec. 7 script):
`v5 = E Z_a^2 = 45472/855 = 53.1836...`, `beta = E Z_a Z_b = 784/855`
(`a != b`, both non-`A`), `alpha = v5 - beta = 784/15 = 52.2666...`,
`|Z_a| <= 56`, `E Z_a^3 = 2926.032...`, `E Z_a^4 = 163909.15...`.
`lambda = 14/15`, `K = lambda I + (1/60) 1 1^T`.

## 1. Claim 1: the sharpened one-C lower bound

### 1a. The KL bracket

For `L <= h`, the one-C words `A^{h-1}C` and `A^h C` have exactly `L`
windows containing the `C` (one at each offset) and `h-L` all-`A` windows.
Hence, exactly,

    q_h = q_A (1 + S/h),   S = sum_{i=0}^{L-1} Z_i,   Z_i iid under q_A,

and `KL(q_h||q_{h+1}) = E_{q_A}[(1+S/h) log((1+S/h)/(1+S/(h+1)))]`.
The audit script checks this identity with exact `Fraction` read laws
built as uniform mixtures over starts (12 instances, `L = 2,3`). The
reduction itself is correct, including at `h = L`.

With `a = S/h`, `b = S/(h+1)`, `tau = a - b = S/(h(h+1))`, for
`h >= 1000L`: `|a| <= 56L/h <= 0.056`, so `1 + a >= 0.944`, and
`|tau| <= 56L/(h(h+1)) <= 2.8e-5` for `h >= 2000`. Expanding in `tau`,

    (1+a) log((1+a)/(1+b)) = tau + tau^2/(2(1+a)) + R3,
    |R3| <= tau^2 * |tau|/(3(1+a)^2 (1-rho)),  rho = |tau|/(1+a) < 10^-4,

so the cubic-and-higher part contributes at most about `10^-5` relative
to the main term. Moreover

    tau^2/(1+a) = tau^2 - tau^2 a + tau^2 a^2/(1+a),

with `E tau = 0`, `E tau^2 = L v5/(h^2 (h+1)^2)`,
`E[S^3] = L mu3`, `E[S^4] = L mu4 + 3L(L-1) v5^2`. Relative to
`T0 = L v5/(2h^4)`:

* `E tau^2 / 2` differs from `T0` by the factor `(h/(h+1))^2 >= 0.999`;
* the `tau^2 a` term is at most `(mu3/(v5 h)) <= 55.02/h <= 0.028` (at
  `h >= 2000`, which follows from `h >= 1000L`, `L >= 2`);
* the `tau^2 a^2/(1+a)` term is at most
  `1.06 * (3L v5/h^2 + mu4/(v5 h^2)) <= 0.001`, using `L/h <= 1/1000`.

Total deviation `< 0.03`, well inside the stated `[0.9, 1.1]` bracket.
**Statement PASS.** The note's proof sketch is not complete as written:
it bounds `E[tau^2/(1+a)]` by an expansion whose last term carries a
`1/(1+a)` factor that is used without comment, and it dismisses the
cubic remainder as `O(L/h^6)` although the expectation involves the
correlated denominator `(1+a)`. Both gaps are repaired by the bounds
above; the constants `3000` for `mu3` and `2*10^5` for `mu4` in the note
are valid upper bounds for the exact moments.

### 1b. From the pair to `N*`: the `B` versus `B-1` repair

Binary testing is applied correctly in substance:
`n KL >= kl(1-delta || delta) = (1-2delta) ln((1-delta)/delta)
>= (t-2) ln 2` for `delta = 2^-t`, `t >= 3` (the last inequality is
`(t-1)(1-2^{1-t}) >= t-2`, i.e. `(t-1) 2^{1-t} <= 1`, true for `t >= 3`).

However, the note applies the bracket at `h = B` to the pair of lengths
`B` and `B+1`. The second word is outside the class defining
`N*(B,L,delta)` (lengths at most `B`). The pair inside the class is
lengths `B-1` and `B`, whose KL is bounded at `h = B-1`. The corrected
statement is:

> For `B - 1 >= 1000L` (in particular `B >= 1000L + 1`) and `t >= 3`,
> `N*(B,L,2^-t) >= (t-2) ln2 * (2/(1.1 v5)) * (B-1)^4 / L`.
> Since `(B-1)^4/B^4 >= 0.998` for `B >= 2001`, this also gives the
> stated order and constant up to a factor `0.998`.

The recorded bound on `main` (Sec. 7 of the bounded-defect note) makes
exactly this `g = B-1` choice, so this is a one-off-by-one repair, not a
change of scale. The claimed improvement factors (`1244 (t-2)/t`, about
`410` at `t = 3`) are arithmetically correct for the corrected constant.
**PASS with stated repairs.** As written, `h = B` giving exactly
`B^4/L` is not justified.

### 1c. Lemma B: adjacent-length optimality at chi-square level

For lengths `h < h'`, put `Delta_a = h' c_a(S) - h c_a(S')`. The
degree-one coefficient of `q_S - q_{S'}` in the `q_A` expansion at a
fixed read position is `Delta_a/(h h')`, so the correct normalized
degree-one chi-square under `q_A` is

    L * Delta^T G Delta / (h^2 h'^2)

(the note omits the denominator in Sec. 4.1; the minimization is
unaffected). For `h' = h + 1` primitive `S, S'`:

* `Delta != 0`: `Delta = 0` would give `(h+1) c = h c'`, hence
  `h | c_a` for all `a` (coprimality), forcing a point-mass composition
  and a constant, non-primitive word. Correct.
* On the non-`A` letters, `G = alpha I + beta J` with `alpha = 784/15`,
  eigenvalues `alpha, alpha, alpha + 3 beta`; the smallest eigenvalue is
  exactly `alpha = 52.2666...` (the note's `52.27` is a rounding up;
  `alpha > v5/2` is what is used and is true).
* If the non-`A` part `x` of `Delta` is nonzero integer, either
  `||x||^2 = 1`, i.e. `x = +- e_a`, with value `v5`, or `||x||^2 >= 2`
  with value `>= 2 alpha = 104.53 > v5`. Hence the minimum is `v5`,
  attained exactly for `Delta = +- (e_a - e_A)`.

**PASS with repairs:** (i) restore `/ (h^2 h'^2)`; (ii) use exact
`alpha`; (iii) equality is the Delta condition `+- (e_a - e_A)`, which
the note calls "one-C-like" — it is a statement about the normalized
composition difference, not a literal characterization of the words;
(iv) as the note itself states, this is a `q_A`-chi-square statement and
does not by itself order exact KL values, because the denominator
change from `q_A` to `q_{S'}` can change constants. The finite
exhaustive closest-pair checks in the shipped scale verifier are
consistent with this, but they are small-case evidence only.

## 2. What claim 1 does not show

Lemma B is only for adjacent lengths. Proportional pairs
(`h' = m h`, same normalized composition) have `Delta = 0` identically,
so the degree-one term vanishes there; their separation is the subject
of Theorem B (claim 4), at a different scale. The Fano discussion in
Sec. 4.3 of `nstar-scale-506.md` ("cross-length pairs at length distance
`k` have KL at least ... `k^2 L/(h^2 h'^2)`") is therefore not correct
as a general statement for proportional pairs; it is presented inside a
section labelled conjectural, and the audit treats it as heuristic only.

## 3. Claim 2: the frequency pre-filter — FAIL at `O(B^4 t/L)`

### 3a. The conditional integer lemma is correct

If `|pi_hat - pi|_inf <= 1/(100 B^2)` and some `h' in [L,B]` admits a
composition `c'` with `|c'/h' - pi_hat|_inf <= 1/(100 B^2)`, then
`|c'_a h - c_a h'| <= h h'/(50 B^2) <= 1/50`, an integer, hence `0`.
So `c'/h' = c/h`, `h'` is a multiple of `d = h/gcd(c_1,...,c_4)`
(Bézout, since `c/gcd(c)` is a primitive integer vector), and `d >= 2`
for primitive words (`d = 1` forces `c = h e_a`). Two survivors have
exactly proportional compositions, so `Delta = 0` and the degree-one
term vanishes on every surviving pair. All of this is correct, and the
audit script re-checks the integer step over all 4-letter compositions
for `B <= 7` (1388 cases).

### 3b. The sample cost for pi is misstated

Both notes obtain `|pi_hat - pi|_inf <= 1/(100 B^2)` at
`n = O(B^4 t/L)` from an `O(sqrt(t/(nL)))` letter-frequency bound.
That bound treats the `nL` observed letters as if independent. They are
not: letters within one read share a uniform start.

Explicit counterexample to the pooled letter-frequency rate. Take
`S = A^{5L} C^{5L}` (`h = B = 10L`; it is primitive, and singleton-fibre:
incidences force the counts `5L, 5L`, and the spectrum forces exactly one
`AC` and one `CA` adjacent pair, hence two runs). The per-read observed
`A`-frequency has variance `Var = 0.192` at `L = 10` (exact computation
in the script; `0.190` at `L = 20`), i.e. `Theta(1)`, not `Theta(1/L)`:
a typical read lies inside one block. The pooled standard error at
`n = B^4/L` is therefore `100 sqrt(Var * L) = 138.6` times the target
`1/(100 B^2)` at `L = 10`, growing like `sqrt(L)`. The same applies to
any single read position. So the letter-frequency estimator in the
notes does **not** pin `pi` to `1/(100 B^2)` at `O(B^4 t/L)` reads.

Corrected sufficient cost for the letter-frequency estimator: use one
position (or the per-read frequency as an `(n,1)`-bounded average) and
Hoeffding over `n` reads, then apply `M = K^{-1}` with
`||M||_{inf->inf} = 62/56` (the note's `60/56` is the max entry, not the
operator norm). This gives `|pi_hat - pi|_inf <= 1/(100 B^2)` with
probability `>= 1 - 2^-t` for `n >= C B^4 t` with an absolute
`C` of order `10^4` — a factor `L` above the target scale.

**Verdict: FAIL as stated/proved.** This audit does not prove that no
structural estimator could pin `pi` at `O(B^4 t/L)` (the block example
carries length information in its mixed windows); it proves that the
argument given in the notes is invalid, and the repaired letter-frequency
cost is `O(B^4 t)`. Consequently every downstream use of the pre-filter
"at the target cost" — `nstar-scale-506.md` Sec. 4.4 and Sec. 6, and
`nstar2-separation-506.md` Sec. 3 and the survivor-stage discussion in
Sec. 6 ("settled up to the parametric step") — is downgraded to:
correct *conditional* on the `1/(100 B^2)` event, with that event
established by the letter-frequency route only at `O(B^4 t)` reads.
Theorem B itself (claim 4) is a pure KL statement about proportional
pairs and is unaffected.

## 4. Claim 3: refutation of same-length `c/h` separation

Let `X, Y` be two distinct letters different from `A`, and
`S = A^{h-1} X`, `T = A^{h-1} Y`, `L <= h`.

*Primitive.* A repetition of a shorter word would give the non-`A`
letter count `0` or `>= 2`; the count is `1`. Correct.

*Singleton own-length L-fibre.* The spectrum has `L` windows containing
the `X` (one per offset) and `h-L` all-`A` windows. Any competitor with
the same spectrum has letter-incidence totals forced by the spectrum;
each position lies in exactly `L` windows, so its `X`-count satisfies
`L * #(X) = L`, i.e. `#(X) = 1`, and similarly the other counts are
`#(Y) = 0`, `#(A) = h-1` (for `S`). Hence it is a rotation of `S`. The
audit script checks this by the same incidence argument plus explicit
enumeration of count-compatible words (including at `h = 112L`).
Correct for all `L <= h`.

*Read law.* `q_S = q_A (1 + S_X/h)` exactly, as a mixture over uniform
starts passed through `K` (`19/20` diagonal, `1/60` off-diagonal). The
audit script verifies the identity against read laws constructed
directly from that mixture (exact `Fraction`s), not from the tilted
formula. Correct.

*Upper bound (the refutation).* With `u = S_X/h`, `v = S_Y/h`,
`|u|, |v| <= 56L/h <= 1/2` for `h >= 112L`,

    KL(q_S||q_T) <= chi^2(q_S||q_T) = E_{q_A}[(u-v)^2/(1+v)]
                 <= 2 E[(u-v)^2] = 2 * (2 L alpha)/h^2 = 4 L alpha/h^2,

since `E[(Z_X - Z_Y)^2] = 2(v5 - beta) = 2 alpha`. This is fully proved
in the note and is the part that refutes `KL >= c/h` for every fixed
`c` (take `h >= max(112L, 8 L alpha/c)`). **PASS.**

*Lower bound 0.7.* The note's Taylor argument leaves the fourth-order
remainder as an unspecified `O(L^2/h^4)`. Repaired proof: expand
`f(u,v) = (1+u) log((1+u)/(1+v))` to degree 4. The degree-3 expectation
is `L/h^3 * (-mu3/2 + E[Z_X Z_Y^2]/2)`, relative to `L alpha/h^2` at most
`1464/(alpha h) <= 0.125` for `h >= 224`. The degree-4 expectation is
`(E u^4 - E[u v^3])/3 <= E u^4/3`, relative at most `0.023` for
`h >= 112L` (worst case `L = 2`, decreasing in `L`). The tail after
degree 4 is bounded, by the series for `A(t) = (1+t) log(1+t)` and for
`log(1+t)` on `|t| <= 1/2`, by `0.2|u|^5 + |v|^5`; with
`E|S|^5 <= (E S^6)^{5/6}` and
`E S^6 = L mu6 + 15L(L-1) mu4 v5 + 15L(L-1)(L-2) v5^3 <= C0 L^3` for
`C0 = mu6/4 + 15 mu4 v5/2 + 15 v5^3` (using `L >= 2`), the tail ratio is
at most `1.2 C0^{5/6}/(alpha 112^3 L^{3/2}) <= 0.047`, decreasing in
`L`, worst case `L = 2`. Total deviation `< 0.20`,
hence `KL >= 0.8 L alpha/h^2`, in particular the stated `0.7`.
Numerically (correct weights, Sec. 7 script) the ratio
`KL / (L alpha/h^2)` at `h = 112L` is `0.893, 0.926, 0.943, 0.954, 0.976,
0.988` for `L = 2,3,4,5,10,20`. **PASS with stated repairs.** The
asymptotic `KL = (L alpha/h^2)(1+o(1))` holds as `h -> infinity` for
fixed `L` (each relative term above vanishes); uniformly on
`h >= 112L` only the bracket `0.7`–`4` is claimed.

*Verifier defect (finite check, not the theorem).* The shipped
`verify_506_nstar2_separation.py` uses weight `2/60` for the fourth
category `n_other` in `same_length_tilted_kl`. The fourth category is
the single remaining letter, probability `1/60`; the shipped weights
sum to `(61/60)^L`, not `1`. (In the scale verifier the analogous
`2/60` is correct, because there "other" lumps two letters.) With the
correct weight, the ratios at `(L,h) = (2,1000), (3,1000)` are `0.973,
0.973` — the note's "within 2% of 1" becomes 2.7%, as expected from the
cubic term `28/h`. The refutation itself (`KL < 1/h` at `h = 1000`) is
unaffected and is re-checked by the audit script.

*Equal-composition survivors (transposition pair).* For
`S = A^{h-2}BC`, `T = A^{h-2}CB` (`h >= 16` in the table), the audit
script recomputes exact KLs (both directions are equal by the `B/C`
symmetry) and confirms the note's table, including the `h = 4096` row
absent from the shipped verifier:

| L | h | KL | h*KL |
| --- | --- | --- | --- |
| 2 | 16 | 0.343993 | 5.5039 |
| 2 | 64 | 0.0570300 | 3.6499 |
| 2 | 256 | 0.00899791 | 2.3035 |
| 2 | 1024 | 0.00121593 | 1.2451 |
| 2 | 4096 | 0.000124114 | 0.5084 |
| 3 | 16 | 0.589269 | 9.4283 |
| 3 | 64 | 0.107673 | 6.8911 |
| 3 | 256 | 0.0177965 | 4.5559 |

`h*KL` is strictly decreasing on these instances. This is finite
evidence **against** a `c/h` bound for equal-composition same-length
pairs; it is not a proof that `h*KL -> 0`, and the note correctly
labels it as such. Singleton-fibre for this pair (repaired proof):
incidences force counts `(h-2, 1, 1)`; the unique spectrum window
starting with `B` begins `BC`, so in any competitor the cyclic successor
of its sole `B` is `C`, i.e. it is a rotation of `S` (for `h >= 3`).

## 5. Claim 4: Theorem B and its consequences

Setup: `S, T` primitive singleton-fibre, lengths `h < h' = m h`,
`m >= 2`, `c^T = m c^S`; `k*` the least `k <= L` with different
`k`-window distributions `P_S^(k) != P_T^(k)`.

*Existence of `k*`.* If all `k <= L` agreed, the `L`-spectra would
satisfy `spec(T) = m * spec(S) = spec(S^m)`; the rotation class of `S^m`
would lie in `T`'s fibre, forcing `T` to be a rotation of the repetition
`S^m`, contradicting primitivity. Correct. (The same argument works for
`m = 1`, giving the Sec. 6 extension for same-length equal-composition
pairs.)

*Tensor identity and Pinsker.* Let `D = P_T^(k*) - P_S^(k*)`. Each
one-coordinate marginal of `D` is `pi - pi = 0` by proportionality.
Writing `K = lambda I + (1/60) 1 1^T`, every term of
`K^{tensor k*}` containing a `1 1^T` factor contracts `D` over that
coordinate and vanishes, so the noisy marginal difference is
`lambda^{k*} D`. Data processing to the first `k*` read coordinates and
Pinsker (`KL >= (1/2)||.||_1^2`, natural log) are applied correctly.
**Scaling repair:** the note's sentence "entries are integer multiples
of `1/m`, `||D||_1 >= 2/m`" applies to `hD`, not `D`. Correctly:
`hD = C_T/m - C_S` has entries in `(1/m) Z` and sum zero, so
`||hD||_1 >= 2/m`, i.e. `||D||_1 >= 2/h'`, and

    KL(q_S||q_T) >= (1/2) lambda^{2k*} (2/h')^2 = 2 lambda^{2k*}/h'^2.

The stated bound is correct. The audit script checks
`K D K^T = lambda^2 D` exactly for all 144 basis matrices with zero row
and column sums.

*Corollary B1 (`k* = 2`).* `KL >= 2 lambda^4/h'^2 >= 2 lambda^4 L/B^4`
uniformly (using `h' <= B` and `L <= B^2`). Arithmetic repair:
`2 lambda^4 = 76832/50625 = 1.517669...`, not `1.417...` (that is
`2 lambda^5`). The corollary is therefore stronger than printed.

*Corollary B2.* From `k* <= L`,
`KL >= 2 lambda^{2L}/B^2 >= L/B^4` whenever
`ln2 + 2L ln lambda + 2 ln B - ln L >= 0`. The note asserts this follows
from `L <= 5 + 7.25 ln B` without proof. It is true (in context
`L <= B`): the left side is decreasing in `L`, so take
`L = min(B, 5 + 7.25 ln B)`. With `x = ln B`, `a = ln(15/14)`, on the
branch `L = e^x` the expression is `ln2 + x - 2a e^x`, concave, positive
at `x = ln2` and at the crossing `e^x = 5 + 7.25x` (`x ~= 3.386`, and
`x < 4` since `e^4 > 5 + 7.25*4`; value
`(ln2 - 10a) - (14.5a - 1) x ~= 0.00322 - 0.00040 x > 0`); on the other
branch its derivative is at least `0.75` and it agrees at the crossing.
The script also verifies the implication for all `B <= 5000`. **PASS
with stated repairs.**

*Sharpness example (`k* = L = 4`).* `S = AAAB`, `T = AAAABAAB`:
compositions `(3,1)` and `(6,2)`; window counts agree proportionally
for `k = 1,2,3` and differ at `k = 4` (recomputed in the script).
Both are primitive; singleton-fibre is checked in the script by the
incidence-count enumeration (counts `(3,1)` and `(6,2)` force
`4` and `28` candidates respectively). Exact `KL = 0.402` in both
directions, against the Theorem B bound `2 lambda^8/64 = 0.0180`.
Correct. This shows the `lambda^{2k*}` loss cannot be removed from
the *k\*-marginal Pinsker method*; it does not show the true KL is as
small as the bound.

## 6. Claim 5: scope discipline

Both notes state on their first pages that they are partial, claim no
Lean formalization and no milestone-2 completion, and state the
uniform-in-`L` upper bound `N* = O(B^4 t/L)` is **open**. That headline
scope is accurate, and after the repairs above the remaining proved
content is:

* a sharpened adjacent-length lower bound (order `B^4/L`, `L`-free
  constant up to the `(B-1)^4` repair), for `B` large relative to `L`;
* a refutation of `c/h` same-length separation for all promised pairs,
  with exact rate `L alpha/h^2`;
* Theorem B for proportional survivors, uniform when `k* = 2`, and for
  `L <= 5 + 7.25 ln B` in general;
* for each fixed `L`, `N* = Theta_L(B^4 t/L)` for `B > L` from the
  recorded lower bound and the recorded dense-split upper bound on
  `main` (not re-proved here).

Local claims beyond what is proved (repairs applied above): the
pre-filter sample rate (Sec. 3, the substantive one); the exact
`B^4` in Corollary A (Sec. 1b); the missing normalization in Lemma B
(Sec. 1c); the unspecified `O(L^2/h^4)` in the same-length lower bound
(Sec. 4); the wrong fourth-letter weight and "within 2%" in the
separation verifier (Sec. 4); the `2 lambda^4` arithmetic and the
`hD` scaling sentence (Sec. 5); the `h = 4096` transposition row
missing from the shipped verifier (recomputed here); and the
uncritical cross-length scale sentence in `nstar-scale-506.md`
Sec. 4.3 noted in Sec. 2 above. None of these is presented by either
note as a uniform estimator, and the pre-filter flaw only widens the
gap to the uniform target.

## 7. Evidence

`python3 docs/research/verify_506_nstar_audit.py` checks, independently
of both shipped verifiers:

* exact channel moments `v5, beta, alpha, mu3, mu4, mu6`,
  `E[Z_B Z_C^2]`, the Gram block `alpha I + beta J`, and
  `Delta^T G Delta >= v5` on integer vectors in `[-3,3]^3` (the
  general integer step is the eigenvalue argument in Sec. 1c);
* the one-defect identity `q = q_A(1 + S/h)` against exact mixture read
  laws (12 instances);
* adjacent one-C KL ratios at `h = 1000L` inside `[0.9, 1.1]`
  (`L = 2,3,4,5,10`), and same-length ratios at `h = 112L` inside
  `[0.7, 4]` (`L = 2,...,20`) with weights summing to `1`;
* primitivity and singleton-fibre (incidence-count enumeration) for the
  refutation pair at `h = 2L` and `h = 112L`, for the transposition pair
  at small `h`, and for both Theorem B example pairs;
* the pre-filter integer step for all 4-letter compositions, `B <= 7`;
* the pooled-variance counterexample (`Var = 0.192` at `L = 10`,
  standard-error/target ratio `138.6`);
* `K D K^T = lambda^2 D` for 144 exact basis matrices;
* `k*` values `2, 3, 4` for the three proportional example pairs,
  including `k* = L = 4`, with exact KL above the Theorem B bound;
* the transposition KL table of Sec. 4, strictly decreasing `h*KL`;
* the arithmetic `2 lambda^4 = 1.517669...`, `((B-1)/B)^4 >= 0.998` at
  `B = 2001`, and the Corollary B2 implication for `B <= 5000`.

These are finite checks and exact rational identities; the
all-parameter statements rest on the analytic arguments in Secs. 1, 4,
5. No end-to-end simulation is claimed.

## 8. Failed approaches and limitations of this audit

* The shipped separation verifier's tilted KL could not be reused: its
  fourth-letter weight is wrong (Sec. 4). Its identity and singleton
  checks are correct and were re-derived independently.
* A Pinsker-only lower bound for the same-length pair gives only about
  `0.25 L alpha/h^2` (via `E|W|` and fourth moments); the `0.7` bracket
  needs the degree-4/tail expansion of Sec. 4.
* The pre-filter audit separates three statements that the notes run
  together: the integer lemma (true), the pooled-estimator rate
  (false, Sec. 3b), and the existence of some structural estimator at
  `O(B^4 t/L)` (not disproved here, but not proved in the notes; the
  block example shows it would have to exploit window structure beyond
  letter frequencies).
* Recorded results on `main` (adjacent-length lower bound at
  `(ln2)/(684 v5)`, dense-split upper bound, fixed-`L` theta statement)
  were used as cited inputs and not re-proved.

## 9. Session ledger

* **Question:** independently audit, claim by claim, the session-49
  `N*` scale and separation notes at `ceeb21a` in the #506 scope lock.
* **Result:** the sharpened adjacent-length lower bound, the
  same-length refutation, and Theorem B all survive with the repairs
  in Secs. 1, 4, 5; the frequency pre-filter at `O(B^4 t/L)` **fails**
  as argued in the notes (conditional lemma correct, letter-frequency
  cost `O(B^4 t)`); uniform-in-`L` `N* = O(B^4 t/L)` remains open in
  both notes, correctly stated.
* **Epistemic class:** independent analytical audit with exact finite
  verification; repaired proof steps are analytic, finite tables are
  labelled as finite.
* **Assumptions:** epsilon = 1/20 as above; primitive singleton-fibre
  truths; `L <= h <= B`, `L >= 2`; recorded `main` bounds cited in
  Sec. 6 used as inputs.
* **Evidence:** `verify_506_nstar_audit.py` (ends `OK`); both shipped
  verifiers rerun (scale verifier passes as shipped; separation
  verifier passes its assertions but its tilted-KL weights are wrong,
  Sec. 4).
* **Failed approaches:** reusing the shipped tilted same-length KL;
  Pinsker-only lower bound for the `0.7` bracket; the `nL`-independent
  Hoeffding rate for pooled letters.
* **Recommended next packet:** either give a structural (window-based)
  proof that `pi` can be pinned to `1/(100 B^2)` at `O(B^4 t/L)` reads
  uniformly, or rework the survivor route at the honest `O(B^4 t)`
  pre-filter cost and determine whether the uniform target is thereby
  lost or recoverable; in parallel, determine the true asymptotics of
  the transposition-pair KL (Sec. 4 table) and of proportional pairs
  with `k* > 2`.
* **Branch:** `research/506-s49-nsaudit-20261211`; commit recorded in
  the branch history (this note and its verifier). Audited branch was
  not edited.
