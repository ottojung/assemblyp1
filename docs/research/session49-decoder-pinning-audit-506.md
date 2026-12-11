# Independent audit of three session-49 notes: pair decoder and pinning (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-bdaudit-20261211`.  The auditor wrote none of the audited
notes and edited none of the audited branches.  This audit settles no
milestone, makes no Lean claim, and changes no goal.

Audited packets (fetched from `origin`):

1. `docs/research/pair-spectrum-phase-ambiguity-506.md` with
   `docs/research/verify_506_pair_spectrum.py` on
   `origin/research/506-s49-bldecode-20261211` at `fc91c56` ("Note 1").
2. `docs/research/pair-class-decoder-506.md` with
   `docs/research/verify_506_pair_decoder.py` on
   `origin/research/506-s49-bldecode2-20261211` at `090377a` ("Note 2").
3. `docs/research/pinning-autocorrelation-506.md` with
   `docs/research/verify_506_pinning.py` on
   `origin/research/506-s49-pinning-20261211` at `27db1f8` ("Note 3").

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution,
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No other noise rate is considered.  No general lower bound and no milestone
completion is claimed in any audited note or in this audit.

Accepted notes on `main` read before starting and built on rather than
repeated: the controlling plan above,
[pair-length-collision-506.md](pair-length-collision-506.md) (pair marginals
do not determine length across lengths),
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md),
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md),
[moment-reconciliation-506.md](moment-reconciliation-506.md), and
[single-placement-moments-506.md](single-placement-moments-506.md).
Imported results are labelled as imports below; in particular the exact
pair-count theorem at `h = L` with `n = 160 L (t + log2(2L))` is taken from
the fetched full-read audit on `origin/optimal-noisy`
(`full-read-degeneracy-audit-506.md` at `0099a40`, §5.1: the crude variance
and Bernstein arithmetic giving the constant 160 was rechecked there; the
`h > L` clause and the deterministic length test in that ledger fail there).

Companion independent verifier (this audit's own code, standard library
only, exact `Fraction`/integer arithmetic except where labelled numeric):
[`verify_506_session49_bdaudit.py`](verify_506_session49_bdaudit.py).
Recorded output is in §8.  Finite checks are evidence for the finite
statements only; the all-parameter statements rest on the proofs and
repairs written below.

## 0. Summary of verdicts

Verdicts are **PASS**, **PASS with stated repairs** (the statement is true
only after the correction stated in the referenced section), or **FAIL**
(the statement as printed is false or the argument does not establish it).

| Claim | Verdict |
|---|---|
| N1 Prop. 2.1: pair data = rank-one Fourier family `F(k)F(k)^*` | PASS (§2.1) |
| N1 Cor. 2.2: ambiguity is one unit phase per frequency | PASS (§2.1) |
| N1 Prop. 2.3: Galois equivariance of phases | PASS (§2.1) |
| N1 §2.3 root-of-unity size bound `prod d` | FAIL (§2.2: odd `d` has `2d` roots; corrected bound in N2) |
| N1 Prop. 3.1: support Galois-invariant, contains 0, generates `Z_L` if primitive | PASS with stated repairs (§2.1) |
| N1 Prop. 3.2: Hamming profile is pair data | PASS (§2.1) |
| N1 Prop. 4.1: full-support bispectrum determination | PASS with stated repairs (§2.3) |
| N1 Prop. 4.2: `A^3C^3` bispectrum counterexample at `L=6` | PASS with stated repairs (§2.3) |
| N1 Prop. 5.1: every two-defect truth is pair-rigid | PASS (§2.4) |
| N1 §5.1 length-blind decoder / uniform pair theorem / deterministic length test | FAIL (§2.4) |
| N1 Thm. 5.2 conditional triple decoder, constants, `M(a,a)=59/56`, `M(a,b)=-1/56` | PASS with stated repairs (§2.5) |
| N1 §6 `L=6` collision witness, phases, triple separation | PASS (§2.3) |
| N2 §2.2 `L=7` non-integral phase, first at `L=7` | PASS (§3.1) |
| N2 Prop. 3.1 integral-phase class bound `prod 2d` | PASS with stated repairs (§3.2: the `2^{O((log L)^2)}` simplification FAILs) |
| N2 Prop. 3.2 singleton-letter reconstruction | PASS (§3.3) |
| N2 Lemma 4.1 order-`r` variance bound `r^2 alpha^{2r}/L` | PASS (§3.4) |
| N2 Bernstein consequence, coefficients 50.016 (`r=3`) / 97.982 (`r=4`) | FAIL (§3.4: about `2x` too small; corrected 101.591 / 197.608 safe) |
| N2 Thm. 4.2 full support implies triple separation | PASS with stated repairs (§3.5) |
| N2 §4.3 `L=12` pair shares pair and triple counts, separated at order 4 offsets `(1,2,4)` | PASS (§3.6) |
| N2 §4.3 censuses: first binary triple collision `L=12`; none DNA `L<=7`; all `L<=12` separated at order 4 | PASS (§3.6) |
| N2 §5.1 backtracking lister `O(VL)` | PASS with stated repairs (§3.7: wrap pairs) |
| N2 §5.2 integral-phase lister cost, `O(L^5)` for prime `L` | FAIL as stated (§3.8: missing base lift) |
| N2 §5.3 prime-`L` univariate remark | PASS as a labelled unproved remark only (§3.8) |
| N2 Thm. 6.1 conditional decoder | PASS with stated repairs (§3.9) |
| N3 Lemma 2.1 per-read clean covariance identity | PASS (§4.1) |
| N3 Lemma 2.2 `sum_d gamma_aa(d) = 0` | PASS (§4.1) |
| N3 Lemma 2.3 noisy covariance identity (final formula) | PASS with stated repairs (§4.2: proof's diagonal line is wrong) |
| N3 Cor. 2.4 Hoeffding letter bound and `0.59` threshold | PASS (§4.3) |
| N3 Cor. 2.4 Bernstein/`Lambda` refinement | PASS with stated repairs (§4.3) |
| N3 Lemma 3.1 block window law | PASS (§4.4) |
| N3 Prop. 3.2 `V_A = 1/4 - (L^2-1)/(3Lh)` | PASS with stated repairs (§4.4: `Gamma` notation off by `L`) |
| N3 letter-route `Theta` loss on block words | PASS with stated repairs (§4.5: linear estimator / asymptotic regime) |
| N3 Cramer-Rao floor for all letter-only estimators | FAIL (§4.5) |
| N3 Thm. 3.3 pair-window estimator pins block `(h,a)` at `O(B^4 t/L)`, `O(nL)` work | PASS with stated repairs (§4.6) |
| N3 Prop. 4.1 forward survivor bound, `z=0` criterion, gcd condition | PASS with stated repairs (§4.7) |
| N3 Prop. 4.1(1) converse / exact survivor characterisation `{z <= K}` | FAIL (§4.7) |
| N3 §4.2 iid-letter `1/(100B^2)` perspective | PASS with stated repairs (§4.8: heuristic only, as the note itself says) |
| N3 §5 survivor-route implications | PASS with stated repairs (§4.9) |

Bottom line.  The Fourier pair characterisation, both explicit witnesses
(`L=6` integral collision; `L=7` non-integral phases; `L=12` triple
collision separated at order 4), two-defect pair rigidity, the order-`r`
variance bound, the block covariance identities, and the block
pair-window theorem are correct after the repairs stated below.  The
load-bearing failures are: Note 1's odd-order root count and its
length-blind extension; Note 2's Bernstein constants (factor about two),
its asymptotic simplification of the integral bound, and its integral-phase
lister (a base lift is missing); Note 3's Cramer-Rao claim for arbitrary
letter-only estimators and the converse half of its survivor
characterisation.  No general decoder, no general pair-class bound, no
universal triple/order-4 separation, no uniform pinning, and no `O(nL)`
algorithm or lower bound is proved by the three notes, separately or
together.

## 1. Method and conventions

Each numbered proposition/theorem and each explicit finite witness in the
three notes was re-derived by hand from the definitions in §1 of each note
(`h = L` for Notes 1–2; general `L <= h <= B` for Note 3).  The shipped
verifiers were read only to identify the exact finite ranges they actually
cover (several printed evidence statements are wider than the shipped
code); every finite claim relied on below was recomputed by
`verify_506_session49_bdaudit.py`, which shares no code with the shipped
verifiers.  Bernstein's inequality is used in the standard form: for iid
centred variables with `Var <= sigma^2` and `|X - E X| <= M`,

```
P(|mean - E X| >= eps) <= 2 exp( - n eps^2 / (2 sigma^2 + 2 M eps / 3) ).
```

Here `alpha = 59/56`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), and
`M = K^{-1}` has `M(a,a) = 59/56`, `M(a,b) = -1/56` (checked exactly:
`K M = M K = I`, `||M||_{inf->inf} = 62/56 = 31/28`).  "Pair data" means
the labelled counts `Q_delta(a,b) = #{x : S_x = a, S_{x+delta} = b}` in
`Z_L` at `h = L`, unless a cross-length normalised signature is explicitly
imported from [pair-length-collision-506.md](pair-length-collision-506.md).

## 2. Note 1 (`fc91c56`): pair spectra at `h = L`

### 2.1 Rank-one family, phases, Galois equivariance, support, Hamming

**Proposition 2.1 — PASS.**  For `F_a(k) = sum_x 1[S_x=a] w^{kx}`,
`sum_delta Q_delta(a,b) w^{k delta} = conj(F_a(k)) F_b(k)`: substituting
`y = x + delta` gives `sum_x 1[S_x=a] w^{-kx} sum_y 1[S_y=b] w^{ky}`.
The inverse DFT recovers `Q_delta` (kernel
`(1/L) sum_k w^{k(d-d')} = delta_{d,d'}` checked exactly for `L <= 12`;
identity checked for all 4-letter words `L <= 5` in `Z[zeta_L]`).

**Corollary 2.2 — PASS.**  For nonzero vectors, `uu^* = vv^*` iff
`v = eps u` with `|eps| = 1`; if `u = 0` then `v = 0` and `eps` is
arbitrary (the note's parenthetical).  `eps_0 = 1` because `F(0)` is the
nonnegatively counted letter vector, which `Q_0` fixes;
`eps_{-k} = conj(eps_k)` whenever `F(k) != 0`, since
`F(-k) = conj(F(k))` for one-hot (real) words.  Two minor repairs to the
prose: (i) the summary's phrase "torsor over these equivariant phase
functions" is loose — the pair class is the one-hot part of an orbit under
the group of Galois-equivariant phase assignments on the support; not
every such assignment gives a one-hot word, so it is not a torsor onto
that group in general; (ii) in §2.3 the claim "`eps_k` lies in
`Q(zeta_d)`, hence is determined on `A_d` by one value" needs the standing
hypothesis `F(k) != 0` (then `eps_k = F'_b(k)/F_b(k) in Q(zeta_d)` for any
component `b` with `F_b(k) != 0`; `w^k` has order `d`, so both components
lie in `Q(zeta_d)`).

**Proposition 2.3 (Galois equivariance) — PASS.**  `sigma_g(F(k)) = F(gk)`
for `g` a unit mod `L`, by applying `zeta_L -> zeta_L^g` coefficientwise.
If `F'(k) = eps_k F(k)` and `F(gk) != 0`, comparing a nonzero component of
`eps_{gk} F(gk) = F'(gk) = sigma_g(eps_k) F(gk)` gives
`eps_{gk} = sigma_g(eps_k)`.  Exact check on the `L=6` collision (all
units, in `Q(zeta_6)`): PASS in the verifier.

**Proposition 3.1 (support) — PASS with stated repairs.**  (i) Galois
invariance: `F(gk) = sigma_g(F(k)) != 0` iff `F(k) != 0`.  (ii) `0` is in
the support since `F(0)` is the count vector.  (iii) Generation: repair
the subgroup phrasing to: if the support `Z` generated a proper subgroup
of `Z_L`, that subgroup is `{multiples of m}` for some `m | L`, `m > 1`;
then `F(k) = 0` unless `m | k`, and the inverse DFT gives
`S_{x + L/m} = S_x` for all `x`, contradicting primitivity.  The verifier
checks the equivalence "primitive iff support generates `Z_L`" for ternary
words `L <= 6`.

**Proposition 3.2 (Hamming profile) — PASS.**  `sum_a Q_delta(a,a)` counts
`{x : S_x = S_{x+delta}}`, i.e. `L - H_delta`.  Checked for ternary
`L <= 6`.

### 2.2 The §2.3 root-of-unity size bound — FAIL as printed

Note 1 §2.3 asserts that if `eps_k` is a root of unity in `Q(zeta_d)` then
"the `A_d` carries at most `d` possibilities" and
`|pair class| <= prod d <= L^{tau(L)}`.  This is false for odd `d`: the
roots of unity in `Q(zeta_d)` are `mu_d` for even `d` and `mu_{2d}` for
odd `d` (e.g. `d = 3` has six roots `±1, ±zeta_3, ±zeta_3^2`, all
compatible with `eps_{-k} = conj(eps_k)`).  Corrected count in the
integral subfamily (proved as Note 2 Proposition 3.1, §3.2 below):
at most `d` values for even `d`, at most `2d` for odd `d`, hence at most
`prod_{d|L} 2d = 2^{tau(L)} L^{tau(L)/2}` over all divisors.  The further
step Note 1 itself flags as missing — integrality of `eps_k` — is false in
general by Note 2 §2.2 (`L=7`, §3.1 below), so no bound of this form is
available for general pair classes.  The Galois determination itself
(§2.1) is unaffected.

### 2.3 Bispectrum: full support and the `A^3C^3` counterexample

**Proposition 4.1 (full support) — PASS with stated repairs.**  The
displayed induction formula in the proof is garbled and should be deleted.
The correct argument: for `j = 1, ..., L-2` choose letters `c_0, c_1, c_2`
with `F_{c_0}(j)`, `F_{c_1}(1)`, `F_{c_2}(j+1)` all nonzero (possible
independently since each *vector* `F(k) != 0` under full support); the
bispectrum relation reads `phi_{j+1} = phi_j + phi_1 - known_j`, so every
`phi_k` (`2 <= k <= L-1`) is `k phi_1` minus known terms.  The wrap
relation `(k, 1) = (L-1, 1)` then fixes `L phi_1` by known terms, so
`phi_1` has only the `L` rotation alternatives: the gauge
`phi_k -> phi_k + theta k` is discrete (`theta in (2pi/L) Z`), not a
continuous `theta`.  With those repairs the proposition is correct.

**Proposition 4.2 (`A^3C^3`, `L=6`) — PASS with stated repairs.**  Exact
recomputation: support `Z = {0,1,3,5}` (`F(2) = F(4) = 0`,
`F(k) = sum_x e_{S_x} w^{kx}`).  The phase family `eps_1 = e^{it}`,
`eps_5 = e^{-it}`, `eps_3 = eps_0 = 1` satisfies
`eps_a eps_b conj(eps_{a+b}) = 1` on every triple with
`a, b, a+b in Z` and a non-vanishing letter component (the only
constraints are `eps_1 eps_5 = 1` and `eps_3^2 = 1`); it is not a rotation
family (a rotation would force `eps_3 = eps_1^3`, false for general `t`).
Repairs: (i) the sentence citing "§5.1" for pair-rigidity of `A^3C^3` is a
wrong citation — §5.1 is the two-defect proposition, which does not cover
`A^3C^3`; pair-rigidity of this word is a finite fact (brute force over
binary words `L=6`, whose letter counts `Q_0` forces: checked); (ii) the
relation `phi_1 + phi_5 = phi_0` is the `a+b=0` reality relation, called
"trivial" in the note's own definition — the terminology should be made
uniform (the diagnostic graph unions `1~5` and still has the two
components `{1,5}`, `{3}`).

**`L=6` collision (§6) — PASS.**  `S = (0,0,1,1,0,1)`,
`S' = (0,0,1,0,1,1)` (letters `0,1` read as `A,C`): identical labelled
pair counts at all lags (checked directly, not via the binary shortcut),
both primitive, not rotations, Hamming profile `(0,4,4,2,4,4)`, phase
ratios integral `12`th-root-compatible values with
`eps_1 = zeta_6` in `Q(zeta_6)` coefficients `(0,1)`, exact Galois
equivariance, and triple separation at offsets `(1,3)`, pattern `000`
(counts `0` vs `1`).  The binary census values in Note 1 §5.3
(classes and maxima for `L = 6..16`) were recomputed by mask enumeration
and match the printed table; the phase-graph census (ternary
disconnected counts `0/240`, `18/696`, `0/2184`) also matches, as a
diagnostic only — neither note claims connectivity implies determination,
and that disclaimer is correct (the relations are ternary; merging indices
loses additive structure).

### 2.4 Two-defect rigidity — PASS; length-blind extension — FAIL

**Proposition 5.1 — PASS.**  For `S_d = A^{L-2} C^2` with defects at
`0, d`, `1 <= d <= floor((L-1)/2)`: `Q_delta(C,C) = 1` exactly for
`delta in {d, L-d}` (`delta != 0`; note `Q_0(C,C) = 2`) and `0` otherwise,
because the only ordered `C`-to-`C` lags are `d` and `L-d` (distinct since
`2d < L`).  `Q_0` fixes the letter counts `(L-2,2,0,0)`, so every
pair-equivalent word has two `C`'s at cyclic gaps `{d, L-d}` — one
rotation class.  Brute-force singleton classes checked for binary
`L <= 10` (and the lag formula for `L <= 30`).

**Length-blind claim — FAIL.**  The paragraph after Proposition 5.1
asserts a length-blind sharp-rate decoder via (a) the imported pair-count
theorem "uniform in `h >= L`" and (b) a deterministic test "`h = L` iff a
read window has `L` adjacent pairs".  Both fail as stated, independently
of Proposition 5.1:

* The fetched full-read audit (§5.3 there) refutes the uniform-`h` pair
  clause by observability: at `h > L` the number `m_delta(h)` of in-window
  lag-`delta` pairs depends on the unobserved `h`, circular summation
  over-counts wrapped pairs (explicit counterexample there:
  `S = (0,1,2)`, `h=3`, `L=2`, `delta=1`, `(a,b)=(1,0)`, circular
  expectation `1/3` vs `Q_delta = 0`), and normalised pair signatures
  provably agree across lengths
  ([pair-length-collision-506.md](pair-length-collision-506.md)).
* The deterministic test is not an observable statistic: for circular
  summation `sum_{a,b} X_delta = L` for every `h` (since
  `sum_a M(a,y) = 1`), and for linear summation it is `L - delta` for
  every `h`; no statistic in the note equals `m_delta(h)`.  (Support
  argument: a single fully noisy read string has positive probability
  under both an `h=L` truth and an `h>L` truth embedding it as a window.)

Corrected statement: two-defect truths decode at the sharp rate *at known
`h = L`*, conditional on the imported exact pair-count theorem at `h = L`
(§1).  A length-blind version needs a valid selector plus a valid
`h > L` statistic, neither of which is supplied here.

### 2.5 Theorem 5.2 (conditional triple decoder) — PASS with stated repairs

Constants first.  With `alpha = 59/56`, per test
`T(Y) = (1/L) sum_x prod M(c_i, Y_{x+t_i})` satisfies `|T| <= alpha^3`,
`E[T | rotation] = D_3/L` (each factor has mean `1[S = c_i]` since
`M = K^{-1}` and `K` is symmetric), and, conditionally on the rotation,
two summands are independent unless their coordinate sets intersect —
at most `3*3 = 9` partners per `x` — so with `|Cov| <= 2 alpha^6`,
`Var(T) <= 18 alpha^6 / L =: C0/L` (the conditional mean is
rotation-independent, so the unconditional variance obeys the same bound;
this sentence should be added).  Bernstein with centred bound
`M = 2 alpha^3` at `eps = 1/(2L)` gives failure
`2 exp(-n / (4L (2 C0 + 2 alpha^3/3)))`, i.e. the printed
`C = 4(2 C0 + 2 alpha^3/3) ≈ 200.064` is a correct, conservative constant
for the test step (the exact inverse `M(a,a) = 59/56`, `M(a,b) = -1/56`
is confirmed in §1).

Repairs needed for Theorem 5.2 as printed:

1. **Pair-step sample size and error budget.**  The stated
   `n >= C L (t + log2(2 N_tests))` pays only for the tests.  Exact pair
   counts at `h = L` additionally need (imported, §1)
   `n >= 160 L (t' + log2(2L))`, and the two steps' failure probabilities
   add.  Corrected hypothesis for `N_tests >= 1`:
   `n >= max{ 160 L (t+1+log2(2L)), C L (t+1+log2(2 N_tests)) }` gives
   total error `<= 2^-t` (split `t+1`/`t+1`, or any split summing
   correctly).  For `M = 1` there are no tests and the pair term alone
   (with `t` in place of `t+1`) suffices; the printed
   `log2(2 N_tests)` is undefined at `N_tests = 0` and needs that
   convention.
2. **Candidate-evaluation cost.**  The cost
   `O(nL log L + T_A + N_tests n L)` omits computing each candidate's
   predicted `D_3` values for the `N_tests` tests (naively
   `O(M N_tests L)`).  Either add that term or state that `T_A` includes
   evaluating the supplied tests on all candidates.  With `M, N_tests`
   bounded by constants the printed cost is recovered (remark (b) is
   correct in that regime).
3. **Exact pair step.**  "FFT" must be an exact convolution (NTT/CRT or a
   rounding-safe FFT with precision analysis); a floating FFT is not
   exact.  This is the detail already flagged in the fetched audit §5.2
   and does not affect the `O(nL log L)` order.

With (1)–(3) the conditional theorem is correct: enumerability of the
pair class in time `T_A` and triple separation of its elements remain
*assumptions*, and no bound on `M` is proved (see §3.1–§3.2 for why the
Galois route cannot supply one in general).

## 3. Note 2 (`090377a`): non-integral phases, triple collision, conditional decoder

### 3.1 The `L=7` non-integral counterexample — PASS

`S = (0,0,0,1,0,1,1)` (`A = {3,5,6}`), `S' = (0,0,0,1,1,0,1)`
(`A' = {3,4,6}`): identical pair data (both difference multisets give
`Q_delta(1,1) = 1` for all `delta != 0`; checked directly), both
primitive, not rotations.  Exact recomputation in `Q(zeta_7)`:
`eps_1 = (1 + z - z^2 + z^5)/2`, coefficients
`(1/2, 1/2, -1/2, 0, 0, 1/2)`, agreed by both letter components.
Non-integrality in the power basis shows `eps_1` is not an algebraic
integer (for prime cyclotomic fields `Z[zeta_7]` is the full ring of
integers — standard; the note should cite this rather than parenthesise
it), hence not a root of unity.  Independently of that theorem, the
verifier checks directly that no power `eps_1^m`, `1 <= m <= 14`, equals
`1` in `Q(zeta_7)`; roots of unity in `Q(zeta_7)` are `mu_14`, so
`eps_1` is not a root of unity (its modulus is `1` by pair equality; the
numeric value `1.000000000000` is only a diagnostic).  Minimality:
every DNA pair class with `L <= 6` has integral phases (all words
`L = 2..6` grouped by exact pair counts, phases compared in subfields
`Q(zeta_d)`), so `L=7` is indeed the first length — Note 2's printed
census covers DNA `L=4..6`; the `L=2,3` gap is closed by the check here.
Existence of non-integral binary classes for each `L = 8..14` was also
reconfirmed (existence only; the printed maximum-denominator values are
in the `Q(zeta_L)` basis of the shipped verifier and are a finite,
non-load-bearing detail whose basis convention should be stated).

Consequence (correct in Note 2): Note 1's §2.3 size bound is unavailable
in general, and the pair class is not a torsor over roots of unity.  A
general polynomial bound on pair-class size remains open (finite maxima
recomputed here: binary classes `L <= 16`, §2.3; Note 2's `L=17..20`
values `4,8,4,12` and its explicitly unshipped scratch values at
`L=22,24` were not re-run in this audit's verifier and carry no logical
weight).

### 3.2 Integral-phase bound — PASS with stated repairs (asymptotic FAILs)

Proposition 3.1's finite bound is correct: under the hypothesis that
every phase ratio in the class is a root of unity, `alpha_d` at a
generator of order `d` lies in `mu_d` (`d` even) or `mu_{2d}` (`d` odd)
inside `Q(zeta_d)`, Galois equivariance (§2.1) determines all
`eps_k` from `(alpha_d)`, inverse DFT determines `S'`, and
`|pair class| <= prod_{d|L} 2d = 2^{tau(L)} L^{tau(L)/2}` (the identity
`(prod_{d|L} d)^2 = L^{tau(L)}` was checked for `L <= 500`).

The displayed simplification `= 2^{O((log L)^2)}` is false in general.
`log2` of the bound is `tau(L) (1 + (log2 L)/2)` with
`tau(L) = 2^{O(log L / log log L)}` only an upper bound on `tau` itself;
along primorials `L_k` (product of the first `k` primes, `tau = 2^k`,
`log L_k = O(k^2)` by Bertrand's postulate `p_{i+1} < 2 p_i`), the ratio
`log2(bound)/(log2 L_k)^2` is unbounded (finite illustration in the
verifier: ratios `1.15, 1.31, 1.69, 2.44, 3.73, 5.99` along primorials up
to `9,699,690`).  Corrected asymptotic: the bound is
`2^{O(tau(L) log L)}`, subexponential since `tau(L) = L^{o(1)}`, and
`2^{O((log L)^2)}` in the special cases `tau(L) = O(log L)` (e.g. prime
powers, including prime `L` where it is polynomial).  This repairs
§0(1), §3.2, and the "subexponential `2^{O((log L)^2)}`" sentence.

### 3.3 Singleton letter — PASS

If `n_a = 1`, then for each `delta` exactly one `b` has
`Q_delta(a,b) = 1`, namely `b = S_{x+delta}` for the unique position `x`;
reading off `b_delta` recovers `S` up to rotation in `O(L)` scans (the
printed `O(L^2)` is a safe bound).  Checked for ternary words `L <= 6`.

### 3.4 Order-`r` variance — PASS; Bernstein coefficients — FAIL

Lemma 4.1 is correct: conditionally on the rotation the summands
`Z_x = prod_i M(c_i, Y_{x+t_i})` satisfy `|Z_x| <= alpha^r`, are
independent unless `x' - x = t_i - t_j` for some `i, j` (at most `r^2`
values), `|Cov| <= alpha^{2r}` by Cauchy–Schwarz, and
`E[T_r | rotation] = D_r/L` is rotation-independent, so
`Var(T_r) <= r^2 alpha^{2r} / L` unconditionally.  Exact enumeration of
rotation × noise outcomes confirms `E[T_r] = D_r/L` and the bound on 40
small cases (`L=3, r=3`; `L=4`, `r=3,4`).  This improves Note 1's
`18 alpha^6` by the factor `2` from `|Cov| <= alpha^{6}`.

The Bernstein consequence printed after it is wrong by a factor of about
two.  Standard Bernstein (§1) with `sigma^2 <= r^2 alpha^{2r}/L`,
`eps = 1/(2L)` and centred bound `M = tilde M alpha^r` gives the required
`n >= 4L (2 r^2 alpha^{2r} + tilde M alpha^r/3) (t + log2(2 N_tests))`
(the bracket is `2 sigma^2 L + 2 M eps L/3` with `eps L = 1/2`).  Note 2 prints
`4L (r^2 alpha^{2r} + alpha^r/6)`, i.e. it uses denominator
`sigma^2 + M eps/3` with `M = alpha^r` instead of
`2 sigma^2 + 2 M eps/3`: both terms lose a factor `2`.  Corrected
coefficients (verified in exact fractions):

* safe, from `|T_r| <= alpha^r` and `|E T_r| <= alpha^r` alone
  (`M = 2 alpha^r`): `r=3`: `101.591 L`, `r=4`: `197.608 L`;
* sharper, using the actual range of one product — each factor lies in
  `{-1/56, 59/56}`, so one product is at least `-alpha^{r-1}/56` (odd
  number of negative factors maximises magnitude with a single `-1/56`)
  and at most `alpha^r`, while `E T_r in [0,1]`; hence the centred bound
  `M = alpha^r` is valid for `r >= 2` (`alpha^r >= 1 + alpha^{r-1}/56`
  since `alpha^{r-1} (58/56) >= 1`): `r=3`: `100.032 L`, `r=4`: `195.965 L`.

Either correction is about twice the printed `50.016` / `97.982`.  The
qualitative conclusion (`O(L (t + log N_tests))` samples at fixed `r`)
is unaffected; every constant quoting the printed coefficients
(including Theorem 6.1) inherits the error and is repaired in §3.9.
Note 1's `r=3` coefficient `200.064` (§2.5) is the safe value for its
looser variance bound and is correct.

### 3.5 Full support implies triple separation — PASS with stated repairs

Theorem 4.2's conclusion is correct.  Repairs to the proof text:
(i) equality of all triple counts gives, after Fourier summation over the
two offsets, products of the form
`F_{c1}(a) F_{c2}(b) conj(F_{c0}(a+b))` (label order depending on the
summation convention); choosing the three letters independently with
nonzero components at frequencies `a`, `b`, `a+b` (possible since each
vector `F(k) != 0` under full support) yields
`eps_a eps_b conj(eps_{a+b}) = 1`, i.e. `eps_{a+b} = eps_a eps_b` for all
`a, b in Z_L`; (ii) then `eps_k = theta^k`, `theta = eps_1`,
`theta^L = eps_0 = 1`, so `theta = w^r` and `S'` is the rotation by `r`.
No finite check is needed beyond the analytic argument; the shipped
verifier's phase-graph connectivity check for full-support binary words
is a diagnostic, not the proof.

### 3.6 The `L=12` triple collision — PASS

`S = (0,0,0,1,0,0,1,1,1,0,1,1)`, `S' = (0,0,0,1,1,0,1,1,1,0,0,1)`:
identical pair data and identical triple counts for *every* ordered
offset pair and pattern (checked including non-distinct offsets, which
reduce to pair data; the distinct-offset statement is the estimator
statement), both primitive, not rotations.  Order-4 separation at
offsets `(0,1,2,4)`: pattern `0000` occurs `1` time in `S` and `0` in
`S'` (checked).  Hence the smallest separating order for this pair is
exactly `4` (orders 1, 2, 3 agree).  Non-integral phases at `k = 3, 9`
(order `d = 4`): coefficients non-integral in `Q(i)` and no power
`1..4` equals `1`, so not roots of unity in `Q(zeta_4) = Q(i)`.  Censuses
recomputed: binary — no distinct-rotation-class triple collision for
`L <= 11`, first at `L = 12`, and every binary triple collision with
`L <= 12` is separated by some order-4 moment; DNA — no pair-class
triple collision for `L <= 7` (all words grouped, not only primitive
ones).  Universal triple separation is thereby refuted; universal
order-4 separation remains open, as the note states.

### 3.7 Backtracking lister — PASS with stated repairs

As literally described (count only linear pairs `(S'_{x-delta}, S'_x)`,
prune on exceeding `Q_delta`, accept at `x = L` because "counts sum to
`L`"), the algorithm is incorrect at wrap-around pairs: linear lag-`delta`
counts sum to `L - delta`, not `L`, so leaf inequalities do not imply
cyclic equality.  Repair (checked against brute force for binary
`L <= 7`): when appending position `x`, also count the cyclic pairs
`(x, y)` at lag `(y-x) mod L` for `y < x`; i.e. count every cyclic ordered
pair exactly once, at its later linear endpoint.  Then partial counts are
subcounts of `Q`, pruning is valid, and at a leaf the per-lag totals
force equality.  Each node costs `O(L)` increments/undos, total
`O(V L)` for `V` nodes (plus `O(L)` Booth canonicalisation per found
word if one representative per rotation class is required).  The
Hamming-profile pruning remark is valid as an additional necessary
condition.  No polynomial bound on `V` is proved — that part of the note
is correct.

### 3.8 Integral-phase lister — FAIL as stated; prime-`L` remark

**§5.2 lister — FAIL.**  The enumeration over tuples `(alpha_d)` counts
candidates *relative to a fixed pair-class element* (equivalently a
Galois-equivariant lift `F(k) in Q(zeta_L)^4` with `F F^* = M_k` built
from pair data).  Pair data alone does not supply such a lift: choosing
per-frequency square roots of the diagonal of `M_k` gives a lift in an
extension field whose phase ratios to the true `F(k)` are unknown
algebraic units, not roots of unity, so enumerating roots of unity times
that lift does not enumerate the class.  Obtaining one class element is
exactly the coloured-turnpike search of §3.7, whose cost is unbounded
above.  Corrected statement: *given* one element of the pair class (or
such a lift), under the integral-phase hypothesis the remaining elements
are enumerated by the printed tuple search; the candidate count
`<= 2^{tau} L^{tau/2}` and per-candidate inverse-DFT/test cost
`O(L^2 phi(L)^2)` (subfield conversions `zeta_d = zeta_L^{L/d}` cost
`O(phi(L)^2)` per frequency, absorbed in the printed bound) give the
printed total `O(2^{tau} L^{2+tau/2} phi(L)^2)`, `O(L^5)` for prime `L`.
Two further repairs: enumerate `alpha_d in mu_d` for even `d` (not
`mu_{2d}`, which for even `d` is not contained in `Q(zeta_d)`), and note
`alpha_1` at `k=0` is fixed to `1`.  Without the supplied lift, no
polynomial lister for the integral subfamily is proved.

**§5.3 prime-`L` remark — PASS as labelled.**  At prime `L` a primitive
word has full support except `k=0` (only constant words vanish at
`gcd(k,L)=1`, by the `Phi_L` divisibility criterion: a degree-`<L`
polynomial divisible by `Phi_L = 1 + x + ... + x^{L-1}` with letter-vector
coefficients is constant).  The trace/polynomial-system route to a
lister is explicitly not carried out and no polynomial-time claim is
made; it must not be cited as a lister.  (Caveat for any future attempt:
the one-hot conditions are linear forms in the conjugates of `alpha`,
so the system is naturally in the `phi(L)` coordinates of `alpha`, and
exact root isolation in `Q(zeta_L)` is the missing implementation step.)

### 3.9 Theorem 6.1 (conditional decoder) — PASS with stated repairs

The conditional structure is correct given the imported pair theorem at
`h = L` (§1).  Repairs: (i) replace the test coefficient by the corrected
Bernstein coefficients of §3.4 — with `M = 2 alpha^r` safe,
`C(r) = 4 (2 r^2 alpha^{2r} + 2 alpha^r/3)` (`101.591` at `r=3`,
`197.608` at `r=4`), monotone in `r`, so the maximum over `r <= R` is at
`R`; (ii) split the error budget between pair and test steps
(`t+1` in both terms, as in §2.5): as printed each step is charged the
full `2^-t`; (iii) add candidate-evaluation cost `O(M N_tests L)` or
state that `T_A` includes evaluating the supplied tests on all
candidates; (iv) `N_tests = 0` convention as in §2.5.  Corrected sample
size for `N_tests >= 1`:
`n >= max{160 L (t+1+log2(2L)), C(R) L (t+1+log2(2 N_tests))}`.
The instantiations in the note (target sample form for polynomial
`N_tests`/`T_A`; `O(nL log L)` fallback cost for `N_tests = O(1)`,
`T_A = O(nL)`) are then correct.  Assumptions (i) listability in `T_A`
and (ii) separation by orders `<= R` remain hypotheses; §3.6 refutes (ii)
with `R = 3` in general, and §3.8 shows (i) is not supplied by the
integral lister.

## 4. Note 3 (`27db1f8`): pinning at `B^4 t / L`, general `h`

Setting: `pi = c/h`, `lambda = 14/15`, `K = lambda I + (1/60) 11^T`,
`M = K^{-1}` as in §1, `||M||_{inf->inf} = 62/56`, `g_a(x)` the clean
per-window frequency at start `x`, `f_a(Y)` the noisy one,
`gamma_ab(d)` the circular autocovariance of letter indicators.

### 4.1 Clean covariance identity and zero-sum — PASS

Lemma 2.1: expanding `E_x[g_a g_b]` gives
`(1/L^2) sum_{j,k} (pi_a pi_b + gamma_ab(k-j))`; exactly `L - |d|` pairs
have `k - j = d`; subtracting `pi_a pi_b` yields
`Cov_x(g_a, g_b) = (1/L^2) sum_{d=-(L-1)}^{L-1} (L-|d|) gamma_ab(d)`.
Checked exactly including cross terms `a != b` (binary words `h <= 8`,
all `L <= h`: 3076 `(word, L)` cases; the shipped verifier checks only
`a = b` — the identity itself is correct for all `a, b`).

Lemma 2.2: `sum_{d in Z_h} gamma_aa(d) = 0` since
`sum_d (1[S_{x+d}=a] - pi_a) = 0` for each `x`.  PASS.

Notation repair for later use: with the triangular sum
`T_ab = sum_d (L-|d|) gamma_ab(d)`, Lemma 2.1 reads
`Cov(g_a,g_b) = T_ab / L^2`.  The note defines `Gamma_ab` by
`Cov = Gamma_ab / L`, i.e. `Gamma_ab = T_ab / L`.  Writing
`V_S = max_a Cov(g_a,g_a)` and `Lambda(S) = V_S L` gives
`Gamma_aa = L * Cov(g_a,g_a) <= L V_S` (equality at maximising `a`).

### 4.2 Noisy covariance identity — PASS with stated repairs

The final identity
`Cov(f_a,f_b) = lambda^2 Cov(g_a,g_b) + (Sigma_K(a,b) - lambda^2 gamma_ab(0))/L`
is correct (checked by exact enumeration over starts × noise outcomes,
including cross terms: binary `h <= 6` and DNA `h <= 3`, `L <= 3`, 388
cases; the shipped verifier checks only diagonal binary cases, 232).

But the proof's `j = k` line is wrong: the unconditional covariance of a
single position is `Cov(1[Y_j=a], 1[Y_j=b]) = Sigma_K(a,b)` (since
`E[1_a 1_b] = delta_ab (K pi)_a` and the means multiply to
`(K pi)_a (K pi)_b`), not `Sigma_K - lambda^2 gamma_ab(0)` — the latter
is the average *conditional* noise covariance `E_x[Cov(f|x)]` contribution
per position.  Witness in the verifier: `S = (A,A,C)`, `a=b=A`:
`Cov = Sigma = 299/1296`, while `lambda^2 gamma(0) = 392/2025 != 0`.
Corrected summation: off-diagonal pairs (`j != k`, independent noise
given the start) contribute `lambda^2 (L^2 Cov(g) - L gamma(0))`; the `L`
diagonal pairs contribute `L Sigma_K`; dividing by `L^2` gives exactly
the printed formula.  So: identity PASS, proof line repaired as stated.

### 4.3 Letter route: Hoeffding threshold PASS; Bernstein refinement PASS with repairs

Corollary 2.4 (Hoeffding part): `f_bar` is an average of `n` iid vectors
in `[0,1]^4`; Hoeffding plus a union over four letters at
`u = sqrt((t+5) ln 2 / (2n))` fails with probability at most
`8 * 2^{-(t+5)} = 2^{-(t+2)} <= 2^-t`; applying `M` multiplies by
`62/56`.  At `n = C B^4 t / L` the bound is
`(62/56) sqrt(((t+5)/t) ln2 L/(2C))/B^2`, which is `< 1/(2B^2)` iff
`L < 0.588... C t/(t+5)` (the printed `0.59 C t/(t+5)`; hence
`L <= 3` at `C=16, t=3` and `L <= 9` for large `t`).  PASS (arithmetic
rechecked).

Bernstein refinement: per-read `Cov(f)_{aa} = lambda^2 Cov(g)_{aa} +
(Sigma_K(a,a) - lambda^2 gamma_aa(0))/L`, and the bracket divided by `L`
is in fact `<= 0.0475/L`, not merely `0.08/L`: with `q = lambda pi + 1/60`,
`q(1-q) - lambda^2 pi(1-pi)` has cancelling `pi^2` terms and equals the
linear function `59/3600 + (7/225) pi in [0.0164, 0.0475]` for
`pi in [0,1]`.  Bernstein therefore gives `|pi_hat - pi|_inf < 1/(2B^2)`
at `n = C B^4 t/L` whenever `Lambda(S) = V_S L` is at most a small
absolute constant times `C` (leading term of order
`sqrt(Lambda/C)/B^2` with an absolute constant from Bernstein;
bounded-variable term negligible uniformly for `B >= L >= 2`, `t >= 3`).  Repairs: the constant in `O(C)` is
existential and the `C` it produces depends on the assumed bound on
`Lambda(S)` (e.g. `sum_d |gamma_aa(d)| <= G` gives `V_S <= G/L`, hence
`Lambda <= G`): this is a subfamily statement, uniform only over truths
with bounded `Lambda`, not over all promised truths.  With those
qualifications: PASS.

### 4.4 Block words: window law PASS; variance PASS with notation repair

Lemma 3.1 (window law for `S = A^a C^{h-a}`, `a, h-a >= L`): counts
`(a-L+1)/h`, `(h-a-L+1)/h`, and `1/h` for each mixed boundary window;
total `h`.  PASS (94 exact cases).

Proposition 3.2 variance: for `a = h/2`, `L <= h/2`,
`gamma_AA(d) = 1/4 - |d|/h` for `|d| <= L-1`, and
`V_A := Cov(g_A,g_A) = (1/L^2) sum_d (L-|d|)(1/4 - |d|/h)
= 1/4 - (L^2-1)/(3Lh)`, using
`sum_{d=1}^{L-1} d(L-d) = L(L^2-1)/6`.  Hence `V_A >= 1/6` for `h >= 4L`
(subtracted term `<= (L^2)/(3L * 4L) = 1/12`).  Checked directly for
`h <= 60`.  **Notation repair:** the displayed
`Gamma_AA(S) = L^2 (1/4 - (L^2-1)/(3Lh))` is the triangular sum `T_AA`
of §4.1, whereas `Gamma` as defined in Lemma 2.1 satisfies
`Gamma_AA = L V_A`.  The quantity `V_A` in the packet statement is
correct; only the `Gamma` label is off by a factor `L`.  The block word
is a promised truth (primitive; its own-length spectrum counts determine
`a` from the all-`A` multiplicity `a-L+1` given exactly two colour
boundaries, each contributing one window of each mixed shape) — PASS as
a sketch, with the counting argument as just stated.

### 4.5 Letter-route loss — PASS with repairs; Cramer-Rao — FAIL

For the *linear* letter estimator `pi_hat = M f_bar` the loss is exact:
per read `M`'s `A`-row applied to `f` equals `(15/14) f_A - 1/56` (using
`sum_b f_b = 1`), so
`Var(pi_hat_A - pi_A) = (1/n) (15/14)^2 Cov(f)_{AA}` with
`Cov(f)_{AA} = lambda^2 V_A + O(1/L) >= lambda^2/6` on block words with
`h >= 4L`; at `n = B^4 t/L` the standard deviation is
`Theta(sqrt(L)/(B^2 sqrt t))`.  The printed ratios ("about
`0.9 sqrt(L/t)`" to `1/(2B^2)`) are the right order with constants
depending on whether one uses the standard deviation or the Hoeffding
bound of §4.3 (which gives `~1.3 sqrt(L/t)` at `C=1`); repairs: state
which quantity the ratio refers to, and note that a *high-probability*
failure statement needs an anti-concentration/CLT step in a regime where
`std/threshold -> infinity` (fixed `t`, `L -> infinity` along e.g.
`h = 10L`, `B = h`), not variance alone and not for every finite
parameter triple.

The Cramer-Rao paragraph — FAIL as stated.  Three defects:

1. **No unbiasedness/regularity/submodel.**  As printed ("for any
   estimator ... `Cov(pi_hat) >= (1/n) M Cov(f) M^T`") the bound is
   false for biased estimators (a constant estimator has covariance `0`)
   and the Cramér-Rao bound in any case involves the Fisher information
   of the *law of `f`* along a specified regular submodel, with a
   bias-gradient factor for biased estimators.  `Cov(f)` is not in
   general the inverse Fisher information for the mean parameter.
2. **Covariance alone does not determine the bound.**  Toy counterexample
   (exact, in the verifier): `X in {0,2,3}` with
   `p(theta) = (1 - 5theta/12, theta/4, theta/6)`, so `E_theta X = theta`.
   At `theta = 1/2`, `Var(X) = 1`, Fisher information `I = 20/19`, and
   the unbiased estimator `g(0)=0`, `g(2)=g(3)=12/5` (unbiased for all
   `theta` since `E_theta g = theta` identically) has
   `Var(g(X)) = 19/20 < 1 = Var(X)`.  So an unbiased function of the
   observation can strictly beat the sample-mean variance at a point;
   `(1/n) M Cov(f) M^T` is the variance of the *linear* estimator
   `M f_bar`, not a floor for arbitrary `f`-only estimators.  (This toy
   is a mean-model counterexample to the inference as invoked; no
   read-model estimator beating the linear variance is claimed here.)
3. **Quantifiers.**  The finite computation behind "exceeds `1/(4B^4)`
   from `L=4` onward at `t=3`" is only on the slice `a = h/2`, `h = 10L`,
   `B = h`, `n = B^4 t/L` (recomputed: ratio
   `sqrt([M Cov(f) M^T]_{AA}/n) * B^2` is `0.403, 0.482, 0.551, ...` for
   `L = 2,3,4,...`, first exceeding `1/2` at `L=4` on that slice).  Off
   that slice it fails: at `L=4`, `h = 8` (`=2L`), `a=4`, `B=8`, `t=3`
   the same ratio is `0.370 < 1/2`.

Corrected statement: `Cov(M f_bar) = (1/n) M Cov(f) M^T` exactly, and on
the slice above this linear-estimator variance exceeds `(1/(2B^2))^2`
from `L=4` (at `t=3`, `C=1`).  No lower bound against general
letter-only estimators is proved.  In particular the abstract's
"letter-frequency route loses `sqrt(L)`" survives only scoped to the
linear estimator `M f_bar` (and, asymptotically, to estimators whose
error is governed by that variance).

### 4.6 Theorem 3.3 (block pair-window pinning) — PASS with stated repairs

The estimator (count `(Y_0, Y_{L-1}) = (A,C)` and `(A,A)` over `n` reads;
invert `q_AC = gamma + c1 (L-1)/h` and
`q_AA = beta + (alpha-beta) a/h + (L-1)(2gamma-alpha-beta)/h` with
`alpha = (19/20)^2`, `beta = (1/60)^2`, `gamma = (19/20)(1/60)`,
`c1 = alpha+beta-2gamma = (14/15)^2 = 196/225`) is correct on the stated
promise (`S = A^a C^{h-a}`, `a, h-a >= L`): clean lag-`d` pair
probabilities `(a-d)/h`, `(h-a-d)/h`, `d/h`, `d/h` pushed through
`K x K` give the two displayed laws (925 exact cases, all `d < L`).
Hoeffding at `u = sqrt((t+2) ln2/(2n))` for the two indicators gives
simultaneous error `<= u` with probability `>= 1 - 2^-t`
(`2 * 2exp(-2nu^2) = 2^-t` at the chosen `u`).  Sequentially: if
`|h_raw - h| < 1/2` then the rounded `h_hat = h`, and only then does the
`a`-error bound `h u/(alpha-beta)` (which uses the *rounded* `h_hat` in
the printed formula) hold as written — this ordering should be made
explicit.

The printed proof verifies
`|h_hat - h| <= h u/(D-u) < 1/2` (`D = c1(L-1)/h`) and
`|a_hat - a| <= B u/(alpha-beta) < 1/2` only by a finite scan
(`2 <= L <= 2000`, `t in {3,4,8,20,40}`, four `B` values), which does not
cover all `L >= 2`, `B >= L`, `t >= 3`.  Repair — the bounds hold for all
parameters by monotonicity (rational checks in the verifier): at minimal
`n = 16 B^4 t/L`, `u <= U/B^2` with
`U^2 = (t+2) ln2 L/(32 t) <= (5/3)(7/10) L/32 = 7L/192` for `t >= 3`,
using `ln 2 < 7/10` (from `e^{7/10} > 1 + 7/10 + 49/200 + 343/6000 +
2401/240000 > 2`).  Worst case is `h = B`.

* `u < D/2`: ratio `<= U/(L c1 (L-1)) < 1/2` iff
  `4U^2 < c1^2 L^2 (L-1)^2`; since `(L-1)^2 >= 1` and `L >= 2` it suffices
  `7/48 < c1^2 L`, true (`c1^2 = (196/225)^2`).
* `h`-error `< 1/2` iff `U (2 + 1/B) < c1 (L-1)`; `B >= L` worst.
  `L=2`: squared LHS `<= (7*2/192)(5/2)^2 = 175/384 < (196/225)^2`.
  `L >= 3`: LHS`^2 <= (7L/192)(7/3)^2 = 343L/1728` and
  RHS`^2 >= c1^2 (2L/3)^2`; dividing by `L` reduces to
  `343/1728 < c1^2 (4/9) L` with `L >= 3`, i.e.
  `343/1728 < (196/225)^2 * 4/3` (rational, wide margin).
* `a`-error `< 1/2`: `B u/(alpha-beta) <= U/(L (alpha-beta))`,
  `alpha-beta = 203/225`; suffices `7/48 < (203/225)^2 L`, true for
  `L >= 2`.

The finite scan (worst `h` error `0.365`, `a` error `0.149`) is consistent
sanity evidence.  Further minor repairs: define an arbitrary fallback
output when `N_AC/n - gamma <= 0` (possible only off the good event; the
printed formula divides by it); the estimator touches only positions
`0, L-1` of each read (`O(n)` coordinate accesses, `<= O(nL)`) and uses
neither `h` nor `B`; it is specific to the two-block `A/C` promise (other
letter pairs/orders are the same circular word only for the `A,C` pair in
either order — a general pinning procedure would have to try all ordered
letter pairs, which is not claimed).  With these repairs Theorem 3.3 is
correct, including `C = 16`, and the consequence "block words are not an
impossibility witness for general estimators" survives.

### 4.7 Integer step and survivor set — forward PASS with repairs; converse FAIL

Let `e` bound `||pi_hat - pi||_inf`, `K = 2 e B^2`, `d0 = h / gcd(c)`
(`gcd` of the composition components), and
`z(h') = min{ ||c' h - c h'||_inf : c' in Z^4, sum c' = h' }`.

Domain repair (needed): candidate compositions lie in `N^4`, and
survivor statements need `h' <= B`.  The `Z^4`/`N^4` minima coincide:
a floor/ceil rounding of `h'c/h` (choose per coordinate floor or ceil,
adjusting the sum) is feasible in `N^4` with every coordinate within
`< 1` of the target (within `0` if all coordinates are integral), while
`sum floors <= h' <= sum ceils`; hence a `Z^4`-minimiser has distance
`< 1` in `c'`-units (for `h' > 0`) and therefore floor/ceil coordinates,
which are `>= 0`.  So `z` may be computed over either domain, and over
`Z^4` the identity `z(h') = z(h' mod h)` holds by the shift
`c' -> c' - q c` for `h' = qh + r`.  Finite check: equality of the two
minima, the zero criterion, and the gcd bound for `h <= 10`, `h' <= 20`
(19,920 cases).

Forward direction — PASS: an `e`-survivor (`dist(c'/h', pi_hat) <= e` for
some `c'`) has `dist(c'/h', pi) <= 2e`, so `z(h') <= 2e h h' <= K` for
`h, h' <= B`.  `z(h') = 0` iff `d0 | h'` (write `c = g * cbar` with
`gcd(cbar) = 1`; `h | h' c_a` for all `a` iff `d0 | h'`, by Gauss's lemma
applied to an integer combination of the `cbar_a` equalling `1`; the
converse uses `c' = (h'/d0) cbar`).  If `z(h') > 0` then
`gcd(h', h) <= z(h')`: with `r = h' mod h` and `s = gcd(r, h) = gcd(h', h)`,
every coordinate of a minimising `c'' h - c r` is a multiple of `s`
(coordinates of `rc/h` have denominator dividing `h/s`), and a positive
maximum is a positive multiple of `s`.  Example checked:
`h=100`, `c=(33,33,17,17)` (`d0=100`): best non-multiple is `h'=6` at
`z=2 = gcd(6,100)`.

Converse — FAIL as printed.  Proposition 4.1(1) claims a candidate with
`z(h') <= K` "is consistent whenever `h h' >= 2 B^2`".  Under the intended
domain `h, h' <= B` that condition is impossible (`h h' <= B^2` always),
and even dropping the domain bound the tolerance is off by a factor of
two: `z(h') <= K` gives `dist(c'/h', pi) <= 2e B^2/(h h')`, which is
`<= e` only under the same impossible condition, and distance to
`pi_hat` then costs another `e`.  Hence `{h' : z(h') <= K}` is a
*necessary* survivor condition, not an exact characterisation (the
abstract/commit-level phrase "exactly the multiples of `d` when `K < 1`"
needs the next sentence, not the converse).  Corrected sufficient
conditions: with actual error `delta = ||pi_hat - pi||_inf <= e`,
`z(h') <= (e - delta) h h'` implies `e`-consistency (uniformly in `delta`
only `z = 0`); `z(h') <= (2e - delta) h h'` implies `2e`-consistency.
The special case used downstream survives intact: if `K < 1` then every
`e`-survivor has `z = 0`, hence is a multiple of `d0` (forward direction),
and every multiple of `d0` up to `B` is an `e`-survivor because its
proportional composition equals `pi` exactly.  So "survivors are exactly
the multiples of `d0` when `K < 1`" is PASS; the general exact
characterisation is FAIL.

### 4.8 Constants perspective (`1/100` vs `1/(2B^2)`) — heuristic only

The note itself labels this an illustrative computation, not a lower
bound, and that disclaimer is correct and load-bearing: block words beat
letter counting (§4.6), so no impossibility at either threshold follows.
One arithmetic repair: the displayed
`sqrt(pi(1-pi))/(B^2 sqrt(Ct)) >= 1/(2 B^2 sqrt(Ct))` is not valid for an
arbitrary letter `a` (`pi_a(1-pi_a)` can be `0`, e.g. `pi = (1,0,0,0)`;
for four equal letters it is `3/16`, sqrt `< 1/2`).  It should be read
only as an order-of-magnitude heuristic for a letter with
`pi_a(1-pi_a) = Theta(1)` (and the deconvolution factor `15/14` is
absorbed in the `~`).  The imported adjacent one-`C` KL figure is a cited
source fact, not re-derived here.  Verdict: PASS with stated repairs,
heuristic only.

### 4.9 Survivor-route implications (§5) — PASS with stated repairs

With §§4.3–4.7 repaired, the section's conclusions stand in the following
scoped form: the integer-step input (exact proportionality of survivors)
is available at the target scale whenever `Lambda(S) = O(C)` via the
letter estimator (Bernstein refinement), and on block words via
Theorem 3.3 — two distinct sufficient routes, neither uniform.  The
letter (linear) route does not pin block words at the target for large
`L` relative to `t` (§4.5, asymptotic regime).  The conditional
separation step (Theorem B of the audited inputs) is untouched by this
audit.  The "blend the statistics adaptively" discussion is labelled
speculation about what a uniform estimator would have to do; no such
estimator is given, and alignment with the accepted
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
route (which pins defects at arbitrary lengths by moment queries, a
different mechanism) should be kept in view.  Uniform structural pinning
over all promised truths remains open, as stated.

## 5. Cross-note consequences

* Notes 1–2 at `h = L` plus Note 3 at general `h` do not compose into a
  milestone-2 decoder: Notes 1–2 assume `h = L` (Note 1's length-blind
  extension fails, §2.4); Note 3 pins only the block subfamily at general
  `h` and leaves uniform pinning open; pair-class listing and separation
  at `h = L` are conditional on inputs shown to be unavailable in general
  (§§3.6, 3.8).  No note claims otherwise in its limitations, and those
  limitation statements are accurate.
* The corrected constants do not change any qualitative sample-scale
  conclusion: all sample bounds remain `O(L (t + log L))` at fixed moment
  order in Notes 1–2, and `O(B^4 t/L)` in Note 3, with larger explicit
  constants (§§2.5, 3.4, 3.9, 4.6).
* Minor items for the record (non-load-bearing): Note 1 §6's
  parity-balanced paragraph is imprecisely worded (for odd spacing `s`
  at `L = 2d`, `d` odd, the order-2 frequency `F(d)` does vanish because
  even/odd class counts agree, but "halves exchanged by rotation by `d`"
  holds only up to a cyclic shift inside each half; nothing downstream
  uses it).  Note 2 §3.1's unshipped `L=22,24` scratch census values
  should not be quoted as evidence.  Note 3 §6's case counts describe
  narrower sub-ranges than the lemmas (diagonal/binary only for
  Lemmas 2.1/2.3 in the shipped verifier); the identities themselves are
  correct for all letters by the proofs as repaired.

## 6. Corrected statements (collected)

1. **(N1 §2.3)** Integral subfamily bound:
   `|pair class| <= prod_{d present} (d if d even else 2d)
   <= 2^{tau(L)} L^{tau(L)/2}`; no general bound (integrality refuted at
   `L=7`).
2. **(N1 §5.2 / N2 Thm. 6.1, corrected)** At `h=L`, conditional on a
   `T_A`-time lister (including candidate test evaluation) and separating
   tests of orders `r_j <= R` (`N_tests >= 1`):
   `n >= max{160 L (t+1+log2(2L)), C(R) L (t+1+log2(2 N_tests))}` with
   `C(r) = 4(2 r^2 alpha^{2r} + 2 alpha^r/3)`
   (`C(3) = 101.591`, `C(4) = 197.608`; sharper centred bound `alpha^r`
   gives `100.032` / `195.965`), error `<= 2^-t`, cost
   `O(nL log L + T_A + N_tests nL)`; Note 1's `r=3` constant `200.064`
   from its looser variance bound is also valid.
3. **(N2 §3.2 asymptotic)** Integral bound is `2^{O(tau(L) log L)}`
   (subexponential; polynomial for prime `L`, quasipolynomial for prime
   powers); `2^{O((log L)^2)}` in general is false.
4. **(N2 §5.2)** Integral lister: conditional on a supplied pair-class
   element/lift; enumeration over `mu_d` (`d` even) / `mu_{2d}` (`d` odd);
   printed cost then holds.  Unconditionally, listing is the
   backtracking search of §3.7 with no proved polynomial node bound.
5. **(N3 Lemma 2.3 proof)** Single-position covariance is `Sigma_K`;
   off-diagonal subtraction of `L gamma(0)` yields the printed formula.
   `Gamma_AA = L V_A`; the triangular sum is `L^2 V_A`.
6. **(N3 letter route)** `Cov(M f_bar) = (1/n) M Cov(f) M^T` exactly; no
   general letter-only Cramer-Rao floor is proved.  The `> 1/(4B^4)`
   variance statement holds on the slice `h=10L`, `B=h`, `t=3`, `C=1`
   from `L=4`, and fails e.g. at `L=4, h=8`.
7. **(N3 Thm. 3.3)** Block pinning at `n >= 16 B^4 t/L`, `t >= 3`, all
   `L >= 2`, `B >= L`, by the rational inequalities of §4.6 (finite scan
   demoted to sanity evidence), with a fallback for nonpositive
   denominator and sequential rounding made explicit.
8. **(N3 Prop. 4.1)** `z(h') <= 2eB^2` is necessary for survivors
   (`h' <= B`); `z = 0` iff `d0 | h'`; `gcd(h',h) <= z` when `z > 0`.
   Sufficient conditions are those of §4.7 in terms of the actual error.
   If `2eB^2 < 1`, survivors are exactly the multiples of `d0`.

## 7. Limitations of this audit

* Imported inputs were not re-proved: the exact pair-count theorem at
  `h = L` (constant 160, §1), the sharp-scale identification
  `N* = Theta(L (t + log L))` at `h = L`, the cyclotomic zero-set
  criterion beyond what §2.1 re-derives, and the adjacent-length KL
  figure quoted in Note 3 §4.2.  Each is labelled at its use site.
* Finite censuses beyond the verifier's ranges (binary pair-class maxima
  for `L = 17..20` in Note 2; scratch `L=22,24` values) were not re-run;
  they are non-load-bearing and are flagged as reported-only.
* The toy Cramer-Rao counterexample (§4.5) refutes the *inference* from
  covariance to a universal floor; it does not by itself exhibit a
  read-model estimator beating `M f_bar` on block words.  Whether some
  nonlinear letter-only estimator pins block words at the target is
  therefore open — Note 3's Theorem 3.3 already shows non-letter
  statistics do.
* Word-RAM accounting follows the accepted notes' convention (bounded
  words of `O(log(nL))` bits, exact NTT/CRT convolution for the pair
  step); no new runtime lower bound is claimed.

## 8. Verifier

`python3 docs/research/verify_506_session49_bdaudit.py` (standard library
only).  Recorded output 2026-12-11 (about 12 s):

```
[ok] M = K^-1 with M(a,a)=59/56, M(a,b)=-1/56; ||M||_inf = 62/56
[ok] DFT kernel: (1/L) sum_k zeta^{k(d-d')} = delta_{d,d'} (L<=12)
[ok] sum_delta Q_delta(a,b) zeta^(k delta) = conj(F_a(k)) F_b(k), all 4-letter words L<=5 (1360 words)
[ok] support Galois-invariant, contains 0 (ternary L<=6)
[ok] primitive <=> support generates Z_L (ternary L<=6)
[ok] Hamming profile H_d = L - sum_a Q_d(a,a) (ternary L<=6)
[ok] L=6 collision: same pair data, primitive, not rotations, Hamming (0,4,4,2,4,4)
[ok] L=6 collision: every eps_k integral (root of unity) and eps_{gk} = sigma_g(eps_k) exactly: eps_1 coeffs in Q(zeta_6): ('0', '1')
[ok] L=6 collision triple-separated at offsets (1,3) pattern 000: counts (0, 1)
[ok] A^3C^3 (L=6): support {0,1,3,5}; eps_1=t, eps_5=t^-1, eps_3=1 preserves every non-vanishing bispectrum product
[ok] A^3C^3 is pair-rigid (brute force, binary words L=6)
[ok] two-defect: Q_delta(C,C)=1 exactly at delta in {d,L-d} (L<=30, all d<L/2)
[ok] two-defect words have singleton pair class (brute force, binary L<=10)
[ok] phase-graph diagnostic: two-defect (L=6..12 even, odd spacing) connected; A^3C^3 has 2 components
[ok] phase-graph census (ternary primitive words), diagnostic only: {5: (0, 240), 6: (18, 696), 7: (0, 2184)}
[ok] binary pair-class census L=6..16 (classes, max size) matches Note 1 table: L=6: (8, 2); L=7: (16, 2); L=8: (23, 2); L=9: (42, 2); L=10: (66, 4); L=11: (124, 2); L=12: (185, 4); L=13: (372, 4); L=14: (596, 4); L=15: (1134, 4); L=16: (1847, 8)
[ok] L=7 pair: identical pair data, primitive, not rotations
[ok] L=7 eps_1 = (1+z-z^2+z^5)/2 in Q(zeta_7) (exact coefficients): eps_1=(Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(0, 1), Fraction(0, 1), Fraction(1, 2))
[ok] L=7 eps_1 non-integral and no power <=14 is 1 (not a root of unity): |eps_1|=1.000000000000 (numeric)
[ok] DNA integrality census: all pair classes integral for L<=6 (hence L=7 is the first non-integral length): bad=[]
[ok] non-integral binary pair classes exist for every L=8..14 (existence only): {8: True, 9: True, 10: True, 11: True, 12: True, 13: True, 14: True}
[ok] L=12 pair: identical pair data, primitive, not rotations
[ok] L=12 pair: identical triple counts (all offsets, and distinct offsets)
[ok] L=12 pair separated by order-4 moment at offsets (1,2,4), pattern 0000: counts (1, 0)
[ok] L=12 triple-collision pair has non-integral, non-root phases at k=3,9: k=[3, 9]
[ok] binary census: first triple collision at L=12; all triple collisions L<=12 separated at order 4: first=12, quad_bad=[]
[ok] DNA census: no pair-class triple collision for L<=7: bad lengths=[]
[ok] order-r moment: E[T_r]=D_r/L and Var<=r^2 alpha^(2r)/L exactly on 40 small cases (L=3 r=3; L=4 r=3,4)
[ok] Bernstein coefficients: Note-2 printed values are ~2x too small; Note-1 r=3 value is the safe standard-Bernstein value for its variance bound: r=3: printed=50.016, safe(M=2a^r)=101.591, sharp(M=a^r)=100.032; r=4: printed=97.982, safe(M=2a^r)=197.608, sharp(M=a^r)=195.965; Note-1 r=3 coefficient (C0=18a^6, M=2a^3): 200.064
[ok] prod_{d|L} d squared = L^{tau(L)} (so prod 2d = 2^tau L^{tau/2}), L<=500
[ok] primorial ratios log2(prod 2d)/(log2 L)^2 grow (finite illustration that 2^{O((log L)^2)} cannot hold in general): ratios=[3.0, 1.37, 1.15, 1.31, 1.69, 2.44, 3.73, 5.99]
[ok] repaired cyclic backtracking lister matches brute-force pair classes (binary L<=7)
[ok] literal linear-pair counting in Note 2 Sec.5.1 sums to L-d at lag d, not L (wrap pairs must be counted/checked)
[ok] singleton-letter reconstruction from pair counts (ternary L<=6)
[ok] Lemma 2.1 clean covariance identity incl. cross terms (binary h<=8, 3076 (word,L) cases) and Lemma 2.2 sum_d gamma=0
[ok] Lemma 2.3 noisy covariance formula incl. cross terms (388 cases, binary h<=6 and DNA h<=3, L<=3)
[ok] single-position covariance witness: Cov = Sigma_K (not Sigma_K - lambda^2 gamma(0)); final Lemma 2.3 formula survives after correct summation: Sigma=299/1296, lambda^2 gamma0=392/2025
[ok] Lemma 3.1 block window law (94 cases)
[ok] block pair laws q_AC, q_AA at offset d (925 exact cases)
[ok] V_A = 1/4 - (L^2-1)/(3Lh) for a=h/2 (h<=60); triangular sum = L^2 V_A while Lemma 2.1's Gamma_AA = L V_A (notation repair)
[ok] V_A >= 1/6 when h >= 4L (closed form at h=4L, L<=500; algebra in note)
[ok] linear-estimator quantity sqrt([M Cov(f) M^T]_AA/n)*B^2 on the h=10L, B=h, t=3 slice: exceeds 1/2 first at L=4 and increases (L<=20): ratios[:6]=[0.403, 0.482, 0.551, 0.613, 0.669, 0.721]
[ok] same quantity at L=4, h=2L is below 1/2 (unqualified 'from L=4' fails): ratio=0.370
[ok] toy affine mean-model: unbiased g(X) has Var=19/20 < Var(X)=1 at theta=1/2, so covariance alone is not a Cramer-Rao floor: Var(X)=1, Var(g)=19/20, I=20/19
[ok] block-estimator analytic inequalities (rational): h-slice L=2, L>=3 chain, a-error, and u<D/2 all hold for every L>=2, B>=L, t>=3
[ok] block-estimator finite sanity scan (shipped ranges): worst errors < 1/2: worst_h=0.365, worst_a=0.149
[ok] integer step (h<=10, h'<=20, 19920 cases): z_Z = z_N, z=0 iff d|h', gcd(h',h)<=z when z>0, z(h')=z(h' mod h) over Z^4
[ok] example h=100, c=(33,33,17,17): best non-multiple has z=2: best=(6, 2), d=100
[ok] converse condition h*h' >= 2B^2 never holds when h,h'<=B (finite scan)

OK: all independent session-49 audit checks passed
```

## 9. Ledger

- **Question.** Are the session-49 pair-spectrum, pair-class decoder, and
  pinning claims (Notes 1–3 above) correct as stated at exactly 5% noise
  under the #506 milestone-2 scope lock, with what constants, and what
  corrected statements survive?
- **Result.** Mostly correct after repairs.  PASS: pair=Fourier
  characterisation and Galois phases, support/Hamming, two-defect
  rigidity, `L=6` collision, `A^3C^3` bispectrum insufficiency, `L=7`
  non-integral phases (first at `L=7`), `L=12` triple collision separated
  at order 4, order-`r` variance bound, clean/noisy covariance identities,
  block variance, block pair-window pinning.  PASS with repairs:
  full-support bispectrum/triple determination proofs, conditional
  decoders (pair-step term, error split, candidate-evaluation cost,
  corrected Bernstein coefficients `101.591`/`197.608` safe), integral
  class bound (asymptotic corrected), backtracking lister (wrap pairs),
  Lemma 2.3 proof line, `Gamma` notation, letter-route asymptotics,
  survivor forward/zero/gcd statements.  FAIL: Note 1 odd-`d` root count
  `prod d` and its length-blind extension; Note 2 Bernstein coefficients
  `50.016`/`97.982` as printed; Note 2 integral-phase lister without a
  supplied base lift; Note 3 Cramer-Rao floor for arbitrary letter-only
  estimators; Note 3 survivor converse/exact characterisation.
  Corrected statements are collected in §6.
- **Epistemic class.** Independent audit: hand re-derivations (proofs),
  exact finite computations (witnesses/censuses, ranges in §8), one toy
  exact counterexample to a generic inference (§4.5), and labelled imports
  (§1, §7).  No new general decoder, bound, separation theorem, pinning
  theorem, or lower bound is claimed.
- **Assumptions.** Exactly `epsilon = 1/20`; Notes 1–2 at `h = L`,
  Note 3 at `L <= h <= B` on the block promise where stated; imported
  pair-count theorem at `h = L` with constant 160.
- **Evidence.** `verify_506_session49_bdaudit.py` output in §8 (exact
  arithmetic; ranges as printed there), plus the analytic repairs in
  §§2–4 (Bernstein algebra, block-estimator monotonicity, floor/ceil
  identification of the two `z` minima, toy Fisher computation).
- **Failed approaches.** Trusting the shipped verifiers' printed ranges
  (several are narrower than the lemmas: diagonal-only covariance checks,
  `h=10L` CR slice, finite estimator scan, `Q(zeta_L)`-basis denominators);
  Note 1's Galois root-count bound (odd `d`); Note 2's Bernstein
  denominator (factor two) and base-lift-free lister; Note 3's
  covariance-as-Fisher inference and survivor converse (`h h' >= 2B^2`
  impossible for `h,h' <= B`).
- **Recommended next packet.** (i) Decide pair-class size in general:
  polynomial bound or explicit super-polynomial family; in parallel,
  supply the missing base-lift step (exact prime-`L` univariate lister
  with root isolation in `Q(zeta_L)`, or a proved node bound for the
  repaired backtracking search on a rich subfamily).  (ii) Decide
  whether order 4 always separates pair classes (search for a surviving
  pair at `L = 14..20`) or find the first order-5-surviving pair.
  (iii) Uniform structural pinning at `B^4 t/L` beyond block words
  (blend letter and long-range pair statistics adaptively, or a promised
  family defeating every `O(nL)`-time estimator — distinct from the
  letter-only obstruction refuted here).  Integration of Notes 1–3 into
  any combined branch should use §6's corrected statements verbatim
  rather than the printed ones.
- **Branch and commit.** `research/506-s49-bdaudit-20261211`; verifier
  commit `731688c`, this note in the following commit (see branch
  history for the final hash).
