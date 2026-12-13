# Independent audit of the tail note: strip lap selection, the general single-cycle pair arm, and the `not (D)`, `D > n/4` range (leaf O1) (#506, milestone 2)

Status: **independent audit; PASS with repairs RA1-RA6, applied on this
branch to [x7-tail-506.md](x7-tail-506.md); no Lean; no manuscript
change.** Session 50, 2026-12-13, branch
`research/506-s50-x7tailaudit-20261213`, based on
`origin/research/506-s50-x7tail-20261213` at `20401c74` (base
`origin/optimal-noisy` at `a8be0a8b`, merge 148) with
`origin/optimal-noisy` merged first. Audited object:
[x7-tail-506.md](x7-tail-506.md) with
[verify_506_x7_tail.py](verify_506_x7_tail.py), against leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md),
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[x7-residual-506.md](x7-residual-506.md) and its audit
[x7-residual-audit-506.md](x7-residual-audit-506.md),
[x7-q3-506.md](x7-q3-506.md) and its audit
[x7-q3-audit-506.md](x7-q3-audit-506.md), and the imported monotone-lap
certificate. Exactly `epsilon = 1/20`; milestone 2 is **not** claimed and
O1 stays **OPEN** (Sec. 12).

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
[`verify_506_x7_tail_audit.py`](verify_506_x7_tail_audit.py) (80 checks).
It recomputes every constant from its definition (`C'`, `C_Q(2)`,
`C_eff` at `Q=2`, the exact `Qmax=1021` boundary, the strip bracket,
the `14336` threshold and its `L <= 87381` cutoff), re-derives the
abstract window multiset of `S = B^m W` from the word structure and
validates it against brute-force construction on scaled instances,
checks the Lemma 7.1 ring hypotheses structurally on the abstract data
of every instance, recomputes all the explicit instance numerals, checks
the part-(b) instance and nonemptiness constants, checks Lemma 3.1 by
exact enumeration of the pattern statistic on a small truth, checks the
nearest-mean separation exhaustively on small chains, and checks the
T-family ring structure at scaled lengths. The note's own verifier was
also rerun in full and passes (all blocks `[A]`-`[F]`).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `(P-sound)` of the strip arm for every truth, including truths outside the home class and truths on which the new guards fire | **PASS** (Sec. 2) |
| 2 | `(P-sound)` of the general single-cycle arm for every truth | **PASS** (Sec. 3) |
| 3 | Tolerance-based lap selection cannot pick a wrong lap; exact error-versus-tolerance bound; uniform in `B >= L`, `0 < delta <= 1/8`; estimator blind to `h`, `B` | **PASS** (Secs. 1, 4) |
| 4 | Constants `52500 C_eff`, `14336 L/C'`, the `Delta > 127L/128` guard, recomputed from definitions | **PASS** (Sec. 5) |
| 5 | Worst-case `O(nL)` time including undersampled inputs | **PASS** modulo the audited source accounting (Sec. 6) |
| 6 | Tag 0, no new selector call, `Q <= 1021`, `C = 2^4149` unchanged in the current composition | **PASS** (Sec. 7) |
| 7 | Explicit instances `L=400` (`p=398` strip; `p=799` T-family; `p=2000` random) recomputed | **PASS with repair** RA1 (Sec. 8) |
| 8 | Part (b) characterisation and nonemptiness proof | **PASS with repair** RA3 (Sec. 9) |
| 9 | Every statement no broader than proved | **PASS with repairs** RA2, RA4, RA5, RA6 (Sec. 10) |
| 10 | The "remaining" list is exactly the complement | **PASS with repair** RA5: the guard-based list is exact; the pure-terms summary needed the repair (Sec. 10) |
| 11 | Gap-map status changes | O1 stays **OPEN**; the two arms are recorded as audited progress (Sec. 12) |

Overall: **PASS with repairs** RA1-RA6 below, all applied to
[x7-tail-506.md](x7-tail-506.md) on this branch. No FAIL. The
mathematics of Theorems 2.3, 2.4, 3.3, 3.4 and 5.1 is correct modulo the
audited imports at their stated scopes (Sec. 11) once the repairs are
applied; every finite numeral I recomputed agrees except RA1 and RA2,
which are pure numeral slips that enter no decision.

### Repairs (all applied)

* **RA1 (Sec. 2.4 numeral).** The note printed
  `397 = 127*400//128`. Exactly `127*400//128 = 396` (`128*396 = 50688 <=
  50800 < 50816 = 128*397`); `397` is the ceiling. Repaired to
  `396 = 127*400//128`, with the real guard `396.875` noted. No decision
  uses the numeral: the note's verifier already checked `396 < p`, and
  the strip condition is the real inequality `128*398 > 127*400`.
* **RA2 (Sec. 3.5 remark (i) cutoff).** The threshold `14336 L/C'` is
  `<1` exactly for `L <= 87381` (`14336*87381 = 1252694016 < C' =
  1252698796 < 1252708352 = 14336*87382`), not `L <= 87386`. Repaired;
  the remark is not load-bearing.
* **RA3 (Theorem 5.1 exactness).** The interval
  `K <= h < (4DL/(C_eff u))^{1/4}` is the range not excluded by
  `h>=K`, `B>=h`, `n>=N_7`, `n<4D` only up to the integrality of `n`:
  the exact condition is `ceil(C_eff h^4 u/L) < 4D`, i.e.
  `C_eff h^4 u/L <= 4D-1`. A strict `h^4 < 4DL/(C_eff u)` does not imply
  it when `C_eff h^4 u/L` lies in `(4D-1, 4D)` (e.g. `4D - 1/2` has
  ceiling `4D`). Repaired. The nonemptiness proof is unaffected (it has
  an enormous margin: `K^4 < 4DL/(3C')`).
* **RA4 (Lemma 2.1 scope).** The strip arm invokes Lemma 2.1 of
  [x7-residual-506.md](x7-residual-506.md) at `L0 <= L-1`, while its
  printed hypothesis is `L0 <= min(127L/128, L-1)`. The proof there uses
  only `p <= L-1` (primitivity needs `p < h`, and `p <= L-1 < L <= h`),
  so the argument covers the stated use, but the import is, literally,
  outside the printed scope. Repaired with an explicit scope sentence.
* **RA5 (Sec. 6 pure-terms list).** The guard-based list of the
  uncovered set is exact. The pure summary said "single-heavy-cycle
  truths with `p>=L`": the exact remaining single-cycle case is `J=1`,
  i.e. one *varying* cycle (a truth may have several heavy cycles and
  only one varying), and the pure threshold is sufficient, not
  necessary for the runtime guard. Repaired. No other pure category is
  missing: `J=1` with `L0 <= L-1` is always covered (`L0 <= 127L/128`
  by span-`p`, else `Delta >= L0 > 127L/128` by strip).
* **RA6 (Sec. 3.6 primitivity).** The shorthand "a count-one window
  exists, so no nontrivial period can fix all windows" was replaced by
  the actual argument: a nontrivial period `r` gives
  `S = T^{h/gcd(r,h)}` with `h/gcd(r,h) >= 2`, so every window
  multiplicity is divisible by `h/gcd(r,h) >= 2`, contradicting the
  count-one junction window.

Cosmetic, not repaired: Sec. 3.5 remark (ii) calls the Lemma 3.1
variance bound "cruder" than the strip's; the two bounds are
incomparable (`4 alpha^4/q + 1` is smaller than `16/q + d^2/q^2` for
`d=1`, larger for large `d`), and the per-group failure is `<= 1/64` in
both cases, so nothing depends on the comparison.

## 1. Quantifiers, uniformity, blindness

PASS. Theorems 2.3/3.3 are (P-sound) statements for every fixed `Q`,
every `L >= 2`, every `B >= L`, every truth `S in C_506` with
`|S| <= B`, every integer `u >= 3` and every `n >= C_{0,7}^{eff} N*`;
Theorems 2.4/3.4 are (P-complete) statements on the home class
(`L >= 400`, `R3`, `D <= n/4`, `n >= N_7`). In composition the selector
supplies `u = ti + 4 >= 7` for `0 < delta <= 1/8`, so uniformity in
`B >= L` and `delta` is inherited. The estimator is deterministic given
the reads and sees only `n, L, delta` and the reads: `U` is computed from
`n, L` and the fixed constants, and every new guard (`Delta`, `d`,
`L0`, `H`, `N_P`, `e_P`, `Var_P`, `m`) is a function of the training
reads. `h` and `B` are used in the proofs only (`U >= B >= h` at the
soundness scale is derived exactly as in the residual note: for `B > L`
from `nL >= C_{0,7}^{eff} c_B B^4 u = C_eff B^4 u`, for `B = L` from the
audited `U >= L` guard). (P-sound) is for every truth: no arm, no `(D)`,
no `R3`, no single-cycle property of the truth is assumed (Theorem 3.3's
proof says so explicitly and it is correct).

## 2. `(P-sound)` of the strip arm for every truth

PASS. I re-derived the argument from the definitions:

* Off the training event `E` (failure `<= 2^{-u-7}`, imported Bernstein)
  anything may happen and is charged there.
* On `E`, if any of guards (i)-(iv) fails the arm abstains (probability
  zero of emission). If they pass: `L0 <= L-1`, `Delta > 127L/128`,
  `p = L0`, and Lemma 2.1 (RA4) gives a mismatch pattern with
  `d_H = d >= 1` constant over eligible `H`, and mean `E[Z] = d/h`.
* The candidate means `d/H` are strictly monotone in `H` (`d > 0`), and
  consecutive eligible means differ by `d(H_2-H_1)/(H_1H_2) >=
  d Delta/U^2`, since `H_2-H_1 >= Delta` and `H_1H_2 <= U^2` (both
  eligible lengths are `<= U`). Hence every other candidate mean is at
  distance `>= d Delta/U^2` from the true mean, twice the tolerance
  `d Delta/(2U^2)`. If `|zbar - d/h| < d Delta/(2U^2)` then `h` is the
  unique nearest candidate.
* Chebyshev at that tolerance:
  `Pr[wrong] <= (16/q + d^2/q^2) 4U^4/(m d^2 Delta^2)
  <= 17*4*(128/127)^2 U^4/(m L^2) = (1114112/16129) U^4/(m L^2)`,
  using `q >= 1` and `1/Delta^2 < (128/(127L))^2`. With guard (iv),
  `m >= 2^14 max(K_Q,K') U^4/L >= 2^28 U^4/L`, this is
  `< 70/(2^28 L) < 1/64` (for `L >= 2`; exact fractions in verifier
  [A]).
* Majority over `g = u+4` groups fails with probability
  `<= 2^{-2g} <= 2^{-u-4}` (Chernoff; per-group `1/64`), total
  `2^{-u-7} + 2^{-u-4} = 2^-u(1/128+1/16) < 2^-u`.

What the arm outputs when the guard fires on a truth it was not built
for: the same bound applies, because the argument uses no property of
`P(S)`, `(D)` or `R3`; it uses only that `h` is eligible on `E` and that
the pattern has constant `d` with mean `d/h`. If the majority does not
exist the arm abstains. So no wrong lap is emitted with probability
`> 2^{-u}` for any truth.

## 3. `(P-sound)` of the general single-cycle arm for every truth

PASS. Re-derived:

* On `E` with (G1)-(G3) passing: (G1) says the training difference is a
  single cycle `C` of length `p` and all eligible `H` are `H_- + kp`.
  Monotonicity (imported) gives `c_H - c_{H-} = k 1_C` for every
  eligible `H`; each lap adds `p` to the total length, so `k =
  (H-H_-)/p`. Hence `d_H(P) = d_{H-}(P) + k e_P` and adjacent means
  differ exactly by `N_P/(H(H+p))` with
  `N_P = |p d_{H-} - e_P H_-|`; `N_P > 0` (G2) makes the mean sequence
  strictly monotone.
* `N_P/(H(H+p)) >= N_P/U^2` because both `H` and `H+p` are eligible,
  hence `<= U`. So a group is wrong only if
  `|zbar - d_h/h| >= N_P/(2U^2)`.
* Chebyshev with Lemma 3.1: per group
  `Var_P 4U^4/(mN_P^2) <= 1/64` by (G3); majority `2^{-u-4}`; total
  `< 2^-u`.

The proof uses no property of the truth: (G1) is a training-data guard,
and if it holds on `E` the flow relation holds by the imported
monotonicity. Lemma 3.1 is correct:
`|Cov(X_j,X_{j'})| <= alpha^{2r}` for overlapping summands by
Cauchy-Schwarz (`Var X_j <= E X_j^2 <= alpha^{2r}`), at most `r^2`
overlapping `j'` per `j`, non-overlapping summands conditionally
independent; the conditional mean is an average of indicators, so its
variance is `<= 1`. I checked the mean identity and the variance bound
by exact enumeration on `S = A A C G` for a letter and two pair
patterns (verifier [G]); both hold with room.

## 4. The tolerance versus the error

PASS. The exact requirement used is: other candidate means are at
distance `>= 2 * tolerance` from the true mean, so a group mean within
the tolerance selects `h` uniquely. I checked the separation
exhaustively for every eligible chain containing `h` with `U < 20` and
`d < 8` (verifier [H]); the general proof is the monotonicity plus
`H(H+p) <= U^2` (resp. `H_1H_2 <= U^2`) argument above. No step uses
`B`, `h` or `delta` except through `U`, which is a function of `n, L`
and constants.

## 5. Constants, recomputed from definitions

PASS.

* `C' = 1252698796` is the least `C` with `12C - 56*2^14*2^14 >= 7`
  (slack 16 at `C'`, 4 at `C'-1`).
* `C_Q(2) = 626502316` from `K_Q = 8Q^2 16^Q + 2`, so `C_eff = C'` at
  `Q=2`.
* `14336 = 224*64 = 6*7168/3`: per-group `<= 1/64` needs
  `N_P^2 >= 224*64 L/C'`; from `(G3)`, `m N_P^2 >= 256 U^4 Var_P` and
  `m >= 3C_eff U^4/(28L)`, so `N_P^2 >= 7168 Var_P L/(3C_eff)`, and
  `Var_P <= 6` gives `14336 L/C_eff <= 14336 L/C'`. Both directions are
  exact (equality at `Var_P = 6`).
* The guard: `Delta > 127L/128` is exactly what makes
  `4*17/Delta^2 < 70/L^2` (strict), and `1114112/16129 < 70`. At the
  guard `m >= 2^28 U^4/L` the per-group failure is `< 70/(2^28 L) <
  1/64`.
* `52500 C_eff = C_{0,7}^{eff}` because `C_{0,7}^{eff} c_B = C_eff` with
  `c_B = 1/52500`; the new arms need no larger ceiling constant, since
  both have per-group failure `< 1/64` under the branch's own guards.

## 6. Worst-case work

PASS modulo the audited source accounting. The new methods run inside
the fine stage after the imported training guard, so `U <= sqrt(n)`
(from `n1 >= 16384 U^2 V^L a`, `n1 <= n`) and `s <= U`. Then: Euler
spelling `O(UL)` (imported), mismatch scan `O(U)`, statistic `O(L)` per
certification read, general search `O(sL)`, selection `O(gU)`. On the
passing path `gU = (u+4)U`; the fine assembly's guard `n1 >= 16384 U^2
V^L a` with `a >= u` gives `u U <= n/(49152 U V^L) <= O(n)`, so
`gU = O(n)`, and all terms are `O(nL)`. Off the passing path the
imported saturated guards abstain within the imported `O(nL)`
accounting. Exact rationals have denominators dividing fixed powers of
`56` (degree `<= 2`) times powers of group sizes, within the benchmark
word width. The counters are `O(log U)`-bit integers.

## 7. Scheduling in the current composition

PASS. The new methods are appended inside the tag-0 branch
`out_7^{(Q)}`; the selector `X3'` has `k = 5` branches at `L >= 400`
(audited in [x9-word-soundness-506.md](x9-word-soundness-506.md) Sec. 6),
and adding methods inside a branch changes no call count, no tag and no
`k`. The branch constants are `C_eff = max(C_Q(Q), C')`,
`c_eff = 105000 C_eff`; `C_comp(Q) = max(2^4148, 125 c_eff)` and
`125 c_eff <= 2^4148` for `Q <= 1021`. I recomputed the boundary from
the definitions (`K_Q = 8Q^2 16^Q + 2`,
`C_Q(Q) = ceil((56*2^14 K_Q + 7)/12)`, `c_7 = 105000 C_Q`):
`125 c_7(1021) <= 2^4148 < 125 c_7(1022)` (verifier [A]); at `Q=2`
also `125*105000*C' < 2^4148`. Hence the final `C = 2^4149` is
unchanged. I found no new call: the arms reuse the training block, the
fresh certification groups and the tag-0 emission.

## 8. Explicit instances, recomputed

PASS with RA1. My own code (abstract window multiset derived from the
word structure, validated against brute force on scaled instances)
reproduces:

* `K(400) = 16356417`, `H1(400)` the exact fourth-root ceiling,
  `K4 = max(64K, ceil((D K L)^{1/4}))`.
* Strip `p=398` (`B=A^397 C`, `W=G^399`): ring hypotheses (J=1, 798
  light edges), `(D)`, `R3`, arms `(B),(C_Q),(E)` fail, the junction
  window mismatch at distance 398 exists, `(G,A)` has `d = 397` and no
  cycle window matches it, `p=398 > 127L/128 = 396.875`; `127*400//128 =
  396` (RA1).
* T-family `p=799` (`B=A^398 C A^399 G`, `W=T^399`): ring, `(D)`, `R3`,
  arms fail, `e_T=0`, `d_T=399`, `N_T=318801`, threshold satisfied. I
  also checked the ring hypotheses of the same family at every
  `L in 6..39, 100, 200` (verifier [I]), which supports the note's
  all-`L` sentence (the note itself proves only the `L=400` member
  exactly; see Sec. 10).
* Random `L=400`, `p=2000` (`B` seed 1234567, `W` seed 7654321): ring,
  `(D)`, `R3`, arms fail, pair completeness at every `t=1..399`, every
  letter present, best letter numerator `46400`, threshold satisfied.
  The `L=30` mechanism instance has the ring structure and pair
  completeness.
* Part (b) instance `p=201`, `m_K=81374`, `h=16356573`: ring, `R3`,
  `not (D)`, and at `n0 = ceil(C' h^4 3/400)` both `D > n0/4` and
  `D > n0`.

## 9. Part (b): characterisation and nonemptiness

PASS with RA3. `not (D) <=> h^4 < L 4^L` on `R3` is exact (the second
clause is `R3`'s lower bound). From `n >= N_7(B,L,u)`, `B >= h` and
`n < 4D` one gets `h^4 < 4DL/(C_eff u)`; conversely any `h` above
`(4DL/(C_eff u))^{1/4}` is excluded (RA3 covers the ceiling at the
boundary).

Nonemptiness at `u=3`, `C_eff=C'`: `K <= 2L V^{L/2}` gives
`K^4 <= 16L^4 V^{2L}`, and `K^4 < 4DL/(3C')` follows from
`12C'L^3 < (4/V^2)^L`. The chain
`4/V^2 > 359/100`, `(359/100)(L/(L+1))^3 > 3` at `L=400` (increasing
thereafter), `(359/100)^400 > 12C'400^3` is exact and gives the claim by
induction; I recomputed the three inequalities exactly (verifier [F]),
including `K^4 < 4DL/(3C')` at `L=400`.

## 10. No statement broader than proved; the remaining list

PASS with repairs RA2, RA4, RA5, RA6. What I checked, item by item:

* Every theorem's quantifiers are at least as strong as its proof
  (Sec. 1). No theorem is stated for `L < 400` on the home class.
* The "single-period strip" Corollary 2.5 is correct: if the chain is
  nontrivial, each varying cycle length is in `P(S) = {p}`, so
  `L0 = p <= L-1` and every eligible gap is a multiple of `p`, hence
  `Delta >= p > 127L/128`.
* The all-`L` T-family sentence: the parametrization is asserted in one
  sentence (by marker positions, as in x7-q3 Sec. 7.6) and only the
  `L=400` member is checked exactly. It is plausible and I confirmed
  the ring structure at 35 scaled lengths, but the note's own evidence
  for the all-`L` statement is the asserted parametrization, not a
  written proof; I left it as stated (not a repair) because the
  parametrized argument is standard and the scaled checks support it.
* The pure-terms remaining list (RA5) and the threshold cutoff (RA2)
  were the only over-broad/incorrect statements I found.
* The guard-based remaining list of Sec. 6 is exact as a complement on
  `E` at `n>=N_7`, `D<=n/4`: I checked it against the firing guards of
  Secs. 2.1 and 3.3, and against the fact that `J=1` with `L0 <= L-1`
  is always covered.

## 11. Imports and epistemic labels

PASS with RA4. The note cites the residual note's Lemmas 2.1-2.2, the
monotone chain, the fixed-`Q` assembly, the span-`p` arm, the selector
and the ring lemma, each at the scope audited in the residual audit and
the x7-q3 audit. The only literal scope mismatch is RA4 (Lemma 2.1 at
`L0 <= L-1`), repaired. The note's own labels ("PROVED here",
"verified finite", "open", "refuted for the named method") are used
consistently; no lower bound is claimed; the obstructions are explicitly
for the named methods.

## 12. Gap-map consequences

Leaf O1 stays **OPEN**: `X7'` on all of `R3` is not proved. What changes
inside `{L>=400} cap R3` at `n>=N_7`, `D<=n/4`, on `E`: the extended
branch now also decodes

* every truth with one varying cycle and `L0 <= L-1` (span-`p` if
  `L0 <= 127L/128`, strip if `Delta > 127L/128`; since `Delta` is a
  multiple of `p`, one of the two always applies) -- in particular every
  `P(S) = {p}` with `p < L`, including the `L=400, p=398` strip
  instance;
* every truth whose varying difference is a single cycle and for which
  some degree-`<=2` letter/pair pattern passes the runtime guard `(G3)`
  -- in particular the `L=400, p=799` T-family and the random
  `L=400, p=2000` instance above the pure threshold. (The note states
  `(P-complete)` for unique-heavy-cycle truths, Theorem 3.4; the same
  nearest-mean proof covers any truth with `J=1`, since uniqueness is
  used only to conclude `(G1)` -- an observation of this audit, not a
  claim of the note.)

What remains: `J>=2` with `lcm >= L`; `J>=2` with `L0<=L-1` and
`Delta<=127L/128`; `J=1` with `p>=L` and all degree-`<=2` numerators below
threshold; `D > n/4` at the given `n`; and `L < 400` for this branch.
The map's O1 paragraph is updated on this branch with entries E35/E36
and a dated progress note, keeping the previous text. No other leaf
changes status.

## Verifier

`python3 docs/research/verify_506_x7_tail_audit.py` (80 checks; all
pass) checks: `[A]` the constants from definitions (`C'`, `C_Q(2)`,
`C_eff`, `Qmax=1021`, the strip bracket and per-group bound, the
majority bound, the `14336` threshold and its `L<=87381` cutoff, the
integrality caveat of RA3); `[B]` the abstract window-multiset formula
against brute force on scaled instances; the ring-hypothesis engine
(heavy cycles, light path, counts) on every instance; `[C]-[F]` the
`L=400` strip, T-family, random and part-(b) instances, including
`(D)`, `R3`, arm failures, `d=397`, `N_T=318801`, pair completeness,
`N=46400`, `m_K=81374`, `h=16356573`, `D>n0`; `[G]` Lemma 3.1 by exact
enumeration; `[H]` exhaustive nearest-mean separation on small chains;
`[I]` the T-family ring at scaled lengths.

## Ledger

**Question.** Independently audit the unmerged tail packet (leaf O1):
`(P-sound)` of the strip and general single-cycle arms for every truth,
the tolerance-based lap selection, the constants `52500 C_eff` and
`14336 L/C'` and the `Delta>127L/128` guard, `O(nL)` including
undersampled inputs, tag-0/no-new-call scheduling at `Q<=1021` with
`C=2^4149`, every explicit instance, the part-(b) characterisation and
nonemptiness, and whether every statement is no broader than proved and
the remaining list exactly the complement.

**Result.** PASS with repairs RA1-RA6 (all applied). Both new arms are
`(P-sound)` at `52500 C_eff` for every truth (the strip arm by nearest
eligible mean at tolerance `d Delta/(2U^2)` with `Delta>127L/128`; the
general arm by the exact numerator `N_P` and the `(G3)` guard). The
strip arm is `(P-complete)` for `L0<=L-1` with large eligible gap, in
particular every `P(S)={p}`, `127L/128<p<L`; the general arm is
`(P-complete)` at `N_P^2>=14336 L/C'` for unique-heavy-cycle truths
(and, by the same proof, any truth with a single varying cycle).
Constants recomputed: `C'=1252698796`, `14336=224*64`, `Qmax=1021`.
Instances recomputed: `d=397` at `p=398`; `N_T=318801` at `p=799`;
`N=46400` at `p=2000`; `m_K=81374`, `h=16356573`, `D>n0` for part (b).
Repairs are numeral slips (RA1, RA2), an integrality caveat (RA3), a
literal import scope (RA4), the pure-terms list (RA5) and the primitivity
shorthand (RA6). O1 remains OPEN; no milestone completion, no general
lower bound.

**Epistemic class.** Independent audit of analytical proofs modulo named
audited imports; independent exact finite computations (80 checks) as
evidence for the finite claims and for the break attempts only. Repairs
applied on this branch are covered by my verifier's checks of the
repaired numerals, not re-audited line by line.

**Assumptions.** The #506 scope lock; exactly `epsilon=1/20`;
Definition P/V; the imports of the note's Sec. 1.2 at their audited
scopes (with RA4).

**Evidence.** This note; `verify_506_x7_tail_audit.py` (80 exact checks,
passes); rerun of `verify_506_x7_tail.py` (passes).

**Failed approaches.** Trying to break the strip separation by making
`H(H+p) > U^2`: impossible since both adjacent candidates are eligible
and eligible lengths are `<= U`. Trying to find two coincident candidate
means with `N_P > 0`: the mean sequence is strictly monotone. Trying to
find a guard-firing truth where the arm emits a wrong lap: the soundness
argument uses no truth property, so none exists. Trying to find a further
over-broad statement: only the pure-terms list and the two numeral slips
were found; the all-`L` T-family sentence is supported at 35 scaled
lengths but is not a written proof in the note.

**Recommended next packet.** Either (a) a multi-cycle separation theory
for `J>=2` (general patterns on several varying cycles), or (b) a sparse
coarse stage for `D>n/4`, or (c) an instance (or a proof of impossibility)
for the `J=1`, `p>=L`, pair-balanced remaining case. Then integration of
the tail packet into `optimal-noisy` with the full selector call count
rechecked.

**Branch and commit.** `research/506-s50-x7tailaudit-20261213`, based on
`origin/research/506-s50-x7tail-20261213` at `20401c74` with
`origin/optimal-noisy` merged first; this note, the audit verifier, the
RA1-RA6 repairs to [x7-tail-506.md](x7-tail-506.md) and the O1 update of
[m2-gap-map-506.md](m2-gap-map-506.md) are committed on it (signed).
