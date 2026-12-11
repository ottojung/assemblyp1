# Independent audit of the fourth N* separation note (#506)

Status: **independent audit**, session 49. The auditor wrote neither the
audited note nor its verifier. Audited source, fetched from
`origin/research/506-s49-nstar4-20261211` at `699845c`:

* `docs/research/nstar4-uniform-separation-506.md`, with
  `docs/research/verify_506_nstar4_uniform_separation.py`.

Context read first: the accepted notes on `main` (`docs/research/*-506.md`),
the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), and on
`origin/optimal-noisy`: `nstar-scale-506.md` (`847c9bd`),
`nstar2-separation-506.md` (`ceeb21a`),
`nstar3-uniform-separation-506.md` (`e89d97b`) and their audits
`nstar-audit-506.md` (`855561a`), `nstar3-audit-506.md`. Claims from those
branches are cited by branch and commit only, and re-derived where relied on.

Scope is exactly the #506 lock: `epsilon = 1/20` symmetric substitution
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; primitive circular truths
with singleton own-length `L`-spectrum fibre, unknown length `L <= h <= B`,
`L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common
length `L`; the estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`, with
worst-case word-RAM `O(nL)`. No other noise rate is considered, no Lean
formalization is claimed, and no milestone completion is asserted.

Finite verifier (independent code; it imports neither the shipped verifier
nor any research-branch file):

    python3 docs/research/verify_506_nstar4_audit.py

It ends with `all checks passed` (about one minute, 99 checks). All verdicts
below are per claim.

## 0. Verdict summary

| # | Claim | Verdict |
| --- | --- | --- |
| 1 | Theorem A: `KL >= lambda^2/h^2` for all same-length pairs | **FAIL as proved** (bridge step invalid); statement **PROVED for k* <= 2** with the same constant by the repaired argument of Sec. 1.3, **OPEN for k* >= 3** |
| 2 | Lemma B: `q_S - q_T = lambda^L A^{tensor(L-2)} D` at `k* = L` | **PASS** |
| 3 | Proposition C: explicit `k* = L` family in the #506 class, `D` with 8 entries `+-1/(2L)` | **PASS**, with completed proofs for all `L >= 4` (Sec. 3) |
| 4 | Theorem D upper bound `(28/15) log 57 / L` | **PASS**; lower bound `49/(225 L^2)` is **CONDITIONAL** on Theorem A (hence unproved for `k* = L >= 3`); KL table **PASS** (recomputed) |
| 5 | Proposition E cross-length bound | **FAIL as proved** (same bridge gap); lattice part **PASS**; divisibility corollary conditional; `k*`-existence gap for non-multiple lengths |
| 6 | Sec. 8 "Decided": same-length (US) with `c = lambda^2` | **FAIL as stated**; corrected per-case mapping in Sec. 6 |
| 7 | Remark 3.2 (`B = L` comparison) | Arithmetic fine; **conditional** on Theorem A and on the unaudited sharp note |

Notation: `lambda = 14/15`, `lambda^2 = 196/225`,
`2 lambda^4 = 76832/50625 = 1.517669...` (the note's `1.417` is
`2 lambda^5`; this repeats an error already corrected in both prior audits).
Hellinger below is the unnormalized `Ht = sum (sqrt p - sqrt q)^2`,
so `1 - rho = Ht/2` and `Ht >= ||.||_1^2/4` (both checked in the verifier);
there is no factor-2 error in the note's per-component step, only a
convention to state.

## 1. Theorem A: the same-length `1/h^2` separation

### 1.1 What is valid

Setup, notation, the exact chain-rule identity

    KL(q_S||q_T) = sum_v q_V(v) KL(m_S(v)||m_T(v)),

the marginal agreement `q_V = C/h`, the weight identity
`sum_v q_V(v) w_v(u) = n(u)/h`, the per-component bound
`1 - rho^u >= lambda^2/(2 n(u)^2)` (from `KL >= 2(1-rho)`,
`1 - rho = Ht/2`, `Ht >= ||.||_1^2/4`, `||m_S^u - m_T^u||_1 >= 2
lambda/n(u)`), the final algebra
`lambda^2 sum 1/(h n(u)) >= lambda^2/(h max n(u)) >= lambda^2/h^2`
(`A != emptyset` since the `(k+1)`-window laws differ), the benchmark
step `lambda^2/h^2 >= lambda^2/B^2 >= lambda^2 L/B^4` (uses `h <= B`
and `L <= B^2`), and the parenthetical that distinct singleton-fibre
same-length truths have different `L`-window laws (same length: equal
laws would put `T` in `S`'s fibre as a non-rotation): all correct.

### 1.2 The gap: the bridging step is invalid

The proof displays

    KL(q_S||q_T) = sum_v q_V(v) KL(m_S(v)||m_T(v))
                 >= 2 sum_u (n(u)/h) (1 - rho(m_S^u, m_T^u)).

The justification offered ("By convexity of `KL` and then the affinity
bound") does not imply this. Joint convexity of `KL` bounds a mixture
divergence **above** by the average of component divergences,
`KL(sum w P || sum w Q) <= sum w KL(P||Q)`; the Hellinger affinity is
jointly concave, so `rho(m_S(v), m_T(v)) >= sum_u w_v(u) rho^u` and
`1 - rho` of the mixture is **at most** the averaged quantity. The
note lower-bounds `KL` by a **larger** quantity than Pinsker-plus-affinity
justifies. The step is false as a general claim: with
`P_1 = Q_2 = delta_0`, `P_2 = Q_1 = delta_1`, `w = (1/2, 1/2)`, both
mixtures coincide so the left side is `0` while the claimed lower bound
is `2` (checked in the verifier). The shipped `check_decomposition`
verifies only the exact chain-rule identity, not this step, so the gap
is unchecked by the shipped verifier.

**Verdict: the proof of Theorem A is invalid as written.** The failure is
load-bearing: it is the only step connecting the exact decomposition to
the claimed bound, and `k* >= 3` (hence the packet's `k* = Theta(L)`
target) is exactly the regime with genuine mixtures (`k = k* - 1 >= 2`).

### 1.3 Repairs: the statement holds for `k* <= 2` with the same constant

For `k* = 1` (i.e. differing compositions) the mixtures are trivial
(single empty prefix): `KL(q_S||q_T) = KL(m_S||m_T)` exactly, and
Pinsker-affinity with no mixture step gives
`KL >= ||m_S - m_T||_1^2/4 = lambda^2 ||c_S - c_T||_1^2/(4 h^2) >=
lambda^2/h^2`, since distinct same-sum integer compositions differ in
`l1` by at least 2. This is exactly the claimed constant.

For `k* = 2`, marginalize to the first two read letters and use the
exact collapse (the `nstar3` `k* = 2` identity): with
`delta = n_S - n_T` (integer, nonzero, zero row and column sums since
the 1-window laws and the compositions agree),

    r_S - r_T = (1/h) K delta K^T = (lambda^2/h) delta,

because `K = lambda I + mu 11^T` kills the rank-one terms on both
sides. A nonzero integer matrix with zero row and column sums has
`l1 >= 4` (a nonzero entry forces its row to `>= 2`, its column to
`>= 2`, and the total is even). Data processing plus Pinsker gives

    KL >= (1/2) (lambda^2/h)^2 ||delta||_1^2 >= 8 lambda^4/h^2
        >= lambda^2/h^2,

since `8 lambda^2 >= 1`. The identity, the norm bound, and the
inequality are checked exactly/numerically in the verifier.

Corollaries used in Sec. 6: the `nstar3` multiple-length `k* = 2` bound
`2 lambda^4/h'^2` is valid and can be tightened 4x to `8 lambda^4/h'^2`
by the same `||M||_1 >= 4` argument (entries of `C_T - m C_S` are
integers); for non-multiple lengths the same argument with the generic
lattice gap gives `KL >= 2 lambda^4/(h^2 h'^2)`, which is below the (US)
target by a factor of order `L`. The verifier checks instances of all
three.

### 1.4 `k* >= 3` remains open

The repaired arguments cover only `k* <= 2`. For `k* >= 3` no valid
argument is known in the note or found in this audit:

* A TV-witness via the inverse channel,
  `||q_S - q_T||_1 >= <phi, D>/||K^{-otimes L} phi||_oo`, loses
  `(9/8)^L` (`||K^{-1}||_{1->1} = 9/8`, checked), i.e. an exponential
  in `L` — the same obstruction the `nstar3` note identified.
* A posterior-variance route needs the noisy length-`k` read to reveal
  the truth prefix, which noise destroys exponentially in `k`.
* Fixed-`L`, `h -> infinity` second-order expansions give `c(S,T,L)/h^2`
  with pair-dependent `c`, not the uniform constant.

Finite evidence for the conclusion: all 11358 binary same-length pairs
with `h <= 6`, `L <= h` and different window laws satisfy
`KL >= lambda^2/h^2` (minimum ratio 3.33); the bridging inequality
`LHS >= RHS*` holds on every word instance tested (five note examples
re-checked in the verifier) but is unproved in general. This is
consistency evidence, not a proof.

Remark 3.1 (the `1/h^2` version of the `nstar-scale` Sec. 4.3
conjecture) is accurate as a statement of intent but inherits the
proof gap for `k* >= 3`.

## 2. Lemma B: the exact `k* = L` difference — PASS

The expansion `K^{tensor L} = sum_J lambda^{L-|J|} (1-lambda)^{|J|}
Pi_J` is correct; `Pi_J D` equals `(1/4)^{|J|}` times the marginal of
`D` off `J`, so it vanishes when that marginal vanishes. The marginals
on `{1..L-1}` and `{2..L}` agree by hypothesis, hence only
`J subseteq {2..L-1}` survives, and the surviving sum factors as
`lambda^L A^{tensor(L-2)}` with
`A = I + ((1-lambda)/lambda) Pi = I + (1/56) 11^T`. Eigenvalues
`15/14` (constants) and `1` (sum-zero), `lambda (15/14) = 1`, and the
norm bounds `||q_S - q_T||_1 <= lambda^2 ||D||_1`,
`||q_S - q_T||_2 <= lambda^2 ||D||_2` (via `||A||_1 = ||A||_2 =
15/14`) are all correct. The lemma needs no same-length hypothesis
(only agreeing `(L-1)`-marginals as distributions); the `L = 2` edge
(`A^{tensor 0}` scalar) is consistent with `K D K^T = lambda^2 D`.
The verifier checks the identity in exact `Fraction` arithmetic for the
family at `L = 4` and the `nstar3` counterexample pair at `L = 3`
(where `K^{tensor 3} D != lambda^3 D` but the `A` form holds).
Remark 4.1 is correct: Lemma B alone gives no KL lower bound (`A`
can shrink `l1`, e.g. `mu = (-1,-1,-1,4)`, checked exactly).

## 3. Proposition C: the explicit `k* = L` family — PASS

Write `0 = A`, `1 = C`. The cyclic zero-gap multisets are `(L-3, 0, L)`
for both words.

1. Primitivity: the note's case analysis names an impossible
   "fixed point plus 2-orbit" case (all `+d` orbits on `Z_{2L}` have
   equal size, so mixed orbit sizes cannot occur). Repaired argument: a
   period `d` preserves the 3-element `C`-set, so the orbit size divides
   3; size 1 gives `d = 0`, size 3 needs three equally spaced points,
   impossible since the gaps `(L-3, 0, L)` are not all equal. **PASS
   with stated repair.**
2. Same composition (three `C`'s): obvious. **PASS.**
3. Equal `(L-1)`-spectra: no `(L-1)`-window holds all three `C`'s (span
   `L-1 > L-2`). Single-`C` types `0^j C 0^{L-2-j}`: in `S_L` the runs
   give `j in 1..L-2` (from `C@L`) plus `j = 0` (from `C@(2L-1)`), each
   once; in `T_L` they give `j = L-2` (from `C@L`) plus `j in 0..L-3`
   (from `C@(2L-1)`), each once — the note's "union" needs this
   multiplicity check, supplied here. Two-`C` windows: both words have
   pair distances `{1, L-2}`, giving `C0^{L-3}C` once and
   `0^iCC0^{L-3-i}`, `0 <= i <= L-3`, once each. Hence equal
   multisets. For length `L` the single-`C` types are
   `{0} union {2..L-1}` (`S_L`) versus `{0..L-3} union {L-1}` (`T_L`),
   differing at `j = L-2` and `j = 1`. So `k* = L`. **PASS with the
   stated multiplicity completion.**
4. Singleton own-length fibre: the counting argument (every position
   covered `L` times forces three `C`'s; the unique 3-`C` window
   `C0^{L-3}CC` resp. `CC0^{L-3}C` fixes the inner gaps; the rest is
   `A^L`) is correct, using only letters `{A, C}`, so the exhaustive
   binary check (verifier, `L <= 8`) covers all cases. **PASS.**
5. The `D` form: the note verifies `|supp D| = 8` by machine for
   `L <= 9`. This audit proves it for all `L >= 4` by a full
   start-by-start window enumeration (2L starts each; shared types:
   `A^L`, `0^{L-1}C`, `C0^{L-1}`, single-`C` `j in {0,2..L-1}
   cap {0..L-3,L-1}` overlap, two-`C` `0^iCC0^{L-2-i}` for
   `1 <= i <= L-3`; differences: `u_1A(+1)`, `u_1C(-1)`, `u_2A(-1)`,
   `u_2C(+1)` [the `S_L` 3-`C` window], `u_3A(-1)`, `u_3C(+1)`,
   `u_4A(+1)`, `u_4C(-1)` [the `T_L` 3-`C` window]). The verifier
   confirms the exact form for `L = 4..12`. Hence `||D||_1 = 4/L`,
   `||D||_2^2 = 2/L^2`. **PASS**, with the general proof supplied
   here.

## 4. Theorem D: polynomial divergence of the family

Upper bound **PASS**: the conditional decomposition at level `L - 1`
is exact (chain rule, agreeing `(L-1)`-marginals), and convexity is
used in the valid direction
(`KL(mix_S||mix_T) <= sum w kappa`, then
`sum_v q_V w = n(u)/h`). Only the four prefixes of item 5 differ, each
with `n(u) = 1` (checked) and successors `(1,0,0,0)` vs `(0,1,0,0)`,
for which
`kappa = (57/60) log 57 + (1/60) log(1/57) = (14/15) log 57`
(checked). Total `<= 4 (1/(2L)) (14/15) log 57 = (28/15) log 57 / L =
7.547.../L` (checked).

Lower bound `49/(225 L^2)` **CONDITIONAL**: it is Theorem A at
`h = 2L`, and `k* = L >= 3` is exactly the open regime. The family is
therefore proved to satisfy (US) only conditionally; unconditionally
its non-counterexample status rests on finite evidence.

Table and remarks **PASS as finite evidence**: the verifier
recomputes the exact KL table for `L = 4..12`
(`1.212030, 0.957926, 0.794586, 0.677907, 0.590450, 0.522471,
0.468126, 0.423696, 0.386702`; `L * KL` decreasing slowly) with
independent code, confirms the Theorem D bracket on each row, and
confirms the Sec. 10 remark (`chi^2 L` in 30.4-32.3, i.e. "about
31/L", labelled as computed finite evidence in both notes).

## 5. Proposition E: cross-length pairs — FAIL as proved

The lattice computation is correct: at level `k = k* - 1` the counts
satisfy `n_T(u) = m n_S(u)` with real `m = h'/h` (uses only the
agreeing `k`-window laws); with `n_T'(u,c) = n_T(u,c)/m` the entries
of `n_S(u,.) - n_T'(u,.)` are `(a h' - b h)/h'`, i.e. multiples of
`g/h'` for `g = gcd(h,h')`; a nonzero sum-zero such vector has
`l1 >= 2g/h'`, so the normalized gap is `>= 2g/(h' n(u))`; the Cauchy
step `sum_A 1/n(u) >= |A|^2/h` is correct. The verifier re-checks the
gap arithmetic.

But "the rest is as before" invokes the same invalid bridge as
Theorem A, so Proposition E is **not proved**. The divisibility
corollary (`h | h'` gives `KL >= lambda^2/h'^2 >= lambda^2 L/B^4`)
is correct algebra **conditional** on the bridge. Additional gap: the
note asserts `k* <= L` for distinct singleton-fibre truths without
proof; the cited existence argument (rotation class of `S^m` in `T`'s
fibre) needs `h' = m h` integer, so for non-multiple lengths even the
existence of `k*` is unproved here. The calibration remark is correct
as stated: the adjacent one-`C` pair has `k* = 1`, `g = |A| = 1` and
exact `KL = Theta(L/B^4)` (nstar-scale Thm A), so the method's factor-
`L` loss there is real and no per-component improvement can close it.

## 6. What is decided, and what is not (corrected mapping)

| Case | Status |
| --- | --- |
| Same length, `k* = 1` | **PROVED**: `KL >= lambda^2/h^2` exactly (Sec. 1.3) |
| Same length, `k* = 2` | **PROVED**: `KL >= 8 lambda^4/h^2 >= lambda^2/h^2` (Sec. 1.3; also `nstar3` at `m = 1`) |
| Same length, `k* >= 3` (in particular `k* = Theta(L)`) | **OPEN** (Theorem A proof invalid; finite evidence only) |
| Cross length, `k* = 2`, `h \| h'` | **PROVED**: `KL >= 8 lambda^4/h'^2` (tightened `nstar3`) |
| Cross length, `k* = 2`, `h not \| h'` | Partial: `KL >= 2 lambda^4/(h^2 h'^2)` (Sec. 1.3), below (US) by ~`L` |
| Cross length, `k* >= 3` | **OPEN** (Proposition E unproved) |
| `k* = L` family vs (US) | Upper bound proved; lower bound and hence full non-counterexample status **CONDITIONAL** on Theorem A; exact table to `L = 12` corroborates |

Packet items 4-5: the cross-length uniform bound `KL >= c L/B^4`
remains open — no proof is hidden elsewhere (Theorem A is same-length
only; the `nstar3` corrected bound `(4.1)` failed its audit; Proposition
E shares Theorem A's gap), and no counterexample was found (this
audit's survivor-like cross-length census — primitive, singleton-fibre,
proportional compositions, different window laws, binary, small
parameters — has minimum `KL/(L/B^4) = 30.7`; the raw minima at 0 are
non-primitive pairs with identical window laws, e.g. `(010, 000101)`,
outside the class). The note's "Decided ... (US) holds with
`c = lambda^2` on all same-length pairs" (Sec. 8) is therefore an
overclaim and must read as the table above. The `k* = 2` column
(`nstar3`, audited) stands.

## 7. Dependencies and scope

The note imports the frequency pre-filter at `O(B^4 t/L)` reads. The
`nsaudit` found the letter-frequency route to
`|pi_hat - pi|_oo <= 1/(100 B^2)` costs `O(B^4 t)` by the argument
given. This audit does not re-open that finding: all survivor-conditional
statements (Proposition E and the (US) framing) are conditional on the
`1/(100 B^2)` pre-filter event, while the pure pair statements
(Theorem A repairs, Lemma B, Proposition C, the Theorem D upper bound)
need no pre-filter. Remark 3.2's `B = L` comparison additionally depends
on the explicitly unaudited sharp note (`793e29c`); the arithmetic shown
there is fine but the "not sharp" conclusion inherits that dependency.
No claim here changes the #506 goal, considers another noise rate, or
asserts milestone 2 completion; the note correctly claims none.

## 8. Evidence

`python3 docs/research/verify_506_nstar4_audit.py` checks, independently
of the shipped verifier:

* channel algebra, `A` eigenvalues, `lambda (15/14) = 1`,
  `2 lambda^4 = 76832/50625`, `lambda^2 = 196/225`;
* the Hellinger identities under the unnormalized convention and the
  abstract swap refutation of the bridge step, plus the correct
  convexity direction;
* the `k* = 1` repair (exact read laws) and the `k* = 2` repair (exact
  marginal identity, `||delta||_1 >= 4`, `8 lambda^4` bound), same- and
  cross-length instances including a non-multiple pair;
* Lemma B exactly (`Fraction`s) for the family at `L = 4` and the
  `nstar3` pair at `L = 3`;
* the family for `L = 4..12`: primitivity, composition, `(L-1)`-spectra
  agreement, `L`-spectra disagreement, the exact eight-window `D` form,
  prefix counts and successor splits; singleton own-length fibre by
  exhaustive binary enumeration for `L <= 8`;
* `sum n kappa = (56/15) log 57`, the exact KL table for `L = 4..12`
  with the Theorem D bracket, and `chi^2 L in [30, 33]`;
* bridge consistency (`KL >= RHS*`) and the conclusion on the note's
  five word examples; a binary same-length census (`h <= 5`) for the
  conclusion; cross-length survivor-like spots above target.

All-parameter statements rest on the analytic arguments of Secs. 1-5;
finite checks are labelled as such.

## 9. Failed approaches and limitations

* Repairing Theorem A at `k* >= 3` by TV-witness/inverse-noise
  (loses `(9/8)^L`), posterior variance (no concentration), or fixed-`L`
  expansions (pair-dependent constants, no uniformity).
* Improving Proposition E per-component: the `2g/h'` lattice gap is
  attained (one-`C` pair), so only the mixture structure could help.
* A counterexample to Theorem A's conclusion: binary same-length census
  to `h = 6` (11358 pairs) finds minimum ratio 3.33, none below 1.
* Reusing the shipped verifier's checks as proof: `check_decomposition`
  verifies the exact identity, not the bridge; its `kappa_total` and KL
  table are correct but only support the upper bound.

## Ledger

* **Question.** Independently audit the fourth N* separation note: the
  same-length `1/h^2` theorem, the exact `k* = L` difference, the explicit
  `k* = L` family and its divergence bracket, the cross-length bound,
  and the resulting (US) consequence mapping.
* **Result.** Theorem A is **not proved** (bridge step invalid, abstractly
  refuted); its statement is repaired to a proof for `k* <= 2` at the same
  constant and left open for `k* >= 3`. Lemma B passes. Proposition C
  passes with completed all-`L` proofs. Theorem D's upper bound passes;
  its lower bound and the family's full non-counterexample status are
  conditional on Theorem A; the table is recomputed exactly.
  Proposition E is not proved (same gap; lattice part correct).
  The (US) mapping is corrected per-case: `k* = 2` proved (multiple
  lengths), same-length `k* <= 2` proved, everything else open, no
  counterexample found.
* **Epistemic class.** Independent analytical audit with exact finite
  verification; two repaired proofs (`k* = 1`, `k* = 2`); completed
  family proofs; the `k* >= 3` and cross-length separations explicitly
  open.
* **Assumptions.** `epsilon = 1/20` as above; primitive circular
  singleton-fibre truths; `L <= h, h' <= B`, `L >= 2`; the note's
  pre-filter event as a conditional input for survivor statements.
* **Evidence.** `verify_506_nstar4_audit.py` (ends `all checks passed`,
  99 checks); exact read laws and the finite censuses; the `nstar2`,
  `nstar3` and prior-audit notes as cited context.
* **Failed approaches.** Inverse-noise witness; posterior variance;
  fixed-`L` uniformity; per-component lattice improvement; word-level
  counterexample search; reusing shipped checks as proof of the bridge.
* **Recommended next packet.** Either prove the same-length `k* >= 3`
  separation `KL >= c/h^2` by an argument that does not push lower
  bounds through read-side averaging (the obstruction is fundamental to
  the current method), or find an explicit same-length pair with
  `KL < lambda^2/h^2`. A proof would simultaneously close the family's
  lower bound and the same-length (US) column; a counterexample would
  refute the uniform `B^4 t/L` target on same-length pairs.
* **Branch and commit.** `research/506-s49-ns4audit-20261211`; commit
  recorded in the branch history. The audited branch was not edited.
