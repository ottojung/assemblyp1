# Cross-length separation at 5% noise: the gcd constraint, the k* = 2 lattice, and the uniform frontier (#506)

Status: **research note, partial result, independently audited** in
`nstar5-audit-506.md` (the witness refuting the unqualified `k* = 2` bound,
`g >= 2`, `|A| >= 2`, the non-proportional bound and the proportional `k* = 2`
bound pass; the general-`k*` bound fails as proved, because the four-nonzero-
entries step is false for tensors, and is repaired to
`2(28/31)^(2L) g^2/(h^2 h'^2)`), session 49, branch
`research/506-s49-nstar5-20261211`. The uniform cross-length separation
`KL >= c L/B^4` is **not decided**. This note records what survives for
cross-length pairs after the accepted audit
[nstar4-audit-506.md](nstar4-audit-506.md) of the `nstar4` note: the uniform
`B^-4` bounds `KL >= 2 lambda^2/B^4` for non-proportional compositions and
`KL >= 32 lambda^4/B^4` for proportional pairs with `k* = 2`, the
exponential all-`k*` bound `32(28/31)^{2L}/B^4`, the exact
`k* = 2` bound `8 lambda^4 g^2/(h^2h'^2)` (which contains the audited
`h | h'` case and a 16-fold improvement for `h ∤ h'`), the structural facts
`g >= 2` and `|A| >= 2`, and an explicit class pair witnessing the failure
of the unqualified `2 lambda^4/h'^2`. No counterexample to the `L/B^4`
target was found. No Lean formalization, no manuscript claim, and no claim
that milestone 2 is complete.

Built on the accepted notes [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(scope), [nstar-scale-506.md](nstar-scale-506.md) (one-`C` pair),
[nstar2-separation-506.md](nstar2-separation-506.md) (`k*`-marginal),
[nstar3-uniform-separation-506.md](nstar3-uniform-separation-506.md),
[nstar4-uniform-separation-506.md](nstar4-uniform-separation-506.md)
(Proposition E), and [nstar4-audit-506.md](nstar4-audit-506.md)
(independent audit: the affinity bridge used by `nstar4` Theorem A and
Proposition E is invalid; `k* <= 2` is repaired; `k* >= 3` is open).

## 1. Question and outcome

At exactly `eps = 1/20`, let `S, T` be primitive circular DNA words of
lengths `h < h'`, both with a singleton own-length `L`-spectrum fibre,
`L <= h`, `h' <= B`, and `q_S != q_T`. Is

> **(US)** `KL(q_S||q_T) >= c L / B^4` for an absolute `c > 0`, uniformly
> in `L >= 2`?

| Item | Status here |
| --- | --- |
| Non-proportional composition (`k* = 1`) | **PROVED**: `KL >= 2 lambda^2/(h^2 h'^2) >= 2 lambda^2/B^4` (Proposition 4.1) |
| Proportional, primitive cross-length | **PROVED** `g = gcd(h,h') >= 2` (Lemma 3.1) |
| Proportional, `k* = 2` | **PROVED**: `KL >= 8 lambda^4 g^2/(h^2 h'^2) >= 32 lambda^4/B^4` (Proposition 5.2) |
| Proportional, `k* >= 3` | only `KL >= 8(28/31)^{2L} g^2/(h^2h'^2) >= 32(28/31)^{2L}/B^4` (Proposition 5.3) |
| Unqualified `2 lambda^4/h'^2` at `k* = 2` | **FALSE** for `h ∤ h'`; exact witness in Section 6 |
| `(US)` uniformly in `L` | **OPEN**; no counterexample found |
| `(US)` for `L` bounded in terms of `c` | follows from the `B^-4` bounds (`L = O(log(1/c))` in the proportional `k* >= 3` case) |
| Explicit family with `KL = Theta(L/B^4)` | the adjacent one-`C` pair (Section 8.2), `Theta` for `h >= 1000 L` |

For non-proportional pairs and for proportional pairs with `k* = 2` the
gap is a single factor `L`: the proved bounds are `Theta(B^-4)` with
`L`-independent constants, while the target is `L/B^4`. For proportional
pairs with `k* >= 3` the only proved bound is exponential in `L`. Section
7 lists exactly which pairs the proof misses.

## 2. Setting and notation

The 5% channel is `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, so `K = lambda I + (1-lambda) Pi`, `Pi = 11^T/4`.
For a circular word `S` of length `h`, `p_S(w) = n_S(w)/h` is its
length-`L` window law (`n_S` the integer window counts), `P_S^{(k)}` its
length-`k` window law for `k <= L`, and `q_S = K^{tensor L} p_S` the read
law. For `h < h'` write

    g = gcd(h,h'),   h = g a,   h' = g b,   gcd(a,b) = 1,   m = h'/h = b/a,

and `Delta_a = h' c_S(a) - h c_T(a)` for the letter counts `c`. For
proportional compositions `c_T = m c_S`, i.e. `Delta = 0`.

`k* = min{k <= L : P_S^{(k)} != P_T^{(k)}}`; it exists whenever
`q_S != q_T`, because `K` is invertible and `q_S = q_T` would force
`P_S^{(L)} = P_T^{(L)}`. `A` is the set of length-`(k*-1)` prefixes `u`
with `n_S(u,.) != n_T(u,.)/m`; for proportional survivors
`n_T(u) = m n_S(u)` at level `k*-1`.

The constants `v5 = 45472/855`, `beta = 784/855` are those of the
`nstar2` note.

## 3. Two structural constraints

### 3.1 Primitive cross-length survivors have `g >= 2`

**Lemma 3.1.** Let `S, T` be primitive circular words with `h < h'`,
`L <= h`, and `c_T/h' = c_S/h`. Then `g = gcd(h,h') >= 2`.

**Proof.** Suppose `g = 1`, so `h = a`, `h' = b`, `gcd(a,b) = 1`, and
`c_T = (b/a) c_S`. Since `c_T` is integer and `gcd(a,b) = 1`, `a` divides
every entry of `c_S`: `c_S = a d`, `c_T = b d` with `d` a nonnegative
integer vector, `sum d = 1`. Hence `d` is a point mass and `S = x^a`,
`T = x^b`, contradicting primitivity. `[]`

This corrects the remark in the `nstar4` note that treats `g = 1` at
`|A| = 1` as a live case: for the class pairs it cannot occur. The same
argument gives `c_S = (h/g) d`, `c_T = (h'/g) d`, `sum d = g`, so a
primitive survivor uses at most `g` distinct letters and every positive
count is a multiple of `h/g`.

### 3.2 At least two prefixes differ

**Lemma 3.2.** In the setting of Section 2 with proportional compositions
and `h != h'`, the set `A` at level `k*-1` has `|A| >= 2`.

**Proof.** For every `u`, `R_u = n_S(u,.) - n_T(u,.)/m` is a zero-sum
vector, and summing over `u` counts each letter of `S` once at read
position `k*`:

    sum_u R_u = c_S - c_T/m = 0.

If `A = {u_0}` then `R_u = 0` for `u != u_0`, hence `R_{u_0} = 0`, contrary
to `u_0 in A`. `[]`

For non-proportional compositions the same argument at level 0 gives
`R = -Delta/h' != 0`.

## 4. Non-proportional pairs

**Proposition 4.1.** If `c_T/h' != c_S/h` and `h < h' <= B`, then

    KL(q_S||q_T) >= lambda^2 ||Delta||_1^2/(2 h^2 h'^2) >= 2 lambda^2/B^4.

**Proof.** `Delta` is a nonzero integer vector with `sum Delta = 0`, so
`||Delta||_1 >= 2`. The one-coordinate marginals of the read laws are
`K c_S/h` and `K c_T/h'`, whose difference is `K Delta/(h h')`. On the
sum-zero subspace `K = lambda I` exactly, so `||K Delta||_1 =
lambda ||Delta||_1`. Data processing and Pinsker give

    KL(q_S||q_T) >= KL(1-marginals) >= (1/2) lambda^2 ||Delta||_1^2/(h^2 h'^2)
                  >= 2 lambda^2/(h^2 h'^2) >= 2 lambda^2/B^4.  []

**Remark 4.2.** This is the exact `k* = 1` chain rule (no mixture bridge),
so it does not inherit the audit's gap. It is still short of `(US)` by a
factor `L` in the worst case: the adjacent one-`C` pair has
`Delta = e_C - e_A` and exact `KL = Theta(L/B^4)` (Section 8.2). The
target `(US)` is proved on this branch only for `L` bounded in terms of
`c`.

## 5. Proportional pairs: the lattice and what it does not give

Let `c_T = m c_S`. At level `k = k*-1` the prefix laws agree:
`C(v)/h = C'(v)/h'`, hence `n_T(u) = m n_S(u)` and `C'(v) = m C(v)`.
The chain rule is exact:

    KL(q_S||q_T) = sum_v q_V(v) KL(m_S(v)||m_T(v)),

with `m_S(v) = (1-lambda) U + lambda B_S(v,.)/C(v)` and `B_S(v,c) =
sum_u M(u,v) n_S(u,c)`, `M(u,v) = prod_i K(v_i|u_i)`, and similarly for
`T`. Because `C' = m C` and `n_T = m n_S`, the two conditional laws are
mixtures of the per-prefix laws

    m_S^u = (1-lambda) U + lambda n_S(u,.)/n(u),
    m_T^u = (1-lambda) U + lambda n_T(u,.)/(m n(u))

with the *same* weights `w_v(u) = M(u,v) n_S(u)/C(v)`.

### 5.1 The lattice computation (valid)

The vector `n_S(u,.) - n_T(u,.)/m` is nonzero for `u in A`, has entries in
`(g/h') Z`, and sums to zero, so its `l1` norm is at least `2g/h'`; after
normalization the gap is `2g/(h' n(u))`. This part is correct and is
confirmed by the `nstar4` audit.

### 5.2 The bridge (invalid)

The `nstar4` note deduces `KL >= 2 sum_u (n(u)/h)(1 - rho(m_S^u,m_T^u))`.
That step is false: the Hellinger affinity is jointly concave, so
`rho(m_S(v),m_T(v)) >= sum_u w_v(u) rho(m_S^u,m_T^u)`, and `1 - rho` of
the mixture is at most the averaged quantity, not at least it. The audit's
abstract counterexample: `P_1 = Q_2 = delta_0`, `P_2 = Q_1 = delta_1`,
`w = (1/2,1/2)` gives coinciding mixtures (left side `0`) while the
averaged bound is `2`. Hence the `nstar4` Proposition E is not proved. A
finite census does not repair it.

### 5.3 What is proved: `k* = 2`

**Proposition 5.2.** For proportional cross-length survivors with
`k* = 2`,

    KL(q_S||q_T) >= 8 lambda^4 g^2/(h^2 h'^2) >= 32 lambda^4/B^4.

**Proof.** `D = P_T^{(2)} - P_S^{(2)}` has zero row and column sums
(the one-window laws agree), and `K D K^T = lambda^2 D`. Its entries are
`g N/(h h')` with `N` a nonzero integer matrix, and a nonzero matrix with
zero row and column sums has at least four nonzero entries, so
`||D||_1 >= 4g/(h h')`. Pinsker on the noisy 2-marginal gives
`KL >= (1/2) lambda^4 ||D||_1^2`. `[]`

For `h | h'` (`g = h`) this is the audited `8 lambda^4/h'^2`; for
`h ∤ h'` it improves the audited `2 lambda^4/(h^2h'^2)` by the factor
`4g^2 >= 16`.

### 5.4 What is proved: general `k*`

At the full read level, `D_L = p_S - p_T` has zero total mass, zero
one-coordinate marginals (proportional compositions), and entries in
`(g/(h h')) Z`; a nonzero tensor with zero one-marginals has at least four
nonzero entries, so `||D_L||_1 >= 4g/(h h')`. Moreover
`||K^{-1}||_{1->1} = 31/28` (the maximum column sum of `|K^{-1}|`), hence
`||K^{tensor L} v||_1 >= (28/31)^L ||v||_1`. Pinsker gives

**Proposition 5.3.** For proportional cross-length survivors,

    KL(q_S||q_T) >= 8 (28/31)^{2L} g^2/(h^2 h'^2)
                  >= 32 (28/31)^{2L}/B^4.

This is exponential in `L` and is the only all-`k*` bound that survives the
audit without an unproved bridge.

## 6. The unqualified `k* = 2` constant

The `nstar2` note (Theorem B, Corollary B1) states
`KL >= 2 lambda^4/h'^2`; the `nstar4` audit shows it is valid only for
`h | h'` (where it tightens to `8 lambda^4/h'^2`) and gives
`2 lambda^4/(h^2 h'^2)` otherwise. The reason is the `l1` step: writing
`D = (C_T/m - C_S)/h`, the vector `C_T/m - C_S` has entries in `(1/b) Z`,
not `(1/m) Z`, unless `a = 1`.

**Exact witness.** `S = 000111` (`h = 6`), `T = 00001111` (`h' = 8`),
`L = 2`. Both are primitive and singleton-fibre at `L = 2`, the
compositions `(3,3)` and `(4,4)` are proportional, and `k* = 2`. The
window laws are

    p_S = (1/3, 1/6, 1/3, 1/6) on (AA, AB, BB, BA),
    p_T = (3/8, 1/8, 3/8, 1/8),

so `D = (1/24)(1, -1, 1, -1)`, `||D||_1 = 1/6`, while `2/h' = 1/4`. The
exact read-law divergence is `KL = 0.0136555...`, below
`2 lambda^4/h'^2 = 0.0237136...` and above the corrected
`8 lambda^4 g^2/(h^2h'^2) = 0.0105394...`. The support bound is attained
by `S = 0011`, `T = 000111` (`||D||_1 = 1/3 = 4g/(h h')`). The verifier
recomputes both with exact probabilities.

## 7. Exactly which pairs are missed

The proved bounds are

* non-proportional: `lambda^2 ||Delta||_1^2/(2h^2h'^2)`;
* proportional, `k* = 2`: `8 lambda^4 g^2/(h^2 h'^2)`;
* proportional, general: `8(28/31)^{2L} g^2/(h^2h'^2)`.

Against the target `c L/B^4` (with `h, h' <= B`) the first two are short by
a factor of order `L` unless `L = O(1)`; the third is short by an
exponential factor. The missed pairs are:

1. **Non-proportional with `||Delta||_1 = O(sqrt L)`.** The only integer
   zero-sum vectors of `l1` norm 2 are `±(e_x - e_y)`, the one-`C` shape.
   The adjacent one-`C` pair is in this class and has
   `KL = Theta(L/B^4)`, so the class is calibrated at the target; the
   one-marginal proof simply cannot see the `L`.
2. **Proportional with `k* >= 3`.** This includes all pairs with
   `g |A| = O(sqrt L)`; by Section 3 such a pair uses at most `g`
   letters with all positive counts divisible by `h/g`. For `g = 2` equal
   2-window spectra force imprimitivity (Section 8.3), so `g = 2` is
   settled at `k* = 2`; the first genuinely open case is `g = 3`.
   For `g = 3`, equal 2-spectra force `d = (2,1)` with de Bruijn graph a
   loop at one letter plus a two-cycle; `d = (1,1,1)` forces
   imprimitivity (Section 8.5).

A counterexample to `(US)` must be a proportional pair with `k* >= 3`
(or a one-`C`-like non-proportional pair) and must beat the one-`C` pair,
i.e. have `KL = o(L/B^4)`.

**Conjecture 7.1.** `(US)` holds with `c = 5`; the smallest ratio in the
census of Section 8.1 is `5.336` at `L = 2`, `h' = 6`. This is a
conjecture supported only by the finite census; it is neither proved nor
refuted here.

## 8. Finite evidence

### 8.1 Census

Exhaustive over binary necklaces, exact rational read laws, float logs
(reproduced by the verifier at `L = 2`, `h' <= 8`, and `L = 3`,
`h' <= 8`):

| `L` | class | minimum `KL/(L/h'^4)` | pair |
| --- | --- | --- | --- |
| 2 | all | 5.34 | `00001` / `000001` (one `C`, adjacent) |
| 2 | proportional | 27.97 | `000111` / `00001111` |
| 3 | all | 6.70 | `0111111` / `01111111` (one `0`, adjacent) |
| 3 | proportional | 65.21 | `000111` / `00001111` |

An exploratory census to `h' <= 11` finds `57.08` for `00001111` /
`0000011111` at `L = 3`; the table above is restricted to the range the
verifier recomputes. The minima are positive and grow with `L` in this
range. This is finite evidence only.

### 8.2 The one-C pair is Theta(L/B^4)

For `S = A^{h-1}C`, `T = A^h C` (`h >= L`), exactly

    q_S = q_A (1 + S_L/h),   q_T = q_A (1 + S_L/(h+1)),
    S_L = sum_{i=1}^L Z_i,

with `Z_i` iid under `q_A`, `P(Z = -56/57) = 19/20`, `P(Z = 56) = 1/60`,
`P(Z = 0) = 1/30`. Hence

    KL(q_S||q_T) = E[(1 + S_L/h) log((1 + S_L/h)/(1 + S_L/(h+1)))],

which is `~ L v5/(2 h^4)` for `h >= 1000 L` (the `nstar-scale` Theorem A;
the verifier evaluates the exact distribution of `S_L`). The ratio to
`L/h'^4` with `h' = h+1` is at least `5.4` in the computed table for
`L <= 16` and converges to `v5/2 = 26.6`. This is the family that
calibrates the target.

### 8.3 `g = 2` forces `k* = 2`

If `g = 2` and `P_S^{(2)} = P_T^{(2)}`, then for each letter `x` with
`c_S(x) = a d_x > 0`, comparing the `xx` window counts
`n_S(xx) = c_S(x) - r_x` (`r_x` the number of runs) gives
`r_x/a = r'_x/b`, hence `r_x = a t_x`, `r'_x = b t_x` with
`1 <= t_x <= d_x`. Since `sum d_x = 2` and `d` is not a point mass, `d`
has two entries `1`, so `t_x = 1` and every run has length 1: the word
alternates between the two letters, hence is imprimitive. Therefore a
primitive pair with `g = 2` has `k* <= 2`, and since the one-marginals
agree, `k* = 2`. (Checked exhaustively for binary `h, h' <= 16`.)

### 8.4 The domain-wall family

For `S = A^a B^a`, `T = A^{a+1} B^{a+1}` and fixed `L`, `a -> infinity`:

    q_T - q_S = -C/(2 a(a+1)) + o(a^-2),
    C = sum_{j=1}^{L-1}(K_{A^{L-j}B^j} + K_{B^{L-j}A^j}) - (L-1)(q_A + q_B),

so `KL ~ E_m[C^2/m^2]/(8 a^4)`, `m = (q_A+q_B)/2`, and the ratio to
`L/h'^4` tends to `2 E_m[C^2/m^2]/L`; the values for `L = 2,3,4` are
`99.2, 269.1, 3064.7` (verifier). The family does not approach the target
from below.

### 8.5 The `g = 3` case with equal 2-spectra

If `P_S^{(2)} = P_T^{(2)}`, the run counts satisfy `r_x = a t_x`,
`r'_x = b t_x` with `1 <= t_x <= d_x` and `sum d_x = 3`. For
`d = (1,1,1)` all `t_x = 1`, so all runs have length 1; the reduced
adjacency matrix `E` has row sums `d_x = 1`, hence is a permutation, hence
a single cycle, and the Eulerian circuit of `aE` is `(cycle)^a`,
imprimitive. For `d = (2,1)` the only connected balanced `E` with row sums
`(2,1)` is a loop at the first letter plus a two-cycle; `t = (1,1)` then
means average runs `(2,1)`. Equal 2-spectra are therefore possible, e.g.
`S = 001`, `T = 000101` at `L = 2` (both primitive, `T` not
singleton-fibre at `L = 2`). This is where the `g = 3` case escapes the
`g = 2` argument.

## 9. Evidence

Run `python3 docs/research/verify_506_nstar5_cross_length.py` (standard
library only, about one minute). It checks, exactly where possible:

* the channel decomposition and `1/56 = (1-lambda)/(4 lambda)`;
* Lemma 3.1 in arithmetic form over all binary compositions with
  `h, h' <= 30` and all ternary compositions with `h, h' <= 12`;
* Lemma 3.2 on explicit pairs by computing `A` at level `k*-1`;
* Proposition 4.1 on the one-`C` pair (exact rational read laws);
* Proposition 5.2 on explicit proportional pairs (exact read laws, float
  log), including `S = 000111`, `T = 00001111`;
* the Section 6 witness exactly: `D_2`, `||D_2||_1 = 1/6`, `2/h' = 1/4`,
  `KL = 0.0136555... < 0.0237136...`, and the corrected bound;
* the census minima of Section 8.1 for `L = 2, 3`, `h' <= 8`;
* the one-`C` ratio table of Section 8.2 for `L <= 16`;
* the run-count argument of Section 8.3 for binary `h, h' <= 16`;
* the domain-wall ratios of Section 8.4 for `L = 2, 3, 4`.

These are finite checks of identities and small cases. They do not prove
`(US)`.

## 10. Failed approaches and limitations

* **The affinity bridge.** Invalid (Section 5.2); it also invalidates the
  same-length `nstar4` Theorem A for `k* >= 3` and its Proposition E.
* **`k*`-marginal with `lambda^{2k*}`.** The `l1` bound `2/h'` is false for
  `h ∤ h'`; the true lattice is `g/(h h')`, and the support bound gives
  `4g/(h h')`.
* **Uniform `1/h^2` for cross-length pairs.** False in general: the
  one-`C` pair has `KL = Theta(L/h^4)`, far below `1/h^2` when `L << h^2`.
* **A counterexample family.** The closest proportional families found
  have ratios growing with `L`; no pair with `KL = o(L/B^4)` was found.
  The exact `KL` for large `L` is out of computational reach (`4^L` reads),
  so the search is finite evidence.

## Ledger

* **Question.** For all cross-length class pairs, is
  `KL(q_S||q_T) >= c L/B^4` uniformly in `L >= 2`? Prove it, refute it, or
  give the strongest uniform bound and the exact missed class.
* **Result.** No proof of `(US)` and no counterexample. Proved:
  `g >= 2` for primitive proportional cross-length pairs; `|A| >= 2`;
  `KL >= 2 lambda^2/(h^2h'^2)` for non-proportional pairs;
  `KL >= 8 lambda^4 g^2/(h^2h'^2)` for proportional pairs with `k* = 2`
  (containing the audited `8 lambda^4/h'^2` when `h | h'` and improving
  `h ∤ h'` 16-fold); and `KL >= 8(28/31)^{2L} g^2/(h^2h'^2)` in general.
  No uniform `B^-4` bound is proved for proportional pairs with `k* >= 3`.
  The unqualified `2 lambda^4/h'^2` is false: `S = 000111`,
  `T = 00001111`, `L = 2` has exact `KL = 0.01366 < 0.02371`.
* **Epistemic class.** Analytical partial results plus exact finite
  computations; the uniform `L/B^4` question is explicitly open.
* **Assumptions.** `eps = 1/20`; primitive circular singleton-fibre
  truths; `L <= h < h' <= B`; common read length `L`.
* **Evidence.** `verify_506_nstar5_cross_length.py`; the census tables.
* **Failed approaches.** The affinity bridge; the `2/h'` lattice bound;
  uniform `1/h^2`; exponential-decay counterexample families.
* **Recommended next packet.** Decide the proportional `k* >= 3` case:
  either prove `KL >= c L/B^4` for the few-letter, run-scaled pairs of
  Section 7 (first open case `g = 3`, `d = (2,1)`), or find a family with
  `KL = o(L/B^4)`. An argument must avoid pushing lower bounds through
  read-side averaging, as the audit notes.
* **Branch and commit.** `research/506-s49-nstar5-20261211`, commit
  recorded in the branch history; base `origin/optimal-noisy` at
  `8739876`.
