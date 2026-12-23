# X10 O7 orient: the reversal boundary for interaction statistics, the antipodal endpoint obstruction, and antisymmetric mean-blindness at ZC

Status: **research note, new partial result (boundary lemmas and one concrete
candidate obstruction); independently audited in
[x10-o7-orient-506-review.md](x10-o7-orient-506-review.md) (PASS with repairs
R-O7OR-1--R-O7OR-6). O7 stays OPEN and E27
keeps its label; no milestone completion is claimed.** Session 50, 2026-12-23,
branch `research/506-s50-o7orient-20261223`, based on `origin/optimal-noisy`
(`54866458`). It takes the next packet recommended by the merged o7agg audit
(R-O7AG-1--R-O7AG-5): after the reversal boundary for *per-read aggregates* of
reversal-invariant features was proved, construct or delimit an
**orientation-sensitive** or **read-read-interaction** candidate. The results
are: (1) the exact reversal boundary for *arbitrary* read statistics, with the
exact mean identities for per-read and second-order statistics (Theorem 1);
(2) the interaction-kernel decomposition, which obstructs the pairwise
collision statistic and its kin on the audited reversal family (Theorem 2);
(3) an **antipodal endpoint obstruction**: at even `h` and `L = h/2+1` the
ordered endpoint marginals of `x` and `reverse(x)` agree identically, so the
**ordered endpoint aggregate** - the concrete orientation-sensitive candidate -
cannot be a shared `(P-sound)` certificate, although it separates the ZC pair
(Theorem 3, Proposition 5); (4) **antisymmetric mean-blindness at ZC**: the ZC
read-law difference is invariant under read reversal, so every
orientation-odd per-read feature and every endpoint-based antisymmetric
interaction kernel has zero mean difference there (Theorem 4). The synthesis
(§6) is a boundary: a surviving shared candidate must be orientation-odd
somewhere, orientation-even somewhere, and must use coordinates beyond the
endpoint pair. Exactly `epsilon = 1/20` symmetric substitution; no Lean; no
manuscript change.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No other noise rate is considered.

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md);
Definition P/V in [composition3-promise-506.md](composition3-promise-506.md)
§3.2 (audited) and the shared verifier interface in
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(audited with its listed open points).

Sources read (repaired/audited forms, on `origin/optimal-noisy`): the scope
lock above; the O7/E27 entry; [x10-o7-agg-506.md](x10-o7-agg-506.md) and
[x10-o7-agg-506-review.md](x10-o7-agg-506-review.md) (R-O7AG-1--R-O7AG-5:
ZC exact endpoint structure, the endpoint separation, the reversal boundary);
[x10-o7-off-506.md](x10-o7-off-506.md) and
[x10-o7-off-506-review.md](x10-o7-off-506-review.md) (R-O7OF-1--R-O7OF-4,
`W_r(g)`-projection obstruction); [x10-o7-proj-506.md](x10-o7-proj-506.md)
and [x10-o7-proj-506-review.md](x10-o7-proj-506-review.md) (R-O7PR-1,
`T(g)`-projection obstruction); [x10-o7-sep-506.md](x10-o7-sep-506.md) and
[x10-o7-sep-506-review.md](x10-o7-sep-506-review.md) (R-O7SEP-1--R-O7SEP-4,
ZC family, Lemma SEP refuted); [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md)
§0 (Theorem R, Corollary R1, the reflection identity);
[psound-wide-506.md](psound-wide-506.md) (two-run pair (J5), Lemma Upoly);
[psound-lag-506.md](psound-lag-506.md) as **unaudited related context only**
(the span-`L-1` pair-marginal phenomenon at `L = 4`); nothing is imported from
it. No `BTAG`, Lemma SEP, fixed-order/sub-`L/8`, `T(g)`- or
`W_r(g)`-projection retry is made.

Companion finite verifier:
[verify_506_x10_o7_orient.py](verify_506_x10_o7_orient.py) (standard library
only; integers and `Fraction`s; no randomness; no floating point in any
decision; no substring tests; own code). Default run:
`OK (x10-o7-orient-506, 149962 checks)`; `--mutate` adds five semantic
mutation checks: `OK (x10-o7-orient-506, 149967 checks, mutations included)`.
About 4 s, a few tens of MB.

Labels: **proved here**, **imported audited** (named note with an independent
PASS audit, at that scope), **imported standard**, **verified finite** (exact
bounded computation; listed instances only), **computed exact**, **open**,
**boundary/obstruction**.

## 0. Result

Setting: `Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`p_x(w) = D_w(x)/|x|` the normalised length-`L` window spectrum of the circular
word `x`, `q_x = K^{tensor L} p_x`, `T(x) = supp(p_x)`, `h = |S|`, `m = |g|`.
A read is `y in Sigma^L`, `rev(y) = y_{L-1} ... y_0`, a sample is
`Y = (Y_1,...,Y_n)` and `rev(Y) = (rev(Y_1),...,rev(Y_n))`. `C_506(L)` is the
truth class of the scope lock (primitive circular words whose own-length
`L`-spectrum fibre is a singleton rotation class). `N*` is the minimax
requirement. `(PV)` is the pairwise reading of Definition P (imported
audited): for a fixed candidate `g` and truth `S`, `(P-complete)` requires
`Pr_g[V accepts g] >= 1-alpha` and `(P-sound)` against `S` requires
`Pr_S[V accepts g] <= alpha` at the relevant error level.

1. **Theorem 1 (reversal boundary, arbitrary statistics; proved here).** Let
   `x` be circular and `x'` a rotation of `rev(x)`. Every statistic
   `F` of the sample with `F(rev Y) = F(Y)` for every `Y` has the same law
   under `x` and under `x'`. The exact mean identities are
   `E_x[sum_i phi(Y_i)] - E_{x'}[sum_i phi(Y_i)] = n sum_y q_x(y) (phi(y) - phi(rev y))`
   for a per-read feature and Theorem 2 for a second-order one. Hence the
   reversal family obstructs every reversal-invariant statistic, and a
   candidate that survives it must be orientation-sensitive: everything such
   a statistic can see is carried by its orientation-odd part.

2. **Theorem 2 (interaction-kernel decomposition and obstruction; proved
   here).** For a symmetric kernel `f` and
   `F = sum_{i<j} f(Y_i,Y_j)`,
   `E_x[F] - E_{x'}[F] = 2 C(n,2) sum_{y,z} q_x(y) q_x(z) f_a(y,z)` with
   `f_a = (f - f o (rev x rev))/2`. If `f(rev y, rev z) = f(y,z)` then `F` is
   blind on the family. This obstructs the **pairwise collision statistic**
   `f = 1{y=z}` and the Hamming-distance histogram, shared `k`-mer counts and
   reverse-pair counts as shared certificates. The collision statistic still
   has a nonzero ZC mean gap (exact `P2(S) < P2(g)` at `L = 2..5`, computed
   exact): passing ZC certifies nothing.

3. **Theorem 3 (antipodal endpoint obstruction; proved here, instances
   verified finite).** Let `h` be even, `L = h/2+1`, `x` circular of length
   `h`, `x' = rev(x)`. The distance-`h/2` pair counts of `x` are symmetric
   (`n_{ab} = n_{ba}`), so the ordered endpoint marginal
   `P_x(a,b) = Pr_{Y~q_x}[Y_0=a, Y_{L-1}=b]` is symmetric, and the ordered
   endpoint-pair multisets of `x` and `x'` coincide. Consequently every
   verifier whose acceptance depends only on the ordered (or unordered)
   endpoint counts and `n` - in particular the **ordered endpoint aggregate**,
   the concrete orientation-sensitive candidate - satisfies
   `Pr_x[V(x')] = Pr_{x'}[V(x')]` and cannot be `(P-complete)` for `x'` and
   `(P-sound)` against `x` at error level `1/4`. In-class instances:
   `h = 6, L = 4, x = AAAACG` and `h = 8, L = 5, x = AAAAAACG` (singleton fibre,
   primitive, `rev(x)` not a rotation).

4. **Theorem 4 (antisymmetric mean-blindness at ZC; proved here).** For the
   ZC pair `S = A^{L+5}C`, `g = A^{L+12} C A^{L-2} C` and `D = q_S - q_g`, one
   has `D(rev y) = D(y)` for every read. Hence every antisymmetric per-read
   feature (`phi(rev y) = -phi(y)`) has `E_S[phi] = E_g[phi]`, and every
   endpoint-based antisymmetric interaction kernel has zero ZC mean
   difference. The ordered endpoint marginals of both `q_g` and `q_S` are
   symmetric. So the ZC stress test forces an orientation-even component.

5. **Synthesis (§6).** The ruled-out regions are: reversal-invariant
   statistics on the reversal family (Theorems 1, 2); endpoint-based
   statistics of any orientation and any order on the antipodal family
   (Theorem 3); orientation-odd per-read features and endpoint-based
   antisymmetric kernels at ZC (Theorem 4). A surviving shared candidate must
   therefore (i) be orientation-odd somewhere, (ii) be orientation-even
   somewhere, (iii) use coordinates beyond the endpoint pair.

6. **Not done.** No shared certificate is constructed, no uniform `B`-scaled
   separation lemma is proved, and O7/E27 remain **OPEN**.

## 1. Setting and imports

As in [x10-o7-agg-506.md](x10-o7-agg-506.md) §1. Imported audited facts at
their cited scope:

- **(R)** The reversal pushforward: for every circular `x` and read `y`,
  `q_{rev x}(y) = q_x(rev y)` (o7agg Lemma 3, audited; the same identity is
  the reflection identity of [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md)
  §0 at the full window shape `J = [0,L-1]`).
- **(ZC)** Theorem ZC / Remark ZC-1 of [x10-o7-sep-506.md](x10-o7-sep-506.md),
  audited (R-O7SEP-1--R-O7SEP-4): for every integer `C_0 >= 1` a sufficient
  `L >= 19362` exists, and `L = 19362` is exact for every `C_0 <= 10^12`
  (R-O7OR-3, 2026-12-23: the audited pin at `L = 19362` is `C_0 <= 10^12`,
  not every `C_0`), with
  `m = 2L+12`, `B = m`, `n = C_0 4 m^4 (m+3)`, `u = 3`,
  `S = A^{L+5}C`, `g = A^{L+12} C A^{L-2} C`, and the ZC hypotheses hold
  (`S,g in C_506(L)`, `g` not a rotation of `S`, `h = |S| <= B`,
  `n >= C_0 N*(B,L,1/8)`).
- **(J5)** [psound-wide-506.md](psound-wide-506.md) §4.2, audited: the
  two-run pair `S_L, g_L` is in `C_506(L)` for `L >= 10` and `g_L` is not a
  rotation of `S_L`.
- **(PV)** Definition P/V interface of
  [composition3-promise-506.md](composition3-promise-506.md) §3.2 and
  [shared-verify-composition-506.md](shared-verify-composition-506.md) in its
  pairwise consequence, as quoted in §0.
- **(ZC-T1)** Theorem 1 of o7agg, audited: for the ZC pair,
  `q_S - q_g = (98/(225h)) alpha^{(x)(L-2)} (x) (delta_C-delta_A) (x) (delta_A-delta_C)`
  with `alpha = K(.|A)`, and the endpoint marginal
  `P_g(a,b) = (1/m)[(m-3) alpha_a alpha_b + alpha_a gamma_b + gamma_a gamma_b + gamma_a alpha_b]`,
  `P_S = P_g + (98/(225h)) (delta_C-delta_A)(a)(delta_A-delta_C)(b)`.
- **(ZC-T2)** Theorem 2 of o7agg, audited: the unordered endpoint aggregate
  separates the ZC pair at the pinned instance (both errors `<= 2^-95`).

Imported standard: the expansion `K(a|z) = 1/60 + (14/15) 1{z=a}` for
`a, z in Sigma`; Bernstein's and Chernoff's inequalities as used in o7agg
Theorem 2.

## 2. The reversal action and the exact boundary

**Definition 1 (reversal of a sample).** `rev(y) = y_{L-1} ... y_0` and
`rev(Y) = (rev(Y_1),...,rev(Y_n))`; reversal is an involution and acts
coordinatewise on `Sigma^L`.

**Theorem 1 (reversal boundary; proved here).** *Let `x` be circular with
`h >= L` and `x'` a rotation of `rev(x)`.*

*(a) If a statistic `F` of the sample satisfies `F(rev Y) = F(Y)` for every
`Y`, then `F` has the same law under `q_x^{(x)n}` and under
`q_{x'}^{(x)n}`.*

*(b) For a per-read aggregate `T = sum_{i=1}^n phi(Y_i)`,*

```
E_x[T] - E_{x'}[T] = n sum_y q_x(y) (phi(y) - phi(rev y)) .
```

*(c) For the second-order statistic of Theorem 2 the identity there holds.*

*Proof.* (a) By (R) and rotation invariance of `q`, `q_{x'}` is the
pushforward of `q_x` by `rev`. Hence `rev(Y)` has law `q_x^{(x)n}` when
`Y ~ q_{x'}^{(x)n}`, and `F(rev Y) = F(Y)` gives, for every bounded test
function `psi`,
`E_{x'}[psi(F(Y))] = E_x[psi(F(rev Y))] = E_x[psi(F(Y))]`,
hence equal laws. (b) is the
expansion `sum_y q_{x'}(y) phi(y) = sum_y q_x(rev y) phi(y)
= sum_y q_x(y) phi(rev y)`. (c) is Theorem 2. `[]`

**Remark 2.1 (the family is in class).** At `h = L` every primitive word lies
in `C_506(L)` (its own-length fibre is the rotation class) and `rev(x)` is in
`C_506(L)` whenever `x` is, because the `L`-spectrum fibre of `rev(x)` is the
reversal of that of `x`. The explicit o7agg family `x = ACAG A^{L-4}`,
`x' = GAC A^{L-3}` (`L >= 5`, both primitive, non-rotation) is an instance
(imported audited). So the blindness statements below are blindness on
in-class non-rotation pairs, and the `(P-complete)`/`(P-sound)` consequences
are at the scope-lock benchmark via `(PV)`.

## 3. Read-read interactions

**Definition 2 (second-order interaction statistic).** For a kernel
`f : Sigma^L x Sigma^L -> R` and a sample `Y`,
`F_f(Y) = sum_{1 <= i < j <= n} f(Y_i,Y_j)`.

**Theorem 2 (interaction decomposition; proved here).** *Let `f_s` be the
symmetric part of `f`, `f_a = (f - f o (rev x rev))/2`, and `F = F_{f_s}`.
Then*

```
E_x[F] - E_{x'}[F] = 2 C(n,2) sum_{y,z} q_x(y) q_x(z) f_a(y,z) .
```

*In particular, if `f(rev y, rev z) = f(y,z)` for all `y,z`, then `F` is
blind on the pair `(x,x')` - indeed `F` is invariant under the diagonal
reversal, so Theorem 1(a) applies to its full law.*

*Proof.* Since `F` depends on `f` only through `f_s`, expand
`E_x[F] = C(n,2) sum_{y,z} q_x(y)q_x(z)f_s(y,z)`; under `x'` each `q_x` is
replaced by its reversal pushforward, i.e. the integrand by
`f_s(rev y, rev z)`. The difference is
`C(n,2) sum q_x(y)q_x(z)[f_s(y,z) - f_s(rev y,rev z)]
= 2 C(n,2) sum q_x q_x f_a`. `[]`

**Corollary 3 (concrete interaction candidates obstructed; proved here).**
Each of the following kernels satisfies `f(rev y, rev z) = f(y,z)`, so the
corresponding statistic is blind on every reversal pair and cannot be a
shared `(P-sound)+(P-complete)` certificate:

- pairwise collision `f(y,z) = 1{y = z}` (`O(nL)` time by hashing);
- Hamming-distance histogram `f(y,z) = 1{d(y,z) = j}`;
- shared `k`-mer counts between two reads;
- reverse-pair count `f(y,z) = 1{y = rev z}`.

*Proof.* `d(rev y, rev z) = d(y,z)`, equality is preserved by reversal, and
`y = rev z` iff `rev y = z`. `[]`

**Remark 3.1 (ZC stress test passes, so ZC certifies nothing).** For the ZC
pair at `L = 2..5` the collision second moment `P2(x) = sum_y q_x(y)^2`
satisfies `P2(S) < P2(g)` exactly (computed exact in the verifier: the
differences are `-2401/40500`, `-39318776/922640625`,
`-2682716533/85429687500`, `-61010816986/2584248046875`), so the collision
statistic has a nonzero ZC mean gap, while Corollary 3 makes it exactly blind
on the reversal family. A statistic can pass ZC and still be useless; the ZC
pair alone certifies no candidate (as o7agg Result item 4 already states).

## 4. The antipodal endpoint obstruction

**Theorem 3 (antipodal endpoint blindness; proved here).** *Let `h` be even,
`d = h/2`, `L = d+1`, `x` a circular word of length `h` and `x' = rev(x)`.
Then:*

*(i) `n_{ab} = n_{ba}` for all `a,b`, where `n_{ab} = #{i in Z_h : x_i = a, x_{i+d} = b}`;*

*(ii) the ordered endpoint marginal is symmetric,
`P_x(a,b) = P_x(b,a)`, and equals `P_{x'}(a,b)` for all `a,b`;*

*(iii) the ordered endpoint-pair multiset of `x` equals that of `x'`.*

*Consequently, for every verifier `V` whose acceptance of candidate `g`
depends on the sample only through `(N_{(a,b)}(Y))_{(a,b) in Sigma^2}` and
`n` (ordered or unordered endpoint counts),*

```
Pr_x[V(x') accepts] = Pr_{x'}[V(x') accepts] ,
```

*so `V` cannot be `(P-complete)` for the candidate `x'` and `(P-sound)`
against the truth `x` at error level `1/4`.*

*Proof.* (i) The map `i -> i+d` is a bijection of `Z_h` with inverse itself
(`2d = h`), so `n_{ab} = #{i : x_i = a, x_{i+d} = b}
= #{j : x_{j-d} = a, x_j = b} = #{j : x_j = b, x_{j+d} = a} = n_{ba}`.
(ii) With `c = 1/60`, `dm = 14/15` and `K(a|z) = c + dm 1{z=a}`,

```
h P_x(a,b) = sum_i K(a|x_i) K(b|x_{i+d})
           = h c^2 + c dm (cnt_a + cnt_b) + dm^2 n_{ab} ,
```

which is symmetric in `a,b` by (i); and `x'` has the same letter counts and
`n_{ab}(x') = n_{ba}(x)`, so `P_{x'}(a,b) = P_x(b,a) = P_x(a,b)`.
(iii) The endpoint-pair multiset of `x'` is
`{(x'_{i},x'_{i+d})} = {(x_{-1-i}, x_{-1-i+d})} = {(x_j, x_{j-d})} = {(x_{j+d}, x_j)}`,
the transpose of that of `x`, which by (i) is the same multiset.
The consequence: the sample law's endpoint marginal is the same under `x`
and `x'`, so any function of the endpoint counts has equal law; by `(PV)`,
`(P-complete)` at `x'` and `(P-sound)` against `x` would need
`3/4 <= Pr_{x'}[V(x')] = Pr_x[V(x')] <= 1/4`. `[]`

**Remark 4.1 (in-class instances; verified finite).** At `(h,L) = (6,4)` and
`(8,5)` the word `x = A^{h-2} C G` is primitive and `rev(x)` is not a
rotation; by exhaustive grouping of all length-`h` words by their `L`-window
multiset its fibre is exactly its rotation class of size `h`, so
`x, rev(x) in C_506(L)`. Both endpoint marginals are exactly symmetric and
equal. This is an in-class non-rotation pair for which the ordered endpoint
aggregate is blind.

**Remark 4.2 (antipodal unions).** The proof uses only that `J = {0,d}` is
invariant under `j -> -j` up to translation. More generally, if `J` is a
union of antipodal pairs `{a, a+d}`, then the `J`-marginal of `x` equals that
of `x'` as multisets of tuples, modulo reversing each tuple, and the multiset
of `J`-tuples is itself invariant under swapping inside each antipodal pair
(the tuple at index `i+d` is the tuple at `i` with every pair swapped). So
any function of the multiset of `J`-values that ignores the order inside the
tuple is blind as well. I do not use this below.

**Remark 4.3 (why the endpoint aggregate is the natural candidate).** It is
the concrete orientation-sensitive aggregate recommended after o7agg: the
ordered pair `(Y_0,Y_{L-1})` is not a reversal-invariant feature, it is
`O(nL)` computable (two letters per read after `O(m)` preprocessing), every
ordered cell has mass in `[1/3600, (19/20)^2]` under every read law (o7agg
Lemma 1, audited), and it is not a `W_r(g)`-projection when `W_r(g)` is not
all of `Sigma^L` **and** the complement of `W_r(g)` contains two words with
different unordered endpoint pairs (o7agg Lemma 2, repaired R-O7AG-3; the
complement condition is necessary - at `L = 2`, `g = ACG`, `r = 1`,
`W_1(g) = Sigma^2 \ {TT}`, so the `W_1` counts determine the sample and the
endpoint statistic *is* a `W_1`-projection; R-O7OR-1, 2026-12-23). Theorem 3
is therefore an obstruction for exactly this candidate, not for a straw man.

## 5. Antisymmetric mean-blindness at ZC

**Theorem 4 (antisymmetric blindness at the ZC pair; proved here).** *Let
`S = A^{L+5}C`, `g = A^{L+12} C A^{L-2} C`, `D = q_S - q_g`.*

*(i) `D(rev y) = D(y)` for every read `y`.*

*(ii) For every `phi` with `phi(rev y) = -phi(y)`:
`sum_y D(y) phi(y) = 0`, i.e. `E_S[phi(Y_1)] = E_g[phi(Y_1)]`.*

*(iii) For every kernel `f` with `f(rev y, rev z) = -f(y,z)` that depends only on
the endpoint pairs of `y` and `z`: `E_S[F_f] = E_g[F_f]`.*

*(iv) The ordered endpoint marginals `P_g` and `P_S` are symmetric.*

*Proof.* (i) By `(ZC-T1)`,
`D = (98/(225h)) alpha^{(x)(L-2)} (x) (delta_C-delta_A) (x) (delta_A-delta_C)`.
The middle factor is invariant under any permutation of its coordinates, and
the endpoint factor `(delta_C-delta_A) (x) (delta_A-delta_C)` is invariant
under swapping the two factors, which is exactly what read reversal does.

(ii) `sum_y D(y)phi(y) = sum_y D(rev y)phi(y) = sum_z D(z) phi(rev z) = -sum_z D(z)phi(z)`.

(iii) `F_f = F_{f_s}` for the symmetric part `f_s`, so by the expansion behind
Theorem 2,
`E_S[F]-E_g[F] = 2C(n,2) sum D(y) q_g(z) f_s(y,z)
+ C(n,2) sum D(y)D(z) f_s(y,z)` (R-O7OR-2, 2026-12-23: the display is for
`f_s`, not `f`; the statement is unchanged). The second sum is zero because
`D (x) D` is invariant under joint reversal and `f_s` is antisymmetric.
For the first sum,
write `D(y) = d(y_0,y_{L-1}) alpha^{(x)(L-2)}(y_{1..L-2})` with `d(a,b) = (98/(225h))(delta_C-delta_A)(a)(delta_A-delta_C)(b)` symmetric (by
(i), or directly), and `A_g(y) = sum_z q_g(z) f_s(y,z)`, which for endpoint-based
`f_s` depends only on `(y_0,y_{L-1})`. Since `f_s` is antisymmetric under joint
reversal and `P_g` is symmetric (o7agg's exact marginal, `(ZC-T1)`),
`A_g(b,a) = -A_g(a,b)`; and `sum_{y_{1..L-2}} alpha^{(x)(L-2)} = 1`, so the
first sum is `sum_{a,b} d(a,b) A_g(a,b) = 0`.

(iv) `P_g` is o7agg's symmetric closed form, and `P_S = P_g + d` with `d`
symmetric. `[]`

**Corollary 5 (antipodal and antisymmetric boundaries do not overlap).** The
ordered endpoint aggregate of Remark 4.3 is orientation-sensitive, so
Theorem 4 does not obstruct it; Theorem 3 does. Conversely an orientation-odd
per-read feature is outside Theorem 1's reversal-invariant class and, if it
is not endpoint-only, also outside Theorem 3's endpoint family, but it is
mean-blind at ZC by Theorem 4 (R-O7OR-4, 2026-12-23: Theorem 3 obstructs
endpoint-based statistics of *any* orientation, so "survives Theorem 3's
family" must be read as "is not endpoint-based"). The two obstructions are
genuinely different, and neither implies the other.

## 6. Boundary synthesis

What is ruled out, where, and by which statement:

```
 statistic family                                    family                 verdict
 --------------------------------------------------- ---------------------- ---------------------------
 per-read aggregate of a reversal-invariant feature  reversal (x, rev x)    blind [o7agg Thm 3]
 interaction with jointly reversal-invariant kernel  reversal               blind (Thm 2)
 endpoint-based aggregate, any orientation, any     antipodal (h even,     blind (Thm 3)
 function of the endpoint counts                    L = h/2+1)
 antisymmetric per-read feature                      ZC pair                mean-blind (Thm 4)
 endpoint-based antisymmetric interaction kernel     ZC pair                mean-blind (Thm 4)
 ordered endpoint aggregate                          ZC pair                separates (o7agg Thm 2
                                                                           chain, Prop. below)
 ordered endpoint aggregate                          antipodal              blind (Thm 3)
```

**Proposition 5 (the ordered endpoint aggregate separates ZC; proved here by
the o7agg chain).** The ordered 16-cell aggregate
`|N_{(a,b)}/n - P_g(a,b)| <= P_g(a,b)/20` for every ordered pair satisfies,
at the pinned instance `L = 19362`, `n = C_0 4 m^4 (m+3)`, `C_0 >= 1`,
`Pr_g[accept] >= 1 - 2^-95` and `Pr_S[accept] <= 2^-95`.

*Proof.* Completeness: under `g`, each ordered cell is a `[0,1]`-valued average
with mean `P_g(a,b)`, `P_g(a,b) >= 1/3600` (o7agg Lemma 1, audited), so
Bernstein gives `2 exp(-3nP/2440)` per cell and the union over 16 cells is
`32 exp(-3n/(2440*3600)) = 32 exp(-n/2928000)`, which is o7agg's display.
Soundness: acceptance forces `N_{(C,C)}/n >= (19/20)P_g(C,C) = a`, and under
`S` the mean is `p = P_S(C,C) = P_g(C,C) - 98/(225h) < a`; the Chernoff bound
`exp(-n p (z-1)^2/(2z))`, `z = a/p`, is at least `10^14` in the exponent at
`n = 4m^4(m+3)` (exact pin in the verifier), giving `2^-95`. `[]`

So the ZC stress test is passed by the very candidate that Theorem 3 rules
out: ZC separation is necessary, not sufficient.

## 7. What this does not give

No shared `(P-sound)` certificate is constructed; no `B`-scaled separation
lemma uniform over all truths and all wrong candidates is proved. Theorems 3
and 4 are boundary statements for named statistic families, not lower bounds
for the benchmark. The antipodal family obstructs endpoint-based statistics
only: the full read laws of `x` and `rev(x)` are not forced to agree (they
differ at the instances `(6,4)` and `(8,5)` of Remark 4.1, and coincide at
`h = 4`, `L = 3`, `x = ACAG`, where `rev(x)` is a rotation), so a statistic
using interior coordinates can still separate them when they differ
(R-O7OR-6, 2026-12-23). The antisymmetric
blindness at ZC is a mean statement, not a full-law statement. `(O3)`,
Lemma W in general, `(H-cov)`, `(6.1)` for `L >= 601`, the pair form and
O7/E27 remain **OPEN**. No lower bound, no milestone completion, and no noise
rate other than `1/20` is considered.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o7_orient.py` (exact, own code):

- `[A]` antipodal symmetry, exhaustive at `h = 4, 6, 8`: for every circular
  word `x`, `n_{ab} = n_{ba}` at distance `h/2` and the ordered endpoint-pair
  multiset equals that of `rev(x)`; a nonzero off-diagonal count pair is
  pinned; the endpoint marginal is symmetric and equals the exact closed
  form `h c^2 + c dm (cnt_a+cnt_b) + dm^2 n_{ab}`
  (all words at `h = 4, 6`, a deterministic sample at `h = 8`); and the
  sensitivity check that `d = h/2+1` breaks the symmetry at `h = 6`.
- `[B]` in-class instances: at `(h,L) = (6,4)` and `(8,5)`, exhaustive
  grouping of all length-`h` words by `L`-window multiset; `x = A^{h-2}CG`
  has a fibre of size `h` equal to its rotation class, is primitive,
  `rev(x)` is not a rotation, the two endpoint marginals coincide, and the
  full read laws differ.
- `[C]` ZC pair at `L = 2..5`: `D` is invariant under read reversal for every
  read, `sum D = 0`, five antisymmetrised features have `sum D phi = 0`, and
  the ordered endpoint marginals of `q_g` and `q_S` are symmetric.
- `[D]` interactions at `L = 2,3` for several `x`: the collision kernel has
  equal mean under `x` and `rev(x)`; an antisymmetric kernel flips sign;
  the exact identity `E_x[f]-E_{x'}[f] = 2 sum q q f_a` holds; and at the ZC
  pair (`L = 2,3,4`) an endpoint-based antisymmetric kernel has zero mean
  difference.
- `[E]` (`--mutate` only) five semantic mutation checks: the wrong distance
  `h/2+1`, the induced marginal asymmetry, a non-reversal-invariant kernel,
  a non-antisymmetric kernel, and a wrong difference vector are each
  detected.

Peak memory is a few tens of MB and the default run is about 4 s.

## Ledger

**Question.** After the merged o7agg boundary (reversal-invariant per-read
aggregates are not sufficient), deliver the smallest decisive step for one
concrete orientation-sensitive or read-read-interaction statistic computable
in `O(nL)`: a separation at `C N*` on an explicit in-class family, a certified
obstruction, or a sharp boundary - at exactly `epsilon = 1/20`, without
retrying `BTAG`, Lemma SEP, fixed-order/sub-`L/8`, `T(g)`- or
`W_r(g)`-projections or the ruled-out reversal-invariant per-read aggregates.

**Result.** (i) The exact reversal boundary for arbitrary statistics, with
the per-read and second-order mean identities (Theorem 1). (ii) The
interaction-kernel decomposition; the collision, Hamming-histogram, shared
`k`-mer and reverse-pair statistics are blind on the reversal family
(Theorem 2, Corollary 3), while the collision statistic has a nonzero ZC
mean gap (Remark 3.1). (iii) The antipodal endpoint obstruction: at even `h`
and `L = h/2+1` every endpoint-based verifier, ordered included, is blind on
the in-class non-rotation pair `(x, rev(x))`; the ordered endpoint aggregate
is therefore ruled out as a shared certificate although it separates ZC
(Theorem 3, Proposition 5). (iv) Antisymmetric mean-blindness at ZC for
per-read features and endpoint-based interaction kernels (Theorem 4). O7/E27
remain **OPEN**.

**Epistemic class.** Proved here: Theorems 1-4, Corollary 3, Proposition 5,
Remarks 2.1, 3.1, 4.1-4.3 (elementary combinatorics, the channel's tensor
structure, Bernstein and Chernoff). Imported audited: (R), (ZC), (J5), (PV),
(ZC-T1), (ZC-T2). Verified finite: the exhaustive antipodal checks at
`h = 4,6,8`, the in-class census at `(6,4)` and `(8,5)`, the ZC identities at
`L = 2..5`, the interaction identities at small `L`, the mutation checks.
Computed exact: the `P2` gaps of Remark 3.1 and the ZC pins of Proposition 5.
Open: the uniform `B`-scaled separation lemma, the shared certificate, O7.

**Assumptions.** The scope lock of issue #506 milestone 2 at exactly
`epsilon = 1/20`; the ZC family and its audited scope membership;
Definition P/V; the repaired forms of the cited notes; no new
axiom/sorry/admit.

**Evidence.** This note; `verify_506_x10_o7_orient.py` (`149962` checks
default, `149967` with mutations, about 4 s, a few tens of MB); the audited
sources named in §1.

**Failed approaches.** Reversal-invariant per-read aggregates (o7agg, not
retried). The `T(g)`-projection (o7proj), the `W_r(g)`-projection (o7off),
`BTAG`/Lemma SEP (o7sep), fixed-order and sub-`L/8` families: all ruled out
at their scope and not retried. Within this packet: a `C N*` separation for
the antisymmetric endpoint statistic at `B = h = L` is not proved - the known
lower bound `N* >= c_= L(t+ln L)` leaves its signal-to-noise vanishing
(`mu = 196/(225L)`, bounded variance), so it would need a larger `N*` lower
bound; this is recorded, not claimed.

**Recommended next packet.** An independent audit of this note; then a
candidate using interior coordinates (not endpoint-only) with both an
orientation-odd and an orientation-even component, e.g. a mixed ordered
`r`-mer aggregate at the antipodal family, checking membership of the
antipodal pair for all even `h`, or a proved singleton-fibre family for
`A^{h-2}CG`; and the quantitative question whether any orientation-odd
statistic can separate the reversal family at `C N*` at the `B = L` scale.

**Branch and commit.** `research/506-s50-o7orient-20261223`, based on
`origin/optimal-noisy` (`54866458`). No gap-map NOTE is added by the packet
(O7/E27 are unchanged); the independent audit
[x10-o7-orient-506-review.md](x10-o7-orient-506-review.md) adds an
AUDIT-STATUS to the O7/E27 entry without changing its label.
