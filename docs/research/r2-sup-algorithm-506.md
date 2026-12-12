# `(SUP)` as stated is false on `R2_open`: superpolynomial support size (#506 milestone 2, `X8'`)

Status: **research note, refutation of `(SUP)` in its stated form
(Goal C of the packet); `(SUP')` below is a proposed weaker specification,
not a theorem. Session 50, 2026-12-12, branch
`research/506-s50-supalg-20261212`, based on `origin/optimal-noisy`.
Exactly `epsilon = 1/20` symmetric substitution throughout; no other noise
rate is considered. No Lean, no manuscript change, no milestone completion.
**`X8'`, `(PSOUND)`, `(SUP')` and milestone 2 remain open.**

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check:
[`verify_506_r2_sup_algorithm.py`](verify_506_r2_sup_algorithm.py)
(standard library only; exact `int`/`Fraction` arithmetic, no floating point
in any assertion, no randomness; exhaustive enumeration in Blocks D/E).
It checks finite instances and arithmetic only; the universal statements are
the arguments in the text. Finite computations are evidence only.

## 0. Verdicts

The packet asks, in order of preference: (A) prove `(SUP)` on all of
`R2_open`; (B) prove it on an explicit subclass with an exact obstruction
for the rest; (C) refute `(SUP)` in the stated form by an explicit family
and say what weaker form the composition could use.

| # | Packet item | Verdict |
|---|---|---|
| A | `(SUP)` on all of `R2_open`, explicit constants | **FALSE as stated** (Theorem 3.4): the clause `|Ahat| = poly(L)` is incompatible with `A subseteq Ahat` on `R2_open` truths whose support has superpolynomial size. No procedure of any runtime can satisfy the stated form. |
| B | `(SUP)` on an explicit subclass of `R2_open` | **Not claimed.** The audited `W_band`/`H_gamma3` branches already cover their classes in `O(nL)` (imported, Sec. 1.2); inside `R2_open` no subclass proof is given here, and the size obstruction of Sec. 3 applies exactly when `|A| > P(L)` for the procedure's polynomial `P`. |
| C | Refutation in the stated form + weaker form | **DONE.** Existence family (Lemma 3.2): for every `m >= 134`, `L = 30m`, `h = 2^m`, a truth in `C_506` lying in `R2_open` with all `h` windows distinct and `dmin <= 2`. Weaker form `(SUP')` proposed in Sec. 4 (open). |

Nothing about the statistical or algorithmic difficulty of recovering the
spectrum under `(SUP')` is proved or refuted here. In particular the
refutation does not use the noise at all beyond the class definitions: even
an oracle that outputs `A` exactly violates the stated size clause on the
family. `(PSOUND)` is not attempted (Sec. 5).

## 1. Setting, definitions and imports

### 1.1 The stated `(SUP)`

From [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 3.5 (repaired note,
independently audited and re-audited; Secs. 3.5/5.5 there) and the packet:

```
(SUP)  an O(nL) procedure that, from the reads and (n,L,u), outputs a set
       Ahat with A subseteq Ahat, |Ahat| = poly(L), and a weight estimate
       thetahat on Ahat with max_w |thetahat_w - m_w/h| <= 1/(8 h Bcap)
       (or abstains), with probability >= 1 - 2^-u at n >= C_0 N*.
```

Here `A` is the set of distinct length-`L` windows of the truth `S`,
`m_w >= 1` is the multiplicity of `w` in `A`, `sum_w m_w = h`, `theta_w =
m_w/h` (with `m_w = 0` for `w notin A`), `Bcap` is the data-derived cap
`Bcap_G(n,L,u)` of Sec. 1.2, and `N* = N*(B,L,2^-u)`.

**Abstention is not success.** The contract is: output `(Ahat, thetahat)` with
the listed properties, or abstain, with those properties holding on an event
of probability `>= 1 - 2^-u`; an abstention counts as failure. This is the
intended reading (otherwise a procedure that always abstains would satisfy
the display vacuously and there would be nothing to refute), and it is the
one used in Proposition 3.1.

`poly(L)` is read in the standard uniform sense: there is one polynomial
`P` (depending on the procedure, fixed before `L` and the truth) such that
on the success event `|Ahat| <= P(L)`. Sec. 3.1 makes the quantifiers
explicit. If instead the polynomial were allowed to depend on `h`, `B`,
`n` or `u`, the clause would impose no restriction at all and the statement
would have to be rewritten; that rewritten form is `(SUP')` in Sec. 4.

### 1.2 Imports, with source and status

Each import is used only at its audited scope.

* **Scope lock and benchmark.** `joint-input-linear-goal-506.md` (owner
  directive; controlling).
* **Definitions.** `C_506(L)` (primitive circular words `h >= L >= 2` with
  singleton own-length `L`-spectrum fibre), `R2 = {ceil(6L/5) <= h < K}`,
  `K = ceil(L sqrt(V^L))`, `V = 3307/3136`, `q_S`, `N*`:
  [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1 (audited).
* **`W_band` and `H_gamma3`.** `W_band = {L >= 400, 6L/5 <= h < K,
  dmin >= 2L/5 - 1}` where `dmin` is the minimum Hamming distance between
  distinct windows ([r2-length-composite-506.md](r2-length-composite-506.md)
  Sec. 1, audited); `H_gamma3` is the tiered class
  `{400<=L<1000: dmin >= 8L/25-1} u {1000<=L<4000: dmin >= 29L/100-1} u
  {L>=4000: dmin >= 13L/50-1}` intersected with `R2`
  ([r2-low-distance-next-506.md](r2-low-distance-next-506.md) Sec. 3.5,
  audited with display repairs). Since `2/5 > 8/25 > 29/100 > 13/50`,
  `W_band subseteq H_gamma3`, and the packet's residual is
  `R2_open = R2 \ H_gamma3` (equivalently `R2` outside both classes).
* **Audited branches on `W_band`/`H_gamma3`.** `B*` is promise-certified on
  `W_band` and `B_gamma3` on `H_gamma3`, in `O(nL)` work, recovering the
  truth's word of length `h` on the home class
  ([r2-length-composite-506.md](r2-length-composite-506.md) Thm. 7.1;
  [r2-low-distance-next-506.md](r2-low-distance-next-506.md) Thm. 3.3; both
  audited). Note already: these branches output a word of length `h`, which
  is not `poly(L)` when `h` is superpolynomial; their `O(nL)` work bound is
  affordable because at the promise scale `n` is polynomially large in `h`
  (Sec. 4). This is the first sign that the `poly(L)` clause, not the time
  bound, is the false part of `(SUP)`.
* **Scale recovery from accurate weights.** Lemma 3.3 of the wspec note
  (minimal-multiple rule: counts within `eta < n/(2hBcap)` determine `h`
  and `m`) and Lemma 5.1 of [r2-open-wlist-506.md](r2-open-wlist-506.md)
  (exact spectrum determines the rotation class, Hierholzer in `O(h)`);
  both proved there and audited. Used in Secs. 4-5 only as the downstream
  context for `(SUP')`; the refutation does not depend on them.
* **`Bcap_G` and the `N*` yardstick.** `Bcap_G(n,L,u) = max{L, max{b :
  Gamma b^4 u <= nL}}`, `X5(2)` `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`
  with `c_B = 1/52500` ([r2-low-distance-next-506.md](r2-low-distance-next-506.md)
  Sec. 5.1; [composition3-promise-506.md](composition3-promise-506.md) `X5`;
  audited), with the re-audit qualification that `Bcap_G >= B >= h` under
  `n >= C_0 N*` once `C_0 c_B u >= Gamma`, while `Bcap_G = O(B)` requires
  `u = Theta(t)` and `n = O(B^4 t/L)`; for larger `n` the cap grows like
  `n^{1/4}` and the accuracy ratio of wspec Sec. 3.3 still decreases
  ([r2-open-wspec-reaudit-506.md](r2-open-wspec-reaudit-506.md) Sec. 3.5,
  audited PASS with that scope repair).
* **Window-count variance.** `Var_X(N_a(X)) = L f(1-f) + 2 sum_d (L-d)
  (p_d(a,a)-f^2)` is `Theta(L^2)` for clustered truths while `L <= h/2`
  ([r2-open-wstar-506.md](r2-open-wstar-506.md) Lemma 3.1, proved/audited);
  for `S = A^L C^L` exactly `Var = (L^2+2)/12`
  ([r2-open-wlist-506.md](r2-open-wlist-506.md) Sec. 3.2, Block H).
  The consequence recorded in wspec Sec. 5.5 — the natural insertion rival
  has `chi2` of order `g^2 L^2/H^4`, a factor `L` above the matching target
  — is imported at that scope in Sec. 2.3.
* **Clustering thresholds.** The proved `O(nL)` clustering (`Clust_gamma`)
  stops at the `H_gamma3` tiers above
  ([r2-low-distance-next-506.md](r2-low-distance-next-506.md) Thms. 3.1-3.2,
  audited); below them `(LOW-D)`/`(LOW-ML'-ALG)` are open there. No
  clustering claim is made here.

## 2. Why the natural clustering route does not give `(SUP)` — and why that is not the refutation

This section is context required by the packet (close windows and the
`Theta(L^2)` issue). Everything here is exact channel arithmetic or an
import; no impossibility for `(SUP')` is claimed.

### 2.1 Pairwise Hamming clustering merges close windows

Identify letters with `Z4`; the channel is `K(a,a) = 19/20`,
`K(a,b) = 1/60` for `a != b`. For two independent reads (verifier Block A):

* same underlying window: a coordinate differs with probability
  `1 - ((19/20)^2 + 3(1/60)^2) = 29/300 ≈ 0.0967`;
* underlying windows at Hamming distance `d`: mean read-pair distance
  `(L-d)(29/300) + d(871/900) = 29L/300 + d(196/225)`, since a differing
  coordinate has output-differ probability
  `1 - (2(19/20)(1/60) + 2(1/60)^2) = 871/900`.

The mean separation per unit `d` is `196/225 ≈ 0.871`, while a single pair
distance fluctuates on the `sqrt(L)` scale. Single-pair read distances
therefore cannot separate windows at distance `d << sqrt(L)` (centroid and
marginal information across many reads is a different statistic, Sec. 2.2);
the audited
`Clust_gamma` thresholds (`dmin >= 0.26L` and above) are deep in the
separated regime, whereas `R2_open` contains `dmin = 1` (`h = 2L`
two-close-start truths, wspec Sec. 5.4 (W2)) and `dmin = 2` (`F_L`, wlist
Sec. 1). For a merged cluster of two windows at distance one with equal
multiplicities, the differing coordinate is a near-tie
(`29/60, 29/60, 1/60, 1/60` over the four letters): majority-vote consensus
returns one of the two windows and loses the other unless the procedure
explicitly outputs both variants (e.g. a radius-one ball, `3L+1` strings
per cluster). Outputting balls repairs coverage of the support but not the
weights, and multiplies the output size — irrelevant under `(SUP')` if the
total remains `O(nL)`, fatal under the stated `|Ahat| = poly(L)` when the
number of clusters itself is superpolynomial (Sec. 3).

### 2.2 Hard assignment biases the weights at the `1/30` level

Assigning each read in a distance-one pair to its nearer window (optimal
per-read hard assignment, which depends only on the single differing
coordinate) misassigns a fraction `1/60 + (1/2)(2/60) = 1/30` of reads
under symmetric tie-breaking (flips to the other window's letter, plus half
the ties to the two remaining letters; verifier Block A). A fixed tie-break
is asymmetric (errors `1/60` and `1/20` for the two windows) and no better. For unequal multiplicities this biases the
split by a relative amount of order `1/30`, while `(SUP)` demands relative
accuracy `1/(8 Bcap m_w) <= 1/(8 Bcap)` — for large `Bcap` a factor of order
`Bcap/30` stricter. Soft per-coordinate deconvolution (the coordinatewise
channel is invertible; wspec Lemma 4.2) removes this bias in principle once
the differing coordinates and the cluster composition are known; discovering
them algorithmically in `O(nL)` on `R2_open` is exactly the open part of
`(SUP')`, not settled here either way.

### 2.3 The `Theta(L^2)` variance obstruction

For clustered truths (imported, Sec. 1.2) the clean window count `N_A(X)`
has variance `Theta(L^2)` (exactly `(L^2+2)/12` for `A^L C^L`; the noisy
read count adds only `O(L)` from the channel, wlist Sec. 3.2), because the
shared start position moves the whole window across a run boundary. Summed
count statistics therefore fluctuate by `Theta(L)` per read rather than
`Theta(sqrt(L))`, and the insertion rival in the `W*` matching programme is
a factor `L` short (wspec Sec. 5.5, imported). This obstructs count-based
separation and the natural `(PSOUND)` matching; it does not by itself
refute `(SUP')`, whose weights could in principle be estimated by
coordinatewise/soft methods that never sum over the run. We record it as
the reason the audited tier thresholds stop where they do, not as an
impossibility.

## 3. The refutation: support size alone kills `(SUP)` as stated

### 3.1 The size argument

**Proposition 3.1 (proved here).** Fix any procedure and any polynomial
`P`. If for some `L` there is a truth `S` in scope (here: in `R2_open`) with
`|A_S| > P(L)`, then the procedure cannot meet `(SUP)` with bound `P` on
`S`: the success event `{A_S subseteq Ahat and |Ahat| <= P(L)}` is empty,
hence has probability `0 < 1 - 2^-u` for every `u >= 1`, whatever the reads,
the runtime, or the weights.

*Proof.* `A_S subseteq Ahat` implies `|Ahat| >= |A_S| > P(L)`. The two
required properties are therefore incompatible for every possible output,
including outputs on the failure/abstention branch if abstention is counted
as failure (as in `(SUP)`: output the set and weights, or abstain, with the
stated properties holding on an event of probability `>= 1 - 2^-u`). `[]`

So `(SUP)` as stated stands or falls with a purely combinatorial question:
does `R2_open` contain truths with superpolynomially many distinct windows?
`R2` allows `h` up to `K(L) ≈ L·V^{L/2}`, exponential in `L`, so size alone
does not decide it — one must exhibit such truths that are still in
`C_506` and still in `R2_open` (i.e. with a close window pair, `dmin` below
the `H_gamma3` tier). Lemma 3.2 does this with `h = 2^{L/30}`.

### 3.2 The planted family: statement

**Lemma 3.2 (planted family; proved here).** Let `m >= 134`,
`L = 30m`, `h = 2^m`, `p = 2L`. There exists a circular word `S` over
`{A,C,G,T}` such that:

1. `|S| = h`, `S` is primitive, and its own-length `L`-spectrum fibre is a
   singleton, i.e. `S in C_506(L)`;
2. all `h` length-`L` windows of `S` are distinct, so `|A_S| = h = 2^m`;
3. `dmin(S) <= 2` (the windows at starts `0` and `p` are at Hamming
   distance exactly `2`);
4. `6L/5 <= h < K(L)`, hence `S in R2`; and `S in R2_open` (outside both
   `W_band` and `H_gamma3`, since `2 < 13L/50 - 1` at `L >= 4020`).

In particular `|A_S| = 2^{L/30}` is superpolynomial in `L`: for every fixed
polynomial `P` there are such truths with `|A_S| > P(L)`.

The construction (Sec. 3.3) is a random modification of a uniform random
word, analysed by the probabilistic method; the resulting `S` is explicit
once found, but no closed-form word is claimed. "Existence family" here
means: the probabilistic method certifies that for each `L = 30m`,
`m >= 134`, at least one word exists, with all parameters and inequalities
given exactly (verifier Blocks B/C/F check the arithmetic; Block D/E check
the collision mechanism on a finite analogue); no fixed word at `L = 4020`
is exhibited.

### 3.3 Construction and the collision lemma

Encode letters as `Z4`. Let `X in (Z4)^h` be uniform (independent
coordinates, indices in `Z_h`), where `h = 2^m`, `L = 30m`, `m >= 134`.
Let `I = [p, p+L)` with `p = 2L` (an integer interval; `p + L = 3L < h`
since `h > 4L`, Sec. 3.4). Define the modified word `Y = Y(X)` by

```
Y_x = X_x                                        (x notin I),
Y_x = X_{x-p}   for x in I \ {p, p+L-1},
Y_p = X_0 + 1,   Y_{p+L-1} = X_{L-1} + 1         (addition mod 4).
```

i.e. `Y_x = X_{phi(x)} + c_x (mod 4)` where `phi(x) = x - p` for `x in I`,
`phi(x) = x` otherwise, and `c_x = 1` at the two end positions
`{p, p+L-1}`, else `0`. The window of `Y` at start `0` is unchanged (the
interval `[0,L)` is disjoint from `I`); the window at `p` is
`X_0+1, X_1, ..., X_{L-2}, X_{L-1}+1`, at Hamming distance exactly `2` from
the window at `0` (verifier Block F: `+1 mod 4` changes the letter). So
every `Y(X)` has `dmin <= 2`. It remains to find one `X` for which `Y` has
all `(L-1)`-mers distinct; then (1)-(2) follow in Sec. 3.4.

**Lemma 3.3 (collision bound; proved here).** For distinct starts
`s != t` in `Z_h`,
`Pr_X[(L-1)-mers of Y at s and t are equal] <= 4^{-10m}`
(with the bound `0` in the inconsistent case below).

*Proof.* Fix `s != t`. For offset `j = 0, ..., L-2`, equality of the two
`(L-1)`-mers is the system of equations in `Z4`

```
X_{phi(s+j)} + c_{s+j} = X_{phi(t+j)} + c_{t+j}.        (E_j)
```

Call a position *in* if it lies in `I`, else *out*. As `j` increases, the
position `s+j` moves forward around `Z_h`. It changes in/out status at
most once: entering `I` and also exiting `I` would require the arc to
contain all `L` positions of `I`, but the arc has `L-1` positions; exiting
and re-entering around the circle would require traversing the
`h - L > L-1` positions outside `I`. (Arcs wrapping through `0` meet `I`
not at all: the forward distance from `0` to `p = 2L` exceeds `L-1`, and
the forward distance from `p+L = 3L` to `h` exceeds `L-1` since `h > 4L`.)
The same holds for `t`. Partitioning `j in [0, L)` by the two in/out
statuses therefore gives at most `3` segments (at most two breakpoints).
Since `L - 1 = 30m - 1`, the largest segment `J` has length
`ell >= ceil((L-1)/3) = 10m`.

Within `J`, `phi(s+j) = A + j` and `phi(t+j) = B + j (mod h)` for constants
`A, B` (each side is either `x` or `x - p` throughout `J`). Put
`delta = A - B mod h`.

*Case `delta != 0`.* The equations `(E_j)`, `j in J`, involve two arcs
`A+J`, `B+J` of `ell` vertices each; their union has at most `2ell <=
2L - 2 < h` points, so cut the circle at a point outside the union and
linearise: the arcs become intervals `IA`, `IB`, and the equations are
edges `v ~ v + Delta` (`Delta != 0` in line coordinates) for `v in IA`,
with `Z4`-affine offsets from the `c`'s. In each residue class mod
`|Delta|` the vertices are ordered by coordinate and the edges join
consecutive terms (the `IA`-points and their `Delta`-shifts), so the graph
is a disjoint union of paths — a forest with `ell` edges. A tree of
`Z4`-equations `X_v = X_u + const` has exactly one free root per component,
so the `ell` segment equations hold with probability exactly `4^{-ell}`
over the involved coordinates (other coordinates are free on both sides).
Full equality implies the segment equations, hence probability
`<= 4^{-ell} <= 4^{-10m}`.

*Case `delta = 0`.* Then `phi(s+j) = phi(t+j)` on `J`. The `phi`-fibres
are: `phi(u) = phi(v)` with `u != v` iff `{u,v} = {x, x+p}` for some
`x in [0, L)`. Since the two positions at each offset are distinct
(`s != t`), equality forces mixed modes on `J`: one side in `I`, the other
side at positions `x_j in [0, L)` with `x_j` consecutive in `j`. We claim
`{x_j : j in J}` contains `0` or `L-1`. Indeed, look at the ends of `J`:
the left end is either `j = 0`, or a mode change. A left-end mode change
that starts a mixed in/out segment with `delta = 0` must be the `I`-side
entering `I` at `p` (every other mode change would put the non-`I` side
outside `[0,L)` at the first offset of the segment — entering `I` puts it
at `p`, exiting `I` puts it at `p+L` — contradicting `delta = 0` there) —
and then `x = 0` is attained. The right end is either `j = L-2`, or a mode
change at the next offset; the only such change compatible with
`delta = 0` throughout the segment is the `I`-side exiting `I` at `p+L`
(the non-`I` side entering `I` at the next offset would leave its last
in-segment position at `p-1 = 2L-1 notin [0,L)`) — and then `x = L-1` is
attained at the last offset. If neither end is a mode change, `J` is the whole range
`[0, L-2]` and `{x_j}` is `L-1` consecutive points of the `L`-point set
`[0, L)`, hence is `[0, L-2]` or `[1, L-1]`, containing `0` or `L-1`. In
either case, at the offset with `x = 0` (resp. `x = L-1`) the `I`-side is
at `p` (resp. `p+L-1`), where `c = 1`, while the other side has `c = 0`
and the same `phi`-value; `(E_j)` reads `X_x + 1 = X_x (mod 4)`,
impossible. The collision probability is `0`. `[]`

Union bound over the `< h^2/2 = 2^{2m-1}` unordered start pairs, each with
collision probability `<= 4^{-10m} = 2^{-20m}`:

```
Pr_X[Y has a repeated (L-1)-mer] < 2^{2m-1} * 2^{-20m} = 2^{-18m-1} <= 1/2 < 1.
```

Hence some `X` has `Y = Y(X)` with all `(L-1)`-mers distinct. Fix such an
`S = Y`. (Verifier Blocks D/E run the analogous exhaustive computation over
`Z2` at `h=16, L=5, p=10`: every per-pair frequency is `<= 2^{-2}`, the four
copy-aligned pairs have frequency `0`, good words exist, and the first good
word has distinct windows, `dmin <= 2`, is primitive, and has singleton
spectrum fibre by brute force. This is finite evidence for the mechanism,
labelled as such; the proof above is the argument.)

### 3.4 The family lies in `C_506 cap R2_open` with `|A| = h`

*Parameters.* `2^m >= m^2` for `m >= 4` (induction: `2m^2 >= (m+1)^2` for
`m >= 3`), so for `m >= 134`, `h = 2^m >= m^2 > 120m = 4L`, giving
`p + L = 3L < h` and the separation used in Lemma 3.3; also
`h >= m^2 >= 36m = 6L/5`. Verifier Block B checks the endpoint `m = 134`
exactly and `2^m >= m^2` on a finite range; the inductions are in the text.

*Length below `K`.* `V^{15} > 2` (`3307^{15} > 2·3136^{15}`, exact integers)
implies `V^{15m} > 2^m` for `m >= 1`. With `L = 30m`,
`K(L) = ceil(L·V^{L/2}) >= L·V^{15m} > 2^m = h`. (Block B also checks
`h < L·V^{15m}` directly at `m = 134` by cross-multiplied integers.)

*Primitive, singleton fibre, `|A| = h`.* All `(L-1)`-mers distinct implies
all `L`-windows distinct (their prefixes are `(L-1)`-mers), so `|A_S| = h`
and every multiplicity is `1`. In the de Bruijn graph of the spectrum
(vertices `(L-1)`-mers, edges length-`L` windows), each occurring vertex
has exactly one outgoing edge (the window starting there) and exactly one
incoming edge (the window ending there), because each vertex occurs exactly
once as a substring. The graph is connected (the circular word `S` traverses
it) with indegree `= outdegree = 1` everywhere, hence a single directed
cycle; every Eulerian circuit — equivalently every circular word with the
same spectrum, whose length is forced to be the number of edges `h` — is a
rotation of `S`. So the own-length fibre is a singleton. Primitivity: a
period `d` with `1 <= d < h` would repeat the `(L-1)`-mer at shift `d`.

*In `R2_open`.* `dmin(S) <= 2` (Sec. 3.3) and, for `L = 30m >= 4020`,
`2 < 13L/50 - 1` (the `H_gamma3` tier-C threshold) and `2 < 2L/5 - 1`
(the `W_band` threshold); Block B checks both at `L = 4020`. With
`6L/5 <= h < K(L)` above, `S in R2 \ H_gamma3 = R2_open`.

*Superpolynomial.* Let `P(x) = sum_{i<=k} a_i x^i` and
`A0 = sum |a_i|` (so `P(x) <= A0 x^k` for `x >= 1`). For `m >= 2(k+1)`,
`binom(m, k+1) <= 2^m` and
`binom(m, k+1) >= (m-k)^{k+1}/(k+1)! >= (m/2)^{k+1}/(k+1)!`, so
`2^m >= m^{k+1}/(2^{k+1}(k+1)!)`, which exceeds `A0 (30m)^k` once
`m > A0 · 30^k · 2^{k+1} (k+1)!`. Choosing also `m >= 134` gives a truth in
the family with `|A_S| = 2^m > P(L)`, `L = 30m`. (Block C checks the
binomial inequalities and `2^m > (30m)^k` on finite grids.)

### 3.5 The refutation

**Theorem 3.4 (proved here).** `(SUP)` in the stated form (Sec. 1.1) is
false on `R2_open`: no procedure — deterministic or randomised, of any
runtime — satisfies it on all of `R2_open` with a uniform polynomial size
bound `|Ahat| <= P(L)` and success probability `>= 1 - 2^-u` at
`n >= C_0 N*`.

*Proof.* Let a procedure and its polynomial `P` be given (`u = 3` suffices).
By Lemma 3.2 and Sec. 3.4 there is `S in R2_open` (`L = 30m`, `m` large) with
`|A_S| = 2^m > P(L)`. By Proposition 3.1 the success event is empty on `S`,
so its probability is `0 < 7/8 = 1 - 2^-3`, for every `B >= h` and every
`n` in the promise. `[]`

Remarks. (i) The theorem says nothing about runtime: the `O(nL)` clause is
not the obstruction (the audited branches already run in `O(nL)` outputting
size-`h` spectra on their home classes). (ii) It says nothing about
identifiability: an oracle outputting `A_S` exactly, with exact weights,
meets every clause except `|Ahat| = poly(L)`. (iii) It does not refute
`(SUP)` restricted to truths with `h <= P(L)` for a known `P`, nor the
weaker forms in Sec. 4; on such a subclass the stated size clause is
satisfiable in principle and `(SUP)` remains open (Goal B not claimed).

## 4. The weaker form the composition could use: `(SUP')`

The composition never needed `poly(L)` cardinality; it needs (a) a superset
of `A` with accurate weights, and (b) total work/output `O(nL)`. The audited
`W_band` branch illustrates (b): it recovers a length-`h` spectrum in `O(nL)`
work because at the promise scale `n >= c B^4 u/L` dwarfs `h <= B`
(imported, Sec. 1.2). We therefore propose replacing the size clause by a
bound in terms of the data-derived cap (the exact form to be fixed by any
future construction; `r` a fixed radius exponent if clusters are expanded to
balls of radius `r`):

```
(SUP') an O(nL) procedure that, from the reads and (n,L,u), outputs Ahat
       with A subseteq Ahat, |Ahat| <= Bcap_G(n,L,u) * (3L+1)^r for a fixed
       0 <= r <= 3 (or |Ahat| = O(nL) as its own clause), and weights
       thetahat with
       max_w |thetahat_w - m_w/h| <= 1/(8 h Bcap) (or abstains; abstention
       counts as failure as in (SUP)), with
       probability >= 1 - 2^-u at n >= C_0 N*.
```

At the promise scale `n >= C_0 N*` and `B >= h >= L`,
`Bcap_G <= max{L, (nL/(Gamma u))^{1/4}}`; at the worst case `B = L`,
`nL = C c_B L^4 u` (up to the estimator constant), so
`|Ahat|/(nL) = O(L^{r-3})`: `r <= 3` is exactly the threshold at which the
size clause is `O(nL)`, and for `r >= 4` the total output `O(nL)` must be
imposed as its own clause. On undersampled inputs the total output is still
enforced separately, e.g. by the usual small-n abstention guards.

With `Bcap_G` as in Sec. 1.2 (recall: `Bcap_G >= B >= h` under `n >= C_0 N*`
once `C_0 c_B u >= Gamma`; `Bcap_G = O(B)` when `u = Theta(t)` and
`n = O(B^4 t/L)`). Under `(SUP')`, the downstream steps of wspec Secs. 3.3/6
— minimal-multiple scale recovery (their Lemma 3.3, imported) and singleton
reconstruction (wlist Lemma 5.1, imported) — would give `(P-complete)` on
`R2_open ∪ W_band ∪ H_gamma3 = R2`, *provided* the rounding step is
re-checked at the superset scope (spurious entries of `Ahat \ A` must round
to multiplicity `0`; Lemma 3.3 as stated assumes the exact support). That
re-check is now settled: for `w in Ahat \ A`, `m_w = 0` and
`|thetahat_w h| <= 1/(8 Bcap) < 1/2`, so `round(thetahat_w h) = 0`; at
`h' = h` every entry is within `1/(8 Bcap) < 1/(2 Bcap)`, so `h` is
accepted, while a true entry rejecting some `h' < h` has distance
`>= 1/h - 1/(8 Bcap) >= 1/(2 Bcap)` (using `Bcap >= h`), so the spurious
entries never lower the minimum. Hence the rounded vector is `m` on `A`
and `0` on `Ahat \ A`.

`(SUP')` is **open**: it contains the whole close-window clustering problem
of Sec. 2 (support discovery below the `H_gamma3` tiers, soft weight
estimation beating the `1/30` hard-assignment bias, and the
`Theta(L^2)`-variance obstruction to count statistics). This note neither
proves nor refutes it. What Sec. 3 settles is only that the composition
cannot be completed via `(SUP)` as literally stated, and that no future
packet should spend effort on the `poly(L)` clause.

## 5. Relation to `(PSOUND)`

Not attempted, per the packet. For orientation only: `(SUP')` (if proved,
with the superset rounding settled in Sec. 4) would supply the
completeness half of a promise-certified `X8'` branch on `R2`; the
soundness half `(PSOUND)` (wspec Sec. 5.5) — an `O(nL)` tag simultaneously
separating the emitted word from every non-rotation truth of length
`<= B` — remains exactly as open as there, with the same
`Theta(L^2)`-variance obstruction to the natural insertion rival. The
refutation in Sec. 3 contributes nothing to `(PSOUND)` beyond removing a
false specification it was paired with.

## 6. Finite verifier

`python3 docs/research/verify_506_r2_sup_algorithm.py` (standard library
only; exact `int`/`Fraction`, no float in any assertion, no randomness;
67381 checks, about 8 s) checks:

* **A** channel constants: row sum, same-window difference `29/300`,
  differing-coordinate difference `871/900`, separation `196/225`,
  distance-one hard-assignment error `1/30`;
* **B** parameters: `V^{15} > 2`; `ceil((L-1)/3) = 10m` for `L = 30m`;
  union bound `(h^2/2)4^{-10m} = 2^{-18m-1}`; `2^m >= m^2` (finite range);
  at `m = 134`: `h > 4L`, `h >= 6L/5`, `h < L·V^{15m}` by cross-multiplied
  integers, `2 < 13L/50 - 1` and `2 < 2L/5 - 1`;
* **C** superpolynomiality on finite grids: some `m >= 134` with
  `2^m > (30m)^k` for each `k <= 12`; `binom(m,k+1) <= 2^m` and
  `binom(m,k+1) >= (m-k)^{k+1}/(k+1)!` for `k <= 10`, `134 <= m < 200`;
* **D** exhaustive `Z2` analogue of Lemma 3.3 (`h=16, L=5, p=10`, all
  `2^16` base words): planted windows at distance exactly `2` for every
  base word; every per-pair collision frequency `<= 2^{-2}` as an exact
  `Fraction`; the four copy-aligned pairs have frequency `0`; good words
  exist;
* **E** the first good word of the analogue: all `(L-1)`-mers and all
  `L`-windows distinct, `dmin <= 2`, no nontrivial period, and singleton
  spectrum fibre by brute force over all `2^16` words (exactly the `16`
  rotations match);
* **F** `+1 mod 4` changes every letter;
* **G** superset-scope rounding: for `Bcap >= h`, `1/(8Bcap) < 1/2` (so a
  spurious entry rounds to `0`), `1/(8Bcap) < 1/(2Bcap)` (so `h` is
  accepted), and `1/h - 1/(8Bcap) >= 1/(2Bcap)` (so `h' < h` keeps its
  rejection margin); an exact multiplicity plus one admissible coordinate
  error rounds back to the multiplicity;
* **H** the `(SUP')` size exponent at `nL = C c_B L^4 u`: `r <= 3` is the
  threshold `r - 3 <= 0`, the exact bound gives `|Ahat| = O(nL)` for
  `r <= 3`, and the exponent part `L^{r-3}` scales exactly under `L -> 2L`;
* **I** `Bcap_G >= B` exactly when `C c_B u >= Gamma` (from
  `nL >= C c_B B^4 u^2`), and `Bcap_G = O(B)` at `n = O(B^4 t/L)` with
  `u = Theta(t)`.

The script checks finite instances and arithmetic only; the universal
statements are the arguments in the text.

## 7. What is proved, imported, finite, open

**Proved here.** Proposition 3.1 (size incompatibility); Lemma 3.3
(random-modification collision bound, including the `delta = 0`
inconsistency); Lemma 3.2 / Sec. 3.4 (planted family in
`C_506 cap R2_open` with `|A| = 2^{L/30}`, `dmin <= 2`, via the probabilistic
method and a union bound); Theorem 3.4 (`(SUP)` as stated is false on
`R2_open` for every uniform polynomial bound, every runtime); the exact
channel arithmetic of Sec. 2.1/2.2 (`29/300`, `871/900`, `196/225`, `1/30`).

**Imported (audited scopes in Sec. 1.2).** Definitions and tiers
(`R2`, `K`, `W_band`, `H_gamma3`, `R2_open`); the audited `B*`/`B_gamma3`
branches and their `O(nL)` size-`h` outputs; wspec Lemma 3.3 and wlist
Lemma 5.1 (downstream context only); `Bcap_G`, `X5(2)` and the re-audit's
`Bcap_G = O(B)` qualification; the `Theta(L^2)` variance identity and the
two-block value `(L^2+2)/12`; the stopping point of `Clust_gamma`.

**Finite computations (evidence only).** Blocks A-I of the verifier,
including the exhaustive `Z2` analogue (Blocks D/E). No claim of
milestone completion rests on them.

**Open.** `(SUP')` (Sec. 4) in all its parts: close-window support discovery
on `R2_open`, soft weight estimation at the `1/(8hBcap)` scale in `O(nL)`;
`(LOW-D)`/`(LOW-ML'-ALG)` as recorded in the low-distance note; `(PSOUND)`;
full `X8'` on `R2`; milestone 2. (The superset-scope rounding is settled in
Sec. 4.)

**Failed approaches (recorded, not impossibility).** (i) Pairwise-Hamming
read clustering below `dmin ~ sqrt(L)`: mean separation `196d/225` against
`sqrt(L)` fluctuations (Sec. 2.1). (ii) Majority-vote consensus on merged
close clusters: differing coordinates are ties (Sec. 2.1). (iii) Hard
assignment weights: constant `1/30` bias against a `1/Bcap` target
(Sec. 2.2). (iv) Ball expansion to recover merged windows under the stated
size clause: `3L+1` strings per cluster is already incompatible with
`poly(L)` when the cluster count is superpolynomial (Secs. 2.1, 3).
(v) Unconstrained linear deconvolution: `(15/14)^L` amplification (wspec
Lemma 4.2, imported). None of (i)-(v) refutes `(SUP')`.

## Ledger

* **Question.** Construct the support-recovery procedure `(SUP)` for the
  `X8'` middle band on `R2_open` (exactly `eps = 1/20`, estimator knows
  neither `h` nor `B`, time `O(nL)`, target `N_A <= C N*` uniformly in
  `B >= L`, `0 < delta <= 1/8`), or refute it — being exact about close
  windows (`dmin` as low as `1`) and the `Theta(L^2)` variance issue.
* **Result.** Goal C. `(SUP)` as stated is **false on `R2_open`**: its
  clause `|Ahat| = poly(L)` cannot coexist with `A subseteq Ahat` on the
  existence family of Lemma 3.2 (`L = 30m >= 4020`, `h = 2^m`, all windows
  distinct, `dmin <= 2`, in `C_506 cap R2_open`). The obstruction is pure
  cardinality (Proposition 3.1, Theorem 3.4); it is independent of runtime,
  reads, and weights, and does not touch statistical identifiability.
  Goals A/B are not claimed: on truths with `h <= P(L)` the size clause is
  satisfiable and `(SUP)` is open there. Weaker form `(SUP')` proposed in
  Sec. 4 (size bounded via `Bcap_G`, total output `O(nL)`); open.
  `(PSOUND)` not attempted; milestone 2 remains open.
* **Epistemic class.** Proved analytic statements (Proposition 3.1,
  Lemma 3.3, Lemma 3.2 family, Theorem 3.4, channel arithmetic of Sec. 2)
  conditional only on the definitions in Sec. 1.2; audited imports at
  their scopes, labelled; exact finite computations in the companion
  verifier (evidence only). No Lean, no impossibility proof for
  `(SUP')`, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; `C_506`,
  `R2`, `R2_open`, `W_band`, `H_gamma3` as defined in Sec. 1.2; `poly(L)`
  read as one uniform polynomial bound (Sec. 1.1 — if the polynomial may
  depend on `h/B/n/u`, the clause is vacuous and Sec. 4's `(SUP')` is the
  statement to use); `u >= 3`.
* **Evidence.** Secs. 2-4 proofs;
  [verify_506_r2_sup_algorithm.py](verify_506_r2_sup_algorithm.py)
  (67381 exact checks); the audited notes cited in Sec. 1.2 on
  `origin/optimal-noisy`.
* **Failed approaches.** As listed in Sec. 7: pairwise-Hamming clustering
  at `d << sqrt(L)`, majority consensus on tied coordinates, hard-assignment
  weights (`1/30` bias), ball expansion under a `poly(L)` clause at
  superpolynomial cluster counts, unconstrained inversion (`(15/14)^L`,
  imported). Each is recorded as a route failure, not an impossibility.
* **Recommended next packet.** (i) Attack `(SUP')`: support discovery and
  soft weights for close-window clusters on `R2_open` in `O(nL)` (start from
  the distance-one pair and the two-block chain, where the differing
  coordinates are detectable from cluster marginals at the
  `Omega(B^3/L)`-reads-per-window scale); the superset-scope rounding is
  settled in Sec. 4. (ii) In parallel, `(LOW-D)` on the
  `F_L` slice and a `(PSOUND)` tag design, as already recorded in wspec
  Sec. 8. Do not revisit the `poly(L)` clause.
* **Branch and commit.** `research/506-s50-supalg-20261212`, based on
  `origin/optimal-noisy`; this note and its verifier were committed on the
  branch (signed), not merged. Repaired after the independent audit on
  `research/506-s50-supfix-20261212`.
