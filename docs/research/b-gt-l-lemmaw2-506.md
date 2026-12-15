# Lemma W at `B > L`: the reflection identity, reversal-type blind pairs at every order, and an exhaustive order-4 census with no collision (#506, milestone 2)

Status: **research note, one general identity plus exact finite censuses and a
methodological correction; not independently audited.** Session 50,
2026-12-15, branch `research/506-s50-bgtlw4-20261215`, based on
`origin/optimal-noisy` at `8b02b041` (which includes the merged Lemma W
span-`L` packet [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) and its PASS
audit with repairs R1-R4 in
[b-gt-l-lemmaw-audit-506.md](b-gt-l-lemmaw-audit-506.md)). It attacks the
fixed-order route (a) of the Lemma W question: an adaptive-order statistic
of order `>= 4`, or a proof that every fixed order `r` fails (at least
`r = 4`) with explicit blind pairs. It does **not** close Lemma W, does not
close O7, proves no general lower bound and claims no milestone completion.
Exactly `epsilon = 1/20` symmetric substitution; no Lean.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).
Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md), Lemma W in
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0.

Companion finite verifier:
[`verify_506_b_gt_l_lemmaw2.py`](verify_506_b_gt_l_lemmaw2.py) (standard
library only; 544,211 exact integer checks; no randomness; no floating
point; no shared code with the previous Lemma W verifier). All means,
moments and profiles below are exact integer counts under the literal word
law; the read law itself is not used in this note (the blindness statements
are about clean marginals, which is the strongest form: equality of clean
marginals implies equality of noisy marginals).

Labels: **proved here**, **verified finite** (exact bounded computation;
listed instances only), **evidence** (a search with a necessary screen or a
non-shipped implementation; never a proof), **open**, **conjecture**.

## 0. Result

Fix a circular word `w` over an alphabet of size `q` (`q = 2` DNA `A/C`,
`q = 4` DNA `A/C/G/T`) of length `h`. For `J = (j_1 < ... < j_s)` a set of
offsets and `u in {1..q-1}^s` a character, let

```
E_w[J,u] = sum_t prod_{x in J} chi_{u_x}(w_{t+x}),
chi_u(a) = (-1)^{popcount(u AND a)}   (letters as elements of Z_2^k),
```

the `(J,u)` character moment of `w` (for `q = 2`, `u_x = 1` is the usual
`+1/-1` moment `sum_t prod_{x in J} x_{t+x}`), and let

```
counts_J(w)[p] = #{t : (w_{t+x})_{x in J} = p}
```

be the pattern profile at `J`. Write `rev(w) = w_{h-1} ... w_0` and
`J' = {max J - j : j in J}` (the reflected shape, with its offsets in
increasing order).

**Theorem R (reflection identity; proved here).** *For every circular `w`,
every `J` and every `u`,*

```
E_w[J,u] = E_{rev(w)}[J', rev(u)],
counts_J(rev(w))[p] = counts_{J'}(w)[rev(p)].
```

*Proof.* `rev(w)_{t+j} = w_{h-1-t-j}`. Substituting `s = h-1-t`:
`E_{rev(w)}[J,u] = sum_s prod_{x in J} chi_{u_x}(w_{s-x})`; with
`x' = max J - x`, `s - x = (s - max J) + x'`, and summing over
`s' = s - max J` gives `sum_{s'} prod_{x'} chi_{u'_{x'}}(w_{s'+x'})` for
`u' = rev(u)` attached to `J'`, which is `E_w[J', rev(u)]`. The profile form
is the same substitution pattern by pattern (`p` at `J` under `rev(w)`
corresponds to `rev(p)` at `J'` under `w`). `[]`

**Corollary R1 (reflection-closed families with reversal-invariant
statistics are blind on `(w, rev w)` at every order; proved here).** *If a
check uses only moments (or profiles) at a family `F` of shapes closed under
`J -> J'` (for example all shapes inside `[0,k-1]`, all shapes of a fixed
size, or any single symmetric shape `J = J'`) and its statistic is invariant
under the induced map `(J,u) -> (J', rev u)` (resp. `(J,p) -> (J', rev p)`)
-- in particular if it aggregates the family symmetrically -- then its
acceptance event is the same under `w` and under `rev(w)`, at every order
and every sample size. In particular for every `r` and every `w` the pair
`(w, rev(w))` matches at all reflected shape pairs up to order `r`
(Theorem R), which is weaker than matching at all shapes.* The invariance
hypothesis cannot be dropped: at the symmetric shape `J = [0,L-1]` the
profile of `rev w` is the reversal of that of `w`, so a check that compares
the full-window profile with the candidate's prediction separates `w` from
`rev w` whenever `D_L(w) != D_L(rev w)` (verifier block F).

Theorem R supplies the reflection half of the structural reason for the
accepted order-2 and order-3 obstruction pairs of
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5.2: both are reversal pairs,
`g in rot(rev(S))` (verified finite), and their full marginal agreement is
the additional self-symmetry `counts_J(S)[p] = counts_{J'}(S)[rev p]` up to
the stated order (equivalently symmetric lag matrices, cf. Lemma Rev of
[psound-lag-506.md](psound-lag-506.md) §5.1). It does not by itself produce
blindness at *all* shapes: the two accepted pairs are blind at every shape
of order `<= r` (verified finite; the first difference is at order `r+1`,
see below). That the same self-symmetry recurs at higher
orders is a heuristic extrapolation, not a theorem: those pairs remain
genuine obstructions at orders 2 and 3, and they neither support nor refute
the order-must-grow conjecture. The two pairs:

* `S = AACACC`, `g = AACCAC`: all order-`<=2` marginals agree at `L = 4, 5`,
  first difference at `J = (0,1,3)` in the `AAA` cell (`1` vs `0`), at both
  `L` (checked here);
* `S = AAACAACCCACC`, `g = AAACCACCCAAC`: all order-`<=3` marginals agree
  at `L = 6, 7`, first difference at `J = (0,1,2,4)` (`AAAA 1` vs `0`), at
  both `L`.

**Census (verified finite here; the shipped verifier's exact core).** *For
`h = 4..14` and `L = 4..min(h,8)`, over all primitive binary necklaces
`w in {A,C}^h` whose `(L-1)`-windows are pairwise distinct (the "simple
de Bruijn" case, a sufficient condition for a singleton own-length fibre),
the full order-`<=4` moment vector `(E_w[J,(1,...,1)])_{J, 1<=|J|<=4,
J subset [0,L-1], 0 in J}` is injective: no two distinct necklaces agree, so
in particular no chiral necklace is order-4-blind to its reverse.* The
largest instance is `h = 14, L = 8`: 1161 primitive necklaces, 877 with
distinct windows, all 877 in distinct moment classes. Restricted as
labelled: with repeated `(L-1)`-windows allowed the vector is **not**
injective already at `h = 8, L = 4` (`AAACAACC` vs `AAACCAAC` and
`AACCACCC` vs `AACCCACC`, both checked in the verifier), so the census does
not cover words with repeated windows.

**Evidence beyond the shipped verifier (not exact-implementation-checked
here).** With the same algorithms in NumPy: the order-`<=4` moment vector is
injective on primitive binary necklaces with distinct `(L-1)`-windows for
`(h,L)` in `(16,7)`, `(18,8)`, `(20,6)`, `(20,7)`, `(20,8)`, `(20,9)`,
`(22,9)`, `(22,10)`, `(24,7)`, `(24,8)`, `(24,10)` (up to 543,880 classes at
`(24,10)`, zero collisions); and a necessary screen of 145-223 exact
reflection moment pairs finds no chiral quaternary word with distinct
`(L-1)`-windows at `h = 12, L = 6,7,8` and `h = 13, L = 7,8` (the `h = 13,
L = 9` run did not complete).

**Consequence for Lemma W.** The fixed-order-4 conjecture stays **OPEN**:
no order-4 blind pair is found at these sizes, and the reversal mechanism
alone cannot refute order 4 (it gives equality only at reflected shapes
unless the word is special). The exact fact that is proved is Theorem R and
Corollary R1; the rest is finite evidence. Either a non-reversal order-`r`
blind pair at larger `h` (which the census suggests needs repeated windows,
hence interacts with the fibre structure) or a proof that order-4 marginals
determine the class on the simple de Bruijn regime is the next step.

## 1. Setting and imports

Words are circular DNA words; `C_506(L)`, `h`, `m`, `U`, `N*` and the read
law `q_W` are as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§1 and
[composition3-promise-506.md](composition3-promise-506.md) §1-3 (imported,
audited). Nothing in this note uses `h` or `B` as estimator input: all
statements are properties of pairs of candidates (and the census is a
statement about words). The only read-law input is the monotonicity used in
Corollary R1: equal clean marginals give equal noisy marginals because `K`
is applied coordinatewise.

## 2. Theorem R and its scope

Proof in §0. Two consequences worth separating:

1. At a *symmetric* shape `J = J'` the profile identity reads
   `counts_J(rev w)[p] = counts_J(w)[rev p]`: the profile of `rev w` is the
   reversal of the profile of `w`. Hence for symmetric `J` and any statistic
   that aggregates patterns through a reversal-invariant function, `w` and
   `rev w` are indistinguishable; and if `w` is achiral (`rev w in rot(w)`)
   the profiles agree outright.
2. At a general `J` the identity relates `J` to `J'`, so a family closed
   under reflection is needed for blindness. A candidate-adaptive family
   `J(g)` is covered exactly when it is reflection-closed as a family (the
   single-shape adaptive argument of [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md)
   §5.2 is the `|F| = 1` case with `J = J'`).

No claim is made in the other direction: Theorem R does not say that
non-reflection-closed families separate reversal pairs.

## 3. The order-4 census

### 3.1 Method

For a fixed `h` and `L`, enumerate primitive binary necklaces (canonical
rotation representatives). For each, compute the order-`<=4` moment vector:
shapes are subsets of `[0,L-1]` of size `1..4` containing offset `0`
(translation invariance of the moment), with `u = (1,...,1)`. Group by the
vector and assert every group among distinct-window words is a single
necklace (the unfiltered vector collides at `h = 8, L = 4`). The vector is a
necessary condition for order-4 profile blindness (moments are linear
aggregates of profiles), so injectivity rules out every order-4-blind pair,
reversal or not, in the enumerated range. Necklace representatives and the
moments are exact integers; the verifier checks all groups.

### 3.2 What is exact, and what is a screen

The exact statement is the shipped verifier's: `h <= 14`, `L <= 8`, with
distinct `(L-1)`-windows. The larger-`h` binary runs and the quaternary
screen are **evidence**: they use the same moment formulas in NumPy, a
necessary screen for quaternary candidates (a subset of the reflection
moment pairs, stratified over shape pairs), and are not shipped. No
randomized or heuristic search is quoted as a result.

### 3.3 Why distinct windows

If all `(L-1)`-windows of `w` are distinct, the support of `w` in the
order-`(L-1)` de Bruijn graph is a simple directed cycle through `h` of the
`2^{L-1}` vertices, so `h <= 2^{L-1}` and the Eulerian edge multiset is the
cycle itself, which forces the fibre to be the rotations of `w` (verified
instance in the verifier block D: `CAACAAACAAAA` at `L = 7` has fibre exactly
the two classes `[S]` and `[rev S]`, so it is *not* in `C_506(7)`). This is why the census range is
the simple de Bruijn regime; it says nothing about words with repeated
windows, where the order-4 vector already fails to be injective at
`h = 8, L = 4`.

## 4. What remains

Order-4 blindness on the repeated-window regime (where singleton fibres do
occur, e.g. `AAC` at `L = 2`, and where the moment vector is already
non-injective at `h = 8, L = 4`) is untouched. A proof that fixed order `r`
fails for `r = 4` needs either a non-reversal pair there or a new mechanism;
a proof that order 4 succeeds needs a determination theorem on the whole
class, which is Lemma W itself. Either direction stays inside Lemma W's
span-`L` layer, and O7 is unchanged.

## 5. Finite verifier

`python3 docs/research/verify_506_b_gt_l_lemmaw2.py` (544,211 exact
checks): [A] Theorem R in both forms for all words at `h <= 10` (binary,
`L <= 5`) and `h <= 4` (quaternary, `L <= 3`); [B] the two accepted pairs
are reversal pairs, all order-`<=r` marginals agree at `L = 4,5` (`r = 2`)
and `L = 6,7` (`r = 3`), and the first difference is at order `r+1` with
explicit `J`; [C] the exhaustive binary census above; [D] the fibre
instance. It checks no asymptotic or algorithmic step.

## 6. Ledger

**Question.** At exactly `epsilon = 1/20`, `B > L`, Lemma W: is there an
adaptive-order statistic of order `>= 4`, chosen from the candidate only,
worst-case `O(nL)`, uniformly separating every wrong candidate that agrees
with the truth up to order `L-1` -- or does every fixed order `r` fail (at
least `r = 4`) with explicit blind pairs?

**Result.** Theorem R (reflection identity) and Corollary R1 are proved:
at every reflection-closed family and every fixed order, reversal pairs are
blind for statistics invariant under pattern reversal. Both accepted blind
pairs (`r = 2, 3`) are reversal pairs and blind at every shape of order
`<= r` (verified finite, with the first difference at order `r+1`, at
`J = (0,1,3)` and `(0,1,2,4)` respectively). The exact order-4 census over
simple de Bruijn binary necklaces (`h <= 14`, `L <= 8`) finds no collision
at all; larger ranges and a quaternary screen give the same negative
outcome as evidence. No order-4 blind pair is found, so the `r = 4` failure
is neither proved nor refuted; the fixed-order-4 route remains **OPEN**.

**Epistemic class.** Theorem R and Corollary R1: proved here (elementary).
Census: verified finite at the shipped verifier's scope. Larger computations:
evidence. Not independently audited. Not Lean. Not a general lower bound.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; circular words; the read law and `C_506` only through the
coordinatewise channel monotonicity of Corollary R1.

**Evidence.** §0/§2 proofs; §3 exact census;
`verify_506_b_gt_l_lemmaw2.py` (544,211 checks); the NumPy runs of §0
(evidence, not shipped).

**Failed approaches.**
- Annealing and Z3 searches for a chiral order-4-blind binary word at
  `h = 20..30` (with and without the distinct-window condition): no cost-0
  chiral word found; the moment-vector cost stalls at 112-168. (Heuristic;
  not evidence of impossibility.)
- A 16-pair random reflection screen at `h = 12, L = 7` produced 192
  candidates, all refuted by full profile counts: the moment pairs are
  correlated, so a random screen is not sufficient; the shipped census
  checks all pairs.

**Recommended next packet.** Search order-4 blindness on the
repeated-window regime with singleton-fibre targets (e.g. fibre-preserving
rewrites of small words), or prove that order-4 moments determine the class
on simple de Bruijn cycles (a determination theorem), or formalise
Corollary R1 as the exact limitation of the reversal mechanism for the
adaptive-order route.

**Branch and commit.** `research/506-s50-bgtlw4-20261215`, based on
`origin/optimal-noisy` at `8b02b041`; this note and
`verify_506_b_gt_l_lemmaw2.py` are committed on it (signed; see branch
history). Not merged into `optimal-noisy` or `main` by this packet.
