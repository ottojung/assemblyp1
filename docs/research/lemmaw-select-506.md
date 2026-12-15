# An `O(nL)` read-dependent selector for Lemma W via order-`<=4` shapes is
# impossible: order-4-blind in-class pairs exist at large `L`, and
# coordinate-query identification costs `omega(nL)` (#506, milestone 2, leaf O7)

Status: **research note, two proved impossibility results for the stated
selector classes (Theorem Blind: same-length both-in-class pairs with
identical order-`<=4` profiles exist for every `L >= 32`, so the order-`<=4`
profile map is not injective at general `L`; Theorem Imp-F: no
Theorem-A-kind selector (arbitrary batch-1 selection of `O(1)` coordinates,
conjunctive per-coordinate batch-2 threshold test) can satisfy Lemma W at
general `L`, at any runtime; Theorem QL: in the stated deterministic
oracle coordinate-query model, identifying a separating shape on binary
simple pairs needs `> L log` queries, i.e. `omega(n1 L)` work).** Session
50, 2026-12-15, branch `research/506-s50-o7select-20261215`, based on
`origin/optimal-noisy` at `cd2c8741` with
`origin/research/506-s50-o7adaptaudit-20261215` (audit commit `2d91e0d7`)
merged in. It attacks gap-map leaf O7 (Lemma W route (b): data-adaptive
shape selection, the residue left by
[lemmaw-adaptive-506.md](lemmaw-adaptive-506.md)). It does **not** prove
Lemma W, does not close O7 (O7 stays **OPEN**, E27 keeps its label),
proves no general word-RAM lower bound, and claims no milestone
completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0; Theorem A (adaptive
identification conditional on a full-family gap, selector cost
`Theta(n1 L^3)`) and Theorem B (`L <= 4` separation) in
[lemmaw-adaptive-506.md](lemmaw-adaptive-506.md), audited PASS with
repair R-A1 in [lemmaw-adaptive-506-review.md](lemmaw-adaptive-506-review.md);
candidate-only `O(1)` shapes closed negatively (Theorem OBS) in
[lemmaw-shapes-506.md](lemmaw-shapes-506.md) (audited with repairs, two
re-audits); Theorem L4/Theorem S and the census range in
[lemmaw4-506.md](lemmaw4-506.md) (audited PASS with repairs R1–R6);
identical-read-law characterisation Theorem R and Theorem E
(profile-equal pairs outside the class) in
[psound-noncentral-506.md](psound-noncentral-506.md) (audited PASS with
repairs R-1–R-4); the restricted shared check `Psi^sharp` in
[psound-selfcheck-506.md](psound-selfcheck-506.md) (audited, no FAIL).

Companion finite verifier:
[`verify_506_lemmaw_select.py`](verify_506_lemmaw_select.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point; 2,917 exact checks, under 1 s).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **verified finite** (exact bounded
computation; listed instances only), **evidence**, conjectures labelled
**open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`t = log2(1/delta) >= 3` for `0 < delta <= 1/8`, `ti = ceil(max(3,t))`,
`G = 10^9`, and the dispatch ceiling
`U = max{u0 in [0,n+L+1] : G u0^4 ti <= nL}` (width9 §0). A *shape* is
`J subset [0,L-1]` with `0 in J`, `1 <= |J| <= 4`; there are
`N_sh = sum_{s=1}^4 C(L-1,s-1)` shapes and
`N_tot = sum_J 4^{|J|}` DNA coordinates `(J,p)`. For a circular DNA word
`w` of length `>= L`, `P^J_w = counts_J(w)/|w|` is the normalised clean
`J`-profile; the noisy law of one read at `J` is `K^{tensor |J|} P^J_w`.
The class `C_506(L)` is the primitive circular DNA words of length
`h >= L` whose own-length `L`-spectrum fibre is a singleton (its
rotation class).

### Theorem Blind (order-4-blind in-class pairs; proved here)

*For every `L >= 32` there are a prime `h` with `2^{L-2} < h < 2^{L-1}`
and DNA words `S, g` of length `h`, both in `C_506(L)`, in distinct
rotation classes, with `P^J_S = P^J_g` for every order-`<=4` shape `J`
and every pattern. Hence the full order-`<=4` noisy profile gap
`gamma(S,g) = 0`. In particular the order-`<=4` profile map is **not
injective** on `C_506(L)` (same length) at general `L`: injectivity
fails for all `L >= 32` (threshold of this counting proof, not claimed
smallest). No both-in-class order-4-blind pair was previously known
(binary census `h <= 20`, `L = 5..12`, audited finite in
[lemmaw4-506.md](lemmaw4-506.md) §3); the pairs here have
`h = Theta(2^L)`, far outside the census range. They are nonconstructive
(pigeonhole over simple words, §2).*

### Theorem Imp-F (no Theorem-A-kind selector at any runtime; proved here)

*Define class `F_A(q)` (`q >= 1` fixed): a check that splits reads into
independent `R1` (`n1`) and `R2` (`n2`) batches, selects `<= q`
coordinates `x = (J,p)` (`|J| <= 4`) by an arbitrary deterministic rule
from `(g, R1, L, ti, n)` (any runtime), applies the length header
`L <= |g| <= U`, and accepts iff every selected coordinate satisfies
`|empirical^{(2)}_x - pred_x(g)| <= tau_x`, where the thresholds `tau_x`
(fixed given `(g,x,n2,ti)`) satisfy the per-coordinate completeness bound
`Pr[|empirical_x - pred_x| > tau_x] <= 2^{-ti-1}/q` for a Bernoulli
`pred_x` average — the property the universal threshold `tau_2` of
Theorem B has at `q = 1` (§3, verifier block [E]). Then **no check in
`F_A(q)` satisfies the same-length Lemma W soundness clause at general
`L`**: for the Theorem Blind pair (with `B = h > L`) and every
`n >= C N*(B,L,2^{-ti})` large enough that `U >= B` (elementary from the
definition of `U`, §3), the acceptance probability is at least
`1 - 2^{-ti-1} > 2^{-ti}`. A fortiori there is no `O(n1 L)` selector of
this kind proving Lemma W same-length at general `L`, and no such
selector identifies a separating shape on all in-class pairs (the blind
pair has none).*

This is stronger than a runtime lower bound for the class `F_A`
(statistical impossibility at any selection runtime), and it is exactly
the `gamma = 0` barrier named in [lemmaw-adaptive-506.md](lemmaw-adaptive-506.md)
§0/§5, now shown to occur inside the class at large `L`. It does not
rule out Lemma W predicates outside `F_A` (span-`L`/width-`L` statistics,
growing order, likelihood-ratio tests, or factored tests whose
thresholds lack the per-coordinate bound — the selection-encoding
loophole of §3, explicitly excluded here and absent from Theorems A/B).

### Theorem QL (oracle coordinate-query lower bound; proved here)

*In the deterministic oracle coordinate-query model of §4 (binary simple
pairs of length `m = L^2`; a query returns the exact count difference at
one binary coordinate; cost `n1` per query; the selector outputs one
shape), any selector that outputs a separating shape for every simple
truth `S` distinct from the candidate's class `[g]` must make
`> L*floor(log2 L)` queries on some input, for every `L >= 4096`. Hence its work exceeds `n1 L floor(log2 L) = omega(n1 L)`
as `L -> infinity`, uniformly in `n1 >= 1`.*

Theorem QL is a lower bound **in that model only**: aggregate/sketch
queries are outside it, randomised selectors are not covered, and no
transfer to general word-RAM is claimed. Its role is to show that even
on separable simple pairs (where Theorem A's selector succeeds
statistically at `Theta(n1 L^3)` cost), individual-coordinate access
cannot achieve `O(n1 L)`; the `F_A` impossibility above shows
sketch/aggregate selection cannot rescue the order-`<=4` shape-test
route either, because on blind pairs there is nothing to identify.

**Scope.** Lemma W in general and O7 remain **OPEN**; E27 keeps its
label; no other leaf is upgraded. What Theorem Blind resolves is the
injectivity question for the order-`<=4` profile map (§5): false for
`L >= 32` same-length; true for `L <= 4` (imported audited Theorem
L4D); open for `5 <= L <= 31` at general `h`. Lemma W itself needs
statistics beyond order `<=4` (§6).

## 1. Setting and imports (audited scopes)

Benchmark, read law, `C_506`, `N*`, Definition P/V and Lemma W are as in
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§1 and
[composition3-promise-506.md](composition3-promise-506.md) §1–§3
(imported, audited). Exactly `eps = 1/20` throughout.

Imported audited inputs used, at their stated scopes:

- (J1) Bernstein form of [lemmaw4-506.md](lemmaw4-506.md) §4.3
  (audited): for iid summands in `[-1,1]` with variance `<= 1`,
  `Pr[|mean - E| >= tau] <= 2 exp(-3 n tau^2/10)` for `tau <= 1`.
  Used only through the per-coordinate bound verified in block [E]
  for the universal threshold `tau_2 = sqrt(10(ti+6)/n2)`:
  `2 exp(-3(ti+6)) <= 2^{-ti-1}` (§3).
- (J2) Theorem L4D of [lemmaw-adaptive-506.md](lemmaw-adaptive-506.md)
  §4 (audited PASS with repair R-A1 in its review): at `L in {2,3,4}`
  no two distinct rotation classes, both in `C_506(L)`, share a
  normalised `D_L` law (same or cross length). Used in §5 only.
- (J3) Simple-pool count of [lemmaw-shapes-506.md](lemmaw-shapes-506.md)
  §2 Step 1 (audited with repairs R-A1–R-A5, re-audited R-B1/R-B2,
  second re-audited R-C1–R-C3): binary simple necklaces `G` of length
  `m = L^2` satisfy `|G| >= 2^m/(2m)` under condition (i)
  `L^8 <= 2^{L-3}`; simplicity implies class membership (Lemma S
  there, binary fibre = DNA fibre by [lemmaw4-506.md](lemmaw4-506.md)
  §1, audited). Used in §4 only.
- (J4) `N*` finiteness (no both-in-class pair with identical read laws,
  Theorem R of [psound-noncentral-506.md](psound-noncentral-506.md) §3,
  audited PASS with repairs R-1–R-4) and width-`L` coordinatewise
  variance obstruction of [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md)
  §5 (audited). Used in §§3, 6 at the cited scopes only.
- (J5) Bertrand's postulate (standard theorem, not a note import): for
  integer `n > 1` there is a prime `p` with `n < p < 2n`. Used in §2
  with `n = 2^{L-2}`; prime instances for `L <= 32` are verified finite
  in block [C].

Everything else is proved here or is finite (verifier).

## 2. Theorem Blind: counting simple words forces a blind pair

**Lemma Simple (DNA).** *Let `w` be a circular DNA word of length
`h >= L >= 2` whose `h` cyclic length-`(L-1)` windows are pairwise
distinct. Then `w` is primitive and lies in `C_506(L)`.*

*Proof.* Work in the de Bruijn graph on `(L-1)`-mers (vertices) with
edges the `L`-mers for `L >= 2` (for `L = 2` the vertices are letters;
the argument below is the same for `L >= 3`, which covers `L >= 32`).
The `L`-windows of `w` are edges `W_i -> W_{i+1}` between consecutive
`(L-1)`-windows `W_i`. Distinctness gives in-degree = out-degree = 1 at
every support vertex, and the support is the single directed cycle
`W_0 -> ... -> W_{h-1} -> W_0`. Any DNA word `x` of length `h` with
`D_L(x) = D_L(w)` traverses each support edge exactly once (Eulerian
circuit in a directed cycle), hence is a rotation of `w`: the
own-length fibre is `[w]`. If a nontrivial rotation fixed `w`, then
`W_s = W_0` for its shift `s != 0`, contradicting distinctness; so `w`
is primitive. [] (This is Lemma S of
[lemmaw-shapes-506.md](lemmaw-shapes-506.md) stated for alphabet size
4; the proof there is binary and otherwise identical. Finite instance:
verifier block [D].)

**Prime-length window collisions.** Let `h` be prime, `h > L-1`, and
`X` a uniform random linear DNA word of length `h` (each of the `4^h`
words equiprobable). For starts `i != j` in `Z_h` let `W_i` be the
cyclic length-`(L-1)` window at `i`. The equality `W_i = W_j` is the
`L-1` equations `X_{i+k} = X_{j+k}`, `k = 0..L-2`. Put `d = j-i != 0`.
Since `h` is prime, step `d` generates `Z_h`; in the cycle order
`i, i+d, i+2d, ...` of length `h`, equation `k` is the edge between
cycle positions `t_k = k d^{-1}` and `t_k+1` (indices mod `h`), and the
`t_k` are distinct because `k < h` and `d^{-1}` is invertible mod `h`.
Thus the equality graph is a set of `L-1 < h` distinct edges of one
`h`-cycle — a forest of rank `L-1`. Exactly `4^{h-(L-1)}` words satisfy
it: `Pr[W_i = W_j] = 4^{-(L-1)}` for every pair `i != j`.

**Count.** By the union bound over the `C(h,2)` pairs, the fraction of
words with a repeated `(L-1)`-window is at most
`C(h,2) 4^{-(L-1)}`. If `h < 2^{L-1}` then
`2*C(h,2) = h(h-1) < h^2 < (2^{L-1})^2 = 4^{L-1}`, so the fraction is
`< 1/2` and more than `4^h/2` linear words have distinct windows. Each
such word's rotation class has exactly `h` linear representatives
(Lemma Simple: primitive), so the number of favourable rotation
classes — all in `C_506(L)` by Lemma Simple — exceeds `4^h/(2h)`.

**Profile pigeonhole.** Map each favourable class to its normalised
order-`<=4` profile vector `(P^J_w)_{J,p}`, an element of
`({0,1/h,...,1})^{N_tot}`: at most `(h+1)^{N_tot}` vectors.
Note `N_tot(L) <= 45 L^3` for `L >= 32`: the `s=4` term is
`256*C(L-1,3) <= (128/3)L^3`, the `s=3` term `64*C(L-1,2) <= 32L^2 <= L^3`,
and the `s<=2` terms `16(L-1)+4 <= L^3` (verifier block [A]).
We show `4^h/(2h) > (h+1)^{N_tot}`, i.e. `4^h > 2h (h+1)^{N_tot}`:
since `h < 2^{L-1}` (so `h+1 <= 2^{L-1}` and `2h < 2^L`),
`2h (h+1)^{N_tot} < 2^L (2^{L-1})^{N_tot} = 2^{L+(L-1)N_tot}`; since
`h > 2^{L-2}` (so `h >= 2^{L-2}+1` and `2h >= 2^{L-1}+2`),
`4^h = 2^{2h} >= 2^{2^{L-1}+2}`. It suffices that
`2^{L-1} >= L+(L-1)N_tot`; with `N_tot <= 45L^3` the right side is
`<= 45L^4-45L^3+L <= 45L^4`, and `2^{L-1} > 45L^4` for all `L >= 32` by
induction (base `2^31 = 2147483648 > 45*32^4 = 47185920`; step uses
`2L^4 > (L+1)^4`, i.e. with `t = L-6`,
`2L^4-(L+1)^4 = t^4+20t^3+138t^2+356t+191 > 0` for `L >= 6`;
verifier block [B]). Bertrand (J5) with `n = 2^{L-2}` supplies the
prime. Pigeonhole gives two distinct rotation classes with the same
profile vector; representatives `S, g` satisfy the theorem. []
(Threshold note: the exact exponent inequality used above,
`2^{L-1} >= L+(L-1)N_tot(L)`, fails at `L = 24` and holds for
`L = 25..60` (verifier block [C]); `L >= 32` is the threshold proved
here via the
`45L^3` bound and the clean induction. No smallest threshold is
claimed.)

## 3. Theorem Imp-F: blind pairs defeat the `F_A(q)` test class

**Class `F_A(q)` (precise).** Fix `q >= 1`, `L`, `ti >= 3`, split
`n = n1 + n2` with `n1, n2 >= 1`, batches independent. A check in
`F_A(q)` has: (i) a header accepting only `L <= |g| <= U` (U as in §0);
(ii) a selector that is an arbitrary deterministic function of
`(g, R1, L, ti, n)` outputting at most `q` coordinates
`x_r = (J_r, p_r)`, `|J_r| <= 4` (no runtime restriction in this
theorem); (iii) a conjunctive batch-2 test accepting iff
`|empirical^{(2)}_{x_r} - pred_{x_r}(g)| <= tau_{x_r}` for all `r`,
where `pred_x(g) = (K^{tensor |J|} P^J_g)[p]` and the fixed thresholds
satisfy, for every coordinate `x`,
`Pr_{Bernoulli(pred_x)}[|empirical_x - pred_x| > tau_x] <= 2^{-ti-1}/q`.
Clause (iii)'s bound is exactly the per-coordinate completeness
property of the universal threshold `tau_2 = sqrt(10(ti+6)/n2)` at
`q = 1` used in Theorem B of [lemmaw-adaptive-506.md](lemmaw-adaptive-506.md):
by (J1) the failure probability is `<= 2 exp(-3(ti+6)) <= 2^{-ti-1}`,
since `3(ti+6) >= (ti+2) ln 2` follows from `ln 2 < 7/10`
(`(65/24)^7 > 2^10`, verifier blocks [E]/[C] style). Theorem A's
batch-2 test at a threshold `< gamma/4` has the same per-coordinate
form; it is a check of `F_A` when the threshold is a function of
`(g,x,n2,ti)` satisfying the bound (for example `tau_2` whenever
`tau_2 < gamma/4`), whereas a threshold read off the unknown `gamma`
itself is not fixed in the sense of clause (iii) (audit repair R2,
2026-12-15: the earlier sentence said only "conditional on its gap").
Tests whose thresholds lack the uniform per-coordinate bound are
**outside** `F_A` (see loophole below).

*Proof of Theorem Imp-F.* Fix `L >= 32`, a Theorem Blind pair
`S, g` (length `h`, `B := h > L`), `delta <= 1/8`, `ti`. Suppose a check
in `F_A(q)` satisfies Lemma W's same-length soundness clause: at
`n >= C N*(B,L,2^{-ti})` (some absolute `C >= 1`, failure `2^{-ti}`),
truth `S`, candidate `g` (not a rotation of `S`), acceptance
probability `<= 2^{-ti}`. Choose `n` also with `U >= B`: this holds
once `G B^4 ti <= nL` and `B <= n+L+1` (then `B` itself is in the set
maximising `U`), i.e. for all large `n`; `N*` is finite by (J4), so
such `n` with `n >= C N*` exist. The header passes (`L <= h <= B <= U`).
Condition on `R1`, hence on the selected coordinates (batch 2 is
independent). For every coordinate `x`, the clean profiles agree
(`P^J_S = P^J_g`), so the noisy means agree,
`E_S[Z_x] = pred_x(g)`, and `Z_x` is Bernoulli(`pred_x`) under `S`
exactly as under `g`. By clause (iii) and a union bound over the
`<= q` coordinates, rejection given the selection has probability at
most `q * 2^{-ti-1}/q = 2^{-ti-1}`; hence acceptance, conditional and
unconditional, is at least `1 - 2^{-ti-1} > 2^{-ti}` (for `ti >= 3`,
`2^{ti+1}-1 > 2` after multiplying by `2^{ti+1}`; verifier block [E]).
This contradicts soundness. The selected coordinates all have true gap
`0`: the selector identifies no separating shape, at any runtime. []
Corollaries: no `O(n1 L)` selector in `F_A(q)` proves Lemma W
same-length at general `L`; sketching/group-testing selection *within*
`F_A` cannot help (the argument never inspects how the coordinates were
chosen); the `Theta(n1 L^3)` Theorem A selector also fails on this
pair (its `(A-cond)` requires `gamma > 0`).

*Loophole, stated honestly.* If thresholds `tau_x` are allowed to vary
without the uniform per-coordinate bound, a selector that can
distinguish the read laws `q_S != q_g` from `R1` (they differ: `D_L`
differs, both words being in class) could encode its batch-1 decision
in the choice of a lenient vs. strict coordinate. Such checks are not
in `F_A` and are not ruled out here; they are also not the tests of
Theorems A/B. Arbitrary factored tests with equal marginal profiles
but different joint laws are the subject of the R-B1 correction in
[lemmaw-shapes-506.md](lemmaw-shapes-506.md) §3; `F_A`'s conjunctive
per-coordinate form is immune to that issue because the union bound
uses only the identical Bernoulli marginals.

## 4. Theorem QL: `omega(n1 L)` in the oracle coordinate-query model

**Model Q (precise).** Fix `L >= 4096`, binary sub-alphabet `{A,C}`,
`m = L^2`, `G` the binary simple necklaces of length `m` (J3; all in
`C_506(L)`, `B = m > L`). A *binary coordinate* is `(J,p)` with
`J` a shape, `p in {A,C}^J`; there are
`N_c = sum_{s=1}^4 C(L-1,s-1) 2^s <= 16 N_sh <= 64 L^3` (J3's bound).
The selector knows the candidate `g in G` and accesses the truth `S`
only through an oracle: query `x` returns the exact integer
`Delta_x = counts_x(S) - counts_x(g)`. It is a deterministic decision
tree (each node queries one coordinate; the leaf outputs one shape);
its cost is `n1` per query (one batch-1 scan to evaluate a coordinate,
the Theorem A charging). It is *correct* if the output shape `J`
satisfies `counts_J(S) != counts_J(g)` for every `S in G` with
`S != [g]` (`S = [g]` is excluded: no shape separates a truth from its
own rotation class, and the counting argument below already uses
`S != [g]`; audit repair R1, 2026-12-15). Randomised
trees, aggregate queries and direct read access are outside Model Q.

**Counting lemma.** *Let `ell = floor(log2 L)`, `Q(L) = L*ell`,
`Q' = Q(L)+16`. There exists `g in G` such that for every coordinate
set `X` with `|X| <= Q'` there is `S in G`, `S != [g]`, with
`counts_x(S) = counts_x(g)` for all `x in X`.*

*Proof.* For a set `X` let `Bad_X = {g in G : the X-profile is unique
in G}`; `|Bad_X| <= (m+1)^{|X|}` (values per coordinate). The number of
sets `|X| <= Q'` is at most `(Q'+1) N_c^{Q'}`. It suffices that
`(Q'+1)(2m)[N_c(m+1)]^{Q'} < 2^m <= 2^m` against `|G| >= 2^m/(2m)`
(J3; condition (i) `L^8 <= 2^{L-3}` holds for `L >= 4096`: with
`ell >= 12` it suffices `8ell+11 <= 2^ell`, base `107 <= 4096` and
doubling induction; verifier block [F]). Bounds, for `L >= 4096`
(`2^ell <= L < 2^{ell+1}`): `N_c(m+1) <= 64L^3 * 2L^2 = 128L^5 < 2^{5ell+12}`;
`2m = 2L^2 < 2^{2ell+3}`; `Q'+1 = L*ell+17 <= L^2+1 <= 2^{2ell+3}`.
Hence the left side is at most `2^{(5ell+12)Q' + 4ell + 6}`. Now
`Q' <= L(ell+1)` and `4ell+6 < L`, so the exponent is
`< (5ell+12)(ell+1)L + L = L*P(ell)` with
`P(ell) = 5ell^2+17ell+13 <= 2^ell` for `ell >= 12` (base
`P(12) = 937 < 4096`; `2P(ell)-P(ell+1) = 5ell^2+7ell-9 > 0`), giving
exponent `< L*2^ell <= L^2 = m`. Some `g` lies outside every `Bad_X`.
(Finite grid instances: verifier block [F].)

*Proof of Theorem QL.* Let `g` be as in the counting lemma and suppose
the (deterministic, `g`-dependent) tree is correct with at most
`Q(L)` queries on the all-zero answer path. That path queries a set
`X_0` with `|X_0| <= Q(L)` and outputs a shape `J_out` with at most
`16` binary cells. `X = X_0 union cells(J_out)` has `|X| <= Q'`, so
some `S in G`, `S != [g]`, matches `g` on `X`. On input `S` every
oracle answer along the path is `0` (matching on `X_0`), by induction
the tree follows the zero path and outputs `J_out`, whose counts agree
— not separating, contradiction. Hence the zero-answer path has
`> Q(L)` queries; an input consistent with its first `Q(L)+1 <= Q'`
answers exists by the counting lemma, so a correct tree queries
`> Q(L) = L*floor(log2 L)` coordinates on some input (audit repair R3,
2026-12-15: this bridge from the zero path to a realised input was
implicit), work `> n1 L floor(log2 L)`. Since `floor(log2 L) -> infinity`, this is
`omega(n1 L)` uniformly in `n1 >= 1`. [] (The counting permits larger
`Q` (up to order `L^2/log L` with sharper bookkeeping); only `omega(nL)`
is claimed, and the gap to the `Theta(n1 L^3)` all-coordinates upper
bound in Model Q is open.)

## 5. Injectivity of the order-`<=4` profile map: exact status

- `L <= 4`: **injective** on both-in-class pairs, same and cross length
  (Theorem L4D, imported audited (J2); binary form Theorem L4 of
  [lemmaw4-506.md](lemmaw4-506.md), audited).
- `L >= 32`: **not injective**, same length, both in `C_506(L)`
  (Theorem Blind, proved here). The pairs are DNA words of prime
  length `h` in `(2^{L-2}, 2^{L-1})` with distinct `(L-1)`-windows.
- `5 <= L <= 31`, general `h`: **open**. Finite evidence only: binary
  census `h <= 20`, `L = 5..12` has no blind pair (audited finite,
  [lemmaw4-506.md](lemmaw4-506.md) §3); quaternary beyond screens open.
  Theorem Blind's counting does not reach this range (its sufficient
  inequality is a proof artifact threshold, §2 threshold note).
- Cross-length injectivity is moot for the order-`<=4` route: the
  same-length failure already defeats `F_A`. The audited cross-length
  factor-`L` (`lcm`) obstruction is unchanged and now secondary.
- Theorem E ([psound-noncentral-506.md](psound-noncentral-506.md) §3.2,
  audited) gives profile-equal pairs with the *longer* word outside
  `C_506(L)` (identical read laws). Theorem Blind is stronger for the
  selector question: profile-equal pairs with *both* words inside the
  class, so a candidate-side class gate (`Phi_L`) cannot rescue the
  order-`<=4` route — both candidates pass any class-membership gate,
  and the reads' order-`<=4` profiles cannot separate them at any
  sample size (Theorem Imp-F). The unrestricted-candidate Lemma W still
  needs such a gate for out-of-class candidates (open, `O(mL)` decision
  for `Phi_L`), independently of Theorem Blind.

## 6. What remains for Lemma W

The blind pair is separated by its full `D_L` laws (distinct classes
in `C_506(L)` have distinct own-length spectra), i.e. by span-`L` /
width-`L` information in principle (`q_S != q_g` as read laws) —
none of which is in `F_A`. The imported obstructions to those
routes are unchanged: the coordinatewise width-`L` deconvolved
statistic has per-coordinate variance `Theta(V^L)` with
`V = 3307/3136` on separating coordinates (the audited exact pinning;
`V < alpha^2 = (59/56)^2` is only the crude upper-bound base) and the
audited restricted-model obstruction (Theorem P3 item 4) fails the
named studentised width-`L` checks `Psi_W`/`Psi_N` at `C N*` (J4;
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5, audited; audit repair
R4, 2026-12-15: the variance base and the scope of the obstruction were
corrected); whether any
span-`L` functional separates uniformly at `C N*` with an `O(nL)`
implementation is open, and no such separation is proved here for the
blind pair's scale either (its `D_L` laws differ, but the noisy
width-`L` contraction gap `(14/15)^L/(2^L h)` against the `B^4/L`
scale is a lower bound only, not a separating statistic). Theorem QL additionally shows individual-coordinate
query access cannot implement separation in `O(n1 L)` even on
separable simple pairs (Model Q only). Lemma W, O7 and E27 are
therefore unchanged: **OPEN**.

## 7. Finite verifier

`python3 docs/research/verify_506_lemmaw_select.py` (2,917 exact
checks; integers/`Fraction`s only):

- [A] Coordinate counts `N_sh(32)=4992`, `N_tot(32)=1180980`,
  `N_coord_bin(32)=75766`; bounds `N_tot <= 45L^3`,
  `N_coord_bin <= 64L^3`, `N_sh <= 4L^3` for `L = 32..200`; termwise
  coefficient arithmetic (`128/3+2 <= 45`, `32L^2 <= L^3`,
  `16L+4 <= L^3`).
- [B] Threshold induction: base `2^31 > 45*32^4`; `2^{L-1} > 45L^4` and
  `2L^4 > (L+1)^4` for `L = 32..200`; expansion coefficients
  `2L^4-(L+1)^4 = t^4+20t^3+138t^2+356t+191` (`t = L-6`) recomputed
  from binomial coefficients, all positive.
- [C] Prime instances `L = 6..32`: deterministic trial-division prime
  `h` in `(2^{L-2}, 2^{L-1})`, union-bound integer form
  `2*C(h,2) < 4^{L-1}`; exponent condition at `L = 32`, failure at
  `L = 24`, and `2^{L-1} >= L+(L-1)N_tot(L)` for `L = 25..60`.
- [D] Finite simple instance at `h = 5`, `L = 3`: exactly `64 = 4^{5-2}`
  words with `W_0 = W_1` and with `W_0 = W_2` (exhaustive over `4^5`);
  example `AACGT` has distinct cyclic 2-windows and its `D_3` fibre
  over all DNA words of length 5 is its rotation set.
- [E] `ln 2 < 7/10` integer form; `tau_2` exponent linear form
  `30(ti+6) >= 7(ti+2)` and `1-2^{-ti-1} > 2^{-ti}` form for
  `ti = 3..500`; Bernstein exponent identity instances.
- [F] Query counting: `P(ell) <= 2^ell` and `2P(ell)-P(ell+1)` identity
  for `ell = 12..200`; `8ell+11 <= 2^ell`; on a grid
  `L = 4096..20000` (step 997) plus powers: `ell = floor(log2 L)`,
  `N_coord <= 64L^3`, `N_c(m+1) <= 2^{5ell+12}`,
  `(5ell+12)Q'+4ell+6 < L^2` for `Q' = L*ell+16`, `Q'+1` bound,
  OBS condition (i) `L^8 <= 2^{L-3}`.
- [G] Dispatch instances: integer fourth-root computation of `U`;
  `G B^4 ti <= nL` and `B <= n+L+1` imply `U >= B` at the listed
  parameter tuples.

The computations are the finite instances and exact constants listed;
the all-parameter statements are Theorems Blind, Imp-F and QL above.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20`, for Lemma W (same length,
`B`-scaled rate, all of `C_506` at general `L`, uniformly in `B > L` and
`0 < delta <= 1/8`): does there exist a worst-case `O(n1 L)` word-RAM
read-dependent selector (batch 1 chooses `O(1)` order-`<=4` shapes,
batch 2 tests them) identifying a separating shape with probability
`>= 1 - 2^{-ti-1}` — or is such a selector impossible in a precise
model? What remains for injectivity of the order-`<=4` profile map at
general `L, h`?

**Result.** Horn (2), in two precise models, with injectivity resolved
negatively at large `L`. (i) Theorem Blind (proved here): for every
`L >= 32` there are same-length DNA pairs, both in `C_506(L)`, with
identical normalised order-`<=4` profiles (`gamma = 0`); the order-`<=4`
profile map is not injective at general `L`. (ii) Theorem Imp-F
(proved here): no selector in the precisely defined Theorem-A-kind
class `F_A(q)` (arbitrary batch-1 selection, conjunctive per-coordinate
batch-2 threshold test with the Theorems A/B completeness bound) can
satisfy Lemma W same-length at general `L`, at any runtime — a
fortiori none with `O(n1 L)` work; sketching inside `F_A` cannot help.
(iii) Theorem QL (proved here): in the deterministic oracle
coordinate-query model, identifying a separating shape on binary
simple pairs needs `> L floor(log2 L)` queries, work
`omega(n1 L)`. Lemma W in general (outside `F_A` / Model Q) and O7
remain **OPEN**; E27 keeps its label; no other leaf is upgraded.

**Epistemic class.** Theorems Blind, Imp-F, QL and Lemma Simple (DNA):
proved here (exact rational/integer counting; constants and thresholds
in verifier blocks [A]–[G]). Imports (J1)–(J4): audited at the scopes
cited. Bertrand (J5): standard theorem. Finite instances (prime-length
window counts, fibre singleton, grid inequalities): verified finite.
The `O(nL)` selector existence question for Lemma W predicates
*outside* `F_A`/Model Q, injectivity for `5 <= L <= 31`, and a
randomised Model-Q lower bound: **open**. Not Lean. No general
word-RAM lower bound is claimed.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; Lemma W quantifiers of
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0 (`B > L`,
`L <= |g| <= U`, failure `2^{-u}`, run at `u = ti`); Theorem Imp-F
restricted to class `F_A(q)` as defined in §3 (per-coordinate threshold
bound built in, matching Theorems A/B); Theorem QL restricted to
Model Q as defined in §4 (deterministic, exact coordinate oracle,
`n1` charged per query, binary simple subfamily).

**Evidence.** §§2–4 proofs; `verify_506_lemmaw_select.py` (2,917 exact
checks): [A] coordinate counts/bounds, [B] threshold induction and
expansion, [C] prime instances and union bound, [D] simple-word finite
instance, [E] batch-2 threshold algebra, [F] query-counting bounds,
[G] dispatch instances.

**Failed approaches.**
- Proving injectivity of the order-`<=4` profile map at general `L` by
  counting in the other direction: the counting actually forces
  collisions (Theorem Blind). The audited census (`h <= 20`) cannot
  extend to `h = Theta(2^L)`; small-`h` injectivity evidence is
  consistent with, and does not contradict, large-`h` blindness.
- An `O(n1 L)` sketch/group-testing selector inside `F_A`: refuted
  statistically by Theorem Imp-F (selection information is irrelevant
  once batch 2 sees only blind coordinates). The product-weight sketch
  noise obstacle of [lemmaw-adaptive-506.md](lemmaw-adaptive-506.md)
  §5 (labelled heuristic there) is superseded for `F_A` by this proof,
  but remains heuristic for selectors outside `F_A`.
- Extending Theorem QL beyond Model Q (aggregate queries, randomised
  trees, general word-RAM): not proved; aggregate queries are exactly
  the sketch loophole, closed for the `F_A` test form by Theorem Imp-F
  but open for general Lemma W predicates.
- A candidate-side class gate as rescue for the order-`<=4` route:
  both blind-pair words are in `C_506(L)`, so the gate passes the wrong
  candidate; Theorem E's out-of-class pairs are a separate, still-open
  gate problem (§5).

**Recommended next packet.** (i) Lemma W outside `F_A`: a span-`L`/
width-`L` or growing-order statistic with proved uniform `C N*`
separation at `B` close to `L` (the two-run variance scale) and a
worst-case `O(nL)` implementation for all `n >= 1` (hashing pattern
frequencies without a `4^L` table); the blind pair (Theorem Blind) is a
mandatory test instance — any proposed statistic must separate it via
`D_L` while retaining uniform bounds at `B ~ L`. (ii) Injectivity for
`5 <= L <= 31`: extend the counting (de Bruijn-sequence counts via the
BEST theorem) or prove determination in the `h <= 2^{L}` regime.
(iii) Randomised selectors in Model Q (Yao lower bound) and aggregate-
query models strictly between Model Q and general word-RAM.
(iv) Out-of-class candidates (`Phi_L` decision in `O(mL)`), unchanged.

**Branch and commit.** `research/506-s50-o7select-20261215`, based on
`origin/optimal-noisy` at `cd2c8741` with
`origin/research/506-s50-o7adaptaudit-20261215` merged in; this note,
`verify_506_lemmaw_select.py`, and the §O7 progress entry are committed
on it (signed; see branch history). Not merged into `optimal-noisy` or
`main` by this packet.
