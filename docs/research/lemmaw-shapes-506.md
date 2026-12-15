# `O(1)` candidate-chosen order-4 shapes cannot certify Lemma W: a same-length
counting obstruction at every fixed shape budget (#506, milestone 2, leaf O7)

Status: **research note, one proved obstruction (Theorem OBS) plus exact
finite instances; independently audited with repairs R-A1–R-A5 in
[lemmaw-shapes-review-506.md](lemmaw-shapes-review-506.md) (repairs applied
here), re-audited with correction R-B1 in
[lemmaw-shapes-reaudit-review-506.md](lemmaw-shapes-reaudit-review-506.md)
(the function-identity step repaired to the joint-profile form; thresholds
for the factored consequence are the `L_0^joint(q)` of §3), and
second-re-audited with repairs R-C1–R-C3 in
[lemmaw-shapes-reaudit2-review-506.md](lemmaw-shapes-reaudit2-review-506.md)
(middle-factor wording corrected; joint persistence condition (iii_J)
made explicit; superseded paragraph marked; no explicit joint
threshold asserted for `q >= 5`).** Session 50,
2026-12-15,
branch `research/506-s50-lemmawa-20261215`, based on
`origin/optimal-noisy` at `0a47ebd7` with `origin/optimal-noisy` at
`fea3fd86` (including the audited [lemmaw4-506.md](lemmaw4-506.md)
packet) merged in. It answers route (a) of the Lemma W
question — shapes chosen from the candidate alone — in the negative for
every fixed shape budget, on the binary same-length class. It does **not**
prove Lemma W, does not close O7, proves no general lower bound (the
obstruction is for the stated `O(1)`-shape check class only), and claims
no milestone completion. Exactly `epsilon = 1/20`; no Lean.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0; the span-`L` attack
(order-2/order-3 obstructions, route (a) named) in
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5–§6; the reflection identity
in [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) (audited PASS with
repairs); fixed order 4 with no blind pair on the census ranges, Theorem S
(same-length separation at `C = 3 x 10^6` by the full `Theta(L^3)` family),
and the two named obstructions (`Theta(L^3)` shapes, not `O(nL)`;
cross-length factor `L` via the integrality gap `1/lcm(h,m)`, attained by
the two-run family at `4/lcm`) in [lemmaw4-506.md](lemmaw4-506.md),
audited PASS with repairs R1–R6 in
[lemmaw4-audit-506.md](lemmaw4-audit-506.md) §§3–5; the restricted shared
check `Psi^sharp` in [psound-selfcheck-506.md](psound-selfcheck-506.md)
(audited, no FAIL) §§1–2.

Companion finite verifier:
[`verify_506_lemmaw_shapes.py`](verify_506_lemmaw_shapes.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point; 350 exact checks, about 6 s).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **verified finite** (exact bounded
computation; listed instances only), **evidence**, **open**.

## 0. Result

Fix `L >= 5` and the binary sub-alphabet `{A,C}` (the DNA fibre of a
binary word equals its binary fibre, [lemmaw4-506.md](lemmaw4-506.md) §1,
audited). A *shape* is `J subset [0,L-1]` with `0 in J` and
`1 <= |J| <= 4`; write `counts_J(w)[p]` for the pattern counts of the
circular word `w` at `J` (`p in {A,C}^J`), `mu_J(w) = sum_t prod_{j in J}
x_{t+j}` for the `+-1` moment (`x = +1` on `A`, `-1` on `C`), and
`N_sh = #{shapes} = sum_{s=1}^4 C(L-1,s-1) <= 4L^3`.

A *candidate-chosen `q`-shape rule* is a map
`R: (g, L) -> F(g) subset shapes` (it may also depend on fixed parameters
such as `u`, `n`, `delta`, but on nothing read- or truth-dependent) with
`|F(g)| <= q` for a fixed absolute `q >= 1`. A *factored `q`-shape check*
based on `R` accepts or rejects `g` through a fixed function of the
empirical pattern profiles at the shapes in `F(g)`, the predicted pattern
profiles of the candidate `g` at those shapes, and fixed parameters
(`L`, `u`, `n`, `delta`): the candidate enters only through its predicted
`F(g)`-profiles (plus its length header); this includes the
threshold/moment form of Theorem S restricted to `F(g)`, and any
most-extreme-profile or structure-certified selection of the shapes.
The rule `R` is deterministic, as is the Lemma W predicate; read-
independent randomized shape draws are not covered (audit repair R-A1).

**Theorem OBS (same-length obstruction for every fixed `q`; proved
here).** *For every fixed `q >= 1` there is a threshold `L_0(q)` (for
the factored-check consequence, a joint threshold `L_0^joint(q)`,
finite for every fixed `q` with no explicit value asserted for
`q >= 5`; §3) such that for every `L >= L_0(q)`, with `m = L^2`, there is a binary word `g`
of length `m` in `C_506(L)` such that for every set `F` of at most `q`
shapes there is a binary word `S` of length `m` in `C_506(L)`, not a
rotation of `g`, with*

```
counts_J(S) = counts_J(g)   for every J in F.
```

*Consequently the noisy marginal gap at every shape of `F` is exactly
`0` (per-shape marginal laws agree; joint laws across shapes need not —
§3), and every complete factored `q`-shape check (`R` any deterministic
`q`-shape rule) accepts `g` under the truth `S` with probability
`>= 1 - 2^-u` at `n >= C N*(B,L,2^-u)` and `L >= L_0^joint(q)` (the
joint-profile threshold of the §3 correction, with `g` chosen by the
joint-profile count there: `53, 104, 257, 1155` for
`q = 1..4`, equal to `L_0(q)` for `q = 1, 2`) — violating rejection at
failure `2^-u`. For `L_0(q) <= L < L_0^joint(q)` the displayed
marginal-profile statement still holds, but the factored-check consequence
is not established by it (§3 correction, repair R-B1). The total
evaluation cost `O(q n L)` is not the issue; the chosen shapes simply do
not separate.*

The proof (§§1–2) is a counting argument over *simple* binary necklaces
(those with pairwise distinct `(L-1)`-windows), which lie in
`C_506(L)` (§1). Explicit sufficient thresholds for the displayed
marginal-profile statement are in §5 (verifier
block [E]): e.g. `q = 1` works from `L = 53` (`m = 2809`), `q = 2` from
`L = 104`, `q = 6` from `L = 306` (the joint thresholds for the
factored-check consequence are in §3). The statements for small `L` are
covered by named-rule finite instances (§5, verifier block [C]), which
are evidence for the mechanism, not the theorem.

**Exactly which rules are defeated.** Theorem OBS defeats every
candidate-only (`g`- and `L`-dependent) deterministic selection of at
most `q` order-`<=4` shapes, for
each fixed `q`, at all `L >= L_0(q)` for the marginal-profile statement
and `L >= L_0^joint(q)` for the factored-check consequence (§3
correction; `q = 1, 2` coincide) — including (i) most-extreme-profile
rules (largest cell, largest uniform-relative cell, largest moment),
(ii) fixed families (a single consecutive block, the top lag `(0,L-1)`,
any fixed `q` shapes), and (iii) shapes certified by any structure
computed from `g` alone. It does **not** defeat: rules whose shape count
grows with `L`; shape selection that depends on the reads; order-`>=5`
or span-`L` (full-window) statistics; or `L < L_0(q)` (in particular at
`L <= 4` the full family has `<= 15` shapes, so an `O(1)` rule can be the
full family there, and Theorem L4 of [lemmaw4-506.md](lemmaw4-506.md) —
audited — says no both-in-class order-4-blind pair exists at all).

**Cross-length.** The obstruction is already same-length, so no
cross-length device repairs route (a). For completeness: the
`h_min` information from width-9 recovery determines `h` only up to a
multiple `b h_min`, so `lcm(h,m)` stays estimator-blind and a computable
threshold must majorise it by `hm <= Bm`, losing exactly a factor `L`
against the `B^4/L` scale of `N*` ([lemmaw4-506.md](lemmaw4-506.md) §4.4,
audited). The `1/lcm` scale is attained (two-run family, gap exactly
`4/lcm`); whether both-in-class cross-length pairs with
`lcm ≍ B^2` and gap `Theta(1/lcm)` exist is **open** there and is not
needed here.

**Relation to Theorem S.** Nothing here contradicts the audited
same-length separation by the full family (`C = 3 x 10^6`, conditional
on injectivity of the full moment vector): the partners `S` above differ
from `g` at shapes outside `F` (the census says the full vector does
separate on its range). The point is exactly the runtime obstruction of
[lemmaw4-506.md](lemmaw4-506.md) §4.5 sharpened: the full family is
`Theta(L^3)` shapes, hence not `O(nL)` at `n = 1`; and no `O(1)`-shape
subfamily chosen from `g` alone separates either, for large `L`.

Lemma W stays **OPEN**; O7 is unchanged.

## 1. Setting and the simple-necklace class

Benchmark, read law, `C_506`, `N*`, `(P-complete)`/`(P-sound)` and
Definition P/V are as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md)
§0/§1 and [psound-selfcheck-506.md](psound-selfcheck-506.md) §1
(imported, audited). A word `w` (circular, length `m >= L`) is *simple*
if its `m` length-`(L-1)` windows are pairwise distinct.

**Lemma S (simple implies in class).** *A simple binary word `w` of
length `m >= L` is in `C_506(L)`.*

*Proof.* The DNA fibre equals the binary fibre
([lemmaw4-506.md](lemmaw4-506.md) §1, audited), so work binary. The
length-`L` windows of `w` are edges of the de Bruijn graph on
`(L-1)`-mers; since the `(L-1)`-windows are distinct, every vertex of
the support has out-degree and in-degree exactly `1`, and the support is
the single directed cycle traced by `w`. Any binary `x` with
`D_L(x) = D_L(w)` traces an Eulerian circuit using each support edge
once, hence is a rotation of `w`. So the own-length fibre is `[w]`. `[]`

(Consistency check: the word `CAACAAACAAAA` at `L = 7` whose fibre is
`{[S], [rev S]}` in [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §3.3
has only 10 distinct 6-windows, so it is not simple; verified finite,
block [B]. Simplicity is sufficient, not necessary, for class
membership — the audit repair R3 of
[b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md).)

Periodicity: a simple word is primitive (a period `p < m` would repeat
every window after `p` shifts). Let `G` be the set of simple primitive
binary necklaces of length `m`.

## 2. Counting proof of Theorem OBS

Fix `q >= 1` and put `m = L^2` (so `m <= 2^{L-1}` for `L >= 10`).

**Step 1: many simple necklaces.** For a uniform linear binary word of
length `m` and `d != 0 (mod m)`, the event that the `(L-1)`-windows at
starts `s` and `s+d` agree imposes the `L-1` equalities
`w_{s+i} = w_{s+d+i}`, `i = 0..L-2`. The equality graph on `Z_m` has
edges `{x, x+d}` for `x` in an interval `I` of `L-1` consecutive
residues; the `L-1` edges are distinct, since a repeated unordered edge
would require `2d = 0 (mod m)` with both endpoints in `I`, impossible as
`L-1 < m/2` for `m = L^2`, `L >= 5`. On each of the `g_0 = gcd(d,m)`
step-`d` cosets (cycles of
length `c = m/g_0 >= 2`), the `e_r` edges present form a subgraph of the
cycle: a forest of rank `e_r` if `e_r < c`, and rank `c-1` if `e_r = c`.
Hence the total rank is `(L-1) - #{r : e_r = c} >= (L-1)/2`, because
`#{r : e_r = c} * c <= sum_r e_r = L-1` and `c >= 2`. So
`Pr[window_s = window_{s+d}] = 2^{-rank} <= 2^{-(L-1)/2}`. Union bound
over the `< m^2` pairs `(s,d)`:

```
#{non-simple linear words} / 2^m  <=  m^2 2^{-(L-1)/2} = L^4 2^{-(L-1)/2}.
```

Condition (i) `L^8 <= 2^{L-3}` makes this `<= 1/2` (audit repair R-A2:
the originally stated `L^8 <= 2^{L-2}` gives only `<= 2^{-1/2}`). Each
simple necklace
has exactly `m` linear representatives, so

```
|G| >= 2^m / (2m).                                          (1)
```

**Step 2: few profile classes per shape set.** For a set `F` of shapes
with `|F| <= q`, the combined profile
`(counts_J(w))_{J in F}` has at most
`prod_{J in F} (m+1)^{2^{|J|}} <= (m+1)^{16q}` possible values (each
cell count lies in `[0,m]`). Let `Bad_F` be the set of `g in G` whose
combined profile at `F` is unique in `G`. Then

```
|Bad_F| <= (m+1)^{16q}.                                     (2)
```

**Step 3: union over shape sets.** The number of sets `F` with
`|F| <= q` is `sum_{i<=q} C(N_sh, i) <= (q+1) N_sh^q <= (q+1)(4L^3)^q`
(each term `C(L-1,s-1) <= L^3` for `s <= 4`). If

```
(q+1)(4L^3)^q (m+1)^{16q} < 2^m/(2m),                       (3)
```

then `union_F Bad_F != G`, so some `g in G` lies outside every
`Bad_F`: for every `F` with `|F| <= q` there is another
`S in G`, `S` not a rotation of `g`, with equal profiles at every
`J in F`. By Lemma S both are in `C_506(L)`. This proves the displayed
existence in Theorem OBS modulo the threshold analysis.

**Thresholds.** With `m = L^2`, (3) is condition (ii) of §5:
`(q+1)(4L^3)^q (L^2+1)^{16q} (2L^2) < 2^{L^2-1}`. The three conditions
persist for all larger `L`:
(i) `C(L) = 2^{L-3}/L^8` satisfies
`C(L+1)/C(L) = 2L^8/(L+1)^8 >= 1` under condition (iv)
`(L+1)^8 <= 2L^8`;
(ii) writing (3) as `A(L) < B(L)` with `B(L) = 2^{L^2-1}`, one has
`B(L+1)/B(L) = 2^{2L+1}` and
`A(L+1)/A(L) <= ((L+1)/L)^{35q+2}` — using
`((L+1)^2+1)/(L^2+1) <= ((L+1)/L)^2` (cross-multiplying is
`L^2 <= (L+1)^2`; the middle factor itself is `> 1`), hence the ratio
is at most `((L+1)/L)^{3q+2} ((L+1)/L)^{32q} = ((L+1)/L)^{35q+2}`
(audit repairs R-A3/R-C1: the originally displayed comparison
`(L^2+1)/((L+1)^2+1) <= (L/(L+1))^2` is reversed, and an earlier
"`< 1`" phrase for the middle factor was false) — so under condition (iii)
`(L+1)^{35q+2} <= 2L^{35q+2}` the ratio `A/B` does not increase;
(iii) `((L+1)/L)^{35q+2}` is decreasing in `L`, so (iii) persists.
Existence of `L_0(q)` also follows from the limit
`L^2 ln 2 - 35q ln L -> infinity`; the verifier block [E] exhibits the
exact integer thresholds for `q = 1..6` and checks (i)–(iv) there and
on the next 50 values. `[]`

## 3. From equal profiles to zero gap and identical acceptance event

Fix `g` as in Theorem OBS, a rule `R`, `F = F(g)`, and the partner `S`
for this `F` (same length `m`, so `B = m > L` is in Lemma W's slice).
Clean pattern distributions at `J in F` are `(1/m) counts_J(w)` under
`w in {g, S}` — equal by construction. The noisy `J`-marginal of one
read is the pushforward under the coordinatewise channel
`K^{tensor |J|}`, hence also equal; in particular every noisy moment
gap `(14/15)^{|J|} (mu_J(S) - mu_J(g))/m` is exactly `0` (the eigenvalue
`14/15` and factorisation are audited in
[lemmaw4-audit-506.md](lemmaw4-audit-506.md) §4). This is below the
separation scale of Theorem S (`>= 2(14/15)^4/B` at a separating shape,
threshold `(14/15)^{|J|}/m`): no shape in `F` can reject `g` against
`S` by a marginal gap at any `n`.

The acceptance conclusion uses a factored check, not identical laws
(audit repair R-A1: per-read *joint* laws across shapes in `F` need not
agree under `g` and `S` — only the per-shape marginals do; the audit
verifier block [F] gives an exact counterexample pair).
(**Superseded in general by the correction below (R-B1/R-C3): the
common-shape-set step in the next sentence is invalid as written.**) A factored
`q`-shape check's acceptance event is a fixed function of the empirical
`F`-profiles and the candidate's predicted `F`-profiles; equal profiles
make the functions for candidates `g` and `S` identical, so
`Pr_S[accept g] = Pr_S[accept S] >= 1 - 2^-u` by `(P-complete)` for the
truth `S in C_506(L)` at `n >= C N*(B,L,2^-u)` (the length headers agree:
`|g| = |S| = m <= U` at the promise scale), contradicting `(P-sound)`
(acceptance `<= 2^-u` for `u >= 3`). The runtime is
`O(q n L)` for evaluating `q` shapes; Theorem OBS is a statistical
obstruction for the stated check class, not a runtime lower bound. `[]`

**Re-audit correction (2026-12-15, R-B1: the function identity needs a
common shape set).** The identity of acceptance functions above is valid
only when both candidates are evaluated at the *same* shape set `F`. The
rule gives `F(g)` for candidate `g` and `F(S)` for candidate `S`, while
`(P-complete)` for the truth `S` is a statement about `F(S)`; so the step
`Pr_S[accept g] = Pr_S[accept S] >= 1 - 2^-u` is not justified as written.
Equal per-shape profiles do not even give equal acceptance probabilities
at a fixed `F`: the empirical profile vector at `F` is a function of the
per-read joint law across the shapes of `F`, and that joint law can differ
while every per-shape marginal agrees (the exact joint TV `5488/16875` at
`L = 5`, verifier block [F] of
[lemmaw-shapes-review-506.md](lemmaw-shapes-review-506.md)). An explicit
factored check: at `F = {(0,1),(0,2)}` accept iff the empirical count of
`CA` at `(0,1)` and of `CC` at `(0,2)` are both zero; the predicted
profiles at `F` are the same for `g = AAAACCACCC` and `S = AAACAACCCC`,
but the acceptance probability is `(255707/360000)^n` under `g` and
`(679313/1080000)^n` under `S`
([verify_506_lemmaw_shapes_reaudit.py](verify_506_lemmaw_shapes_reaudit.py)
block [B]).
What *is* true is the joint-profile form: if the partner `S` has the same
joint pattern profile as `g` on the union of the shapes in `F` (at most
`4q` coordinates), then the whole empirical `F`-profile vector has the
same law under the truths `g` and `S`, hence
`Pr_S[accept g] = Pr_g[accept g] >= 1 - 2^-u` by `(P-complete)` for the
truth `g` (no use of `F(S)` is needed). The counting of §2 gives such a
partner with `(m+1)^{16q}` replaced by `(m+1)^{16^q}`: with
`U_F = union_{J in F} J`, `|U_F| <= 4q`, at most `(m+1)^{2^{|U_F|}}` joint
profiles are possible, so `|Bad_F| <= (m+1)^{16^q}`, and the union bound
over the `<= (q+1)(4L^3)^q` sets `F` is condition
(ii') `(q+1)(4L^3)^q (L^2+1)^{16^q} (2L^2) < 2^{L^2}`. Persistence of
(ii') uses the joint analogue (iii_J)
`((L+1)/L)^{3q+2+2*16^q} <= 2^{2L+1}` (repair R-C2: the middle-factor
bound of §2 gives joint ratio exponent `E_q = 3q+2+2*16^q`, not
`35q+2`, so (iii) as before is not by itself the joint persistence
condition; (iii_J) first holds at `L = 5, 19, 77, 308` for `q = 1..4`,
holds at each threshold below, and persists since
`((L+1)/L)^{E_q}` decreases in `L` while `2^{2L+1}` increases).
With (i), (ii'), (iii), (iv) (and (iii_J) holding at the point) the
smallest `L` is `L_0^joint(q) = 53, 104, 257, 1155` for
`q = 1..4` (exact integers,
[verify_506_lemmaw_shapes_reaudit.py](verify_506_lemmaw_shapes_reaudit.py)
block [D], independently recomputed in
[verify_506_lemmaw_shapes_reaudit2.py](verify_506_lemmaw_shapes_reaudit2.py)
block [D]); for every fixed `q` a threshold is finite (all conditions
eventually hold simultaneously, then persist by (i), (iv), (iii) and
(iii_J)), but **no explicit value is asserted for `q >= 5`**.
For `q = 1` the joint profile is the marginal profile and `q = 2` keeps its
displayed threshold; the table of §5 remains the exact threshold table of
the marginal-profile statement.

Remark on the needed scale: at `n >= C N*` a marginal gap must exceed
roughly the Bernstein scale `sqrt((u + log L)/n) ≍ sqrt(L)/B^2`-type
threshold to reject with failure `2^-u` (cf. Theorem S); gap exactly
`0` is below every positive scale. The joint-profile argument needs
no scale computation at all.

## 4. Cross-length and `h_min`

Theorem OBS is same-length (`|S| = |g| = m`), which already refutes
route (a) as posed (the rule must separate every truth, same-length
truths included). The cross-length situation of
[lemmaw4-506.md](lemmaw4-506.md) §4.4 (audited) is unchanged and only
makes matters harder for any order-4 route: nonzero normalised gaps are
`>= 1/lcm(h,m)`, width-9 recovery yields at most `h_min | h`
(unaudited import, used there only through the algebra), so
`lcm(b h_min, m)` depends on the unknown quotient `b` and the best
computable majorant `h m` loses exactly a factor `L` against
`C N* ≳ B^4 u/L`. The two-run family attains gap `4/lcm`
(`lcm = Theta(B)` there, so it separates — tightness of the scale, not
a counterexample). A both-in-class cross-length pair attaining
`Theta(1/lcm)` with `lcm ≍ B^2` at order `<= 4` remains **open**; it is
not needed for Theorem OBS.

## 5. Finite verifier

`python3 docs/research/verify_506_lemmaw_shapes.py` (350 exact checks,
about 6 s; blocks as in the docstring):

* [A] Primitive binary necklaces at `m = 16` by brute-force
  rotation-minimum: 4080, matching the Lyndon formula; simple pool at
  `L = 8`: 2638.
* [B] The `CAACAAACAAAA` example has 10 distinct 6-windows (not simple);
  brute-force Parikh fibre tests confirm singleton fibres for every
  word used in [C] (5 words).
* [C] Named rules defeated at `L = 8`, `m = 16` (mechanism instances;
  the theorem is §2): each row exhibits `g`, a distinct simple
  necklace `S`, and `J = rule(g)` with identical exact pattern profiles
  and identical noisy `J`-marginals (Fractions over all `4^{|J|}`
  outputs):

  ```
  EXTREME-PROFILE (max cell * 2^{|J|}): g=AAAAAAACAAAAACCC S=AAAAAAACCCAAAAAC J=(0,1,2,3)
  EXTREME-MOMENT  (max |mu_J|):          g=AAAAAAACAAAACCCC S=AAAAAAACCAAAACCC J=(0,1)
  FIXED (0,1,2,3):                       g=AAAAAAACAAAAACCC S=AAAAAAACCCAAAAAC J=(0,1,2,3)
  LAGMAX (0,7):                          g=AAAAAAACAAAAACCC S=AAAAAAACAAAACACC J=(0,7)
  ```

  (At this size the extreme-moment rule is defeated on 1644 of the 2638
  pool words; one defeating `g` suffices to refute a rule. These rows
  are verified finite instances, not the general theorem.)
* [D] Window-collision rank bound exhausted at `m = 12`, `L = 7`: for
  every `d != 0`, `#{words : window_0 = window_d} <= 2^{m-(L-1)/2}`
  (exact integer form `cnt^2 2^{L-1} <= 2^{2m}`).
* [E] Counting thresholds for the marginal-profile statement (exact
  integers; conditions (i)–(iv) of §2; joint thresholds in §3):

  ```
  q=1: L=53  (m=2809)    q=2: L=104 (m=10816)   q=3: L=154 (m=23716)
  q=4: L=205 (m=42025)   q=5: L=255 (m=65025)   q=6: L=306 (m=93636)
  ```

  each conditioned verified at the threshold and on the next 50 values
  (persistence in general is §2's ratio argument).

* [F] Noisy gaps on the [C] pairs are exactly `0`; `(15/14)^8 < 2`.

## 6. What remains

Route (a) in its candidate-only `O(1)`-shape form is closed negatively
(Theorem OBS). Lemma W itself stays **OPEN**. Remaining routes, none
claimed here: (i) read-dependent (data-adaptive) shape selection with a
proved `O(nL)` implementation — materialising all empirical moments
costs `Omega(L^3)` words (audited §4.5 of
[lemmaw4-506.md](lemmaw4-506.md)), so adaptivity needs a sketching
argument not currently known; (ii) order `>= 5` or growing-order
statistics, and span-`L`/full-window functionals (variance obstruction
of [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5 applies to the
coordinatewise width-`L` check, not to every functional); (iii) an
`O(nL)` likelihood-ratio implementation; (iv) the small-`L` range
`2 <= L < L_0(q)` for candidate-only rules (at `L <= 4` the full family
is `<= 15` shapes and Theorem L4 applies; cross-length there still
faces §4); (v) the cross-length min-gap question of §4. O7 remains
**OPEN**; E27 keeps its label.

## 7. Ledger

**Question.** At exactly `epsilon = 1/20`, Lemma W route (a): given a
candidate `g`, can the check choose `O(1)` order-`<=4` shapes from `g`
alone (most-extreme profile, structure-certified, etc.) so that every
truth `S` not a rotation of `g` is rejected at sample size
`C N*(B,L,delta)` with failure `2^-u`, in `O(nL)` time, uniformly in
`B >= L`, `0 < delta <= 1/8`?

**Result.** No — for every fixed shape budget `q`, at all large `L`,
there is a binary same-length class candidate `g` (length `L^2`,
simple) such that every `q`-shape set `F` admits another class truth
`S` (same length, simple) with identical pattern profiles at all shapes
in `F`: noisy gap exactly `0` per shape, and equal acceptance
probability for factored checks at the joint-profile threshold
`L_0^joint(q)` (§3 correction; the per-shape thresholds
`53, ..., 306` below are the marginal-profile ones, and no explicit
joint value is asserted for `q >= 5`). Every deterministic
candidate-only `O(1)`-shape rule (including most-extreme and
structure-certified selection) is defeated; explicit marginal
thresholds `q = 1..6` are verified exactly
(`L = 53, 104, 154, 205, 255, 306`), as are the joint values
`53, 104, 257, 1155` for `q = 1..4`. Cross-length cannot rescue the
route (same-length obstruction; additionally the audited factor-`L`
`lcm` obstruction, with `h_min` leaving `lcm(b h_min, m)` blind).
Lemma W and O7 remain OPEN; no closure is claimed.

**Epistemic class.** Theorem OBS and Lemma S: proved here (counting +
de Bruijn cycle argument; thresholds by exact integer inequalities and
the §2 ratio persistence, with the joint persistence condition
(iii_J) of §3). Named-rule instances, thresholds table,
rank-bound spot check: verified finite. Independently audited with
repairs R-A1–R-A5 ([lemmaw-shapes-review-506.md](lemmaw-shapes-review-506.md);
repairs applied here), re-audited (R-B1/R-B2) and second-re-audited
(R-C1–R-C3, applied here). Not
Lean. Not a general lower bound: data-adaptive selection, growing
shape counts, and higher-order/span-`L` statistics are explicitly
outside the defeated class.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; binary sub-alphabet for the obstruction
(truths and candidates range over all DNA words, so binary instances
suffice to defeat a rule); imports at audited scopes: binary fibre =
DNA fibre and Theorem S context ([lemmaw4-506.md](lemmaw4-506.md),
audit PASS R1–R6), eigenvalue `14/15` (same audit §4), interface
([psound-selfcheck-506.md](psound-selfcheck-506.md) §§1–2, audited).

**Evidence.** §§1–4 proofs; `verify_506_lemmaw_shapes.py` (350 exact
checks): [A] pool counts, [B] singleton fibres, [C] four named-rule
defeat instances with exact noisy-marginal equality, [D] rank bound,
[E] thresholds `q = 1..6`, [F] zero gaps. Independent audit verifier
`verify_506_lemmaw_shapes_audit.py` (11,433 exact checks) recomputes
the thresholds under repaired condition (i), the rank bound by
union-find, Eulerian singleton fibres, and the joint-law counterexample
of §3. Second re-audit verifier
`verify_506_lemmaw_shapes_reaudit2.py` (6,031 exact checks)
recomputes the `L = 5` factored check, both threshold tables,
failure at `L_0 - 1`, and the joint persistence condition (iii_J).

**Failed approaches.**
- A first finite search for a universal `g` (partner for *every* single
  shape) at `L = 7, 8, 9, 10`, `m = 2L`: the intersection of non-unique
  sets dies (last shape) at every size tried — consistent with the
  counting threshold (`2^m` must dominate `(m+1)^{16} L^3`), which needs
  `m = L^2` and `L >= 53` already at `q = 1`; enumeration there is
  impossible, so the shipped verifier uses named-rule instances plus
  exact threshold inequalities instead. (Finite evidence about small
  sizes only; not part of the proof.)
- An FKM necklace generator written from memory returned the empty
  set; replaced by brute-force rotation-minimum enumeration (validated
  against the Lyndon formula).
- The unnormalised most-extreme rule (largest cell count) always picks
  a size-1 shape, making the instance degenerate; the verifier uses the
  uniform-relative version `max cell * 2^{|J|}`.

**Recommended next packet.** Route (a) candidate-only is closed
negatively; the live Lemma W routes are now (i) data-adaptive shape
selection with a proved `O(nL)` sketch (must beat the `Omega(L^3)`
materialisation obstruction without materialising all moments), or
(ii) span-`L`/growing-order functionals with a variance-efficient
`O(nL)` evaluation (e.g. an exactly computed aggregated statistic whose
per-read variance is `o(1)` on the two-run scale), or (iii) a
determination theorem separating via full-window likelihood with an
`O(nL)` algorithm. Any of these must also face the cross-length
`lcm`/`h_min` threshold problem of §4.

**Branch and commit.** `research/506-s50-lemmawa-20261215`, based on
`origin/optimal-noisy` at `0a47ebd7` with `origin/optimal-noisy` at
`fea3fd86` merged in; this note,
`verify_506_lemmaw_shapes.py`, and the §O7 progress entry are committed
on it (signed; see branch history). Not merged into `optimal-noisy` or
`main` by this packet.
