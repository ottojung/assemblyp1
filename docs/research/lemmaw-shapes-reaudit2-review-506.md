# Second re-audit of the joint-profile repair: the factored-check counterexample, the joint transfer, and the thresholds stand with the persistence condition made explicit (#506, milestone 2, leaf O7)

Status: **independent second re-audit; items 1 PASS, 2–4 PASS with
repairs R-C1–R-C3 (applied on this branch). Not a new result.**
Session 50, 2026-12-15, branch
`research/506-s50-lemmawareaudit2-20261215`, based on
`origin/research/506-s50-lemmawareaudit-20261215` at `3754654f` with
`origin/optimal-noisy` merged in. I wrote neither
[lemmaw-shapes-506.md](lemmaw-shapes-506.md), the first audit
[lemmaw-shapes-review-506.md](lemmaw-shapes-review-506.md), nor the
re-audit [lemmaw-shapes-reaudit-review-506.md](lemmaw-shapes-reaudit-review-506.md),
and I reused none of their code. My independent checker is
[verify_506_lemmaw_shapes_reaudit2.py](verify_506_lemmaw_shapes_reaudit2.py)
(6,031 exact checks, about 11 s; standard library, integers and
`fractions.Fraction` only; no randomness; no floating point in any
decision). This packet checks only: (1) the explicit factored check
refuting the marginal-to-acceptance transfer; (2) the joint-profile
repair — what profile is matched, whether equal joint profiles give
equal acceptance for every check now claimed defeated, and exactly
which class that is; (3) the joint counting argument and the
thresholds `53, 104, 257, 1155`, with failure at `L_0 - 1` and
persistence for all larger `L`, and what is said for `q >= 5`;
(4) consistency of the note, both reviews and the gap map, with
superseded statements marked and nothing upgraded.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`). No
other noise rate is considered; nothing here proves Lemma W, closes
O7, proves a general lower bound, or claims milestone completion.

Labels: **PASS**, **PASS with repair**, **FAIL**. My repairs are
R-C1 (middle-factor wording in the persistence step), R-C2 (joint
persistence condition (iii_J) made explicit; `q >= 5` wording), and
R-C3 (superseded-paragraph markers; O7 AUDIT-STATUS).

## 0. Verdicts

`AUDIT-STATUS: <<items 1 **PASS**; item 2 **PASS with repairs**
(joint-profile form correct for the factored deterministic class as
defined in note §0 - equal joint profiles on the union give equal
acceptance; joint persistence condition (iii_J) made explicit,
R-C2); item 3 **PASS with repairs** (thresholds 53/104/257/1155
recompute, failure at L0-1, persistence via (iii_J); middle-factor
wording corrected, R-C1; no explicit q>=5 value); item 4 **PASS
with repairs** (superseded markers and O7 AUDIT-STATUS added; Lemma
W and O7 stay OPEN)>>`

| # | Item | Verdict |
|---|---|---|
| 1 | Explicit check refuting "equal per-shape profiles => equal acceptance" (`F = {(0,1),(0,2)}`, accept iff empirical `CA` at `(0,1)` and `CC` at `(0,2)` counts are both zero; `g = AAAACCACCC`, `S = AAACAACCCC` at `L = 5`) | **PASS**: recomputed exactly from scratch; acceptance `(255707/360000)^n` under `g` vs `(679313/1080000)^n` under `S`, different for every `n >= 1` at equal predicted profiles |
| 2 | Joint-profile repair: profile matched, equal profiles => equal acceptance, exact defeated class | **PASS with repairs R-C2, R-C3**: the joint argument is correct for exactly the factored deterministic class of note §0 (proof in §2 below); pre-repair text needed the (iii_J) persistence condition and a superseded marker |
| 3 | Joint counting and thresholds `53, 104, 257, 1155` (failure at `L_0 - 1`, persistence for all larger `L`); statement for `q >= 5` | **PASS with repairs R-C1, R-C2**: all recomputed exactly; binding condition at `L_0 - 1` is old (iii) for `q = 1, 2` and (ii') for `q = 3, 4`; persistence of (ii') holds via (iii_J); for `q >= 5` the theorem asserts finiteness only, no explicit value |
| 4 | Note, both reviews and gap map say the same thing; superseded statements marked; nothing upgraded (Lemma W, O7 OPEN) | **PASS with repair R-C3**: markers added in the note; reaudit2 paragraph and E27 AUDIT-STATUS added to the gap map; statuses unchanged |

Summary. The `L = 5` counterexample to the marginal transfer is
exact. The joint-profile repair is mathematically correct for the
factored deterministic class as defined — no narrowing beyond that
definition was needed — provided joint persistence is proved with
(iii_J) rather than with the marginal condition (iii) alone
(R-C2); the thresholds are unchanged. Lemma W and O7 remain
**OPEN**.

## 1. Item 1 — the explicit factored check: PASS

My verifier (blocks [A], [B]) recomputes from the definitions, with
its own code (exhaustive grouping of all `2^10 = 1024` binary words
for the fibre test; the read joint projected from the DNA channel
with shared coordinates drawn once):

- `g = AAAACCACCC` and `S = AAACAACCCC` (`m = 10`, `L = 5`) are
  simple and primitive, not rotations of each other, and both lie
  in `C_506(5)` (fibre = own rotations, exhaustive);
- `counts_{(0,1)}(g) = counts_{(0,1)}(S)` and
  `counts_{(0,2)}(g) = counts_{(0,2)}(S)`, while the
  `(0,1,2)`-profiles differ;
- the noisy per-shape marginals at `(0,1)` and `(0,2)` are equal,
  but the per-read joint law of `(Y_{(0,1)}, Y_{(0,2)})` differs
  with exact total variation `5488/16875`;
- for the factored check with constant rule `R(w) = {(0,1),(0,2)}`
  (budget `q = 2`) and acceptance function "empirical `CA` count at
  `(0,1)` is `0` and empirical `CC` count at `(0,2)` is `0`" — a
  fixed function of the empirical profiles only, hence factored
  deterministic — the one-read probabilities are
  `a = 255707/360000` under `g` and `b = 679313/1080000` under `S`,
  with `0 < b < a < 1`; over `n` iid reads acceptance is `a^n` vs
  `b^n`, different for every `n >= 1` (checked `n = 1..12`, and
  `a > b > 0` gives it for all `n`), although the predicted
  profiles at `F` are the same for both truths.

So equal per-shape profiles do **not** give equal acceptance
probabilities for factored checks in general: the acceptance
*function* at a common `F` is the same, but the *law of its
argument* (the empirical profile vector, a function of the per-read
joint law across shapes) is not determined by the per-shape
marginals. Item 1 **PASS**. (This finite instance refutes the
inference; it is below every threshold and claims nothing about
the asymptotic theorem, whose partner is chosen by the joint
count of §3.)

## 2. Item 2 — the joint-profile repair: PASS with repairs

### 2.1 What profile is matched, exactly

For a shape set `F` (each `J subset [0,L-1]`, `0 in J`,
`1 <= |J| <= 4`) let `U_F = union_{J in F} J`, written in increasing
order `u_1 < ... < u_k`, `k = |U_F| <= min(L, 4q)`. The *joint
pattern profile* of a circular word `w` of length `m` on `F` is

```
kappa_F(w)[p] = #{ t in Z_m : w_{t+u_i} = p_i for all i },
                p in {A,C}^{U_F}.
```

The clean per-read law of the letters at `U_F` is `kappa_F(w)/m`
(uniform start), and the noisy law is its pushforward under
`K^{tensor k}`. Equal joint profiles
(`kappa_F(S) = kappa_F(g)`) therefore give equal noisy `U_F`-laws,
hence equal per-shape marginals for every `J in F` (projections to
coordinates `J`), and equal laws of every pattern statistic built
from the `U_F`-letters of a read. Note `kappa_F` is a counting /
proof device: the check itself still only receives the per-shape
empirical profiles at `F`, whose joint law across shapes within a
read is a deterministic projection of the `U_F`-pattern.

### 2.2 Equal joint profiles give equal acceptance

Fix a candidate `g`, a deterministic rule `R`, and put `F = F(g)`.
Choose the partner `S` for this `F` with
`kappa_F(S) = kappa_F(g)`, `S` not a rotation of `g` (the joint
count of §3 supplies such an `S` for every `F` simultaneously, for
the universal `g` it produces). For each read, the vector of its
`J`-patterns over `J in F` is a projection of its `U_F`-pattern,
with letters at shared coordinates drawn once. Hence the whole
empirical `F`-profile vector — the sum over the `n` iid reads of
these projections — has the same law under truths `S` and `g`.
The acceptance function for candidate `g`,
`f( empirical F-profiles, predicted F-profiles of g, |g|, fixed
parameters )`, has the same `f`, the same predicted profiles and
the same length header (`|g| = |S| = m`) under both truths. Thus

```
Pr_S[accept g] = Pr_g[accept g] >= 1 - 2^-u
```

by `(P-complete)` for the truth `g` at `n >= C N*(m,L,2^-u)`
(`B = m`), contradicting `(P-sound)` (`<= 2^-u`, since `S` is not a
rotation of `g`) for `u >= 3`. No use of `F(S)` is made: the
partner is chosen at `F(g)`, and completeness is applied at the
truth `g`. This proves the inference for every check in the class
below; there is no counterexample within that class, because the
hypotheses used (same `f`, same predicted profiles, same empirical
law) are exactly what joint-profile equality supplies.

### 2.3 Exactly which class is defeated

The theorem now claims to defeat precisely the checks of note §0:

- a **deterministic** candidate-only rule
  `R: (g, L; fixed u, n, delta) -> F(g)`, `|F(g)| <= q` (fixed
  absolute `q`), depending on nothing read-, truth-, `h`- or
  `B`-dependent beyond the candidate word (and its length);
- acceptance a **fixed function** of the empirical pattern
  profiles at the shapes in `F(g)`, the candidate's predicted
  pattern profiles at those shapes, its length header, and fixed
  parameters `(L, u, n, delta)` — the candidate enters only
  through predicted `F(g)`-profiles plus header; `f` may combine
  the shapes arbitrarily (including cross-shape combinations,
  whose law the joint profile controls).

Excluded, and not claimed defeated: randomized shape draws
(averaged over the draw, the defeating truth could depend on the
realization; Lemma W's predicate is deterministic);
read-dependent/adaptive shape selection; any use of the candidate
beyond its predicted `F(g)`-profiles and length (using `g` to
*choose* `F(g)` is allowed — that is the rule); shape counts
growing with `L`; individual shapes of order `>= 5` or span-`L` /
full-window statistics beyond the empirical `F`-profiles; and
`L` below the stated thresholds. The core joint argument needed
no narrowing beyond this definition; the repairs here are to its
supporting persistence wording (R-C2, §3 below) and to marking
the superseded common-shape-set paragraph in the note (R-C3).
Item 2 **PASS with repairs**.

## 3. Item 3 — counting, thresholds, persistence, `q >= 5`: PASS with repairs

Counting (note §2, joint form). Simple necklaces: the window
equality graph argument gives rank `>= (L-1)/2` (each of the `g_0`
step-`d` cosets contributes a forest or a full cycle; total rank
`(L-1) - #{r : e_r = c}` with `#{r : e_r = c} * c <= L-1`, `c >= 2`;
the `L-1` edges are distinct since `L-1 < m/2`). My block [C0]
recomputes the rank by union-find exhaustively at `(m,L) = (12,7)`
and `(10,5)` (`2*rank >= L-1` always) and matches brute word
counts `2^(m-rank)`. The non-simple fraction bound
`L^4 2^{-(L-1)/2} <= 1/2` is exactly repaired condition
(i) `L^8 <= 2^{L-3}` (old form held at `L = 47` but gave only
`2^{-1/2}`; block [C] rechecks the `L = 47` witness and first
holding at `48`), so `|G| >= 2^m/(2m)`. Joint profiles on `F`:
at most `(m+1)^{2^{|U_F|}} <= (m+1)^{16^q}` values
(`|U_F| <= 4q`), so `|Bad_F| <= (m+1)^{16^q}`; at most
`(q+1)(4L^3)^q` shape sets (`N_sh <= 4L^3`, block [E]). The union
bound is exactly (ii') `(q+1)(4L^3)^q (L^2+1)^{16^q} (2L^2) <
2^{L^2}`. All of this stands.

Persistence, and the two wording repairs. For the marginal count
the middle factor in `A(L+1)/A(L)` is
`((L+1)^2+1)/(L^2+1)`, which is `> 1` — the note's earlier "`< 1`"
phrase was false as written (R-C1, now corrected to
`<= ((L+1)/L)^2` by cross-multiplying to `L^2 <= (L+1)^2`; block
[C] checks both). The joint ratio is bounded by
`((L+1)/L)^{E_q}` with `E_q = 3q+2+2*16^q`, **not** by
`((L+1)/L)^{35q+2}`: the marginal condition (iii) alone does not
bound the joint ratio by `2`. Joint persistence therefore needs
(iii_J) `((L+1)/L)^{E_q} <= 2^{2L+1}` (R-C2, now added to the
note). (iii_J) first holds at `L = 5, 19, 77, 308` for
`q = 1..4` (exact: holds there, fails at one less, hence below,
by monotonicity) and persists, since `((L+1)/L)^{E_q}` decreases
in `L` and `2^{2L+1}` increases; it holds at each joint threshold.

Thresholds (block [D], exact integers; all conditions also
checked on `[L_0, L_0+50]` for the joint set and `[L_0, L_0+200]`
for the marginal set):

- marginal `53, 104, 154, 205, 255, 306` for `q = 1..6` — under
  both forms of (ii); (iii) fails at every smaller `L` (exact
  scan), so these are minimal for the stated marginal condition
  set and persist by the corrected ratio argument;
- joint `53, 104, 257, 1155` for `q = 1..4` under the note's set
  (i), (ii'), (iii), (iv) with (iii_J) holding at the point:
  failure at `L_0 - 1` is by old (iii) for `q = 1, 2` (for `q = 2`,
  (ii') already holds from `L = 55`, so `104` is retained as the
  displayed value under the stated set, not sharp for the joint
  consequence alone — block [D] checks `(ii')` fails at `54` and
  the repaired joint set holds at `55`) and by (ii') for
  `q = 3, 4`. Minimality over **all** smaller `L` for `q = 3, 4`:
  below the first (iii_J) point the single factor
  `(L^2+1)^{16^q}` already exceeds `2^{L^2}` (exact crude bound:
  base `>= 10 > 2^3`, and `3*16^q > (f-1)^2`); on
  `[f, L_0-1]`, (iii_J) plus the middle-factor lemma make
  `A_J/2^{L^2}` nonincreasing, so failure at `L_0 - 1` propagates
  downward. For `q = 1, 2` minimality under the stated set is by
  the (iii) scan. Persistence for all larger `L` follows stepwise
  from (i) under (iv), (iii), and (iii_J) as above.

For `q >= 5` the theorem now states (R-C2) only that a finite
threshold exists — all conditions eventually hold simultaneously
(`L^2 ln 2` dominates `16^q ln(L^2+1)` and the polynomial factors;
(iii)/(iii_J) ratios tend to `1`) and then persist — with **no
explicit value asserted**. My verifier asserts none either.
Item 3 **PASS with repairs R-C1, R-C2**; the thresholds themselves
were already correct.

## 4. Item 4 — consistency, superseded statements, no upgrades: PASS with repair

After R-C1–R-C3 the note says one thing throughout: marginal
profiles and the `53..306` table for the displayed statement;
joint profiles, (ii'), (iii_J) and `53/104/257/1155` (no explicit
`q >= 5` value) for the factored-check consequence; Lemma W and
O7 OPEN. Two superseded texts are now marked where they stand:
the note §3 common-shape-set paragraph carries an explicit
"superseded in general by the correction below" marker (R-C3),
and §2's middle-factor sentence records its own correction.
The first audit's item-3 conclusion (function identity for the
general factored class) is superseded for `q >= 3` — and as a
sharpness statement for `q = 2` — by the re-audit and this
second re-audit; it is left as a historical snapshot, with the
supersession recorded in the re-audit §4, here, and in the gap
map's layered O7 paragraphs, whose earliest "identical
acceptance event" sentence is followed by the audit and
re-audit paragraphs correcting it. This packet adds the
reaudit2 paragraph to O7 and updates entry E27's AUDIT /
AUDIT-STATUS fields to quote §0 above (quoted verbatim;
`LABEL: OPEN` unchanged). Nothing is upgraded: Lemma W remains
OPEN, O7 remains OPEN, E27 keeps its label, and route (a) is
closed negatively only for the factored deterministic class of
§2.3 — no general lower bound is claimed. Item 4 **PASS with
repair R-C3**.

## 5. Repairs applied

| # | Location | Change | False/gap as written? |
|---|---|---|---|
| R-C1 | [lemmaw-shapes-506.md](lemmaw-shapes-506.md) §2 persistence step | "`((L+1)^2+1)/(L^2+1) < 1`, hence ratio `<= ((L+1)/L)^{3q+2}`" replaced by "`<= ((L+1)/L)^2`, hence ratio `<= ((L+1)/L)^{35q+2}`" | The "`< 1`" phrase and the `3q+2` bound were **false as written** (factor `> 1`); the `35q+2` conclusion and all thresholds stand |
| R-C2 | Note §0 theorem statement, §3 correction | Joint persistence condition (iii_J) with exponent `E_q = 3q+2+2*16^q` made explicit (first at `5,19,77,308`; holds at each `L_0^joint`); "`q >= 5`: no explicit value asserted, finiteness only" stated | **Proof gap as written**: marginal (iii) does not by itself bound the joint ratio; no numerical threshold changes |
| R-C3 | Note §3 (superseded marker), §0/§5/§7 (marginal vs joint labelling); [m2-gap-map-506.md](m2-gap-map-506.md) O7 + E27 | Superseded paragraph marked in place; marginal table labelled as such; reaudit2 paragraph added to O7; E27 AUDIT/AUDIT-STATUS updated to this review §0 | Superseded statements were correctable in place; statuses were already correct (no upgrade) |

## 6. Finite verifier

`python3 docs/research/verify_506_lemmaw_shapes_reaudit2.py` —
6,031 exact checks, about 11 s, no shared code: [A] the `L = 5`
pair (simple, primitive, exhaustive singleton fibres, equal
`(0,1)`/`(0,2)` profiles and noisy marginals, different triple
profile, joint TV `5488/16875`); [B] the factored check
(`a = 255707/360000`, `b = 679313/1080000`, `a^n > b^n`,
`n = 1..12`); [C0] rank bound exhaustive at `(12,7)`, `(10,5)`
plus brute word counts; [C] marginal thresholds under repaired
(i) in both (ii) forms, (iii) failing below each threshold,
persistence to `L_0+200`, middle-factor correction, `L = 47`
witness; [D] joint thresholds `53/104/257/1155` with the binding
condition at `L_0-1` identified, (iii_J) first points
`5/19/77/308`, conditions on `[L_0, L_0+50]`, minimality
argument checks for `q = 3,4`, and the `q = 2`, `L = 55`
sharpness remark; [E] `(15/14)^8 < 2`, `N_sh <= 4L^3`.
On this branch `python3 docs/research/verify_506_m2_gap_map.py`
prints `OK` and `python3 scripts/check-research-docs.py` passes
(see ledger).

## 7. Ledger

**Question.** Second focused re-audit at exactly `epsilon = 1/20`
(#506 M2, O7, Lemma W route (a)): (1) does the explicit factored
check refute equal acceptance from equal marginals; (2) is the
joint-profile repair correct — what profile is matched, does it
give equal acceptance for every claimed check, and which class
exactly; (3) do the joint counting argument and thresholds
`53/104/257/1155` recompute, with failure at `L_0-1` and
persistence, and what is asserted for `q >= 5`; (4) do the note,
both reviews and gap map agree, with superseded text marked and
nothing upgraded?

**Result.** Item 1 PASS. Item 2 PASS with repairs: equal joint
profiles on `U_F` give equal empirical `F`-profile laws and hence
equal acceptance for exactly the factored deterministic class
(note §0), via `Pr_S[accept g] = Pr_g[accept g]`; joint
persistence needed (iii_J) made explicit. Item 3 PASS with
repairs: marginal `53/104/154/205/255/306` and joint
`53/104/257/1155` recompute exactly, failure at `L_0-1` (old (iii)
binds `q = 1,2`; (ii') binds `q = 3,4`), persistence for all
larger `L`; `q >= 5` asserts finiteness only. Item 4 PASS with
repairs: superseded statements marked, E27 AUDIT-STATUS updated,
Lemma W and O7 remain OPEN, E27 keeps its label.

**Epistemic class.** Independent second re-audit: re-derived
proofs (§§2–3) plus exact finite recomputation with independent
code. The joint counting/persistence repair is a proof, not a
finite check; its thresholds `q = 1..4` are verified finite.
Not Lean. No general lower bound; route (a) remains obstructed
only for the factored deterministic class.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; binary sub-alphabet for the obstruction
(a rule that must work for all DNA truths fails on binary ones);
imports at audited scopes as in the earlier audits (binary fibre
= DNA fibre, Theorem S context, eigenvalue `14/15`,
`Psi^sharp` interface). The joint-profile counting uses only
Lemma S and the simple-necklace count, both proved in the note
and re-derived here.

**Evidence.** This note (§§1–5);
`verify_506_lemmaw_shapes_reaudit2.py` (6,031 exact checks);
earlier verifiers re-run as consistency checks only;
`verify_506_m2_gap_map.py` prints `OK`;
`scripts/check-research-docs.py` passes.

**Failed approaches.**
- Scanning joint thresholds by direct big-integer evaluation at
  every `L`: `A_joint(4,L)` has ~1.3M-bit factors and a naive
  scan is wasteful; replaced by exact checks at the candidate
  points plus the monotonicity lemmas (iii_J, middle factor,
  crude single-factor bound below the first (iii_J) point).
  (Recorded because the naive scan is the tempting first path;
  it was killed by memory in scratch work, not used.)
- Trying to keep marginal condition (iii) as the joint
  persistence condition: the joint ratio exponent is
  `3q+2+2*16^q`, so (iii) bounds it only after raising to a large
  power; (iii_J) is the clean repair and holds well below each
  threshold.

**Recommended next packet.** Either fold the two threshold
tables (marginal `q = 1..6`; joint `q = 1..4`, finiteness only
beyond) into the O7 record as final, or attack the remaining
Lemma W routes: data-adaptive shape selection with a proved
`O(nL)` sketch, span-`L`/growing-order functionals, or an
`O(nL)` likelihood-ratio implementation — each still facing the
cross-length `lcm`/`h_min` problem. O7 stays OPEN.

**Branch and commit.** `research/506-s50-lemmawareaudit2-20261215`,
based on `origin/research/506-s50-lemmawareaudit-20261215` at
`3754654f` with `origin/optimal-noisy` merged in; this review,
`verify_506_lemmaw_shapes_reaudit2.py`, repairs R-C1–R-C3 in
[lemmaw-shapes-506.md](lemmaw-shapes-506.md), and the O7/E27
gap-map update are committed on it (signed; see branch history).
Not merged into `optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs**
