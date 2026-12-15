# Re-audit of the Theorem OBS repairs: the marginal counterexample and the threshold persistence stand, the factored-check transfer does not (#506, milestone 2, leaf O7)

Status: **independent re-audit; items 1 and 3 PASS; item 2 FAIL as written,
repaired by R-B1; item 4 PASS with the status repair R-B2. Not a new
result.** Session 50, 2026-12-15, branch
`research/506-s50-lemmawareaudit-20261215`, based on
`origin/research/506-s50-lemmawaaudit-20261215` at `c8123483` (which
contains `origin/optimal-noisy` at `766b79f8`). I wrote neither the note
under re-audit [lemmaw-shapes-506.md](lemmaw-shapes-506.md) nor the first
audit [lemmaw-shapes-review-506.md](lemmaw-shapes-review-506.md), and I
reused none of their code. My independent checker is
[verify_506_lemmaw_shapes_reaudit.py](verify_506_lemmaw_shapes_reaudit.py)
(8,564 exact checks, about 6 s; standard library and
`fractions.Fraction` only; no randomness; no floating point in any
decision; the fibre test is a brute-force grouping of all binary words and
the read joint is projected from the DNA channel by hand). The re-audit
covers only the four packet items: (1) the counterexample to the old
item-3 sentence, (2) the repaired item-3 argument, (3) the repaired
persistence argument and condition (i) with the thresholds
`53/104/154/205/255/306`, (4) whether the note, the first audit and the
gap map agree and whether anything was upgraded.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`). No other
noise rate is considered; nothing here closes Lemma W or O7, proves a
general lower bound, or claims milestone completion.

Labels: **PASS**, **PASS with repair**, **FAIL**. My repairs are R-B1
(the factored-check transfer) and R-B2 (the O7 status line).

## 0. Verdicts

`AUDIT-STATUS: <<items 1 and 3 **PASS**; item 2 **FAIL as written**
(equal per-shape profiles do not give equal acceptance - exact factored
check at L = 5; repaired by the joint-profile count, thresholds
53/104/257/1155 for q = 1..4); item 4 **PASS with repair** (AUDIT-STATUS
added; Lemma W and O7 stay OPEN)>>`

| # | Item | Verdict |
|---|---|---|
| 1 | Counterexample to the old item-3 sentence (`AAAACCACCC` vs `AAACAACCCC` at `L = 5`): equal profiles at `(0,1)`, `(0,2)`, per-read joint TV `5488/16875` | **PASS**: recomputed exactly, with an independent read model and an independent fibre test |
| 2 | Repaired item-3 argument: precise definition of a factored deterministic check, the class the theorem claims, "equal profiles `=>` equal acceptance", no randomized claim left | **FAIL as written, repaired by R-B1**: the inference is false (explicit factored check and pair of truths); the shape-set step also conflates `F(g)` and `F(S)`. The theorem text no longer claims randomized rules (that sub-item passes) |
| 3 | Repaired persistence argument, condition (i) `L^8 <= 2^{L-3}`, thresholds `53/104/154/205/255/306` | **PASS**: all recomputed exactly; condition (iii) is the binding one |
| 4 | Note, first audit and gap map say the same thing; nothing upgraded; Lemma W and O7 OPEN | **PASS with repair R-B2** (AUDIT-STATUS added to O7; the first audit's item-3 conclusion is superseded for the general factored class by R-B1; no status changes) |

Summary. Item 1 stands exactly. Item 3 stands: the repaired condition (i)
is the correct one and the six thresholds recompute under it. Item 2 does
not stand as a proof: equal per-shape profiles make the acceptance
*functions* equal only at a common shape set, and they do not make the
acceptance *probabilities* equal, because the per-read joint law across
shapes is not determined by the per-shape marginals. The consequence for
the general factored class is restored by counting joint profiles instead
of marginal profiles (R-B1): the threshold becomes `L_0^joint(q) =
53, 104, 257, 1155` for `q = 1..4` (unchanged for `q = 1, 2`), and it is
finite for every fixed `q`. Lemma W and O7 remain **OPEN**.

## 1. Item 1 - the `L = 5` counterexample recomputed: PASS

The pair is `w_1 = AAAACCACCC` and `w_2 = AAACAACCCC` (`m = 10`) at
`L = 5`, with `J_1 = (0,1)`, `J_2 = (0,2)`. My own code (block [A])
recomputes, from the definitions:

- both words are primitive (`10` distinct rotations each) and simple
  (all `10` circular `4`-windows distinct), and the brute-force fibre test
  below confirms both lie in `C_506(5)`;
  I did **not** reuse the Eulerian test: I enumerated all `2^10 = 1024`
  binary words of length `10`, grouped them by the multiset of their
  circular `5`-windows, and checked that the group of each word is exactly
  its `10` rotations (`fibre = [w]`);
- `w_1` and `w_2` are not rotations of each other;
- `counts_{J_1}(w_1) = counts_{J_1}(w_2)` and
  `counts_{J_2}(w_1) = counts_{J_2}(w_2)`, while
  `counts_{(0,1,2)}(w_1) != counts_{(0,1,2)}(w_2)`;
- the noisy per-shape marginals (pushforward through
  `K^{tensor |J|}`, `K` the `1/20` substitution channel on DNA letters) are
  equal at `J_1` and at `J_2`;
- the per-read joint law of `(Y_{J_1}, Y_{J_2})` (uniform start, shared
  coordinates drawn once) is different, with exact total variation
  `5488/16875`.

The TV is over the same object as the first audit's block [F] and the
number matches: `5488 = 16 * 7^3`, `16875 = 3^3 * 5^4`, no common factor.
This is a verified finite instance; it refutes the old sentence "per-read
vectors ... are iid with identical laws under `g` and `S`", as the first
audit said. Item 1 **PASS**.

## 2. Item 2 - the factored-check transfer: FAIL as written, repaired by R-B1

### 2.1 The definition, precisely

Fix `L`, `u`, `n`, `delta`. A *deterministic `q`-shape rule* is a map
`R: g -> F(g)`, where `F(g)` is a set of at most `q` anchored shapes
`J subset [0,L-1]`, `0 in J`, `1 <= |J| <= 4`, depending on the candidate
word `g` and `L` (and fixed parameters `u, n, delta`) but on nothing read-
or truth-dependent. A *factored deterministic `q`-shape check* based on
`R` is a pair `(R, f)` where `f` is a fixed function (for the fixed
parameters) mapping

```
( (counts_J(reads))_{J in F(g)}, (counts_J(g))_{J in F(g)}, |g| )
        ->  {accept, reject}
```

with `counts_J(reads)` the empirical pattern counts aggregated over the
`n` reads and `counts_J(g)` the candidate's predicted (clean) pattern
counts. "Factored" here means only that the candidate enters through its
predicted `F(g)`-profiles and its length header; `f` may combine the shapes
arbitrarily (it is not required to be a product over shapes). This is the
class the note [lemmaw-shapes-506.md](lemmaw-shapes-506.md) §0 defines and
the class the theorem's consequence claims to defeat ("every complete
factored `q`-shape check (`R` any deterministic `q`-shape rule)"). The
definition is faithful to the note; no repair is needed here.

### 2.2 Equal profiles at `F` do not give equal acceptance

Take `F = {J_1, J_2} = {(0,1), (0,2)}`, the rule `R(w) = F` for every `w`
(so there is no shape-set subtlety at all), and the check

```
accept  iff  count_{J_1}(reads)[CA] = 0  and  count_{J_2}(reads)[CC] = 0.
```

This is a fixed function of the empirical `F`-profiles only (it does not
even look at the predicted profiles), hence a factored deterministic check.
For `g = AAAACCACCC` and `S = AAACAACCCC` the predicted profiles at `F`
are equal (§1). But for one read let

```
a = P_g(the read avoids CA at J_1 and CC at J_2) = 255707/360000,
b = P_S(the same)                                    = 679313/1080000,
```

computed exactly by pushing the clean pattern law through the DNA channel.
Then over `n` iid reads the acceptance probabilities are `a^n` under truth
`g` and `b^n` under truth `S`; `a != b` (both are in `(0,1)`), so they
differ for every `n >= 1` (block [B] verifies `a^n != b^n` for `n = 1..6`).
The acceptance *function* is the same for both truths; the *law of its
argument* is not. So the sentence in note §3,

> equal profiles make the functions for candidates `g` and `S` identical,
> so `Pr_S[accept g] = Pr_S[accept S]`

is false in its conclusion for factored checks as defined. (The check need
not be complete; it refutes the inference, which is what §3 uses. The
counterexample pair has positive per-read joint TV `5488/16875`, so the
effect is not an artefact of the model.)

### 2.3 The shape-set conflation

Even granting the (false) marginal-to-acceptance step, the displayed
identity evaluates both candidates at the same `F`. The check's rule is
`R`, so candidate `S` is evaluated at `F(S)`, not at `F(g)`, while
`(P-complete)` for the truth `S` is a statement about `F(S)`. If
`F(S) != F(g)` the two acceptance functions are different functions and
the identity has no content. This is not a technicality: a rule that
encodes the word in `F` (e.g. `F` determined by a hash of `g` into a
shape-set code) is injective on `G`, so `F(S) != F(g)` for every
`S != g`. The repair cannot assume a common shape set.

### 2.4 Randomized and non-factored rules

The note now states "The rule `R` is deterministic ... read-independent
randomized shape draws are not covered (audit repair R-A1)", the theorem's
consequence says "`R` any deterministic `q`-shape rule", and the first
audit and the O7 entry repeat that the claim is restricted to
deterministic rules. I found no surviving randomized claim in the note,
the review or the gap map. This sub-item **passes**; what fails is the
factored-check transfer itself.

### 2.5 Repair R-B1: count joint profiles

For `F` let `U_F = union_{J in F} J`, so `|U_F| <= 4q`, and let
`kappa_F(w)` be the joint pattern profile of `w` on `U_F` (counts of all
patterns on the union). If `kappa_F(S) = kappa_F(g)`, then every `J in F`
has equal marginals and, more importantly, the per-read joint law of all
letters in `U_F` is the same under the truths `S` and `g` (the clean joint
pattern law is `(1/m) kappa_F`, pushed through `K^{tensor |U_F|}`). Hence
the whole empirical `F`-profile vector has the same law under `S` and `g`.

Counting, as in note §2: `|G| >= 2^m/(2m)`; `Bad_F = {w in G : kappa_F(w)
is unique in G}` has `|Bad_F| <= (m+1)^{2^{|U_F|}} <= (m+1)^{16^q}`; there
are at most `(q+1)(4L^3)^q` sets `F`; so under

```
(ii')   (q+1)(4L^3)^q (L^2+1)^{16^q} (2L^2) < 2^{L^2}
```

some `g in G` lies outside every `Bad_F`: for every `F` there is
`S in G`, `S != g`, with `kappa_F(S) = kappa_F(g)`. Take `F = F(g)` and
this `S`. Then `S` is not a rotation of `g`, and with `A` the acceptance
function of the check at `F`,

```
Pr_S[accept g] = Pr_g[accept g] >= 1 - 2^-u
```

by `(P-complete)` for the truth `g` (candidate `g`, shape set `F(g)`,
predicted profiles of `g`); no use of `F(S)` is made. Since `g` is not a
rotation of `S`, `(P-sound)` demands `<= 2^-u`, a contradiction for
`u >= 3`.

With (i), (iii), (iv) as in note §2, (ii') first holds at
`L_0^joint(q) = 53, 104, 257, 1155` for `q = 1..4` (exact integers, block
[D]; `q = 1, 2` coincide with the marginal table `53, 104`, `q = 3, 4`
exceed it), and for every fixed `q` existence follows from
`L^2 ln 2 - 2 * 16^q ln L -> infinity`. The note §3 now carries this
correction; its §5 table remains the exact threshold table of the
marginal-profile statement.

## 3. Item 3 - persistence and condition (i): PASS

Condition (i). The non-simple fraction is at most
`L^4 2^{-(L-1)/2}`. This is `<= 1/2` iff `2L^4 <= 2^{(L-1)/2}`, i.e.
`4L^8 <= 2^{L-1}`, i.e. exactly `L^8 <= 2^{L-3}` (repaired form). With the
old `L^8 <= 2^{L-2}` one gets only `<= 2^{-1/2}`: at `L = 47`,
`47^8 <= 2^45` and `47^8 > 2^44`, so the fraction bound is in
`(1/2, 2^{-1/2}]` (block [C]). The repair is correct and the witness is
correct.

Persistence. `C(L) = 2^{L-3}/L^8` has `C(L+1)/C(L) = 2L^8/(L+1)^8 >= 1`
under (iv) `(L+1)^8 <= 2L^8`. For (ii), `A(L+1)/A(L)` equals
`((L+1)/L)^{3q} * (((L+1)^2+1)/(L^2+1))^{16q} * ((L+1)/L)^2`; the middle
factor is `< 1` (its numerator is larger), so
`A(L+1)/A(L) <= ((L+1)/L)^{3q+2} <= ((L+1)/L)^{35q+2}`, and
`B(L+1)/B(L) = 2^{2L+1} >= 2`; under (iii) `A/B` is nonincreasing. (iii)
and (iv) persist because `((L+1)/L)^k` decreases in `L`. Every step is
correct after the repair; the originally displayed comparison
`(L^2+1)/((L+1)^2+1) <= (L/(L+1))^2` is indeed reversed (cross-multiplying
gives `(L+1)^2 <= L^2`), which block [C] rechecks.

Thresholds. Under (i)-(iv) with the repaired (i), the minimal `L` is
exactly `53, 104, 154, 205, 255, 306` for `q = 1..6`, under both the
note's form of (ii) (`2^{L^2-1}`) and the exact form (3) (`2^{L^2}`), and
`L_0 - 1` fails in each case; all conditions hold on `L_0..L_0+199`
(block [C]). One quantitative remark: condition (iii) alone is binding at
every one of the six thresholds ((i) first holds at `L = 48`, (iv) at
`L = 12`, (ii) at `L = 12, 18, 23, 27, 30, 33`), so the table certifies
(iii) and the other conditions have slack; this is consistent with the
note's proof and does not weaken it. Item 3 **PASS**.

## 4. Item 4 - consistency and scope: PASS with repair R-B2

Before R-B1, the three documents said the same thing: the note §0/§3/§7,
the first audit §0/§3/§5 and the O7 paragraph and E27 of
[m2-gap-map-506.md](m2-gap-map-506.md) all described the function-identity
repair, the deterministic-only restriction, unchanged thresholds, and
`Lemma W`/`O7` OPEN. Nothing was upgraded: E27's `LABEL` is `OPEN`, the O7
heading is OPEN, and the note says "Lemma W stays **OPEN**; O7 is
unchanged". Those statuses are still correct.

After R-B1 the note says more than the first audit (the joint-profile
threshold); the first audit's item-3 conclusion is correct for `q = 1, 2`
and for the marginal statement, and superseded for the general factored
class. I have not edited the first audit (it is a historical snapshot).
The gap map's O7 entry now carries the re-audit AUDIT-STATUS paragraph
(R-B2), so the current documents agree. No leaf changes status. Item 4
**PASS with repair R-B2**.

## 5. Repairs applied

| # | Location | Change | Was it false as written? |
|---|---|---|---|
| R-B1 | [lemmaw-shapes-506.md](lemmaw-shapes-506.md) §0 (the consequence), §3 (new correction paragraph), §7 (ledger) | The factored-check consequence is stated at the joint-profile threshold `L_0^joint(q)`; the explicit `L = 5` factored check refuting the marginal-to-acceptance step is recorded | The step `Pr_S[accept g] = Pr_S[accept S]` from equal per-shape profiles was **a proof gap** (the inference is false; I do not claim the asymptotic theorem itself is false) |
| R-B2 | [m2-gap-map-506.md](m2-gap-map-506.md) §O7 | Re-audit paragraph with the AUDIT-STATUS quote added | No status change; the paragraph records the re-audit |

## 6. Finite verifier

`python3 docs/research/verify_506_lemmaw_shapes_reaudit.py` - 8,564 exact
checks, about 6 s, no shared code, no floating point in any decision:

* [A] the `L = 5` pair: simplicity, primitivity, distinct rotations,
  equal `(0,1)`/`(0,2)` profiles, different `(0,1,2)` profiles, brute-force
  singleton fibres over all `1024` words, equal noisy per-shape marginals,
  per-read joint TV exactly `5488/16875`;
* [B] the factored check of §2.2: `a = 255707/360000`,
  `b = 679313/1080000`, `a^n != b^n` for `n = 1..6`;
* [C] thresholds under repaired (i): minimal `L = 53, 104, 154, 205, 255,
  306` for `q = 1..6` under both forms of (ii), failure at `L_0 - 1`,
  persistence to `L_0 + 199`, (iii) binding, the exact ratio steps
  (middle factor `< 1`, reversed comparison, `A`-ratio, `B`-ratio,
  `A/B` nonincrease), and the `L = 47` witness;
* [D] joint-profile thresholds `q = 1..4`: `53, 104, 257, 1155`, each tight
  (`L_0 - 1` fails), with `q = 1, 2` equal to the marginal table;
* [E] scale identities `(15/14)^8 < 2` and `N_sh <= 4L^3`.

## 7. Ledger

**Question.** Re-audit of the R-A1-R-A5 repairs to Theorem OBS at exactly
`epsilon = 1/20`, Lemma W route (a), O7: (1) does the `L = 5`
counterexample to the old identical-law sentence recompute exactly;
(2) is the repaired item-3 argument correct - what is a factored
deterministic check, does equal pattern profiles on `F` give equal
acceptance for every such check, and is the randomized claim gone;
(3) do the repaired persistence argument and condition (i) hold, with the
thresholds `53/104/154/205/255/306`; (4) do the note, the first audit and
the gap map agree, and is nothing upgraded?

**Result.** Items 1 and 3 PASS; item 2 FAIL as written (the
marginal-to-acceptance inference is false: exact factored check at
`L = 5` with acceptance probabilities `(255707/360000)^n` vs
`(679313/1080000)^n` at equal predicted profiles; and `F(g)` vs `F(S)` is
conflated), repaired by the joint-profile count R-B1 with thresholds
`53, 104, 257, 1155` for `q = 1..4`; item 4 PASS with R-B2. Lemma W and
O7 remain OPEN.

**Epistemic class.** Independent re-audit: re-derived proofs plus exact
finite recomputation with independent code. The joint-profile counting
repair is a proof (counting argument), not a finite check; its thresholds
`q = 1..4` are verified finite. Not Lean. No general lower bound; the
route-(a) obstruction remains at the factored deterministic class only.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; binary sub-alphabet for the obstruction (a rule that
must work for all DNA truths fails on binary ones); the audited imports
the note cites (binary fibre = DNA fibre, Theorem S context, eigenvalue
`14/15`, `Psi^sharp` interface) are taken at their audited scopes, as in
the first audit. The joint-profile counting uses only Lemma S and the
simple-necklace count, both proved in the note.

**Evidence.** This note (§§1-4); `verify_506_lemmaw_shapes_reaudit.py`
(8,564 exact checks); the first audit's verifier re-run as a consistency
check (11,433 checks pass, `TV = 5488/16875`); the note's own verifier
(350 checks pass); `verify_506_m2_gap_map.py` prints `OK` on this tree;
`scripts/check-research-docs.py` passes.

**Failed approaches.**
- Trying to keep the original thresholds by proving equal acceptance from
  equal marginals via a "zero-event" statistic: the largest per-read spread
  of a two-shape zero event on this pair is `1372/16875`, and no cell makes
  one truth's zero event `2^-u`-small while the other's is near `1`, so the
  family refutes the inference but does not give a complete-check
  counterexample. (Recorded because it is the tempting first fix.)
- Trying to find a partner `S` with `F(S) = F(g)` by iterating
  `S -> partner at F(S)`: a rule injective on `G` gives a cycle on which all
  `F` values are distinct, so no such fixed point is guaranteed.
- Keeping the marginal table as a valid threshold for arbitrary factored
  checks: refuted by the explicit check of §2.2.

**Recommended next packet.** Either compute `L_0^joint(q)` exactly for
`q >= 5` (large but finite; the counting inequality is explicit) and fold
the two threshold tables into the O7 record, or leave route (a) at the
factored deterministic class and attack the remaining Lemma W routes
(data-adaptive shape selection with an `O(nL)` sketch, span-`L`/growing
order functionals, or an `O(nL)` likelihood-ratio implementation), each
still facing the cross-length `lcm`/`h_min` problem. O7 stays OPEN.

**Branch and commit.** `research/506-s50-lemmawareaudit-20261215`, based on
`origin/research/506-s50-lemmawaaudit-20261215` at `c8123483` (already
containing `origin/optimal-noisy` at `766b79f8`); the re-audit note,
`verify_506_lemmaw_shapes_reaudit.py`, the R-B1 correction and the O7/R-B2
status line are committed on it (signed; see branch history). Not merged
into `optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs**
