# Independent audit of the shared `(P-sound)` certificate at fixed order 4
(Theorem L4, the binary census, Theorem S, and the two obstructions):
PASS with repairs R1-R6 (#506, milestone 2, leaf O7)

Status: **independent audit, PASS with repairs R1-R6; not a new result.**
Session 50, 2026-12-15, branch `research/506-s50-lemmaw4audit-20261215`,
based on `origin/research/506-s50-lemmaw4-20261215` at `c523fb3d` merged
with `origin/optimal-noisy` at `995e4282` (merge commit `5ce83e34`).
The note under audit is [lemmaw4-506.md](lemmaw4-506.md); repairs R1-R6
below have been applied to it on this branch. Companion checker:
[`verify_506_lemmaw4_audit.py`](verify_506_lemmaw4_audit.py) (`1,245,870`
exact checks, 208 s under shared machine load; exact integer/Fraction
arithmetic only).

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution,
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, the estimator gets neither `h` nor
`B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`).
I audited the note from its definitions, without using the author's
verifier `verify_506_lemmaw4.py` as evidence: every component of my
checker is a separate implementation (Booth canonical forms instead of
FKM generation; parity/XOR moments validated against the naive
product-sum definition and against inclusion-exclusion; prefix-DFS and
de Bruijn Eulerian-circuit fibre tests instead of Gosper submask
iteration). I did not run the author's verifier.

Labels: **PASS**, **PASS with repair**, **FAIL**; repairs are R1-R6.
For each repair I state whether the statement was false as written.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Binary fibre = DNA fibre reduction (§1 of the note) | **PASS** |
| 2 | Census: binary normalised order-`<=4` moment classes, `h <= 18` in the verifier, `h <= 20` in the search, `L = 5..12`, no class contains two `C_506(L)` members (same- or cross-length), repeated windows included; normalisation hides nothing | **PASS with repair R1** (scope sentences in §0/§3.2; proposition true on the extended range my audit checks) |
| 3 | Theorem S: eigenvalue `14/15`, parity gap `2/h`, Bernstein constants, `C = 3x10^6`, conditional hypotheses stated | **PASS with repair R4** (one wrong constant in the displayed chain; theorem and constant `C` stand) |
| 4 | Two obstructions: full family `Theta(L^3)` shapes, not `O(nL)`; cross-length uniformity loses exactly a factor `L` (integrality `1/lcm(h,m)` vs the `B^4/L` scale of `N*`, two-run family at gap exactly `4/lcm`) | **PASS with repairs R3, R5, R6** |
| 5 | Imports at audited scopes, status honesty, gap-map entry, `verify_506_m2_gap_map.py` OK | **PASS with repairs R2, R5** (Theorem R `(LA-L)` qualifier; one unaudited import labelled; one section citation corrected) |

Overall: **PASS with repairs R1-R6.** Lemma W is not claimed by the note
and O7 stays OPEN; that status is honest. Theorem L4 (no both-in-class
order-`<=4`-blind pair at `L <= 4`, every length) is used inside items
2-3 and is re-derived in §2 below.

## 1. Item (1): the binary fibre equals the DNA fibre — PASS

Re-derivation. Let `w` be a binary (`{A,C}`) circular word, `h >= L >= 1`,
and let `x` be any DNA word with `D_L(x) = D_L(w)` as multisets. Every
length-`L` window of `x` occurs in `w`, hence lies in `{A,C}^L`. Every
position `i` of `x` lies in the window starting at `i`, so every letter
of `x` is in `{A,C}`. Hence the DNA fibre of a binary word is contained
in its binary fibre, and the two coincide. The Parikh forcing used by
all three fibre tests is the same covering count: summing letter counts
over the `h` circular windows counts each position exactly `L` times
(the starts covering a fixed position are `L` distinct elements of
`Z_h` because `L <= h`), so `D_L` determines the letter-count vector.
The note's two-sentence proof is complete as written; no repair.

## 2. Theorem L4 mechanism (used in items 2-3)

At `L <= 4`, every subset `K` of `[0,L-1]` has `|K| <= 4`, and by
circular translation invariance `mu_K(w) = mu_{K - min K}(w)`, so the
anchored (`0 in J`) normalised moments of sizes `1..4`, plus the empty
moment `1`, are all Walsh coefficients of the normalised window law:
`D_L(w)[p]/h = 2^{-L} sum_K sigma_K(p) mu_K(w)/h`. Equal normalised
moment vectors therefore give equal normalised `D_L` laws. My checker
block E verifies both steps exactly for every binary word `h <= 10`
(not only necklaces): the moment key always determines a single
normalised `D_L` profile, and Walsh inversion from the moments
reproduces the profile. Same length: the unnormalised multisets agree,
so a partner lies in the own-length fibre, which is a singleton for a
class member. Cross length: equal normalised `D_L` laws give equal read
laws `q_w(y) = sum_v (D_L(w)[v]/h) prod_i K(v_i, y_i)`, and imported
Theorem R (item 5) puts the longer word outside `C_506(L)`. The
argument is correct modulo the `(LA-L)` qualifier of R2.

## 3. Item (2): the census — PASS with repair R1

**My sub-range (stated as required): the full shipped range, and more.**
I re-ran an independent implementation on **all** primitive binary
necklaces with `h <= 18` and `L = 5..12` (the note's verifier range),
plus a spot reproduction of the recorded long-search line at `L = 12`,
`h <= 20`, plus an extension to `L = 13..18`, `h <= 18` inside the
shipped checker and `L = 13..20`, `h <= 20` as a recorded exploration
(§7). Repeated windows are included throughout: the pool is every
primitive necklace, with no distinct-window restriction.

Independence of the re-run. Necklaces are enumerated by brute force
over masks with Booth minimal-rotation canonical forms and checked
against the exact Lyndon count `(1/h) sum_{d|h} mu(d) 2^{h/d}` for
`h <= 14` (block A). Moments use the parity implementation
`mu_J = h - 2 * #{t : odd number of C's in t+J}`, proved equal to the
naive product-sum definition for every binary word `h <= 10` and every
`L <= h`, and for `h <= 8` also equal to an inclusion-exclusion
implementation over C-correlations (block B); parity
`mu_J = h (mod 2)` is checked on the same range. Fibre membership is
decided in the census by two algorithmically independent tests — a
prefix DFS over the Parikh class pruned by the window multiset, and
enumeration of Eulerian circuits of the de Bruijn multigraph branching
only on distinct next vertices — which agreed on every collision word
in every census line (`euler_aborted=0` throughout; the DFS is the
fallback only where the circuit enumeration is capped, and no such
case arose). All three tests (adding Parikh enumeration by position
combinations) agree on every primitive necklace `h <= 10` at every
`L <= h` (1,740 cases) and reproduce the known values, including the
`h = 8, L = 4` non-class collision words (block C).

Result. The note's §3.2 table is reproduced exactly, line by line:

```
L=5 : pool=31034 coll_groups=8107 cross_groups=70  words_in_coll=22422 class_words_in_coll=68 blind=0
L=6 : pool=31028 coll_groups=4248 cross_groups=40  words_in_coll=9100  class_words_in_coll=40 blind=0
L=7 : pool=31019 coll_groups=1227 cross_groups=14  words_in_coll=2507  class_words_in_coll=14 blind=0
L=8 : pool=31001 coll_groups=279  cross_groups=6   words_in_coll=560   class_words_in_coll=6  blind=0
L=9 : pool=30971 coll_groups=79   cross_groups=0   words_in_coll=158   class_words_in_coll=0  blind=0
L=10: pool=30915 coll_groups=14   cross_groups=0   words_in_coll=28    class_words_in_coll=0  blind=0
L=11: pool=30816 coll_groups=2    cross_groups=0   words_in_coll=4     class_words_in_coll=0  blind=0
L=12: pool=30630 coll_groups=0    cross_groups=0   words_in_coll=0     class_words_in_coll=0  blind=0
```

and the recorded long-search line `L=12, h<=20: pool=110601 coll=2
cross=0 words=4 class=0 blind=0` is reproduced. At `L = 5` all 22,422
collision words have a repeated `(L-1)`-window, so the repeated-window
regime is exercised non-vacuously (this matches the distinct-window
injectivity of [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md): a word
with distinct `(L-1)`-windows cannot be in a collision group there).
No group — same-length or cross-length — contains two class members.

Normalisation hides nothing. The gcd-pair key `(E/g, h/g)`,
`g = gcd(E,h)`, is the reduced form of the rational `E/h`: two such
pairs are equal iff the rationals are equal (uniqueness of reduced
fractions; checked exhaustively against `Fraction` equality for every
word `h <= 10`, block B). Same-length comparison is unaffected
trivially; cross-length comparison identifies exactly equal normalised
vectors. The shape family is the same for every `h >= L` at fixed `L`,
and anchored shapes determine all subset moments by translation
invariance (§2), so no pair a real marginal check could confuse is
split or merged by the key. My census groups by a hash of this exact
key with exact regrouping inside buckets, so hash collisions cannot
merge distinct classes either.

**Repair R1 (scope sentences).** §0 and §3.2 of the note asserted no
both-in-class pair "for binary words with `h <= 18` / `h <= 20`, any
`L >= 2`". The note's own computations cover `L <= 4` (Theorem L4) and
`5 <= L <= 12`; for `13 <= L <= 20` with `h <= 20` they cover nothing.
My audit exploration (§7) found **zero normalised-moment collisions at
all** for `13 <= L <= 20`, `h <= 20`, and for `L > 20` the condition
`h >= L` excludes `h <= 20` vacuously — so the proposition is true at
every `L`, but was unsupported at that scope in the note. The two
sentences now state the ranges explicitly and cite this audit for
`13 <= L <= 20`. *False as written?* No — the proposition holds; the
evidence scope behind the sentence was incomplete. This is an
evidence-scope repair, not a counterexample.

## 4. Item (3): Theorem S — PASS with repair R4

Eigenvalue. On the pattern basis relevant here — functions of a binary
clean letter, spanned by `1` and `f` with `f(A)=+1`, `f(C)=-1`,
extended by `f(G)=f(T)=0` — one 5%-channel use gives
`E[f(Y)|X=A] = 19/20 - 1/60 = 14/15`,
`E[f(Y)|X=C] = 1/60 - 19/20 = -14/15`, and `E[f(Y)|X in {G,T}] = 0`
(exact, block F(i)). Hence for binary truths the noisy moment
factorises, `E prod_{j in J} f(Y_{t+j}) = (14/15)^{|J|} prod_{j in J}
x_{t+j}`, by independence of the channel uses; this is verified by
literal enumeration over all `4^L` reads at `L = 3,4` (block F(ii)).
The start average is exact by circular translation invariance, and the
per-read statistic (average over the `L - max J` internal starts) lies
in `[-1,1]`, so its variance is `<= 1`.

Parity gap. `mu_J` is a sum of `h` signs, hence `mu_J = h (mod 2)`;
two same-length words differ by an even integer at every shape, so a
nonzero normalised gap is `>= 2/h`, and the noisy gap at a separating
shape is at least twice the threshold `(14/15)^{|J|}/h` (block F(iii),
F(ii)).

Bernstein and `C`. For centred summands bounded by `2` with variance
`<= 1`, Bernstein gives
`Pr[|Zhat - EZ| >= tau] <= 2 exp(-n tau^2/(2 + 4 tau/3))`, and for
`tau <= 1` the denominator is `<= 10/3`, giving the note's
`2 exp(-3 n tau^2/10)`. With `tau >= (14/15)^4/B` and a union bound
over `N_sh <= 4L^3` shapes (exact count
`N_sh = (L^3 - 3L^2 + 8L)/6`, block F(vii)), the requirement
`n >= (10/(3 (14/15)^8)) B^2 ((u+4) ln 2 + 3 ln L)` suffices, and
`(15/14)^8 < 2` gives the `(20/3)` form. Dominance by `C N*` uses
`C c_B > 50` (`C = 3x10^6`, `c_B > 1/60000`), `B^4/L >= B^2 (L+2)` for
`B >= L+1`, `ln 2 < 7/10` and `ln L <= L/2` (both from `e > 65/24`:
`(65/24)^7 > 2^10` and `(65/24)^L >= L^2` for `L >= 2` by induction,
step ratio `(65/24)(L/(L+1))^2 >= (65/24)(4/9) > 1`; block F(v)).

Conditional hypotheses are stated where used: distinct normalised
moment vectors, `B > L`, `u >= 3`, `delta = 2^{-u}` in the theorem
statement; the general-`delta` conversion is labelled as the usual
factor change. The note is explicit that injectivity is a hypothesis
and that the theorem is vacuous where a blind pair exists.

**Repair R4 (displayed chain).** §4.3 concluded the chain with
`u(50L + 100 - 14/3) >= 3(50L + 95) > 10L + 28/3`. The needed right
side is `10L + 56/3` (since `(20/3)(7/10)(u+4) = (14/3)(u+4)` has
constant term `56/3`, not `28/3`); the displayed final constant is
half the needed one, so the implication as written does not close,
even though the stronger intermediate bound `150L + 286` does. The
display now reads `... >= 3(50L + 100 - 14/3) = 150L + 286 >
10L + 56/3`, and block F(vi) verifies the underlying linear inequality
for all `L >= 2`, `u >= 3` by monotonicity (not only on the author's
finite grid). *False as written?* The displayed chain's final step
was insufficient/wrong-constant; Theorem S and `C = 3x10^6` are true
and unaffected.

## 5. Item (4): the two obstructions — PASS with repairs R3, R5, R6

Runtime. `N_sh = sum_{s<=4} C(L-1, s-1) = (L^3 - 3L^2 + 8L)/6 =
Theta(L^3)` exactly (block F(vii); `N_sh(20) = 1160`). Any check that
materialises the full empirical shape vector writes `Omega(N_sh)`
words, which exceeds the `O(nL) = O(L)` budget at `n = 1` for
`L >= 5`; the straightforward computation is `Theta(n L^4)`. The note
correctly limits the claim to materialising checks and explicitly
disclaims an `Omega(nL)` lower bound for every aggregate statistic.
**Repair R6:** the aside that candidate-side moments are "within
budget at the promise scale" was not established (it depends on the
dispatch ceiling `U`); it now records only the straightforward
`Theta(m L^3)` cost and that budget fit is not asserted. The
obstruction does not use that clause. *False as written?* The
within-budget clause was unsupported as written; the obstruction
itself is unaffected.

Cross-length. A nonzero normalised gap is `>= 1/lcm(h,m)` (integrality:
`|a/h - b/m| = k/lcm(h,m)` since `gcd(h,m)` divides `am - bh`), and a
threshold separating at that scale needs, with `lcm(h,m) <= hm <= Bm`
in the worst case (`h, m <= B`), `n` of order
`(u + log L) B^2 m^2 (15/14)^8` by the §4.3 Bernstein form, against
`C N*` of order `C c_B B^4 u/L`. The exact ratio lower bound is
`>= (2/45) L m^2/B^2 >= 2L/45` at `m = B` (using `ln 2 > 2/3`,
`(14/15)^8 < 1`, `(u+4)/u >= 1`; block G): exactly one factor `L` is
lost, uniformly in `m <= B` worst-case, and the note states this as a
statement about the bound, not a lower bound over all checks. The
estimator-blindness of `lcm` is correct: `h_min | h` with quotient
`b >= 1` unknown leaves `lcm(b h_min, m)` undetermined. **Repair R5
(first half):** width-9 Corollary B is an unaudited import; the note
now says so and that only the algebra `h_min | h` is used. *False as
written?* No — the algebra is elementary and the obstruction stands
without the recovery event.

Two-run tightness. For `S_L = A^{L+5}C` (`h = L+6`) and
`g_L = A^{L+12} C A^{L-2} C` (`m = 2L+12 = 2h`, so `lcm(h,m) = m`), the
maximum order-`<=4` normalised gap is exactly `4/lcm(h,m)`, attained
at shape `(0, L-1)`; I verified this by direct naive moments for
`3 <= L <= 12` (the note claims `6..11`; block F(iv)), together with
primitivity and `C_506(L)` membership by the DFS fibre test at every
one of those `L`. The `1/lcm` scale is therefore attained up to the
factor `4`, while this family has `lcm = Theta(B)` and separates — as
the note itself says. **Repair R3:** the note cited membership as
"imported audited" without the `L >= 10` scope of
[psound-wide-506.md](psound-wide-506.md) Proposition 4.1; the text now
gives that scope and cites the audit checker's finite verification at
`6 <= L <= 9`. *False as written?* No — membership holds at
`6..11`; the citation scope was overbroad.

## 6. Item (5): imports, status, gap map — PASS with repairs R2, R5

(i) Theorem R ([psound-noncentral-506.md](psound-noncentral-506.md) §3,
audited PASS with repairs in
[psound-noncentral-audit-506.md](psound-noncentral-audit-506.md)) is
proved there **modulo `(LA-L)`**, the unique-mer import from nstar8
Lemma A item 3, audited PASS with repair R1 in
[nstar8-audit-506.md](nstar8-audit-506.md) (the false minor clause
about segment tails does not affect the `u_S >= 1` conclusion used).
**Repair R2:** the note cited Theorem R as flatly "imported audited"
in the Theorem L4 proof and in §1(i); both places now carry the
`(LA-L)` qualifier. *False as written?* No — Theorem R(3) holds at
the audited scope; the qualifier was missing (the same omission
previously repaired for width9 citations in
[b-gt-l-reaudit-506.md](b-gt-l-reaudit-506.md)).

(ii) The `N*` lower bound `N*(B,L,2^{-t}) >= (ln 2)/(684 v_5) B^4 t/L`
([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
§7, independently audited with no blocking defect; the `g = B-1` form
also audited in [nstar-audit-506.md](nstar-audit-506.md) §1b via the
KL-bracket route). I re-derived the §7 chain exactly: for the one-C
pair at `g = B-1`, `h' = B`, each channel factor ratio is `>= 1/57`,
so `q_{h'}/P_0 >= 1/57`, the `chi^2` bound
`KL <= chi^2 <= 57 L v_5/(g^2 h'^2)` follows from
`Var_{P_0}(Z) = L v_5` with `v_5 = 45472/855`, and
`(t-2) >= t/3`, `(B-1)^2 >= B^2/4` give the constant `684 = 3*57*4`.
The weakened constant `c_B > 1/60000` used by Theorem S is safe at
either audited route. PASS as cited.

(iii) The `B = L` scale is X5 item 3 of
[composition3-promise-506.md](composition3-promise-506.md), not §2.4.
**Repair R5 (second half).** *False as written?* No — the scale
statement is correct; the section number was wrong.

(iv) The order-2/order-3 obstruction pairs of
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5.2 are recomputed in my
block C (profiles equal through the stated order, first difference at
the next order including the `CCAC` counts `1` vs `2`, both members
primitive and in class by the DFS test). The exact gap lemma imported
in §4.2 is [psound-crosslength-506.md](psound-crosslength-506.md)
Lemma A, audited PASS. Reflection inputs (v) rest on
[b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md), PASS
after repairs; the note uses only that the full moment vector is
reflection-closed, which my census tests directly.

Status honesty. The note does not claim Lemma W, does not claim a
general lower bound, and keeps O7 OPEN in §0, §5 and §7; the gap-map
§O7 progress entry states the same ranges and the same open status
accurately (its `L = 5..12` scoping was already correct). The note's
status line has been updated to record this audit. On the merged tree,
`python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 700 gap-map checks passed`.

## 7. Recorded exploration: `L = 13..20`, `h <= 20`

Run with the shipped checker's own `census` routine (same independent
components) over brute-force Booth pools for `13 <= h <= 20`; driver:

```python
pool = {h: primitive_necklaces(h) for h in range(13, 21)}
for L in range(13, 21):
    print(L, census(pool, L, 20)[:5])   # pool, coll, cross, words, class
```

Recorded output (545 s total; pools are exact necklace counts):

```
L=13: pool=110266 coll_groups=0 cross_groups=0 words_in_coll=0 class_words_in_coll=0 blind=0 euler_aborted=0
L=14: pool=109636 coll_groups=0 cross_groups=0 words_in_coll=0 class_words_in_coll=0 blind=0 euler_aborted=0
L=15: pool=108475 coll_groups=0 cross_groups=0 words_in_coll=0 class_words_in_coll=0 blind=0 euler_aborted=0
L=16: pool=106293 coll_groups=0 cross_groups=0 words_in_coll=0 class_words_in_coll=0 blind=0 euler_aborted=0
L=17: pool=102213 coll_groups=0 cross_groups=0 words_in_coll=0 class_words_in_coll=0 blind=0 euler_aborted=0
L=18: pool=94503  coll_groups=0 cross_groups=0 words_in_coll=0 class_words_in_coll=0 blind=0 euler_aborted=0
L=19: pool=79971  coll_groups=0 cross_groups=0 words_in_coll=0 class_words_in_coll=0 blind=0 euler_aborted=0
L=20: pool=52377  coll_groups=0 cross_groups=0 words_in_coll=0 class_words_in_coll=0 blind=0 euler_aborted=0
```

The `13 <= L <= 18`, `h <= 18` part of this is also inside the shipped
checker (block D extension); the `h = 19,20` rows are this recorded
finite computation. No collision at all exists there, blind or
otherwise.

## 8. Repairs applied

| # | Location in [lemmaw4-506.md](lemmaw4-506.md) | Change | Statement false as written? |
|---|---|---|---|
| R1 | §0 census paragraph; §3.2 reading | Ranges stated explicitly (`L<=4` theorem; `5..12` census; `13..20` audit extension; `L>20` vacuous at `h<=20`) | No — proposition true; evidence scope incomplete |
| R2 | Theorem L4 proof; §1(i); status line | `(LA-L)` qualifier on Theorem R; status records this audit | No — holds at audited scope |
| R3 | §4.4 two-run family | Membership import scoped to `L>=10`; `6<=L<=9` cited to audit block F | No — membership true, citation overbroad |
| R4 | §4.3 chain display | `28/3` corrected to `56/3` with the stronger intermediate `150L+286` | Display implication insufficient as written; Theorem S true |
| R5 | §4.4 (`h_min`); §0/§1(iii) (`B=L` scale) | Width-9 Corollary B labelled unaudited, algebra-only use; citation corrected to X5 item 3 | No — labels/citation only |
| R6 | §4.5 candidate-side aside | Unproved within-budget clause removed | Clause unsupported as written; obstruction unaffected |

## 9. Finite verifier

`python3 docs/research/verify_506_lemmaw4_audit.py` — 1,245,870 exact
checks: [A] Booth enumeration vs exact Lyndon counts, `h<=14`;
[B] moments (parity vs naive `h<=10`, inclusion-exclusion `h<=8`),
parity, normalisation vs `Fraction`; [C] three fibre tests agree,
`h<=10`, known values, order-2/3 pairs recomputed;
[D] census `h<=18`, `L=5..12` (note's table reproduced), long-search
`L=12,h<=20` line reproduced, extension `L=13..18,h<=18` zero
collisions, repeated windows counted; [E] `L<=4` Walsh inversion and
moment-key-to-profile determination, all words `h<=10`;
[F] eigenvalue `14/15`, literal noisy factorisation, parity,
two-run family (membership, exact `4/lcm` gap), rational bounds,
Bernstein chain for all `L>=2, u>=3`, shape counts;
[G] cross-length factor-`L` ratio bound; [H] Theorem R finite spot
check (`h<=12`, `L<=5`). No floating point in any decision.

## 10. Ledger

**Question.** Independent audit of the #506 milestone-2 O7 packet at
exactly `epsilon = 1/20`: (1) binary-fibre = DNA-fibre reduction;
(2) the binary order-`<=4` census incl. repeated windows and its
normalisation; (3) Theorem S constants and stated conditional
hypotheses; (4) the `Theta(L^3)`-shape and factor-`L` cross-length
obstructions incl. the exact `4/lcm` two-run gap; (5) imports at
audited scopes, status honesty, gap-map entry.

**Result.** PASS with repairs R1-R6 (applied to
[lemmaw4-506.md](lemmaw4-506.md) on this branch). The reduction,
Theorem L4 mechanism, census table on `h<=18, L=5..12` (independently
reproduced, repeated windows included, normalisation exact), Theorem
S at `C = 3x10^6` conditional on injectivity and the imported audited
`N*` bound, both named obstructions (with the two-run gap exactly
`4/lcm`), and the open status of Lemma W/O7 all stand. One displayed
constant in the Bernstein chain was wrong as written (R4); no theorem
statement was false as written.

**Epistemic class.** Independent audit: re-derived proofs (§1, §2,
§4-§6 above) plus verified-finite recomputation and one recorded
finite exploration. Not Lean. No general lower bound claimed; Lemma W
and O7 remain OPEN.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
imports at their audited scopes as itemised in §6 (Theorem R modulo
`(LA-L)`; bounded-defect §7 `N*` bound; X5 item 3 `B=L` scale;
crosslength gap lemma; lemmaw/lemmaw2 audited results). Width-9
Corollary B used only through the algebra `h_min | h` (unaudited
import, R5).

**Evidence.** This note (§§1-7 re-derivations and recorded outputs);
`verify_506_lemmaw4_audit.py` (1,245,870 checks, 208 s);
`verify_506_m2_gap_map.py` prints `OK: 700 gap-map checks passed` on
the merged tree.

**Failed approaches.** A first draft of my checker classified census
words with the Parikh-enumeration test at `h = 18` and grouped `h<=20`
by exact `Fraction` keys; it was killed under shared machine load
(combinatorial blowup + memory) before finishing. The shipped checker
groups by hash of the exact key with exact regrouping and classifies
by the pruned DFS / Eulerian-circuit tests (Parikh retained where
cheap, `h<=10` validation), which runs in about three minutes.

**Recommended next packet.** Either (a) settle binary order-4
injectivity beyond `h <= 20` (a blind pair, or a min-gap theorem from
singleton fibres), or (b) attack Lemma W route (a): `O(1)`
candidate-chosen shapes with uniform `C N*` separation including the
cross-length `lcm` threshold problem. Quaternary injectivity beyond
the existing screen remains open in both directions.

**Branch and commit.** `research/506-s50-lemmaw4audit-20261215`,
based on `origin/research/506-s50-lemmaw4-20261215` at `c523fb3d`
merged with `origin/optimal-noisy` at `995e4282`; this audit note,
`verify_506_lemmaw4_audit.py`, repairs R1-R6 in `lemmaw4-506.md`, and
the merge are committed on it (signed; see branch history). Not merged
into `optimal-noisy` or `main` by this packet.
