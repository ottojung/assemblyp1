# O1 pair-balanced record + vertex packet: independent audit (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-O1P-1-R-O1P-3, applied on
this audit branch.** Session 50, 2026-12-20, branch
`research/506-s50-o1pairaudit-20261219`, based on
`origin/research/506-s50-o1pair-20261219` at `e2e03168` and merged with
`origin/optimal-noisy` at `c5aa509f`. Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate. Milestone 2 is **not** claimed, no general
lower bound is proved, and leaf O1 stays **OPEN**.

Audited target: [x10-o1-pair-506.md](x10-o1-pair-506.md) with its verifier
[verify_506_x10_o1_pair.py](verify_506_x10_o1_pair.py), and the O1 paragraph
it added to [m2-gap-map-506.md](m2-gap-map-506.md).

Inputs read on `origin/optimal-noisy` and the target branch, at their audited
scope: the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
the O1 and E10 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all
`AUDIT-STATUS` paragraphs; [m2-route-review-506.md](m2-route-review-506.md)
Sec. 4 rank 3; [x10-o1-rig-506.md](x10-o1-rig-506.md) with
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1-R-O1R-6);
[x7-q3-506.md](x7-q3-506.md) with [x7-q3-audit-506.md](x7-q3-audit-506.md)
(R1-R5); [x7-o1-arm-506.md](x7-o1-arm-506.md) with
[x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) (R1-R4);
[x7-o1-tag0-506.md](x7-o1-tag0-506.md) with
[x7-o1-tag0-review-506.md](x7-o1-tag0-review-506.md) (R1-R5);
[x7-o1-tb-506.md](x7-o1-tb-506.md) with
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (R-TB1-R-TB7);
[x7-o1-r0-506.md](x7-o1-r0-506.md) with
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (R-r0-1-R-r0-6);
[x10-o1-share-506.md](x10-o1-share-506.md) with
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) (R-S1-R-S8);
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) with
[x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md) (R-F1-R-F2);
[x10-o1-l5-506.md](x10-o1-l5-506.md) with
[x10-o1-l5-506-review.md](x10-o1-l5-506-review.md) (R-L5-1-R-L5-4);
[x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) and
[shared-verify-composition-506.md](shared-verify-composition-506.md). Only
repaired forms are used.

Independent verifier written for this audit:
[verify_506_x10_o1_pair_audit.py](verify_506_x10_o1_pair_audit.py) (no code
reuse; standard library only; exact integers, `Counter`s and `Fraction`s;
`6239` checks default, `7049` with `--wide`; about `1` s default and `5` s
with `--wide`; peak RSS about `20` MB).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The arm construction from the audited divisibility `p/gcd(p,w) | M_t(C)(a,b)`: proof, degree/divisibility form, and exactly what it certifies | **PASS** (Theorems 3.1-3.2 and Corollary 3.3 re-derived; the arm certifies the `S_401` truth through the `CCC` triple at the `N_7` scale, `52500 C_eff`, `O(nL)`) |
| 2 | Whether it certifies the explicit pair-balanced `J = 1` truth at `L = 400` where every tag-0 guard currently fails: exact claim and witness | **PASS** (`S_401 in A3_ann`; `e = 0`, `d = 1`, `N = 401`, threshold `< 1`; imported audited from tag-0 Cor. 5.3 and recomputed exactly) |
| 3 | The alternative claim that no pair-balanced single-cycle truth lies in `C_506` at `L >= 400`: attempted, proved, or not claimed | **PASS** (not attempted as a proof; correctly **refuted** by `S_401`, so no proof can exist) |
| 4 | The degree-`r` arms beyond `r = 16` on the home slice: recorded obstruction accurate | **PASS** (both cost ratios `< 1` through `r = 16`, table ratio at `r = 17` is `18.3555... > 18` exactly, and the ratio `4L/r` increases on `[17, L-1]`) |
| 5 | Failed approaches recorded, not used | **PASS** (period descent, full-window `C`-set statistic, chain separation by divisibility all recorded and unused) |
| 6 | The exact finite computations (171 checks) reproduced by independent code, every number matching | **PASS** (all numbers reproduced: `K`, `K4`, `D`, `R0 = 22`, `Rcost = 16`, vertex threshold `N = 4164745301`, `N_7`, `h`, match count `201`, `r = 17` ratio) |
| 7 | Scope: O1 OPEN, no leaf upgraded, milestone 2 not claimed, no merged statement contradicted, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS with repair** R-O1P-3 (verdict row 7 cited nonexistent Theorems 5.4-5.5; the work and soundness theorems are 5.3-5.4) |
| 8 | The verifier: rerun, non-vacuous, exact parsing, further mutations including statement-level | **PASS with caveats** (rerun `OK` at `171` checks, `1.0` s, `17.2` MB; exact `Counter`/`Fraction` decisions; of `24` further mutations `20` are caught and the `4` survivors are two equivalent mutations and two assertions covered elsewhere; the note's "about 8 s" is machine-dependent) |
| 9 | The gap-map update: O1 entry text accurate, labelled unaudited, upgrades no label | **PASS with repair** R-O1P-2 (the entry said `170` checks where the note and the verifier say `171`; the `r0 <= L-1` sentence is narrowed under R-O1P-1) |
| -- | Theorem 4.1 (`r0 <= L-1`), not one of the nine packet items but a claim of the note's Result | **PASS with repair** R-O1P-1 (the proof's circulation step is invalid; the statement is narrowed to **OPEN**, `r0 <= L` stands) |

## 1. The arm construction from the divisibility (item 1) -- PASS

**Theorem 3.1** is re-derived. For an `r`-balanced `S = C^m W` with
`h = mp + w`, `g = gcd(p,w)`, `p = g p'`, `w = g w'`, `h = g h'`, balance at an
offset set `A` reads `T_A(S)(phi) = (h'/p') e_phi` with `e_phi = T_A(C)(phi)`.
Since the left side is an integer, `p' | h' e_phi`; `h' = m p' + w'` and
`gcd(p', w') = 1` give `gcd(p', h') = 1`, hence `p' | e_phi`. Support equality
follows from `h'/p' > 0`, and at fixed `A` the `p = g p'` residues each
contribute one pattern, every positive `e_phi` being at least `p'`, so at most
`g` patterns are supported. This is correct, and at `r = 3` it is exactly
x7-o1-tb Lemma 4.1 (R-TB1 scope). Unlike x7-balance Theorem 2.1(2), the note
does not state the exact proportionality `T_A(S) = h' (T_A(C)/p')` at general
`r`; that is a harmless omission.

**Theorem 3.2** is correct: the insertion identity (tag-0 Lemma 5.1, audited)
gives `d_h = d^{(1)} + (m-1) e_P` for span `< p`, and
`p d_h - e_P h = p d^{(1)} - e_P (p + w) = g (p' d^{(1)} - e_P (p'+w'))`.
Its hypothesis `span <= L-1` implies `span < p` since `p >= L`. My verifier
checks the identity on thousands of small instances (`[C11-C12]`), not only
on the template word.

**Corollary 3.3** is correct: at the vertex offset set the support of `C` is
exactly `p` (simple cycle), so `p <= g`, i.e. `p | w`. This is the only
`(L-1)`-degree statement the note proves unconditionally, and it is
independent of R-O1P-1.

What the arm certifies: the truth `S_401 = C^m W` of x7-o1-arm Sec. 3.1 at
`L = 400`, `p = 401`, with the triple pattern `CCC` at offsets `(0,1,3)`, at
the `N_7 = ceil(3 C' h^4/L)` sample scale, at the `52500 C_eff` soundness
constant, with runtime `O(nL)`. The certificate is a tag-0-verified rotation
of the truth returned by the triple arm (`(P-complete)` on `A3*`,
x7-o1-tag0 Theorem 4.3). No claim of optimality or of a lower bound is made.

## 2. The explicit pair-balanced truth (item 2) -- PASS

The witness is exact and I reproduce it independently:

* `C = A^397 C A C C`, `W = A^397 C C A C`, `p = 401`, `h = (m+1)p`, with
  `m = 17921310237374902377966781967607865937338905871278056212439` and
  `h = 7186445405187335853564679569010754240872901254382500541188440`;
* `C` and `W` are primitive and `W` is not a rotation of `C`; all `802`
  windows of `C W` are distinct and the spectrum graph is a bouquet of two
  cycles sharing exactly the unique branching vertex; the window multiset of
  `C^m W` is `m 1_X + 1_Y`; hence the fibre is a singleton and `C` is the
  unique heavy cycle with `P(S) = {401}`;
* pair balance `M_t(C^m W) = (m+1) M_t(C)` holds at every `t < 400` for
  `m = 1, 2, 3` (and for every `m` by the junction identity);
* for the annihilating triple, `e = 0` in `C`, `d^{(1)} = 1` in `C W`, and
  the insertion identity gives `d_h = 1`, so `N_P = 401`; the exact threshold
  `560 Var_P L/C'` with `Var_P = 9 alpha^6/397 + 1/4` is `< 1`, so
  `N_P^2 = 160801 >= 560 Var_P L/C'` and `S_401 in A3_ann`;
* `h in R3`, `(D)`, `gcd(p, h-mp) = 401`, `N_7` as printed and `N_7 >= 4D`.

The claim is therefore exactly: the triple arm, not the pre-triple arm union,
certifies this truth. The old sentence "every tag-0 guard currently fails"
belongs to the branch before the triple arm and is correctly marked
superseded (x7-o1-arm-review R3 added the dated correction to m2-plan Sec.
3.3; the O1 gap-map entry records the same).

## 3. The second alternative (item 3) -- PASS

The packet asked either to certify the record truth or to prove that no
pair-balanced single-cycle truth lies in `C_506` at `L >= 400`. The note does
not attempt the second alternative; it proves it false, exhibiting `S_401`,
which is pair-balanced, single-heavy-cycle (`P(S) = {401}`), primitive and in
`C_506`. This is the correct outcome: the membership `S_401 in C_506` is
imported audited (x7-o1-arm Theorem 2.4, Lemma 2.5) and the bouquet structure
is reproduced exactly here. No proof of the second alternative is claimed,
and none can exist.

## 4. Degree-`r` arms beyond `r = 16` (item 4) -- PASS

The two home-slice ratios of x7-o1-tb Theorem 2.4(2) are
`L^{r-4}/((r-1)! 2^28 V^{3L/2})` (counting) and
`4^r L^{r-5}/((r-1)! 2^28 V^{2L})` (table). At `L = 400`: both are `< 1` at
`r = 16` (`0.0007` and `0.1836`), the table ratio at `r = 17` is
`18.35556... > 18`, and `table(r+1)/table(r) = 4L/r > 1` for every
`17 <= r <= 399`, so it increases on the recorded range. The monotonicity in
`L` is the exact comparison `((L+1)/L)^{2(r-4)} <= V^3` and
`((L+1)/L)^{2(r-5)} <= V^4`, checked at `L = 400` and valid for `L >= 400`
since `(L+1)/L` decreases. The appended sum over `r = 5..16` is `< 1`.
Obstruction 6.2 is accurate for the named method; no impossibility is
claimed.

## 5. Failed approaches (item 5) -- PASS

All three are recorded and none is used in a proof:

* period descent from divisibility alone: obstructed by x7-balance
  Proposition 2.2 (the length-14 word with all lag pair counts even and no
  shift-`7` invariance); the note's Theorem 3.1 stops at divisibility and does
  not descend;
* the full-window `C`-set statistic: x7-o1-tag0 Sec. 6 records the generic
  variance guard failure and the `Theta(pL)` per-read cost; the note's
  vertex arm is degree `L-1`, not the full window, and Obstruction 6.2 keeps
  the `r0 = L` case uncovered rather than silently using it;
* using the divisibility to separate candidates in the chain: every eligible
  `H` is `h mod p` (the chain differences are laps on the varying cycle `C`
  of length `p` in `PB1`), so `gcd(p,H) = gcd(p,h)` for all of them. This is
  correct and is why the arm uses fresh-read statistics.

## 6. The exact finite computations (item 6) -- PASS

My verifier recomputes independently and matches every number of the note:
`K = 16356417` with minimality, `K4 = 457021...742737`, `D = 4^400`,
`R0 = 22` with strict inequalities at `22` and `23`, `Rcost = 16`, the vertex
threshold boundary `N = 4164745301` with `(N-1)^2 C' < 560 Var L <= N^2 C'`,
`Var_P`, `N_7 = 2505...1200`, `h = 7186...8440`, `h^4 >= 400 4^400`,
`N_7 >= 4 4^400`, the match count `201` of the product representation, and
the `r = 17` table ratio.

## 7. Scope (item 7) -- PASS

The note states exactly `epsilon = 1/20`, keeps O1 **OPEN**, upgrades no leaf
(Conjectures 2.3 and 5.1 stay conjectures, `TB` stays open), does not claim
milestone 2, and does not contradict a merged statement: it *corrects* the
pre-triple arm-union record, which x7-o1-arm-review R3 already corrected in
m2-plan Sec. 3.3, and it re-proves x7-o1-tb's `r0 <= L` rather than
overturning it. No Lean file is touched, so no axiom, `sorry` or `admit` is
introduced; the words do not occur in the note or its verifier.

## 8. The verifier (item 8) -- PASS with caveats

Rerun: `python3 docs/research/verify_506_x10_o1_pair.py` prints
`OK: 171 checks passed` in `1.0` s with `17.2` MB peak RSS on this machine
(the note's "about 8 s" is machine-dependent and not a defect). The pinned
total is `check_eq(CHECKS + 1, 171)`; a deleted block or an added check fails
it. Every decision is an exact equality on integers, `Counter`s, `Fraction`s
or strings; there is no substring test as a decision. The checks are
non-vacuous: each block computes actual words, counts and rationals, and my
independent verifier reproduces all their numbers.

Further mutations on copies (`24` tried, statement-level included):

* caught (`20`): `K`, `R0`, `Rcost` pins; one letter of `C401` or `W401`;
  `M401`; the triple offsets; the `e`, `d` and numerator pins; the `gcd` pin;
  one digit of `N_7`; the shared-vertex count; the private numerator; the
  `L = 6` word; the vertex boundary `N`; the factor `560`; the pinned total;
* survived (`4`), all explained: `X = A^399 T A` is a rotation of `A^400 T`
  (the same circular word), `h // 400` equals `h // 401` at the checked point
  (`h = 1203`), the `t < L-1` narrowing of the `m = 1` pair-balance loop is
  repeated by the `m = 1,2,3` loop, and weakening `len(vx & vy) == 1` to
  `>= 1` is implied by the exact set equality on the next line.

As in every verifier of this chain, removals or weakenings of assertions can
survive; the semantic mutations do not.

## 9. The gap-map update (item 9) -- PASS with repair R-O1P-2

The O1 paragraph states the counts and constants accurately after R-O1P-2
(it said `170` checks; the note and the verifier say `171`), is labelled
"not independently audited", and upgrades no label: ENTRY E10 stays
`LABEL: OPEN`, `O1` stays **OPEN**. The `r0 <= L-1` sentence is narrowed to
the proved Corollary 3.3 and to R-O1P-1. This `AUDIT-STATUS` is appended to
the O1 entry.

## 10. Theorem 4.1 -- the circulation step (repair R-O1P-1)

The proof of Theorem 4.1 concludes `c_S = (h/p) 1_C` from: `c_S` and
`(h/p) 1_C` are circulations on `V(C)` with the same out-degree at every
vertex. The sentence "for an edge `e = (u,v)` with `D(e) > 0` we would have
`out_D(u) > 0`" is false: `out_D(u)` is a sum with cancelling terms. On the
complete digraph of three vertices,
`D = +1` on `1->2, 2->3, 3->1` and `-1` on the reverse edges is a nonzero
circulation with `out_D = in_D = 0` at every vertex. So `D` need not vanish,
and the spectrum graph need not be `h/p` parallel copies of `C`.

This is not merely cosmetic: the same argument at `L = 3` would claim that
every word with vertex set `V(C)` and vertex counts `h/p` is a power of `C`.
At `L = 3`, `C = AAB`, the multigraph `c = 1_{AA->AA} + 1_{AA->AB} +
2_{AB->BA} + 1_{BA->AA} + 1_{BA->AB}` has out-degree `2` on the three vertices
of `V(C)` and a singleton fibre, yet `c != 2 1_C`; the corresponding word is
not pair-balanced at `t = L-1`, which is exactly the condition the proof does
not use. An exhaustive audit scan up to `L = 5`, `p <= L+2`, `h/p <= 2` finds no
counterexample to the theorem itself (it reaches `12` primitive
singleton-fibre pair-balanced candidates with `c_S != k 1_C`, none of the
form `S = C^m W`), so the statement may well be true; but it is unproved, and a proof must use the `L >= 400` hypothesis, the `t = L-1`
pair condition, or the singleton fibre. The note is narrowed: Theorem 4.1
becomes **OPEN**, Corollary 4.2 reverts to `r0 in [3,L]` (and `[4,L]` for
triple-balanced truths), and Sec. 6 records that `r0 = L` is not covered.
The audited `r0 <= L` of x7-o1-tb Cor. 4.3 is untouched.

## Repairs applied on this branch

* **R-O1P-1 (Theorem 4.1, Corollary 4.2, Sec. 6, verdict row 6, Result and
  Epistemic class of the note).** Theorem 4.1 is narrowed from "proved here"
  to **OPEN**: the circulation step is invalid (Section 10 above). `r0 <= L`
  stands; `r0 in [4,L]`; `r0 = L` is not covered by a costed arm.
* **R-O1P-2 (O1 gap-map paragraph).** The verifier count `170` is corrected to
  `171` (the note's and the verifier's pinned total); the `r0 <= L-1` sentence
  is narrowed as in R-O1P-1.
* **R-O1P-3 (verdict table row 7).** The citation `Theorems 5.4-5.5` is
  corrected to `Theorems 5.3-5.4`: 5.3 is the work theorem and 5.5 is a
  definition (`A_{L-1}*`), not a theorem.

## Verifier

`python3 docs/research/verify_506_x10_o1_pair_audit.py` (`6239` checks,
`--wide` `7049`) checks, independently and exactly: `[A]` the constants and
exact comparisons at `L = 400` including the boundary `N = 4164745301`, the
majority binomial tail and the absorption algebra; `[B]` the explicit truth
(primitivity, pair balance at every lag, bouquet, window multiset,
annihilating triple, `R3`, `(D)`, `gcd`, `N_7`); `[C]` the template word's
divisibility/proportionality and the numerator identity on many small
instances; `[D]` the vertex degree on the explicit truth and the `L = 6`
mechanism, plus the `L = 3` multigraph showing what the note's circulation
step would need; `[E]` the product representation and the vertex threshold;
`[F]` semantic mutations. It checks no analytical proof; the `forall L`
steps are the exact monotonicity comparisons.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1P-1-R-O1P-3 (applied on this audit branch); every packet item passes after the repairs, Theorem 4.1 is narrowed to OPEN, and O1 stays **OPEN**.
