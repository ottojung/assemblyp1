# Independent audit of the O5 generalisation packet: the partition at `B = L`, the two-sided pattern automata and the 136-entry table, the extended `R` budget, and the residual class `RES` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **independent audit research note, PASS / PASS with repair per item;
one repair applied on this branch (R-O5G-1, in
[x10-o5-gen-506.md](x10-o5-gen-506.md)); no closure is claimed, no general
lower bound is proved, the universal O5 statement stays OPEN, and it is not
Lean-checked.**

Session 50, 2026-12-15, branch `research/506-s50-o5genaudit-20261215`, based
on `origin/research/506-s50-o5gen-20261215` (tip `eade71a5`) with
`origin/optimal-noisy` merged first. The audited packet is
[x10-o5-gen-506.md](x10-o5-gen-506.md) and its verifier
[verify_506_x10_o5_gen.py](verify_506_x10_o5_gen.py); I wrote none of it.
Exactly `eps = 1/20`; no other noise rate is considered. The scope is the one
of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2, primitive circular singleton own-length spectrum fibre at
`h = L`, `n` iid uniform-start reads of common length `L`, estimator given
neither `h` nor `B`), at the slice `B = L`, `L >= 400`. No Lean, no
manuscript or slide change.

Independent exact checker:
[verify_506_x10_o5_gen_audit.py](verify_506_x10_o5_gen_audit.py) (written
from the definitions for this audit; standard library and
`fractions.Fraction` only; no randomness; no floating point in any decision;
468 recorded checks). It shares no code with the packet's verifier: the
J-active automaton is encoded by a different state (the *threshold* right-run
needed by the pending `c*`, not its left run), the table is recomputed from
scratch, and every profile is recomputed directly from
`r_d = sum_j K(W_j^(d), W_j)`.

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a named audited note at its scope), **open**, **repaired**.

## 0. Verdicts

| Item | Claim audited | Verdict |
|---|---|---|
| 1 | the four pieces plus `RES` partition `T = {S of length L >= 400, S in SING \ H^(16), R(S) > 1/4}`, no truth falls through, each piece's definition exact | **PASS with repairs** (R-O5G-1: the four named pieces are exact; `RES` is conservative with respect to the more general split lemmas) |
| 2 | the two-sided automata and all 136 thresholds `M(alpha,beta)`, reversal symmetry, and each piece's theorem (gate `P <= 1/3`, or the `R <= 3/8` margin), including the Hoeffding/union arithmetic | **PASS** (no repair) |
| 3 | `RES` nonempty at every `L = 16k >= 400` by the periodic-defect family, the explicit `L = 400` word, and the Monte Carlo block labelled evidence only | **PASS** (no repair) |
| 4 | scope: O5 OPEN, nothing upgraded, nothing claimed off the slice | **PASS** (no repair) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O5G-1, applied on this review branch); every packet item passes after the repair, and the universal O5 statement stays **OPEN**.>>

## 1. The partition (item 1)

**The class and the pieces.** `T` is the packet's Section 0 class
(`|S| = L >= 400`, `S in SING \ H^(16)`, `R(S) > 1/4`), which is the O5
target at the slice. The four proved pieces are `{R <= 3/8}`, `ARC`,
`SPLITF`, `SPLITCLEAN`, and `RES` is Definition 6.1.

**Each piece is exactly the negation of the corresponding theorem.**

* `ARC`: Corollary 2.3 applies when there is `a != c*` with
  `J(alpha_a,beta_a)` nonempty and some `a`-run of length
  `>= M(alpha_a,beta_a)`. Since `J(alpha,beta) = [15-beta, alpha]`,
  nonemptiness is exactly `alpha + beta >= 15`; Definition 6.1 condition 1
  is the literal negation (`every a-run < M` for every such `a`).
* `SPLITF`: Corollary 3.3(i) applies when `W_15 = a1^15 c*`,
  `W_0 = c* a2^15`, and the adjacent runs satisfy `ell + r < L`,
  `F(ell) F(r) <= 1/3` (the `ell, r >= 15` are automatic from the two window
  identities). Condition 2 is the literal negation.
* `SPLITCLEAN`: Corollary 3.3(ii) with a clean neighbourhood
  (`alpha_a = beta_a = 15`), `ell + r < L`, `Fclean(ell) Fclean(r) <= 1/3`;
  condition 3 is the literal negation.
* `{R <= 3/8}`: Theorem 4.1.

I checked on the six displayed words and on the residual words that the
conditions are evaluated as stated (verifier `[D]`, `[E]`), including the
`maxrun` (cyclic) reading of "every `a`-run".

**No truth falls through.** Since `RES` is defined as the complement of the
first four inside `T` (`T \ {R <= 3/8}` is `R > 3/8`), the cover of Theorem
6.2 is immediate once the three conditions are the negations above. This is
a tautology of the definition, and the packet states it as such.

**The one inexactness (repair R-O5G-1).** Conditions 2-3 use the *adjacent*
runs at `p`, i.e. the sufficient forms of Corollary 3.3. Lemmas 3.1-3.2 are
more general: `I1, I2` may be any disjoint truth-`a1`/`a2` intervals, and `F`
is nonincreasing, so a longer run elsewhere can give a smaller product. An
exact example (verifier `[E]`):

```
S = A^15 C G^15 A^250 G^250 T^269,  L = 800,  c* = C at p = 15,
R = 3.9341146961065725... > 3/8,   S primitive, S in SING \ H^(16).
```

Its adjacent runs are `15/15`, so `F(15) F(15) > 1/3` and condition 2 holds;
conditions 1 and 3 hold as well, so it satisfies Definition 6.1. But the two
disjoint `250`-arcs are truth-`A` and truth-`G` intervals with
`F(250)^2 = 0.182278... <= 1/3`, so Lemma 3.1 gives `P <= 1/3`: the truth is
covered by the split argument while `RES` contains it. Hence `RES` is not
the maximal uncovered set, only the complement of the named pieces. This
does not affect the cover, the positive theorems, or the `RES`
nonemptiness; R-O5G-1 records it in Definition 6.1. (The `ell + r >= L`
case needs no repair: there the two adjacent runs are one cyclic run, so
`a1 = a2` and `maxrun >= L-1 >= 399 >= M(15,15) = 169`, i.e. the truth is in
`ARC` anyway.)

## 2. The automata, the table and the theorems (item 2)

### 2.1 The J-active automaton

Lemma 2.1 (J-active `q` are hit origins, distinct `q` give distinct
origins, a located read has at most one) is correct: a window observed
`a^j c* a^(15-j)` is a hit with origin the `c*` position `q`, and located
means one origin among all hits, so `P <= P[#J-active <= 1]`.

Lemma 2.2's DP state `(run, pendL, found)` is sufficient and the caps are
exact (`run` at `15` because every `j` and `15-j` is at most `15`; `found` at
`2` because only `{found <= 1}` is asked). I re-derived `F_J` with a
different encoding (the threshold `need = min_{j in J, j <= run}(15-j)`, or
impossible, attached to the pending `c*`) and obtained the same values:
brute-force enumeration at `K = 2,3,4` (all nonempty `J`, `m <= 8`) and at
`K = 16` (`m <= 9`), the exact (uncapped) left-run DP for `m <= 120`, and the
anchor packet's tail automaton for `J = {15}` all agree (verifier `[A]`).
The monotonicities (`m` by coupling, `J` by inclusion) are correct. `J = {0}`
is the reversal of `J = {15}` and has the same values, which is also the
`alpha <-> beta` symmetry of the table.

### 2.2 The 136-entry table

I recomputed `M(alpha,beta)` (least `m` with `F_{J(alpha,beta)}(m) <= 1/3`)
from scratch for all 136 pairs with `alpha + beta >= 15`, checking
`F(M) <= 1/3 < F(M-1)` at every entry:

* reversal symmetry `M(alpha,beta) = M(beta,alpha)`: **holds**;
* monotonicity in each argument: **holds**;
* the displayed row `alpha = 15`:
  `292, 278, 265, 254, 244, 234, 226, 218, 211, 204, 197, 191, 185, 179,
  174, 169`: **reproduced**;
* `M(15,15) = 169` (clean), `M(15,0) = M(0,15) = 292` (tail), `M(10,15) =
  197`: **reproduced**;
* singletons `J = {j}` (`= M(j,15-j)`): endpoints `292`, worst `303` at
  `j = 7, 8`: **reproduced**.

The packet's final table in `verify_506_x10_o5_gen.py` (read with `ast`, not
executed) equals my table in **all 136 entries**. I cannot see the earlier
version with the 15 corrected entries, so I can only attest the final table;
it is correct entry by entry.

### 2.3 The piece theorems

* `ARC`: Corollary 2.3 is valid (`W_j = a^j c* a^(15-j)` for `j in J` by
  `j <= alpha_a`, `15-j <= beta_a`; a length-`M` sub-interval of the run;
  Lemma 2.2 monotonicity), and it covers `TAIL(292)`: for `TAIL(292)`,
  `alpha_A = 15`, and `M(15,beta) <= M(15,0) = 292` for every `beta >= 0`
  (monotonicity), so ARC holds (Section 5 of the packet: `A^170`-type
  examples where `TAIL(292)` does not apply are also verified).
* `SPLITF`/`SPLITCLEAN`: independence holds in `Z`-coordinates: the arcs
  are disjoint position sets and `Z` is a product law ((I-Z), audited). A
  located read has at most one occurrence in each arc, so
  `P <= F(ell) F(r)` resp. `Fclean(ell) Fclean(r)`. The split thresholds
  `F(195)^2 > 1/3 >= F(196)^2` and `Fclean(110)^2 > 1/3 >=
  Fclean(111)^2` reproduce exactly.
* `{R <= 3/8}`: with `m0 = 2p_loc - 1 - R - 1/10`, the FKG-free bounds
  `E[G] >= E[C] - n/20`, `E[V] <= E[M] + n/20`, `E[C] >= n(p_loc - R)`,
  `E[M] <= n(1-p_loc)` give `E[G_r - V_r] >= n m0`. These four inequalities
  do not condition on the chain-passing event ((I-E12) Lemmas 3.3-3.4; the
  located-at-`i0` decomposition `C`/`M`, `M <= 1[no clean hit]` and the
  vote-corruption bounds are unconditional), so Hoeffding applies without a
  conditioning gap. The arithmetic is exact: `p_loc = (19/20)^16 (7/4) =
  2019089894973348173767/2621440000000000000000 > 77/100` (also from the
  geometric closed form `(57/60)(1 - sum_{a+b<=16} ...)`), hence
  `m0 > 13/200` at `R = 3/8`; `ln 2 < 7/10` by the exact atanh series
  `ln 2 = 2 sum x^{2i+1}/(2i+1)`, `x = 1/3`, with the geometric tail; the
  base case `4000 m0^2 - ln 400 - 6 ln 2 > 0` (with `ln 400 < 10 ln 2`) and
  both steps (`10 m0^2 > 1/400`, `800 m0^2 > ln 2`) hold. The union over the
  `L` counters is `2^{-(u+3)}` and the total
  `2^{-(u+1)} + 2^{-(u+3)} + 2^{-(u+3)} = 3 x 2^{-(u+2)} <= 2^-u`.
  The base-case display uses `17 ln 2` where `16 ln 2` already suffices; the
  inequality as displayed is still true (I did not change it).

## 3. `RES` nonemptiness and the Monte Carlo block (item 3)

### 3.1 The periodic-defect family

`S_k = (A^15 C)^k` with the `A` at position `7` set to `G`, `L = 16k >= 400`.
I re-derived every claim:

* **Membership.** `G` occurs once, `C` `k` times, `A` `15k-1` times: the only
  singleton is `G`, so `c* = G` at `p = 7` and `S in SING`. A period fixes
  the unique `G`, hence is `0 mod L`: primitive.
* **`H^(16)` fails.** The windows at `16` and `32` are both `A^15 C` (the
  pure periodic region, `L >= 400`).
* **No clean anchor window.** Every `W_j` contains both the `G` at offset `j`
  and one `C` at an offset `q_c(j) != j`; it is never `a^j c* a^(15-j)`.
  Verified at `L = 400`.
* **`R` bound.** For `d = 16t`, `1 <= t <= k-1`, every window
  `W_j^(d)` avoids position `7` (it would need `j + 16t <= 15`), has the `C`
  at the same offset as `W_j`, and `A` where `W_j` has `G`: Hamming distance
  exactly `1`, so `r_{16t} = 16 lambda`. At `L = 400` I verified
  `r_{16t} = 16 lambda` exactly for all `t = 1..24` and
  `R = 3.0320... >= 384 lambda = 2.9650... > 3/8`.
* **Definition 6.1 conditions 1-3** hold at `L = 400` (adjacent `A` runs
  `7/7`, so `alpha + beta = 14 < 15` for `A`; `0/0` for `C` and `T`;
  `W_15 = A^7 C A^7 G` and `W_0 = G A^7 C A^7` are not endpoint patterns;
  no letter has `alpha = beta = 15`).

The uniform statements (all `k >= 25`) are the same arguments with `k` as a
parameter, and I re-derived them; the `L = 400` instance is what the
verifier checks.

### 3.2 The explicit `L = 400` word

`A^80 C G^80 T^239`: `c* = C` at `p = 80`, primitive (unique `C`),
`SING`, not `H^(16)` (`A^16` repeats), `R = 1.0261349210859776... > 3/8`
(two exact routes agree). Definition 6.1: `A` fails ARC (`alpha = 15`,
`beta = 0`, `M = 292 > 80`), `G` fails (`M = 292 > 80`), and `C` and `T`
have `alpha + beta = 0`; the only `SPLITF` pair is `(A,G,80,80)` with
`F(80)^2 = 0.870... > 1/3`; no letter has `alpha = beta = 15`. So it is in
`RES` (verified).

### 3.3 The Monte Carlo block

Block `[G]` of the packet's verifier simulates the literal read law on
`S_25` (`N = 8000`, seed `12345`) and prints located fraction `0.6029`; the
note calls it "evidence only", says "This is not a proof about `P(S_25)`,
and no claim depends on it", and no proof line cites `[G]` (checked). It is
consistent with the note's conclusion that the gate hypothesis plausibly
fails on `RES`, which stays a conjecture. Nothing depends on it, so I did
not re-run the simulation as part of any decision (the packet's verifier
[G]-block runs deterministically and reproduces the same value).

## 4. Scope (item 4)

* The gap-map O5 entry and `ENTRY E23` stay `LABEL: OPEN`; the packet's O5
  paragraph and the note's Status, Section 0, Section 5 and Ledger all say
  `OPEN`, "no closure", "no general lower bound", "no milestone completion".
  Nothing is upgraded.
* Nothing is claimed off the slice: every slice statement is `B = L`,
  `L >= 400`, and the note explicitly says `B > L` is untouched. The
  estimator and read model are the #506 ones (uniform start, `n` iid reads,
  no `h`, no `B`).
* The plan correction under Section 3.1 is intact: the displayed `r_d`
  condition is a sufficient route, not an equivalent form, and it is refuted
  on the class; the packet does not revive it.
* The packet proves no lower bound and no impossibility; the `RES` part is
  open, exactly as the note says.

## 5. Repair applied on this branch

| Repair | Where | Change |
|---|---|---|
| R-O5G-1 | [x10-o5-gen-506.md](x10-o5-gen-506.md) after Definition 6.1 | Added the sentence that conditions 2-3 are the adjacent-run sufficient forms of Corollary 3.3, that Lemmas 3.1-3.2 allow any disjoint intervals, so `RES` is conservative (with the exact `L = 800` example above), and that the cover is unaffected. |

No mathematical claim of the packet changes; the repair makes the "exact
residual" wording match what is proved.

## 6. The independent verifier

`python3 docs/research/verify_506_x10_o5_gen_audit.py` (468 exact checks,
`0` failed):

* `[A]` the J-active automaton by the threshold encoding, brute-force
  cross-checks (`K = 2,3,4` all `J`, `K = 16` several `J`), capped vs
  uncapped, the third tail implementation, `F(291) > 1/3 >= F(292)`,
  `Fclean(168) > 1/3 >= Fclean(169)`, the split thresholds, the 136-entry
  table with minimality, reversal symmetry, monotonicity, the displayed row,
  the singleton values, and the packet's table compared entry by entry;
* `[B]` the split products `F(199)F(200)`, `F(80)^2`, `Fclean(130)^2`,
  `F(180)F(220)`;
* `[C]` the `R <= 3/8` arithmetic: `p_loc` in two closed forms,
  `p_loc > 77/100`, margin `> 13/200`, `ln 2 < 7/10` by the atanh series,
  base case and both steps;
* `[D]` exact profiles of the six displayed `L = 400` words (`R` by two
  routes, primitivity, `H^(16)` failure, runs, clean windows, adjacent runs,
  ARC/SPLIT evaluations) and `169 lambda, 384 lambda > 3/8`;
* `[E]` the periodic family (exact `r_{16t} = 16 lambda`, `R >= 384 lambda`,
  Definition 6.1), the explicit residual word, and the conservative-`RES`
  example;
* `[F]` note-text and scope checks (Monte Carlo labelled evidence only, no
  proof line cites `[G]`, O5 OPEN, the plan correction present).

The packet's own verifier also runs green on this branch
(`405 checks, 0 failed`, including its seeded `[G]` block).

## Ledger

- **Question.** Is the O5 generalisation packet at exactly `eps = 1/20`,
  slice `B = L`, `L >= 400`, correct: does the partition of
  `T = {S in SING \ H^(16) : R(S) > 1/4}` into four proved pieces and the
  residual `RES` cover every truth with exact definitions, are all 136
  thresholds `M(alpha,beta)` right (with reversal symmetry), is each piece's
  theorem valid (gate or `R <= 3/8` margin with its Hoeffding/union
  arithmetic), is `RES` nonempty at every `L = 16k >= 400` (periodic-defect
  family and one explicit word), is the Monte Carlo block evidence only, and
  is the scope statement right (O5 OPEN, nothing upgraded)?
- **Result.** Yes with one repair. All 136 table entries reproduce (minimal,
  reversal-symmetric, monotone; the packet's final table agrees), as do the
  displayed row, the singleton worst case, the split thresholds and
  products. The J-active automaton is re-derived by a different state
  encoding and cross-checked by brute force. The `R <= 3/8` margin and union
  arithmetic are exact and the Hoeffding step has no conditioning gap. The
  periodic family's `r_{16t} = 16 lambda`, `R >= 384 lambda > 3/8`, absence
  of a clean window and Definition 6.1 conditions are verified at `L = 400`
  (the uniform argument is re-derived), and `A^80 C G^80 T^239` is in `RES`.
  The Monte Carlo block is labelled evidence only and unused. The one
  finding is that `RES` is conservative with respect to the more general
  split lemmas (an exact `L = 800` truth satisfies Definition 6.1 yet has
  `P <= F(250)^2 <= 1/3`); R-O5G-1 records it. The cover, the positive
  theorems and `RES` nonemptiness are unaffected.
- **Epistemic class.** Independent audit research note with exact finite
  verification: per-item PASS / PASS with repair, no closure, no general
  lower bound, no refutation of the universal statement.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the imports of the packet's Section 1
  at their audited scopes.
- **Evidence.** Sections 1-6; `verify_506_x10_o5_gen_audit.py` (468 exact
  checks); the packet's own verifier re-run (`405 checks, 0 failed`).
- **Failed approaches.** None specific to this audit; the packet's own
  failed approaches (interior single-pattern automata, unequal short split
  arcs, extending `R` past the margin) are correctly labelled in its ledger.
- **Recommended next packet.** The majority route on `RES` (a `B_r` bound
  for the periodic-defect family, e.g. by an exact cycle automaton
  exploiting its period-16 truth), and an exact located-probability
  computation for that family to decide the gate hypothesis there.
- **Branch and commit.** `research/506-s50-o5genaudit-20261215`, based on
  `origin/research/506-s50-o5gen-20261215` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`; pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**.
