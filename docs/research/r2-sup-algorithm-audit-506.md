# Independent audit of the `(SUP)` refutation note (#506 milestone 2, `X8'`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-12, branch
`research/506-s50-supaudit-20261212`, based on `origin/optimal-noisy` at
`d3a473a`. I wrote neither the audited note nor its verifier. Audited
objects: `docs/research/r2-sup-algorithm-506.md` and
`docs/research/verify_506_r2_sup_algorithm.py` on
`origin/research/506-s50-supalg-20261212` (`fadaf8c` note+verifier,
`db072ff` verifier). Exactly `epsilon = 1/20` symmetric substitution
throughout; no other noise rate is considered. No Lean, no manuscript
change, no milestone completion. **`X8'`, `(PSOUND)`, `(SUP')` and
milestone 2 remain open.**

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Is the refuted clause what `(SUP)` says? Is the refutation the trivial exponential-`h` fact, stated plainly? Does the family lie in `R2_open cap C_506` with every condition checked? | **PASS with repairs.** The clause is `(SUP)`'s under the only non-vacuous reading (one uniform polynomial, abstention not counted as success); the cardinality step is trivial and said to be, and the content (an exponential-support truth in `C_506 cap R2_open`) is proved. Repairs: pin the abstention convention, and say that the family is existential (no fixed word at `L = 4020`). The packet's citation of Sec. 5.4 is wrong: `(SUP)` is stated in Sec. 3.5 of [r2-open-wspec-506.md](r2-open-wspec-506.md) (the audited note cites 3.5 correctly). |
| 2 | Lemma 3.3 (collision via segments/forest) and Lemma 3.2: exact proofs, constants, fixed word | **PASS with repair** for the wording "explicit family": the proofs and constants re-derive (largest segment `ceil((L-1)/3) = 10m`, per-pair `4^{-10m}`, union bound `2^{-18m-1} < 1`), but the construction is the probabilistic method: existence, not an exhibited word. The note says "no closed-form word is claimed"; the verdict table's "explicit family" should say "existence family". |
| 3 | Close-window statistics and channel arithmetic at `epsilon = 1/20` | **PASS.** `29/300`, `871/900`, `196/225`, `1/30` and the merged-cluster marginal `(29/60,29/60,1/60,1/60)` are all exact and correct; the separation conclusions are labelled heuristics, not theorems. |
| 4 | Is `(SUP')` well posed and enough for the composition? Status changes? | **PASS with repairs.** It is enough for the composition, and the deferred superset rounding re-check is a two-line argument that can be done now (below). As written `(SUP')` is a schema: the radius `r` is unspecified and the total-output `O(nL)` clause is conditional. The exponent computation shows `r <= 3` is the threshold at the promise scale. Status changes are needed in the wspec note (not in the audits as dated records, and not in [composition3-promise-506.md](composition3-promise-506.md), which does not state `(SUP)`). |
| 5 | Every status label and import; finite checks evidence only; reproduce the shipped verifier | **PASS with repairs.** All imports re-check at their audited scopes (one parenthetical conflates `Bcap_G >= B` with `Bcap_G = O(B)`); finite checks are labelled evidence; the shipped verifier reproduces exactly `OK: 66672 exact checks passed (r2-sup-algorithm-506)`. |

Headline: **I could not break the mathematics.** The refutation is correct
under the standard reading of `(SUP)`, the collision lemma survives an
independent exact check (Z4 union-find, exhaustive enumeration, explicit
words), and the channel arithmetic is exact. The findings are about
precision of statement: abstention semantics, "explicit" versus
existential, and the `(SUP')` schema.

## 1. Method

I read the accepted context on `origin/optimal-noisy` at `d3a473a`:
[r2-open-wspec-506.md](r2-open-wspec-506.md) with
[r2-open-wspec-audit-506.md](r2-open-wspec-audit-506.md) and
[r2-open-wspec-reaudit-506.md](r2-open-wspec-reaudit-506.md),
[r2-open-wlist-506.md](r2-open-wlist-506.md),
[r2-open-wstar-506.md](r2-open-wstar-506.md),
[r2-low-distance-next-506.md](r2-low-distance-next-506.md),
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md),
[r2-length-composite-506.md](r2-length-composite-506.md) and
[composition3-promise-506.md](composition3-promise-506.md). I then read the
audited note and verifier from the supalg worktree and re-derived every
analytic claim from the definitions. I wrote the independent verifier
[verify_506_r2_sup_algorithm_audit.py](verify_506_r2_sup_algorithm_audit.py)
(standard library only, no import of any shipped verifier, exact
`int`/`Fraction` throughout, 2779 checks): it recomputes the channel
constants, the family arithmetic, the collision probabilities by a Z4
union-find with potentials, an exhaustive `4^9` enumeration, explicit good
words, tiny brute-force spectrum fibres, and the `(SUP')` rounding and
output exponents. I ran the shipped verifier separately. No verdict rests
on agreement between agents.

## 2. Item 1: the refuted clause, and the family

### 2.1 What `(SUP)` says, and where

[r2-open-wspec-506.md](r2-open-wspec-506.md) states `(SUP)` in **Sec. 3.5**
(support recovery), not in Sec. 5.4: Sec. 5.4 is the explicit-witness section
and mentions `(SUP)` only as "the missing `(SUP)`". The audited note cites
Sec. 3.5, which is correct; the packet's "Sec. 5.4" is a mis-citation. The
note's display matches the wspec display verbatim, with the two readings it
makes explicit: `Bcap = Bcap_G(n,L,u)` (as in wspec Sec. 3.3) and
`N* = N*(B,L,2^-u)`.

### 2.2 The `poly(L)` reading and the abstention convention

`poly(L)` is read as one polynomial `P`, fixed by the procedure before `L`
and the truth, with `|Ahat| <= P(L)` on the success event. That is the
standard reading, and it is the only non-vacuous one: if the polynomial could
depend on `h`, `B`, `n` or `u`, the clause would bound nothing. The note says
this and offers `(SUP')` for the rewritten form. Correct.

One repair. `(SUP)` says "(or abstains), with probability `>= 1 - 2^-u`". If
abstention were counted as success, a procedure that always abstains would
satisfy `(SUP)` vacuously and there would be nothing to refute. The note's
Proposition 3.1 parenthetically assumes abstention is failure, which is the
intended reading (otherwise wspec would not call `(SUP)` the missing step),
but it should be stated in Sec. 1.1, not only in the proof. With that stated,
Theorem 3.4 is a genuine refutation of the literal statement.

### 2.3 The cardinality step, and whether it is trivial

Proposition 3.1 is immediate: `A subseteq Ahat` gives
`|Ahat| >= |A_S| > P(L)`, so the success event is empty and the probability
is `0 < 1 - 2^-u`. The note says plainly that the obstruction is pure
cardinality, independent of reads, weights and runtime, and that it does not
touch identifiability. That is accurate.

It is *not* just the fact that `h` may be exponential in `L`: `R2` allows
`h < K(L) = ceil(L sqrt(V^L))`, so size alone does not produce a truth in
`C_506 cap R2_open`. `C_506` is a strong singleton-fibre condition, and
`R2_open` excludes the separated classes; the mathematical content is
placing an exponential-support truth in their intersection. The note states
exactly this and then proves it.

### 2.4 Membership in `C_506 cap R2_open`

At `m = 134`, `L = 4020`, `h = 2^134`, `p = 2L`, my verifier checks with
exact integers:

* `h > 4L` (needed for `p + L = 3L < h`), `5h >= 6L`, and
  `h * 3136^{15m} < L * 3307^{15m}`, i.e. `h < L V^{L/2} <= K(L)` with
  `V = 3307/3136`; the same for all `134 <= m <= 260` (the text's argument,
  `V^{15} > 2`, covers all `m >= 1`);
* `2 < 13L/50 - 1` and `2 < 2L/5 - 1`, so a truth with `dmin <= 2` is outside
  the tier-C part of `H_gamma3` and outside `W_band`; with `h in R2` this is
  `R2_open`. (The tiers in the note match
  [r2-low-distance-next-506.md](r2-low-distance-next-506.md) Sec. 3.5
  exactly, and `W_band`'s `dmin >= 2L/5 - 1` is `WinSep(2/5 - 1/L)` of
  [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
  Definition 1.1/1.2.)

Primitivity, `|A| = h` and the singleton fibre are not finite facts at
`m = 134`; they are the proved de Bruijn argument: all `(L-1)`-mers distinct
implies every vertex of the spectrum graph occurs once, indegree = outdegree
= 1, the graph is connected because `S` traverses it, hence one cycle, and
every length-`h` word with the same spectrum is an Eulerian circuit, i.e. a
rotation. A period would repeat an `(L-1)`-mer. I re-derived this; it is
correct, with the usual convention that the fibre is up to rotation (the
note's verifier checks exactly `h` rotations in its analogue, so the
convention is the intended one).

## 3. Item 2: Lemmas 3.3 and 3.2

### 3.1 Lemma 3.3

I re-derived the segment argument. Each of the two arcs `{s+j}` and `{t+j}`,
`j = 0..L-2`, has `L-1` positions; it meets the block `I` (length `L`) in one
arc, so its in/out status changes at most once (entering and exiting would
need all `L` positions of `I`; exiting and re-entering needs `h - L > L - 1`
outside positions; wrapping arcs miss `I` since `h > 4L`). Hence at most
three segments and a largest one of length `ell >= ceil((L-1)/3) = 10m` for
`L = 30m`.

* `delta != 0`: the equations are edges `v ~ v + Delta` on `ell` vertices,
  a forest in each residue class mod `|Delta|` (parallel edges would need
  `|Delta| = h/2 <= ell`, impossible since `ell <= L-1 < h/2`). A forest of
  `ell` Z4-equations has exactly `4^{-ell}` solution density, so the
  probability is at most `4^{-10m}`.
* `delta = 0`: on a mixed segment the two positions are `x` and `x + p`; a
  mode change compatible with `delta = 0` forces `x = 0` at a left end or
  `x = L-1` at a right end, and a full-range segment contains one of them.
  There `c = 1` on the `I`-side and `0` on the other, so the equation reads
  `X_x + 1 = X_x`, impossible; probability `0`.

The union bound over `< h^2/2 = 2^{2m-1}` unordered pairs is
`2^{2m-1} 2^{-20m} = 2^{-18m-1} < 1`. Constants correct.

My verifier computes the exact per-pair probability independently by a Z4
union-find with potentials (the solution set of a consistent system is
`4^{components}` over Z4), for `(h,L) = (13,3), (17,4), (21,5), (25,6),
(33,8)` (all `h > 4L`): every pair is at most `4^{-ell}`, and the `L`
copy-aligned pairs are exactly `0`. An exhaustive `4^9` enumeration at
`(h,L,p) = (9,2,4)` agrees (frequencies at most `1/4`, copy-aligned pairs
`0`, planted pair at distance `2` for every base word). I found no
counterexample.

### 3.2 Lemma 3.2 and the fixed word

The construction `Y = X` outside `I`, `Y_x = X_{x-p}` inside `I` except the
two ends `Y_p = X_0 + 1`, `Y_{p+L-1} = X_{L-1} + 1` is correct: the window at
`0` is untouched, and the window at `p` differs from it exactly at positions
`0` and `L-1`, so `dmin <= 2` for every `X`. The proof then shows a positive
probability that all `(L-1)`-mers are distinct.

What is *not* exhibited is a fixed word `S` at any real parameter. The lemma
is an existence statement via the probabilistic method, and the note says so
("explicit once found, no closed-form word is claimed"). For a refutation
this is logically sufficient, but "explicit family" in the verdict table
overstates it. My verifier does exhibit concrete Z4 words for the same
mechanism at `(h,L) = (13,3)` and `(17,4)` (both `h > 4L`), with all
`(L-1)`-mers and windows distinct, planted distance `2`, `dmin <= 2`,
primitive, and a one-cycle de Bruijn graph; these are finite evidence, not
the theorem.

## 4. Item 3: close-window statistics

Recomputed exactly from `K(a,a) = 19/20`, `K(a,b) = 1/60`:

* same underlying window: `1 - ((19/20)^2 + 3(1/60)^2) = 29/300`;
* differing coordinate: `1 - (2(19/20)(1/60) + 2(1/60)^2) = 871/900`;
* hence mean pair distance `(L-d)(29/300) + d(871/900) = 29L/300 + 196d/225`,
  with per-coordinate separation `196/225`;
* distance-one hard assignment: `1/60 + (1/2)(2/60) = 1/30`; a fixed
  tie-break gives `1/60` and `1/20` for the two windows;
* merged-cluster marginal at the differing coordinate:
  `(29/60, 29/60, 1/60, 1/60)`.

All correct. The claims that single-pair distances cannot separate
`d << sqrt(L)`, that majority consensus loses one variant, and that hard
assignment is biased at relative order `1/30` against a `1/(8Bcap)` target
are heuristics; the note labels them as such ("not the refutation", "in
principle"). The `Theta(L^2)` variance identity and the two-block value
`(L^2+2)/12` are imported correctly from
[r2-open-wstar-506.md](r2-open-wstar-506.md) Lemma 3.1 and
[r2-open-wlist-506.md](r2-open-wlist-506.md) Sec. 3.2.

## 5. Item 4: `(SUP')`, the composition, and status changes

### 5.1 Well posedness

`(SUP')` replaces `poly(L)` by `|Ahat| <= Bcap_G (3L+1)^r` and keeps the
weight accuracy. As written it is a **schema**, not a statement: `r` is
unspecified ("a fixed radius exponent if clusters are expanded"), and the
total output `O(nL)` is delegated to "a future construction ... on
undersampled inputs". Two exact consequences:

* At the promise scale `n >= C_0 N* >= C c_B B^4 u/L` and `B >= h >= L`,
  `Bcap_G <= max{L, (nL/(Gamma u))^{1/4}}`, so (with `B = L` for the worst
  case `nL = C c_B L^4 u`)
  `|Ahat|/(nL) = O(L^{r-3})`.
  Hence `r <= 3` is the threshold: for `r <= 3` the size bound is `O(nL)`,
  for `r >= 4` it grows like `L^{r-3}` and the `O(nL)` output must be
  imposed separately. My verifier checks the exponent comparison. Fix
  `r <= 3` (or add `|Ahat| = O(nL)` as its own clause).
* `Bcap_G >= B >= h` requires `Gamma <= C c_B u` (from
  `Gamma B^4 u <= nL` and `nL >= C c_B B^4 u^2`), not `u = Theta(t)`; the
  latter is what makes `Bcap_G = O(B)`. The note's parenthetical conflates
  the two. Repair: "`Bcap_G >= B` once `C_0 c_B u >= Gamma`; `Bcap_G = O(B)`
  when `u = Theta(t)` and `n = O(B^4 t/L)`".

### 5.2 Is it enough for the composition?

Yes, modulo one immediate re-check that the note defers. Suppose `(SUP')`
holds with `Bcap = Bcap_G >= h`, and write `thetahat_w = m_w/h + e_w`,
`|e_w| <= 1/(8hBcap)` for `w in Ahat`.

* For a spurious `w in Ahat \ A`, `m_w = 0` and
  `|thetahat_w h| <= 1/(8Bcap) < 1/2`, so `round(thetahat_w h) = 0`.
* The minimal-multiple test of wspec Lemma 3.3 with `c_w = n thetahat_w`
  and `Ahat` in place of `A` has the same minimum `h`: spurious entries
  satisfy `dist(c_w h'/n, Z) <= 1/(8Bcap) < 1/(2Bcap)`, so they never
  reject; the true entry that rejects `h' < h` satisfies
  `dist >= 1/h - 1/(8Bcap) >= 1/(2Bcap)` because `Bcap >= h`.
* At `h' = h`, every entry is within `1/(8Bcap) < 1/(2Bcap)`, so `h` is
  accepted; the rounded vector is `m` on `A` and `0` on the rest.

Then [r2-open-wlist-506.md](r2-open-wlist-506.md) Lemma 5.1 reconstructs the
rotation class from the exact spectrum. My verifier checks the two
inequalities. So `(SUP')` plus this re-check gives the completeness half of
`X8'` on `R2_open` (with the audited `W_band`/`H_gamma3` branches), and
`(PSOUND)` is still untouched.

### 5.3 Status changes

* [r2-open-wspec-506.md](r2-open-wspec-506.md): **yes.** Verdict table item 1
  says `NOT CONSTRUCTED (OPEN)`; Sec. 3.5's closing says `(SUP)` "is not
  proved, and it is not refuted here"; Sec. 6 and the ledger condition on
  `(SUP)`. After this refutation the honest status is "`(SUP)` as stated is
  false (`poly(L)` size clause); `(SUP')` is not constructed (open)". The
  exact edits: verdict item 1, the last paragraph of Sec. 3.5, the first
  sentence of Sec. 6 ("if `(SUP')` and `(PSOUND)` were proved"), and the
  ledger.
* [r2-open-wspec-audit-506.md](r2-open-wspec-audit-506.md) and
  [r2-open-wspec-reaudit-506.md](r2-open-wspec-reaudit-506.md): they are
  dated records of an earlier commit; do not rewrite them, but they say
  "`(SUP)` remains open" and need a forward pointer/erratum line.
* [composition3-promise-506.md](composition3-promise-506.md): **no change.**
  It does not state `(SUP)`; its `X8'` residual verdict is already OPEN, and
  the refutation changes no promise or constant there.
* [r2-open-wlist-506.md](r2-open-wlist-506.md) and
  [r2-open-wstar-506.md](r2-open-wstar-506.md): **no change.** They do not
  state `(SUP)`; wlist Sec. 5.1's "the remaining problem is to obtain `M_S`"
  is exactly what `(SUP')` restates.

## 6. Item 5: status labels, imports, finite checks, shipped verifier

**Status labels.** The note is a research note, `(SUP')` is "proposed ... not
a theorem", and `(SUP')`, `(PSOUND)`, `X8'` and milestone 2 are called open.
`FALSE as stated` is attached to `(SUP)` with a proof, and `DONE` to Goal C
(the refutation). No open item is called proved. The finite computations are
labelled "evidence only" in Secs. 0, 3.3, 6 and 7. **PASS.**

**Imports.** Each has a source and a status, and I re-checked the scope:
definitions `C_506`, `R2`, `K`, `V`, `q_S`, `N*` (wspec 1.1); `W_band` and
`H_gamma3` (the tiers match exactly); the `B*`/`B_gamma3` branches (audited,
output size `h`); wspec Lemma 3.3 and wlist Lemma 5.1; `Bcap_G`, `c_B =
1/52500` and `X5(2)`; the variance identity and `(L^2+2)/12`; the
`Clust_gamma` stopping point. The only imprecision is the `Bcap_G >= B`
parenthetical in Sec. 1.2 (repair in Sec. 5.1). **PASS with repair.**

**Shipped verifier.** Ran separately from the supalg worktree:
`OK: 66672 exact checks passed (r2-sup-algorithm-506)`, reproduced exactly.
Its analogue Block D uses `h = 16`, `L = 5`, so `h < 4L`; that is outside the
note's stated sufficient condition but satisfies the three conditions the
proof actually uses (`L-1 < L`, `h-L > L-1`, `2(L-1) < h`), so no repair is
needed.

## 7. What this audit establishes

**Proved/re-derived here.** The per-pair collision bound and its constants
(Sec. 3.1), the membership arithmetic at `m = 134` and the de Bruijn
singleton argument (Sec. 2.4), the channel constants (Sec. 4), and the
superset rounding re-check for `(SUP')` (Sec. 5.2).

**Finite computations (evidence only).** My verifier's 2779 checks:
per-pair Z4 probabilities by union-find, the exhaustive `4^9` analogue,
explicit good words at `(13,3)` and `(17,4)`, tiny brute-force fibres, the
rounding and output-exponent inequalities. The shipped verifier's 66672
checks.

**Not established.** `(SUP')`, `(PSOUND)`, `X8'`, milestone 2; no lower
bound and no impossibility for `(SUP')` is claimed. The refutation is of the
literal `poly(L)` clause only.

## Ledger

* **Question.** Independently audit the note refuting `(SUP)` at exactly
  `epsilon = 1/20` for the `X8'` middle band (`#506` milestone 2), trying to
  break it: clause fidelity, family membership, Lemmas 3.2/3.3, the
  close-window statistics, `(SUP')`, status labels and imports.
* **Result.** No mathematical counterexample found. `(SUP)`'s `poly(L)` size
  clause is refuted under its only non-vacuous reading; the exponential
  support family is proved to exist in `C_506 cap R2_open` with `dmin <= 2`;
  Lemma 3.3 survives independent exact checks. Repairs: pin abstention
  semantics; say the family is existential, not explicit; fix `r <= 3` (or
  impose `|Ahat| = O(nL)`) and do the immediate superset rounding re-check;
  correct the `Bcap_G >= B` parenthetical; update the wspec statuses.
* **Epistemic class.** This is an audit note: analytic re-derivations
  (proved), exact finite computations (evidence only), and status/import
  review. No Lean, no milestone completion, no general lower bound.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `(SUP)` read as one uniform polynomial with abstention not counted as
  success; the definitions of `C_506`, `R2`, `R2_open`, `W_band`,
  `H_gamma3` as in [r2-open-wspec-506.md](r2-open-wspec-506.md) and
  [r2-low-distance-next-506.md](r2-low-distance-next-506.md).
* **Evidence.** Secs. 2-6; [verify_506_r2_sup_algorithm_audit.py](verify_506_r2_sup_algorithm_audit.py)
  (2779 exact checks); the shipped verifier's reproduced
  `OK: 66672 exact checks passed (r2-sup-algorithm-506)`.
* **Failed approaches.** Searching for a per-pair collision counterexample by
  exact Z4 union-find over small `h > 4L` (none); breaking the `delta = 0`
  inconsistency case (none); finding a membership failure at `m = 134`
  (none); reading the packet's Sec. 5.4 as the `(SUP)` statement (it is
  Sec. 3.5); checking whether the shipped `Z2` analogue instantiates
  `h > 4L` (it does not, but it satisfies the conditions the proof uses).
* **Recommended next packet.** (i) Attack `(SUP')` with soft per-coordinate
  weights on close-window clusters, now with the superset rounding settled.
  (ii) Update the wspec note's `(SUP)` status to "false as stated; `(SUP')`
  open" and add the erratum pointer to the two wspec audits. (iii) Keep
  `(PSOUND)` as the other half.
* **Branch and commit.** `research/506-s50-supaudit-20261212`, based on
  `origin/optimal-noisy`; this note and its verifier are committed on the
  branch (signed), not merged.
