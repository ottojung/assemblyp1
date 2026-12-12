# Independent audit of the X9' branch-repair note (#506 milestone 2, `L >= 400`)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-x9raudit-20261212`, based on `origin/optimal-noisy` at
`208f4e8` (newest tip pulled at start). The audited object is
`x9-branch-repair-506.md` (187 lines) with
`verify_506_x9_branch_repair.py` (122 lines),
fetched from `origin/research/506-s49-x9repair-20261212` at
`bb35252e9da78e5b8d87c733c4d2ff55054375ad` (one commit on top of `208f4e8`).
I did not write the audited note and I did not edit the audited branch.
(The audited note and verifier live on that branch, not on
`optimal-noisy`, so they are named in code font rather than linked.)
Exactly `epsilon = 1/20` symmetric substitution; no other noise rate. No
Lean; no manuscript change; no milestone completion is claimed here (nor by
the audited note).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Context read on `origin/optimal-noisy` at `208f4e8`:
[x9-word-soundness-506.md](x9-word-soundness-506.md) with
[x9-word-soundness-audit-506.md](x9-word-soundness-audit-506.md) (finding
F1 is the immediate antecedent of this packet),
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
(Lemma 4.1, the X9' branch definitions and their scale constants) with its
audit, [long-read-soundness-506.md](long-read-soundness-506.md) (the `h = 2L`,
`c = 2` aliasing and the `L = 12` count-2 instances) with its audit,
[separated-length-certificate-506.md](separated-length-certificate-506.md),
[separated-alignment-506.md](separated-alignment-506.md),
[gap-elimination-markers-506.md](gap-elimination-markers-506.md),
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md),
[composition3-promise-506.md](composition3-promise-506.md) (Definitions
V/P, `X5`), and
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(`VERIFY_u`, the tag-transfer facts).

Companion finite check:
[verify_506_x9_branch_repair_audit.py](verify_506_x9_branch_repair_audit.py)
(standard library only; exact integers and `Fraction`s; no floating point in
any assertion; no randomness; it does not import the audited branch's
verifier or any shipped verifier). It prints
`OK: 12539 exact checks passed; F probe: 1386 fibres enumerated, 0 skipped at cap, 1266 no-collision singletons`.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Fallback inventory S1-S6, G1-G6, B1-B4; FF/AB re-check of Theorems 2.1, 3.1, 4.1 | **PASS with findings F6-F7**: every listed path exists in the named source with the stated FF/AB value; the re-check of the three theorems is correct (2.1/3.1 use FF, 4.1 uses AB; the audited note indeed mixes the two readings). The sixteen rows aggregate some triggers and do not separately list the bounded length-stage no-majority value. |
| 2 | `out_sep^abst`, `out_gap^abst`: (P-complete) on the home class, constants, `O(nL)`, home-class soundness; Lemma 3.2; Theorem 3.3 | **PASS on the conclusions, with one substantive proof finding (F1) and F2-F4**: the constants recompute and the `X5(2)` domination is universal in `L >= 400, B > L`; the transfer argument is correct; Lemma 3.2's `C_506` and close-shift conclusions hold (verified structurally at small `L`), but its far-shift success bound does not follow from the displayed `theta` (corrected threshold in Sec. 2.2); its McDiarmid constant and BEST description need correction; Theorem 3.3's Chebyshev fraction `1/4096` is exact and its `> 1/8` conclusion survives the omitted anchor failure. |
| 3 | Refutation of full (P-sound) for `out_sep^abst` at `L = 16000` | **PASS with F1/F2/F4**: the truth is in `C_506`, the length stage certifies `L` in-band, the generator completes at `hhat = L`, and the emission is tag-0 verified and wrong. The `p = 2/h` estimate is true but its displayed proof has the F1 gap. It defeats exactly Definition P's (P-sound) clause for this repaired branch, and nothing else. |
| 4 | Full (P-sound) for `out_gap^abst` left open with the stated gap | **PASS with F5**: correctly open; the stated remaining event is right (with the `c = 0` case implicit and the sharper `h >= 4L/3`). No witness and no impossibility claimed. |
| 5 | Composition unchanged (`U_aud'''`, `C = 2^4149`), nothing open proved | **PASS**: neither repaired branch is scheduled, the composition is untouched, and no open item is called proved. |
| 6 | Verifier runs and is exact; merge safety | **PASS with F8**: the shipped verifier prints `OK: 336447 exact checks passed`; every assertion is exact (`int`/`Fraction`); my independent verifier passes; `git merge-tree --write-tree origin/optimal-noisy bb35252` exits 0; `git rev-list --merges origin/optimal-noisy..bb35252` is empty. |

No fatal error was found. F1 is a substantive but repairable proof gap in
Lemma 3.2; it does not change the lemma's conclusion or Theorem 3.3's
conclusion. The remaining findings are non-blocking: none changes a
verdict, a constant, or the status (certified / refuted / open) of a branch.

## 1. Item 1: the inventory and the FF/AB re-check

**What the note claims.** Sixteen fallback rows (S1-S6 for the separated
joint estimator, G1-G6 for gap markers, B1-B4 for bounded ambiguity), each
classified feed-forward (FF: the fallback word is an ordinary output used by
the next stage) or abstain (AB: the wrap returns `ABSTAIN`). Under FF,
Theorems 2.1 and 3.1 of the X9' note hold and 4.1 fails; under AB, 4.1 holds
and the 2.1/3.1 witnesses abstain.

**What I checked independently.**

* *Rows against the sources.* S1 and the `(G)` guard: Sec. 4 of
  [separated-length-certificate-506.md](separated-length-certificate-506.md)
  (guard failure runs the full-length separated estimator). S2/S3: Secs. 2-3
  there (`z = 0` or reciprocal outside `[L,6L/5)` gives the group value
  `L`; Boyer-Moore's remaining counter is the default `L`).
  S4/S5: [separated-alignment-506.md](separated-alignment-506.md) Sec. 1
  (`mgL <= n` else `A^L`; Boyer-Moore arbitrary fallback at counter zero).
  S6 is S4/S5 at the selected `hhat` (Sec. 2 there). G1/G6: Sec. 6 of
  [gap-elimination-markers-506.md](gap-elimination-markers-506.md) (reserved
  block does not fit, or `n = 0`/small, return `A^L`). G2: Sec. 2 (failure
  token when no arm passes). G3/G4: Sec. 4 (per-group `L` outside
  `[L,4L/3)`; majority). G5: Sec. 5 (per-coordinate fallback). B1: Sec. 3 of
  [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
  (`L` when no threshold pair is found). B2: Sec. 5 (full-length `#536` at
  `h = L` when `(m+1)g > floor(n/2)`). B3/B4: Secs. 2-5 of
  [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
  (group fallback `A^h` for `q > Q`, inconsistent orbit replies or the
  anchor cap; Boyer-Moore at counter zero). Every row is real, and its
  FF/AB value is what the source does with it.
* *Completeness.* The rows are complete in substance but are an inventory
  of fallback *values*, not of triggers: S6 duplicates S4/S5 at `hhat`, and
  B3 aggregates at least three triggers with the same value `A^hhat`. The
  bounded length stage's Boyer-Moore no-majority value is not a separate
  row (B1 is described as "no threshold pair" only). Since all such values
  fall on the same side of FF/AB (a length fed forward, or abstention), the
  dichotomy is unaffected (F6).
* *The re-check.* Theorem 2.1's proof uses the length-stage fallback `L` as
  `hhat` (S2/S3) and the generator completion (S5/S6) - FF. Under AB the
  five groups are marked `L` and the winner is marked, so the wrap abstains
  before the generator: the theorem's probability-1 emission claim is false
  under AB. Theorem 3.1's proof uses G3/G4 as `L` and recovers at `H = L` -
  FF; under AB it abstains. Theorem 4.1's proof concludes abstention from
  B3 - AB; under FF, B3 emits `A^hhat`, which at `L = 400` on
  `S* = A^478 C` has no `C` and length in `[400,480)`, so it is tag-0
  verified and not a rotation of `S*`: the theorem becomes a (P-sound)
  refutation at `L = 400`. I recomputed the `L = 400` numerals: `b = 9`,
  `a = 240`, `p0 L + 2a = 1556/3 > 400`, and `2 a_h > h` for every
  `Q0 = 1..6`, `h = 400..479`, with the near-full `A_Q` table recomputed
  from the `#536` formula (not trusted): `47,51,53,56,56,57`.
* *The dichotomy.* It is correct for the two pure readings. It is not a
  formal dichotomy for arbitrary mixed inventories; the audited note
  effectively uses a mixed one, which is exactly the point (F7).

The audited note's statement that the X9' note's "three verdicts are not
simultaneously statements about one wrap" is correct.

## 2. Item 2: the repaired branches

### 2.1 Constants and home-class (P-complete)

`N_sep = 2^21 L^3 u`, `c_sep = 2^21*52500 = 110100480000`;
`N_gap = 2^30 L^3 u`, `c_gap = 2^30*52500 = 56371445760000`. These are the
source scales of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
Secs. 4.3-4.4 (`N_q <= 2^21 L^3 u` and `<= 2^30 L^3 u`, generous dominations
of the actual guards). The `X5(2)` domination
`c_sep N* >= N_sep (B/L)^4` holds for **every** `L >= 400`, `B > L`, since
`c_sep N* >= 2^21*52500 * B^4 u/(52500 L) = 2^21 L^3 u (B/L)^4`; the home
classes have `h > L` and `B >= h`. I did not rely on the shipped verifier's
`L2 = 400..1199` grid for this. `125 c_sep, 125 c_gap < 2^63 < 2^4148`, so
the composition envelope is untouched.

The transfer is Lemma 4.1 of the source: on the good event no fallback path
is taken, so the AB marks do not change the output, and both generators end
with a strict majority. That is correct. Home-class soundness (wrong-verified
probability `<= 2^-u` on `H_sep`/`H_gap`) is the same good event and is
correctly labelled as not being full (P-sound).

### 2.2 Lemma 3.2

The lemma asserts that for `S = X X'` (`X'` = `X` with the first letter
changed), with probability `>= 1/32` over `X`, `S` is primitive and in
`C_506`, and the only nonzero close shift is `s = L`.

* *Close shifts.* `E d_s = 3L/4` for `s != 0, L` is exact (each aligned pair
  is two distinct positions carrying independent uniform letters), and
  `d_L = 1` always. `theta = L/20 + 30a/14 = 34010/7 < 3L/4` satisfies
  `eps L + lambda theta = p0 L + 2a`, i.e. it is the threshold distance for
  the *anchor-to-clean-window* score.
* *Far-shift success bound (F1, substantive).* The test statistic is
  `Hamming(R,Y)`, whose conditional mean given the anchor is
  `p0 L + lambda^2 d_s`, not `eps L + lambda d_s`. At
  `d = theta + L/10` the good-anchor event only guarantees
  `Hamming(R,W_s) >= eps L + lambda d - a`, so the worst-case margin over
  the threshold `p0 L + 2a` is `lambda^2 d - lambda a - 2a = 352/5 = 70.4`,
  and Hoeffding gives `e^{-0.62}`, not `e^{-480}`. The displayed `e^{-480}`
  is the probability of the *distance* event (McDiarmid at
  `t = 3L/4 - (theta + L/10)`), not of a successful read. The lemma is
  nevertheless true: with the corrected threshold
  `theta_c = (2+lambda)a/lambda^2 + L/10 = 390910/49 = 7977.76` the
  worst-case margin is `12544/9 = 1393.8` (exponent `242.8`), and the
  distance event still has exponent `126.4` even at the safe Lipschitz
  constant `c = 4` (union `h^2 e^{-126} < 1/32`). A direct two-level
  Hoeffding argument gives the typical-case exponent `422.3` as well. So
  this is a repairable proof gap, not a false conclusion.
* *Concentration constant (F2).* The note applies McDiarmid with `h`
  independent letters and `c = 2`. The independent variables are the `L`
  letters of `X`; one letter moves two positions of `S`, and each position
  lies in at most two aligned pairs, so the safe constant is `c = 4`, not
  `2`. The distance-event exponent becomes `t^2/(8L)` instead of
  `t^2/(2h)` - exactly half - but is still `> 200` for the note's `t`.
  Non-blocking.
* *`C_506` step (F3).* The spectrum graph of a word is the edge multiset of
  its closed window walk, hence balanced at every vertex. For `S = X X'`
  the window sequence is `A_0..A_{L-1}, B_0..B_{L-1}` with
  `A_i = X[i:]X'[:i]`, `B_i = X'[i:]X[:i]`; the vertices are
  `p_1..p_{L-1}, q_0..q_{L-1}, p_0` with the single forced identification
  `p_{L-1} = q_0`. So the graph is a cycle with **one vertex of outdegree
  and indegree two**, not "one vertex of outdegree two and one of indegree
  two"; it has one Euler circuit up to rotation and the fibre is a
  singleton. The note's "BEST gives exactly two Euler circuits, and they
  spell the same circular word" is a linear-circuit count and an imprecise
  description, but its conclusion is right. My verifier enumerates the
  fibre for `L = 3..12` (exhaustive for `L <= 5`, deterministic spreads
  above): in 1266 no-collision instances the fibre was always a singleton,
  and no no-collision instance had more than one word. The pair-collision
  union bound `h^2 4^{-(L-1)}` is astronomically small at `L = 16000`; my
  small-`L` collision frequencies track a small constant multiple of
  `4^{-(L-1)}` (a factor 2 at `L = 10`).
* *Primitivity.* `h 4^{-h/2}` is a valid union bound; it is `< 1/100`.

### 2.3 Theorem 3.3

The Chebyshev step is exact: `p = 2/h = 1/L`, `e = p/(4h)`,
`(p/m)/e^2 = 16h^2/(mp) = 8h^3/m = 64/2^18 = 1/4096`. The reciprocal event
gives `|1/z - L| <= (1/8)/(1-1/(4h)) < 1/2`, so `round(1/z) = L`, which is
in `[L, 6L/5)`; no fallback is taken and the AB marks are irrelevant.
`m_gen = 32b`, `g_h = ceil(5/b) = 1`, and the generator at `hhat = L`
completes deterministically with one group (every position covered, every
placement admissible, most-frequent letter defined, counter one).

Findings (F4): (i) the source length certificate also has the good-anchor
event, failure `<= 1/64` per group, omitted in the note's step 1. Including
it, `1 - 5(1/64 + 1/4096) > 1/8` still holds, so the conclusion is
unchanged. (ii) At `hhat = L` the near-full generator runs with
`m = 96 b_h`, not the full-length `32b`; `n_min` is existential, so this
changes no claim. (iii) "within 1/8" is `1/8 + O(1/h)`, still `< 1/2`.

## 3. Item 3: the refutation, and exactly what it defeats

**What is verified.** `S = X X'` supplied by Lemma 3.2 is a primitive
circular word with singleton own-length `L`-spectrum fibre, i.e. a truth in
`C_506`, of length `h = 2L = 32000` at `L = 16000`. On it the two close
starts (`s = 0` and `s = L`) make the one-read success probability
`p = 2/h`, all other starts are outside `theta + L/10` (the estimate is
true; the note's displayed proof of the far-shift term has the F1 gap),
and the group frequency estimates `1/L` to within `p/(4h)` except with
probability
`<= 1/4096` per group. Five groups then all report `L`, a strict majority,
and the in-band length `L`. The second-half generator at `hhat = L`
completes for every read tuple once its guard passes, and Boyer-Moore over
one group returns its word `g` with `|g| = L`. Since `h = 2L != L`, `g` is
not a rotation of `S`; `spectrum(g)` is accepted by the shared core under
tag 0. Hence for every finite `C_0` and every
`n >= max(C_0 N*(B,L,2^-3), n_min)` the wrong-verified probability is
`> 1/8` at `u = 3`.

**What it defeats.** Exactly Definition P's **(P-sound)** clause of
`out_sep^abst`: the universal statement over all truths `S in C_506`,
`|S| <= B`, `n >= C_0 N*`. It does **not** defeat: (P-complete) on the
home class `H_sep` (Proposition 3.1 stands; the truth here is `h = 2L`,
outside `h < 6L/5`); the linear-time bound; any lower bound or
impossibility statement; the composition (the branch is not scheduled);
or (P-sound) of any other separated branch or selector (the note says so,
and I agree). It also does not defeat (P-sound) of the FF wrap
*definition* used by the X9' note - the mechanism is the same, but the
repaired AB branch is what is refuted here.

## 4. Item 4: the gap-marker branch is correctly left open

Lemma 4.2: on the certification good event, `c = 1` gives `H = h` (in
band) and recovery returns a rotation; a tag-0 verified non-rotation
requires the selected marker to have true count `c >= 2`, `H = h/c` (up to
rounding), `H >= L`, hence `h = cH >= 2L`, and completed recovery at `H`.
This is correct as a conditional structural statement. F5 (non-blocking):
the `c = 0` case is not mentioned in the statement - it is excluded
because the mean is `0` and `1/z` would round far above the band, so the
group is rejected - and `h >= 2L` is not sharp: with `H >= L` and
`c >= 2`, the in-band rejection (`h < 4L/3` forces `h/c < 2L/3 < L`) gives
`h >= 4L/3`. The first sentence should read "returns a rotation or
abstains" when `h >= 4L/3`. Nothing here is called proved beyond Lemma
4.2; full (P-sound) is **OPEN**, no witness is exhibited, and no
impossibility is claimed. I agree with the verdict.

## 5. Item 5: composition

Neither `out_sep^abst` (refuted) nor `out_gap^abst` (open) is
promise-certified, so neither can be scheduled; scheduling either would
void the union bound because Definition P needs both halves. The
composition of [x9-word-soundness-506.md](x9-word-soundness-506.md)
Theorem 6.1 stands unchanged:

```
U_aud''' = {L < 400} union R4 union W_R1 union H_gamma3
           union W_band union H7^2,
C = 2^4149.
```

The repaired branches add no truths to the unconditional set and change no constant. I re-read the open list of that note: everything still open is still labelled open in the audited note. Nothing open is called proved.

## 6. Item 6: verifier, exactness, merge safety

* The shipped verifier runs in under a second and prints
  `OK: 336447 exact checks passed`. I read it: every assertion is on
  integers or `Fraction`s; no assertion uses floating point; no randomness
  is used. It checks the finite numerals of the note's Sec. 6 (the `L = 400`
  threshold and tolerance grids, the branch constants, the `L = 16000`
  counterexample numerals, the gap arithmetic and the composition powers),
  not the analytical steps.
* F8 (thin spots in the shipped verifier, non-blocking): the `X5(2)` grid
  stops at `L2 = 1199` while the claim is universal (it is trivial for all
  `L` because `(B/L)^4 >= 1`); the block-D `c*L2 >= hh` check at `hh = 2L2`
  is a tautology rather than the implication `H = h/c >= L => h >= 2L`;
  and the Chebyshev check repeats the note's `c = 2` McDiarmid exponent
  without the safe `c = 4` variant. None of these changes a checked numeral.
* My independent verifier
  [verify_506_x9_branch_repair_audit.py](verify_506_x9_branch_repair_audit.py)
  recomputes the channel identities, the `L = 16000` threshold and both
  McDiarmid exponents, the union bounds, the Chebyshev fraction, the
  constants and `X5(2)` domination, the gap arithmetic, the `#536` `A_Q`
  table from its formula, and the small-`L` structural probe. It prints
  `OK: 12539 exact checks passed`.
* Merge safety at the newest tip `208f4e8`:
  `git merge-tree --write-tree origin/optimal-noisy bb35252` exits `0`
  (tree `992be6f4c1d4d68b5386f105bd51fbd7f72ce4e5`);
  `git rev-list --merges origin/optimal-noisy..bb35252` is empty; the range
  has exactly one commit, `bb35252`, parent `208f4e8` (the tip), signed, and
  it adds exactly the two files named at the start of this audit.

## 7. Findings

* **F1** (Lemma 3.2, far-shift threshold; substantive, repairable): the
  displayed `theta` is the anchor-to-clean-window threshold, and at
  `theta + L/10` the worst-case good-anchor margin for the actual test is
  `70.4`, i.e. an exponent `0.62`, not `480`. With
  `theta_c = (2+lambda)a/lambda^2 + L/10` the margin is `1393.8`
  (exponent `242.8`) and the distance event still holds at `c = 4`. The
  lemma's conclusion is true; the proof needs the corrected threshold (or a
  direct two-level Hoeffding argument).
* **F2** (Lemma 3.2, concentration): McDiarmid's Lipschitz constant is at
  most `4` over the `L` independent letters of `X`, not `2` over `h`
  letters; the distance-event exponent halves (`t^2/(8L) > 200` still).
  Non-blocking.
* **F3** (Lemma 3.2, `C_506`): the spectrum graph is balanced and is a
  cycle with one doubled vertex; one Euler circuit up to rotation, so the
  singleton-fibre conclusion is right, while the note's graph description
  and its "exactly two Euler circuits" are imprecise. Non-blocking
  (verified structurally at small `L`).
* **F4** (Theorem 3.3): the `1/64` good-anchor failure is omitted; the
  generator constant is the full-length `32b` while the near-full generator
  runs at `hhat = L`; "within `1/8`" is `1/8 + O(1/h)`. The `> 1/8`
  conclusion survives with margin. Non-blocking.
* **F5** (Lemma 4.2): the `c = 0` case is implicit (excluded by the band
  check), and the remaining event is sharper at `h >= 4L/3` rather than
  `h >= 2L`. Non-blocking.
* **F6** (inventory): rows aggregate triggers; the bounded length-stage
  no-majority value is not a separate row; "sixteen" counts rows, not
  independent paths. The FF/AB values are correct. Non-blocking.
* **F7** (dichotomy): stated for the two pure inventories; mixed
  inventories are possible and the audited note uses one. Non-blocking.
* **F8** (shipped verifier): the three thin spots listed in Sec. 6.
  Non-blocking.

## Ledger

* **Question.** Independent audit of `x9-branch-repair-506.md`
  at `bb35252`: is the sixteen-path fallback inventory complete and is the
  FF/AB re-check of Theorems 2.1/3.1/4.1 correct; are the repaired
  separated and gap-marker branches (P-complete) on their home classes with
  the stated constants, `O(nL)` and home-class soundness, with Lemma 3.2's
  union bound and Theorem 3.3's concentration step valid; does the
  `L = 16000` counterexample really refute full (P-sound) for
  `out_sep^abst`; is the gap branch correctly left open; does the
  composition stand; does the verifier run and merge cleanly?
* **Result.** Yes on all six items, with eight findings (F1-F8). F1 is
  substantive but repairable: the far-shift threshold in Lemma 3.2 is
  derived from the wrong mean, and the corrected threshold still gives an
  exponent `> 200` for both the success and the distance events. F2-F8 are
  minor and leave every conclusion intact. Lemma 3.2's `C_506` conclusion is correct
  even though its BEST description is not; Theorem 3.3 defeats exactly full
  (P-sound) of `out_sep^abst` at `u = 3` for every finite `C_0`; full
  (P-sound) for `out_gap^abst` remains open with the stated gap; the
  composition (`U_aud'''`, `C = 2^4149`) is unchanged.
* **Epistemic class.** Independent audit of someone else's research note;
  my own exact finite computations and re-derivations. Not a Lean result,
  not a peer-reviewed publication, not a new theorem.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*`
  comparator knows `B` not `h`; `t, u >= 3`; Definition P with Definition
  V; the audited source statements at their corrected scopes.
* **Evidence.** The audited note and verifier at `bb35252`; the context
  notes of Sec. 0; my verifier
  [verify_506_x9_branch_repair_audit.py](verify_506_x9_branch_repair_audit.py)
  (`OK: 12539`); the shipped verifier's `OK: 336447`; `git merge-tree` and
  `git rev-list` at `208f4e8`.
* **Failed approaches.** I tried to break the `L = 16000` construction at
  its three load-bearing steps (the `C_506` membership, the two-close-start
  frequency, the generator at `hhat = L`). The only counterexamples my
  attempts produced were to the note's *stated constants* (the `c = 2`
  McDiarmid exponent, the `e^{-480}` far-shift bound, the omission of the
  anchor failure), never to the final `> 1/8` or to `S in C_506`. The
  structural probe found no case where 'no vertex collision' coexists with
  a non-singleton fibre.
* **Recommended next packet.** (i) A repaired separated branch that
  abstains whenever `hhat = L` (the note's own remark), with both halves
  analysed, or a candidate-only gap lemma for the `#533` generator.
  (ii) A gap-marker truth with a selected count-`c >= 2` marker and
  completed recovery at `H = h/c`, or a proof that discovery selects a
  count-one marker off premise. (iii) Re-issue the X9' note's theorems under
  one stated inventory. (iv) Tighten the shipped verifier per F8.
* **Branch and commit.** `research/506-s49-x9raudit-20261212`, based on
  `origin/optimal-noisy` at `208f4e8`; this audit note and its verifier are
  committed on the branch (signed).
