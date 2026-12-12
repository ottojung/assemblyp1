# Independent audit of the X9'/X7' word-soundness note (#506 milestone 2)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-x9waudit-20261212`, based on `origin/optimal-noisy` at
`e898e650` (newest tip pulled at start). The audited objects are
`x9-word-soundness-506.md` (170 lines) and
`verify_506_x9_word_soundness.py` (185 lines), fetched from
`origin/research/506-s49-x9word-20261212` at
`d1cbde53a29ee8372a98af1e22a2bd15533063ce` (one commit on top of
`bb8baed`). I did not write the audited note, and I did not edit the
audited branch. Exactly `epsilon = 1/20` symmetric substitution; no other
noise rate. No Lean; no manuscript change; no milestone completion is
claimed here (the audited note claims none either).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Context read on `origin/optimal-noisy` at `e898e650`:
[composition3-promise-506.md](composition3-promise-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md),
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
with
[long-read-branches-shared-verify-audit-506.md](long-read-branches-shared-verify-audit-506.md),
[long-read-soundness-506.md](long-read-soundness-506.md) with
[long-read-soundness-audit-506.md](long-read-soundness-audit-506.md),
[separated-length-certificate-506.md](separated-length-certificate-506.md),
[separated-alignment-506.md](separated-alignment-506.md),
[gap-elimination-markers-506.md](gap-elimination-markers-506.md),
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md),
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md), and
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md). The
audited branch's base `bb8baed` is an ancestor of the current tip; the
commits since it add unrelated notes and correct the `B = L` anchor note,
none of which is imported by the audited note.

Companion finite check:
[verify_506_x9word_audit.py](verify_506_x9word_audit.py) (standard library
only; exact integers and `Fraction`s; no floating point in any assertion;
no randomness; it does not import the audited branch's verifier or any
shipped verifier). It prints
`OK: 4050557 independent audit checks passed`.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Separated branch refutation on `S* = A^478 C`, `L = 400`, `h = 479` | **PASS** (Sec. 1): `S* in C_506` and off premise `(A)`, the length stage falls back to `400`, the `#533` generator has `g_h = 1` and completes on every read tuple, and the tag-0-verified emission is wrong with probability 1. It defeats this branch definition, not linear time. |
| 2 | Gap-marker refutation on `S = A^533 C`, `L = 400`, `h = 534` | **PASS** (Sec. 2): discovery margin exactly `263u/267`, certification aliases to the band edge `L`, wrong verified emission `> 1/8` at `u = 3`. |
| 3 | Bounded ambiguity at `L = 400` abstains; general `L >= 400` open | **PASS with one definitional finding** (Sec. 3): `2a_h/h > 1` forcing the full subgroup is exact, and the general case is correctly left open with the gap stated. The "abstains with probability 1" conclusion depends on the wrap treating the `#536` group fallback as an abstain path; the note should state that reading (finding F1). |
| 4 | `X7'` (P-complete) at `Q = 2` on `H7^2`; constants; promise certification | **PASS** (Sec. 4): `K_Q = 8194`, `C_Q(2) = 626502316 < G` is exact, minimal, with slack 16; `C_{0,7}(2)`, `c_7(2)` recompute; with the audited (P-sound) the branch is promise-certified on `H7^2`. |
| 5 | Composition delta | **PASS** (Sec. 5): `out_7^{(2)}` replaces `out_7`, `H7^0 subset H7^2`, `C = 2^4149` unchanged, nothing open called proved. |
| 6 | Verifier runs and is exact; merge safety | **PASS** (Sec. 6): the shipped verifier prints `OK 41840 exact checks passed`; my independent verifier passes; `git merge-tree --write-tree origin/optimal-noisy d1cbde5` exits 0 at the newest tip; `git rev-list --merges origin/optimal-noisy..d1cbde5` is empty. |

No fatal error was found. The findings are definitional/expository (F1-F4),
none changes a conclusion that a branch is certified or that an open item is
open.

## 1. Item 1: separated refutation

**What the note claims.** `S* = A^478 C` (so `h = 479`) is in `C_506`, is
off premise `(A)` of
[separated-length-certificate-506.md](separated-length-certificate-506.md),
and the Lemma-4.1 wrap of the separated joint estimator emits a tag-0
verified wrong word with probability 1.

**What I re-derived independently.**

* `S*` is in `C_506`. At `L = 400` its window multiset is `79` copies of
  `A^400` plus `400` distinct one-`C` windows. I built the order-`399`
  spectrum graph directly: it is balanced, all loops (multiplicity `79`)
  sit at `A^399`, and the `400` non-loop edges form one directed cycle.
  Since the single branching vertex has only identical self-loops besides
  its one cycle edge, every Euler circuit spells the same cyclic word, so
  the own-length fibre is a singleton up to rotation. I also brute-forced
  the full fibre of the same loop-plus-path spectrum for all `(L,h)` with
  `2 <= L <= 5`, `L < h <= 11`, and found only rotations of `A^{h-1}C`.
* `D_s(S*) = 2` for every `s != 0`, hence `D(S*) = 2`, while premise `(A)`
  needs `2k + 5a_h = 2*79 + 5*263 = 1473` (`a_h = ceil(sqrt(16*479*9)) =
  263`). `S*` is a legitimate off-premise truth, and `5h = 2395 < 2400 =
  6L`.
* Length stage. `b = 9`, `a = ceil(sqrt(16*400*9)) = 240`, so the success
  threshold is `p0 L + 2a = (29/300)*400 + 480 = 1556/3 > 400 >=` every
  Hamming score. Every success indicator is `1`, `z = 1`, and
  `round(1/z) = 1` lies outside `[L, 6L/5)`, so every group outputs the
  fallback value `L = 400`; five identical groups give `hhat = 400`.
* `#533` generator at `hhat = 400 = L`. `b_h = 9`, `m = 96 b_h = 864`,
  `g_h = ceil(5/9) = 1`. The guard `(m+1) g_h hhat = 865*400 = 346000` is
  finite, and `n >= 346000` pays both `n2 >= 865` reads and the
  `(m+1) g_h hhat^2 = 138400000 <= nL` work. At `hhat = L` every
  translation is admissible; a minimizer exists, the consensus letter
  exists at every position, and Boyer-Moore over one group (counter 1)
  returns the canonical word. This holds for every read tuple.
* The emitted `g` has length `400 != 479`, so it is not a rotation of
  `S*`; `c = spectrum(g)` is accepted by the shared core (tag 0 adds
  nothing), and the envelope `|g| = 400 <= n + L + 1` holds.

**What it shows.** The wrong-verified probability is exactly 1 for every
read tuple, so it contradicts (P-sound) `<= 2^-3` at `u = 3` for every
finite `C_0` once `n >= max(ceil(C_0 N*), n_min)`. This is a refutation of
the named Lemma-4.1 branch definition. It says nothing about linear time,
about other separated branches, or about lower bounds; the note's reading
note and scope paragraph say exactly this, and I agree.

## 2. Item 2: gap-marker refutation

**What the note claims.** For `S = A^533 C` (`h = 534`), off the premise
band `3h < 4L`, the Lemma-4.1 wrap of the gap-elimination estimator emits a
wrong verified word with probability `> 1/8` at `u = 3`.

**What I re-derived independently.**

* `S in C_506` by the same loop-plus-path structure (`134` all-`A` windows
  and `400` distinct one-`C` windows), `D_s = 2`, `h = 534`, and
  `3h = 1602 > 1600 = 4L`. The single-`C` labelled pattern has count 1, so
  the discovery good set is nonempty.
* Discovery. With `u = 1/6400`, the good mass is `1/534` and
  `1/534 - 11/6400 = 263/1708800 = (263/267)u` exactly. For `c = 0`,
  `(263/267)u < 11/6400`; for `c >= 2`, `2/534 - (263/267)u >
  5/1600`. So separation holds at tolerance `u' = (263/267)u`, not merely
  at `u`. The Hoeffding exponent is `(263/267)^2 >= 1/2`, so
  `p_j <= 2^{-(9+j)/2}`; with `K = 4 + 16*360 + 64*binom(360,2) =
  4141444`, `J = 22`, and `sum_j p_j <= (1/16) sum_j (3/4)^j <= 1/4`.
  The halving lemma then gives discovery failure `<= 3/4`, i.e. a
  count-one survivor with probability `>= 1/4`.
* Certification. For a count-one survivor of span `d <= 360`, `q = L-d >=
  40`, the source variance bound gives `Var(Z) <= 9R^2/q + 1/q^2 <=
  5860/L` (I checked every `q = 40..400`). `m = 2^14*5860*L^3` per group
  and Chebyshev at `1/(16L^2)` give failure `<= 1/64` per group. Since
  `534^2 = 285156 <= 320000 = 2L^2`, the reciprocal event gives
  `|1/z - 534| < (1/8)/(1-1/(8*534)) < 1/2`, so each successful group
  rounds to `534`, outside `[400, 1600/3)`, and outputs `L = 400`.
  Majority over `g = 7` groups fails with
  `sum_{i>=4} binom(7,i) 64^{-i} < 1/100`.
* Recovery at `H = 400 = L`. Every translation is admissible. With the
  marker of count one, each extension query has mean `0` or `1/534`; the
  correct letter beats the `1/(2L) = 1/800` threshold by
  `1/534 - 1/800 = 133/213600`, and wrong letters have mean 0. Each of the
  at most four coordinates has second moment at most `V = 3307/3136`
  (matched coordinate `3307/3136`, mismatched `59/3136`), so
  `Var(M) <= V^4 < 2`. With `m_rec = 512*16^2*L^2*(3 + 12 + 8) =
  482344960000` reads, Chebyshev and a union over at most `1600` queries
  give failure `< 1/20`.
* Assembly. The three stages use disjoint reserved blocks, so
  `(1-3/4)(1-1/100)(1-1/20) = 1881/8000 > 1/8`; the sharper exact product
  with the actual certification and recovery failures is `> 0.247`. The
  emitted length-400 word is not a rotation of `S` and is tag-0 verified.

I agree with the scope: the mechanism is that at `h = 534`, just above
`4L/3`, count-one discovery still separates, certification aliases to the
band edge, and recovery completes below `2L`. It refutes the branch as
defined; it is not an impossibility claim.

## 3. Item 3: bounded ambiguity

**What the note claims.** At `L = 400`, for every `Q0 = 1..6`, every truth,
`u >= 3` and `n`, the branch abstains with probability 1. In general
`L >= 400`, (P-sound) is open with an exact gap.

**What I re-derived independently.**

* Alignment tolerance. For every `Q0` and every `hhat in [400,480)`,
  `a_h = ceil(sqrt(A_Q hhat ceil(log2 hhat)))` with the near-full table
  `A_Q = 47,51,53,56,56,57` satisfies `2a_h > hhat` (checked on the whole
  grid; e.g. `Q0 = 1`, `hhat = 400`: `2*412 > 400`).
  The near-minimum set is `N_j = {placements : fraction <= min + 2a_h/h}`;
  every fraction lies in `[0,1]` and `min >= 0`, so `2a_h/h > 1` forces
  `N_j = Z_hhat` for every read tuple. The inferred subgroup is all of
  `Z_hhat` (`d = 1`, `q = hhat`), and `q > Q0` triggers the `#536` group
  fallback.
* Length stage. If the guard `(G)` passes, the selected length is in
  `[L, 6L/5) = [400, 480)`: every group estimate is either a rounded
  integer in the band or the fallback `L`, and Boyer-Moore returns one of
  them. On `S* = A^478 C` the frequencies are all 1 (`T_0^- = 1556/3 >
  400`), so the minimizer of `|c/h - 1|` is `(Q0,400)` if `h = L` is
  enumerated and `(Q0,401)` if the source enumerates `h >= L+1`; both are
  in the band, so the argument does not depend on the convention. The
  audited note records the convention discrepancy.
* Guard-failure path. The full-length `#536` generator at `h = L = 400`
  has `2a > 400` for every `Q0` (`a >= ceil(sqrt(26*400*9)) = 306`), so
  the same forcing applies and the `A^L` fallback is replaced by
  abstention.
* Premise `(A_{Q0})` is indeed vacuous at `L = 400` for the whole home band
  `h in [400,480)`: `2k + 12(Q0+1)a_h > h >= D_s`. So the (P-complete)
  premise class is empty there, as the note says.

**General `L >= 400`.** The note leaves it OPEN with the exact gap:
a wrong `hhat` selected by the length stage, `#536` inferring `q <= Q0`,
and the orbit-count consistency checks passing spuriously. No witness is
exhibited and no separation is claimed. That is the correct status: the
`L = 400` forcing does not extend to larger `L`, where `2a_h/h < 1`.

**Finding F1 (definitional, non-blocking for the branch's status).**
Theorem 4.1 concludes abstention from the `#536` group fallback. The
fallback outputs the word `A^hhat` (source Sec. 2), not a distinguished
token, and the wrap's rule as quoted is "internal fallback paths ...
become `ABSTAIN`". Theorems 2.1 and 3.1, on the other hand, require the
length-certificate and certification group fallbacks (`L` as a value) to
be fed forward rather than abstained on. This is coherent if "internal
fallback" means generator-internal only, but the note does not say so. If
the `#536` group fallback is instead treated as an ordinary output, the
branch emits `A^hhat`, which for primitive `S` is a tag-0 verified wrong
word with probability 1: that is a (P-sound) refutation at `L = 400`, not
vacuous soundness. Either resolution leaves the branch uncertified and
unscheduled, so the packet's bottom line is unaffected, but the specific
verdict "(P-sound) holds at `L = 400` for trivial reasons" needs the
explicit wrap reading.

**Finding F4 (scope label, non-blocking).** The verifier's minimizer check
enumerates `h = 400..479`, i.e. it includes `h = L`, and finds `(Q0,400)`.
The earlier audit of the same length stage records `(Q0,401)` under the
source's `h >= L+1` enumeration. Both are in the band and Theorem 4.1 is
independent of which is selected, as the note says; the verifier simply
checks one of the two conventions.

## 4. Item 4: `X7'` (P-complete) at `Q = 2`

**What the note claims.** On `H7^2` (with `(C2)`), `out_7^{(2)}` is
(P-complete) with `N_7 = ceil(C_Q(2) B^4 u/L) <= c_7(2) N*`, and with the
audited (P-sound) it is promise-certified.

**What I re-derived independently.**

* `R = 2^{2Q} = 16`, `K_Q = 8Q^2R^2 + 2 = 8194`.
* Group-size absorption. `m = floor(n2/g) >= n/(2g) - 1`, `g = u+4`, and
  `n >= C_Q U^4 u/L` give `m+1 >= (3/14) C_Q M` with `M = U^4/L >= L^3 >=
  8`. Requiring `m >= 2^14 K_Q M` follows from
  `(3C_Q/14 - 2^14 K_Q) M >= 1`, which follows from
  `12C_Q - 56*2^14 K_Q >= 7`. The least such `C_Q` is
  `ceil((7+56*2^14*8194)/12) = 626502316`, with slack 16; `C_Q - 1` gives
  4. The audited note only cites this absorption; I re-derived it, and it
  matches the derived form in the audited long-read-soundness note.
* `626502316/9 >= 16384` and `626502316 < 10^9 = G`.
* `C_{0,7}(2) = 626502316*52500 = 32891371590000` and
  `c_7(2) = 65782743180000`.
* `(C2)` arm. `J <= 2`, `p_i <= floor((L-2)/4)`, hence
  `p_i + p_j <= 2 floor((L-2)/4) <= floor(L/2) - 1 = W - 1`; the parity
  algebra covers all `L >= 2` (I checked a long range). The audited
  extension argument then yields a length-`W` substring with none of the
  periods, and the union pattern has degree `<= 2J <= 4 = 2Q` and span
  `<= W-1`. The variance constant is valid at general `Q`: the worst case
  is `d = 1` (the left side divided by `d^2` decreases in `d`), and
  `r^2R^2/q + 1/q^2 <= K_Q/L` for `q >= L/2` (checked exactly).
  Chebyshev at `d/(16U^2)` gives `256 K_Q U^4/(mL) <= 1/64` under the
  guard, and majority over `g = u+4` groups fails with
  `<= 2^{-2g} <= 2^{-u-4}`.
* Promise certification. At `n >= C_{0,7}(2) N*`, (P-sound) is the
  audited Theorem 5.1 of
  [long-read-soundness-506.md](long-read-soundness-506.md), and
  `N_7 <= C_{0,7}(2) N*` (since `X5(2)` gives
  `B^4 u/L <= 52500 N*` and `C_{0,7} N*` is an integer), so (P-complete)
  also holds. `H7^2` is inside `R3` and `H7^0 subset H7^2` because `(C1)`
  implies `(C2)`.
* `Q = 3`: `K_Q = 294914` and the minimal sufficient constant is
  `22548731222 > 10^9`, so no `Q >= 3` fits the `G` envelope on this
  condition. This is about this route, not an impossibility.

Finding F2 (expository): the note displays the absorption only as
`12 C_Q - 56*2^14 K_Q >= 7` and cites "the Sec. 5.1 absorption"; the
derivation above is not in the note. It is correct, so this is not a
mathematical defect.

## 5. Item 5: composition delta

Exactly one scheduled branch changes: `out_7^{(2)}` replaces `out_7` at
`Q = 1`. Since `(C1)` implies `(C2)`, `H7^0 subset H7^2`, so
`U_aud''' = {L < 400} union R4 union W_R1 union H_gamma3 union W_band union H7^2` contains the
old `U_aud''`. The bookkeeping is unchanged because
`125 c_7(2) ~ 8.2*10^15` and `125 C_{0,7}(2) ~ 4.1*10^15` are far below
`2^4148` (the binding term remains `SHORT`, `125*2^4140 < 2^4147`). Hence
`C_0^comp = 2^4148` and `C = 2^4149` are unchanged, and `k = 5` branches
at `L >= 400` (`2^s >= k+1` with `s = 3`).

I checked the open list: `X7'` residual `R3 \ H7^2`, all three `X9'`
word-level items, the partial-rotation selector, `Q >= 3`, `X8'` on
`R2_open`, `X10'` on `R0`, and the near-periodic pieces are all still
marked open. Nothing open is called proved. Finding F3 (bookkeeping):
the note says the other bullets are unchanged from the audited
long-read-soundness note; the `X8'` bullet there predates newer work at the
tip (equal-length `(LOW-D)`/`(LOW-D-C1)` and the tier-B retune), so it is
conservative rather than exact. It is not an overclaim.

## 6. Item 6: verifier, exactness, merge safety

* The shipped `verify_506_x9_word_soundness.py` runs in 0.2 s and prints
  `OK 41840 exact checks passed` (plus a display-only `float` of the exact
  emission Fraction; every assertion uses integers or `Fraction`). I read
  the whole script: it checks the finite numerals listed in the note's
  Sec. 7, and it does not check the analytical steps.
* My independent verifier [verify_506_x9word_audit.py](verify_506_x9word_audit.py)
  recomputes the same load-bearing numerals from their definitions (word
  structure and small-fibre brute force, length-stage threshold, generator
  parameters, gap margins and concentration sums, bounded tolerance grids,
  `X7'` constants with minimality, the `W` and variance inequalities,
  composition powers) and adds checks the shipped verifier omits (the
  spectrum-graph cycle structure, the exact second moments of the gap
  recovery statistic, the `d = 1` variance reduction). It prints
  `OK: 4050557 independent audit checks passed`.
* Merge safety at the newest tip `e898e650`:
  `git merge-tree --write-tree origin/optimal-noisy d1cbde5` exits 0
  (tree `b1c73cfc...`); `git rev-list --merges origin/optimal-noisy..d1cbde5`
  is empty; the range has exactly one commit, whose parent is `bb8baed`,
  an ancestor of the tip. The audited branch adds exactly the two files
  named at the start of this audit.

## Ledger

* **Question.** Independent audit of the X9'-word note at
  `d1cbde5`: are the separated and gap-marker refutations exact, is the
  bounded-ambiguity abstention at `L = 400` correct with the general case
  properly open, are the `X7'` `Q = 2` constants and (P-complete) half
  correct, is the composition delta right, and does the verifier run and
  merge cleanly into the newest tip?
* **Result.** Yes on all six items, with four non-blocking
  expository/definitional findings (F1 wrap fallback semantics in
  Theorem 4.1; F2 the `C_Q(2)` absorption is cited, not derived; F3 the
  inherited `X8'` open bullet is conservative at the tip; F4 the bounded
  length-stage minimizer convention `h >= L` versus `h >= L+1`, both in
  band). The mathematical mechanisms of Theorems 2.1, 3.1, 5.2 and 6.1
  check out; the separation and refutation verdicts are scoped to the named
  branch definitions.
* **Epistemic class.** Independent audit of someone else's research note;
  my own exact finite computations and independent re-derivations. Not a
  Lean result, not a peer-reviewed publication, not a new theorem.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*`
  comparator knows `B` not `h`; `t, u >= 3`; Definition P with Definition
  V; the audited source statements at their corrected scopes.
* **Evidence.** The audited note and verifier at `d1cbde5`; the context
  notes and audits of Sec. 0; my verifier `verify_506_x9word_audit.py`
  (`OK: 4050557`); the shipped verifier's `OK 41840`; `git merge-tree` and
  `git rev-list` at `e898e650`.
* **Failed approaches.** None of my attempted counter-checks produced a
  counterexample: the threshold dominance, the tolerance forcing, the
  `Q = 2` minimal constant and the `(C2)` extension all survived
  recomputation. The only unresolved point is F1, which is a definition
  question, not a failed computation.
* **Recommended next packet.** (i) State the wrap's fallback inventory
  explicitly (which source fallbacks abstain) and re-issue Theorems
  2.1/3.1/4.1 under it. (ii) A repaired separated/gap branch that
  suppresses fallback-length generation/recovery, with both (P-) halves.
  (iii) Bounded-ambiguity word-level analysis at `L > 400`, or a witness in
  the stated gap. (iv) `X7'` residual beyond `(C2)` at `Q = 2`.
* **Branch and commit.** `research/506-s49-x9waudit-20261212`, based on
  `origin/optimal-noisy` at `e898e650`; this audit note and its verifier
  are committed on the branch (signed).
