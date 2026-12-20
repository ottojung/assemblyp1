# Independent audit of `x10-o7-blind-506.md` (#506, milestone 2, leaf O7, E27): PASS with repairs R-O7BL-1--R-O7BL-3

Status: **independent audit review; PASS with repairs; O7 stays OPEN and E27
keeps its label; no milestone completion.** Session 50, 2026-12-20, branch
`research/506-s50-o7blindaudit-20261220`, based on
`origin/research/506-s50-o7blind-20261220` at `33c05e6f` with
`origin/optimal-noisy` merged in (already contained at that tip). I wrote
none of the audited material and reused none of its code: my independent
exact verifier is
[verify_506_x10_o7_blind_audit.py](verify_506_x10_o7_blind_audit.py)
(standard library and `fractions.Fraction` only, no randomness, no floating
point in any decision). Exactly `epsilon = 1/20`; no Lean.

Scope lock and benchmark:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and issue
#506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rate is considered.
This audit proves no general lower bound, closes no leaf and does not claim
milestone 2.

Labels: **PASS**, **PASS with repair**, **FAIL**; the repairs are
R-O7BL-1--R-O7BL-3, applied inline to the audited note with dated markers.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem FO-R: the pair's statement (fixed-order data) and the counting proof | **PASS** |
| 2 | Theorem Span-R: shape/offset/span definitions, Lemma Joint, the adaptive induction, the consequences, the scope | **PASS** |
| 3 | Theorem Marginal-q: statement and proof | **PASS with repair** R-O7BL-2 |
| 4 | The consequences: span-`R` checks retired, including for `X6'` (method class, not a lower bound) | **PASS** |
| 5 | What is not covered (aggregated spectrum, width `L`, LLR, joint classes, `5 <= L <= 31`) | **PASS** |
| 6 | The exact inequalities, censuses and read-law distances (5060 checks) | **PASS** |
| 7 | The failed approaches are recorded, not used | **PASS with repair** R-O7BL-3 |
| 8 | Scope: O7 OPEN, E27 label, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no axiom/sorry/admit | **PASS** |
| 9 | The verifier: rerun, non-vacuity, exact parsing, mutations | **PASS** |
| 10 | The O7 gap-map entry: accurate, labelled unaudited, no label upgraded | **PASS** |

AUDIT-STATUS: <<Independent audit `o7blindaudit-20261220` (2026-12-20), [x10-o7-blind-506-review.md](x10-o7-blind-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_blind_audit.py](verify_506_x10_o7_blind_audit.py), `OK (21242 exact checks)`, no shared code): overall **PASS with repairs** (R-O7BL-1--R-O7BL-3; O7 remains **OPEN**, E27 keeps its label): item 1 **PASS** (Theorem FO-R, its counting and the Bertrand interval; the pair is nonconstructive); item 2 **PASS** (Theorem Span-R, Lemma Joint, the adaptive induction and the span consequences); item 3 **PASS with repairs** (R-O7BL-2: `Pr_g[accept] <= 2^{-u-1}` is the wrong direction); item 4 **PASS** (method class, not a lower bound); item 5 **PASS** (uncovered list and `5 <= L <= 31` open); item 6 **PASS** (independent exact reproduction); item 7 **PASS with repairs** (R-O7BL-3: the class-count comparison is wrong; the chirality limit is confirmed); item 8 **PASS** (O7 OPEN, E27 label, no upgrade, milestone 2 not complete, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 9 **PASS** (rerun `OK (5060 exact checks)`, 20 s, 14 MB; 10 of 13 mutations killed, 3 weakened pins survived); item 10 **PASS** (the O7 text is accurate and labelled unaudited; `K4` is not polynomial, R-O7BL-1, but that sentence is in the note only).>>

## 1. What was audited, and how

The target is [x10-o7-blind-506.md](x10-o7-blind-506.md) (557 lines) at
`33c05e6f`, its verifier
[verify_506_x10_o7_blind.py](verify_506_x10_o7_blind.py) (5060 exact
checks), and the O7 entry of [m2-gap-map-506.md](m2-gap-map-506.md). The
signed commits are `5bc42047` (the packet) and `33c05e6f` (merge of
`origin/optimal-noisy`).

Read first on `origin/optimal-noisy`, at their stated scopes: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O7 and
E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md); rank 1 of
[m2-route-review2-506.md](m2-route-review2-506.md) §3.2 with
[m2-route-review2-506-audit.md](m2-route-review2-506-audit.md) (R-M2R2-1--5);
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) with
[x10-o7-sparse-506-review.md](x10-o7-sparse-506-review.md);
[x10-o7-w-506.md](x10-o7-w-506.md) with
[x10-o7-w-506-review.md](x10-o7-w-506-review.md);
[x10-o7-quant-506.md](x10-o7-quant-506.md) with
[x10-o7-quant-506-review.md](x10-o7-quant-506-review.md);
[x10-o7-mw-506.md](x10-o7-mw-506.md) with
[x10-o7-mw-506-review.md](x10-o7-mw-506-review.md);
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) with
[x10-o7-qpair-506-review.md](x10-o7-qpair-506-review.md);
[x10-o7-tq-506.md](x10-o7-tq-506.md) with
[x10-o7-tq-506-review.md](x10-o7-tq-506-review.md);
[x10-o7-m0-506.md](x10-o7-m0-506.md) with
[x10-o7-m0-506-review.md](x10-o7-m0-506-review.md);
[x10-o7-be-506.md](x10-o7-be-506.md) with
[x10-o7-be-506-review.md](x10-o7-be-506-review.md);
[x10-o7-sep-506.md](x10-o7-sep-506.md) with
[x10-o7-sep-506-review.md](x10-o7-sep-506-review.md);
[lemmaw-llt-506.md](lemmaw-llt-506.md), [lemmaw-saddle-506.md](lemmaw-saddle-506.md),
[lemmaw-multi-506.md](lemmaw-multi-506.md) and
[lemmaw-near-506.md](lemmaw-near-506.md) with their reviews; and the
[x10-o7-anti-506.md](x10-o7-anti-506.md) chain
([anti2](x10-o7-anti2-506.md), [anti3](x10-o7-anti3-506.md),
[anti4](x10-o7-anti4-506.md) - no review exists for anti4 -,
[anti5](x10-o7-anti5-506.md), [anti6](x10-o7-anti6-506.md),
[anti7](x10-o7-anti7-506.md)) with the reviews that exist. These are the
two-run pair, `(6.1)`, `(H-cov)`, `(M0)`/`(MW)` and `B_L`/`n_L` line of work;
nothing in them contradicts the target's claims, and the target uses them
only as context (it imports none of their conclusions into a proof).

The directly imported audited results were checked at their scopes:
Lemma Simple, Theorem Blind and Theorem Imp-F in
[lemmaw-select-506.md](lemmaw-select-506.md) (audited PASS with R1-R4 in
[lemmaw-select-506-review.md](lemmaw-select-506-review.md)); Theorem R and
Corollary R1 in [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 as
repaired and re-audited (PASS, item 1) in
[b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md); Definition P
and Definition V in
[composition3-promise-506.md](composition3-promise-506.md) §3.2.

My own verifier is independent: I wrote the blocks `[A]`-`[K]` from the
definitions, with a different structure (window distributions convolved per
start, a marginalisation routine for joint laws, an exact-binomial routine, an
exact integer `K4` comparison). It prints
`OK (21242 exact checks)` in about 19 s at 14 MB peak memory.

## 2. Item 1 - Theorem FO-R

**Statement.** For every `L >= 32` and `1 <= R <= L` with
`2^{L-1} >= L + (L-1) N_tot(R,L)`, there are a prime
`h in (2^{L-2}, 2^{L-1})` and same-length words `S, g` in `C_506(L)`, in
distinct rotation classes, with all order-`<= R` profiles equal and
`q_S != q_g`. This is the `R = 4` theorem of
[lemmaw-select-506.md](lemmaw-select-506.md) with `R` general. I checked the
statement against the fixed-order data it claims: `N_tot(R,L)` counts exactly
the DNA coordinates `(J,p)` at normalised shapes of order `<= R` (my block
`[A]`, brute-force shape enumeration for `L = 2..9`, all `R`), and at `R = 4`
the hypothesis holds for every `L >= 32`, so the theorem indeed contains
Theorem Blind.

**The pair is not explicit.** The protocol's phrase "the explicit pair" does
not apply: the pair is produced by a pigeonhole over favourable rotation
classes and is not exhibited (the note says so in §0). What can be checked is
its stated property (equal profiles, class membership, distinct classes,
different read laws) and the counting that produces it; no explicit order-`>= 4`
pair is known in these notes.

**Proof, line by line.**
- *Window collisions.* For prime `h > L-1` and `i != j` in `Z_h`, the
  equations `X_{i+k} = X_{j+k}`, `k = 0..L-2`, are `L-1` distinct edges of the
  single `h`-cycle `t -> t+d`, `d = j-i`; each is a forest edge, so exactly
  `4^{h-(L-1)}` words satisfy them. Correct (block `[C]` is consistent: a
  prime exists in the interval by trial division for `L = 8..32`, and
  `h(h-1) < 4^{L-1}`).
- *Union bound.* The fraction with a repeated `(L-1)`-window is at most
  `C(h,2) 4^{-(L-1)} < 1/2` when `h < 2^{L-1}`, since `h(h-1) < h^2 <
  4^{L-1}`. Correct.
- *Classes.* Each good word is primitive and in class (Lemma Simple), so it
  contributes `h` representatives: `> 4^h/(2h)` favourable classes. Correct.
- *Pigeonhole.* The profile vector has `N_tot` entries each in
  `{0,1/h,...,1}`, so at most `(h+1)^{N_tot}` vectors. With `h+1 <= 2^{L-1}`,
  `2h < 2^L` and `2h >= 2^{L-1}+2`,
  `2h (h+1)^{N_tot} < 2^{L+(L-1)N_tot} <= 2^{2^{L-1}+2} <= 4^h`, where the
  middle step is the hypothesis. I rechecked the strict steps: the first is
  strict (`2h < 2^L`), the last is `2^{L-1}+2 <= 2h`. Correct.
- *Read laws.* Distinct classes in `C_506(L)` have `D_L(S) != D_L(g)`
  (singleton fibre = rotation class), and `q = (1/h) sum_W D_L(.)[W]
  K^{tensor L}(.|W)` with `K^{tensor L}` invertible (`K = (1/60)(56 I + J)`,
  eigenvalues `1` and `14/15`). Correct; my block `[H]` checks `K M = I` with
  `M = 15/14 I - 1/56 J` and `det K = (14/15)^3`.

**The `R = floor(L/8)` chain.** Lemma N (`N_tot <= R 93^R`) uses
unimodality with `R <= (L-1)/2`, `C(L,R) <= (eL/R)^R`, `L <= 8R+7` and
`R >= 16`; Lemma T uses `93^8 < 2^53`, the monotone step
`2^{11} (L/(L+1))^{128} > 1` from `L = 128`, and the base
`2^{1472} >= 2^{896}`. Every step is correct, and I recomputed the exact
hypothesis for every `L in [128,4000]` with my own incremental code (block
`[B]`). The exact order edge `10, 21, 43, 86, 173` at
`L = 64, 128, 256, 512, 1024` is reproduced (the last two behind `--long`).
The note labels the edge "computed only": correct, it is not used in a proof.

No gap found. Verdict **PASS**.

## 3. Item 2 - Theorem Span-R

**Definitions.** A shape is `J subset [0,L-1]` with `0 in J` (normalised;
counts are shift-invariant), a coordinate is `(J,p)`, and the span of a
coordinate set `X` is `|U(X)|`, the number of offsets in `union_{(J,p) in X}
J`. Note that this is the number of offsets, not the interval width
`max U - min U + 1` used as "span" in
[psound-lag-506.md](psound-lag-506.md); the two differ at `U = {0,2}`, and
`|U|` is the right notion here because Lemma Joint only needs the profile at
the positions `U`, whose size is `|U|`. The theorem's hypothesis is stated
with `|U| <= R`, so the definitions are consistent.

**Lemma Joint.** For a finite coordinate set `X`, one read's indicator vector
is a function of `Y|_U`, `U = U(X)`; the clean law of `Y|_U` is
`counts_U(x)/h = P^U_x`, the noise is `K^{tensor |U|}` per position, and `n`
reads are iid. So the joint law of the counts is a function of `P^U_x`. This
is correct, and it is the whole mechanism: I verified the instance at the
`L = 4` pair numerically (block `[E]`): for every `U` with `|U| <= 2` the
joint law of the read restricted to `U` is equal for `S` and `g`, while some
`U` with `|U| = 3` and the full window differ.

**The induction.** Conditioned on the private coins, the base case is Lemma
Joint at `U_1`; the step uses that `x_{t+1}` is a function of the transcript
so far, and that the conditional law of the new count given the past is
determined by the joint law at `U_{t+1}`, which agrees because
`|U_{t+1}| <= R` and Theorem FO-R matches every shape of order `<= R`.
This is a valid finite induction on the transcript length, and the output is
a function of the transcript. The hypothesis is checked on every run, so an
adaptive `U` is covered. Correct.

**Consequences.** A single shape `J` has `U = J`; `q` coordinates of order
`<= r` have `|U| <= 1 + q(r-1)` (each normalised shape adds at most `r-1`
new offsets beyond `0`), which I verified exhaustively for small `L, r, q`
(block `[D]`, maximum `min(L, 1+q(r-1))`, attained). Corollary Span-Cert is
the right use of Definition P: `(P-complete)` at `g in H_q` transfers to
truth `S` by Span-R, the returned verified word is a rotation of `g` and not
of `S`, and `n >= C_0 N*` is exactly the range where `(P-sound)` is
required, so `(P-sound)` fails. The scope is honest: it is a statement about
span-`R` checks, not about all checks, and it does not touch the aggregated
spectrum, the width-`L` statistics, the LLR or joint statistics over `> R`
offsets.

No gap found. Verdict **PASS**.

## 4. Item 3 - Theorem Marginal-q

**The statement is wrong as written (R-O7BL-2).** It concluded
`Pr_g[accept] <= 2^{-u-1}`. Under truth `g` the batch-2 average has mean
`pred_x(g)` exactly, so the per-coordinate threshold bound gives acceptance
probability at least `1 - 2^{-u-1}`, not at most `2^{-u-1}`; the same holds
under `S` because `P^J_S = P^J_g`. The proof in the note already says
"under each" and computes `1 - q(2^{-u-1}/q)`, so the statement contradicted
its own proof. The correct conclusion is `Pr_S[accept] >= 1 - 2^{-u-1}`
(and the same under `g`), which contradicts `(P-sound)` against `g` at truth
`S` (that needs `Pr_S[accept] <= 2^{-u-1}`). I verified this on an exact
instance (block `[I]`): at the `L = 4` pair with `n2 = 20`, `u = 3`, `q = 2`
and two coordinates, the means agree exactly, the thresholds are exact
binomial tails, and the acceptance probability is `>= 15/16 > 1/16`, so the
displayed `<=` inequality is false. I repaired the statement in §0 and §3.3
and added the remark to the proof; the proof itself needed no change.

Everything else in the theorem is correct: the selection rule is arbitrary,
the thresholds are per-coordinate, the argument conditions on batch 1, and
it is exactly Theorem Imp-F with general `r`. Verdict **PASS with repair**
R-O7BL-2.

## 5. Item 4 - the consequences

The retirement is correctly scoped as a **method class**: §6 says "This is a
family obstruction, not a lower bound for O7", and the ledger says "no
general word-RAM lower bound". What is retired is fixed-order checks whose query union is at most
`floor(L/8)` offsets; for every fixed `(r,q)` such checks exist at every
`L >= max(128, 8(q(r-1)+1))`. The `X6'` sentence is conditional: a span-`R`
check that is `(P-complete)` on `H_6` cannot supply `(P-sound)`, and both pair
words lie in `H_6` for large `L` because `h > 2^{L-2}` and `K4 < 2^{L-2}`
(R-O7BL-1: `K4` is `2^{Theta(L)}`, not polynomial, but `K4 <= 2^{5L/8} L <
2^{L-2}` for `L >= 56`; my block `[J]` checks the exact comparison for
`L = 8..200`, failing exactly at `L = 8..12`). It is not a claim that `X6'`
is refuted. Verdict **PASS**.

## 6. Item 5 - what is not covered

The note lists as **not covered**: the aggregated `r`-mer spectrum over all
positions (union `L`), the width-`L` studentised statistics, full-window
likelihood ratios, joint statistics across more than `R` offsets, and it says
of them "nothing is proved here" and "Nothing here refutes them". The
`5 <= L <= 31` injectivity range is labelled **open** in the §5 table with
finite binary evidence only (`h <= 20`, `L = 5..12`, audited in
[lemmaw4-506.md](lemmaw4-506.md) §3), and `L <= 4` is the audited Theorem L4D. No general lower
bound is claimed anywhere: §6 and the ledger both say so, and the strongest
negative words are "retired as a supplier of `(P-sound)`" for the span-`R`
family. Verdict **PASS**.

## 7. Item 6 - the exact inequalities, censuses and read-law distances

The target verifier prints `OK (5060 exact checks)` (rerun here: 20 s, 13.9 MB
peak). I reproduced a representative part independently (my verifier, blocks
labelled below):
- the counting hypothesis at `R = floor(L/8)` for every `L in [128,4000]`,
  the `93^R` chain at sample points, the exact order edge (`[B]`);
- the toy pigeonhole at `L = 16, R = 2` at **every** `h` in
  `(2^{14}, 2^{15})`, not only the endpoints (`[C]`);
- the exact union maximum `min(L, 1+q(r-1))` (`[D]`);
- the `L = 4` order-2 pair `AACACC`/`AACCAC`: all order-`<= 2` profiles
  equal, both 4-spectra singleton fibres by exhaustive enumeration of
  `4^6` words, distinct 4-spectra, exact read-law
  `TV = 85064/151875`, and the span-2 blindness instance (`[E]`);
- the `L = 3` boundary example `AACC`/`ACAC`: order-1 profiles equal,
  single-coordinate joints equal, `Pr[AA at {0,2}] = 19/1200` versus
  `65/144`, joint `TV = 196/225` (`[F]`);
- the reversal identity `q_{rev w}(y) = q_w(rev y)`, and `q_{rev w} != q_w`
  for chiral `w` (`[G]`);
- `K M = I`, `det K = (14/15)^3`, and at `L = 2`, `h = 3..5` the read law and
  `D_2` define the same partition, singleton fibres being rotation classes
  (`[H]`).

Every pinned fraction reproduced exactly. Verdict **PASS**.

## 8. Item 7 - the failed approaches

- **The class-count comparison is wrong (R-O7BL-3).** The note said the
  sketch space `(L+1)^{N_tot}` is far larger than the `2^{Theta(L)}`
  classes. The class count is `> 4^h/(2h) = 2^{Theta(2^L)}` (huge, since
  `h = Theta(2^L)`), and at span `R` the profile-vector space
  `(h+1)^{N_tot}` is the smaller side - that is exactly why the pigeonhole
  succeeds. I replaced the sentence by the correct statement that no
  pigeonhole is available for the joint law, keeping the honest conclusion
  that the span restriction is where the counting stops. My block `[E]`
  witnesses the gap: the order-2 pair has equal span-2 joint laws but
  different 3-offset joint laws and different full-window laws.
- **Extending reversal invariance to non-invariant statistics** is correctly
  recorded as a failure: `q_{rev w} != q_w` for chiral `w`. For `w = AACG`,
  `L = 3` I checked the identity `q_{rev w}(y) = q_w(rev y)` and that the
  laws differ; for reversal-symmetric `w` (e.g. `AACC`, whose reversal is a
  rotation) they coincide. This matches
  [b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md) §5.
- **Profile equality alone cannot give joint-law blindness** is correctly
  recorded and the exact boundary example in §4 is right (`[G]` above).

The failed approaches are recorded, not used: no proof in the note relies on
them. Verdict **PASS with repair** R-O7BL-3.

## 9. Item 8 - scope

O7 stays **OPEN** (§0, §6, ledger) and E27 keeps its label; no other leaf is
upgraded; milestone 2 is not claimed complete; exactly `epsilon = 1/20`; no
axiom, `sorry` or `admit` (there is no Lean in the note). No merged statement
is contradicted: the note generalises the audited order-4 theorem, agrees
with the audited Corollary R1 and with the `L <= 4` injectivity theorem, and
says nothing against the `5 <= L <= 31` open range or the two-run pair
results. The "order must grow at least linearly" reading is a consequence of
the proved `R = floor(L/8)` blindness, not a lower bound. Verdict **PASS**.

## 10. Item 9 - the verifier

- **Rerun:** `python3 docs/research/verify_506_x10_o7_blind.py` prints
  `OK (5060 exact checks)` in 20.0 s at 13.9 MB peak RSS (the note and entry
  say "about 25 s, under 1.5 GB"; the measured time is a little lower, the
  memory bound holds by a wide margin).
- **Non-vacuity:** the checks are substantive - the `[128,4000]` sweep really
  recomputes `N_tot`, `[F]` exhausts `4^6` words and computes the exact read
  law, `[I]` compares two exact partitions, and `[J]` contains real mutation
  pins.
- **Exact parsing:** every numeric claim of the note appears in the verifier
  as the exact value computed (e.g. `85064/151875`, `196/225`, `19/1200`,
  `65/144`, the edge tuple `10, 21, 43, 86, 173`), not as a substring or a
  relaxed inequality.
- **Further mutations (including statement-level ones):** I copied the
  verifier to a scratch directory (the repository copy is untouched) and
  applied 13 one-change mutations. **10 were killed:** the order-2 TV value,
  the `L = 1024` edge, the `R = L/8` sweep, `93^8 < 2^53`, the
  `N_tot(10,6)` identity, the union formula `1+q(r-1)`, the `19/1200`
  probability, the `196/225` joint TV, the `K` inverse entry, and the
  "hypothesis fails at `L = 128, R = 32`" informative pin. **3 survived**,
  all weakenings, not wrong pins: dropping the failure half of a mutation
  pin, restricting the `h = 3..5` partition check to `h = 3`, and replacing
  the exact TV by `tv > 0`. This is the usual limit of mutation testing: the
  verifier cannot detect its own removed coverage. Recorded, not a defect of
  the shipped checks.

Verdict **PASS**.

## 11. Item 10 - the gap-map update

The O7 entry text was compared with the note: the `R = 4 -> R` extension, the
`R = floor(L/8)` corollary at `L >= 128`, the "order must grow at least
linearly" sentence, the Span-R description, the `X6'` remark, the
`F_A(q)` comparison, the uncovered list, and the closing "Not a lower
bound; no new `L` decided; O7 remains OPEN; E27 keeps its label" are all
accurate. It is labelled "(2026-12-20, `o7blind` packet; unaudited)" and
upgrades no label (the tree's O7/E27 labels are unchanged). One detail: the
entry does not repeat the incorrect polynomial-`K4` sentence, so R-O7BL-1
does not change it; the "both pair words are in `H_6` for all sufficiently
large `L`" claim is true. I added the AUDIT-STATUS quote below it. Verdict
**PASS**.

## 12. Repairs

| Repair | Location | Content |
|---|---|---|
| R-O7BL-1 | note §0 (dense branch) and §3.3 (`X6'`) | `K4` is not polynomial in `L`: `K = ceil(L sqrt(V^L)) = 2^{Theta(L)}` since `1 < V < 2`, hence `K4 = 2^{Theta(L)}`. The containment `2^{L-2} >= K4` still holds for all sufficiently large `L`: `K <= L 2^{L/2}+1` gives `K4 <= 2^{5L/8} L` for `L >= 56`, and `2^{5L/8} L < 2^{L-2}` for `L >= 40` (exact check, `L = 8..200`: it fails exactly at `L = 8..12`). |
| R-O7BL-2 | note §0 and §3.3, Theorem Marginal-q, and its proof | The displayed conclusion `Pr_g[accept] <= 2^{-u-1}` is the wrong direction. The proof gives `Pr_x[accept] >= 1 - 2^{-u-1}` for `x = S` and `x = g`; this contradicts soundness against `g` at truth `S`, which needs `Pr_S[accept] <= 2^{-u-1}`. |
| R-O7BL-3 | note §8, failed approaches | The comparison `(L+1)^{N_tot}` versus `2^{Theta(L)}` classes is wrong: the class count is `2^{Theta(2^L)}`, and at span `R` the profile space is the smaller side. Replaced by: no pigeonhole is available for the joint law of the whole order-`R` vector. |

All three are applied inline in [x10-o7-blind-506.md](x10-o7-blind-506.md)
with dated markers; the status line now points to this review.

## 13. Verifier

`python3 docs/research/verify_506_x10_o7_blind_audit.py` prints
`OK (21242 exact checks)` in about 19 s at 14 MB peak memory; `--long` adds
the `L = 512, 1024` order edges and the `h = 5` read-law partition. Standard
library only, integers and `Fraction`s only, no randomness, no floating point
in any decision, no code shared with any other 506 verifier.

## 14. Ledger

**Question.** At exactly `epsilon = 1/20`, is
[x10-o7-blind-506.md](x10-o7-blind-506.md) correct as a research note: general
fixed-order blindness `R <= floor(L/8)` with the exact counting hypothesis,
span-blind adaptive checks, the per-coordinate companion, the boundary, the
scope, the failed approaches and the O7 entry?

**Result.** Yes, with three repairs. Theorem FO-R (counting and read-law
argument), Theorem Span-R (Lemma Joint, adaptive induction, consequences,
Span-Cert), the `R = floor(L/8)` chain and the exact edge, the boundary
example, the open range and the scope all check out. Repaired: the
polynomial-`K4` sentence (R-O7BL-1; the containment survives), Theorem
Marginal-q's displayed conclusion (R-O7BL-2; the proof was already right),
and the failed-approach class-count comparison (R-O7BL-3). O7 stays **OPEN**;
E27 keeps its label; no leaf is upgraded; milestone 2 is not complete.

**Epistemic class.** Audit (proof reading plus independent exact finite
computation). No new theorem; the repairs are statement corrections.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; Definition P/V;
`C_506`; the imported audited results at their stated scopes.

**Evidence.** This review; [x10-o7-blind-506.md](x10-o7-blind-506.md);
[verify_506_x10_o7_blind_audit.py](verify_506_x10_o7_blind_audit.py)
(`OK (21242 exact checks)`); [verify_506_x10_o7_blind.py](verify_506_x10_o7_blind.py)
(`OK (5060 exact checks)`); the notes and reviews of §1.

**Failed approaches.** (i) Trying to pin the joint law of the whole
order-`R` vector by the profile pigeonhole: the profile count does not control
the joint law (R-O7BL-3). (ii) Reading `Pr_g[accept] <= 2^{-u-1}` as the
conclusion of the per-coordinate argument: the argument gives the opposite
inequality (R-O7BL-2). (iii) Treating `K4` as polynomial: it is
`2^{Theta(L)}` (R-O7BL-1).

**Recommended next packet.** Decide whether an aggregated spectrum statistic
separates the FO-R pair (the note's §6 (ii)), or construct an explicit blind
pair (de Bruijn/BEST counting) so the pair becomes a usable test instance;
the `5 <= L <= 31` injectivity range stays separate.

**Branch and commit.** `research/506-s50-o7blindaudit-20261220`, based on
`33c05e6f` (target) with `origin/optimal-noisy` merged; this review, the
independent verifier, the repairs and the O7 AUDIT-STATUS are committed
there (signed), and the branch is pushed to origin. Not merged into
`optimal-noisy` or `main`.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O7BL-1--R-O7BL-3 (applied on this audit branch); the counting, the span-blindness theorem and the scope are correct, and O7 stays **OPEN** with E27 keeping its label.
