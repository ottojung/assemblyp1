# X10 O7 M1 audit: the pair form `(M1) => (M0)` at `[40000,46000]` after the dense-regime attempt

Status: **independent audit; PASS with repairs R-O7M1-1--R-O7M1-7
(2026-12-19), applied to the note, its verifier docstring and the gap-map
paragraph.** Session 50, 2026-12-19, branch
`research/506-s50-o7m1audit-20261219`, based on
`origin/research/506-s50-o7m1-20261219` (`d8072af1`, the merge of
`origin/optimal-noisy`) with `origin/optimal-noisy` (`fc001417`) merged in.
Exactly `epsilon = 1/20`; no Lean. O7 stays **OPEN** and E27 keeps its
label; no leaf is upgraded and milestone 2 is not claimed complete.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Read first on `origin/optimal-noisy`, in repaired form only: the scope
lock; the O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) (R-O7PQ-1--5),
[x10-o7-tq-506.md](x10-o7-tq-506.md) (R-O7TQ-4--8),
[x10-o7-m0-506.md](x10-o7-m0-506.md) (R-O7M0-1--8),
[x10-o7-quant-506.md](x10-o7-quant-506.md) (R-O7Q-1--7),
[x10-o7-be-506.md](x10-o7-be-506.md) (R-O7BE-1--4),
[x10-o7-dense-506.md](x10-o7-dense-506.md) (R-O7D-1--5),
[x10-o7-mw-506.md](x10-o7-mw-506.md) (R-O7MW-1--6),
[x10-o7-w-506.md](x10-o7-w-506.md) (R-O7W-1--7, R-O7WF-1--3),
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) (R-O7SP-1--10),
[x10-o7-anti7-506.md](x10-o7-anti7-506.md) (R-O7A7-1--14), and
[lemmaw-llt-506.md](lemmaw-llt-506.md),
[lemmaw-saddle-506.md](lemmaw-saddle-506.md),
[lemmaw-multi-506.md](lemmaw-multi-506.md),
[lemmaw-near-506.md](lemmaw-near-506.md) with their reviews.

## 0. Provenance, target and tools

**Target.** `origin/research/506-s50-o7m1-20261219` at `d8072af1`, the
merge of the note commit `8d4b713b` into the line after
`origin/optimal-noisy`. Both commits carry a `gpgsig` header and the author
and committer are Otto Jung <otto.jung@vauplace.com>; the local keyring
cannot validate the signature (it shows `U` for the target and for every
merged commit alike), so this audit checks presence and attribution, not
the cryptographic signature. The target contains three files: the note
[x10-o7-m1-506.md](x10-o7-m1-506.md), its verifier
[verify_506_x10_o7_m1.py](verify_506_x10_o7_m1.py), and one O7 paragraph
in the gap map.

**Target verifier, rerun.** `python3 docs/research/verify_506_x10_o7_m1.py`
prints `OK (17974 exact checks)` in about 50 s at 24 MB peak RSS (also
under `ulimit -v 1500000`). The default run and `--quick` are identical in
effect: `parse_pins` finds no `TABLE-BEGIN` in the note and returns
`None`, so no pin check is made (the note says this; the verifier's
docstring does not - R-O7M1-3).

**My verifier.** [verify_506_x10_o7_m1_audit.py](verify_506_x10_o7_m1_audit.py)
shares no code with the target verifier or with any other 506 verifier.
Standard library only; integers and exact rational pairs; no randomness;
no floating point in any decision; no substring tests. It recomputes, by
routes of its own:

- [A] the setting pins and the inert upper box side on `[40000,46000]`
  (the block argument, maximum at `L = 45999`, checked exactly there);
- [B] Lemma M1-1 against the direct binomial formula for `L = 2,3,4,5,7,
  10,13`, **every** `d <= L` (the target verifier checks only `d <= 2`),
  the integrality of `w_k`, and the no-truncation identities against the
  full pmf;
- [C] the four window profiles by direct circular enumeration, both
  truths, `L = 2..24`, against the tables the target verifier states, and
  the qpair window identities `p_g(A^L) - p_S(A^L) = 1/m`,
  `p_S(C A^{L-2} C) = 0`, `p_g(C A^{L-2} C) = 1/m`;
- [D] rational `Phi` brackets from the alternating integral with an
  explicit remainder and Machin's pi (a different route from the target's
  fixed `K_PI` brackets), the two `L`-independent chain constants, and
  `pi in [3.14159, 3.141593]`;
- [E] at `L = 40000`: `T_L` (against `P_0(K+1)` by the direct binomial
  formula), the exact far-tail means and variances from the untruncated
  closed forms (a different normalization from the target's `w`
  recurrence), the mean-shift barrier (exactly `0` there), the valid
  third-moment bound `4 C1/sqrt(V n)` (which exceeds `1/50`), and the
  target verifier's third-moment expression (which does not);
- [F] at `L = 5000`: `V > 0`, `V <= 2`, `|mu| <= T_L` and the
  third-moment expression;
- [G] the mean-shift barrier at small `L` from the full pmf: `>= 3/8` at
  `L = 400` and `< 3/8` at the exception values `398, 420, 465, 487, 509`;
- [H] the `(M1)` certificate of m0 Theorem M0-6 at `L = 40000` (a spot
  check of the imported theorem, not of a new claim);
- [M] mutations of my own parameters, each killed by a named check.

`python3 verify_506_x10_o7_m1_audit.py` prints `OK (27118 exact checks)`
in about 61 s at 31 MB peak RSS; `--long` adds `L = 46000` (`OK (54765)`);
`--mutations` adds block [M] (`OK (36412)`). All runs are far below the
1.5 GB memory limit and the 20 minute default runtime.

**Mutation run on the target verifier.** I ran 22 textual mutants of
[verify_506_x10_o7_m1.py](verify_506_x10_o7_m1.py) (constant changes and
statement-level weakenings/deletions), each through all of its blocks.
9 are killed and 13 survive; the survivors and what they mean are in
item 7 below.

AUDIT-STATUS: <<Independent audit `o7m1audit-20261219` (2026-12-19), [x10-o7-m1-506-review.md](x10-o7-m1-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_m1_audit.py](verify_506_x10_o7_m1_audit.py), 27118 exact checks default (54765 with --long), no shared code, about 61 s at 31 MB peak, under 1.5 GB): overall **PASS with repairs** (R-O7M1-1--R-O7M1-7; O7 remains OPEN, E27 keeps its label): item 1 **PASS with repairs** (the status is accurate - the pair form is neither proved nor refuted on [40000,46000], no new L is decided, Lemma W and O7 stay OPEN, no milestone completion - but the packet verifier's docstring claimed the opposite, "Decides (6.1) ... NEGATIVELY ... (Theorem M1-4)", repaired R-O7M1-3); item 2 **PASS with repairs** (the third-moment obstruction is real and recorded as an obstruction, not a proof: at L = 40000 the target verifier's expression holds with squared ratio 0.9807, while the available be-note moment bound 2 f/sigma_1 gives 1.58 times it, i.e. the term already exceeds 1/50; at L = 46000 even the target expression is 21 times the bound; the note's display `rho_1 <= 2 f sigma^{-2}` and its growth sentence were wrong - R-O7M1-1/R-O7M1-2); item 3 **PASS with repairs** (the seven dense L, the [4,600]\\{465}, [601,640] and 5000 sweep and the fourteen mean-shift exceptions are correctly attributed; the barrier is a [4,600] computation - R-O7M1-6); item 4 **PASS** (stationarity is only a recommendation; no proof of (MW) is attempted and nothing unproved is stated as proved); item 5 **PASS with repairs** (every exact computation in the note is reproduced, except the L = 40000 term as stated, which is R-O7M1-1; every open item is labelled open); item 6 **PASS** (O7 OPEN, E27 keeps its label, no leaf upgraded, milestone 2 not complete, no merged statement contradicted, exactly epsilon = 1/20, no axiom/sorry/admit); item 7 **PASS with repairs** (the target verifier reruns OK (17974) at 24 MB; 22 mutations tried, 9 killed, 13 survived, including C1 -> 1/2, five chain constants, V <= 2 -> V <= 200 and four check deletions; exact field parsing exists but the note has no pin table, so the [E]/[F] pin machinery is dead code - R-O7M1-3/R-O7M1-4); item 8 **PASS with repairs** (the paragraph is accurate except the recurrence's last term L+d-k+1, which is L-k+1 - R-O7M1-5 - it is labelled unaudited and upgrades no label)>>

## Summary of verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | The claimed status | **PASS with repairs** (R-O7M1-2, R-O7M1-3) |
| 2 | The four-coordinate chain attempt in the dense regime | **PASS with repairs** (R-O7M1-1, R-O7M1-2) |
| 3 | The be certificate failure and the mean-shift barrier | **PASS with repairs** (R-O7M1-6) |
| 4 | The stationarity recommendation | **PASS** |
| 5 | Exact computations reproduced; open items labelled | **PASS with repairs** (R-O7M1-1) |
| 6 | Scope | **PASS** |
| 7 | The verifier | **PASS with repairs** (R-O7M1-3, R-O7M1-4) |
| 8 | The gap-map update | **PASS with repairs** (R-O7M1-5) |

## 1. Item 1: the claimed status -- PASS with repairs (R-O7M1-2, R-O7M1-3)

Every status sentence of the note is accurate against the repaired sources:

- "does not prove or refute the pair form there": qpair Theorem 3.4 gives
  only that `(MW)` is sufficient (R-O7PQ-2, not equivalent), and no box
  witness is known; the m0 note's Corollary M0-7 is withdrawn (R-O7M0-8)
  and `(6.1)` on `[40000,46000]` is **open**.
- "does not decide `(6.1)` at any new `L`": the only decision on the
  interval would need `(M1) => (M0)`, which is exactly what is missing.
- "Lemma W and O7 stay OPEN; E27 keeps its label; no milestone completion":
  matches the gap map and the scope lock.

The proved `(M1)` on the interval (m0 Theorem M0-6) is never turned into a
decision: it is quoted as `(M1)` only, and the ledger repeats "Not decided".
I checked the whole note for decision language (`decid`, `hence`,
`therefore`, `proves`) and the only remaining occurrences are conditional
goals ("so that the proved `(M1)` decides `(6.1)` there" inside the
Question, and "proves `(6.1)` false at a given `L` when its Berry-Esseen
error is small enough").

Two overclaims remain, both repaired:

- **R-O7M1-2:** "the exact multi-coordinate error grows with `L`" is not
  established - the runs were killed and no number survives - and the
  anti7 comparison is misdescribed (see item 2).
- **R-O7M1-3:** the docstring of the packet verifier says it "Decides
  `(6.1)` at the two-run pair NEGATIVELY on the interval `[40000,46000]`
  by the four-coordinate Berry-Esseen chain of the note (Theorem M1-4)".
  There is no Theorem M1-4 in the note (only Lemma M1-1), no chain run on
  the interval, and no decision. The docstring also says "[E] the chain at
  pinned `L`, with the note's pin table parsed exactly", while the note
  has no pin table and `parse_pins` returns `None`.

## 2. Item 2: the four-coordinate chain attempt -- PASS with repairs (R-O7M1-1, R-O7M1-2)

**The obstruction is correctly identified and recorded as an obstruction.**
The note says: "The exact-margin evaluation over the interval was not
completed: the big-integer runs were killed by memory pressure several
times, and no interval certificate is claimed." The killed runs are not
used as evidence for the pair form: they appear only under "open;
attempted, not completed" and in Failed approaches. The be note records the
same kind of memory kill at `L = 40000` (twice), so the process fact is
consistent with the earlier packet.

**The third-moment numbers are wrong (R-O7M1-1).** The note says "At
`L = 40000` the exact one-coordinate third-moment term already sits at the
boundary `1/50` with the available moment bounds (`rho_1 <= 2 f
sigma^{-2}` and the exact `T_L`, `V`)". The be note's exact step is
`rho_x = E|F_w-mu_x|^3 <= 2 f sigma_x^2` with `f = eta_L`, which after
normalisation is `rho_1 <= 2 f/sigma_1` (equivalently `2/sqrt(V)`), not
`2 f sigma^{-2}`. My verifier [E] computes at `L = 40000`, exactly:

- `T_L = 3.4355...e-22` (equal to `P_0(K+1)`, direct binomial);
- `V_{A^L}(S) = 2.76...e-22`, `V_{A^L}(g)` equal to it to nine digits;
- with the available bound `2/sqrt(V)`, the term
  `2 C1 rho_1/sqrt(n)` is `sqrt(2.4878) = 1.577` times `1/50`, i.e. it
  **exceeds** `1/50` (`0.0316...`);
- the target verifier's expression `(2 C1 (101/100) T)^2 * 2500 <= V^3 n`
  is `0.9807` of `1/50` in squared terms (term `0.0198...`), and it rests
  on `rho_1 <= (101/100) T/V^{3/2}`, which is *smaller* than the
  available bound `2/sqrt(V)` and hence not justified by it;
- at `L = 46000` the target expression is `451` times the bound in
  squared terms (term about `0.42`), so even it fails at the top of the
  interval (checked with `--long`).

So the obstruction is real and, if anything, stronger than stated: with the
available moment bound the one-coordinate third-moment term alone already
exceeds the whole `1/50` allowance at `L = 40000`. The target verifier
checks the sharper expression only incidentally, inside the mutation block
at `L = 40000`.

**R-O7M1-2:** "the exact multi-coordinate error grows with `L`" is an
unverified assertion (no run produced a number), and anti7 Theorem 2 is not
about "a different four-coordinate bound": it is about the same four
windows `A^L, C A^{L-2} C, C A^{L-1}, A^{L-1} C` (anti6 Theorem A, which
applies anti5 Theorem 1 pairwise) and proves the error lower bound
`(1/27)/sqrt(T_L n_L) >= 1/8` for every `L >= 80000` - a statement about
large `L`, not about growth on `[40000,46000]`. The note now says only what
is proved.

## 3. Item 3: the be certificate and the mean-shift barrier -- PASS with repairs (R-O7M1-6)

- **The seven dense `L`.** The dense note runs the be certificate
  (Theorem D-CERT = be Theorem CERT with R-O7BE-1) at
  `L in {40000, 41000, 42000, 43000, 44000, 45000, 46000}` and fails at
  every window type, with `d <= 0` and `eps` above the margin
  ([x10-o7-dense-506-review.md](x10-o7-dense-506-review.md), R-O7D-1--5;
  Table 1 of the dense note). The m1 note's attribution and its
  "A failed certificate is not a failure of `(MW)`" are correct.
- **The be sweep.** `(MW)` is proved at `n = n_L` for every `L in [4,600]`
  with `L != 465`, at `[601,640]` and at `L = 5000` (be Corollary SWEEP
  with R-O7BE-1/R-O7BE-3 and §6 "Beyond the sweep").
- **The fourteen exceptions.** qpair Theorem 4.3 (audited, item 4 PASS)
  computes `E = {398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553,
  554, 575, 576}` where the mean-shift lower bound is below `3/8`; at every
  other `L in [4,600]` it is `>= 3/8`, hence `(M1)` is false there. My
  verifier [G] independently finds the bound `>= 3/8` at `L = 400` and
  `< 3/8` at `398, 420, 465, 487, 509` from the full pmf and Lemma 4.1.

**R-O7M1-6:** the Failed-approaches sentence "gives `(M1)` false only
outside the fourteen exceptions, so it cannot decide the pair form at
`[40000,46000]`" is narrowed: the barrier is a computation on `[4,600]`
and says nothing at `[40000,46000]` (where `(M1)` is in fact proved, m0
Theorem M0-6, so the barrier's inequality cannot hold there for every
coupling).

## 4. Item 4: the stationarity recommendation -- PASS

The only occurrence of stationarity is in Recommended next packet: "or a
direct proof of `(MW)` at the pair from the stationarity of `(A(w_j))_j`
under `S`." It is a recommendation, not an attempted proof: no lemma, no
computation and no claim about it appears in the note, and the ledger keeps
`(MW)` open. Nothing unproved is stated as proved. (Whether stationarity
is a true property of that family is not claimed and is not needed for this
verdict; a future packet would have to state it precisely.)

## 5. Item 5: exact computations and open labels -- PASS with repairs (R-O7M1-1)

I enumerated every numeric claim of the note and matched it to a verifier
check: `n_L` and `K_L` (block [A]), the inert upper side ([A]), Lemma M1-1
and its integrality ([B]), the four profiles ([C]), the two `Phi` constants
([D]), the `L = 5000` chain data `V > 0`, `V <= 2`, `|mu_x| <= T_L eta_L`,
third-moment term ([E]/[F]), and `T_L <= 1/1000` (inside the chain data).

Two items are not reproduced as stated, both under R-O7M1-1/R-O7M1-2:
the `L = 40000` third-moment term (the note's displayed moment bound is not
the one the verifier uses, and the available bound exceeds `1/50`), and the
"multi-coordinate error grows with `L`" sentence (no computation).

The open items are labelled open and the labels match the definitions:
`(MW)`, the pair form, `(M0)`, `(6.1)` for `L >= 601`, `(H-cov)` in
general, Lemma W, O7; `(H-cov)` is additionally recorded as refuted for
`L >= 20000` (quant Theorem HC); `(6.1)` at `465` and the exact range
`[4,464] u [466,600]` are untouched.

## 6. Item 6: scope -- PASS

- O7 stays **OPEN**; E27 keeps its label (the target touches only the O7
  entry, adding one paragraph).
- No leaf is upgraded and no label changes: the target diff of
  `m2-gap-map-506.md` adds two lines only.
- Milestone 2 is not claimed complete; the note claims no completion.
- No merged statement is contradicted: the note imports Theorem M0-6 as
  repaired (not the withdrawn Corollary M0-7), `(MW)` as sufficient (not
  equivalent), and the dense failure as a failure of the certificate.
- Exactly `epsilon = 1/20`: stated in the note; no other noise rate is
  considered.
- No axiom, `sorry` or `admit`: the packet has no Lean file and the note
  introduces no formal statement; the target's Python contains none.

## 7. Item 7: the verifier -- PASS with repairs (R-O7M1-3, R-O7M1-4)

**Rerun.** `OK (17974 exact checks)`, about 50 s, 24 MB, also under
`ulimit -v 1500000`.

**What is checked at the stated strength.** The exact-value checks are
real where they exist: the recurrence against the direct binomial formula,
the profiles against circular enumeration, the `Phi` bracket inequalities,
the `L = 5000` chain inequalities, the `L = 40000` mutations. The parsing is
field by field (`split` + `int`), never a substring test, and there is no
floating point.

**Strength limitations.**
1. There is no pin table in the note, so block [E]'s pin comparison
   (`lgT`, `lgV`, `bV`, `bD`, `bE`) never runs: no exact value at `L = 5000`
   is pinned. The docstring still advertises it (R-O7M1-3).
2. `sqn = math.isqrt(n)` is computed and stored but never used.
3. The `L = 40000` third-moment check uses an unjustified sharper moment
   bound (item 2) and runs only inside the mutation block.
4. `V <= 2` and `|d| <= d_hi` are loose at the tested `L` (at
   `L = 40000`, `sqrt(n)|Delta|` is about `5.8e-16` against
   `d_hi sqrt(V)` about `1.7e-12`, a margin of about 2900; `V` is about
   `2.8e-22` against the bound `2`), so they are consistency checks, not
   certificates.

**Mutation run (22 mutants, 9 killed, 13 survived).** Killed: `K_of`
(`L//25 -> (L-1)//25`), `n_of` (`B+3 -> B+4`), `pair` (`L+6 -> L+5`),
`D_HI` (only through the `phi_bounds` domain, not a `d` bound),
`K_PI_LO`, `K_PI_HI` (only through bracket ordering), a profile count, the
`W1` accumulator (`1121 -> 1120`), and the `w` recurrence (`1122 -> 1121`,
killed by the exact divisibility). Survived: `C1 -> 1/2` (the term check
then fails inside `must_fail`, which counts it as "killed" - the
Berry-Esseen constant is effectively untested), `S_LO -> 98/100`,
`S_HI -> 2`, `Q0 -> 96/100`, `E_HI -> 1/50`, `RHO_PEN -> 1/10` (the chain
constants are tested only through the final slack inequality), a
genome-position change (immaterial: the profiles are rotation invariant),
`V <= 2 -> V <= 200`, deletion of the `term1 <= 1/50` check, deletion of the
`[A]` block-boundary monotonicity check, deletion of the `Phi(1)` bracket,
the dead pin-table header, and `flog2_inv` (dead code).

**R-O7M1-4:** the note's [G] description lists "`1121 -> 1120`" as a real
mutation, but the code only checks `7 + 1121*3 != 7 + 1120*3`; the real
recurrence mutation is `1122 -> 1121`, killed by the divisibility check. The
note now also records the survivor list above.

## 8. Item 8: the gap-map update -- PASS with repairs (R-O7M1-5)

The O7 paragraph is labelled "(2026-12-19, `o7m1` packet; unaudited)" and
upgrades no label; the audit status is added below it. Its content matches
the note (status, "Proved: only ... Lemma M1-1", "Not decided: (MW)", no
box witness, `(M0)`/`(6.1)` open, range untouched, O7 OPEN, E27 label).

One display is wrong: the recurrence is printed as
`(k+1) w_{k+1} = (L-d+1121d-1122k) w_k + 1121(L+d-k+1) w_{k-1}`, but the
note's (correct) term is `1121(L-d+d-k+1) w_{k-1} = 1121(L-k+1) w_{k-1}`.
For `d > 0` the printed `L+d-k+1` is a different recurrence (checked: at
`L = 3, d = 1, k = 1` it gives `w_2 = 2243/...` only with the correct
coefficient; my verifier [B] checks the correct one for every `d <= L`).
Repaired.

## Repairs (R-O7M1-n)

All repairs are dated 2026-12-19 and applied on this audit branch.

**R-O7M1-1 (note §0, the chain paragraph).** Replace the moment-bound
display and the boundary sentence. The be note's exact step is
`rho_x <= 2 f sigma_x^2`, i.e. `rho_1 <= 2 f/sigma_1` after normalisation
(`2/sqrt(V)`), not `2 f sigma^{-2}`. With it the one-coordinate
third-moment term at `L = 40000` **exceeds** `1/50` (by the factor
`sqrt(2.4878) = 1.577`); the target verifier's expression
`(101/100) T_L/V^{3/2}` gives `0.9807` of the bound but is not justified by
the available bound, and at `L = 46000` even it exceeds `1/50` (451 in
squared terms). The obstruction conclusion is unchanged (it is stronger).

**R-O7M1-2 (note §0, the chain paragraph).** Drop "the exact
multi-coordinate error grows with `L`" (no run produced a number; the runs
were killed) and replace "for a different four-coordinate bound" by the
fact: anti7 Theorem 2 concerns the same four windows (anti6 Theorem A) and
proves the error lower bound `(1/27)/sqrt(T_L n_L) >= 1/8` for every
`L >= 80000`, so it says nothing about `[40000,46000]` and does not
establish growth there.

**R-O7M1-3 (verifier docstring).** Remove "Decides `(6.1)` ... NEGATIVELY
on the interval `[40000,46000]` ... (Theorem M1-4)" (there is no such
theorem and no such decision) and "[E] ... with the note's pin table parsed
exactly" (there is no pin table; `parse_pins` returns `None` and no pin
check is made). Describe what the blocks do.

**R-O7M1-4 (note §2, block [G]).** "`1121 -> 1120`" is not a real
mutation (the code checks `7+1121*3 != 7+1120*3`). Replace it by the real
`1122 -> 1121` recurrence mutation (killed by the exact divisibility), and
record the surviving mutants of the audit run (item 7).

**R-O7M1-5 (gap map, O7 paragraph).** `1121(L+d-k+1) w_{k-1}` ->
`1121(L-k+1) w_{k-1}`.

**R-O7M1-6 (note, Failed approaches (iii)).** Narrow the mean-shift
sentence: the barrier is a `[4,600]` computation (Theorem 4.3 of the qpair
note, imported audited) and does not reach `[40000,46000]`, where `(M1)` is
proved.

**R-O7M1-7 (note §0, third bullet).** "Theorem D-CERT of the be note" ->
"Theorem CERT of the be note (called `D-CERT` in the dense note)".

Overall for merge into `optimal-noisy`: **PASS with repairs R-O7M1-1--R-O7M1-7** (applied on this audit branch); the status is accurate and no decision is claimed, the obstruction is real and recorded as an obstruction, the be and mean-shift attributions are correct, stationarity is only recommended, and O7 stays **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`.
