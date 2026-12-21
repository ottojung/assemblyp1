# Independent audit of the O5 Q-bound packet: the gate reduction, the corrected Q-window direction, and the exact frontier at L = 500 (#506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L, L >= 400)

Status: **independent audit note; the audited packet is
[x10-o5-qbound-506.md](x10-o5-qbound-506.md) at `dbb261a6` on
`origin/research/506-s50-o5qbound-20261221`. Verdicts are per item below;
repairs are applied on this audit branch (R-O5QB-1--R-O5QB-5, all to the
packet note), and an `AUDIT-STATUS` paragraph is added to the O5 entry of the
gap map. The universal O5 statement stays OPEN; O5 stays OPEN; no milestone
is completed.**

Session 50, 2026-12-21, branch `research/506-s50-o5qboundaudit-20261221`, based
on `origin/research/506-s50-o5qbound-20261221` (`c5a3c845`) with
`origin/optimal-noisy` (`5cc61a48`) merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered, and no
goal is changed.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-far2-506.md](x10-o5-far2-506.md) with
[x10-o5-far2-506-review.md](x10-o5-far2-506-review.md) (R-O5F2-1--R-O5F2-3),
[x10-o5-fs-506.md](x10-o5-fs-506.md) with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8),
[x10-o5-res14-506.md](x10-o5-res14-506.md) with
[x10-o5-res14-506-review.md](x10-o5-res14-506-review.md) (R-O5R14-1),
[x10-o5-res13-506.md](x10-o5-res13-506.md) with
[x10-o5-res13-506-review.md](x10-o5-res13-506-review.md)
(R-O5R13-1--R-O5R13-4), [x10-o5-res12-506.md](x10-o5-res12-506.md) with
[x10-o5-res12-506-review.md](x10-o5-res12-506-review.md) (R-O5R12-1--R-O5R12-2),
[x10-o5-res11-506.md](x10-o5-res11-506.md) with
[x10-o5-res11-506-review.md](x10-o5-res11-506-review.md)
(R-O5R11-1--R-O5R11-2), [x10-o5-res10-506.md](x10-o5-res10-506.md) with
[x10-o5-res10-506-review.md](x10-o5-res10-506-review.md)
(R-O5R10-1--R-O5R10-3), [x10-o5-res9-506.md](x10-o5-res9-506.md) with
[x10-o5-res9-506-review.md](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9),
[x10-o5-res8-506.md](x10-o5-res8-506.md) with
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7),
[x10-o5-res7-506.md](x10-o5-res7-506.md) with
[x10-o5-res7-506-review.md](x10-o5-res7-506-review.md) (R-O5R7-1--R-O5R7-2),
[x10-o5-res6-506.md](x10-o5-res6-506.md) with
[x10-o5-res6-506-review.md](x10-o5-res6-506-review.md) (R-O5R6-1), and the
earlier O5 notes and reviews they cite (res, wit, vote, mass, trace, next,
anchor). The repaired forms in force are respected: `s = sqrt(ln 2/(2L)) =
0.0294352505...` (R-O5R9-1), the res9 Corollary 3.2 condition as the first
display only (R-O5R9-2), `Q` (not `S1`) as the located step (R-O5R7-2,
R-O5R8-2), `X6080 in RES''` (R-O5R9-5), no `Tau = T_run` (R-O5R9-4), no
`Psi = s` crossing claim beyond a screen (R-O5F-5, R-O5R11-2), and no
"equivalently" for the two sufficient routes (R-O5R10-2).

My verifier is
[verify_506_x10_o5_qbound_audit.py](verify_506_x10_o5_qbound_audit.py), written
for this audit from the definitions and sharing no code with the packet's
verifier or with the machinery it imports: my own Aho-Corasick automaton, my
own dense and sparse transfer steps, my own modular trace factorisation
(prefix/suffix products with an explicit wrapping segment), my own prime set
(143 primes in `[1798133, 1799999]`, 2972 bits, disjoint from the packet's
`[1997939, 1999993]` and from every other O5 set on record), my own CRT, my own
`F_J` automaton DP, my own exhaustive enumeration of the literal read law for
the toys, and my own parser of the note and gap map. The default run is the
full family; `O5QBA_JOBS` sets the residue workers (default 2, at most 2) and
`O5QBA_QUICK=1` skips the residue pass for development.

The packet verifier was also rerun (item 7):
`python3 docs/research/verify_506_x10_o5_qbound.py` gives
`2214 checks, 0 failed`, `OK`, in `10m22s` cold with the documented resumable
cache being built (the cached run adds four spot-revalidation checks, hence the
`2218` of the packet's commit message). Workers were observed at about
`0.26 GB` RSS each, well under the `1.5 GB` limit.

## 1. Item verdicts

### Item 1 - what is proved: PASS with repair R-O5QB-3 (evidence reference only)

I re-derived every line of Section 0(a) and Section 2.

* **Lemma 2.1 (`Q` form).** `P = P_0 + Q` gives
  `2P_0 - P - 1/10 = P_0 - Q - 1/10 = P - 2Q - 1/10`; the two equivalences are
  `2Q < P - 1/10 - s` and `P_0 - Q > 1/10 + s`. Checked exactly on rational
  grids and on the toy words (my `[A]`).
* **Lemma 2.2 (direction of the box's `Q` line).** `Psi_0 <= s` on `RES'''` is
  (I-RES8) Corollary 2.3; Lemma 2.1 turns it into
  `Q >= (P - 1/10 - s)/2`, and `P > 1/3` gives
  `Q > (7/30 - s)/2`. The width `(P - 1/3)/2` is exact. The correction of the
  far2 Proposition 2.4 display is right: with `Psi_0 <= s` the direction is
  `Q >=`, so the displayed `Q <= (P - 1/10 - s)/2` is exactly the target
  `Psi_0 >= s`, not a consequence of the box. The far2 audit restates the same
  wrong direction at its item 1; this packet's dated correction supersedes
  that display. No value changes.
* **Lemma 2.3 (gate collapse).** At `P = 1/3`,
  `(1/3 - 1/10 - s)/2 = (7/30 - s)/2`; the box line is strict, so a member
  there would have `Q` strictly above the common value, i.e. `Psi_0 < s`
  strictly, incompatible with the target `Q < (P - 1/10 - s)/2`. `RES'''`
  already has `P > 1/3` strictly, so this is an algebraic statement about the
  boundary; the note says so ("No member is excluded; the `Q` route has no
  room there").
* **Proposition 2.4 (sufficient bound).** If `Q <= (7/30 - s)/2` and
  `P > 1/3`, then
  `Psi_0 = P - 2Q - 1/10 >= P - 1/3 + s > s`. `Q <= 1/10` suffices because
  `(7/30 - s)/2 > 0.1019 > 1/10` at `L >= 400`.
* **The exact frontier and the obstruction.** `B_139` and `B_151` are `RES'`
  far-singleton words (Section 3.1, my `[B]`); the exact values (Section 4, my
  `[C]`) give `B_139` above the gate with `Q < (7/30 - s)/2` and `Psi_0 > s`,
  and `B_151` below the gate with `Psi_0 < s`. The obstruction is (I-RES14)
  Theorem 2.2's tuple, which satisfies the recorded box with
  `Psi_0 = -1/20 < s`; the note uses it only as a method statement
  (Remark 2.2a of res14), not as a word.

Nothing is overclaimed in the Result: the note says Goal 1 is not closed, the
far-singleton case is neither proved nor refuted, `RES''' = empty` is neither
proved nor refuted, `(DICH)` is open, O5 stays OPEN and no milestone is
completed.

### Item 2 - the counterexample-search recommendation: PASS

The recommendation ("look for shapes where `Q` at the gate exceeds
`(7/30 - s)/2`, not where `P` is near `1/3` alone") follows from the proved
facts: every `RES'''` member has `P > 1/3` and `Q > (P - 1/10 - s)/2 >
(7/30 - s)/2` (Lemma 2.2), and conversely `Q <= (7/30 - s)/2` at `P > 1/3`
already implies the target (Proposition 2.4). So `Q` above the gate constant
is a necessary condition that `P` near `1/3` alone does not test, and it is
the sharpest coordinate the box provides. The second suggestion
(`P_0 > (P + 1/10 + s)/2` without the union bound) is exactly the target via
Lemma 2.1. Both are correctly labelled as directions, not results.

### Item 3 - every exact computation: PASS

I recomputed the family from scratch with my own code and prime set
`[1798133, 1799999]` (143 primes, 2972 bits above `60^500`): all `500` origin
masses and the no-hit trace per word by CRT, every residue re-checked, every
origin in `[0, 60^500)`, `P[N=0] + P[N=1] <= 1`, then every margin in exact
integer arithmetic. The values reproduce the note at every printed digit:

| word | `P` | `P_0` | `Q` | `Psi_0` | `T_exact` | `P[N = 0]` | `R` |
|---|---|---|---|---|---|---|---|
| `B_139` | 0.333930279088679 | 0.240493682408931 | 0.093436596679748 | +0.047057085729183 | 0 | 0.061483142200318 | 1.980559144550 |
| `B_151` | 0.306209681913897 | 0.215483337656947 | 0.090726344256950 | +0.024756993399997 | 0 | 0.055089150609911 | 2.165875636614 |

The structural facts also reproduce exactly: `SING` with `c* = C` at `p = 1`,
primitive, outside `H^(16)`, the cyclic runs
`(A,1),(C,1),(A,139),(G,1),(T,358)` and `(A,1),(C,1),(A,151),(G,1),(T,346)`,
`R > 3/8`, `ARC` failing with `M(1,15) = 278`, empty `SPLITF'`/`SPLITCLEAN'`
premises, the far singleton `G` at distance `140`/`152`, and `166`
Aho-Corasick states. The packet's prime set regenerates exactly from its stated
top and stopping rule (`142` primes, `[1997939, 1999993]`, `2973` bits against
`2954` for `60^500`), and it is disjoint from every O5 prime set on record
(all others lie at most at `1000003` or at least at `2398391`).

### Item 4 - imports: PASS with repairs R-O5QB-1, R-O5QB-2, R-O5QB-4

Each row of Section 1 was checked against its source at its audited scope and
in repaired form: `(I-PV)`, `(I-DEF)`, `(I-Z)`, `(I-TRA)`, `(I-RES')`,
`(I-WIT)`, `(I-RES6)`, `(I-RES8)`, `(I-RES10)`, `(I-RES11)`, `(I-RES12)`,
`(I-RES14)`, `(I-FS)`, `(I-F2)`.

* `(I-RES8)` Corollary 2.2 was displayed as `RES''' = {P > 1/3, Psi <= s}`
  without the `RES'` intersection that R-O5F-2 removed; the audited form is
  `RES''' = {S in RES' : P > 1/3, Psi <= s}`. The same row omitted Lemma 3.1,
  the source of `T_exact = 0` and `Psi = Psi_0` on a far singleton.
  **R-O5QB-1** restores both.
* Section 4 invokes `(I-GATE)` ("`B_151` has `P <= 1/3`, so `(I-GATE)` covers
  it") but the row was missing from the table. **R-O5QB-2** adds it in the
  repaired form R-O5V-1.
* Section 4 attributes `T_exact = 0` and `Psi = Psi_0` to Theorem 3.2 alone;
  the statement is (I-RES8) Lemma 3.1 (Theorem 3.2 is the `RES'''`
  characterisation at its `RES'` scope). **R-O5QB-4** corrects the citation.

No claim removed by an earlier audit is reintroduced after these repairs:
`S1 <= 1 - p_loc` does not appear as a proof step, `X6080` is not claimed in
`RED`, `Tau = T_run` does not appear, the res9 condition is used only in its
first display, and the identity `Q = 1 - p_loc - P[N=0] - P[N>=2, O_0^c]` in
Section 6 is a genuine identity of (I-RES11) Theorem 2.1, not the R-O5R10-2
confusion between two sufficient routes.

### Item 5 - failed approaches recorded, not used: PASS with repair R-O5QB-5

Each of the five is stated as recorded and none is used as a proof line: the
structural cap (`0.87`-`2.27` against `0.102`, R-O5F-3), the run structure
(saturated, (I-FS) Lemma 2.2), the no-hit route (disjoint from `RES'''`,
(I-RES12) Theorem 2.3), the recorded box (satisfiable, (I-RES14) Theorem 2.2),
and the union-bound floors. The last one's "two orders of magnitude" is not
supported: the best floor on the res14 family is `p_loc - Sigma0 + Tree =
+0.166534`, about `0.065` below the gate threshold `0.231384`, while the tree
correction is at most `0.006153`, a ratio of about `10`. **R-O5QB-5** narrows
it to "an order of magnitude" (Section 7 and the ledger).

### Item 6 - scope: PASS

O5 stays **OPEN** in the Status line, Section 0(c), Section 6, Section 10 and
the ledger; no leaf is upgraded; milestone 2 is not claimed complete; no
general lower bound is claimed; exactly `eps = 1/20` appears and no other
noise rate; no axiom, `sorry` or `admit` is introduced (the note and verifier
contain no Lean, and the tokens do not occur); `RES'''` emptiness is stated as
neither proved nor refuted and `(DICH)` as open. The quantified goal
(`N_A <= C N*` uniformly in `B >= L` and `delta`, `O(nL)` time) is unchanged;
the packet only works the `B = L` slice.

### Item 7 - the verifier: PASS with notes

* **Rerun.** `python3 docs/research/verify_506_x10_o5_qbound.py` gives
  `2214 checks, 0 failed`, `OK` (cold, cache built; `2218` when the cache is
  warm, the four extra checks being the spot revalidations). Observed worker
  RSS about `0.26 GB` each.
* **Counts.** The substantive counts are pinned (exactly `142` primes,
  `[1997939, 1999993]`, the `2973`-bit product above `60^500`, `166` AC states,
  two family words, at most `L` nonzero origin masses). The total check count is
  printed, not asserted.
* **Every block failure fatal.** `check` appends to `FAILS`; `main` returns
  `1` when it is nonempty; an incomplete chunked residue pass returns `2`
  after printing `INCOMPLETE` (the R-O5F-8 form).
* **Exact parsing, not substring.** Table cells are split on `|`, keyed by
  label and compared numerically at their printed precision (`dec_ok`); the
  gap-map decimals are parsed as a whole ordered list; decision cells are exact
  strings.
* **Non-vacuous.** `[C]` reconstructs all `500` origin masses per word with
  range and sum certification, `[A]` checks the machinery against exhaustive
  enumeration, and `[B]` checks `RES'` structurally.
* **Mutations.** The packet's own six mutations are real, and its `M5`/`M6`
  show the gap-map decimal and `OPEN` label are caught. I ran twenty-two
  further mutations of the note and gap map through its pin block (cached
  pass): the ten numeric table-cell mutations of Section 4 (`P`, `P_0`, `Q`,
  `Psi_0`, `T_exact`, `P[N=0]`, `R` on both words) are caught; the two
  Section 5 numeric cells (a `Q` and an `s`) survive, as do all ten
  statement-level mutations (Goal 1 closed, the box's `Q` direction, the
  gate-collapse conclusion, the sufficient-bound direction, `B_139`'s gate
  side, "no `RES'''` member", the prime count, the gap-map O5 label, the
  Status-line `OPEN`, the Honesty `OPEN`). The Section 4 table is pinned; the
  Section 5 screen, the theorem prose and the `OPEN` labels outside the
  gap-map paragraph are not, so the evidence for those is the audit's own
  reading.
* **Weaknesses recorded.** The generic `[D]` test `not (P > 1/3 and Psi <=
  S_LO)` uses the lower `s` bracket, so on its own it does not exclude
  `Psi in (S_LO, s]`; on these two words the conclusion is supplied by the
  separate exact checks (`Psi_0 > S_HI` for `B_139`, `P < 1/3` for `B_151`).
  `[B]` does not pin the displayed run list against the note (it checks the
  runs sum to `L` and uses them for ARC); my verifier pins them.

### Item 8 - the gap-map update: PASS

The qbound paragraph states the gate reduction, the corrected direction, the
gate collapse, the sufficient bound, the `L = 500` exact values, the screen and
the OPEN status. Every decimal is at the exact value (my verifier parses the
paragraph as a whole ordered list and reproduces all six), it is labelled
"(2026-12-21, O5 Q-bound packet; unaudited)", and it upgrades no label:
`ENTRY E23` stays `LABEL: OPEN` with `NODE: X10' slice (P-sound) at B=L`. I
added an `AUDIT-STATUS` paragraph with this audit's verdict; no label changed.

## 2. Repairs applied

All five are narrowings in [x10-o5-qbound-506.md](x10-o5-qbound-506.md), each
with a dated repair note in place; no mathematical claim and no pinned value
changes.

* **R-O5QB-1** (Section 1, `(I-RES8)` row). `RES''' = {P > 1/3, Psi <= s}` is
  restored to `RES''' = {S in RES' : P > 1/3, Psi <= s}` (R-O5F-2), and Lemma
  3.1 is added to the row.
* **R-O5QB-2** (Section 1). The missing `(I-GATE)` row is added, in the
  repaired form R-O5V-1; Section 4 uses it.
* **R-O5QB-3** (Definition 3.1 and Section 5). The unrecorded finer screen
  bracketing (`b = 139/140`, `150/151`) is narrowed to the exact bracket of the
  two words (both lines between `b = 139`, above, and `b = 151`, below), and the
  Section 5 parenthetical names the table's actual exact rows (`F1_140` at
  `L = 400`, `B_139` at `L = 500`) instead of `W_hi` and `B_151`.
* **R-O5QB-4** (Section 4). `T_exact = 0`, `Psi = Psi_0` are attributed to
  (I-RES8) Lemma 3.1 together with Theorem 3.2, not to Theorem 3.2 alone.
* **R-O5QB-5** (Section 7 and the ledger). "Two orders of magnitude" is
  narrowed to "an order of magnitude" for the ratio of the gap to the tree
  correction; the ledger's failed-approach row says "short of the threshold".

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open, the
far-singleton inequality `Psi_0 > s` has neither a proof nor an above-gate
counterexample, `(P-sound)` on the rest of `RES''`, `(P-complete)` on
`U \ E_16`, `B > L` and composition into `X10'` remain open. The exact
`L = 500` words are a finite statement and not a general bound. The
obstruction tuple is a statement about the recorded inequalities, not a word.
The `Q` bound `Q <= (7/30 - s)/2` on `{P > 1/3} cap RES'` remains unproved.

## Ledger

- **Question.** Independent audit of the O5 Q-bound packet at `dbb261a6`: the
  `Q` form, the corrected direction of the box's `Q` line, the gate collapse,
  the sufficient bound, the exact `L = 500` frontier words with their prime set
  and decisions, the imports in repaired form, the failed approaches, the
  counterexample-search recommendation, scope, the verifier and the gap-map
  update.
- **Result.** Items 2, 3, 6 and 8 PASS; item 1 PASS with repair R-O5QB-3;
  item 4 PASS with repairs R-O5QB-1, R-O5QB-2, R-O5QB-4; item 5 PASS with
  repair R-O5QB-5; item 7 PASS with notes (statement-level prose not
  pinned). Five repairs applied. The two family rows are independently reproduced with the
  disjoint 143-prime set `[1798133, 1799999]`, and the packet verifier reruns
  green (`2214 checks, 0 failed, OK`).
- **Epistemic class.** Independent audit note with independent exact
  verification: my own code, my own prime set, exact rational and integer
  decisions, five narrowed displays.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; the packet's Section 1 imports at their audited scopes.
- **Evidence.** [verify_506_x10_o5_qbound_audit.py](verify_506_x10_o5_qbound_audit.py)
  (`2681` checks, `0` failed, `OK`, `7m49s`, `264` MB peak RSS in the largest worker and `80.5` MB in the parent); the packet
  verifier rerun (`2214 checks`, `0 failed`, `OK`); the 22-mutation table of
  item 7.
- **Failed approaches.** My first `F_J` sequence omitted the `60^{-m}`
  normalisation and my first suffix-product draft multiplied the no-output
  steps in the wrong order; both were caught by my own `[F]`/`[V]` blocks
  against brute force and the dense product before any family run. The first
  packet-verifier run was started without the documented cache and was
  restarted with it (no decision changes).
- **Recommended next packet.** The packet's own: a genuinely new joint-law
  input for `Q` on the band (a lower bound on
  `P[N = 0] + P[N >= 2, O_0^c]` beyond the no-hit floor, or a `P_0` lower
  bound above `(P + 1/10 + s)/2` without the union bound), or a larger exact
  search at the screened frontier. The audit adds: record a float `b`-screen
  before citing one, and search where `Q` exceeds the gate constant rather than
  where `P` is near `1/3` alone.
- **Branch and commit.** `research/506-s50-o5qboundaudit-20261221`, based on
  `origin/research/506-s50-o5qbound-20261221` (`c5a3c845`) with
  `origin/optimal-noisy` (`5cc61a48`) merged; signed commits per `AGENTS.md`,
  pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5QB-1--R-O5QB-5 (applied on this audit branch); every packet item passes after the repairs, the two `L = 500` family rows are independently reproduced with a disjoint prime set, and the universal far-singleton statement stays OPEN**
