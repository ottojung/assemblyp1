# Independent audit of x10-o3-idcut-506.md (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-21, PASS with repairs R-O3IC-1,
R-O3IC-2 and R-O3IC-3.** The audited packet is
[x10-o3-idcut-506.md](x10-o3-idcut-506.md) (branch
`research/506-s50-o3idcut-20261221`, `23a5cbb5`, a signed commit) with its
verifier [verify_506_x10_o3_idcut.py](verify_506_x10_o3_idcut.py) and its O3
gap-map update. This audit was written from scratch: the verifier
[verify_506_x10_o3_idcut_audit.py](verify_506_x10_o3_idcut_audit.py) shares no
code with the packet verifier and uses a different engine (exact big-integer
group-ring autocorrelation for the `2m`-circle pair counts instead of the
packet's rotation/popcount bit masks; definitional word construction; no
imported helper). The machine is `billy-dev`; everything is exact integer
arithmetic (exact `Fraction`s only for the rank), no randomness, no floating
point.

The packet is a member of the audited `c = 2` chain. The repairs in force are
those of R-O3SB-1..6, R-O3S0-1..6, R-O3RZ-1..2, R-O3SH-1..3, R-O3LZ-1..4,
R-O3L-1..6, R-O3F-1..4, R-O3DF-1, R-O3M-1..3, R-O3S-1..5, R-O3R-1..6,
R-O3E-1..3, R-O3B11-1..3 and the base/rotcls repairs. In particular this audit
uses Theorem D-Q-COND only as CONDITIONAL on ID-CUT and narrowed to
`min(k,G-k) <= q-1` (R-O3SB-1), ID-CUT as a CONJECTURE (R-O3SB-6), the
`rho = 0` slice in the extended `s` range (R-O3SB-4), Theorem REFL as the
bijection only (R-O3SH-2), LIMIT-REDUCTION as `d`-free (R-O3L), and LIMIT-Z
only through its proved containment half (R-O3LZ-2).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | ID-CUT statement, CONJECTURE label, exact range of the partial results | **PASS with repairs** R-O3IC-2, R-O3IC-3 |
| 2 | Every exact computation (A-H, the pins, an independent engine) | **PASS** |
| 3 | The middle-`k` witness and the conclusions drawn from it | **PASS** |
| 4 | Imports used at audited scope in repaired form; no removed claim reintroduced | **PASS with repair** R-O3IC-1 |
| 5 | Failed approaches recorded, not used, not retried | **PASS** |
| 6 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, `eps = 1/20`, no axiom/sorry/admit, `c = 3` not started | **PASS** |
| 7 | The packet verifier: counts pinned, failures fatal, exact parsing, non-vacuous; further mutations | **PASS** |
| 8 | The O3 gap-map update: accurate, labelled `UNAUDITED`, no label upgraded | **PASS** |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3IC-2, R-O3IC-3 (ID-CUT is stated exactly and explicitly labelled a **CONJECTURE** at the statement and in the verdict table; the only proved case, `rho = 0`, is stated in the repaired R-O3SB-4 form for every `s >= 1` with `q | s`, and the computed case is exactly `q <= 9` / `q <= 11` deep; but "Equivalently `LIMIT-FORCE(q,rho,t,q+rho)` holds" is only an implication: ID-CUT gives it, the converse is not proved, and the sentence is narrowed; the necessity sentence "What a proof needs is one of" in Sec. 2.4 is also narrowed to a route observation, since no necessity is proved); item 2 **PASS** (every exact computation is reproduced by the independent group-ring engine: `240`/`59384` identity coordinates default and `440`/`376824` deep, the `rho = 0` slice at `s = q,2q,3q,4q` (`112`/`12304`), the exact hit set (`1400` lags, `62592` coordinates, `260` hits), the exact `S0` table entry by entry (`112`/`168`, maxima `1,2,3,5,5,9,9`, `S0 <= q+rho` everywhere), the `18,666,200` range checks and the `(8,7,47,41)` witness, the middle-`k` mismatch profile, the `G-DIFF-POS` refutation `-4 != 0` and the span ranks `3 < 4`); item 3 **PASS** (the witness `(8,8,44,44,21)` is admissible -- `m = 52`, `5m = 260 < 264 = 6L`, `G = L` -- and non-orbit, `rho = 4`, `min(k,G-k) = 21 >= q`; `S0(8,4,21) = 4` and `S0(8,5,21) = 20` are exact, and the note draws only the computed conclusions: no `cut_t` matches at middle `k`, the reduction condition holds at the instance's `rho = 4` and fails at `rho = 5`, and R-O3SB-1's narrowing is proved from `t < q`, not from the witness); item 4 **PASS with repair** R-O3IC-1 (every import is used at its audited scope in repaired form -- D-Q-COND conditional and narrowed, REFL bijection only, LIMIT-REDUCTION `d`-free, E-RHO0 with R-O3SB-4, EFORCE-ROTCLS with R-O3R-3 -- and no claim removed by an earlier audit is used, but the sentence "`LIMIT-Z` is proved for every `q, rho, k`" reintroduces the claim removed by R-O3LZ-2: full `LIMIT-Z` is a CONJECTURE and only Corollary LIMIT-CONTAIN is proved; the sentence and the ledger's import list are corrected); item 5 **PASS** (all recorded obstructions are checked against the audited notes and none is used: the locus-only junction split with END-JUNCTION false off locus at `(2,1,1,1,01)`, TAIL-CUT needing `d >= q+k`, BRIDGE needing `k <= d-q`, the cross-instance `G-DIFF-POS` with its same-instance form refuted at `(4,8,45,14)`, the fixed-instance span failure near `G` (R-O3S-5), the set equality not claimed (only the REFL bijection), no closed form and no `L_{s+q}` periodicity, and the word-rotation reduction; none is retried); item 6 **PASS** (`O3` and `E16` stay **OPEN**, no leaf is upgraded, milestone 2 is not complete, exactly `eps = 1/20` is used, `c = 3` is not started, there is no Lean file, axiom, `sorry` or `admit`, and the ledger's Result, Epistemic class, Assumptions, Evidence, Failed approaches and Recommended next packet rows agree with what is computed); item 7 **PASS** (packet verifier rerun: default `OK` in `21` s, `--deep` `OK` in `35` s, `--mutate` `OK` `8/8`, `18.4` MB peak; every count is pinned in `PINS` and asserted, every block failure is fatal through `check`/`main`, argument handling is exact list membership, and no substring test is used; `17` further mutations on copies are pinned in the audit verifier: `11` caught and `6` survivors, every survivor being a valid alternative (`G += 2q`), a weaker true check (`S0 = 2q`, `min(k,G-k) >= q-1`), a shorter span row range or a removed assertion -- none turns a checked statement into a false one; the full `S0` table is pinned only in the audit verifier, so R-O3SB-2 stays in force); item 8 **PASS** (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED` and upgrades no label -- `E16` stays `OPEN` -- and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

## 1. Item 1: the ID-CUT statement, its label and its ranges (PASS with repairs R-O3IC-2, R-O3IC-3)

**The statement is exact.** ID-CUT(q,rho,t) for `q >= 2`, `rho in [0,q)`,
`1 <= t < q`, as quadratic forms modulo `p_i^2 - p_i`:
`L_{q+rho}(q,rho,t) = -cut_t`. Both sides are degree-2 forms, reduced modulo
`p_i^2 - p_i` to multilinear forms; equality of the evaluation vectors on the
full cube is equivalent to the form identity. The note labels it a
**CONJECTURE** in Sec. 2.1 (R-O3SB-6) and in verdict row 1, and calls it
OPEN in the title and the ledger. There is no `Theorem ID-CUT` label.

**The partial results have exact ranges.** The `rho = 0` case is stated for
every `q >= 2`, `k >= 1` and every `s >= 1` with `q | s` (the repaired
R-O3SB-4 range), and the computed case is exactly `q <= 9` default and
`q <= 11` with `--deep`, on the full cube, not a sample. The middle-`k`
statement is scoped to `q <= k <= G-q` and labelled OPEN.

**R-O3IC-2.** Sec. 2.1 says "Equivalently `LIMIT-FORCE(q,rho,t,q+rho)`
holds". `LIMIT-FORCE` only excludes primitive common zeros of
`L_1,...,L_{q+rho}`; ID-CUT is the one-term identity `L_{q+rho} = -cut_t`,
which implies it (at a primitive `p`, `cut_t(p) = 0` would make `t` a period
and `minperiod(p) | gcd(q,t) < q`), but the converse is not proved. The word
"Equivalently" is narrowed to "In particular it would give ... (the converse
is not proved)". This is a writing repair, not a weakening of a theorem: the
only direction used in the chain is the implication.

**R-O3IC-3.** Sec. 2.4 says "What a proof needs is one of: a general-`p`
version of the `d = q` junction split, or a uniform (in `q`) explicit
multiplier family". No necessity is proved for either route (the same shape
of sentence was narrowed to a route observation by R-O3E-3 in the O3-eid
audit). The sentence is narrowed to "The two routes that would suffice are",
with the explicit remark that this is a route observation, not a proved
necessity. Nothing computed changes.

## 2. Item 2: every exact computation (PASS)

The audit verifier uses an engine different from the packet's: for a binary
sequence `W` of length `n`, `n_11(W,s) = sum_i W_i W_{i+s}` is the
coefficient of `x^s` in the group-ring product `A(x)A(x^-1) mod (x^n - 1)`,
computed by one exact big-integer multiplication in base `2^8` (no carries,
`n < 256` in every audited range) and read back from the product digits. The
instance is built definitionally (`w = p^infinity` truncated, `P = w[:G]`,
`z = rot_k(P)`, `S = w+v+z`, `T = w+w`).

Reproduced (packet pins in parentheses):

| quantity | audit result |
|---|---|
| A ID-CUT on the cube | `240` cases, `59384` coordinates (`240`/`59384`) |
| A `--deep` | `440` cases, `376824` coordinates (`440`/`376824`) |
| B `rho = 0`, `s = q,2q,3q,4q`, `q <= 8` | `112` cases, `12304` coordinates; the packet's `3q` slice is `84`/`9228` (`84`/`9228`) |
| B2 `rho = 0`, `k in {q,q+1,2q+1}` | `15` cases, `372` coordinates (beyond the packet's slice) |
| C exact hit set, `q <= 6`, `s <= 4q` | `1400` lags, `62592` coordinates, `260` hits (`1400`/`62592`/`260`) |
| D exact `S0`, `q <= 7` / `q <= 8` | `112` / `168` values, maxima `1,2,3,5,5,9,9`; the full table is pinned entry by entry and agrees with the packet's case by case; `S0 <= q+rho` in every case |
| E range arithmetic, `q <= 200` | `18,666,200` checks, witness `(8,7,47,41)` |
| F middle `k` | mismatch profile `[238,240,230,240,254,240,230,240]` against `cut_0..cut_7`, `240` at `t = k mod q = 5`, minimum `230` at `t = 2,6`, all positive |
| F `S0` | `S0(8,4,21) = 4`, `S0(8,5,21) = 20` |
| G `G-DIFF-POS` same-instance form | `D_{G+q}-D_G = -4`, `cut_A = 0` |
| H span ranks | `rank{E_s} = 3 < 4 = rank{E_s,cut_A}` |
| I `(G,d)`-independence | `1776` coordinate comparisons at `q <= 5`, `G` and `G+q`, `d = q` and `d = 2q`, all equal |

The `E` count is `7 * sum_{q=2}^{200} q(q-1) = 18,666,200`, matching the
packet. No floating point is used in any decision.

**A note on `S0`.** The packet verifier pins only the `S0` count and the
maxima (R-O3SB-2). The audit verifier pins the whole table, so the table is
now independently pinned; the packet's own pinning is unchanged.

## 3. Item 3: the middle-`k` witness (PASS)

At `(q,d,G,L,k) = (8,8,44,44,21)`: `m = G+d = 52`, `5m = 260 < 264 = 6L`,
`L = G`, `rho = G mod 8 = 4`, `min(k,G-k) = 21 >= 8`, and `k` is non-orbit
(`8 ∤ 21`, `8 ∤ 23`). Every side condition is checked in Block F.

What is computed and what the note concludes:

- **ID-CUT does not extend to middle `k`.** No `t in [0,8)` matches
  `L_{q+rho}(q,rho,k)` against `-cut_t`; `240` of `256` coordinates differ at
  `t = 5 = k mod 8`, and the minimum is `230` at `t = 2,6`. The note's
  conclusion ("ID-CUT's `t < q` scope is essential and the identity is not an
  identity of the limit forms in `k`") is exactly what this supports.
- **The reduction condition at the instance's `rho` holds.** `G = 44 >= 33 =
  S0(8,4,21)+q+k`. The note says so and does not conclude that the instance is
  closed by D-Q-COND (its hypothesis `min(k,G-k) <= q-1` fails).
- **The value `20` is at `rho = 5`.** `S0(8,5,21) = 20` and `44 < 49 =
  20+8+21`. The O3-s0bound review's witness sentence does use `rho = 5`, not
  the instance's `rho = 4`; the note's correction is exact and is explicitly
  not a correction of R-O3SB-1, which is proved from `t < q`.
- **The REFL route at the instance's `rho`.** For completeness the audit also
  computes `S0(8,4,23) = 4` (the parameter `t = G-k = 23`), so `44 >= 35 =
  4+8+23` and the `t`-route also holds at `rho = 4`. This is consistent with
  the note: it claims neither that the `t`-route fails at the instance nor
  that the instance witnesses a failure of both reductions.

No conclusion is drawn beyond these computed facts.

## 4. Item 4: imports (PASS with repair R-O3IC-1)

Every imported statement is used at its audited scope, in repaired form:

- **ID-CUT-0** (Sec. 2.2) from Lemma E-RHO0, with R-O3SB-4 for the range
  `s >= 1`, `q | s`; E-RHO0 is itself an audited lemma of the `c = 2` chain.
  The note's parenthetical identification with E-FORCE-0 is loose (E-FORCE-0
  is the `rho = 0` forcing theorem, a consequence of this identity, not the
  same statement), but the proved status and the range are correct and the
  audit re-derived the identity exactly, including `k >= q` (Block B2).
- **D-Q-COND** (Sec. 4) is used only as CONDITIONAL on ID-CUT and narrowed to
  `min(k,G-k) <= q-1` (R-O3SB-1).
- **REFL** is used only as the bijection (R-O3SH-2); the set equality is not
  claimed.
- **LIMIT-REDUCTION** is used as the `d`-free statement (R-O3L).
- **EFORCE-ROTCLS** is used with the side conditions of R-O3R-3.
- **M-IND / L-IND** justify the definition of the limit form; Block I
  independently spot-checks both invariances.
- **TAIL-CUT and BRIDGE** appear only to record why they do not apply at
  `d = q`.
- **LIMIT-Z.** Sec. 1 says "`LIMIT-Z` is proved for every `q, rho, k`" and the
  ledger's Epistemic class lists LIMIT-Z among the imported audited theorems.
  This is false: full LIMIT-Z is a **CONJECTURE**; only the containment half
  (Corollary LIMIT-CONTAIN) is proved, as the audited O3-limitz review records
  (R-O3LZ-2). This reintroduces a claim removed by an earlier audit. It is
  corrected to "the containment half of LIMIT-Z (Corollary LIMIT-CONTAIN) is
  proved ... while LIMIT-Z in full stays a CONJECTURE", and the ledger now
  lists Corollary LIMIT-CONTAIN. LIMIT-Z is used nowhere in a proof in this
  packet, so the repair is textual.

No other claim removed by an earlier audit is reintroduced: `LIMIT-FORCE(1)`
is recorded false (R-O3RZ-1), the `d`-step periodicity of R-O3S-3 is not
revived, the set equality and the fixed-instance span stay unproved, and the
`h >= 2d` regime is not claimed.

## 5. Item 5: failed approaches (PASS)

Each recorded obstruction was checked against the audited notes:

- the `d = q` junction split is locus-only and END-JUNCTION is false off
  locus at `(2,1,1,1,01)` (x10-o3-revz-506 audit);
- TAIL-CUT needs `d >= q+k` and `s >= 4d+1`, BRIDGE needs `1 <= k <= d-q`;
  both fail at `d = q` (R-O3LZ, R-O3DF-1);
- `G-DIFF-POS` is cross-instance; the same-instance form is refuted exactly at
  `(4,8,45,14)`, `p = 0101` (R-O3M-1);
- the fixed-instance span fails near `G` (R-O3S-5);
- no closed form for `L_s`, no translation invariance (R-O3L-6), no
  `L_{s+q} = L_s`, and the word-rotation reduction is not exact.

None is used as a proof step and none is retried as stated. The note's
`G-DIFF-POS` and span bullets are labelled COMPUTED exact and are reproduced
by Blocks G and H.

## 6. Item 6: scope (PASS)

`O3` and `E16` stay **OPEN**, no leaf is upgraded, and milestone 2 is not
claimed complete. Exactly `eps = 1/20` is used; the note considers no other
noise rate. `c = 3` is explicitly NOT STARTED. There is no Lean file, no new
`axiom`, `sorry` or `admit` (the packet is docs-only). The ledger's
Assumptions row (scope lock, `eps = 1/20`, `5m < 6L`, binary alphabet in the
finite sections, `G >= L`, `G = rho (mod q)`, exact arithmetic, `p` over every
binary `q`-periodic word, primitivity/non-orbit only where stated) is accurate
for every block. The Result and Evidence rows agree with the reproduced
numbers; the Recommended next packet (prove ID-CUT, then the middle range,
then `c = 3`) respects the open state. The Branch and commit row names the
packet branch based on `1a11698e`; the target commit `23a5cbb5` is signed by
the configured key and carries a `Co-authored-by` trailer.

## 7. Item 7: the packet verifier (PASS)

**Rerun (unchanged file).**

| mode | result |
|---|---|
| default | `OK`; A `240`/`59384`, B `84`/`9228`, C `1400`/`260`, D `112`, E `18,666,200`, F, G, H; about `21` s |
| `--deep` | `OK`; A `440`/`376824`, D `168`, maxima `(1,2,3,5,5,9,9)`; about `35` s |
| `--mutate` | `OK`, `8/8` semantic mutations caught |
| peak memory | `18.4` MB |

The note's timings (`30` s / `34` s) differ on the default run (load
dependent); the counts are exact.

**Counts pinned.** A-D counts and coordinates, C hits, D maxima, E checks and
witness, F, G and H values are in `PINS` and asserted in `main`; `--mutate`
asserts `8/8`. The exact `S0` values are not pinned per case (R-O3SB-2 stays
in force); the note does not claim otherwise.

**Failures fatal, exact parsing.** `check` raises `CheckError`, no block
catches it, `main` returns `0` only after all pins, and the top level exits
`1` on `CheckError`. Arguments are parsed by exact list membership
(`"--deep" in argv`), not by substring, and every decision is an exact
integer, tuple or word equality.

**Non-vacuous; further mutations.** The independent engine reproduces every
pin (Sec. 2). The audit verifier's `--packet-mutations` runs `17` further
mutations on temporary copies (the committed packet file is untouched):

| mutation | level | outcome |
|---|---|---|
| `A` `s = q` instead of `q+rho` | statement | caught |
| `A` sign of `cut_t` flipped | statement | caught |
| `A` `z` rotated by `k+1` | statement (definition) | caught |
| `A` `T = w + reverse(w)` | statement (definition) | caught |
| `A` `G += 2q` | valid alternative (`L_s` is `G`-free) | survives, as it must |
| `A` identity assertion removed | check removal | survives |
| `B` `s` tuple `(q,2q)` | range | caught (B count) |
| `C` `s` range to `4q-1` | range | caught (C count) |
| `C` hit predicate `t < rho` | statement | caught |
| `D` `S` scan from `2` | statement | caught (table/maxima) |
| `E` `G` range from `5q+2` | range | caught (E count is pinned here) |
| `E` `S0 = 2q` | weaker true check | survives |
| `F` `min(k,G-k) >= q-1` | weaker check | survives |
| `F` witness `k = 20` | statement | caught |
| `G` sign of the difference | statement | caught |
| `H` span rows shortened to `s <= 9` | weaker range | survives |
| `H` span assertion removed | check removal | survives |

`11` caught, `6` pinned survivors, none of which turns a checked statement
into a false one. This is the usual shape in the chain.

**The audit verifier.** `OK` default in about `16` s, `--deep` `OK` in about
`37` s, `--packet-mutations` `OK` in about `302` s, `21.3` MB peak -- well
under `1.5` GB and the `20`-minute default budget.

## 8. Item 8: the gap-map update (PASS)

The O3-ID-CUT paragraph in [m2-gap-map-506.md](m2-gap-map-506.md) states the
figures reproduced above, is labelled `UNAUDITED`, and upgrades no label:
`E16` stays `OPEN`, and the paragraph ends "O3 stays OPEN; no leaf upgraded;
milestone 2 not complete". It does not mention the three repaired sentences.
The audit paragraph and the `AUDIT-STATUS` of Sec. 0 are appended to the O3
entry; `python3 docs/research/verify_506_m2_gap_map.py` prints `OK`.

## 9. Repairs

- **R-O3IC-1** (note Sec. 1 sentence; ledger Epistemic class). `LIMIT-Z` is
  not "proved for every `q, rho, k`": full `LIMIT-Z` is a CONJECTURE and only
  its containment half (Corollary LIMIT-CONTAIN) is proved (R-O3LZ-2). The
  sentence and the import list are corrected; no proof step uses `LIMIT-Z`.
- **R-O3IC-2** (note Sec. 2.1). "Equivalently `LIMIT-FORCE(q,rho,t,q+rho)`"
  is narrowed to the implication: ID-CUT implies it, the converse is not
  proved. The `rho = 0` identity and every computed count are unchanged.
- **R-O3IC-3** (note Sec. 2.4). "What a proof needs is one of" is narrowed to
  a route observation: no necessity of the junction-split or ideal-membership
  route is proved.

None of the repairs weakens a theorem or a finite count.

## 10. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'`
near-full band `R1`, E16), `c = 2`, `q ∤ m`: independently audit the O3-ID-CUT
packet -- the exact statement and CONJECTURE label of ID-CUT, every exact
computation, the middle-`k` witness, the imports, the failed approaches, the
scope, the verifier and the O3 gap-map update.

**Result.** PASS with repairs R-O3IC-1, R-O3IC-2 and R-O3IC-3. Every count is
reproduced by a from-scratch exact engine (`240`/`59384` and `440`/`376824`
identity coordinates, the `rho = 0` slice, `1400` lags with `260` hits,
`112`/`168` exact `S0` values with maxima `1,2,3,5,5,9,9`, `18,666,200` range
checks, the middle-`k` profile with `S0(8,4,21) = 4` and `S0(8,5,21) = 20`,
the `G-DIFF-POS` refutation, the span ranks `3 < 4`). The middle-`k` witness
is genuine and only computed conclusions are drawn from it. ID-CUT stays a
CONJECTURE, only `rho = 0` is proved, the middle `k` range stays OPEN, O3
stays OPEN, no leaf is upgraded and milestone 2 is not complete.

**Epistemic class.** Analytical audit with an independent exact computation
and three text repairs. No new theorem.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the audited
imports of the `c = 2` chain at their audited scope; exact arithmetic.

**Evidence.** This file's re-derivations, the independent verifier
[verify_506_x10_o3_idcut_audit.py](verify_506_x10_o3_idcut_audit.py) (`OK`
default in about `16` s, `--deep` `OK` in about `32`-`37` s, `--packet-mutations`
`OK` with `11` caught and `6` pinned survivors, `21.3` MB peak), the packet
verifier rerun in all three modes (`21` s / `35` s / `8/8`), and the `17`
packet mutations above.

**Failed approaches.** None new. The packet's recorded obstructions stay in
force (locus-only junction split, TAIL-CUT and BRIDGE hypotheses at `d = q`,
cross-instance `G-DIFF-POS`, fixed-instance span near `G`, the set equality,
no closed form, no `L_{s+q}` periodicity, the word-rotation reduction); none
is retried.

**Recommended next packet.** (i) Prove ID-CUT for all `q` (a general-`p`
junction analysis at `d = q`, or a uniform ideal membership), which would
close the remainder by Theorem D-Q-COND. (ii) A separate argument for the
middle `k` range at `d = q`. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3idcutaudit-20261221`, based on
`origin/research/506-s50-o3idcut-20261221` (`23a5cbb5`, itself based on
`origin/optimal-noisy` `1a11698e`); the review, the audit verifier, the note
repairs and the gap-map update are committed there (signed per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3IC-1, R-O3IC-2 and R-O3IC-3**
