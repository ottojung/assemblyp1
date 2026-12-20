# Independent audit of the O2 support-recovery note (`x10-o2-sup-506.md`) (#506 milestone 2, `O2`/`E13`)

Status: **independent audit**, session 50, 2026-12-20, branch
`research/506-s50-o2supaudit-20261220`. The auditor wrote neither the
audited note nor its verifier. The audited objects are
`docs/research/x10-o2-sup-506.md` and
`docs/research/verify_506_x10_o2_sup.py`, from
`origin/research/506-s50-o2sup-20261220` (`778b5b11`); the audited branch
was not edited. The documented repairs below are applied to the note on
this audit branch only; the audited verifier is unchanged. Context was
read on `origin/optimal-noisy` (`f9314792`, already an ancestor of the
target branch):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2`, `E13` and `O7` entries of
[m2-gap-map-506.md](m2-gap-map-506.md), [r2-pos-506.md](r2-pos-506.md)
with [r2-pos-506-review.md](r2-pos-506-review.md) (`R-O2P-1..9` in
force), [x10-o2-win-506.md](x10-o2-win-506.md) with
[x10-o2-win-506-review.md](x10-o2-win-506-review.md) (`R-O2W-1..8`),
[r2-open-506.md](r2-open-506.md) with
[r2-open-audit-506.md](r2-open-audit-506.md) (`R1-R4`),
[r2-full-506.md](r2-full-506.md) with
[r2-full-audit-506.md](r2-full-audit-506.md) (`190/333/485`),
[r2-mass-506.md](r2-mass-506.md), [r2-budget-506.md](r2-budget-506.md),
[r2-route2-506.md](r2-route2-506.md),
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md),
[r2-sup2-506.md](r2-sup2-506.md), [r2-sup3-506.md](r2-sup3-506.md) and
[r2-sup5-506.md](r2-sup5-506.md). Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean
claim, no estimator, no general lower bound and no milestone completion.

Companion finite verifier written for this audit (no code shared with the
audited verifier): [verify_506_x10_o2_sup_audit.py](verify_506_x10_o2_sup_audit.py)
(`2276` exact checks by default in about `5` s and `39` MB peak;
`174407` checks with `--slow`, about `7` s; standard library only,
`int`/`Fraction`, no floating point in any decision, no randomness, every
block fatal, an exhaustive Eulerian block-theorem section behind
`--slow`, and a mutation section).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The block theorem and the range theorem | **PASS with repair** R-O2S-2 |
| 2 | The `(P-complete)`/`(P-sound)` relations and the weight incompatibility | **PASS** |
| 3 | The `V_4` frontier argument (`49/30000`; `253/444/646`) | **PASS** |
| 4 | Eulerian-constrained support as a decision device at the pair | **PASS** |
| 5 | The other recorded failed approaches and the not-repeated ones | **PASS** |
| 6 | Scope: `O2` open, no leaf upgraded, milestone 2 not complete, `epsilon = 1/20`, no axiom/sorry/admit, nothing withdrawn reintroduced | **PASS** |
| 7 | The verifier: rerun, non-vacuity, exact parsing, further mutations | **PASS** with recorded observations |
| 8 | The gap-map update | **PASS** |

The repairs are R-O2S-1 (a notation error in Theorem 4.1 item 2), R-O2S-2
(the promise in the range theorem), R-O2S-3 (a misattributed frontier
sentence after Theorem 5.2) and R-O2S-4 (the Chernoff recommendation);
they are applied in the note with dated notes and listed in §9.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2S-1..4 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

## 1. The block theorem and the range theorem

**Theorem 3.1 (Eulerian block theorem).** I re-derived the statement and
every part of the proof from the definitions, and the audit verifier
rechecks the structure on the pair and ladder and, with `--slow`,
exhaustively on every primitive circular word of length `4..10` over
`{A,C}`, `4..7` over `{A,C,G}` and `4..6` over `{A,C,G,T}` with all
`(ell-1)`-mers once (for `ell = 3,4,5`):

* item 1: an edge `x -> y` has `x[1:] = y[:-1] = z`, and each `z` block is
  vertex-disjoint from the others because a left vertex has a unique
  suffix and a right vertex a unique prefix. `|X_z| = |Y_z| = c_z`: two
  occurrences of `z` with the same predecessor would repeat the
  `(L-1)`-mer `c z`, and the same for successors. Correct.
* item 2: a perfect matching of a disjoint union of `K_{c_z,c_z}` is one
  bijection per block, so `prod_z c_z!`. Correct.
* item 3: `h` edges (each left vertex once, `|A_{L-1}| = h`), and the
  `L`-window `x + y[-1]` determines `y` (its `(L-1)`-suffix) and `x` (its
  prefix), so the `h` windows are distinct. Correct.
* item 4: if `sigma(x) = y != y' = sigma'(x)`, the window `x + y[-1]` lies
  in `sigma`'s spectrum and not in `sigma'`'s, since the unique `sigma'`
  edge ending at `y` starts elsewhere. Correct.

The exhaustive section confirms `prod_z c_z!` matchings, distinct uniform
spectra of size `h`, and `(c-1)!` single-cycle words whenever exactly one
`(L-2)`-mer repeats with multiplicity `c`.

**Corollary 3.2 (word candidates).** A word spectrum is a single cycle and
conversely. In the one-repeated case the matching is a permutation of the
`c` occurrences of `z`; each cycle of the matching costs `L` vertices, so
the matching is one cycle exactly when the permutation is a `c`-cycle:
`(c-1)!`. I confirmed the count independently (`2/6/24` matchings and
`1/2/6` words for `V_2`, `V_3`, `V_4`), and the exhaustive section
confirms `(c-1)!` on all small instances. Primitivity and the singleton
fibre are correctly argued (`1`-in `1`-out and connected gives a unique
Eulerian circuit up to rotation); the audit verifier checks the
`1`-in `1`-out single-cycle hypothesis for `V_2`, `V_3`, `V_4`.

**Ranges.** `c_z <= 4` (four letters), and the counts `c = 1,2,3,4 ->
1,1,2,6` are correct (`c! = 1,2,6,24` circulations; `(c-1)! = 1,1,2,6`
words).

**R-O2S-2 (repair).** Theorem 5.1 (and §0 verdict 2 and the ledger) said
"for `c <= 2` the support (and the word) is recoverable from the exact
profile". At `c = 2` the exact profile leaves **two** candidates (one
single-cycle word and one two-cycle circulation), so the exact profile
alone does not recover the support; the benchmark's promise `C_506`
does, because it keeps the word. The statement is narrowed to that
reading in the note. At `c >= 3` there are at least two single-cycle word
preimages, so the promise does not help; the pair (`c = 3`, words `S`,
`T`) is the first ambiguous case.

## 2. The `(P-complete)`/`(P-sound)` relations and the weight incompatibility

The definitions quoted verbatim in §1.1 agree with Definition P of
[composition3-promise-506.md](composition3-promise-506.md) §3.2 including
the quantifier range of `(P-sound)` over every `S in C_506`, `|S| <= B`.

* **Proposition 2.1** (`(SUP')` gives `(P-complete)`): on the success
  event the weights are within `1/(8hBcap)` of `m/h`, the minimal-multiple
  rule returns `m` and `h`, and Hierholzer on the Eulerian spectrum returns
  `S` up to rotation in `O(h)`. With tag 0 as the verifier the branch is
  `(P-complete)` with `c_q = C_0`. Correct, subject to the imported
  wspec/wlist machinery, which I did not re-audit.
* **Proposition 2.3** (`(SUP')` versus `(P-sound)`): (a) on the success
  event the emitted word is a rotation of `S`, so a verified wrong word
  can only occur on the failure event; (b) the quantifier range is exactly
  Definition P's; (c) the abstaining branch is `(P-sound)` for every
  `C_0`. All three are correct (the abstention is r2-pos Theorem 2.1(b),
  audited).
* **Proposition 2.4** (weight incompatibility): for `w` in the symmetric
  difference, `|m_w/h - m'_w/h| = 1/h` while the two tolerances sum to
  `1/(4hBcap) <= 1/(4h) < 1/h`. Correct. The exact pair figures
  `1/1200` versus `1/5760000` (at `Bcap = h = 1200`, factor `4800`) are
  recomputed exactly, and the argument is valid for both `Bcap` readings
  (`max` over `Ahat` or over every window) since `Ahat` must contain both
  supports; corroborated by `(SUP')`'s source
  [r2-sup-algorithm-506.md](r2-sup-algorithm-506.md) §4 (`m_w = 0` off
  `A`).

## 3. The `V_4` frontier argument

Independently recomputed from the words with my own code (no shared code):

* `V_4 = v C_1 v C_2 v C_3 v C_4`, `L = 400`, `h = 1600`; exactly one
  repeated `(L-2)`-mer (`v`, four times); `24` matchings, `6` single-cycle
  words, all `6` distinct rotation classes, all spectra uniform on `1600`
  windows.
* For all `15` pairs every differing `L`-window has middle `v`, so
  `TV = ||R||_1/(2h)`. The exact multiset is
  `{49/30000: 12, 49/22500: 3}` with
  `||R||_1 in {392/75: 12, 1568/225: 3}`, hence `min TV = 49/30000` on
  `12` of `15` pairs. The `V_3` pair has `TV = 49/22500`.
* The identity `TV = ||R||_1/(2h)` is validated end-to-end by brute force
  on a small instance (`ell = 5`, `v = AAA`, connectors `CC, GG, TT`,
  `h = 15`): enumerating all `4^5` reads gives exactly `196/1125`, equal
  to `||R||_1/(2h)`, and the pointwise identity
  `q_A - q_B = R P_v / h` holds on every read.
* Frontier: with `U' = -ln(29951/30000)` and certified rational `ln`
  brackets (`atanh` series with a geometric tail bound),
  `252 U' < Lambda_3 < 253 U'`, `443 U' < Lambda_4 < 444 U'`,
  `645 U' < Lambda_5 < 646 U'`, so an integer read count satisfies
  `n >= 253/444/646`. At the v-pair (`U = -ln(22451/22500)`) the same
  computation gives `189 U < Lambda_3 < 190 U`,
  `332 U < Lambda_4 < 333 U`, `484 U < Lambda_5 < 485 U`, i.e. the
  recorded `190/333/485`. `Lambda_u = -ln(2 sqrt(2^-u(1-2^-u)))` is
  recomputed directly from `r_u = 4 2^-u (1-2^-u)` (`Lambda_u = -ln(r_u)/2`)
  and cross-checked against the independent decompositions
  `(ln 2 + ln(8/7))/2`, `3 ln 2 - (ln 3 + ln 5)/2`,
  `4 ln 2 - (ln 31)/2`.
* The proof step is correct: r2-full Theorem 3.1 (repaired) gives
  `n D_B >= Lambda_u`, and `D_B <= -ln(1-TV)` since `1-TV <= A`.

**R-O2S-3 (repair).** Theorem 5.2's comparison sentence said "the best
recorded necessary read count for a branch covering the `R2_open` truths
`S` and `T` is therefore `253/444/646`". The `253/444/646` frontier is at
the `V_4` pair, not at `S`, `T`; a branch complete on `R2_open` must pass
every pair of truths in it, which is what makes `253/444/646` the best
recorded necessary count over `R2_open`. The sentence is corrected in the
note.

## 4. Eulerian-constrained support as a decision device at the pair

* Theorem 4.2: `6` matchings, `6` distinct uniform spectra, pairwise
  symmetric differences `4` (nine pairs) and `6` (six pairs), exactly two
  single-cycle words whose spectra are `A_S` and `A_T`, and the four
  non-word candidates with `2/2/2/3` de Bruijn components. All
  recomputed.
* Every candidate has the same `k`-mer profile for every `k <= L-1`: the
  `(L-1)` margin is `N_{L-1}` for every candidate and the marginal tower
  gives the rest. The note's proof is correct; I checked the margin
  counts and the tower at `k = 1,2,3,200,398,399`, and `N_k(S) = N_k(T)`
  for **every** `k <= L-1`.
* Corollary 4.3 is a genuine exact-oracle refutation of the interface,
  not a proof of impossibility for general procedures: the six (or,
  under the promise, two) candidates are pairwise weight-incompatible, so
  no function of the exact `(L-1)`-profile can satisfy `(SUP')` on both
  truths. The note says exactly this, and the ledger records the
  Eulerian-constrained support step as a **failed approach** ("refuted in
  the exact-oracle form"), with §4.3 "fully neutral". No branch is claimed
  and no matching impossibility is claimed: the pair is compatible at
  `3 N*` (r2-pos Theorem 3.1, audited). The record is honest.

## 5. The other recorded failed approaches

* **Marginal-Eulerian interface.** Extended, not repeated: r2-pos
  Corollaries 4.3-4.4 are the exact-marginal and sub-read forms; §4
  re-derives the exact profile and adds the support-and-weights form. The
  extension is a finite exact computation plus Proposition 2.4, and it is
  recorded with the old results, not as a new positive route.
* **Exact-window kind at the pair.** The figure `1.13 x 10^11` reads at
  `u = 3` is the repaired x10-o2-win §4.2 value (`>= 2 Lambda_3/KL` with
  `KL < 7.31 x 10^-12`, i.e. `>= 1.13088 x 10^11`); the note quotes a
  truncated value, which is a true weaker statement. `(7.30, 7.31) x
  10^-12` is the re-audited r2-full Theorem 4.1 bracket.
* **`k`-mer profiles.** Theorem 4.2 shows that the six Eulerian candidates
  share every `k`-mer profile, so these profiles cannot select among
  them. This is a finite exact statement about the candidates; it is not
  the sub-read blindness claim narrowed by `R-O2P-5` (which concerns the
  read law and leaves the full `k`-mer multiset uncovered). The note's
  context makes the finite reading, and no withdrawn claim is reused.
* **Not repeated.** Fixed-point contraction, the constant-cap mass
  interface, the two non-search interfaces, the sub-read branches, the
  score self-check, the A-family exact-window search: none is retried;
  §1.5 and the ledger list them, and the note only cites their recorded
  statuses.

## 6. Scope

* `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed
  complete: stated in the status block, the verdicts, §7 and the ledger,
  and the gap-map entry says so too. `(SUP')` on `R2_open`, `(P-complete)`
  and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'` and `O2` are listed as
  open.
* Exactly `epsilon = 1/20` is used (`K(a,a) = 19/20`, `K(a,b) = 1/60`);
  no other noise rate appears.
* The target branch changes only the note, its verifier and the gap map
  (no Lean file), so there is no new `axiom`, `sorry` or `admit`.
* No merged theorem is contradicted and no claim removed by an earlier
  audit is reintroduced: the frontier is the repaired `190/333/485`
  (never `636/954/1272`), the exact-window figure is the repaired
  `1.13 x 10^11`, the withdrawn `TV <= 1-A^n` step is not used (the note's
  §6 uses `TV <= sqrt(1-A^{2n})`, and the resulting `n D_B >= Lambda_u`
  is correct: `A^{2n} <= 4 eps (1-eps)` gives `2 n D_B >= -ln(4 eps(1-eps)) = 2 Lambda_u`),
  the sub-read blindness is quoted after `R1`, and `Psi^sharp_u` is not
  mentioned (the `O7` sentence repaired by `R-O2P-4` is not reused).
* The identity `TV = ||R||_1/(2h)` is imported from r2-open Lemma 4.1
  (audited) and the pair/ladder uses respect its hypotheses (all differing
  windows share the middle `v`; `P_v` is a probability law, checked at the
  small instance).

## 7. The verifier

`verify_506_x10_o2_sup.py` reruns: `OK: 8528 exact checks passed` in about
`3` s and `53` MB peak. It uses standard library only, exact
`int`/`Fraction`, no floating point in decisions, no randomness, every
block fatal, and a mutation block whose mutations are real semantic
changes.

* **Exact parsing.** The note pins of Block G are exact substrings; the
  pair, profile, matching and cycle objects are compared as exact objects
  (strings, `frozenset`s, `Counter`s, `Fraction`s), not by tolerances.
* **Non-vacuity.** I ran `15` further mutations of the verifier itself
  (data: one `V_BLOCK` letter, connector `TG -> TA`; statement level:
  `tau = 127 -> 128`, `K` off by one, `||R||_1 = 392/75 -> 392/76`, the
  `V_4` TV multiset, `252 -> 253`, `189 -> 190`, `2 -> 3` words,
  `dmin 2 -> 3`, symmetry `9/6 -> 8/7`, `h = 1200 -> 1201`, spectrum size
  `1200 -> 1199`, one repeated `(L-2)`-mer `c -> c+1`,
  `443 -> 444`). `13` of the `15` are caught. The two survivors:
  * a one-letter change of `V_BLOCK` at a position that does not touch the
    connector letters. This is a real sensitivity limit: the verifier
    checks `v` only through derived structure, and the structural claims
    are robust to `v`. It is not a mathematical defect (the note's
    numbers do not depend on the interior letters of `v`), and the datum
    is cross-checked by this audit against the audited
    `verify_506_r2_mass.py` (`v` is the same `398`-mer, checked in my
    verifier);
  * `tau = 127 -> 128`: the instance has no pairs at distance `127` or
    `128`, so the component structure is unchanged. The verifier derives
    `tau = 8L/25 - 1` from `L`; an explicit pin `tau == 127` (as in my
    verifier) would catch it.
* **A vacuous check.** Block C's loop over the non-word candidates
  (`if spec in word_specs: continue; check(spec not in word_specs, ...)`)
  proves nothing. The conclusion it announces (the four non-word
  candidates are not word spectra) is nevertheless established by the
  real checks `len(words) == 2` and six distinct spectra, since `words`
  collects every single-cycle matching. I record it; it is not a
  mathematical error.

## 8. The gap-map update

The `O2` paragraph for this packet states the block theorem, the six
candidates with the exact weight gap `1/1200` against `1/5760000`, the
`400` triangles and `R2_small`/not-`R2_pair` membership, the range
theorem with `1,1,2,6`, the `c = 2` rung in `R2_pair`, the `V_4` minimum
`TV` and the raised frontier, and the `3 N*` compatibility and open
read-based decision. Each of these is what I verified in §1-§6; the
paragraph is labelled **UNAUDITED** in its heading, says "this is a
progress note, not an audit, and it upgrades no label", and does not
change the `O2` label (`OPEN`) or the `E13` entry (`OPEN`). The
`AUDIT-STATUS` quote for this audit is added to the `O2` entry.

## 9. Repairs (R-O2S-1..4)

| Repair | Location | Change |
|---|---|---|
| R-O2S-1 | [x10-o2-sup-506.md](x10-o2-sup-506.md) Theorem 4.1 item 2 | `N_L(S) - N_L(T) = R (x) P_v` corrected to `h (q_S - q_T) = R (x) P_v`; `N_L` is the integer window count, so the old identity was dimensionally wrong. The `TV` value is unchanged. |
| R-O2S-2 | Theorem 5.1, §0 verdict 2, §5 "What remains", ledger Result | "Support recoverable from the exact profile iff `c <= 2`" narrowed to "under the promise `C_506`": at `c = 2` the exact profile leaves two candidates and only the promise keeps the word. |
| R-O2S-3 | x10-o2-sup-506.md, comparison after Theorem 5.2 | The `253/444/646` frontier is attributed to the `V_4` pair and to "a branch complete on `R2_open`", not to the pair `S`, `T` (which gives `190/333/485`). |
| R-O2S-4 | Ledger, Recommended next packet (b) | "upper bound ... (or one above `1.19808e-3`)" corrected: an upper bound must be **below** `1.19808e-3` to refute the `345`-read tag; a lower bound above it together with an `O(nL)` likelihood evaluation would give the tag. |

All four are applied in the note on this audit branch with dated notes.
The audited verifier is unchanged, so its `8528` count is unchanged; it
still passes after the repairs, as does
[verify_506_m2_gap_map.py](verify_506_m2_gap_map.py).

## 10. What this audit does not do

It does not re-audit the imported machinery (wspec/wlist minimal-multiple
rounding, r2-sup2/sup3 `(SUP')` theorems, r2-full Theorem 3.1, r2-open
Lemma 4.1, r2-mass Theorem 4.2, the `(Upoly)` bound); it takes them at
their recorded repaired status. It constructs no branch, proves no lower
bound for general `O(nL)` algorithms, and does not touch `(PSOUND)`,
`X8'`, `O2` or milestone 2. The pair is compatible at `3 N*` and the note
proves no impossibility at the pair; this audit confirms that no such
proof is claimed.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2S-1..4 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
