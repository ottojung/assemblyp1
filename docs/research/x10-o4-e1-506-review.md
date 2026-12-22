# Independent audit of `x10-o4-e1-506.md`: the `E <= 1` stratum of `RES \ H_R1` at `B = L`, the tag-22 reduction, the intersection at `4^9`, and the `E = 1` sharing obstruction (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4E1-1--R-O4E1-8**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-22, branch `research/506-s50-o4e1audit-20261222`, based on
`origin/research/506-s50-o4e1-20261222` (`2a029d9f`) with
`origin/optimal-noisy` (`6dd93537`) merged first (it is an ancestor of the
target). I did not write the audited note and I did not reuse its verifier
code: my verifier is
[verify_506_x10_o4_e1_audit.py](verify_506_x10_o4_e1_audit.py) (standard
library only, exact integers and `Fraction`s, written from the definitions;
whole-statement pins with occurrence counts, `12` statement-level note
mutations and `10` packet-verifier source mutations, all caught).

Audit target: [x10-o4-e1-506.md](x10-o4-e1-506.md) at
`origin/research/506-s50-o4e1-20261222` (`2a029d9f`), companion verifier
[verify_506_x10_o4_e1.py](verify_506_x10_o4_e1.py), and the O4/E22 entries of
[m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The `E <= 1` intersection at `L >= 400`: exact statement, range, side conditions, proof line by line | **PASS with repairs R-O4E1-1, R-O4E1-2, R-O4E1-3, R-O4E1-4, R-O4E1-5**. The intersection itself is exact: `E(T_S) <= E(S)` (Lemma 2.1) is right, `{E <= 1} cap (RES \ H_R1) = H_T u ({E = 1} cap (RES \ H_R1))` is right, and Theorem 4.1's `L = 4^9` statement is right. Three things were wrong: the `(P-complete)` step cited Theorem 3.4 at `E(T) <= 1` although Theorem 3.4 needs `E <= 1` (it is false at `E(T) <= 1`, with exact counterexamples at `L = 17` and `L = 400`); the `(P-sound)` clause was the general `H_10` clause that R-O4SL-3 had removed; and the nonemptiness at `L = 4^9` was upgraded to every `L >= 400`. Lemma 2.2 also claimed `{E(T) = 0}` equals `{E = 0}` on the piece, which is unproved and false in general. All are narrowed. |
| 2 | Interaction with the piece (or O5): exactly what is claimed, nothing outside the intersection | **PASS with repairs R-O4E1-2, R-O4E1-5**. The note keeps `B = L`, says explicitly that `E(T_S) >= 2` is outside the soundness class, that the `|S| < L` part belongs to O5/E23, and that the other E22 pieces and `L in [400, 2000)` are open. The `E(T) <= 1` overreach was a stratum claim (a home class), not a piece claim, and is narrowed; the O5 text is untouched. |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with own code | **PASS**. The packet verifier reruns green at `3731766` checks default, `3736094` with `--long` and `15` with `--mutations`, every total asserted. My independent verifier recomputes the gate arithmetic, the binary candidate census `L = 10..15`, the excess/sharing identities on `66` thousand words, the binary `E = 1` census `L = 11..15`, and every pinned statistic of `WORD_E1`; no discrepancy. The packet verifier's `[B]` census does not test the theorem it is said to test (item 7). |
| 4 | Imports: every imported statement at its audited scope, in repaired form; no removed claim reintroduced | **PASS with repair R-O4E1-1**. The eleven import rows are the merged statements at their repaired scopes (`(I-PV)`, `(I-SPEC)`, `(I-YARD)` from composition3; `(I-FE)` Theorem A1; `(I-LN2)`; `(I-DEF)`; `(I-T22-SOUND)`/`(I-T22-UNIQ)`/`(I-T22-COMP)` with R-O4SL-3/4/5 in force; `(I-HT)` at `L = 4^9`). The one removed claim that reappeared was the general `H_10` `(P-sound)` clause of R-O4SL-3, in Theorem 3.1(1); it is removed again. |
| 5 | Failed approaches recorded, not used | **PASS**. Section 7 records the uniform `3`-successor design (impossible at `L = 400`), random `E = 1` words (all in `A_dag`), the `E <= 1` route as a closure, pair-only separation, fixed-order statistics at the recorded scopes, the whole-read `10`-mer threshold and linear spectrum inversion. None is used as a positive premise; the whole-read `10`-mer front end that is used is the audited `E(T) <= 1` Lemma 3.2 of the slice note, not the obstructed threshold route. |
| 6 | Scope: O4 stays OPEN, E22 stays OPEN, `(Info-Upper)` stays a conjecture, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom, sorry or admit | **PASS**. O4 and E22 are kept **OPEN**, E22's entry stays `LABEL: OPEN`, no leaf is upgraded, milestone 2 is not claimed; every `eps`/`epsilon` occurrence is `1/20`; no `axiom`, `sorry` or `admit` occurs in the note or either verifier; no Lean change and no general lower bound are claimed. |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least `10` further mutations including statement-level ones | **PASS with repair R-O4E1-8 (defects recorded, not applied to the packet verifier)**. Both totals are asserted per mode; `ok`/`eq` raise `SystemExit` and there is no handler around the blocks; every pin is an exact value comparison. Defects: `[B]` checks the singleton claim at `E(T) <= 1` (the wrong hypothesis; false at `L = 17`), `[A]` checks `37800 <= 90000` instead of the needed `37800 <= 48000`, `[C]`'s reachability check is vacuous at every tested `L` (a minimum distinct out-degree `>= 2` would force `V8 >= 256 > L`), `[F4]`'s third assertion is a tautology, the note's `[B]`/`[D]` ranges omit `--long`, and the verifier does not parse the note. My `10` packet-verifier mutations are all caught (each run fails through an assertion); my `12` note-statement mutations are caught by exact pins (the packet verifier would not catch them). |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair R-O4E1-2 (recorded in the audit paragraph)**. The author's paragraph is labelled **unaudited**, cites the note, keeps O4/E22 **OPEN** and upgrades nothing; its numbers are accurate. Its "`E(T) <= 1` stratum fully decoded" and "superseding ... for `E = 0`" sentences repeat the repaired overclaims; this audit appends a correcting `AUDIT-STATUS` and does not upgrade any label. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4E1-1-R-O4E1-8 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock, the O4 and E22 entries of the gap map (all
`AUDIT-STATUS` paragraphs), the target note and its verifier, and the merged
sources it cites or that constrain it:
[x10-o4-slice-506.md](x10-o4-slice-506.md) with
[x10-o4-slice-506-review.md](x10-o4-slice-506-review.md),
[composition3-promise-506.md](composition3-promise-506.md),
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
Theorem A1, [full-read-dispatch-506.md](full-read-dispatch-506.md),
[x10-shiftmass-506.md](x10-shiftmass-506.md) Section 1,
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) with
[full-read-bl-anchor-reaudit-506.md](full-read-bl-anchor-reaudit-506.md),
[x10-decoder-506.md](x10-decoder-506.md),
[x10-res-506.md](x10-res-506.md) with
[x10-res-audit-506.md](x10-res-audit-506.md), and the O4 notes
[x10-o4-whole-506.md](x10-o4-whole-506.md),
[x10-o4-sep2-506.md](x10-o4-sep2-506.md),
[x10-o4-k4-506.md](x10-o4-k4-506.md),
[x10-o4-resid-506.md](x10-o4-resid-506.md),
[x10-o4-pcomp-506.md](x10-o4-pcomp-506.md) with their reviews and the
earlier O4 entries through the gap map.

I re-derived rather than imported the finite computations (Section 5) and
the two misapplied steps (Section 2). I imported only the merged statements
of the note's Section 2 table, with their repairs: in particular `(I-SPEC)`
at `h = L`, `(I-FE)` at exponent `v`, `(I-T22-SOUND)` on `E(T_S) <= 1` and
`(I-T22-UNIQ)` on `E <= 1`.

## 2. The central finding: the singleton step is at the wrong excess (repair R-O4E1-2)

The note's `(P-complete)` argument is: on the whole-read good event
`P_T = T_S`; "at `E(T_S) <= 1` the list of rotation classes with `10`-mer
multiset `T_S` is a singleton (audited Theorem 3.4 of the slice note)". But
slice Theorem 3.4 is: *let `S` be primitive with `E <= 1` and `L >= 11`;
then `T_S` determines `S` up to rotation*, where `E = L - |supp D_9|` is the
`9`-mer excess. Its proof is the BEST-theorem argument at `sum_v (d_v - 1) = E`.
The note's home class is `H_{E<=1}^T = {E(T_S) <= 1}` with
`E(T_S) = L - |supp T_S|`, and `E(T) <= E` does **not** imply `E <= 1`.

Two exact counterexamples to the singleton claim at `E(T) <= 1`:

* `L = 17`, `S = A^6 C A^5 C A^3 C`. Every `10`-mer occurs once
  (`E(T) = 0`) but `A^9` occurs three times with three distinct successors,
  so `E = 2`. The word `A^6 C A^3 C A^5 C` is primitive, is not a rotation of
  `S`, and has the same `10`-mer multiset. The census of all `2^17` words
  finds exactly these two rotation classes in the group.
* `L = 400`. Take a `389`-cycle, a `2`-cycle and a `9`-cycle through one
  `9`-mer vertex in the de Bruijn graph; the `400` edges are distinct, the
  graph is Eulerian and the shared vertex has out-degree `3`, so BEST gives
  `(3-1)! = 2` Euler circuits from a fixed edge. The two circuits
  `main + 2-cycle + 9-cycle` and `main + 9-cycle + 2-cycle` are primitive
  words of length `400` in distinct rotation classes with the same
  `10`-mer multiset and `E(T) = 0`. This is checked edge by edge in my
  verifier `[D]`.

Consequences, all applied in the note:

* the candidate list is not a singleton at `E(T) <= 1`, so the separation
  hypothesis is not vacuous there; with the empty `Lambda` the step-5
  enumeration finds two classes and `check_22` rejects. `(P-complete)` is
  not proved on `H_{E<=1}^T`, and the empty-`Lambda` branch is not complete
  there.
* the argument **does** work on `H_{E<=1}` (the `9`-mer excess), where
  Theorem 3.4 applies; `E <= 1` implies `E(T) <= 1`, so the audited
  `(P-sound)` on `E(T) <= 1` covers it. This is exactly the stratum that the
  slice note's Section 7 item 3 asks about, so the headline result on the
  intersection survives in the narrowed form.
* the note's `[B]` block checks `E(T) <= 1`, not `E <= 1`; it passes only
  because the first `E(T) <= 1` counterexample in the binary census is at
  `L = 17`. It is not the finite form of Theorem 3.4.

## 3. The other repairs

* **R-O4E1-1 (the general `(P-sound)` clause).** Theorem 3.1(1) was stated
  "for every `L >= 2`, every `S in C_506` with `|S| = L`". That is the
  general `H_10` clause that repair R-O4SL-3 left **OPEN** (and the note's own
  import row and proof say so). It is narrowed to `L >= 400` and
  `E(T_S) <= 1`.
* **R-O4E1-3 (probability bookkeeping).** The proof concluded
  `1 - 2^{-u-1}` from the front-end event alone. The exact `9`-mer count at
  exponent `u+1` is a second event; the two failure probabilities are each
  at most `2^{-(u+1)}` (Lemma 3.2's proof, and `(I-FE)` at `u+1`, both
  covered by `T22(u,L)`), giving `1 - 2^-u`. The final bound is unchanged.
* **R-O4E1-4 (Lemma 2.2's second display).** It claimed
  `H_T = {E = 0} cap (RES \ H_R1) = {E(T) = 0} cap (RES \ H_R1)`. Only the
  first equality and the inclusion `H_T subset {E(T) = 0}` hold: at
  `L = 17`, `A^6 C A^5 C A^3 C` has `E(T) = 0` and `E = 2`.
* **R-O4E1-5 (the nonemptiness quantifier).** Theorem 4.1 proves
  `H_T != empty` at `L = 4^9`; the Result, Remark 4.2, Section 6 and the
  ledger said the intersection is nonempty "at `L >= 400`" and that this
  "supersedes" the slice note's sentence. It is nonempty at `L = 4^9`, hence
  at some `L >= 400`; for every `L >= 400` (in particular `L = 400`) it is
  not decided. The x10-res audit's F14 already requires the `L = 4^9`
  qualification.
* **R-O4E1-6 (Proposition 5.4(3)).** "Every out-edge `a` of `v`" is false
  for the doubled `9`-mer: `L = 11`, `S = C A A A A C A A A A A`,
  `a = A^4 C A^4`, `occ8(a[:8]) = occ8(a[1:]) = 2`, `s_{a[:8]} = 1`, but
  `c_1(a) = 0 < b_1(a) = 2`. Lemma 5.3 needs `m_a = 1` and the final step
  needs `W(a) > 1/20`, which `A_dag` only asserts for unique `a`; the
  quantifier is narrowed.
* **R-O4E1-7 (`A_dag` scope).** `A_dag(L)` is defined for
  `400 <= L <= 4^9`; Proposition 5.4 now states that range.

## 4. The verifier audit (repair R-O4E1-8, defects recorded but not applied to the packet verifier)

Reruns on this machine (the note's timings are its author's):

| Mode | Checks | Time | Peak RSS |
|---|---|---|---|
| default | `3731766` | `62.5` s | about `14` MB |
| `--long` | `3736094` | `66.6` s | about `14` MB |
| `--mutations` | `15` | `0.75` s | about `14` MB |

What holds: the four totals are asserted per mode; `ok`/`eq` raise
`SystemExit` and there is no `try` around the blocks, so every block failure
is fatal; every pin is an exact integer or `Fraction` comparison (no
substring pins); the blocks are non-vacuous (`[B]`/`[D]` are exhaustive
censuses, `[C]` runs on `267` thousand words, `[E]` is a real `L = 400`
word).

Defects recorded:

1. `[B]` asserts the singleton property at `E(T) <= 1`. That is not slice
   Theorem 3.4's hypothesis, and the statement is false (`L = 17`, above).
   It happens to hold for binary `L <= 15`.
2. `[A]` checks `14000 * 2 + 9800 <= 30000 * 3`; the coefficient chain needs
   `37800 <= (30000 - 14000) * 3 = 48000`. Both are true, but the check does
   not test the step it is listed for.
3. `[C]`'s `V8 >= dmin ** 8` is vacuous at every tested length: `dmin >= 2`
   would force `V8 >= 2^8 = 256 > L`, so `dmin = 1` always (my verifier asserts
   this explicitly). A mutation to `dmin ** 9` survives, as it must.
4. `[F4]`'s third assertion `not (...) or br_wrong < br_right` has the true
   second disjunct, so it is a tautology.
5. The note's Section 8 lists `[B]` and `[D]` as `L = 10..15`; the default run
   stops at `14` (the verifier's own docstring says `10..14` and `11..14`),
   and `L = 15` needs `--long`.
6. The verifier does not parse the note at all, so statement-level mutations
   of the note survive it. My verifier supplies exact whole-statement pins.

Mutation campaign. My verifier `[H]` applies `10` source mutations to
`verify_506_x10_o4_e1.py` (gate constant, `T22` pin, reachability constant,
group pin, `E9` definition, excess identity, sharing identity, census pin,
threshold pin, `2^9` exponent) and runs each: all `10` fail through an
asserted check. My verifier `[G]` pins `20` whole statements of the repaired
note and applies `12` statement-level mutations (`O4` OPEN to CLOSED, `E22`
OPEN, `(Info-Upper)` conjecture, milestone completion, `eps = 1/20`,
nonemptiness, the `E <= 1` home class, the `L >= 400` side condition, Lemma
2.2, the `m_a = 1` quantifier, the `E = 1` open status, the gate); every
mutation breaks its pin.

## 5. Independent computations

My verifier is [verify_506_x10_o4_e1_audit.py](verify_506_x10_o4_e1_audit.py).
It runs in `62` s default (`1004123` exact checks), `70` s with `--long`
(`1008412`), and about `57` s in `--mutations` mode, with peak RSS under
`20` MB. It reuses no code from the packet verifier (different word
representation, different census construction, different counterexample).
It reproduces, with its own code:

* `[A]` `b(400) = 9`, `b(4^9) = 18`, `T22(3,400) = 63280000`,
  `T22(4,400) = 68880000`, `T22(3,4^9) = 64592281600`; rational `e` and
  `ln 2` brackets by two different series (`sum 1/k!` with a geometric tail
  and `2 atanh(1/3)`), `8 > e^2`, `2^10 < e^7`, `e^5 < 400 < e^6`, the
  absorption `28000 + 9800 <= 16000 * 3` and `14700 <= 30000`, the exact
  conversion `3 x 10^12 * 10^-8 = 3 x 10^4`, `48001 n L >= L`, and
  `2^8 = 256 <= 400 < 6561 = 3^8`.
* `[B]` the binary primitive census grouped by `10`-mer multiset for
  `L = 10..15` (`L = 15` under `--long`): group counts `99, 186, 335, 630, 1161, 2182`, `9`-mer-excess
  `E = 1` group counts `0, 10, 6, 18, 36, 106`, and a singleton list for
  every group with `E <= 1`; plus the `L = 17` two-class witness.
* `[C]` on every binary word `L = 10..12` and every ternary word
  `{A,C,G}` at `L = 10`: `E_8 = E_9 + (M_9 - V_8)`, `E_8 >= E_9`,
  `V_8 >= d^8` (and `d = 1`), `W(a) >= b_1(a)/60` for every unique `a`, and
  the exact sharing-sum identity; plus the `A^4 C A^4` counterexample.
* `[D]` the `L = 400` two-class Eulerian construction.
* `[E]` the exhaustive binary `E = 1` census `L = 11..15` (`L = 15` under
  `--long`): exact maxima
  `358318080000000, 179159040014520, 170855088487320, 193295808000000,
  339098140800000` (scaled by `60^9`), each `<= 1/20`; none at `L = 10`.
* `[F]` `WORD_E1`: length `400`, `E = 1`, exact minimum
  `W = 13836327992` at `ACGGAAAAA`, counts `(95,103,111,91)`, primitive,
  `R1mult` failing in both readings, multiplicity histogram `{1: 398, 2: 1}`,
  `400` distinct `10`-mers (`E(T) = 0`).

The gate arithmetic is the only place where the note's chain and mine could
differ in the absorption step; the exact checks above agree.

## 6. Repairs made

All are applied to [x10-o4-e1-506.md](x10-o4-e1-506.md) with dated inline
repair notes.

* **R-O4E1-1.** Theorem 3.1(1): narrow the general `H_10` `(P-sound)` clause
  to `L >= 400`, `E(T_S) <= 1` (R-O4SL-3 in force).
* **R-O4E1-2.** Theorem 3.1(2), the Result, Section 6, Section 9 and the
  ledger: narrow the home class from `H_{E<=1}^T` to `H_{E<=1}`; record the
  `L = 17` and `L = 400` counterexamples to the singleton step.
* **R-O4E1-3.** Theorem 3.1's proof: correct the failure probability to
  `2^-u` with both events.
* **R-O4E1-4.** Lemma 2.2: drop the false `{E(T) = 0}` equality.
* **R-O4E1-5.** Result, Remark 4.2, Section 6 and ledger: nonemptiness only
  at `L = 4^9` (hence some `L >= 400`).
* **R-O4E1-6.** Proposition 5.4(3): `m_a = 1` in the out-edge quantifier.
* **R-O4E1-7.** Proposition 5.4: state `A_dag`'s range `400 <= L <= 4^9`.
* **R-O4E1-8.** Section 8: record the packet-verifier defects above; the
  packet verifier is not edited.

## 7. Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, E22 at the slice
  `B = L`, first piece `RES \ H_R1`: decide the `E <= 1` intersection with
  the piece at `L >= 400` (nonemptiness, and whether it is decoded), with
  exact constants, or give the exact obstruction.
- **Result.** The `E <= 1` stratum of the piece is decoded by tag `22` at
  the slice with `C_0 = c_q = 3 x 10^12` and `O(nL)` work, because at `E <= 1`
  the candidate list is a singleton (Theorem 3.4) and the separation is
  vacuous; the larger `E(T) <= 1` class is not decoded (the singleton step
  fails at `L = 17` and `L = 400`). The intersection is nonempty at
  `L = 4^9` (`H_T`), hence at some `L >= 400`; it is not decided for every
  `L >= 400`. The `E = 1` structure is proved (excess link, reachability,
  distance-1 sharing bound and sum identity) and the exact sharing
  obstruction is recorded; `{E = 1} cap (RES \ H_R1)` stays **OPEN**. The
  toy census and the pinned `L = 400` word are exact evidence only.
- **Epistemic class.** Independent audit of an analytical research note:
  the narrowed statements are proved from the literal read law and audited
  imports; the finite checks are exact bounded computation (evidence only);
  not Lean-checked; the repaired note is unaudited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`; `L >= 400`; `u >= 3`; Definition P/V; the imports of the note's
  Section 2 at their audited scopes with their repairs in force.
- **Evidence.** Sections 2-5; the packet verifier and my verifier
  [verify_506_x10_o4_e1_audit.py](verify_506_x10_o4_e1_audit.py).
- **Failed approaches.** The uniform `3`-successor design; random `E = 1`
  words; the `E <= 1` route as a closure of the piece; pair-only
  separation; fixed-order statistics at the recorded scopes; the whole-read
  `10`-mer threshold; linear spectrum inversion; and (found here) the
  `E(T) <= 1` singleton route.
- **Recommended next packet.** Decide `{E = 1} cap (RES \ H_R1)` at
  `L = 400`: an explicit member, or a proof that the distance-`>= 2` sharing
  cannot compensate the reachability deficit; or the `E(T) >= 2` part of the
  piece with a non-fixed-order whole-read statistic; or the `B > L` slice
  half (O5).
- **Branch and commit.** `research/506-s50-o4e1audit-20261222`, based on
  `origin/research/506-s50-o4e1-20261222` (`2a029d9f`) with
  `origin/optimal-noisy` (`6dd93537`) merged first; signed commits per
  `AGENTS.md`, pushed by the ssh URL `git@github.com:ottojung/assemblyp1.git`.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O4E1-1-R-O4E1-8; the repaired note is unaudited, O4 and E22 stay OPEN, `(Info-Upper)` stays a conjecture, and milestone 2 is not complete.**
