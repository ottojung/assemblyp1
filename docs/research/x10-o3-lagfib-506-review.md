# Independent audit of `x10-o3-lagfib-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-17, PASS with repairs R-LF1 to R-LF2.**
The audited packet is [x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) (branch
`research/506-s50-o3lagfib-20261217`, tip `85b3198c`), with its verifier
[verify_506_x10_o3_lagfib.py](verify_506_x10_o3_lagfib.py) and the O3
gap-map entry. This review was written on branch
`research/506-s50-o3lagfibaudit-20261217`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_lagfib_audit.py](verify_506_x10_o3_lagfib_audit.py),
written from scratch for this audit with no code shared with the packet
verifier: words are tuples of `0/1` integers (or Python ints with bit `t` =
letter `t`, the mirror of the packet's reversed-word convention), periods use
a KMP failure function, spectra use `Counter` of window tuples, the marker
census enumerates every labelled pattern (all offset sets and all label
assignments, `2306` patterns) instead of reading labels off one position,
and the census is a fresh implementation. Standard library only, exact
integer arithmetic, no randomness. `57874` checks, `OK`, about `8` s
(blocks `A:21 B:10 D:4 E:7 G:495 C:57095 F:24 H:43 I:175`); peak memory far
below `2 GB`. The census cross-check runs `m <= 22` by default and reaches
`m <= 26` with `--census-max 26` (about a minute).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Proposition FIBRE-EXCL; no admissible variant for `m <= 32` | **PASS** |
| 2 | Proposition MARKER-PASS; the printed `w[:G]` reason is not a marker | **PASS** |
| 3 | `q`-orbit necessity: corrected condition, scan, `r = 0`, single-lag counterexample, ROT-CLS-(1) | **PASS** |
| 4 | DICHOTOMY, the `m = 13` example, the missing forms `(S-spectrum)`/`(BAD-FIBRE)` | **PASS** |
| 5 | Uses of O3-rotcls statements; `2m > 64` guard; census rows | **PASS with repair** R-LF1 |
| 6 | Scope: O3 OPEN, no leaf upgraded, no merged theorem contradicted | **PASS** |
| 7 | The packet verifier: rerun and non-vacuity | **PASS with caveats** |

AUDIT-STATUS: <<item 1 **PASS** (FIBRE-EXCL re-derived: S primitive with minimal period 62, spectrum_26(S) = spectrum_26(w^2) = 2 spectrum_26(w), w^2 non-primitive and not a rotation of S, so the all-words fibre is not a singleton; the LAG-FIBRE remark needs neither (a) nor (b); the m <= 32 claim: audited census m <= 30, the committed searcher rerun at m = 31, 32 reproduces 73/8/1/0 and 60/3/0/0 byte-identically, own independent census identical to the committed log to m = 26); item 2 **PASS** (MARKER-PASS reproduced with a complete labelled-pattern enumeration: 2306 patterns, 180 legal markers, every legal marker has count_S = 2, 74 satisfy (b); the marker (0,6,8)/(0,0,1) works and 11 fails (b) at (26,0); w[:G] has 29 offsets and is not a legal marker); item 3 **PASS** (the corrected condition q | k or q | (G-k) is re-derived; the full m <= 40 scan is reproduced independently: 1024 instances, 18689 lag-valid rotations, all in the q-orbit in both forms, all spectrum-proportional, valid offsets {0,q,...,tq}; the r = 0 case via ZERO-LAG is read and regressed; the single-lag counterexample m = 25, L = 21, d = 4, u = 1000, k = 2 is reproduced; ROT-CLS-(1) is correctly stated; the residue-marginal and Go-run remarks are session-only and were not reproduced); item 4 **PASS** (DICHOTOMY re-derived from LAG-FIBRE and primitivity; the m = 13, L = 11, d = 2, u = 01 example is reproduced: eleven rotations share P's spectrum, ten have a bad S-spectrum, only P is lag-valid; (S-spectrum)/(BAD-FIBRE) are the right missing forms and the downstream need is the spectrum conclusion, as the O3-rotcls note itself says); item 5 **PASS with repair** R-LF1 (ROT-GEN/ROT-PER are used at their repaired scope; R-A2's Q_s identity is not actually used, so "are used" is narrowed; N10-ID is not used; the 2m > 64 guard is real: the uint64 emulation at m = 33 gives a BADSPEC for z = P where exact arithmetic is proportional; the m = 31, 32 census rows are reproduced exactly); item 6 **PASS** (O3 stays OPEN, no leaf upgraded, no earlier merged theorem contradicted: the count-one correction refines the audited O3-rotcls reasoning while its conclusion stands, and the m = 31 witness is still inadmissible); item 7 **PASS with caveats** (the packet verifier reruns 57587 checks, OK; 12 of 14 mutations caught; not caught: the lag-range check is insensitive to s >= L-1, and shrinking the Block G width list has no effect since Python integers are exact anyway); O3 stays **OPEN**>>

## 1. Method

- Read the packet note, its verifier, the O3-rotcls note and its audit
  (repairs R-A1 to R-A4), and the imported lemmas at their audited scope:
  LAG-TILE/LAG-FIBRE ([x10-o3-lag-506.md](x10-o3-lag-506.md) §4.2),
  ZERO-LAG ([x10-o3-step-506.md](x10-o3-step-506.md) §4.1), END-LAG/END-SPEC
  ([x10-o3-rot-506.md](x10-o3-rot-506.md) §5.2), C2-FORM/C2-DEFECT
  ([x10-o3-c2-506.md](x10-o3-c2-506.md) §1), TWO-ARC-CLASS
  ([x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) §2.1) and WORDS-INT/ARC/BAL
  ([x10-o3-words-506.md](x10-o3-words-506.md) §2).
- Re-derived every proof step by hand, then wrote an independent verifier
  with different representations and different enumeration strategies
  (Sec. 0 above).
- Reproduced the finite claims: the full `m <= 40` rotation scan, the marker
  census, the `m = 13` and `m = 25` examples, the ZERO-LAG regression, the
  width guard and the census.
- Reran the packet verifier unchanged and mutation-tested copies of it in
  `/tmp` (never the committed file).
- Ran the committed Go census at `m = 31` and `m = 32` and diffed the output
  against the committed log; ran my own census against the committed `m <= 30`
  log.

## 2. Item 1: Proposition FIBRE-EXCL and the `m <= 32` census

**The witness.** `m = 31`, `L = 26`, `d = 2`, `u = 10`, so `G = 29`, `r = 1`,
`h = m - L = 5`, `5m = 155 < 156 = 6L`, `G >= L`,
`w = 1010101010101010101010101010101`,
`P = w[:29] = 10101010101010101010101010101`, `v = 01`,
`z = 01101010101010101010101010110`,
`S = w + v + z`, `T = w + w`. Re-derived and checked exactly: `z` is an
anagram of `P` (15 ones each), `w` and `S` are primitive with
`minperiod(S) = 62 = 2m`, `z - P` is `-1, +1, +1, -1` at `t = 0, 1, 27, 28`,
all lags `1 <= s < 26` vanish, the first failing lag is `s = 26` with
`D = 1`, then `D = -2, 3, -4, 5` at `s = 27..30`, and `w[:G]` occurs twice in
the circular `w`.

**The fibre exclusion (re-derived).** `T = w^2` is a circular word of length
`2m = 62 = |S|`. Since `m = 31 >= L = 26`, every length-`L` window of `w^2`
is a window of `w`, twice, so `spectrum_L(T) = 2 spectrum_L(w)`, and the
packet checks exactly `spectrum_L(S) = spectrum_L(T)`. `T` has period
`m < 2m`, so `T` and every rotation of `T` are non-primitive, while `S` is
primitive; hence `T` is not a rotation of `S`. The fibre of `S` over all
circular words of length `62` therefore contains the distinct rival `T`, is
not a singleton, and `S not in C_506`. This is correct, and it is stronger
than an application of LAG-FIBRE: the proof uses only the fibre property,
not hypotheses `(a)`, `(b)` (the packet's "exactly LAG-FIBRE" is a
description of the argument's shape; LAG-FIBRE's statement does assume
`(a)`, `(b)`, which are not checked for this witness in that paragraph).
The conclusion does not need them.

**The `m <= 32` claim.** An admissible variant must be lag-valid and in
`C_506`; by the above, every lag-valid word with a proportional spectrum is
excluded. The census support is: `m <= 30` the committed audited log
(`362` valid, `0` non-rotations, `0` bad spectra, reproduced as summary lines
by my own census at every `m <= 26`); `m = 31, 32` the committed searcher,
which I reran here: `m = 31` gives `valid=73 multi=8 nonrot=1 bad=0 perL
26:36 27:19 28:11 29:5 30:2` in `8.1` s and `m = 32` gives `valid=60
multi=3 nonrot=0 bad=0 perL 27:27 28:17 29:9 30:5 31:2` in `10.2` s, both
byte-identical to the committed
[verify_506_x10_o3_rotcls_census_ge_l_31_32.txt](verify_506_x10_o3_rotcls_census_ge_l_31_32.txt).
The claim is finite evidence for `m <= 32`, correctly stated with that range;
it is not a proof beyond it. The `m = 33` row of the searcher is correctly
discarded (`2m = 66 > 64`), and my verifier reproduces the mechanism (Sec.
6 below).

**Verdict: PASS.**

## 3. Item 2: Proposition MARKER-PASS

The packet's census enumerates patterns by taking `p in Z_m` and labels
`w[(p + o) mod m]`. My enumeration is independent and complete: every offset
set `D` with `0 in D`, `|D| <= 3`, span `<= floor(19L/20) = 24`, and *every*
label assignment in `{0,1}^{|D|}` (`2306` labelled patterns); a marker is
legal when `count_g = 1`. Any labelled pattern with `count_g >= 1` occurs at
some `p`, so the two enumerations describe the same objects, and both give
exactly `180` legal markers.

Reproduced exactly: every one of the `180` legal markers has
`count_S = 2` (condition `(a)` holds since `h = 2m`); exactly `74` satisfy
condition `(b)` (`count_S(Q_{x,a}) = 2 count_g(Q_{x,a})` for all
`x in Z_31`, `a in {0,1}`); the marker with offsets `(0,6,8)` and labels
`(0,0,1)` is among them; the marker `11` is legal with `count_S = 2` but
fails `(b)` at `x = 26`, `a = 0` (`count_g = count_S = 1`). The word
`w[:G]` has `29` offsets and span `28 > 24`, so it is not a legal marker, and
it also has `count_g = 2`. The packet's conclusion that the count-one
constraint does not exclude the witness is correct.

**Verdict: PASS.**

## 4. Item 3: `q`-orbit necessity

**Corrected condition.** For `z = rot_k(P)` with `0 <= k < G`, ROT-PER's
proof covers the positive representative `0 < k <= G` with `q | k` and the
negative representative `k - G = -j` with `j = G - k > 0`, `q | j`. Hence the
condition covered is `q | k or q | (G - k)`, not the printed
`q | min(k, G-k)` (the two differ when the smaller of `k, G-k` is not the
divisible one; the scan satisfies both). Re-derived: `Delta` is `q`-periodic
and `q | d`, so in the positive case the middle block vanishes and the tail
is `-Delta`; in the negative case the head is `Delta` and the rest vanishes.
The `k = 0` case is R-A1's `b = Delta ++ 0^G`. The packet's correction is
right.

**The exact scan.** My own implementation reproduces the packet's numbers
exactly: every `G >= L` instance with `m <= 40`, `u` one per rotation class,
gives `1024` instances and `18689` lag-valid rotations, and for every
lag-valid rotation `k`: `q | k or q | (G-k)`; `q | min(k, G-k)`; and
`spectrum_L(w + v + rot_k(P)) = 2 spectrum_L(w)`. For every instance the
valid offsets `{min(k,G-k)}` are exactly `{0, q, ..., t q}`. The `t = 0`
example `m = 13, L = 11, d = 2, u = 01` and the `t = 6` example
`m = 26, L = 24, d = 2, u = 10` are checked separately.

**The `r = 0` case.** ZERO-LAG (imported audited, `G >= d`, `z ~ P`,
`D_d = 0`) gives `z = P`; `d < L` in the regime, so lag-validity includes
`s = d`, and `k = 0` is in the `q`-orbit. Correct. My Block F regresses it
(`24` checks over `m <= 14`, every anagram with `D_d = 0` is `P`).

**The single-lag counterexample.** `m = 25`, `L = 21`, `d = 4`, `u = 1000`
(`q = 4`), `G = 21`, `k = 2`: reproduced exactly, `D_{L-1} = D_20 = 0` but
`D_1 = -1`, and `k` is outside the `q`-orbit. So no single lag, and in
particular not `s = L-1`, can prove the classification.

**ROT-CLS-(1).** The statement ("for every `G >= L` instance and every
`k in [0,G)` with `q ∤ k` and `q ∤ (G-k)`, some lag `1 <= s < L` has
`D_s(rot_k(P)) != 0`") is exactly the missing converse. It is open, and the
packet correctly does not claim it.

**Not reproduced.** The residue-marginal observation (`m = 14`, `d = 2`,
`u = 10`, `k = 1`) and the session-only Go runs (`m <= 40` agreement,
`m <= 56` exploration) are labelled computed/session evidence in the packet;
I did not reproduce them, and they are not load-bearing for any verdict.

**Verdict: PASS.**

## 5. Item 4: DICHOTOMY, the `m = 13` example, the missing forms

**DICHOTOMY.** If `S` is primitive, satisfies the normal-form lag hypotheses
and lies in `C_506`, and `spectrum_L(S) = 2 spectrum_L(w) = spectrum_L(w^2)`
(`m >= L`), then LAG-FIBRE (imported audited) makes `w^2` a rotation of `S`,
contradicting primitivity. Re-derived; correct. My Block H checks the
premises on `m <= 16`: `spectrum_L(w^2) = 2 spectrum_L(w)`, and for every
lag-valid anagram with a proportional spectrum and primitive `S`, `w^2` is
not a rotation of `S` (`40` good-spectrum instances, `2` of them with
primitive `S`).

**The `m = 13` example.** Reproduced exactly: `m = 13`, `L = 11`, `d = 2`,
`u = 01`, `G = 11 = L`; the eleven rotations of `P` share `P`'s circular
spectrum; ten of the eleven give a bad `S`-spectrum; the only good one is
`P`; and the only lag-valid rotation is `k = 0`. Since `q = 2` and every
`k` satisfies `q | k` or `q | (G-k)`, this correctly shows that `q`-orbit
membership alone does not extend END-SPEC's spectrum conclusion.

**The missing forms.** `(S-spectrum)`: every lag-valid gap word has
`spectrum_L(w + v + z) = 2 spectrum_L(w)`. `(BAD-FIBRE)`: every lag-valid
`z` with a bad spectrum has a non-singleton fibre at `S = w + v + z`.
`(S-spectrum)` implies the `c = 2` case by LAG-FIBRE; `(BAD-FIBRE)` implies it
by DICHOTOMY. Both are open, and neither is proved here. The claim that the
downstream need is the spectrum conclusion, not rotation membership, agrees
with the O3-rotcls note §5 (the chain
`lag-valid => rotation => end swap => TOP => spectrum` is broken at the first
two arrows, and the last is END-SPEC, which covers only the end-swap orbit).

**Verdict: PASS.**

## 6. Item 5: uses of the O3-rotcls statements, the width guard, the census

- **Repaired forms only.** The note uses ROT-GEN and ROT-PER at the audited
  scope (positive representative `q | k`, negative `q | j`) and states the
  corrected condition. R-A1's `k = 0` defect is quoted, not used. R-A2's
  `Q_s` identity (valid only for `1 <= s <= m-k`) is **not used anywhere** in
  the note; the sentence "are used" is narrowed to "are respected" (R-LF1).
  The corrected N10-ID is not used either (it is listed in the ledger only),
  so no unrepaired form is used.
- **The `2m > 64` guard.** Block G checks exact rotations of Python integers
  at `n = 64, 65, 66, 100, 130`, and the `m <= 40` scan is exact with Python
  integers (the largest width is `80`). My verifier independently emulates
  the Go `uint64` arithmetic at `m = 33`, `d = 5`, `u = 11111`: exact
  arithmetic gives no failing lag and a proportional spectrum for `z = P`,
  while the truncated arithmetic passes the lag check but produces a
  different spectrum (`BADSPEC`). The `m = 33` row is therefore correctly
  discarded.
- **The census rows.** `m = 31` and `m = 32` were rerun and are
  byte-identical to the committed output (Sec. 2); the quoted summary rows
  `73/8/1/0` and `60/3/0/0` match.

**Verdict: PASS with repair R-LF1.**

## 7. Item 6: scope

- `O3` stays **OPEN** in the note's verdict table, its ledger and the gap-map
  entry; no leaf is upgraded; milestone 2 is not claimed.
- No earlier merged theorem is contradicted. The one earlier statement
  touched is the admissibility reason of the audited O3-rotcls packet
  ("`P` is not count-1 in `g = w`"): that fact is true for the specific word
  `w[:G]`, but it is not a necessary condition of `C_506`, and the witness
  does have legal count-1 markers satisfying `(a)`, `(b)`. The packet's
  *conclusion* (the witness is inadmissible) stands, now proved by the fibre
  argument, and the packet says explicitly that it corrects the reason, not
  the conclusion. The rotcls audit's item 5 accepted the older reasoning;
  that acceptance is superseded in part by this audit, not by a change to
  any merged theorem.
- Failed approaches are correctly stated: count-one as the exclusion (refuted
  by `74` markers), the marker `11` (fails `(b)`), the single lag `s = L-1`
  (counterexample), the residue-marginal argument (labelled a computed
  observation), extending END-SPEC by `q`-orbit membership (the `m = 13`
  example) and the `m = 33` census row (overflow).

**Verdict: PASS.**

## 8. Item 7: the packet verifier

Unchanged rerun:
`blocks: A:15 B:11 F:6 G:447 C:57095 E:13`, `57587 checks`, `OK`, `1m2.6s`;
the count is exact (`15+11+6+447+57095+13 = 57587`) and every block runs.

Non-vacuity (copies of single blocks mutated in `/tmp`, full default range):

| Mutation | Caught? |
|---|---|
| A: first failing lag `(26,1)` to `(26,2)` | yes |
| A: `minperiod(S) == 2m` to `== m` | yes |
| A: `S not in rotsT` to `S in rotsT` | yes |
| A: `spectrum(T) == 2 spectrum(w)` to `== spectrum(w)` | yes |
| A: lag range `s >= L` to `s >= L-1` | **no** (the first failure is exactly `s = L = 26`) |
| B: `180` legal markers to `181` | yes |
| B: `74` full markers to `73` | yes |
| B: `(b)` test `cS != 2*cg` to `cS != cg` | yes |
| C: `q \| k or q \| (G-k)` to `q \| k` | yes (`m = 19, L = 16, d = 2, u = 10, k = 15`) |
| C: `min(k,G-k) % q == 0` to `== 1` | yes |
| C: lag-valid gate replaced by `ok = True` | yes (the `q`-orbit check fires) |
| F: `len(bad) == 10` to `9` | yes |
| F: `valid == [0]` to `[]` | yes |
| G: width list `(64,65,66,100,130)` to `(64,)` | **no** (a guard, not a falsifiable claim with exact ints) |

The effective parameter ranges are smaller than the loop bounds: in Blocks
A and B `d <= 2`, in Block C `d <= h <= 6` for `m <= 40`; this is the
`G >= L` regime, not a defect.

**Verdict: PASS with caveats.**

## 9. Repairs applied to the note

- **R-LF1** (§3.1): the repairs R-A1 and R-A2 of the O3-rotcls packet are
  described as "respected", not "used": the note quotes ROT-PER only for its
  defect shape and never uses the `Q_s` identity of ROT-PER-RES.
- **R-LF2** (§4.1): "a lag-valid gap word with a bad spectrum and a singleton
  fibre" is narrowed to "`S in C_506` (a singleton fibre and primitive `S`)":
  a singleton fibre alone does not put `S` in `C_506`.

The Status line, the repair note and the epistemic-class line of the note are
updated to record this audit.

## 10. Ledger

**Question.** Is the O3-lagfib packet (`x10-o3-lagfib-506.md`, verifier,
O3 gap-map entry) correct at its stated scope: the `m = 31` witness excluded
by the fibre and not by count-one; the corrected `q`-orbit condition and its
exact scan; `LAG-FIBRE` at `c = 2` and the exact missing statements; the uses
of the O3-rotcls statements; and the scope?

**Result.** All seven items pass. FIBRE-EXCL is correct (the witness is
primitive with period `62`, has the doubled spectrum and a distinct
non-primitive rival); MARKER-PASS is exact (`180` legal markers, `74` with
`(b)`); the `q`-orbit scan reproduces exactly (`1024` instances, `18689`
lag-valid rotations, all in the `q`-orbit, all spectrum-proportional,
balanced interval); the `r = 0` case, the single-lag counterexample and
ROT-CLS-(1) are correct; DICHOTOMY and the `m = 13` example are correct;
the O3-rotcls uses are at repaired scope, the `2m > 64` guard is real and
the census rows reproduce exactly; O3 stays OPEN and no merged theorem is
contradicted. Two wording statements were narrowed (R-LF1, R-LF2).

**Epistemic class.** Independent audit by a different agent with a
from-scratch verifier; analytical re-derivation for the proofs; exact finite
computation for the scan, the marker census, the examples and the census
cross-check (complete for the stated ranges, not proof beyond them); the
`m = 31, 32` census rows are reproduced with the committed searcher, not
independently recomputed in full (my own census is independent to `m = 26`).
Not Lean-checked.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet in
the defect and finite sections; `G >= L` (`5m < 6L`) in the two-arc
sections; exact arithmetic; `u` one per rotation class in the scans and the
census (the documented convention).

**Evidence.** [verify_506_x10_o3_lagfib_audit.py](verify_506_x10_o3_lagfib_audit.py)
(`57874` checks, `OK`, about `8` s; `--census-max 26` for the deepest
independent census), the packet verifier rerun (`57587` checks, `OK`), the
mutation table of Sec. 8, the Go census reruns at `m = 31, 32`
(byte-identical), and the independent census match to `m = 26`.

**Failed approaches.** (i) Count-one as the exclusion of the witness
(refuted by `74` markers); (ii) the marker `11`; (iii) a single lag,
including `s = L-1`, as a proof of `q`-orbit necessity; (iv) the
residue-marginal argument (not reproduced; labelled a computed observation
by the packet); (v) extending END-SPEC by `q`-orbit membership; (vi) the
`m = 33` census row.

**Recommended next packet.** (i) Prove ROT-CLS-(1) or find a lag-valid
rotation outside the `q`-orbit at `m >= 41`. (ii) Attack `(S-spectrum)` or
`(BAD-FIBRE)` at `c = 2` (a generalised END-SPEC census for the ROT-PER tail
length, or a fibre-first proof). (iii) Only then the `K = 1` equation of
HIGH-ID.

**Branch and commit.** `research/506-s50-o3lagfibaudit-20261217`, based on
`research/506-s50-o3lagfib-20261217` (`85b3198c`) with `origin/optimal-noisy`
merged; this review, the audit verifier, the repaired note and the O3
gap-map audit update are committed there (signed commit, `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-LF1-R-LF2 (applied on this review branch)**
