# Independent audit of x10-o3-forceshort-506.md (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-21, PASS with repairs R-O3FS-1 to
R-O3FS-6.** The audited packet is
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) (branch
`research/506-s50-o3forceshort-20261221` at `da0e557a`, packet commit
`68f88c2e`) with its verifier
[verify_506_x10_o3_forceshort.py](verify_506_x10_o3_forceshort.py) and its O3
gap-map update. This audit was written from scratch: the verifier
[verify_506_x10_o3_forceshort_audit.py](verify_506_x10_o3_forceshort_audit.py)
shares no code with the packet verifier. Where the packet evaluates popcounts
of rotated bit masks, the audit engine represents every `D_s`, `L_s` and
`cut_t` as an exact quadratic form over `p_0..p_{q-1}` (a dictionary of
monomials), builds it from the definitional index maps of the normal form, and
searches `S0` by a Gray-code walk over the cube maintaining the form value and
the per-variable cross sums. The machine is `billy-dev`; every run is exact
integer arithmetic with no randomness and no floating point.

The packet is a member of the audited `c = 2` chain. Its imports were checked
against the repaired statements in force (R-O3FS-4 of this review also records
the two conventions that were implicit): `TWO-ARC-CLASS`
(R-TWOARC-1..5), `C2-FORM`/`C2-DEFECT`/`E-SYSTEM` (R-O3RC2-1),
Lemma E-FIX, Lemma E-RHO0 (R-O3SB-4 for the `s` range), `E-FORCE-0`
(R-O3E-1), `EFORCE-ROTCLS` (R-O3R-3), `CUT-A-KERNEL`, Theorem D-IND
(R-O3L-1..3), Lemma M-IND (proved in the O3-dindfix packet, R-O3DF-1),
Corollary `L-IND` (R-O3L), `LIMIT-REDUCTION` (`d`-free, R-O3L,
R-O3F-2 closed), `TAIL-CUT`/`LIMIT-CONTAIN` (R-O3LZ-1..4), `LIMIT-Z` (a
CONJECTURE, R-O3LZ-2), `E-FORCE-K` (R-O3F-1..4), `S0-FREE`/`S0-BOUND`/
`REMAINDER-UNREACHABLE` (R-O3S0-1..6), Theorem REFL (bijection only,
R-O3SH-2) and Corollary SHORT-FORCE (R-O3SH-1..3).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | What the note claims at the short end: exact ranges and side conditions, Lemma PERIOD line by line, and whether `E-FORCE` for `rho != 0` at the remainder is closed | **PASS with repairs** R-O3FS-3, R-O3FS-4, R-O3FS-6; `E-FORCE` stays **OPEN** for general `q` |
| 2 | Every exact computation: `2660`/`362558`, `19591`, `330`, rerun default/`--deep`/`--mutate`, recomputed independently | **PASS** |
| 3 | Imports used at their audited scope in repaired form; no removed claim reintroduced | **PASS** |
| 4 | Failed approaches recorded, not used, not retried | **PASS with repair** R-O3FS-5 |
| 5 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom/sorry/admit, `c = 3` not started | **PASS** |
| 6 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous; at least `10` further mutations | **PASS** (`16` further mutations: `12` caught, `4` pinned survivors) |
| 7 | The gap-map update: accurate O3 entry text, labelled unaudited, no label upgraded | **PASS** |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3FS-3, R-O3FS-4, R-O3FS-6 (the ranges and side conditions are exact: `PERIOD` is `s >= t` for `t < q`, `FINITE-SYSTEM` is proved only from `PERIOD`, and `SHORT-CLOSE` needs `L <= G` plus `t` non-orbit, which follows from `t < q` and `q ∤ k`; `E-FORCE` for `rho != 0` at `G-k in [1,q-1]`, `q ∤ k`, stays **OPEN** for general `q` -- only `d = q` with `q <= 10` (`q <= 11` deep) is verified, `d >= 2q` is the audited `SHORT-FORCE`, and `rho = 0` is `E-FORCE-0`; the concrete instance `(13,13,66,66,60)` is decided: the audit computes `S0(13,1,6) = 1 <= 18`, so `SHORT-CLOSE` applies, and the note is narrowed); item 2 **PASS** (every exact computation reproduced by the independent form engine: `A` `168/168/42256`, `B` `2660/362558` with all `2660` identities equal as whole forms, `C` `19591/1925/55`, `D` `330` exact `S0` values with the pinned maxima, digest and argmax, `E` `18,666,200`, `F` `1392/4950`, `G` the two instances and `80` REFL pairs; deep `B` `3542/577346`, `C` `35945/3731/78`, `D` `440`); item 3 **PASS** (every used import is at its audited scope in repaired form -- `LIMIT-REDUCTION` `d`-free, `REFL` bijection only, `M-IND`/`L-IND` as proved, `EFORCE-ROTCLS` R-O3R-3, `E-RHO0` with R-O3SB-4 -- and no removed claim is reintroduced: `LIMIT-FORCE(1)` is recorded false, `LIMIT-Z` is a conjecture, the set equality and the fixed-instance span stay unproved, and the `d`-step periodicity is not used; unused listed theorems are harmless); item 4 **PASS with repair** R-O3FS-5 (no obstruction is used or retried; the unrestricted periodicity refuted earlier -- `539` of `1024` at `q = 8` -- is now recorded, and `PERIOD` is the restricted statement `s >= t`, `t < q`); item 5 **PASS** (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean, axiom, `sorry` or `admit`, `c = 3` NOT STARTED); item 6 **PASS** (packet verifier rerun: default `OK`, `--deep` `OK`, `--mutate` `10/10`, peak about `17` MB; every count is pinned, every block failure is fatal through `check`/`main`, arguments are exact membership with no substring test, and the checks are non-vacuous; `16` further mutations on copies: `12` caught, the `4` survivors are the sufficient `S0` cap, two weaker true checks and the valid `limit_G` step `2q`); item 7 **PASS** (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN` and O3 stays `OPEN`; the `q = 11` maximum is `--deep` only); `O3` stays **OPEN**>>

## 1. Item 1: the short-end claims, the ranges and Lemma PERIOD

### 1.1 What is claimed, and the exact ranges

The packet attacks the remainder `G-k in [1,q-1]`, `q ∤ k`, of `E-FORCE` at
`d = q`, `c = 2`, `rho != 0`. The exact remainder set is
`{k : G-k in [1,q-1], q ∤ k}` (R-O3S0-1): `k = G-q` has `q | (G-k)` and is an
orbit, so it is excluded. At `d = q`, admissibility `5m < 6L`, `L <= G` gives
`G > 5q`, `G >= 5q+1`, `L >= 5q+1`, and on the remainder
`k >= G-q+1 >= 4q+2`. I recomputed these inequalities (`H` block and by
hand); they are exact.

**Lemma PERIOD.** Stated as `L_{s+q}(q,rho,t) = L_s(q,rho,t)` for every
`s >= t`, `q >= 2`, `rho in [0,q)`, `1 <= t < q`, as quadratic forms in `p`.
It is **COMPUTED exact**, not proved: Block C checks `s in [t,4q]` at basis
points, which is complete for each scanned `q` by BASIS-2, and covers three
full periods. My Block C checks the same range by comparing whole forms
(stronger) and reproduces `19591` equalities, `1925` failures for `s < t`,
and `55` sharp `(q,t)` pairs at `q <= 12`; `--deep` gives
`35945`/`3731`/`78` at `q <= 14`. The threshold is genuinely sharp: at
`s = t-1` some `rho` is non-periodic for every `t >= 2` in range. The proof
of Proposition FINITE-SYSTEM from PERIOD is correct line by line: for
`s >= t` reduce `s` modulo `q` into `[t,t+q-1]`, and `L_1..L_{t-1}` are
included in the finite system, so the infinite system is exactly
`{L_1,...,L_{q+t-1}}`; then `S0 <= q+t-1` is exactly "no primitive common
zero", by the definition of `S0`.

**Is `E-FORCE` for `rho != 0` at the remainder closed?** No, it is **OPEN**
for general `q`, as the note says. What is actually closed:
`rho = 0` is `E-FORCE-0` (audited); `d >= 2q` is Corollary SHORT-FORCE
(audited); and at `d = q` the remainder is verified only for `q <= 10`
(`q <= 11` with `--deep`) by the exact `S0` table plus SHORT-CLOSE. The note
does not claim general closure and ends "O3 stays OPEN".

### 1.2 Corollary SHORT-CLOSE

Re-derived: at the remainder, `t = G-k` satisfies `q ∤ t` (`t < q`) and
`q ∤ (G-t) = q ∤ k`, so `t` is non-orbit (R-O3SB-5); `S0 <= q+t-1 <= 2q-2`
gives `S0 <= 4q <= L-q-1` and `G >= 5q+1 >= S0+q+t`. `LIMIT-REDUCTION`
(`d`-free) then gives `E-FORCE` at `t`, REFL transfers it to `k`,
`EFORCE-ROTCLS` gives `ROT-CLS-(1)` at `t`, and REFL transfers it back. The
argument is correct. Two hypotheses were implicit and are now stated
(R-O3FS-4): `L <= G` (the two-arc regime), and `E-FORCE` at a non-orbit `k`
(it is false at orbit `k`: `q = 2`, `d = 2`, `G = L = 12`, `k = 2` has the
primitive E-zeros `10`, `01`). Block E checks the arithmetic inequalities
(`18,666,200` of them, reproduced), not the non-orbit or REFL conditions;
those are immediate.

### 1.3 The proposed obstruction instance (R-O3FS-3)

The note proposes `(q,d,G,L,k) = (13,13,66,66,60)` as an instance where every
known route fails, and says the `t`-route needs the exact `S0(13,1,6)`, which
is not computed since the table stops at `q = 11`. The arithmetic is exact
(`m = 79`, `5m = 395 < 396 = 6L`, `rho = 1`, `t = 6`, `k mod 13 = 8`), but the
instance is **not** an obstruction: my Block H computes the exact
`S0(13,1,6) = 1`, so `S0 <= q+t-1 = 18`, and every side condition of
SHORT-CLOSE holds (`L-q-1 = 52 >= 4q = 52`, `G = 66 >= 20`). The instance is
therefore decided by the note's own corollary. I also computed `S0` for every
`(rho,t)` at `q = 12` and `q = 13` (exploratory, beyond the packet's range):
the maxima are `14` and `21`, and **no** case has `S0 > q+t-1`. The note is
narrowed to say the value is not computed *in the note* and that the audit's
value decides the instance. This does not weaken any theorem: the general
bound `S0 <= q+t-1` stays OPEN.

### 1.4 Conditionality of the word "exactly" (R-O3FS-6)

The title, bullet (1) and ledger Result said the E-system is "exactly" a
finite limit system and the missing input is "exactly" `S0 <= q+t-1`. That is
exact only under PERIOD for all `q`, which is computed (`q <= 14`) but not
proved; FINITE-SYSTEM itself is correctly labelled conditional. The
statements are narrowed to make the condition explicit. Sufficiency
(SHORT-CLOSE) does not need PERIOD.

## 2. Item 2: every exact computation

I reran the packet verifier in all three modes (unchanged file) and recomputed
everything with my own engine:

| quantity | packet pin | audit result |
|---|---|---|
| A degree/basis | `168` cases, `168` agreements, `42256` checks | `168`/`168`/`42256` |
| B ID-CUT | `2660` cases, `362558` coordinates | `2660`/`362558`; all `2660` identities hold as whole quadratic forms, not only at basis points |
| B deep | `3542`, `577346` | `3542`/`577346`, `3542` form equalities |
| C PERIOD | `19591` good, `1925` bad, `55` sharp | `19591`/`1925`/`55` |
| C deep | `35945`, `3731`, `78` | `35945`/`3731`/`78` |
| D exact `S0` | `330` values, maxima `1,2,3,5,5,9,9,13,13`, pinned digest and argmax | identical digest and argmax, all values `<= q+t-1` |
| D deep | `440`, maxima to `17` at `q = 11` | identical digest `(...,210269164122821710)` and argmax `(7,9)` |
| E range arithmetic | `18,666,200` | `18,666,200` |
| F obstructions | `1392` sets, `4950` failures | `1392`/`4950`; `S0(8,4,21) = 4`, `S0(8,5,21) = 20` |
| G instances | `(4,21,21,3,2,1)`, `(6,32,32,5,2,1)`, `80` REFL pairs | identical |
| R0 (new) | -- | E-RHO0 form `L_s = -sum_c e_c e_{c+s}` and its `q`-periodicity at `q <= 8`, `672` cases |
| X (new) | -- | form engine against a naive definitional pair count, `11232` comparisons |
| H (new) | -- | `S0(13,1,6) = 1` and the SHORT-CLOSE side conditions |

The packet verifier itself: default `OK` in about `38`-`65` s, `--deep` `OK`
in about `80`-`135` s, `--mutate` `OK` (`10/10`), peak about `17` MB. The
timings are load-dependent; the counts are exact.

**Exploratory extensions (beyond the packet's pinned range, not claims of the
note).** My engine also finds: PERIOD holds for `q = 15..18` (`11235`,
`13680`, `16456`, `19584` equalities, `0` failures); ID-CUT holds as a form
identity for `q = 23..26` (`506`, `552`, `600`, `650` cases, `0` mismatches);
the exact `S0` scan at `q = 12,13` has no case exceeding `q+t-1`. These are
finite evidence only and upgrade no label.

## 3. Item 3: imports

Every import that is actually used is at its audited scope in repaired form:

- **LIMIT-REDUCTION** is the `d`-free version (R-O3L); the old fixed-`d`
  reading is not used.
- **REFL** is used only as the bijection `Z_L(G-k) = R(Z_L(k))` preserving
  primitivity and lag-validity; the set equality `Z_L(k) = Z_L(G-k)` is
  explicitly not claimed (R-O3SH-2).
- **M-IND** and **L-IND** justify the limit form: M-IND is the proved
  Corollary of the O3-dindfix packet (R-O3DF-1), L-IND the `d`-independence
  of R-O3L.
- **EFORCE-ROTCLS** is used with R-O3R-3's side conditions.
- **E-RHO0** is used for `rho = 0` with the R-O3SB-4 range; ID-CUT-0 is only
  the `q | s` slice, and the note now attributes the all-`s` periodicity to
  E-RHO0 itself (R-O3FS-5).
- **LIMIT-Z** appears only as a labelled CONJECTURE (R-O3LZ-2/R-O3IC-1);
  **LIMIT-FORCE(1)** is recorded false (R-O3RZ-1) and never used; the
  fixed-instance span is recorded false near `G` (R-O3S-5) and never used;
  TAIL-CUT, LIMIT-CONTAIN, E-FORCE-K and BRIDGE appear only in the
  obstruction list; the `d`-step periodicity of R-O3S-3 is not used.
- Several audited theorems are listed but not used (E-FORCE-SPAN,
  MID-CLOSED-U, BASE-11, POS-CORR, ROT-CLS-ZERO/11, S0-FREE, S0-BOUND,
  D-IND, BRIDGE, TRANSFER). Listing an unused audited theorem is harmless;
  none is used outside its scope.

No claim removed by an earlier audit is reintroduced: `LIMIT-Z` is a
conjecture, `LIMIT-FORCE(1)` is false, the set equality and the
fixed-instance span stay unproved, and the `h >= 2d` regime is not claimed.

## 4. Item 4: failed approaches

Each recorded obstruction was checked against the audited notes and none is
used in a proof: the locus-only `d = q` junction split (END-JUNCTION false
off locus at `(2,1,1,1,01)`), TAIL-CUT (`d >= q+k`, `s >= 4d+1`), BRIDGE
(`k <= d-q`), the cross-instance `G-DIFF-POS` (same-instance form refuted at
`(4,8,45,14)`, `p = 0101`: `-4 != 0 = cut_A`, reproduced), the fixed-instance
span (`(4,4,21,21,19)`, ranks `3 < 4`, reproduced), `LIMIT-FORCE(1)`
(`q = 4`, `rho = 2`, `k = 1`, `p = 0011`, `L_1 = 0`, reproduced), the
`G`-only `S0` bound (R-O3SH-1), plain reversal, the set equality, the
word-rotation reduction, the ideal-membership route, and the earlier
Fourier/per-piece/low-`E` routes. None is retried as stated.

**R-O3FS-5.** The unrestricted periodicity `L_{s+q} = L_s` was refuted in
[x10-o3-limit-506.md](x10-o3-limit-506.md) §4 (`539` of `1024` comparisons at
`q = 8` differ). Lemma PERIOD is the restricted statement `s >= t`, `t < q`;
at `q = 8` my Block C finds no failure at all in that region, so the old
count is consistent and concerns the excluded region (`s < t` or `k >= q`).
The note now records this, so the restricted result cannot be mistaken for a
retry of the refuted unrestricted one. The `rho = 0` sentence is also
corrected: the periodicity there is E-RHO0's circulant form for every `s`,
not Theorem ID-CUT-0, which is only the slice `q | s`.

## 5. Item 5: scope

- `O3` and `E16` stay **OPEN**; no leaf is upgraded; milestone 2 is not
  claimed complete.
- Exactly `eps = 1/20` appears; no other noise rate is considered.
- `c = 3` is **NOT STARTED**.
- The packet is docs-only (a note, a Python verifier, and the gap-map
  update): there is no Lean file, and no `axiom`, `sorry` or `admit`.
- `E-FORCE` for `rho != 0` in general and `ROT-CLS-(1)` for `h >= 2d` stay
  OPEN.

## 6. Item 6: the packet verifier

**Rerun (unchanged file).** default `OK`, `--deep` `OK`, `--mutate` `OK`
(`10/10`), about `17` MB peak. Every returned count is compared against
`PINS` (or `DEEP_PINS`); `check` raises `CheckError`, no block catches it, and
`main` returns nonzero unless every pin passes; arguments are parsed by exact
membership (`arg in modes`), and every decision is an exact integer, tuple or
form equality -- there is no substring test. The checks are non-vacuous: my
independent engine reproduces every pin.

**Sixteen further mutations** on temporary copies (the committed packet file
was never modified; the harness is `--packet-mutations` in the audit
verifier). Each mutation is run through the affected block at a reduced but
non-vacuous range and compared with the unmutated result:

| mutation | level | outcome |
|---|---|---|
| ID-CUT sign flipped | statement | caught |
| ID-CUT at `s = q` | statement | caught |
| ID-CUT at `k+1` | statement | caught |
| `T = w + reverse(w)` | definition | caught |
| periodicity threshold `s >= t+1` | statement | caught (count changes) |
| period `q-1` | statement | caught |
| Block C `s` range shortened | range | caught (count changes) |
| primitive filter dropped | statement | caught |
| `S0` cap `6q -> 2q` | weaker cap | survived (a provably sufficient cap: `S0 <= q+t-1 < 2q` on the checked range) |
| `E` `G` range from `5q+2` | range | caught (pin) |
| `E` `G` condition weakened | weaker true check | survived |
| remainder-set filter dropped | statement | caught |
| E-system range shortened in Block G | weaker check | survived (same pinned zeros) |
| REFL offset `rho-1 -> rho` | statement | caught |
| degree-face `s` range shortened | range | caught (checks count) |
| `limit_G` step `q -> 2q` | valid alternative | survived, as it must |

The survivors do not turn a checked statement into a false one: one is a
provably sufficient cap, two are weaker true checks, and one is an equivalent
`G` class (`L_s` is `G`-free). The packet's own ten mutations only exercise
`q = 5` in `--mutate`; these sixteen exercise the affected blocks.

**The audit verifier.** `OK` default in about `44`-`55` s, `--deep` `OK` in
about `72`-`83` s, `--mutate` `12/12`, `--packet-mutations` `12/16` with the
four survivors pinned above, `17` MB peak -- far below `1.5` GB and the
`20`-minute default budget.

## 7. Item 7: the gap-map update

The O3-forceshort paragraph in [m2-gap-map-506.md](m2-gap-map-506.md)
states the figures I reproduce (`q <= 20`/`22`, `2660`/`3542`, `19591`,
`330`/`440`, `18,666,200`), is labelled `UNAUDITED`, and upgrades no label:
`E16` stays `OPEN` and the paragraph ends "O3 stays OPEN; no leaf upgraded;
milestone 2 not complete". Two nuances are recorded here rather than edited
into the unaudited text: the `q = 11` maximum `17` is `--deep` only, and the
degree-2 attribution "(`C2-DEFECT` plus Lemma E-FIX)" is an alternative to
the note's own proof (which goes through `S = w+v+z` and `T = w+w`
directly; both are correct). The paragraph's proposed-instance phrasing
inherits R-O3FS-3. The audit paragraph and the `AUDIT-STATUS` of Sec. 0 are
appended to the O3 entry; `python3 docs/research/verify_506_m2_gap_map.py`
prints `OK`.

## 8. Repairs

- **R-O3FS-1** (verdict row 4; Sec. 2.2). "ID-CUT computed on the full cube"
  is wrong for Block B, which checks the weight-`<= 2` basis points (complete
  by BASIS-2); the full cube is checked only at `q <= 8` (Block A). The
  `42256` counter is the packet's total, `26972` coordinate comparisons plus
  `15284` 3-face sums, not "coordinate checks".
- **R-O3FS-2** (title; verdict rows 7 and 10; bullet (2); Sec. 4.4 heading;
  ledger Result). The `q = 11` maxima and closures are produced only by
  `--deep`; the default run stops at `q = 10`. Every summary now says so.
- **R-O3FS-3** (Sec. 5; bullet (4)). The instance
  `(13,13,66,66,60)` is not an obstruction: the audit computes
  `S0(13,1,6) = 1`, so Corollary SHORT-CLOSE decides it. The "concrete
  instance where every known route fails" claim is withdrawn; the value is
  not computed *in the note*, and the audit's value is recorded.
- **R-O3FS-4** (Sec. 1; Sec. 4.3 statement and proof). `E-FORCE` is meant at
  non-orbit `k` (it is false at orbit `k`), and SHORT-CLOSE needs `L <= G` in
  addition to `5m < 6L`. Block E checks the arithmetic inequalities only; the
  non-orbit and REFL conditions are stated separately.
- **R-O3FS-5** (Sec. 4.1; Failed approaches). The `rho = 0` periodicity is
  E-RHO0's all-`s` circulant form, not ID-CUT-0 (the `q | s` slice); and the
  previously refuted unrestricted periodicity (`539`/`1024` at `q = 8`) is
  recorded as not retried, PERIOD being restricted to `s >= t`, `t < q`.
- **R-O3FS-6** (title; bullet (1); ledger Result). The word "exactly" for the
  finite-system reduction and for the missing bound is conditional on
  PERIOD for all `q`, which is computed but not proved. The condition is now
  explicit; the sufficiency part (SHORT-CLOSE) does not need it.

None of the repairs weakens a theorem or a finite count.

## 9. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, `E16`), `c = 2`, `q ∤ m`: independently audit the
O3-forceshort packet -- what it claims at the short-end remainder of
`E-FORCE` (`G-k in [1,q-1]`, `q ∤ k`, `rho != 0`), the exact range and side
conditions, Lemma PERIOD, every exact computation, the imports, the failed
approaches, the scope, the verifier and the O3 gap-map update.

**Result.** PASS with repairs R-O3FS-1 to R-O3FS-6. The packet does not close
`E-FORCE` for `rho != 0` at the remainder: it stays **OPEN** for general `q`.
What it establishes is exact in the scanned ranges: Lemma BASIS-2 is proved
(so the `ID-CUT` identity is now checked completely at `q <= 20`, deep `22`,
with every case equal as a whole form in my independent engine); Lemma PERIOD
is exact at `q <= 14` in my run but not proved; FINITE-SYSTEM is conditional
on it; SHORT-CLOSE is proved and, with the exact `S0` table (`q <= 10`, deep
`11`), verifies the `d = q` remainder at that range. All pinned counts are
reproduced. The proposed obstruction instance is decided by SHORT-CLOSE
(`S0(13,1,6) = 1`), and the note is narrowed.

**Epistemic class.** Analytical audit with an independent exact computation
and six text repairs. No new theorem.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the audited
imports of the `c = 2` chain at their audited scope; exact arithmetic.

**Evidence.** This file's re-derivations, the independent verifier
[verify_506_x10_o3_forceshort_audit.py](verify_506_x10_o3_forceshort_audit.py)
(`OK` default in about `44`-`55` s, `--deep` `OK` in about `72`-`83` s,
`--mutate` `12/12`, `--packet-mutations` `12/16` with the `4` survivors
pinned, `17` MB peak), the packet verifier rerun in all three modes, and the
`16` packet mutations above.

**Failed approaches.** None new. The packet's recorded obstructions stay in
force and none is retried: locus-only junction split, TAIL-CUT and BRIDGE
hypotheses at `d = q`, cross-instance `G-DIFF-POS`, fixed-instance span near
`G`, `LIMIT-FORCE(1)`, the `G`-only `S0` bound, plain reversal, the set
equality, the word-rotation reduction, the ideal-membership route, and the
unrestricted periodicity (R-O3FS-5).

**Recommended next packet.** (i) Prove Lemma PERIOD for all `q` (`s >= t`,
`t < q`) -- it is the only unproved premise of the exact finite reduction --
or prove the bound `S0(q,rho,t) <= q+t-1` directly, which closes `d = q` by
SHORT-CLOSE without PERIOD. (ii) Prove ID-CUT for all `q`; the basis-point
reduction is no longer the bottleneck. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3forceshortaudit-20261221`, based on
`origin/research/506-s50-o3forceshort-20261221` (`da0e557a`, itself based on
`origin/optimal-noisy`); the review, the audit verifier, the note repairs and
the gap-map update are committed there (signed per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3FS-1 to R-O3FS-6**
