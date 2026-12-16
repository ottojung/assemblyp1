# Independent audit of the O3 general-gap / low-lag / high-lag / census packet (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit; PASS with repairs R-O3CROT-A1 to R-O3CROT-A6.**
Audited packet: [x10-o3-crot-506.md](x10-o3-crot-506.md),
[verify_506_x10_o3_crot.py](verify_506_x10_o3_crot.py),
[verify_506_x10_o3_crot_census.go](verify_506_x10_o3_crot_census.go) with
its committed log
[verify_506_x10_o3_crot_census_gel_02_30.txt](verify_506_x10_o3_crot_census_gel_02_30.txt),
and the O3-crot gap-map entry, on
`origin/research/506-s50-o3crot-20261216` (tip `7ef81e29`, a merge of
`origin/optimal-noisy`). Audit branch `research/506-s50-o3crotaudit-20261216`.
Independent verifier:
[verify_506_x10_o3_crot_audit.py](verify_506_x10_o3_crot_audit.py),
written from scratch (no code shared with the packet verifier; words are
ints with bit `t` = letter `t`, left rotations, `itertools.combinations`
for gap words, spectra as `Counter`s of explicit windows; standard library
only; exact integer arithmetic; no randomness; no floating point in any
decision; `3127770` checks, `OK`, about 2 minutes).

The audit uses the imported results at their audited scopes: WORDS-INT,
WORDS-ARC and WORDS-BAL of [x10-o3-words-506.md](x10-o3-words-506.md);
Theorem TWO-ARC-CLASS with R-TWOARC-1..5 and LAG-TILE, LAG-FIBRE of
[x10-o3-lag-506.md](x10-o3-lag-506.md); C2-FORM, C2-DEFECT with
R-O3C2-1..7 of [x10-o3-c2-506.md](x10-o3-c2-506.md); ROT-BQ, END-LAG,
ROT-SHIFT, SLOT, MATCH, END-SPEC and C2-PREF-STRONG with R-O3ROT-1..3 of
[x10-o3-rot-506.md](x10-o3-rot-506.md). The scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is
unchanged: `eps = 1/20` exactly, all-words fibre convention, `5m < 6L`,
binary alphabet in the finite sections.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | GEN-LOW: general-gap defect identity and the `d = 1` triviality: statements, hypotheses (`5m < 6L`; all-words fibre `C_506`; exact arithmetic in `(a)`, `(b)`, `(lag)`), proofs, imported results at audited scope | **PASS with repair** R-O3CROT-A4 (the `T_s` term of `F_s` is exercised only once in the packet verifier's Block A range; the audit verifier checks the identity at wider scope) |
| 2 | LOW-ROT (computed) and the reduction of C2-ROT to (a) rotation-forcing + (b) rotation-classification; computed part labelled computed | **PASS with repairs** R-O3CROT-A1 (capped `V_low`), R-O3CROT-A2 (the reduction is one implication, not an equivalence; step (a) is OPEN as a universal statement) |
| 3 | HIGH-SPEC (high iff spec for `z = P`, all 107645 instances, `m <= 18`) and PREF-EXT (`D_G = -ham` for every gap word to `m <= 20`, including `G < d`) reproduced independently | **PASS** |
| 4 | Go census to `m <= 30` (362 valid gap words in `G >= L`, all `P`/`rot_{+-d}` spectrum-good; 13 multi-solution triples, four with non-vacuous `TOP_2 = 0` at `d = 3`; 0 non-rotations, 0 bad spectra); searcher logic; cross-validation against the audited `m <= 24` counts (53868/6/0/0 and 192/204); own reproduction | **PASS with repair** R-O3CROT-A5 (the committed log is `-ge-l`; the Sec. 5.3 full-census rows are reproduced here only to `m = 28`) |
| 5 | Listed failed approaches and refutations (single-lag isolation; defect-sum separation in `G < L`, e.g. `D = -7 = -8+1`) | **PASS with repair** R-O3CROT-A3 (the displayed `m = 14` example is false; the numbers belong to another instance) |
| 6 | Scope: O3 OPEN; no leaf upgraded; arbitrary-`z` C2-ROT steps (a) and (b), the `G < L` multiset identity and `c >= 3` labelled open | **PASS with repair** R-O3CROT-A2 (step (a) was labelled only "computed") |
| 7 | The packet verifier rerun; its 3102664 checks (blocks A-F) test the stated claims and are not vacuous | **PASS with repair** R-O3CROT-A6 (block D's `107646` is the number of checks, not instances) |

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3CROT-A4 (GEN-LOW re-derived from C2-DEFECT at its audited scope and checked independently for 38459 instances: every u at m<=10, necklaces above, both G>=L and G<L, m<=14; the d=1 triviality re-derives; the packet's Block A exercises the T_s term at only one (m,L,d,s)); item 2 **PASS with repairs** R-O3CROT-A1, R-O3CROT-A2 (LOW-ROT reproduced to m<=24 with the capped V_low = {D_s = 0, s <= min(L-1,G-d)}: 184 V_low words, all rotations, V_low != V_full in 14 instances; without the cap V_full subset V_low fails; C2-ROT follows from (a)+(b) but is not equivalent to it, and (a) is OPEN as a universal statement); item 3 **PASS** (HIGH-SPEC reproduced exactly: 107645 instances, 1450 hold/hold, 106195 fail/fail, 0 mixed; PREF-EXT reproduced for 2513100 gap words over 467983 instances to m<=20 including G<d, with D_G = 0 => z = P); item 4 **PASS with repair** R-O3CROT-A5 (the committed -ge-l log reproduces byte-identically, 362/13/0/0; my own census gets 53868/6/0/0 and 204 valid words over every u at m<=24, and matches every per-L row of the audited table and every row of Sec. 5.3 for m=25..28; m=29,30 full rows not reproduced; at the four d=3 multis g_0=2, g_1=1, so END-LAG has the single equation TOP_2=0 and END-SPEC one slot t=1, resolved by (B) for u=011 and by (A) for u=001); item 5 **PASS with repair** R-O3CROT-A3 (single-lag non-isolation checked; the displayed m=14, L=12, d=4, u=0111 example gives D=lin=quad=0, the numbers -7=-8+1 occur (first in the m<=18 scan) at m=15, L=13, d=14, u=01011011011011, s=12); item 6 **PASS with repair** R-O3CROT-A2 (O3 stays OPEN, no leaf upgraded, the G<L multiset identity and c>=3 are OPEN; (a) and (b) now both explicitly OPEN); item 7 **PASS with repair** R-O3CROT-A6 (packet verifier rerun: 3102664 checks in about 2 minutes; per-block 13437/114/2981084/107646/315/68; mutations in every block are caught; block D is 107645 instances plus one range assertion); `O3` stays **OPEN**>>

## 1. Lemma GEN-LOW and the `d = 1` case (item 1)

**Statement and proof.** Re-derived independently from Lemma C2-DEFECT at
its audited scope (`X = w` binary length `m`, `A` an anagram of `X`,
`b = A - X`, `0 <= s < m`). With `b = Delta ++ e`, `Delta = v - u` on
`[0, d)` and `e = z - P` on `[d, m)` (the latter because `X[d + t] =
w[d + t] = p[t] = P[t]` for `t < G`), the four support classes of
`Q_s = sum_{j < m-s} b_j b_{j+s}` are exactly (i) both head: `T_s` for
`s < d`, (ii) both tail: `quad_s`, (iii) head-to-tail: `cross_s`, (iv)
tail-to-head: impossible. The linear part splits into the `F_s` head sum
plus `lin_s`. The truncation `j < m - s` never binds in head-to-tail when
`s <= G - d` (`j < d` gives `j + s <= d - 1 + G - d = G - 1 < m`). The
identity is exact; no step uses `L`.

**Independent check.** My verifier checks the identity for `38459`
`((m, L, d, u, z, s))` cases with `m <= 14`, all `u` at `m <= 10` and
necklaces above, for every `G` (both regimes) and every
`s in [1, G-d]`. No failure. The `d = 1` triviality (P constant, `z = P`
its only anagram) is re-derived and checked.

**Repair R-O3CROT-A4 (coverage, not correctness).** The packet's Block A
checks only `G >= L` and necklaces. Over its whole range the term
`1_{s<d} T_s` is nonzero in exactly one case (`m = 13`, `d = 2`, `s = 1`;
`u = 10`, `T_1 = Delta_0 Delta_1 = -1`), so the term is exercised only
once; a mutation setting it to zero is caught by the packet verifier only
because of that single case. The identity itself is not affected.

## 2. LOW-ROT and the two-step reduction (item 2)

**LOW-ROT (computed).** Reproduced independently to `m <= 24`: in the
capped definition `V_low = {z : D_s(z) = 0 for 1 <= s <= min(L-1, G-d)}`,
every `V_low` word is a rotation of `P` (`184` words, including the `d = 1`
instances, where it is immediate), and `V_low != V_full` occurs in `14`
instances. The claim is correctly labelled *computed*, not proved.

**Repair R-O3CROT-A1.** The note defines `V_low` without the `L-1` cap
and asserts `V_full subset V_low`. That is false when `G - d > L - 1`
(equivalently `h >= 2d`): `V_full` only constrains `s < L` while the
uncapped `V_low` also constrains `L <= s <= G-d`. The packet verifier and
the reduction use the capped set; the note now states the cap. The
LOW-ROT conclusion itself is unchanged (the capped set contains the
uncapped one, and all capped words are rotations).

**Repair R-O3CROT-A2.** "Consequently a proof of C2-ROT splits into two
exact steps" is sound as an implication: if (a) every lag-valid `z` is a
rotation and (b) every lag-valid rotation is `P` or an end-swap (whose
spectra are proportional by END-LAG/END-SPEC), then C2-ROT follows. It is
not an equivalence: C2-ROT could hold with a non-rotation lag-valid `z`
whose spectrum is proportional. The ledger's "C2-ROT is exactly steps
(a)+(b)" is narrowed to "follows from". Step (a) is now explicitly
labelled **OPEN** as a universal statement (finite evidence to `m = 24`
only); step (b) was already open except for the end-swap orbit.

## 3. HIGH-SPEC and PREF-EXT (item 3)

**HIGH-SPEC.** Independently reproduced: for `z = P`, `G < L`,
`K = L - G - 1 >= 1`, over all `m <= 18` and necklace `u`, the high lags
`s = G+1, .., L-1` hold iff the length-`L` spectrum of `S` equals twice
that of `w`: `107645` instances, `1450` hold/hold, `106195` fail/fail,
`0` mixed. The equivalence is a finite computation, correctly labelled
computed; the universal implication stays OPEN.

**PREF-EXT.** Independently reproduced: `D_G(z) = -ham(z, P)` for every
gap word in every `G < L` instance with `m <= 20`, including `G < d`
(`2513100` gap words over `467983` instances; `D_G = 0` implies `z = P`
in every instance). The packet's `2981084` checks are these words plus
the `467983` zero checks plus one range assertion, which matches. The
`G < d` case remains OPEN as a theorem (R-O3ROT-1); the finite evidence is
not promoted.

## 4. The Go census (item 4)

**Logic of the searcher.** Checked by reading and by experiment. For fixed
`(m, d, u)` each gap word is enumerated once, `bad(z)` is the first failing
lag (`m` if none), and `z` is a solution for `L` exactly when
`L <= bad(z)`; the length-`L` window multiset of every solution is compared
against two copies of the length-`L` circular spectrum of `w`. The only
pruning (`cap = G` for `z != P` when `m >= 2d`) is exactly Theorem
C2-PREF-STRONG at its audited scope: for `L > G` the lag `s = G` is
imposed and `D_G = -ham < 0`. I checked that pruning changes no solution
set: my own census with and without pruning is identical through `m = 24`
(necklace `u`; through `m = 20` over all `u`), and the packet searcher
with `-no-prune` reproduces its pruned output through `m = 24` (all `u`).

**Independent reproduction with my own code** (a from-scratch Go census,
different conventions: LSB-first words, left rotations, own popcount and
necklace test):

- every `u` up to `m = 24`: `53868` valid words, `6` multi-solution
  instances, `0` non-rotations, `0` bad spectra, and every per-`m` and
  per-`L` row equals the audited twoarc table (e.g. `m = 19`: `2090`,
  `16:1098 17:614 18:342 19:36`; `m = 24`: `21232`,
  `21:6062 22:5330 23:5008 24:4832`);
- `G >= L`, every `u`, `m <= 24`: `204` valid words (`192` instances with
  at least one solution), `6` multi, `0` non-rotations, `0` bad spectra;
- `G >= L`, necklace `u`, `m <= 30`: `362` valid words, `13` multi,
  `0` non-rotations, `0` bad spectra; exactly `336` are `P`, `13`
  `rot_{+d}` and `13` `rot_{-d}`, none another rotation; the 13 multi
  instances are exactly the listed triples with offsets `{0, +d, -d}`;
- full census rows of Sec. 5.3: `m = 25, 26, 27, 28` reproduced exactly
  (`620`, `3760`, `1196`, `6759` with identical per-`L` splits).

The committed `-ge-l` log reproduces byte-identically from the packet
searcher.

**Repair R-O3CROT-A5 (range statement).** The Sec. 5.3 rows for `m = 29`
and `m = 30` were not independently reproduced here: the full census at
those `m` is exponential and the available memory was exhausted by
concurrent work on the host. What is independently reproduced is the full
census through `m = 28` and the `G >= L` census through `m = 30`. Also,
"exactness of each solution set" at the `d = 3` multi instances is the
searcher's enumeration, as the note says; at those four instances
`g_0 = 2` and `g_1 = 1`, so END-LAG has exactly the one equation
`TOP_2 = 0` and END-SPEC exactly one slot `t = 1`, whose disjunction is
decided by (B) for `u = 011` and by (A) for `u = 001` (checked). So the
non-vacuity claim is correct for both theorems, with one slot rather than
an empty extras system.

## 5. Failed approaches and refutations (item 5)

- **Single-lag isolation.** Correct as a qualitative obstruction: no
  `s <= G-d` isolates one coordinate of `e`. My verifier checks that in
  every instance with `m <= 14` the coefficients of
  `lin_s + cross_s + quad_s` in the `e` coordinates have support size
  `>= 2` (so `D_s = 0` never gives a single-coordinate equation).
- **Defect-sum separation in `G < L`.** Correct as a statement, but
  **repair R-O3CROT-A3**: the displayed witness is wrong. At `m = 14`,
  `L = 12`, `d = 4`, `u = 0111` (tuple) one has `G = 10` and the only high
  lag is `s = 11`; there `D = 0`, the linear `Delta` part is `0` and the
  quadratic part is `0`. The numbers `-7 = -8 + 1` occur (first in the
  `m <= 18` scan) at `m = 15`, `L = 13`, `d = 14`,
  `u = 01011011011011` (bit `t` = letter `t`), `s = 12`. The sentence is
  kept with the corrected instance.
- **`P`'s circular spectrum is not sufficient.** Verified: at `m = 13`,
  `L = 11`, `d = 2` there are eleven rotations of `P`, ten with bad
  spectra, and only `P` is lag-valid.
- **Separate pure/one-slip bookkeeping.** Consistent with the audited
  END-SPEC note, where the `m = 19` window coincidence is the recorded
  obstruction; no counterexample found here.

## 6. Scope (item 6)

`O3` stays OPEN and no leaf is upgraded: the note's verdict table and
Sec. 6 say so, and nothing here proves C2-ROT, the `G < L` multiset
identity, the `G < d` case of the one-lag identity, or anything for
`c >= 3`. `WORDS-LAG` stays OPEN for `c = 2`. The only scope repair is
R-O3CROT-A2 (step (a) explicitly OPEN, "exactly" narrowed to "follows
from").

## 7. The packet verifier (item 7)

Rerun: `python3 docs/research/verify_506_x10_o3_crot.py` gives
`OK: 3102664 exact checks passed` in about 2 minutes. Per-block counts
(measured by importing the module): A `13437`, B `114`, C `2981084`,
D `107646`, E `315`, F `68`.

- **Non-vacuity.** Block A exercises real gap words and, once, a nonzero
  `T_s`; Block B checks `112` `V_low` words at `d >= 2`; Block C checks
  `2513100` gap words and `467983` zero instances; Block D has `1450`
  actual high-lag matches; Block E checks `156` valid words; Block F
  checks `30` claimed words plus `8` TOP assertions.
- **Mutation tests.** Copies with a mutation were run (reduced ranges
  where the block is expensive): zeroing the `T_s` term in Block A (462
  failures), negating rotation membership in B (112), flipping the sign
  of `D_G = -ham` in C (2045117), forcing the spectrum side true in D
  (106195), negating rotation membership in E (156), moving one claimed
  offset in F (2). Every block is sensitive to its statement.
- **Repair R-O3CROT-A6.** Sec. 7 says Block D has `107646` instances; the
  verifier makes `107646` checks = `107645` instances plus the nonempty-
  range assertion. The note now says `107645` instances (`107646`
  checks).
- **Coverage limits (not defects).** Block A only `G >= L` over
  necklaces; Block B only `d >= 2` (the `d = 1` case is analytic);
  Block E counts in the labelled necklace convention, while the
  `-all-u` counts (`192`/`204`, `53868`/`6`) come from the Go searcher.

## 8. Repairs applied to the note

- **R-O3CROT-A1.** `V_low` is defined with the cap `min(L-1, G-d)`; the
  `V_full subset V_low` assertion is stated for the capped set.
- **R-O3CROT-A2.** The C2-ROT reduction is stated as an implication from
  (a)+(b), not an equivalence; step (a) is marked OPEN as a universal
  statement (computed to `m <= 24`); the ledger wording is narrowed.
- **R-O3CROT-A3.** The `D = -7 = -8 + 1` witness is replaced by the
  verified `m = 15`, `L = 13`, `d = 14`, `u = 01011011011011`, `s = 12`
  instance (the displayed `m = 14` instance has `D = lin = quad = 0`).
- **R-O3CROT-A4.** Recorded that the packet verifier's Block A exercises
  the `T_s` term only once; no statement change.
- **R-O3CROT-A5.** The Sec. 5.3 scope is stated precisely: the full rows
  are independently reproduced through `m = 28`, the `G >= L` census
  through `m = 30`. At the four `d = 3` multi instances `g_1 = 1`, so both
  END-LAG (`TOP_2 = 0`) and END-SPEC (one slot) have content; the slot
  disjunction is decided by (B) for `u = 011` and by (A) for `u = 001`.
- **R-O3CROT-A6.** Block D's `107646` is the check count; the instance
  count is `107645`.

No proved theorem or finite count is weakened, and no finite count
changes.

## 9. Ledger

**Question.** Independent audit of the O3-crot packet: GEN-LOW and the
`d = 1` triviality; LOW-ROT and the reduction of C2-ROT to (a)+(b);
HIGH-SPEC and PREF-EXT; the Go census to `m = 30`, its cross-validation
and an independent reproduction; the failed approaches; the scope; and
the packet verifier.

**Result.** PASS with repairs R-O3CROT-A1..A6. GEN-LOW is correct and is
the one proved statement; LOW-ROT, HIGH-SPEC and PREF-EXT reproduce exactly
as computations; the `G >= L` census to `m <= 30` and the full census to
`m <= 28` reproduce with my own code, and the audited `m <= 24` counts
(`53868`/`6`/`0`/`0`, `192`/`204`) reproduce exactly. The repairs correct
the uncapped `V_low`, an over-strong "exactly", a false numerical
witness, and two scope/count statements.

**Epistemic class.** Independent audit (PASS with repairs). GEN-LOW stays
an analytical proof; the finite statements stay exact computation,
complete for their ranges only. No Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; imported
WORDS-INT/ARC/BAL, TWO-ARC-CLASS with R-TWOARC-1..5, LAG-TILE,
LAG-FIBRE, C2-FORM, C2-DEFECT with R-O3C2-1..7, ROT-BQ, END-LAG,
ROT-SHIFT, SLOT, MATCH, END-SPEC and C2-PREF-STRONG with R-O3ROT-1..3 at
their audited scopes; all-words fibre convention; binary alphabet in the
finite part; `5m < 6L`.

**Evidence.** [verify_506_x10_o3_crot_audit.py](verify_506_x10_o3_crot_audit.py)
(`3127770` checks, `OK`, about 2 minutes), the packet verifier rerun
(`3102664` checks, `OK`), the packet searcher rerun (committed `-ge-l` log
byte-identical; `-all-u` `m <= 24` gives `53868`/`6`/`0`/`0` and
`-ge-l -all-u` gives `204` valid words), and my own Go census (full census
`m <= 28`, `G >= L` to `m = 30`; all matching the packet).

**Failed approaches.** The displayed `m = 14` defect-sum witness does not
reproduce (`D = 0` there); it is replaced, not rescued. Attempts to
reproduce the full census at `m = 29, 30` ran out of memory on this host
and are recorded as unreproduced rather than retried blindly.

**Recommended next packet.** Prove step (a) universally from GEN-LOW, or
find the first non-rotation low-valid `z` above `m = 24`; prove step (b)
(a lag-valid rotation is `P` or `rot_{+-d}(P)`); derive the `G < L`
multiset identity from the `K` high lags with `z = P` forced; only then
`c = 3`.

**Branch and commit.** `research/506-s50-o3crotaudit-20261216`, based on
`origin/research/506-s50-o3crot-20261216` (`7ef81e29`) with
`origin/optimal-noisy` merged in; this review, the independent verifier
and the repairs are committed there (signed commit; `Co-authored-by` per
AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O3CROT-A1..A6; GEN-LOW is correct, every finite statement reproduces at its stated range or is narrowed to the range reproduced, and no proved theorem is weakened).
