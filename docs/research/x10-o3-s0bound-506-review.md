# Independent audit of x10-o3-s0bound-506.md (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-20, PASS with repairs R-O3SB-1 to
R-O3SB-6.** The audited packet is
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) (branch
`research/506-s50-o3s0bound-20261220`, `00ac0883`) with its verifier
[verify_506_x10_o3_s0bound.py](verify_506_x10_o3_s0bound.py) and its O3
gap-map update. This audit was written from scratch: the verifier
[verify_506_x10_o3_s0bound_audit.py](verify_506_x10_o3_s0bound_audit.py)
shares no code with the packet verifier (an exact integer-convolution engine
for the `2m`-circle pair counts instead of the packet's bit-mask pair counts,
definitional word construction, no imported helper). The machine is
`billy-dev`; every run is exact integer arithmetic with no randomness and no
floating point.

The packet is a member of the audited `c = 2` chain. Its imports are used at
the audited scope recorded in the chain (R-O3RZ-1..2, R-O3S0-1..6,
R-O3SH-1..3, R-O3LZ-1..4, R-O3L-1..6, R-O3F-1..4, R-O3DF-1, R-O3M-1..3,
R-O3S-1..5, R-O3R-1..6, R-O3E-1..3, R-O3B11-1..3 and the base/rotcls
repairs). In particular the repaired forms are the ones in force: the exact
remainder `G-k in [1,q-1]` with `q ∤ k` (R-O3S0-1), the `S0`-conditioned
`E-FORCE`/`ROT-CLS-(1)` consequences (`LIMIT-FORCE(1)` is false, R-O3RZ-1),
the fixed-instance span false near `G` (R-O3S-5), and the `EFORCE-ROTCLS`
side conditions of R-O3R-3.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The identity `L_{q+rho}(q,rho,t) = -cut_t`, its computed range and the PROVED `rho = 0` case | **PASS with repair** R-O3SB-4 |
| 2 | Theorem D-Q-COND and every side condition; clearly conditional | **PASS with repair** R-O3SB-1 |
| 3 | ID-CUT labelled a CONJECTURE for all `q` | **PASS with repair** R-O3SB-6 |
| 4 | The exact hit set and the exact `S0` values, independently reproduced | **PASS with repair** R-O3SB-2 |
| 5 | Failed approaches recorded, not used | **PASS** |
| 6 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, `eps = 1/20`, no axiom/sorry/admit | **PASS** |
| 7 | The verifier: rerun, counts pinned, failures fatal, exact parsing, non-vacuous | **PASS with repairs** R-O3SB-2, R-O3SB-3 |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O3SB-1 |

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3SB-4 (the identity `L_{q+rho}(q,rho,t) = -cut_t` is reproduced for every `rho` and every `t < q` by an independent exact engine: `240` cases / `59384` coordinates at `q <= 9` and `440` / `376824` at `q <= 11`, exactly the packet's pins, with the hit set and `S0` table also reproduced; the `rho = 0` proof from Lemma E-RHO0 is re-derived, E-RHO0 is rechecked at its instance scope (`1440` forms) and the slice at `s = q,2q,3q,4q`; the proof's explicit range `s <= L-q` is extended to every `s` with `q | s`, choosing `L = G` large enough since `L_s` is `(G,d)`-free); item 2 **PASS with repair** R-O3SB-1 (Theorem D-Q-COND is clearly CONDITIONAL on ID-CUT; at the remainder `t = G-k in [1,q-1]` every side condition is exact -- `G > 5q`, `L >= 5q+1`, `S0 <= q+rho <= 2q-1`, `S0 <= L-q-1`, `G >= S0+q+t`, and `t` non-orbit because `q ∤ t` and `q ∤ (G-t) = q ∤ k`; but "every non-orbit k" is not proved: the proof needs `t < q`, and at the admissible non-orbit `(q,d,G,L,k) = (8,8,44,44,21)` the computed `S0(q,rho,k) = 20` gives `G = 44 < 49 = S0+q+k` and `G < 51 = S0+q+t`, so neither reduction applies; the theorem is narrowed to `min(k,G-k) <= q-1`); item 3 **PASS with repair** R-O3SB-6 (ID-CUT is not claimed proved -- the title says the general case is OPEN, verdict rows 5 and 8 are CONDITIONAL/OPEN and the ledger says Conjecture -- and the explicit CONJECTURE label is added at the statement); item 4 **PASS with repair** R-O3SB-2 (the hit set is reproduced exactly -- `1400` lags, `260` hits, `62592` coordinates, `0` exceptions at `q <= 6` -- and the exact `S0` table for all `112`/`168` values with maxima `1,2,3,5,5,9,9` agrees case by case with the packet's table, with `S0 <= q+rho` in every case; but "pinned per case" is false: the packet verifier pins only the count and the maxima, so the full table is pinned only by the audit verifier's digest); item 5 **PASS** (the failed approaches are recorded and none is used: the general-`p` junction split is locus-only (END-JUNCTION false off locus at the pinned `(2,1,1,1,01)`), TAIL-CUT needs `d >= q+k`, BRIDGE needs `k <= d-q`, the same-instance `G-DIFF-POS` form is refuted exactly at `(4,8,45,14)`, `p = 0101` (`D_{G+q}-D_G = -4`, `cut_A = 0`), the fixed-instance span fails near `G` (R-O3S-5), the set equality is not claimed (only the REFL bijection), and no closed form or `L_{s+q} = L_s` periodicity is used); item 6 **PASS** (O3 stays OPEN, no leaf upgraded, milestone 2 not complete, `E-FORCE` and `ROT-CLS-(1)` not claimed unconditionally, exactly `eps = 1/20`, no new axiom/sorry/admit, no repaired claim reintroduced -- `LIMIT-FORCE(1)` is not used, the set equality and the fixed-instance span stay unproved, and the `d`-step periodicity of R-O3S-3 is not revived); item 7 **PASS with repairs** R-O3SB-2, R-O3SB-3 (packet verifier rerun: default `OK` in `19` s, `--deep` `OK` in `32` s, `--mutate` `8/8` caught, `15.2` MB peak; every failure is fatal through `check` and `main`, the argument parsing is exact membership and no substring test is used; but the `E` range-check total is not pinned -- narrowing `G` from `5q+1` to `5q+2` still prints `OK` -- and the exact `S0` values are not pinned -- a `2q` cap and a weakened `S0 = 2q` also survive; the A-D and M pins do catch `q`-range, `cut_t`, primitive-filter, hit-predicate and `s`-range changes, and the independent verifier reproduces every pin with `12/12` mutations caught); item 8 **PASS with repair** R-O3SB-1 (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED` and upgrades no label -- `E16` stays `OPEN` -- but it repeats the "every admissible `d = q` instance with non-orbit `k`" overclaim now narrowed by R-O3SB-1; this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

## 1. Item 1: the identity and the `rho = 0` case (PASS with repair R-O3SB-4)

**Statement.** ID-CUT(q,rho,t): for `q >= 2`, `rho in [0,q)`, `1 <= t < q`,
`L_{q+rho}(q,rho,t) = -cut_t` as quadratic forms modulo `p_i^2 - p_i`. Both
sides are degree-`2` forms in the `q` coordinates; after reduction modulo
`p_i^2 - p_i` they are multilinear, so equality of their evaluation vectors on
the whole cube `{0,1}^q` is equivalent to the form identity. The note's
reduction to `LIMIT-FORCE(q,rho,t,q+rho)` is correct: at a primitive `p`,
`cut_t(p) = 0` makes `t` a period, so `minperiod(p) | gcd(q,t) < q` because
`q ∤ t` (Lemma CUT-A-KERNEL, audited), a contradiction.

**Independent reproduction.** My Block A gives exactly `240` cases and
`59384` coordinates at `q <= 9`, and `440` cases and `376824` coordinates at
`q <= 11` with `--deep`, all coordinates equal; these are the packet's pins.
My Block C reproduces the exact hit set (`1400` lags, `62592` coordinates,
`260` hits, `0` exceptions at `q <= 6`) and my Block D reproduces the exact
`S0` table (Sec. 4 below).

**The `rho = 0` proof.** I re-derived Theorem ID-CUT-0. At `rho = 0` one has
`q | G` and `q | m`, so `P = w[:G]` is the prefix of a `q`-periodic word and
`z_t = P_{(t+k) mod G}` has residue `t+k` modulo `q` (the wrap subtracts
`G ≡ 0`); hence `e_t = z_t - P_t = p_{t+k} - p_t` is `q`-periodic. Lemma
E-RHO0 (audited) then gives, for `1 <= s <= L-q`,
`D_{s+q} - D_s = -sum_{c<q} e_c e_{(c+s) mod q}`; for `q | s` this is
`-sum_c e_c^2 = -cut_k`. The proof is correct. My Block B checks the slice at
`s = q, 2q, 3q, 4q` for `q <= 8` (`112` cases, `12304` coordinates), Block B2
checks the `e`-periodicity and `e_c = p_{c+t} - p_c` (`16848` checks), and
Block B3 rechecks Lemma E-RHO0 itself at its instance scope (`1440` forms).

**R-O3SB-4 (range).** The theorem is stated for every `s >= 1` with `q | s`,
while the proof's display only covers `s <= L-q` at the chosen instance. The
step is immediate but was missing: for an arbitrary fixed `s` choose
`G >= max(s+q+k, 5q+1)` and `L = G`, which is admissible (`5(G+q) < 6G` iff
`G > 5q`); then `s <= G-q = L-q`, and `L_s` is unchanged by M-IND and L-IND.
The note now records it. This is a completion, not a weakening.

The identity for general `rho` is **not** proved; it remains a conjecture.

## 2. Item 2: Theorem D-Q-COND (PASS with repair R-O3SB-1)

**The label.** The theorem is explicitly "conditional on ID-CUT for every q",
and its conclusion is labelled CONDITIONAL in verdict row 6 and in the
ledger. That is correct.

**The remainder case.** For `t := G-k in [1,q-1]` I checked every side
condition exactly:

- admissibility `5m < 6L`, `m = G+q`, `L <= G` gives `G > 5q`, so
  `G >= 5q+1`, and `L > 5(G+q)/6 > 5q`, so `L >= 5q+1`;
- ID-CUT gives `S0 <= q+rho <= 2q-1`;
- `S0 <= 4q <= L-q-1` (from `L >= 5q+1`);
- `G >= 5q+1 >= 3q+t-1 >= S0+q+t` for `t <= q-1`, which is exactly
  LIMIT-REDUCTION's `G` condition at the parameter `t`;
- `t` is non-orbit for the reduction: `q ∤ t` (`t < q`) and
  `q ∤ (G-t) = q ∤ k` (`k` non-orbit);
- LIMIT-REDUCTION (audited `d`-free) at `t`, then REFL transfers `E-FORCE`
  to `k`; EFORCE-ROTCLS at `t` (its side conditions: `L-q-1 >= 1`, automatic,
  and the same non-orbit notion) gives `ROT-CLS-(1)`, transferred by REFL.

My Block E rechecks the range arithmetic for every `q <= 200`, `t < q`,
`G in [5q+1,12q]`: `18,666,200` checks, and the `4q` witness
`(q,t,4q+q+t,G) = (8,7,47,41)`.

**R-O3SB-1 (the general `k` is not covered).** The first line of the proof
is "Put `t := G-k`, so `t in [1,q-1]` (the remainder)". That is only true
when `G-k < q`; for general non-orbit `k` it fails, and so does the reduction
condition at the parameter `t`. Exact witness: `(q,d,G,L,k) = (8,8,44,44,21)`
is admissible (`m = 52`, `5m = 260 < 264 = 6L`, `L = G`) and non-orbit
(`8 ∤ 21`, `8 ∤ 23`), with `rho = 5`, `t = 23 >= q`; the limit
`S0(8,5,21) = 20` (computed, `S0` is `(q,rho,k)`-only by S0-FREE) gives
`G = 44 < 49 = S0+q+k` and `G < 51 = S0+q+t`. So neither the direct
reduction at `k` nor the reduction at `t` followed by REFL applies. This does
not refute the theorem (its conclusion may still hold), but the proof covers
only `min(k,G-k) <= q-1`, and the theorem is now stated so. The same
narrowing is propagated to the title, bullet (1''), verdict rows 6-7,
Sec. 2.5, Sec. 4.1 and the ledger.

**R-O3SB-5 (side condition).** The proof text did not say why the parameter
`t` is non-orbit for LIMIT-REDUCTION; the note now records
`q ∤ t` and `q ∤ (G-t) = q ∤ k`.

## 3. Item 3: ID-CUT as a conjecture (PASS with repair R-O3SB-6)

The note never claims ID-CUT proved for all `q`: the title says "the general
case is OPEN", verdict row 5 is CONDITIONAL, row 8 is OPEN, and the ledger's
epistemic class says "Conjecture: ID-CUT for all `q`". The only proved case is
`rho = 0` (Theorem ID-CUT-0). R-O3SB-6 adds the explicit `CONJECTURE` label at
the statement itself (Sec. 2.1), so the finite computation cannot be mistaken
for a proof. No `Theorem ID-CUT` label exists.

## 4. Item 4: the exact hit set and the exact `S0` values (PASS with repair R-O3SB-2)

**Hit set.** Reproduced exactly by my own engine: for every `q <= 6`, `rho`,
`t < q` and `s in [1,4q]`, `L_s = -cut_t` iff
`[s = rho (mod q) and s >= q+rho]` or `[rho >= 1 and t <= rho and s = rho]`,
with `1400` lags, `62592` coordinates and `260` hits, `0` exceptions.

**`S0` table.** Reproduced for all `112` values at `q <= 7` and all `168` at
`q <= 8` with my own exact scan (cap `4q`); the maxima are `1,2,3,5,5,9,9`.
The full table is identical, case by case, to the packet verifier's table
(`168/168`), and `S0(q,rho,t) <= q+rho` holds in every case -- the exact
consequence ID-CUT would give, so a single failure would have refuted ID-CUT.

**R-O3SB-2 (the "pinned per case" claim is false).** Sec. 6 and the Block D
bullet say the exact `S0` values are "pinned per case in the block and as
maxima in `main`". Block D in fact only checks `v is not None` per case, and
`main` pins the count and the maxima. Replacing the cap `4q` by `2q`, or the
worst-case bound `2q-1` by `2q` in Block E, still prints `OK`. The claim is
corrected; the full table is pinned in my audit verifier by an exact digest.

## 5. Item 5: failed approaches recorded, not used (PASS)

I checked each recorded obstruction against the audited notes and against the
packet's text; none is used in the proof.

- **General-`p` junction split (locus-only).** The split
  `D_s = L1(s) + L2(s)` of [x10-o3-revz-506.md](x10-o3-revz-506.md) Sec. 2.1
  proves the run structure of `b` under `k`-invariance, and Lemma END-JUNCTION
  is only stated at the locus; it is false off it at the pinned
  `(q,k,rho,s,p) = (2,1,1,1,01)`, which reads `1`. The note's description is
  accurate.
- **TAIL-CUT at `d = q`.** Theorem TAIL-CUT needs `d >= q+k` and `s >= 4d+1`;
  at `d = q` and `k >= 1` the first fails, and at `d = 2q` one needs
  `s >= 8q+1 > q+rho`.
- **BRIDGE at `d = q`.** It needs `1 <= k <= d-q`, which is `k <= 0` at
  `d = q`.
- **`G-DIFF-POS` is cross-instance.** Verified exactly by my Block G: at
  `(q,d,G,k) = (4,8,45,14)`, `p = 0101`, the same-instance form is
  `D_{G+q} - D_G = -4` while `cut_A = cut_{14 mod 4} = 0`; this is R-O3M-1's
  witness.
- **Fixed-instance span near `G`.** R-O3S-5 records rank `3 < 4` at
  `(q,d,G,L,k) = (4,4,21,21,19)`; the note cites it and does not use a span
  certificate.
- **Set equality `Z_L(k) = Z_L(G-k)`.** Only the REFL bijection is proved
  (Theorem REFL); the note says so and does not use the set equality.
- **Word-rotation reduction of `rho` to `0`, closed form, `L_{s+q} = L_s`.**
  Recorded as not exact; the `539` of `1024` non-periodicity count is the one
  of [x10-o3-limit-506.md](x10-o3-limit-506.md) Sec. 4 (R-O3LZ-3), and the
  proof uses neither.

## 6. Item 6: scope (PASS)

`O3` stays **OPEN**, `E16` stays `OPEN`, no leaf is upgraded, milestone 2 is
not claimed complete, `E-FORCE` and `ROT-CLS-(1)` are not claimed closed
unconditionally (rows 6-7 are CONDITIONAL/COMPUTED, row 9-10 OPEN), exactly
`eps = 1/20` is used, there is no Lean file, axiom, `sorry` or `admit`, and no
claim removed by an earlier audit is reintroduced: `LIMIT-FORCE(1)` is not
used, the set equality and the fixed-instance span stay unproved, the
`d`-step periodicity of R-O3S-3 is not revived, and the `h >= 2d` regime is
not claimed.

## 7. Item 7: the verifier (PASS with repairs R-O3SB-2, R-O3SB-3)

**Rerun.** The packet verifier is unchanged and passes:

| mode | result |
|---|---|
| default | `OK`, A `240`/`59384`, B `84`/`9228`, C `1400`/`260`, D `112`, E `18,666,200`, in `19` s |
| `--deep` | `OK`, A `440`/`376824`, D `168`, maxima `(1,2,3,5,5,9,9)`, in `32` s |
| `--mutate` | `OK`, `8/8` semantic mutations caught |
| peak memory | `15.2` MB |

The note's timings (`38` s / `54` s) are slower than mine; timings are
load-dependent and the counts are exact.

**Counts pinned.** A-D are pinned in `PINS` and asserted in `main`
(B and C pin cases, coordinates and (C) hits; D pins the count and the
maxima; E pins only its `4q` witness); `--mutate` asserts `8/8`.
**R-O3SB-3:** the `E` range-check total is printed but never asserted.

**Failures fatal, exact parsing.** `check` raises `CheckError`; no block
catches it; `main` returns `0` only after all pins; the top level exits `1` on
`CheckError`. Argument handling is exact list membership (`"--deep" in argv`),
not a substring test, and every decision is an exact integer or tuple
equality.

**Non-vacuous.** My independent engine reproduces every pin (Secs. 1 and 4),
and every identity is a full-cube equality. I ran further mutations on
temporary copies of the packet verifier (the committed file was untouched):

| mutation | result |
|---|---|
| `A_cases` pin changed | caught |
| `qmaxA` `9 -> 8` | caught |
| `cut_1` instead of `cut_t` in Block A | caught |
| `G` side condition dropped in `limit_vectors` | caught |
| primitive filter dropped in Block D | caught |
| Block C `s` range narrowed | caught |
| Block B `s` tuple `(q,2q)` | caught |
| hit predicate `t < rho` instead of `t <= rho` | caught |
| Block D `S` range from `2` | caught |
| `E` `G` range from `5q+2` | **survived** (R-O3SB-3) |
| `E` `S0 = 2q` (weaker) | **survived** (weaker check) |
| `E` `Lmin = floor(5m/6)` (weaker) | **survived** (weaker check) |
| Block D cap `4q -> 2q` | **survived** (the cap is not pinned) |
| Block A `check(a == b)` removed | **survived** (check removal) |
| Block B `s <= L-q` range check removed | **survived** (check removal) |
| hit predicate `s >= q` instead of `s >= q+rho` | **survived** (equivalent on the scanned class: `s ≡ rho (mod q)` and `s >= q` imply `s >= q+rho`) |

The survivors are the two unpinned counts of R-O3SB-2/R-O3SB-3, weaker
variants of true checks, a cap that is provably sufficient, and check
removals -- the usual shape in this chain. No survivor changes a checked
statement into a false one.

**My audit verifier.** `OK` default in about `24` s (load-dependent),
`--deep` `OK` in about `70` s, `--mutate` `OK` with `12/12` semantic mutations
caught, `17.8` MB peak -- well below the `1.5` GB limit, and far below the
`20` min default budget.

## 8. Item 8: the gap-map update (PASS with repair R-O3SB-1)

The O3-s0bound paragraph in [m2-gap-map-506.md](m2-gap-map-506.md) states the
figures I reproduce, is labelled `UNAUDITED`, and upgrades no label: `E16`
stays `OPEN` and the paragraph ends "O3 stays OPEN; no leaf upgraded; milestone
2 not complete". Its sentence "with Theorem REFL and LIMIT-REDUCTION,
`E-FORCE` and `ROT-CLS-(1)` (every `h`) at every admissible `d = q` instance
with non-orbit `k`" repeats the overclaim narrowed in R-O3SB-1 (and omits
EFORCE-ROTCLS for the `ROT-CLS-(1)` half). An audit paragraph and the
`AUDIT-STATUS` of Sec. 0 are appended to the O3 entry; `python3
docs/research/verify_506_m2_gap_map.py` prints `OK`.

## 9. Repairs

- **R-O3SB-1** (note title, bullet (1''), verdict rows 6-7, Sec. 2.2
  statement and proof, Sec. 2.5, Sec. 4.1, ledger Result; gap-map paragraph).
  Theorem D-Q-COND is narrowed from "every non-orbit `k`" to
  `min(k,G-k) <= q-1`: the proof needs `t := G-k in [1,q-1]`, which fails in
  general (witness `(8,8,44,44,21)`, `S0 = 20`, neither reduction condition
  holds). The middle range stays OPEN.
- **R-O3SB-2** (note Sec. 6, Block D bullet). The exact `S0` values are not
  pinned per case by the packet verifier; only the count and the maxima are.
- **R-O3SB-3** (note Sec. 6, Block E bullet). The `E` range-check total
  (`18,666,200`) is printed, not asserted; the audit verifier pins it.
- **R-O3SB-4** (note Sec. 2.3). The `rho = 0` proof's explicit `s <= L-q`
  range is extended to every `s >= 1` with `q | s` by choosing `L = G` large
  enough, using `L_s`'s `(G,d)`-independence.
- **R-O3SB-5** (note Sec. 2.2 proof). The non-orbit side condition for the
  reduction parameter `t` is recorded (`q ∤ t`, `q ∤ (G-t) = q ∤ k`).
- **R-O3SB-6** (note Sec. 2.1). ID-CUT is explicitly labelled a CONJECTURE
  at its statement.

None of the repairs weakens a theorem or a finite count.

## 10. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3,
`c = 2`, `q ∤ m`: independently audit the O3-s0bound packet -- the exact
identity `L_{q+rho}(q,rho,t) = -cut_t`, its `rho = 0` proof, Theorem
D-Q-COND (the conditional closure of `d = q`), the exact hit set and `S0`
values, the failed approaches, the scope, the verifier and the O3 gap-map
update.

**Result.** PASS with repairs R-O3SB-1 to R-O3SB-6. The identity is
reproduced exactly for every `rho` and `t < q` at `q <= 11` by an independent
engine; the `rho = 0` proof is correct (with the range step R-O3SB-4); the
conditional theorem is correct at the short-end remainder with every side
condition exact, but overclaims the general `k` (R-O3SB-1); ID-CUT stays a
CONJECTURE (R-O3SB-6); the hit set and the full `S0` table are reproduced
(and the packet's per-case pinning claim is false, R-O3SB-2); the failed
approaches are recorded and unused; the scope is correct; the verifier
passes but does not pin the `E` total (R-O3SB-3).

**Epistemic class.** Analytical audit with an independent exact computation.
No new theorem beyond the audit's checks and the repair of the D-Q-COND
statement.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the audited
imports of the `c = 2` chain at their audited scope; exact arithmetic.

**Evidence.** This file's re-derivations, the independent verifier
[verify_506_x10_o3_s0bound_audit.py](verify_506_x10_o3_s0bound_audit.py)
(`OK` default in about `24` s, `--deep` `OK` in about `70` s,
`--mutate` `12/12` caught, `17.8` MB peak), the packet verifier rerun in all
three modes (`19` s / `32` s / `8/8`), and the `16` further packet mutations
above.

**Failed approaches.** None new. The packet's recorded obstructions stay in
force (locus-only junction split, TAIL-CUT and BRIDGE hypotheses at `d = q`,
cross-instance `G-DIFF-POS`, fixed-instance span near `G`, the set equality,
no closed form, no `L_{s+q}` periodicity, the word-rotation reduction); none
is retried. The `t`-route at general `k` is recorded as not proved rather
than retried.

**Recommended next packet.** (i) Prove ID-CUT for all `q` (general-`p`
junction analysis at `d = q`, or a uniform ideal membership), which would
close the remainder by Theorem D-Q-COND. (ii) A separate argument for the
middle `k` range at `d = q` (neither reduction applies there). (iii) Only
then `c = 3`.

**Branch and commit.** `research/506-s50-o3s0boundaudit-20261220`, based on
`origin/research/506-s50-o3s0bound-20261220` (`00ac0883`, itself based on
`origin/optimal-noisy`); the review, the audit verifier, the note repairs and
the gap-map update are committed there (signed per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3SB-1 to R-O3SB-6**
