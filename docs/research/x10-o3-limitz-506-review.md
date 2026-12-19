# Independent audit of `x10-o3-limitz-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-19, PASS with repairs R-O3LZ-1 to
R-O3LZ-4.** The audited packet is [x10-o3-limitz-506.md](x10-o3-limitz-506.md)
(branch `research/506-s50-o3limitz-20261219`, tip `b5de50ea`), with its
verifier [verify_506_x10_o3_limitz.py](verify_506_x10_o3_limitz.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3limitzaudit-20261219`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The chain this packet builds on was previously audited: `x10-o3-limit-506.md`
(R-O3L-1..6), `x10-o3-force-506.md` (R-O3F-1..4), `x10-o3-dindfix-506.md`
(R-O3DF-1), `x10-o3-dind-506.md` (R-O3D-1..2), `x10-o3-mind-506.md`
(R-O3M-1..3), `x10-o3-span-506.md` (R-O3S-1..5), `x10-o3-ring-506.md`
(R-O3R-1..6), `x10-o3-eid-506.md` (R-O3E-1..3), `x10-o3-base11-506.md`
(R-O3B11-1..3), the base chain `base6..10`, and the `ROT-CLS-(1)` chain
`rotcls..rotcls5`. **All repairs stay in force.**

The independent verifier is
[verify_506_x10_o3_limitz_audit.py](verify_506_x10_o3_limitz_audit.py),
written **from scratch for this audit with no code shared with the packet
verifier**. Its only engine is the *definitional* `c = 2` normal form:
`w` is the length-`m` prefix of the `q`-periodic `p`, `v = w[G:m]`,
`z = rot_k(P)`, `S = w+v+z`, `T = w+w`, and `D_s` is the difference of the
numbers of ordered pairs of `1`-positions at circular distance `s` (mod `2m`),
counted by exact bitmask rotation and `int.bit_count()`. Forms are compared
through their canonical multilinear coefficient vectors (exact subset
Moebius inversion over `Q`), and span questions by exact rational RREF.
Standard library only, exact integers and `Fraction`, no randomness, no
floating point in any decision; every block count is pinned and every
failure is fatal. Default run `OK` (`62506` checks) in about `6` s,
`--long` (extended ranges, counts printed) in about `18` s, peak memory
`14.4` MB, far below `1.5` GB.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem TAIL-CUT: statement, proof composing the audited BRIDGE, M-IND and `L-IND` at `G' = s+d`, every side condition, `d >= q+k` allowed because `L_s` is `d`-free | **PASS** |
| 2 | The consequences: containment in the shift-`gcd(q,k)` locus, `LIMIT-FORCE` with `S0 <= 4d+q`, `E-FORCE` by LIMIT-REDUCTION and `ROT-CLS-(1)` by EFORCE-ROTCLS, including `h >= 2d`, as an explicit instance range | **PASS with repair** R-O3LZ-1 |
| 3 | `LIMIT-Z` stays a CONJECTURE; the reverse inclusion and the `cut_g` span certificate are computed exactly, in labelled, non-vacuous ranges | **PASS with repairs** R-O3LZ-2, R-O3LZ-3 |
| 4 | The reverse inclusion by cut-window/slip analysis: not claimed, non-certification documented | **PASS** |
| 5 | Failed approaches recorded, not used | **PASS** |
| 6 | Scope: `LIMIT-Z` a conjecture, `c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit, no removed claim reintroduced | **PASS** |
| 7 | The verifier: rerun, counts pinned and asserted, failures fatal, exact parsing, non-vacuous, further mutations | **PASS with caveats** R-O3LZ-4 |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O3LZ-1 propagated; audit status appended |

AUDIT-STATUS: <<item 1 **PASS** (Theorem TAIL-CUT re-derived from scratch: for `q >= 2`, `rho in [0,q)`, `k >= 1`, `D0 >= 2`, `d = qD0 >= q+k` and `s >= 4d+1`, `s = rho (mod q)`, put `G' = s+d`, `m' = s+2d`; then `1 <= k <= d-q`, `m' > 6d`, `s <= G'-q-1`, `G' >= s+q+k`, so the audited BRIDGE at `(G', d)` gives `E_s(m') = -cut_k`, the audited M-IND transfers `E_s` along `G' -> G` in steps of `q` (the smaller endpoint is `>= s+q+k` because `d >= q+k`), and the audited `L-IND` gives `E_s(G', d) = E_s(G', q) = L_s(q,rho,k)`; the choice `d >= q+k` is legitimate exactly because `L_s` is `d`-free (R-O3L), and it removes the R-O3S-3 obstruction without using the removed `d`-step periodicity; independently recomputed definitionally at `324` instances (`q <= 5`, every `rho`, every `k <= 3q` including orbits, `D0` least and least+1), with `324` M-IND steps and `324` `L-IND` steps, and the packet's `1120` Block A instances reproduced exactly by my own engine; the Sec. 2.4 witness is exact: `L_25(100) = -3` and `-cut_5(100) = -2`); item 2 **PASS with repair** R-O3LZ-1 (LIMIT-CONTAIN is correct: `L_S0 = -cut_k` by TAIL-CUT, CUT-A-KERNEL gives `k`-invariance, `minperiod | gcd(q,k) < q`, `S0 <= 4d+q` exactly, `LIMIT-FORCE(q,rho,k,S0)` follows and there is no primitive common zero -- independently `140` cases at `q <= 6`, `416` zeros, all `k`-invariant, `0` primitive, and the packet's `273`/`714` pins reproduced exactly; E-FORCE-RANGE follows from the `d`-free LIMIT-REDUCTION with `G = rho (mod q)`, `S0 <= L-q-1`, `G >= S0+q+k` -- independently `56` instances at `q <= 4` with the instance's own `rho`, `536` primitive points, `0` E-system zeros and `0` lag-valid; ROT-CLS-RANGE follows from the audited EFORCE-ROTCLS, whose `L-q-1 >= 1` side condition is automatic; the `h >= 2d` inference "`G >= S0+q+k` follows from `L >= S0+q+1`" needs `d >= q+k` at the instance and is false without it: `q = 4`, `d = 4`, `k = 21`, `h = 8`, `L = 122` is admissible and non-orbit with `h >= 2d`, `L >= S0+q+1 = 119`, `S0 = 114`, but `G = 126 < 139 = S0+q+k`; the note is narrowed); item 3 **PASS with repairs** R-O3LZ-2, R-O3LZ-3 (`LIMIT-Z` remains a labelled CONJECTURE in Sec. 4.3, verdict row 9 and the ledger, and is assumed nowhere; the reverse inclusion is labelled COMPUTED exact and is non-vacuous -- reproduced with my engine at `q <= 7`, `S = 7q`, `182` cases, `19432` locus checks, and the packet's `S = 6q` pins `16656` checks, `s0` maxima `1,5,7,9,11,13`, `125` early mismatches reproduced exactly; but the note's sentence "Together with Corollary LIMIT-CONTAIN this gives the LIMIT-Z equality at the scanned prefix" is not a valid inference because LIMIT-CONTAIN bounds the zero set of all `L_s`, not of the prefix, and the verifier checks only the reverse inclusion -- an independent scan at `S = 6q` finds the prefix zero set equal to the locus in all `182` packet cases and all `110` cases at `q <= 6`, but that is a separate finite statement; the `539` of `1024` count is not R-O3L-6's); item 4 **PASS** (no proof of the reverse inclusion is claimed; Sec. 4.3 and failed approach (ii) document that the cut-window/slip analysis was not certified); item 5 **PASS** (no closed form for `L_s` is claimed; the uncertified reverse inclusion is not used; the Fourier/circulant route, the swap symmetry, the per-piece `d`-step, the low-`E` route and the fixed-instance span statement for `k` near `G` are recorded as failed and none is used); item 6 **PASS** (`LIMIT-Z` a conjecture, `c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom/sorry/admit in this docs-only packet, no claim removed by an earlier audit reintroduced: the removed `d`-step periodicity of R-O3S-3 is explicitly avoided, R-O3M-1's shifted tally, R-O3L-4's per-piece proof and R-O3S-5's fixed-instance span are not revived, `E-SYSTEM` is unconditional per R-O3RC2-1 and EFORCE-ROTCLS's side conditions are those of R-O3R-3); item 7 **PASS with caveats** R-O3LZ-4 (rerun: default `OK` (`9784` checks) in `25`-`45` s, `--mutate` `OK` `6/6` caught, `--deep` `OK` (`17915` checks) in `2` min `22` s, peak `14.25` MB; every reported count is an asserted `expect` pin, `check` raises and `main` returns nonzero, all comparisons are exact equality of integers, tuples, dicts or forms with no substring test, and the checks are not vacuous -- my independent engine reproduces every packet pin exactly: A `1120`, B `(273,714,0,0)`, C `(20,216,0,0)`, D `16656` with the `s0` maxima and `125` early mismatches, E `(140,52,0)`; further statement-level mutations on copies show that removing the `A` identity assertion, making `C`'s `e_bad` never increment, weakening `B`'s `|locus| = 2^g` to `<=`, or shifting `G`/`s` all survive, the last two legitimately because the theorem is invariant under them; the fixed six-mutation harness only tests its own list; Block C asserts its range conditions with `S0` computed for the parameter `rho` although the instance's own `rho = G mod q = (rho+k) mod q != rho`, so it is a valid direct scan but not a test of the corollaries at their stated `rho` -- my scan with `G = rho (mod q)` finds `0` failures; timings are load-dependent, the note's `17` s / `75` s are not reproduced on this loaded machine); item 8 **PASS with repair** (the O3 gap-map paragraph is accurate on every figure reproduced above, is labelled `UNAUDITED`, and upgrades no label: `E16` stays `OPEN` and the paragraph says O3 stays OPEN and milestone 2 is not complete; it repeats the `h >= 2d` sentence narrowed by R-O3LZ-1, and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

## 1. Method

- Read the scope lock, the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md), the target note and verifier, and
  the `c = 2` chain at its repaired scope: `limit` (R-O3L-1..6),
  `force` (R-O3F-1..4), `dindfix` (R-O3DF-1), `dind` (R-O3D-1..2), `mind`
  (R-O3M-1..3), `span` (R-O3S-1..5), `ring` (R-O3R-1..6), `eid`, `base11`,
  the base chain and the `ROT-CLS-(1)` chain.
- Re-derived Theorem TAIL-CUT by hand from the *statements* of BRIDGE,
  M-IND and `L-IND`, checking every hypothesis at the chosen instance
  `G' = s+d`, and the three corollaries from TAIL-CUT, LIMIT-REDUCTION and
  EFORCE-ROTCLS.
- Wrote the independent audit verifier from scratch (definitional engine,
  exact pair counting, Moebius coefficients, rational RREF) and reran it in
  default and `--long` modes.
- Reran the packet verifier in default, `--deep` and `--mutate` modes, and
  probed copies with further statement-level mutations (the committed file
  was never modified).

## 2. Item 1: Theorem TAIL-CUT

**Statement.** Correct as written. All hypotheses are used: `q >= 2` and
`D0 >= 2` are BRIDGE's, `d = qD0 >= q+k` gives `k <= d-q`, `s >= 4d+1` is
BRIDGE's range, `s = rho (mod q)` makes `G' = s+d` satisfy
`G' = rho (mod q)` because `q | d`.

**The composition.** At `G' = s+d`, `m' = G'+d = s+2d`:

- `m' > 6d` and `1 <= k <= d-q < d < s`, so BRIDGE applies and gives
  `E_s(m') = -cut_A = -cut_k`.
- M-IND covers `1 <= s <= m-q-1` (true at every intermediate instance since
  `m-q-1 >= s+2d-q-1 >= s`) and `G0 >= s+q+k` for the smaller endpoint
  `G0 >= G' = s+d >= s+q+k`; hence `E_s(G) = E_s(G')` for every
  `G >= G'` with `G = G' (mod q)`.
- `L-IND` at `G'` gives `E_s(G', d) = E_s(G', q)`, and the latter is the
  definition of `L_s(q,rho,k)`.

The `d >= q+k` choice is exactly what makes the transfer start inside
M-IND's range; it is legitimate because `L_s` is `d`-free by `L-IND`
(R-O3L). This removes the R-O3S-3 obstruction without using the `d`-step
periodicity that R-O3S-3 and R-O3L-4 left unproved.

**Independent verification.** My Block A checks `324` instances
(`q <= 5`, every `rho`, every `k <= 3q` including orbit `k`, `D0` least and
least+1), every side condition, the form identity `L_s = -cut_k`, one
explicit M-IND step and one explicit `L-IND` step per instance. The packet's
full Block A (`1120` cases at `q <= 8`) is reproduced exactly by my engine
with the identity holding in every case. The Sec. 2.4 witness is exact:
at `q = 3`, `rho = 1`, `k = 5`, `D0 = 2`, `s = 25`, `p = 100`,
`L_25(p) = -3` while `-cut_5(p) = -2`.

## 3. Item 2: the consequences

**LIMIT-CONTAIN.** Correct. `L_{S0} = -cut_k` by TAIL-CUT; a common zero is
therefore `k`-invariant by the audited CUT-A-KERNEL; a `k`-invariant
`q`-periodic word has `minperiod | gcd(q,k)`, and `gcd(q,k) < q` because
`q ∤ k`; a primitive word has `minperiod = q`. Hence `LIMIT-FORCE` with this
`S0`, and `S0 <= 4d+q` because `S0` is the least number `>= 4d+1` in one
residue class. My Block B confirms it on `140` cases (`q <= 6`, `k <= 2q`,
`416` zeros, every zero `k`-invariant, no primitive zero), and the packet's
`273`/`714` pins are reproduced exactly.

**E-FORCE-RANGE.** The `d`-free LIMIT-REDUCTION is valid: at a primitive
`E`-system zero, `L-IND` gives `E_s = L_s` for every `s <= S0` because
`G >= S0+q+k`, contradicting `LIMIT-FORCE`. My Block C scans `56` instances
at `q <= 4` with the instance's own `rho = G mod q` and finds `0` primitive
`E`-system zeros and `0` lag-valid primitive words among `536` primitive
points.

**ROT-CLS-RANGE.** Correct from the audited EFORCE-ROTCLS: `E-FORCE` plus
E-SYSTEM gives `E_s = 0` for `1 <= s <= L-q-1` at a lag-valid primitive `p`,
a contradiction. The side condition `L-q-1 >= 1` is automatic (`q < m/6`
and `L > 5m/6`, R-O3R-3). The note does not claim `ROT-CLS-(1)` in general:
verdict rows 10-11 keep `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for
`h >= 2d` OPEN, and the ledger says "at the same instances".

**R-O3LZ-1 (`h >= 2d`).** The sentence "In the regime `h >= 2d` ... `G >= S0+q+k`
follows from `L >= S0+q+1` (as `d >= q+k > k`)" uses `d >= q+k` at the
instance, which the corollary does not assume. Concrete admissible non-orbit
instance: `q = 4`, `d = 4`, `k = 21`, `h = 8`, `L = 122`, `m = 130`,
`G = 126`, `rho = 2`; with `d* = 28`, `S0 = 114`, so `L >= S0+q+1 = 119` and
`h >= 2d`, but `G = 126 < 139 = S0+q+k`. The note now carries the hypothesis
`d >= q+k` in the three places where the inference occurs.

**Remark (not a repair).** LIMIT-REDUCTION is stated for `k` non-orbit in
both senses, but its proof uses only `q ∤ k`; the target's corollary
inherits the narrower non-orbit reading of LIMIT-CONTAIN. This does not
affect any claimed statement.

## 4. Item 3: `LIMIT-Z` and the computed ranges

`LIMIT-Z` stays a **CONJECTURE** in Sec. 4.3, verdict row 9 and the ledger,
and is assumed nowhere: LIMIT-REDUCTION takes LIMIT-FORCE as a hypothesis.
The ranges are labelled COMPUTED exact ("complete for the stated ranges
only") and are non-vacuous (the locus is non-empty, primitive words are
many, and the zero counts are positive).

Reproduced independently:

| statement | packet | independent |
|---|---|---|
| reverse inclusion, `q <= 7`, `k <= 2q`, `s <= 6q` | `16656` checks, no failure | `16656` checks, no failure |
| same, `q <= 7`, `S = 7q` (`--long`) | -- | `19432` checks, no failure |
| `s0` maxima at `S = 6` | `1,5,7,9,11,13` | `1,5,7,9,11,13` |
| cases with a mismatch before `s0` | `125` of `182` | `125` of `182` |
| prefix zero set = locus at `S = 6q` | not checked | `182` of `182` (`q <= 7`), `110` of `110` (`q <= 6`) |
| `cut_g` and `cut_k` in one tail cycle | `140` cases, `52` distinct | `140` cases, `52` distinct |

**R-O3LZ-2.** "Together with Corollary LIMIT-CONTAIN this gives the
`LIMIT-Z` equality at the scanned prefix `S = 6q`" is not a valid
inference. LIMIT-CONTAIN bounds the zero set of *all* `L_s`, which is
contained in, not equal to, the prefix zero set, and the verifier checks only
the reverse inclusion at the prefix. The equality at the prefix is a
separate finite statement; my scan checks it in the ranges above and it
holds there, but it is not a consequence of LIMIT-CONTAIN. The note is
narrowed to the reverse inclusion.

**R-O3LZ-3.** "the repaired R-O3L-6 count `539` of `1024` comparisons at
`q = 8`" misattributes the count: R-O3L-6 is the translation-invariance
repair; the `539`/`1024` periodicity count is recorded in
[x10-o3-limit-506.md](x10-o3-limit-506.md) Sec. 4. Corrected.

The `cut_g` span certificate is COMPUTED exact (Block E) and kept distinct
from the PROVED `cut_k` certificate of TAIL-CUT; the note does not upgrade
it.

## 5. Item 4: the reverse inclusion by cut-window/slip analysis

The note does not claim the reverse inclusion: Sec. 4.1 is labelled
COMPUTED exact, Sec. 4.3 keeps `LIMIT-Z` a conjecture and names the
obstruction, and the ledger's failed approach (ii) says explicitly that the
`s >= k` window reduction was not brought into a certifiable form because of
the `s < k` overlap and the `m`-wrap slip terms. The non-certification is
documented. My prefix-equality scans are finite computations, not a proof of
the reverse inclusion. **PASS.**

## 6. Item 5: failed approaches

Recorded and used nowhere: no closed form for `L_s` (the tail identity avoids
it); the reverse inclusion is not certified and not used; the earlier
obstructions (Fourier/circulant, swap symmetry, per-piece `d`-step, low-`E`
route, fixed-instance span for `k` near `G`) are listed as not retried and
none appears in a proof. The one place a removed claim could have been
reintroduced -- the `d`-step periodicity of R-O3S-3 -- is explicitly avoided
and the note says so. **PASS.**

## 7. Item 6: scope

- `LIMIT-Z` stays a conjecture; `c = 3` is not started; O3 stays OPEN; no
  leaf is upgraded; milestone 2 is not claimed complete.
- Exactly `eps = 1/20`; no other noise rate appears.
- The packet changes only `docs/research/` (no Lean), so it introduces no
  `axiom`, `sorry` or `admit`.
- No claim removed by an earlier audit is reintroduced: not R-O3S-3's
  `d`-step periodicity, not R-O3M-1's shifted tally, not R-O3L-4's
  per-piece proof, not R-O3S-5's fixed-instance span; `E-SYSTEM` is used as
  unconditional (R-O3RC2-1) and EFORCE-ROTCLS's side conditions are R-O3R-3's.
- The one overclaim found (the prefix equality, R-O3LZ-2) is new, not
  reintroduced.

**PASS.**

## 8. Item 7: the verifier

**Rerun.** [verify_506_x10_o3_limitz.py](verify_506_x10_o3_limitz.py):
default `OK` (`9784` checks) in `25`-`45` s depending on load; `--mutate`
`OK` (`6/6` caught); `--deep` `OK` (`17915` checks) in `2` min `22` s. All
counts match the note; the timings differ (the note's `17` s / `75` s were
measured on a less loaded machine).

- *Counts pinned and asserted.* Every reported count is an `expect`
  (A `1120`/`144`; B `(273,714,0,0)`; C `(20,216,0,0)`; D `16656`, the `s0`
  maxima, `125`; E `(140,52,0)`), and `expect` is a hard assertion.
- *Failures fatal.* `check` raises `AssertionError`; `main` catches it and
  returns `1`; the blocks run inside the same `try`.
- *Exact parsing, not substring.* All decisions are equality of integers,
  tuples, dictionaries, sets or exact forms; there is no substring test.
- *Non-vacuous.* My independent engine reproduces every pin exactly from a
  different representation (definitional pair counts, Moebius coefficients):
  A `1120`, B `(273,714,0,0)`, C `(20,216,0,0)`, D `16656` with
  `1,5,7,9,11,13` and `125`, E `(140,52,0)`.
- *Further mutations* (on copies, never the committed file): the pins kill a
  reduced `D` scan (`S = 5`), a first-form-only `B` zero test and an
  off-by-one `A` pin; a shifted `G` or `s` survives, correctly, because the
  theorem is invariant under them; removing the `A` identity assertion,
  making `C`'s `e_bad` never increment, or weakening `B`'s
  `|locus| = 2^g` to `<=` survives, as removed or weakened checks do in every
  verifier of this chain.
- **R-O3LZ-4.** Block C computes `S0` for the parameter `rho` but the
  instance's own `rho` is `G mod q = (rho+k) mod q != rho` (for every
  scanned case, since `q ∤ k`). The asserted range conditions therefore do
  not describe the scanned instance, and Block C is a valid direct
  `E-FORCE`/`ROT-CLS` scan (`0` failures) but not a test of the corollaries
  at their stated `rho`. My Block C repeats the scan with `G = rho (mod q)`
  and finds `0` failures.

**PASS with caveats.**

## 9. Item 8: the gap-map update

The O3 paragraph on [m2-gap-map-506.md](m2-gap-map-506.md) is accurate on the
figures I reproduced (`9784`, `17915`, `6/6`, `1120`, `273`/`714`,
`16656`, `140`/`52`, the `S0` maxima), is labelled `UNAUDITED`, and upgrades
no label: `E16` stays `OPEN`, and the paragraph says O3 stays OPEN and
milestone 2 is not complete. It repeats the `h >= 2d` sentence narrowed by
R-O3LZ-1 and the `S=6q` equality sentence narrowed by R-O3LZ-2; the audit
paragraph and this review's `AUDIT-STATUS` are appended after the entry.

## 10. Repairs applied to the note

- **R-O3LZ-1** (intro bullet (1'), Sec. 3.3, ledger). The `h >= 2d`
  inference now carries the hypothesis `d >= q+k` at the instance, with the
  counterexample `(q,d,k,h,L) = (4,4,21,8,122)`.
- **R-O3LZ-2** (Sec. 4.1). "Together with Corollary LIMIT-CONTAIN this gives
  the `LIMIT-Z` equality at the scanned prefix" is narrowed: the verifier
  computes the reverse inclusion at the prefix; the forward inclusion at the
  prefix is a separate finite statement (checked in this audit at `S = 6q`
  for `q <= 6`, where it holds), not a consequence of LIMIT-CONTAIN.
- **R-O3LZ-3** (Sec. 4.2). The `539`/`1024` periodicity count is attributed
  to [x10-o3-limit-506.md](x10-o3-limit-506.md) Sec. 4, not to R-O3L-6.
- **R-O3LZ-4** (Sec. 6, Block C). The block's range assertions use `S0` for
  the parameter `rho`, not the instance's `rho = G mod q`; the block is a
  direct scan, not a corollary test.

No theorem, finite count or earlier repair is weakened. Theorem TAIL-CUT,
the `d`-free LIMIT-REDUCTION, the `S0` bound, the `LIMIT-Z` conjecture label
and the `cut_g` span status are unchanged.

## 11. Ledger

**Question.** Is `x10-o3-limitz-506.md` correct: is Theorem TAIL-CUT
(`L_s = -cut_k` for the explicit multiplier family) true and its proof a
valid composition of the audited BRIDGE, M-IND and `L-IND` at
`G' = s+d`, with `d >= q+k` legitimate; do the containment, LIMIT-FORCE,
`E-FORCE` and `ROT-CLS-(1)` consequences follow at the stated instance
range (including `h >= 2d`); does `LIMIT-Z` stay a conjecture with correctly
labelled, non-vacuous computed ranges; is the reverse inclusion not claimed;
are failed approaches unused; is the scope respected; and is the verifier
sound and non-vacuous?

**Result.** Yes for TAIL-CUT (proved and independently recomputed), the
containment, LIMIT-FORCE with `S0 <= 4d+q`, the `E-FORCE` and
`ROT-CLS-(1)` range corollaries, the conjecture status, the computed ranges,
the scope and the verifier's exactness (with the Block C `rho` caveat). The
`h >= 2d` inference fails without `d >= q+k` at the instance, and the prefix
equality does not follow from LIMIT-CONTAIN; both sentences are narrowed.
Four repairs are applied, all narrowing wrong or overreaching statements.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of TAIL-CUT and its
corollaries; exact finite computations complete only for the stated ranges;
no new proof of `LIMIT-Z` and no new leaf.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` in the two-arc
sections; exact arithmetic; `p` ranges over every binary `q`-periodic word.

**Evidence.** [verify_506_x10_o3_limitz_audit.py](verify_506_x10_o3_limitz_audit.py)
(default `OK` `62506` checks in about `6` s, `--long` about `18` s,
`14.4` MB peak, no code shared with the packet verifier), the packet
verifier rerun in all three modes, and the exact reproduction of every
packet pin by the independent engine.

**Failed approaches.** The internal cut-window/slip proof of the reverse
inclusion (not certified; not used). A closed form for `L_s` (not found).
The packet verifier's Block C was intended as a corollary test but does not
test the instance's own `rho` (R-O3LZ-4). Everything else the note records
as failed stays failed and unused.

**Recommended next packet.** Prove the reverse inclusion `locus ⊆ zero set`
of `LIMIT-Z` with an explicit cut-window analysis at `k`-invariant `p`
(the computed eventual `q`-periodicity suggests finitely many residues per
`q`), which with TAIL-CUT would give `LIMIT-Z` for every `q, rho, k`, then
`E-FORCE` at every instance and `ROT-CLS-(1)` for every `h`. Only then
`c = 3`.

**Branch and commit.** `research/506-s50-o3limitzaudit-20261219`, based on
`origin/research/506-s50-o3limitz-20261219` with `origin/optimal-noisy`
merged; the audit verifier, this review, the note repairs and the O3
gap-map audit status are committed there (signed commit, `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3LZ-1 to R-O3LZ-4 (Theorem TAIL-CUT and the explicit `cut_k` multiplier family are correct, the containment half of `LIMIT-Z` and the `E-FORCE`/`ROT-CLS-(1)` range corollaries follow, the computed ranges are exact and non-vacuous, and the repaired statements are the `h >= 2d` inference, the prefix-equality sentence, one count attribution and one Block C caveat; `LIMIT-Z` stays a conjecture and O3 stays OPEN).**
