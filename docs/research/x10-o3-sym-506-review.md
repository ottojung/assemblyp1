# Independent audit of `x10-o3-sym-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-20, PASS with repairs R-O3SY-1 and
R-O3SY-2.** The audited packet is [x10-o3-sym-506.md](x10-o3-sym-506.md)
(branch `origin/research/506-s50-o3sym-20261220`, tip `6640de95`), with its
verifier [verify_506_x10_o3_sym.py](verify_506_x10_o3_sym.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3symaudit-20261220`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, exactly
`eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The chain this packet builds on was previously audited:
[x10-o3-s0-506.md](x10-o3-s0-506.md) (R-O3S0-1..6),
[x10-o3-zglocus-506.md](x10-o3-zglocus-506.md) (R-O3ZG-1..4),
[x10-o3-revz-506.md](x10-o3-revz-506.md) (R-O3RZ-1..2),
[x10-o3-limitz-506.md](x10-o3-limitz-506.md) (R-O3LZ-1..4),
[x10-o3-limit-506.md](x10-o3-limit-506.md) (R-O3L-1..6),
[x10-o3-force-506.md](x10-o3-force-506.md) (R-O3F-1..4),
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) (R-O3DF-1),
[x10-o3-mind-506.md](x10-o3-mind-506.md) (R-O3M-1..3),
[x10-o3-span-506.md](x10-o3-span-506.md) (R-O3S-1..5),
[x10-o3-ring-506.md](x10-o3-ring-506.md) (R-O3R-1..6),
[x10-o3-eid-506.md](x10-o3-eid-506.md), the base chain and the
`ROT-CLS-(1)` chain with their reviews. **All repairs stay in force.**
The audited statements are used only at their audited scope; in the
packet's own new proofs those are `LOCUS-ZERO` (s0) and the normal form of
`TWO-ARC-CLASS`/`C2-FORM`/`C2-DEFECT`.

The independent verifier is
[verify_506_x10_o3_sym_audit.py](verify_506_x10_o3_sym_audit.py), written
**from scratch for this audit with no code shared with the packet
verifier**: explicit list-based words, the definitional ordered 11-pair
count kept as a cross-check, and the cyclic correlation computed by one
exact integer multiplication in base `2^8` (never the packet's
cut/popcount formula); the Lemma ID-D product is reduced mod `x^m+1` by a
direct double loop. Standard library only, exact integers, no randomness,
no floating point in any decision. Default run `OK` in about `54` s,
`--deep` `OK` in about `2` min (a longer run behind a flag), `--long`
`OK` in about `67` s, peak memory `17.3 MB`, far below `1.5 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Lemma ID-D: `D = b b^- (mod x^m+1)` | **PASS** |
| 2 | Corollary D-M: `D_m = -sum_t b_t^2` | **PASS** |
| 3 | Theorem D-ZERO and the `q <= 7` counts (`1780/1780`, `10898` zeros, `0` primitive) | **PASS** |
| 4 | Corollary SYM-RED: the `L = G` symmetry follows from `E => D`; converse not claimed | **PASS with repair** R-O3SY-1 |
| 5 | Lemma COMP-INV: `p -> 1-p` | **PASS** |
| 6 | Rotation closure refuted exactly at `q = 6`, held at `q <= 5` | **PASS** |
| 7 | Restriction on exact-period strata: easy direction PROVED, reverse COMPUTED | **PASS with repair** R-O3SY-2 |
| 8 | The conjectures stay conjectures (`Z-G-LOCUS`, `Z-UNION`, `L < G` symmetry, reverse restriction) | **PASS** |
| 9 | Scope: O3 OPEN, no leaf, milestone 2, `eps = 1/20`, no axiom/sorry/admit, no removed claim | **PASS** |
| 10 | The verifier: rerun, counts pinned, failures fatal, exact parsing, non-vacuous | **PASS with caveats** |
| 11 | The gap-map update: accurate, labelled unaudited, upgrades no label | **PASS with repair** R-O3SY-1 |

AUDIT-STATUS: <<item 1 **PASS** (ID-D re-derived: in `Z[x,x^-1]/(x^m+1)`, `S = w - V = -b` and `T = w - w = 0`, so `D = S S^- - T T^- = b b^-`; independently reproduced by dense Laurent arithmetic at `288` small-`m` instances and coefficientwise at `44848` default / `134448` deep `(q,d,G,k,p)`); item 2 **PASS** (D-M re-derived at the `m` roots of `x^m = -1`: `sum_omega D(omega) = m D_0 - m D_m` and `sum_omega |b(omega)|^2 = m sum b_t^2`; `D_0 = 0`; `D_m = -sum b_t^2 = -#(b != 0)` reproduced at every scanned case); item 3 **PASS** (D-ZERO re-derived line by line: `(b) => (a)` is immediate, `(a) => (b)` evaluates `b b^- = |b|^2` at every root of `x^m+1` and uses `deg b < m`, and `(b) <=> (c)` is `b = Delta ++ e` with `Delta = 0` iff `minperiod | gcd(q,rho)`, `e = f_k` covering every residue since `G >= q`, `gcd(q,k,rho) = gcd(q,k,G) = gcd(q,k,G-k)`; zero set `= locus(g12)` independent of `L`; the `q <= 7` counts reproduced `1780/1780`, `10898` zeros, `0` primitive, `3876` zeros at `L = G`); item 4 **PASS with repair** R-O3SY-1 (SYM-RED is a correct conditional implication and no conjecture is a premise -- the verdict row says OPEN and the converse is not claimed -- but its "(equivalently Z-G-LOCUS)" uses the D-system `s = 1..G-1`, which is not `locus` in general: at `(5,5,6,3,13)` `p = 13` has `D_s = 0` for `s = 1..5 = G-1` while `D_11 = -4`; it is the full D-system (equivalently the single form `s = m` by D-M) that D-ZERO identifies with `locus`, and the restricted system coincides with it in the scan but that is computed, not proved); item 5 **PASS** (COMP-INV re-derived: `b' = -b`, `sum b = 0`, the linear part is unchanged and `Q' = Q`; complement closure reproduced on `2604` default / `4004` deep words of `Z_lmin`, `0` failures); item 6 **PASS** (rotation closure recomputed exactly: `0` failures at `q <= 5` (`1240` words), `12` of `1364` at `q = 6`, first witness `(6,6,2,38,37,3,9)` with `Z_37 = {0,9,18,45,54,63}` and `rot(9) = 36` not in `Z_37`, `0` of `1400` at `q = 7`); item 7 **PASS with repair** R-O3SY-2 (labels are right -- easy direction PROVED, reverse COMPUTED -- and the reverse scan is reproduced `17136` default / `21620` deep with `0` exceptions, but the easy-direction proof needs the chaining step: from `D_{r+q'} = D_r` for `1 <= r <= L-q'-1` one steps from `s+q` down to `s` in `q'` steps, all intermediate `r` in `[s, s+q-q']` inside the range; the written "`D` is `q`-periodic on `[1-q,S]`" does not by itself give `E_s` for `s+q > S`); item 8 **PASS** (every label checked: `Z-G-LOCUS`, `Z-UNION`, the `L < G` symmetry and the reverse restriction stay OPEN/CONJECTURE; the PROVED labels are only ID-D, D-M, D-ZERO, the D-system symmetry, COMP-INV, the easy restriction direction and the conditional SYM-RED); item 9 **PASS** (O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean, no new axiom/sorry/admit, no repaired claim reintroduced -- reversal (R-O3S0-3), form permutations (R-O3S0), the `cut_A` span (R-O3S-5) and the ideal route (R-O3ZG) are cited as refuted/blocked, `LIMIT-FORCE(1)` is not used); item 10 **PASS with caveats** (packet verifier rerun: default `OK` `37` s, `--deep` `OK` `146` s, `--mutate` `OK` `10/10`; every total count is pinned in both modes, failures are fatal through `check()`, and there is no text parsing; of `25` further valid mutations `15` are caught and `10` survive, all survivors being check removals or `==` to `<=` weakenings that are indistinguishable because the equality holds on the scanned range -- `Z_G == Dfull` to `<=`, the symmetry `==` to `<=`, `A` `==` to `<=`, `in_system` `== 0` to `>= 0`, the `minperiod` range, complement forced true -- so the essential value-changing mutations are caught; the per-`q` `B0`/zero counts and the per-`q` rotation split of the note's table are not pinned by the packet verifier, though they are correct); item 11 **PASS with repair** R-O3SY-1 (the entry states the reproduced counts accurately, is labelled `UNAUDITED`, and upgrades no label -- `O3` stays OPEN, `E16` stays OPEN; the "`E => D`" phrasing is accurate only for the full D-system, and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

## 1. Method

- Read the scope lock, the O3 entry of the gap map, the packet note and its
  verifier, and the `c = 2` chain at its repaired scope: the `s0`,
  `zglocus`, `revz`, `limitz`, `limit`, `force`, `dindfix`, `mind`, `span`,
  `ring`, `eid`, `base11` and `ROT-CLS-(1)` notes with their reviews (every
  repair stays in force).
- Re-derived every statement of the packet from its definitions, line by
  line: `ID-D`, `D-M`, `D-ZERO`, the Sec. 3.2 equivalence, `SYM-RED`,
  `COMP-INV`, the rotation refutation, the easy restriction direction and
  the Sec. 5.3 witness.
- Wrote the independent verifier above and reproduced every finite count of
  the packet: `288` dense small-`m` instances, `44848`/`134448`
  coefficientwise identity and D-system checks, the full `q <= 7` family
  (`1780/1780` at `L = G`, `4941/4941` for `Z-UNION`, the symmetry pairs and
  the containment, `10898` zeros, `3876` at `L = G`, `0` primitive,
  `1780/1780` `Z_G = D`-system, `54` instances, `129` `L` values), the
  `17136`/`21620` restriction checks, `2604`/`4004` complement-closure words
  with `12` rotation failures at `q = 6`, and the Sec. 5.3 witness.
- Reran the packet verifier in all three modes and mutated copies of it
  (`25` further valid mutations).

## 2. Item 1: Lemma ID-D (PASS)

The proof is exact and complete. `S(x) = w(x) + x^m V(x)` and
`T(x) = w(x) + x^m w(x)`; in `Z[x,x^-1]/(x^m+1)` one has `x^m = -1` and
`x^{-m} = -1`, so `S = w - V = -b`, `T = 0`, `S(x^-1) = -b(x^-1)` and
`T(x^-1) = 0`; hence `D = S S^- - T T^- = b b^-`. Every step is an identity
in the quotient ring, with integer coefficients.

**Independent reproduction.** The audit engine builds `S` and `T` as words
of length `2m`, counts the ordered `11` pairs by an exact integer
multiplication (cross-checked against two explicit loops on `288` instances),
forms the Laurent product of `b` by a direct double loop, reduces it mod
`x^m+1` (each `x^u` sending a sign `(-1)^floor(u/m)` to `x^(u mod m)`), and
compares with the defect vector after reduction, `[D_u - D_{u+m}]`. It agrees
at all `288` dense instances and coefficientwise at every scanned
`(q,d,G,k,p)` (`44848` at `q <= 6`, `134448` at `q <= 7`).

## 3. Item 2: Corollary D-M (PASS)

At a root `omega` of `x^m = -1`, `hat S(omega) = -b(omega)` and
`hat T(omega) = w(omega)(1 + omega^m) = 0`, so `hat D(omega) = |b(omega)|^2`.
Summing over the `m` roots, `sum_omega omega^s` is `m` at `s = 0`, `-m` at
`s = m` and `0` otherwise for `s in [0,2m)`, so the left side is
`m D_0 - m D_m`; the right side is `m sum_t b_t^2` because `s - t ≡ 0 (mod m)`
forces `s = t` for `s, t in [0,m)`. With `D_0 = 0` this is `D_m = -sum b_t^2`.
The count `D_m = -#(b_t != 0)` follows since `b_t in {-1,0,1}`. The engine
reproduces the identity at every scanned case.

Note that D-M alone gives the `(a) <=> (b)` half of Theorem D-ZERO (the single
form `s = m` decides `b = 0`); the note's route through ID-D is also correct.

## 4. Item 3: Theorem D-ZERO and the exact counts (PASS)

**The proof is correct line by line.** `(b) => (a)`: `b = 0` gives `V = w`,
so `S = T` and `D = 0`. `(a) => (b)`: `b b^- = 0` in the quotient, and at
every complex root `omega` of `x^m + 1`, `b(omega) b(omega^-1) =
|b(omega)|^2 = 0` because `b` has integer coefficients and `|omega| = 1`;
so `x^m + 1` divides `b` over `C`, and `deg b < m` with `x^m + 1` monic gives
`b = 0`. `(b) <=> (c)`: `b = Delta ++ e` (lengths `d` and `G`); since `q | d`
the range `j < d` covers every residue, so `Delta = 0` iff `p` is
`rho`-invariant iff `minperiod(p) | gcd(q,rho)`; given `Delta = 0`,
`e_t = f_k(t)` on all `t < G`, and `G >= q` covers every residue, so `e = 0`
iff `p` is `k`-invariant iff `minperiod(p) | gcd(q,k)`; finally
`gcd(q,k,rho) = gcd(q,k,G) = gcd(q,k,G-k)`. Every use of `q | d` and
`G >= q` is stated, and both hold in the regime.

**The counts are reproduced exactly** by the audit's own engine at `q <= 7`:
`Z_G = locus(g12)` in `1780/1780` cases, `10898` zeros over all admissible
`L`, `3876` at `L = G`, `0` primitive zeros, and the full `D`-system zero set
equals `Z_G` in `1780/1780` cases. The `q <= 6` subfamily reproduces the
audited figures exactly (`1080/1080`, `6414` zeros, `2476` at `L = G`,
`0` primitive, `40` instances, `87` `L` values). The per-`q` counts
(`B = 20, 80, 178, 314, 488, 700`; zeros `40, 278, 838, 1592, 3666, 4484`)
also reproduce.

## 5. Item 4: Corollary SYM-RED (PASS with repair R-O3SY-1)

**The logic is correct as a conditional.** If `Z_G(k) ⊆ Z_D(k)` then, with
`locus(g12) ⊆ Z_G(k)` from the audited `LOCUS-ZERO`,
`Z_G(k) = locus(g12)`; and `locus(g12) ⊆ Z_G(G-k)` again by `LOCUS-ZERO`,
since `g12 = gcd(q,k,G-k)` is symmetric in `k` and `G-k`. Applying the same
at `G-k` gives `Z_G(k) = Z_G(G-k)`. The converse is explicitly not claimed
(a symmetric pair can both be strictly larger than the locus), and no
conjecture is used as a premise: the corollary is an implication and the
verdict row for the symmetry at `L = G` is `OPEN`.

**R-O3SY-1.** The parenthetical "(equivalently `Z-G-LOCUS` at `k`)" and the
identification `Z_D = locus(g12)` in Sec. 3.2 are valid only if `Z_D` is the
full `D`-system of Theorem D-ZERO (all `s`, equivalently `s = m` by D-M).
The note had written "the `D`-system is `s = 1..G-1`". The restricted system
is **not** `locus(g12)` in general: at `(q,d,G,k,p) = (5,5,6,3,13)`
(`m = 11`) one has `D_s = 0` for every `s = 1..G-1 = 5` but `D_11 = -4`
(`b != 0`), so its zero set strictly contains `b = 0`. Inside the O3 family
the two systems do coincide at every scanned instance (`1080/1080` default,
`1780/1780` deep), but that is a finite coincidence, not a theorem. The
statement is narrowed to the full `D`-system; the proved equivalence
`Z_G = locus iff Z_G ⊆ {b = 0}` is unaffected, since `{b = 0} = locus` and
`locus ⊆ Z_G`.

## 6. Item 5: Lemma COMP-INV (PASS)

The proof is correct. For `p' = 1 - p`, `w' = 1 - w`, `v' = 1 - v`,
`z' = 1 - z`, so `b' = (v' z') - w' = -b` and `sum_j b_j = |v z| - |w| = 0`
(since `|v z| = m = |w|` and `z` is a rearrangement of `P = w[:G]`). In
`D_s = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s` the linear part becomes
`-2 sum_j b_j + sum_j b_j (w_{j-s} + w_{j+s})`, equal to the original, and
`Q'_s = Q_s`; hence `D' = D` and `E' = E` on the range where the formula is
used (and, by evenness, everywhere). The engine checks complement closure of
`Z_lmin` on `2604` default / `4004` deep words, with no failure.

## 7. Item 6: rotation closure is refuted at `q = 6` (PASS)

Recomputed exactly with the audit's own engine:

- `q <= 5`: rotation closure of `Z_lmin` holds in all `1240` words;
- `q = 6`: it fails in `12` of the `1364` words;
- `q = 7`: it holds in all `1400` words.

The first witness in `(d, rho, k, p)` order is
`(q,d,rho,G,L,k,p) = (6,6,2,38,37,3,9)` (the note writes `p = 001001`, the
binary numeral of `9`), with

```
Z_37 = {000000, 001001, 010010, 101101, 110110, 111111} = {0,9,18,45,54,63},
rot(001001) = 100100 = 36 not in Z_37.
```

Both `9` and `36` have minimal period `3`. The refutation is exact and
correct; it is a refutation of a strengthening, not of any theorem in the
chain.

## 8. Item 7: restriction on exact-period strata (PASS with repair R-O3SY-2)

**The labels are right**: the easy direction `Z(q') ⊆ Z(q)` for words of
exact period `q' | q` is PROVED, the reverse is COMPUTED exact (`0`
exceptions) and stays OPEN.

**The easy direction is true, but its written proof needs one step
(R-O3SY-2).** `w, v, z`, hence `D_s`, are indeed the same for the parameters
`q` and `q'` when `p` is `q'`-periodic and `q' | q`. From `D_{r+q'} = D_r`
for `1 <= r <= L-q'-1`, the claim `E^{(q)}_s = D_{s+q} - D_s = 0` for
`1 <= s <= L-q-1` follows by stepping from `s+q` down to `s` in `q/q'`
steps: every intermediate index lies in `[s, s+q-q'] ⊆ [1, L-q'-1]`, so each
step is one of the known equalities. The note's sentence "`D` is `q`-periodic
on `[1-q, S]`, in particular `E_s = 0`" does not cover the step because
`s+q` can exceed `S = L-q'-1`; the chaining argument closes it. The repair
adds the chaining to Sec. 5.1; the verdict PROVED is correct.

**The reverse direction is reproduced**: `p in Z_q(L) iff p in Z_{q'}(L)`
at every proper divisor stratum, every instance, every admissible `L` and
every non-orbit `k`: `17136` checks at `q <= 6`, `21620` at `q <= 7`, `0`
exceptions, from the audit's own engine. The note claims no proof of it.

## 9. Item 8: the conjectures stay conjectures (PASS)

Every label was checked against the statement:

- `Z-G-LOCUS` (`Z_G = locus(g12)` at `L = G`): CONJECTURE / OPEN
  (verdict row 11; Secs. 6, 7; ledger). Reproduced `1780/1780`.
- `Z-UNION` (`Z_L ⊆ locus(g1) ∪ locus(g2)`): CONJECTURE / OPEN (row 10,
  Secs. 6, 7). Reproduced `4941/4941`.
- The `k <-> G-k` symmetry for `L < G`: CONJECTURE, not proved; at `L = G`
  it is conditional on `Z-G-LOCUS` (row 5, `OPEN`).
- The reverse restriction: OPEN, only COMPUTED (row 9, Sec. 5.2).

Nothing is upgraded: `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for
`h >= 2d` stay OPEN, `c = 3` is NOT STARTED, and the `PROVED` labels are
attached only to ID-D, D-M, D-ZERO, the D-system symmetry, COMP-INV, the
easy restriction direction and the conditional SYM-RED.

## 10. Item 9: scope (PASS)

The note is under the #506 scope lock, at exactly `eps = 1/20`, in the
`c = 2`, `q ∤ m` case. It states `O3 stays OPEN; no leaf upgraded; milestone
2 not complete` in the summary, the verdict table and the ledger, contains no
Lean, and uses no `axiom`, `sorry` or `admit` (there is no Lean file). No
claim removed by an earlier audit is reintroduced: the reversal route is
cited as REFUTED (R-O3S0-3), the form-permutation explanation as REFUTED
(R-O3S0), the fixed-instance `cut_A` span as failed (R-O3S-5), the
ideal-membership search as blocked by `IDEAL-EQUIV` (R-O3ZG-1..4), and
`LIMIT-FORCE(1)` (false, R-O3RZ-1) is not used.

## 11. Item 10: the verifier (PASS with caveats)

**Rerun.** `python3 verify_506_x10_o3_sym.py`: `OK` in `37` s (note: about
`45` s); `--deep`: `OK` in `146` s; `--mutate`: `OK` (`10/10` caught) in
`54` s; peak RSS `17.2 MB` (the note says `15.7 MB`; both are far below
`1.5 GB`).

**Counts pinned and asserted.** Every total count is in `PINS`: the engine
cross-check, the `B`/`C` identity counts, all `E` family totals in both
modes (including the `q <= 6` audited subfamily), the `F` restriction count,
and the `M` mutation counts. A reduced range fails: narrowing the deep scan
to `q <= 5` fails the `E qmax` pin, and both `B`/`C` counts are pinned.

**Failures fatal, exact comparisons.** `check` raises `AssertionError`,
`main` does not swallow it, and the top level returns `1`; every comparison
is an exact integer or set equality (there is no text parsing at all, so no
substring test).

**Non-vacuity: 25 further valid mutations** (exact single textual
replacements on private copies; nothing in the repository changed):
`15` caught, `10` survived. Caught examples: the `Z-UNION` target narrowed to
`locus`, the containment target flipped, the `D_m` sign, the first-nonzero-`E`
search skipping the last form, the `F` restriction equality flipped, `z`
read with period `q`, the locus divisibility reversed, the defect sign, the
primitive filter dropped, the zero total made constant, rotation closure
forced true, the `b = 0` target shifted to another `k`, the full `D`-system
discarded, `s0` off by one and the `Z_L` prefix off by one. Survivors are of
two kinds: (i) `==` weakened to `<=`/`>=` where the equality holds on the
whole scanned range (`Z_G == Dfull`, `Z_G == locus` given the containment
check, the symmetry, the `A` engine, `in_system == 0` to `>= 0`), and the
complement forced true; (ii) check removals (`C:Dzero-bzero`, `F:D-blind`,
`B:quot`) and the equivalent `minperiod` range. The first kind cannot be
detected by a success count when the relation is in fact equality, but the
delivered code does use `==`, and the audit's own verifier checks the exact
predicates. The second kind is a real (if local) loss of coverage when a
check is deleted; the removed `C:Dzero-bzero` check is mathematically
redundant given `B:dm` (`D_m = -sum b^2`) and `C:bzero-locus`.

**Caveat.** The packet verifier pins totals only: the per-`q` `B0` and zero
counts and the per-`q` rotation-failure split quoted in the note's table are
not pinned (they are correct: the audit verifier pins them).

## 12. Item 11: the gap-map update (PASS with repair R-O3SY-1)

The O3-sym paragraph states the reproduced counts accurately (`1780/1780`,
`4941/4941`, `10898` zeros, `0` primitive, `12` of `1364` rotation failures
with the first witness, `17136`/`21620` restriction checks, `10/10`
mutations), is explicitly labelled `UNAUDITED`, and upgrades no label: O3
stays OPEN, `E16` stays OPEN, milestone 2 is not claimed complete, and the
exact `eps = 1/20` is preserved. Its phrasing "`Z-G-LOCUS` at `L = G` is
exactly `E => D` at `L = G`" is accurate for the full `D`-system (the
restricted-system reading is R-O3SY-1). This `AUDIT-STATUS` is appended
below the entry.

## 13. Repairs

- **R-O3SY-1 (Secs. 3.2, 3.3 and verdict row 5).** The `D`-system used in
  the equivalence is the full one (every `s`, equivalently `s = m`);
  the restricted system `s = 1..G-1` is not `locus(g12)` in general
  (counterexample `(5,5,6,3,13)`), and its coincidence with the full system
  in the family is COMPUTED only. No theorem or count is weakened.
- **R-O3SY-2 (Sec. 5.1 and verdict row 8).** The easy restriction direction
  is proved by an explicit chaining step; the range sentence alone does not
  cover `s+q > S`. The statement stays PROVED.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3SY-1..2**
