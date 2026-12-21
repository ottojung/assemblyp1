# Independent audit of `x10-o3-ideal-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-21, PASS with repairs R-O3ID-1 to
R-O3ID-3.** The audited packet is
[x10-o3-ideal-506.md](x10-o3-ideal-506.md) (branch
`origin/research/506-s50-o3ideal-20261221`, tip `dd78c7e7`, packet commit
`a4508ef9`) with its verifier [verify_506_x10_o3_ideal.py](verify_506_x10_o3_ideal.py)
and the O3/E16 gap-map update. This review was written on
`research/506-s50-o3idealaudit-20261221`, based on the packet branch with
`origin/optimal-noisy` (`51f45589`) merged in. Issue #506, milestone 2,
exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

Documents read before starting, in their repaired forms: the scope lock; the
O3 and E16 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all their
`AUDIT-STATUS` paragraphs; [x10-o3-ed-506.md](x10-o3-ed-506.md) with
[x10-o3-ed-506-review.md](x10-o3-ed-506-review.md) (R-O3ED-1..7),
[x10-o3-period-506.md](x10-o3-period-506.md) with
[x10-o3-period-506-review.md](x10-o3-period-506-review.md) (R-O3PR-1..4),
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) with
[x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md) (R-O3FS-1..6),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md) with
[x10-o3-idcut-506-review.md](x10-o3-idcut-506-review.md) (R-O3IC-1..3),
[x10-o3-sym-506.md](x10-o3-sym-506.md) with
[x10-o3-sym-506-review.md](x10-o3-sym-506-review.md) (R-O3SY-1..2),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) with
[x10-o3-s0bound-506-review.md](x10-o3-s0bound-506-review.md) (R-O3SB-1..6),
and the earlier O3 notes with their reviews through their repair notes and the
gap-map `AUDIT-STATUS` paragraphs (base chain, `rotcls` chain, `eid`, `ring`,
`span`, `mind`, `dindfix`, `force`, `limit`, `limitz`, `revz`, `s0`,
`zglocus`, `short`, `twoarc`, `c2`, `words`, `reg`, `step`, `arc`, `border`,
`crot`, `lag`, `lagfib`, `ring`, `rot`). **All repairs stay in force.**

The independent verifier is
[verify_506_x10_o3_ideal_audit.py](verify_506_x10_o3_ideal_audit.py), written
**from scratch for this audit with no code shared with the packet verifier**.
It rebuilds the word model as explicit bit lists (never the packet's bitmask
engine), computes the ordered 11-pair counts by direct double loops over the
set positions, and re-derives from the definitions the `E`-system, the
`C2-DEFECT` `b`-formula, the certificate identity, the `E`-zero set, the
six-periodic stratum, the degree-0 elimination over `Fraction` and the
degree-1 integer dual. The certificate table `CERT` and the dual `DUAL1` are
read as **data** with `ast.literal_eval`; the packet's checking code is never
imported or executed. Standard library only, exact integers and `Fraction`,
no randomness, no floating point in any decision. On `billy-dev`: default
`OK` in about `26`-`35` s, `--mutate` `OK` (`17/17` caught) in about `67` s,
`--rank` `OK` in about `6` min, peak RSS `53` MB, far below `1.5` GB and the
`20`-minute budget.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The degree-2 certificate at `(12,1,12,85,6)`, or the proof that none exists; exact independent expansion | **PASS**: the certificate is exact and is independently expanded; degree `2` is minimal |
| 2 | The `K = G-k` slip argument for the central band, if reached | **PASS**: it is not obtained and is recorded `OPEN`; the boundary-form claims are confirmed exactly |
| 3 | Every exact computation: rerun the verifier, recompute a meaningful part independently | **PASS** |
| 4 | Imports at their audited scope in repaired form; no removed claim reintroduced | **PASS with repair** R-O3ID-1 (`ID-CUT` is a CONJECTURE for general `q`; every other import is in repaired form) |
| 5 | The failed approaches are recorded, not used | **PASS** |
| 6 | Scope: O3 stays OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit | **PASS** |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous; at least `10` further mutations | **PASS with caveats** (`15` further mutations: `13` caught, `2` survivors explained) |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O3ID-1 (the `ID-CUT` parenthetical is narrowed; the entry is labelled `UNAUDITED` and upgrades no label) |

AUDIT-STATUS: <<Independent audit `o3idealaudit-20261221` (2026-12-21), [x10-o3-ideal-506-review.md](x10-o3-ideal-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_ideal_audit.py](verify_506_x10_o3_ideal_audit.py), no shared code, `OK` default, `--mutate` `17/17`, `--rank` `OK`, peak `53` MB, under `1.5` GB and `20` min): overall **PASS with repairs** (R-O3ID-1 to R-O3ID-3; `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete): item 1 **PASS** (the `666`-term certificate `cut_1 = sum_s g_s E_s` is re-expanded exactly at all `4096` binary `p` by an independent word-list engine and again through the definitional `C2-DEFECT` formula; every published statistic is reproduced -- `13` values of `s`, per-`s` counts `79,78,77,72,75,74,72,31,25,26,31,9,17`, degrees `13/133/520`, height `12`; degree `0` fails by exact `Fraction` elimination with rank `13`, and `cut_1` and `D_m` are outside the span; the degree-`1` integer dual has `9` terms, `936` annihilations and value `2`; modular rank `698` modulo each of `2^31-1`, `2^31-19`, `32003` is reproduced); item 2 **PASS** (the `K = G-k` slip argument is **not** obtained and is recorded OPEN; dropping `s = 72` breaks the identity at exactly `3262` words, and each of `s = 68,69,70,71` is essential too, with `2764,3216,2176,2930` failing words); item 3 **PASS** (the packet verifier reruns `OK` in `21.6` s and `--mutate` `7/7` in `39.2` s at `28.3` MB; the independent verifier recomputes every exact count of the note and the ledger, and the lift narrative is descriptive and not needed by any proof); item 4 **PASS with repair** R-O3ID-1 (every import is at its audited scope in repaired form -- `TWO-ARC-CLASS` (R-TWOARC-1..5), `C2-FORM`/`C2-DEFECT` (R-O3RC2-1), Lemma E-FIX, Theorem D-ZERO as the full `D`-system (R-O3SY-1), `LOCUS-ZERO`, Theorem REFL as the bijection only (R-O3SH-2), the conditional Corollary SYM-RED applied where its hypothesis is proved, and Theorem IDEAL-EQUIV/Corollary EQUIV-ROUTE (R-O3ZG-1..4) -- and no removed claim is reintroduced: the pure cone argument, both cuts from `ID-CUT`, the `q = 6` rotation argument, plain reversal and form permutations are all recorded as insufficient/refuted and unused; but `ID-CUT` is a **CONJECTURE** for general `q` (R-O3SB-6, R-O3IC-2), proved only at `rho = 0` and computed at `q <= 9` (`q <= 11` deep), while the note calls it "audited, PROVED for every q" and lists it among audited theorems -- not proved at `q = 12`; the instance identity `E_13 = -cut_6` is checked directly at all `4096` words, so the conclusion does not depend on it; the note is narrowed in every such place); item 5 **PASS** (the failed approaches are recorded and none is used or retried: cone insufficiency, the two-cut obstruction, the rotation refutation at `q = 6`, plain reversal and form permutations); item 6 **PASS** (`O3` and `E16` stay OPEN, no leaf is upgraded, milestone 2 is not complete, exactly `eps = 1/20` is used, there is no Lean file, axiom, `sorry` or `admit`, and `c = 3` is not started); item 7 **PASS with caveats** (the packet verifier's `PINS` are literal and asserted and every block failure is fatal through `check`/`main`, there is no text parsing and the checks are non-vacuous; `15` further mutations on copies: `13` caught -- `E` lag, `E` sign, rotation `G-K`, `v` from the head, `T = w + v`, target `cut_2`, dropping `s = 72`, an `ezero` pin, the `E_13` sign, `mono_val` `all` to `any`, `SMAX` narrowed, the degree space truncated, a dual coefficient changed -- and `2` survivors, both explained: the six-periodic count pin is computed with the same predicate so a `5`-periodic variant survives (the `E`-zero set check `{0,4095}` still covers the conclusion), and removing the test-only mutation block survives by construction; the per-`s` counts, the degree split and the exact constant term are pinned only in this audit verifier); item 8 **PASS with repair** R-O3ID-1 (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED` and upgrades no label -- `O3` stays OPEN and `E16` stays OPEN -- but its "the audited Theorem ID-CUT at `k = 6`, `s = 13`" must be read as the `ID-CUT` conjecture with the identity checked directly; this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

## 1. Item 1: the degree-2 certificate (PASS)

**The identity is exact.** The audit verifier rebuilds `w, P, v, z, S, T` from
the definitions (`w` the length-`m` prefix of `p^infinity`, `P = w[:G]`,
`v = w[G:m]`, `z_t = P_{(t+k) mod G}`, `S = w+v+z`, `T = w+w`, `m = G+d`),
computes `D_s = n_11(S,s) - n_11(T,s)` by counting ordered pairs on the
`2m`-circle with explicit position lists, forms `E_s = D_{s+q} - D_s`, and
checks

```
cut_1(p) = sum_{s in S*} g_s(p) E_s(p)   for every p in {0,1}^12,
S* = {1,2,3,4,5,6,7,9,68,69,70,71,72},
```

at all `4096` words, with `g_s` evaluated exactly over one common integer
denominator. The same identity is then rechecked with `E_s` computed from the
definitional `C2-DEFECT` formula `D_s = sum_j b_j (w_{j-s}+w_{j+s}) + Q_s`
(the claim of the note's Evidence sentence; see R-O3ID-3). A one-off
cross-check in the audit session (not part of the committed verifier) found
the independent `E` values equal to the packet engine's at every one of the
`294912` `(p,s)` pairs.

**Every statistic is reproduced**: `666` nonzero terms; `13` values of `s`;
per-`s` counts `79,78,77,72,75,74,72` at `s = 1..7`, `31` at `s = 9` and
`25,26,31,9,17` at `s = 68..72`; by multiplier degree `13, 133, 520`; largest
numerator or denominator `12` decimal digits; every mask a subset of the `12`
variables of size at most `2`.

**Degree 2 is minimal.** Exact `Fraction` elimination in the `79`-dimensional
multilinear space of degree `<= 2` gives rank `13` for the `72` forms `E_s`,
with `cut_1` outside the span (and `D_m = -sum b_t^2` outside too). For degree
`<= 1` the audit independently checks the displayed integer dual
`y = -2p_9 + 2p_11 - p_6p_7 + 2p_6p_9 - p_6p_11 + p_7p_8 - p_8p_9 + p_9p_10 - p_10p_11`
against the verifier's `DUAL1` table; it annihilates all `936` columns
`p^alpha E_s` (`|alpha| <= 1`) and gives `y . cut_1 = 2`. The argument is
correct: a degree-`<= 1` certificate would give `2 = sum x y.(p^alpha E_s) = 0`.

**Repair R-O3ID-2.** The representative entry in Sec. 3.1 is wrong: it says
the constant term of `g_1` is `735815855/23421168`, but the pinned table has
`735815855/11710584`; the claimed value fails the identity at `4032` of the
`4096` words. The note is corrected.

## 2. Item 2: the `K = G-k` slip argument (PASS)

The note states plainly that no general argument at `K = G-k` is obtained
and keeps it **OPEN**; this is the correct verdict, and no proof is claimed.
The supporting exact claims are confirmed: `K = G-k = 79`; dropping `s = 72`
breaks the identity at exactly `3262` words; each of the other boundary forms
is essential as well (`s = 68,69,70,71` fail at `2764,3216,2176,2930` words),
so the support near `K` is real. The conditional chain quoted for general
parameters (`CUT-LAG`, `ONE-CUT`) is correct *as a conditional* on `ID-CUT`
(see R-O3ID-1); at this instance `gcd(12,6) = 6` does not divide
`gcd(12,79) = 1`, so it does not apply, and the note says so.

## 3. Item 3: every exact computation (PASS)

The packet verifier reruns `OK` (`21.6` s, `28.3` MB) and `--mutate` `OK`
(`7/7`, `39.2` s); its timing `23`/`29` s in the note is load-dependent and
not a claim. The independent verifier recomputes, with no shared code,
`E_13 = -cut_6` at all `4096` words, the `E`-zero set `{0,4095}`, the `64`
six-periodic words with exactly `2` `E`-zero, the `64`-word stratum, the
`4096` certificate evaluations (twice), the degree-0 rank `13`, the degree-1
dual and the modular rank `698` modulo each of the three primes
(`--rank`). The only exact figure in the note not reproduced is the narrative
of the lifting search (the `698` coordinates, the `4` failing words at the
first lift, the `93`-bit second lift): it is descriptive, and the note itself
says no rank claim is used. Recorded as caveat R-O3ID-5.

## 4. Item 4: imports (PASS with repair R-O3ID-1)

Every import is used at its audited scope in repaired form:

- `TWO-ARC-CLASS`: R-TWOARC-1..5; the normal form only.
- `C2-FORM`/`C2-DEFECT` and the `E`-system: R-O3RC2-1.
- Lemma `E-FIX`: audited in the base-6 review.
- Theorem `D-ZERO`: the **full** `D`-system is meant (R-O3SY-1); the note
  says "the full `D`-system" in Sec. 3.2, which is the repaired form.
- `LOCUS-ZERO`: R-O3SB-4 etc.; used only as the inclusion it is.
- Theorem `REFL`: bijection only (R-O3SH-2); the note does not claim the set
  equality.
- Corollary `SYM-RED`: conditional; it is applied at the instance only after
  `E => D` is proved there, so its hypothesis is discharged.
- Theorem `IDEAL-EQUIV`/Corollary `EQUIV-ROUTE`: R-O3ZG-1..4; the use
  (`cut_g in (E_s)` iff `Z_L ⊆ locus(g)`) is exactly the audited statement.

**Repair R-O3ID-1 (ID-CUT).** `ID-CUT` is a **CONJECTURE** for general `q`
(R-O3SB-6, R-O3IC-2): it is proved only at `rho = 0` and computed exactly at
`q <= 9` (`q <= 11` deep). At this instance `q = 12`, so it is neither proved
nor computed by the chain. The note nevertheless writes "Theorem ID-CUT
(audited, PROVED for every q)" (Lemma 5.1), "consistent with Theorem ID-CUT"
(Sec. 4.1), "from the audited ID-CUT" (Sec. 6), "ID-CUT is audited" (Sec. 7)
and lists it among audited imports (header and ledger). Every such place is
narrowed to the conjecture, with the instance identity `E_13 = -cut_6`
checked directly at all `4096` words (so the conclusion stands without it);
the packet's own verifier rechecks that identity directly.

No claim removed by an earlier audit is reintroduced: the pure cone argument
is recorded insufficient and unused; the route supplying both cuts from
`ID-CUT` is recorded impossible (`TWO-CUT-OBSTRUCTION`) and unused; the
rotation argument refuted at `q = 6` (R-O3SY-1) is recorded and unused; plain
reversal (R-O3S0-3) and form permutations (R-O3S0) are recorded and unused;
`LIMIT-FORCE(1)` and the fixed-instance span for `k` near `G` appear nowhere.

## 5. Item 5: failed approaches (PASS)

Sec. 8 and the ledger record the CRT rational-reconstruction failure (resolved
by `2`-adic lifting, not by more primes), the pure cone argument, the two-cut
obstruction, the rotation refutations at `q = 6`, and plain reversal/form
permutations. None is retried or used in a proof. The CRT narrative is not
reproduced (it is a search-process account), which changes nothing.

## 6. Item 6: scope (PASS)

`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf is upgraded, milestone 2 is
not complete, exactly `eps = 1/20` is used, `c = 3` is not started, there is
no Lean change and no `axiom`, `sorry` or `admit`. `Z-G-LOCUS` stays a
CONJECTURE; `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` stay
OPEN; the `Z_G = locus(g12)` equality is claimed only for `q = 2` and
`rho = 0`, matching the chain.

## 7. Item 7: the packet verifier (PASS with caveats)

`PINS` are all literal and asserted (`A` `688128`/`0`, `A2` `16384`/`0`, `B`
`4096`/`2`/`64`/`2`, `C` `4096`/`0`/`666`/`13`/`12`, `D` `13`/`False`, `E`
`936`/`9`/`936`/`2`); every block failure is fatal through `check` and
`main`; there is no text parsing (the certificate is a literal table); the
checks are non-vacuous. `15` further mutations on copies were tried, `13`
caught and `2` survived:

- *survived*: replacing the six-periodic predicate `p & 63 == (p >> 6) & 63`
  by a `5`-periodic one in the stratum loop still prints `OK`, because its
  count pin is computed with the same predicate and `E`-zero is only the two
  constants; the separate `ezero == [0, N-1]` check still covers the
  conclusion. Recorded as caveat R-O3ID-4.
- *survived*: disabling the test-only `block_M` in `--mutate` mode, by
  construction.

The other `13` (`E` lag, `E` sign, rotation `G-K`, `v` from the head,
`T = w + v`, target `cut_2`, dropping `s = 72`, an `ezero` pin, the `E_13`
sign, `mono_val` `all` to `any`, `SMAX` narrowed, the degree space
truncated, a dual coefficient changed) are all caught.

## 8. Item 8: the gap-map update (PASS with repair)

The added paragraph states the reproduced figures (`666` terms, `13` values
of `s`, the `4096`-word checks, rank `13`, the `936`-column dual, the
`3262`-word drop, `O3`/`E16` OPEN, no leaf upgraded) and is explicitly
labelled `UNAUDITED`; it upgrades no label. Its `ID-CUT` parenthetical ("the
audited Theorem ID-CUT") is the same overclaim repaired by R-O3ID-1; the
paragraph is left as the packet wrote it and this AUDIT-STATUS records the
repair. The `E16` settling entry keeps `LABEL: OPEN`.

## 9. Repairs applied

- **R-O3ID-1 (imports, Sec. 4.2/5/6/7, header, ledger, and the gap-map
  paragraph).** `ID-CUT` is a CONJECTURE for general `q`
  (R-O3SB-6/R-O3IC-2), not a proved theorem; it is not proved at `q = 12`.
  The instance identity `E_13 = -cut_6` is checked directly at all `4096`
  words. Every statement treating `ID-CUT` as proved is narrowed.
- **R-O3ID-2 (Sec. 3.1).** The constant term of `g_1` is
  `735815855/11710584`, not `735815855/23421168` (the latter fails at `4032`
  of `4096` words).
- **R-O3ID-3 (Sec. 3.1/Evidence).** The independent recheck of the
  certificate through the definitional `C2-DEFECT` formula is not in the
  packet verifier; it is performed by
  [verify_506_x10_o3_ideal_audit.py](verify_506_x10_o3_ideal_audit.py) and
  passes. The sentence is attributed correctly.

None of the repairs weakens a theorem or a finite count.

## 10. Branch and commits

The audit is on `research/506-s50-o3idealaudit-20261221`, based on the packet
branch `research/506-s50-o3ideal-20261221` (`dd78c7e7`, itself after merging
`origin/optimal-noisy` at `51f45589`); the review, the audit verifier, the
note repairs and the gap-map update are committed there (signed per
AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3ID-1 to R-O3ID-3**
