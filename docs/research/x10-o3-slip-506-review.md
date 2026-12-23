# Independent audit of `x10-o3-slip-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-23, PASS with repairs R-O3SL-1 and
R-O3SL-2.** The audited packet is [x10-o3-slip-506.md](x10-o3-slip-506.md)
(branch `origin/research/506-s50-o3slip-20261222`, tip `d086f905`, a merge
of `61538758`; research commit `61ae0af2`) with its verifier
[verify_506_x10_o3_slip.py](verify_506_x10_o3_slip.py) and the O3 gap-map
paragraph. This review was written on
`research/506-s50-o3slipaudit-20261222`, based on the packet branch with
`origin/optimal-noisy` (`61538758`) merged in. Issue #506, milestone 2,
exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). **O3 stays
OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_slip_audit.py](verify_506_x10_o3_slip_audit.py), written
**from scratch for this audit with no code shared with the packet verifier**:
words are Python integer bitsets over the `q`-cycle, the defect comes from
the `2m`-circle cut identity `W_s = cut_T(s) - cut_S(s) = 2 D_s`
(cross-checked against the definitional ordered `11`-pair count, `1848`
checks), the block sums of `TAIL-K` are explicit index sums over the word
lists, and every count is an exact integer. Standard library only (`sys`,
`itertools`, `math`), exact integers, no randomness, no floating point in
any decision; every count is asserted against a literal pin, every block
failure is fatal, and `--mutate` runs ten semantic mutations that must each
be caught. Measured on `billy-dev`: default `OK` in `6.9` s, `--mutate` `OK`
(`10/10`) in `7.8` s, `--deep` `OK` in `64.7` s, peak RSS `12.9` MB, far
below `1.5` GB and the `20`-minute budget.

Documents read before starting, in their repaired forms: the scope lock; the
O3 and E16 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all their
`AUDIT-STATUS` paragraphs; [x10-o3-claim-506.md](x10-o3-claim-506.md) with
its audit (R-O3CL-1..2); [x10-o3-kedge2-506.md](x10-o3-kedge2-506.md)
(R-O3KE2-1..2); [x10-o3-kedge-506.md](x10-o3-kedge-506.md) (R-O3KE-1..4);
[x10-o3-band-506.md](x10-o3-band-506.md) (R-O3BD-1..5);
[x10-o3-kg-506.md](x10-o3-kg-506.md) (R-O3KG-1..8);
[x10-o3-ed-506.md](x10-o3-ed-506.md) (R-O3ED-1..4);
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4);
[x10-o3-sym-506.md](x10-o3-sym-506.md) (R-O3SY-1..2);
[x10-o3-zglocus-506.md](x10-o3-zglocus-506.md) (R-O3ZG-1..4);
[x10-o3-short-506.md](x10-o3-short-506.md) (R-O3SH-1..3); and the earlier
`c = 2` notes with their reviews. **All repairs stay in force.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The direct `K = G-k` slip argument: exact statement, proof line by line, side conditions; does it handle the central band | **PASS with repair** R-O3SL-1 (`TAIL-K` is a stratum lemma; its statement "for every `p`" is false, exact counterexample `(2,2,4,3,(0,1))`: `D_K = 1 != 0 = Lin_TT+Q_TT`; `SLIP-SHAPE`, `SLIP-NORM` and `UNION-EQUIV` are re-derived and correct) |
| 2 | The exact obstruction if claimed: exact values at the smallest failing instance | **PASS** (no counterexample is claimed; the obstruction is the open `E-FORCE`; the off-stratum edge values `(2,2,12,3,(0,1))`: `D_K = 9`, `D_{K+q} = 11`, `E_K = 2`, `cut_rho = 0`, not `E`-zero, are recomputed definitionally) |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with own code | **PASS** (packet verifier default `OK` `8.1` s, `--deep` `OK` `59.7` s, `--mutate` `OK` `8/8`, `13.1` MB; every pin reproduced on independent code: engine `1848`, slip-shape `1712`, norm `384`, cut identities `120`, `E` per-`q` and `--deep`, witness, `7614`) |
| 4 | Imports at audited scope in repaired form; no removed claim reintroduced | **PASS with repair** R-O3SL-2 (the `CLAIM-S`/`K-EDGE-STRAT` citation is conservatively `UNAUDITED` but says "pending R-O3CL-1..2", which is stale: the claim packet was audited) |
| 5 | Failed approaches recorded, not used | **PASS** |
| 6 | Scope: O3 OPEN, E16 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom/`sorry`/`admit` | **PASS** |
| 7 | The verifier: counts pinned, failures fatal, exact parsing, non-vacuous; at least 10 further mutations | **PASS with caveats** R-O3SL-3..4 (`14` further mutations: `10` caught, `4` explained survivors; argument parsing is by membership, so `--deeep` is silently ignored; the `E`-range endpoint `G-q` is not pinned) |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O3SL-1 (the paragraph repeats the `TAIL-K` overstatement; every count in it matches, and no label is upgraded) |

AUDIT-STATUS: <<Independent audit `o3slipaudit-20261222` (2026-12-23), [x10-o3-slip-506-review.md](x10-o3-slip-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_slip_audit.py](verify_506_x10_o3_slip_audit.py), no shared code, standard library only, exact integer bitsets, `OK` default `6.9` s, `--mutate` `10/10`, `--deep` `64.7` s, `12.9` MB peak): item 1 **PASS with repair** R-O3SL-1 (`TAIL-K` is a stratum lemma: the block split of `D_s` by the support of `b` uses the stratum support `[0,d) u [m-k,m)`, and off the stratum `D_K != Lin_TT(K)+Q_TT(K)`; exact counterexamples `(2,2,4,3,(0,1))` with `D_K = 1`, `Lin_TT+Q_TT = 0` and, in the O3 regime, `(2,2,12,3,(0,1))` with `D_K = 9`, `Lin_TT+Q_TT = 2`; the lemma holds at every stratum word, `11978` further checked; `SLIP-SHAPE` is re-derived and reproduced at `1712` points over every `p` of four pins, `SLIP-NORM` in both orientations at `384`, and `UNION-EQUIV` is correct: (a) immediate from `g_12 | g_1, g_2`, (b) uses `Claim S` at `k` and at `G-k` (the reflection `p'_j = p_{rho-1-j}` is the audited bijection `REFL`, `minperiod` preserving, and `g_1' = g_2` at the reflected instance) then the full `D`-system `D-ZERO`; the primitive content of `Z-UNION` is exactly `E-FORCE` and the `rho = 0` exception is correctly delegated to `Z-RHO0`); item 2 **PASS** (the exact obstruction is the open `E-FORCE`, not a counterexample; the off-stratum witness `(2,2,12,3,(0,1))` reproduces definitionally: `D_K = 9`, `D_{K+q} = 11`, `E_K = 2`, `cut_rho = 0`, not `E`-zero); item 3 **PASS** (packet verifier rerun default/`--deep`/`--mutate` all `OK`, `8/8`; my independent engine reproduces every packet pin -- engine `1848`, slip-shape `1712`, norm `384`, cut identities `120`, `E` per-`q` `90,150,174,186,330,258,342,438,426` and `2394` total, witness `1`, `7614` window-zero cases); item 4 **PASS with repair** R-O3SL-2 (imports `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E`-system, `E-FIX`, `D-ZERO` (full system, R-O3SY-1), `LOCUS-ZERO`, `K-EDGE`, `CLAIM-S-QK`, `CLAIM-S-BAND`, `REFL` (bijection only), `Z-RHO0`, `Q2-COMPLETE`, `START-VANISH`/`TAIL-VANISH`/`CROSS` at their audited scopes in repaired form; `ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)`, `D-IND` are not used, `LIMIT-FORCE(1)` is not used, rotation arguments are not used, the plain reflection `D_s = D_{m-s}` is not used; the `CLAIM-S`/`K-EDGE-STRAT` citation is conservative `UNAUDITED` with a stale "pending R-O3CL-1..2"); item 5 **PASS** (every failed approach is recorded and none is used); item 6 **PASS** (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean change and no `axiom`/`sorry`/`admit`); item 7 **PASS with caveats** R-O3SL-3..4 (counts pinned and fatal on failure, exact equality everywhere, non-vacuous: every pin reproduced independently; `14` further mutations, `10` caught, `4` explained survivors -- one is only exercised under `--mutate` where it is caught, two mutate deliberately wrong values that stay wrong, and extending the `E` range by one leaves the pinned counts unchanged; caveats: membership parsing silently ignores `--deeep`, and the `E`-range endpoint is unpinned); item 8 **PASS with repair** R-O3SL-1 (the paragraph is labelled UNAUDITED, upgrades no label, `E16` and `O3` stay OPEN, and every count matches; the `TAIL-K` sentence mirrors the note and is corrected by R-O3SL-1; the timings are load-dependent -- measured `8.1` s and `59.7` s -- and the peak is measured `13.1` MB)>>

## 1. Method

- Read the scope lock, the O3 and E16 gap-map entries with every
  `AUDIT-STATUS`, the packet note, verifier and gap-map paragraph, and the
  `c = 2` chain at its repaired scope (`claim`, `kedge2`, `kedge`, `band`,
  `kg`, `ed`, `period`, `sym`, `zglocus`, `short` and the earlier notes with
  their reviews).
- Re-derived every statement of the packet from the definitions:
  `SLIP-SHAPE`, `SLIP-NORM`, `TAIL-K`, `UNION-EQUIV`, the primitive-content
  equivalence and the `rho = 0` exception.
- Wrote the independent verifier above and reproduced every finite pin.
- Reran the packet verifier in all modes and mutated temporary copies of it.

## 2. Item 1: the direct `K = G-k` slip argument

### 2.1 Exact statements

In the `c = 2` normal form at `L = G`: `m = G+d`, `d = q D0`, `q | d`,
`G = qT + rho`, `K = G-k`, `P = w[:G]`, `v = w[G:m]`, `z = rot_k(P)`,
`e_x = z_x - P_x`, `b = (v z) - w = Delta ++ e`, `Delta_a = p_{a+rho} - p_a`,
`D_s = n_11(S,s) - n_11(T,s)`, `E_s = D_{s+q} - D_s` for
`1 <= s <= G-q-1`, `cut_g = # {c : p_c != p_{c+g}}`, `g_1 = gcd(q,k)`,
`g_2 = gcd(q,G-k)`, `g_12 = gcd(g_1,g_2)`, the stratum `locus(g_1)`, and
`Z_L = {p : E_s(p) = 0 for every s}`.

- **`SLIP-SHAPE`** (q >= 2, q | d, G >= 1, 1 <= k < G, p any binary
  q-periodic): `e_x = F_k(x)` on `[0,K)`, `e_x = F_K(x)` on `[K,G)`,
  `b = Delta ++ e`. The proof is exact: `z_x = P_{(x+k) mod G}`, so for
  `x < K` the index is `x+k` and for `x >= K` it is `x+k-G = x-K` (the
  congruence is the exact equality `x+k-G-(x-K) = 0`), and `b = Delta ++ e`
  is `E-FIX`. Reproduced at every `x < G`, every `p`, four pins (`1712`).
- **`SLIP-NORM`** (same hypotheses): if `q | k` then `F_k = 0`, so the start
  half vanishes, and the tail is `k` positions of the `q`-periodic `F_K^2`,
  i.e. `(k/q)` periods, whose period sum is `cut_K`; if `q | K` the dual.
  Reproduced in both orientations (`384`).
- **`TAIL-K`**: see R-O3SL-1 below.
- **`UNION-EQUIV`** (`L = G`): (a) `g_12 | g_1` and `g_12 | g_2` give
  `locus(g_12) <= locus(g_1) u locus(g_2)`. (b) For `p in Z_L`:
  `Z-UNION` gives `minperiod(p) | g_1` or `| g_2`; in the first case
  `Claim S` at `k` gives `b = 0`; in the second, `REFL` (audited, bijection
  `p'_j = p_{rho-1-j mod q}`, `minperiod` preserved) gives
  `D_s(G,k,p) = D_s(G,G-k,p')` for every `s`, and at the reflected instance
  `g_1' = gcd(q,G-k) = g_2`, so `Claim S` there gives `b' = 0`, hence the
  full `D`-system of `p` vanishes and `D-ZERO` gives `b = 0`. Both cases end
  in `locus(g_12)` by `D-ZERO`. The chain of implications is correct, with
  `Claim S` the only unaudited input (and it is cited as such).
- **Primitive content**: for `q ∤ k` (equivalently `q ∤ K` when `rho != 0`)
  both `g_1, g_2 < q`, so a primitive `p` is in neither locus, and `Z-UNION`
  restricted to primitive `p` is exactly `E-FORCE`; conversely `Z-G-LOCUS`
  restricted to primitive `p` is `E-FORCE` because `g_12 < q`. The `rho = 0`
  exception is exact: at `rho = 0`, `q | k` gives `g_12 = q` and
  `Z_L` is everything (`Z-RHO0`), so the statement is false as stated,
  exactly as the note says.

### 2.2 Does it handle the central band?

Yes as a reduction, no as a proof, and the note says so. None of the
statements is restricted to a sub-case of `min(k,G-k) >= q`: the slip
identities hold for every `k`, `SLIP-NORM` applies whenever `q | k` or
`q | K`, and `UNION-EQUIV` is at `L = G`. But the `K` slip proves no cut:
for primitive `p` the edge identity has no instance, and `TAIL-K` needs the
stratum. The note's own verdict ("the central-band `K` slip gives no
constraint" for `E-FORCE`; `Z-UNION` / `Z-G-LOCUS` OPEN) is accurate. The
`K = G-k` half of the window is not a separate proof of `Z-G-LOCUS`.

### 2.3 R-O3SL-1: `TAIL-K` is a stratum lemma

`TAIL-K` is stated "for every `p`". The proof starts from the block split
`D_s = Lin_SS + Lin_TT + Q_SS + Q_TT + Q_ST + Q_TS` "by the support of `b`
(start block `[0,d)`, tail block `[m-k,m)`)", which is the stratum support
of `b` (Lemma E-FIX plus the slip structure: `e` is supported on `[K,G)`
only when `p` is `k`-invariant). Off the stratum `e` is nonzero on
`[d+K, m)`'s complement inside `[d, m)`, the split misses those terms, and
the identity is false:

```
(q,d,G,k,p) = (2,2,4,3,(0,1)):   D_K = 1,   Lin_TT(K)+Q_TT(K) = 0
(q,d,G,k,p) = (2,2,12,3,(0,1)):  D_K = 9,   Lin_TT(K)+Q_TT(K) = 2   (O3 regime)
```

The first is the smallest failing instance in the scan `D0 = 1`,
`G` ascending, `q`, `k`, `p` lexicographic. On the stratum the lemma holds
at every checked word: the four pins (`10` words) and the wider family
`q <= 5`, `D0 <= 2`, `G in [5qD0+2, 6qD0+3]`, every `k in [q,G)`, every
stratum word (`11978`). Every use in the note is on the stratum
(`Lin_TT + Q_TT = 0` by `TAIL-VANISH`), so the narrowing loses nothing. The
statement and the surrounding sentences are narrowed in the note with a
dated repair note.

## 3. Item 2: the exact obstruction

The note claims no counterexample. It identifies the obstruction as the
open statement `E-FORCE` (no primitive `E`-zero word at `rho != 0`) and
records that the edge identity is a stratum identity. The exact values at
the smallest failing instance of the edge identity off the stratum,
`(q,d,G,k,p) = (2,2,12,3,(0,1))`, are `D_K = 9`, `D_{K+q} = 11`,
`E_K = 2` and `cut_rho = 0`, and the word is not `E`-zero: all four values
are recomputed definitionally here, and the word is not a `Z-UNION`
counterexample because it is not in `Z_L`. The `rho = 0` exception
(`E-FORCE` false as stated when `q | k`, replaced by `Z-RHO0`) is also
checked: at `rho = 0` and `q | k`, `Z_L` is the whole cube, which contains
primitive words.

## 4. Item 3: the exact computations

The packet verifier reruns unchanged: default `OK` in `8.1` s, `--deep` `OK`
in `59.7` s, `--mutate` `OK` (`8/8`), peak RSS `13.1` MB. Every published
pin is reproduced by the independent verifier:

| pin | packet | independent |
|---|---|---|
| engine `A` | `1848` | `1848` (`ENG`, definitional `11`-pair count) |
| `SLIP-SHAPE` `B` | `1712` | `1712` (`A`) |
| `SLIP-NORM` `C` | `384` | `384` (`B`) |
| cut identities `D` | `120` | `120` (`D`, doubled arithmetic) |
| `E` per `q` | `90,150,174,186,330,258` | identical, `2394` at `q <= 10` (`--deep`) |
| witness `F` | `1` | `1` |
| `(KS)` `G` | `7614` | `7614` |

The cut identities are re-derived as exact form identities at every `p`
(`2E_K = 3 cut_k - 2 cut_K` at `(4,1,25,6)`, `2E_K = 3 cut_k - 3 cut_K` at
`(5,1,31,7)`, `2E_K = 2 cut_k - 2 cut_K` at `(6,1,37,8)`, `E_K = 0` at
`(3,1,19,5)`). The `E`-zero total `2394` at `q <= 10` also matches the
gap-map paragraph.

## 5. Item 4: imports

Every imported statement is used at its audited scope in repaired form:
`TWO-ARC-CLASS` (R-TWOARC), `C2-FORM`/`C2-DEFECT` (R-O3C2), the `E`-system
(R-O3RC2-1), Lemma `E-FIX`, Theorem `D-ZERO` as the **full** `D`-system
(R-O3SY-1), Theorem `LOCUS-ZERO` (s0, audited), `K-EDGE` and
`CLAIM-S-QK` (R-O3KE), `CLAIM-S-BAND` (R-O3BD-1), `REFL` as a bijection only
(R-O3SH-2), `Z-RHO0`/`Q2-COMPLETE` (R-O3ZG), and
`START-VANISH`/`TAIL-VANISH`/`CROSS` (R-O3KE, with `START-VANISH` at its
repaired `q | d` scope).

No claim removed by an earlier audit is reintroduced: `LIMIT-FORCE(1)` is
not used (it is listed as false in the failed approaches), rotation
arguments are not used (listed as refuted at `q = 6`), the plain reflection
`D_s = D_{m-s}` is not used (`REFL` is the audited bijection, and the plain
reflection is listed as a recorded failed approach), the restricted
`D`-system `s = 1..G-1` is not used (`D-ZERO` is the full one), and
`ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)`, `D-IND` are not used.

R-O3SL-2: the header says `CLAIM-S` and `K-EDGE-STRAT` are "cited only as
**UNAUDITED** (pending R-O3CL-1..2)". The conservative citation is correct,
but the parenthetical is stale: the claim packet has since been audited
(R-O3CL-1..2 are merged). Repaired with a dated note; nothing else changes.

## 6. Item 5: failed approaches

The note's failed-approach list (plain reflection, uniform edge-cut formula
with instance-independent coefficients, the ideal-membership route, the cone
argument, both cuts from `ID-CUT`, rotation arguments, `LIMIT-FORCE(1)`) is
the chain's repaired list, and none of them is used in a proof: Sec. 2-6 use
only the slip structure, the audited imports and `REFL`. Sec. 4.3 records
the non-uniformity of the edge-cut identities as a computed obstruction, not
as a proof. `PASS`.

## 7. Item 6: scope

`O3` stays **OPEN**, `E16` stays **OPEN** (its entry keeps `LABEL: OPEN`),
no leaf is upgraded, milestone 2 is not complete, exactly `eps = 1/20` is
the noise rate, the goal is unchanged and no general lower bound is claimed.
The packet changes only three files (the note, the verifier and the gap-map
paragraph), so there is no Lean file, no `axiom`, `sorry` or `admit` (grep
clean). `PASS`.

## 8. Item 7: the verifier

**Structure.** Standard library only; exact integers; no randomness; no
floating point in any decision. Every count is pinned in `PINS` and compared
with `==`; there is no substring parsing (no text parsing at all). `check`
raises `CheckError`, no block catches it and `main` propagates it, so every
block failure is fatal. The checks are non-vacuous: every pin is reproduced
by the independent verifier, and the witness has `D_K != 0`.

**Mutations.** The packet's own `--mutate` catches `8/8`. Fourteen further
mutations were applied to temporary copies (never the committed file):

| mutation | level | outcome |
|---|---|---|
| slip split at `K+1` in the shape check | statement | caught under `--mutate` |
| tail multiplicity `K/q` for `k/q` | statement | caught |
| start multiplicity `k/q` for `K/q` | statement | caught |
| cut coefficient `a+1` | statement | caught |
| `E` range extended by one | range | **survivor** |
| primitive filter weakened to `minperiod == 1` | statement | caught |
| witness `cut_rho` set to `1` | statement | caught |
| witness `D_K` set to `8` | statement | caught |
| `(KS)` window shortened by one | range | caught |
| `(KS)` conclusion `D_K = 1` | statement | caught |
| engine sign flipped (`S`/`T` swapped) | statement | caught |
| `E`-zero `==` weakened to `>=` | statement | caught |
| `b[:d]` compared with `e[:d]` | statement | caught |
| `shape_reflect` uses `F_k` instead of `F_K` | statement | **survivor** (the wrong variant still fails, as the `M` block expects) |

The two `--mutate`-only mutations (`shape_split`, `cut_coeff`) are not
executed in the default run; under `--mutate` the first is caught and the
second mutates a deliberately wrong value `a+1` into another wrong value
`a+2`, which no success count can distinguish. The `E`-range survivor is
explained: the extra form `s = G-q` is implied by the rest in the scanned
family, so the endpoint is not pinned by the counts.

R-O3SL-3: argument parsing is `"--deep" in sys.argv` (membership), so a typo
`--deeep` silently runs the default range instead of failing.
R-O3SL-4: the `E`-range endpoint is not pinned (the survivor above).

## 9. Item 8: the gap-map update

The paragraph added by the packet states the note's claims, is labelled
`UNAUDITED`, and upgrades no label: `E16` stays `OPEN`, `O3` stays `OPEN`,
milestone 2 is not claimed complete and `eps = 1/20` is preserved. Every
count in it is reproduced (`2394` `E`-zero words with the per-`q` row, the
`7614` window-zero cases, the four cut identities, the off-stratum witness).
One sentence mirrors the note's `TAIL-K` overstatement ("for every `p`"),
which R-O3SL-1 corrects. The timings are load-dependent (measured `8.1` s
default and `59.7` s `--deep` instead of "about `10` s" and "about `2`
min") and the peak is measured `13.1` MB ("a few tens of MB"). The
`AUDIT-STATUS` below the paragraph records this.

## 10. Repairs

- **R-O3SL-1** (note Sec. 4.1, verdict row 3, Result bullet (1c); gap-map
  paragraph). `TAIL-K` is stated for every `p`, but the block split it uses
  is the stratum support of `b`. Off the stratum it is false: `(2,2,4,3,(0,1))`
  gives `D_K = 1` versus `Lin_TT+Q_TT = 0`, and `(2,2,12,3,(0,1))` gives
  `9` versus `2`. Narrowed to `p in locus(g_1)`; every use in the note is
  there, and the lemma is verified on the stratum at `10` pin words and
  `11978` wider-family words.
- **R-O3SL-2** (header). The `CLAIM-S`/`K-EDGE-STRAT` citation keeps its
  conservative `UNAUDITED` label but no longer says "pending R-O3CL-1..2":
  the claim packet has been audited (R-O3CL-1..2).
- **R-O3SL-3** (verifier). Recorded: membership parsing silently ignores an
  unknown flag such as `--deeep`.
- **R-O3SL-4** (verifier). Recorded: the `E`-range endpoint is not pinned;
  extending the range by one is not detected because the extra form is
  implied in the scanned family.

None of the repairs weakens a theorem or a finite count: R-O3SL-1 narrows an
overstated hypothesis (all uses satisfy it), R-O3SL-2 updates a stale
parenthetical, R-O3SL-3..4 are verifier caveats.

## 11. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'`
on the near-full band `R1`, gap-map entry E16): independently audit the
`K = G-k` slip argument for the central band -- exact statement, proof line
by line, side conditions, whether it really handles the central band -- the
exact obstruction if claimed, every exact computation, the imports, the
failed approaches, the scope, the verifier and the O3 gap-map update.

**Result.** PASS with repairs R-O3SL-1..2 and caveats R-O3SL-3..4.
`SLIP-SHAPE`, `SLIP-NORM` and `UNION-EQUIV` are re-derived and correct;
`TAIL-K` is a stratum lemma and is narrowed (R-O3SL-1), with exact
counterexamples off the stratum. The central band is reduced (modulo the
unaudited `Claim S`) to `Z-UNION`, not proved; the primitive content is
exactly `E-FORCE`, which stays open. Every pin of the packet verifier is
reproduced on independent code, and the packet verifier reruns in all three
modes. `O3` and `E16` stay OPEN.

**Epistemic class.** Analytical audit with an independent exact computation
and two text repairs. No new theorem.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the audited
imports of the `c = 2` chain at their audited scope; binary alphabet; exact
arithmetic; `L = G`, `q | d` in the slip sections.

**Evidence.** This file's re-derivations, the independent verifier
[verify_506_x10_o3_slip_audit.py](verify_506_x10_o3_slip_audit.py) (`OK`
default `6.9` s, `--mutate` `10/10`, `--deep` `64.7` s, `12.9` MB peak), the
packet verifier rerun in all three modes, and the `14` packet mutations.

**Failed approaches.** None new. The packet's recorded obstructions stay in
force and none is retried; the cone, cut, rotation, ideal-membership and
plain-reflection routes remain obstructed.

**Recommended next packet.** (i) `E-FORCE` for `rho != 0` at the primitive
level, or the first counterexample (none at `q <= 12`): an argument on the
primitive `E`-zero word that does not go through `locus(g_1)`. (ii) The
reverse inclusion of `Z-UNION` for non-primitive `p`, and `Z-UNION` for
`L < G`. (iii) `ROT-CLS-(1)` for `h >= 2d`. (iv) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3slipaudit-20261222`, based on
`origin/research/506-s50-o3slip-20261222` (`d086f905`) with
`origin/optimal-noisy` (`61538758`) merged in; the review, the audit
verifier, the note repairs and the gap-map update are committed there
(signed commit, `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3SL-1 and R-O3SL-2**
