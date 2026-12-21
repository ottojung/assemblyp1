# Independent audit of `x10-o3-ed-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-21, PASS with repairs R-O3ED-1 to
R-O3ED-4 and verifier caveats R-O3ED-5..6.** The audited packet is
[x10-o3-ed-506.md](x10-o3-ed-506.md) (branch
`origin/research/506-s50-o3ed-20261221`, tip `4597096a`, packet commit
`35b25818`) with its verifier [verify_506_x10_o3_ed.py](verify_506_x10_o3_ed.py)
and the O3/E16 gap-map update. This review was written on
`research/506-s50-o3edaudit-20261221`, based on the packet branch with
`origin/optimal-noisy` (`9a3f8423`) merged in. Issue #506, milestone 2,
exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The chain this packet builds on was previously audited:
[x10-o3-sym-506.md](x10-o3-sym-506.md) (R-O3SY-1..2),
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4),
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) (R-O3FS-1..6),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md) (R-O3IC-1..3),
[x10-o3-short-506.md](x10-o3-short-506.md) (R-O3SH-1..3),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) (R-O3SB-1..6) and the earlier
O3 notes with their reviews (base chain, `rotcls` chain, `eid`, `ring`,
`span`, `mind`, `dindfix`, `force`, `limit`, `limitz`, `revz`, `s0`,
`zglocus`). **All repairs stay in force.**

The independent verifier is
[verify_506_x10_o3_ed_audit.py](verify_506_x10_o3_ed_audit.py), written
**from scratch for this audit with no code shared with the packet
verifier**. It rebuilds the word model from the definitions
(`S = w+v+z`, `T = w+w`, `b = (v z)-w`), computes the cyclic `11`-pair count
as `popcount(x & rot(x,s))` (not the packet's XOR form), and decides every
span statement by exact fraction-free integer elimination over the **full**
cube (no basis-point reduction is assumed). Standard library only, exact
integers, no randomness, no floating point. Measured on `billy-dev`:
default `OK` in about `54` s, `--deep --long` `OK` in about `7` m `23` s,
`--mutate` `OK` (12 mutations: `9` caught, `3` survivors) in about `15` s,
peak RSS about `19` MB, far below `1.5` GB and the `20`-minute budget.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `E => D` at `L = G`: exact statement, range, side conditions; proved / partial / refuted; proof line by line | **PASS with repairs** R-O3ED-1..3: **OPEN, not proved and not refuted**; the partial lemmas are correct; my extended exact search finds no counterexample at `q <= 10` for every `G` in `(5d, 6d+2)` (and `q <= 12` in the packet family) |
| 2 | The cone argument and why it is exactly insufficient | **PASS with repairs** R-O3ED-1, R-O3ED-3 (the displayed cone bound is true and is re-proved through the signed shift; the middle-coefficient example is corrected) |
| 3 | Both cuts cannot come from `ID-CUT` (lag intervals disjoint) | **PASS** (exact, including the residue class) |
| 4 | Every exact computation: rerun default/`--deep`/`--mutate`; recompute a meaningful part | **PASS** (default `OK` `19` s, `--deep` `OK` `4` m `36` s, `--mutate` `OK` `7/7`; every per-`q` count, `16,105,264` cases, `26,188` `E`-zero, `0` bad, and both spans reproduced independently) |
| 5 | Imports at audited scope in repaired form; no removed claim reintroduced | **PASS with repair** R-O3ED-4 (`M-IND` status wording; every other import is at its audited scope) |
| 6 | Failed approaches recorded, not used | **PASS** |
| 7 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom/`sorry`/`admit` | **PASS** |
| 8 | The verifier: counts pinned, failures fatal, exact parsing, non-vacuous; at least 10 further mutations | **PASS with caveats** R-O3ED-5..6 (`12` further mutations: `9` caught, `3` survivors; the span elimination is not exact in general although its pinned values are correct; the cone mutation is a tautology) |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O3ED-7 (the "full `L = G` scan" is the O3-s0 family with `G` the least value `>= 6d+2`; timings are load-dependent) |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3ED-1..3 (`E => D` at `L = G` stays **OPEN**: not proved and not refuted; `PERIOD-WINDOW`, `CUT-LAG` (from the audited `ID-CUT` and `L-IND`), `ONE-CUT` at `d = q` and `TWO-CUT-OBSTRUCTION` are re-derived line by line and correct; the `ONE-CUT` arithmetical remark is narrowed by R-O3ED-2, the `PSD`-derived display is re-proved by R-O3ED-1, and the cone example is corrected by R-O3ED-3; my exact search over the **whole** O3 range `G > 5d` finds no counterexample for `q <= 10` (`674,584` instances at `G in (5d,6d+2)`, `q <= 8`, plus `4,450,072` at `q <= 10` with `--long`, `0` bad; the packet family covers `G >= 6d+2` at `q <= 12`); item 2 **PASS with repairs** R-O3ED-1, R-O3ED-3 (the ordinary autocorrelation is not `D_u - D_{u+m}`: `D_tilde_3 = -11` vs `D_3 - D_19 = -10` at `(2,2,14,1,1)`; the correct signed-shift identity `c_u = D_u - D_{u+m} = D_u - D_{m-u} = <b, P_u b>` with `P_u` a signed permutation gives `|c_u| <= sum b^2` by Cauchy-Schwarz, so the displayed consequence survives; the middle coefficient of `P = 10-t-t^{-1}` is `+10`, and the gap polynomial `-x^5 P` has middle coefficient `-10` while being `>= 8` at every root); item 3 **PASS** (no `s` lies in both `[k, G-k-q]` and `[G-k, k-q]`, with or without the class `s = rho (mod q)`); item 4 **PASS** (packet verifier rerun unchanged: default `OK` `19` s, `--deep` `OK` `4` m `36` s, `--mutate` `OK` `7/7` in `5.5` s, peak `15.8` MB; the independent engine reproduces every per-`q` count `40,160,396,628,1252,1400,2488,2944,4344,3856,8680`, the totals `1,011,504`/`16,105,264`, the `E`-zero totals `9,308`/`26,188`, `2476`/`3876` at `q <= 6`/`7`, and `0` bad; `CUT-LAG` `1162` checks/`148,440` evaluations/`0` failures; the exact integer spans are rank `11` with cuts `{5}` and rank `13` with cuts `{6}`, `E`-zero = `D`-zero = `{0,1023}` and `{0,4095}`); item 5 **PASS with repair** R-O3ED-4 (every import is at its audited scope -- `D-ZERO` with the full `D`-system (R-O3SY-1), `LOCUS-ZERO`, `REFL` bijection only (R-O3SH-2), `ID-CUT` (now proved, R-O3PR-2), `L-IND` (R-O3L), `SYM-RED` conditional and unused as a premise -- and no removed claim is reintroduced: rotation at `q = 6`, plain reversal, form permutations, `LIMIT-FORCE(1)`, `G-DIFF-POS`, the fixed-instance span and the set equality are recorded or unused; `M-IND` is recorded OPEN in x10-o3-mind-506.md but proved in x10-o3-dindfix-506.md, R-O3DF-1); item 6 **PASS** (the five recorded failed approaches are not used or retried); item 7 **PASS** (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean/axiom/`sorry`/`admit`, `c = 3` not started); item 8 **PASS with caveats** R-O3ED-5..6 (pins compared with `==`, every block failure fatal, exact parsing, non-vacuous on the identities; but `span_and_zero`'s elimination can overwrite a pivot in general -- instrumented: `0` overwrites and exact rank/cuts at both pinned instances -- and the cone mutation is the tautology `1 != -1`; my `12` further mutations: `9` caught, `3` survivors, all pinned-count weakenings at the `E`-system and the `D`-zero count); item 9 **PASS with repair** R-O3ED-7 (the paragraph states the reproduced figures, is `UNAUDITED` and upgrades no label; "full `L = G` scan" means the O3-s0 family with `G` the least `>= 6d+2`, not every `G > 5d`, the timings `34` s/`8` min are load-dependent (measured `19` s/`4` m `36` s), and `7/7` includes one tautology); `O3` stays **OPEN**>>

## 1. Method

- Read the scope lock, the O3/E16 entries of the gap map, the packet note
  and verifier, and the `c = 2` chain at its repaired scope: `sym`,
  `period`, `forceshort`, `idcut`, `short`, `s0bound`, `s0`, `zglocus`,
  `limit`, `mind`, `dindfix` and their reviews (every repair stays in
  force).
- Re-derived every statement of the packet from the definitions:
  `PERIOD-WINDOW`, `CUT-LAG`, `ONE-CUT`, `TWO-CUT-OBSTRUCTION`,
  `PSD-BOUND`, `CONE-INSUFFICIENT`, the two span computations and the scan.
- Wrote the independent verifier above and reproduced every finite count:
  the full `q <= 12` `L = G` family, `CUT-LAG`, both exact spans and zero
  sets, the autocorrelation identities, the `ONE-CUT` arithmetic, and an
  extended counterexample hunt over `G in (5d, 6d+2)`.
- Reran the packet verifier in all three modes and mutated copies of it.

## 2. Item 1: the `E => D` statement

### 2.1 Exact statement, range, side conditions

At `L = G` the `c = 2` normal form has `m = G+d`, `h = m-L = d`,
`G = q T + rho`, `d = q D0`, `q | d`, and `Z_G` is the zero set of the
`E`-system `E_s = D_{s+q} - D_s`, `1 <= s <= G-q-1`, over binary
`q`-periodic `p`. `D` is the defect of the `2m`-circle words `S = w+v+z`,
`T = w+w`. By Theorem D-ZERO (full `D`-system, R-O3SY-1),
`Z_D = locus(g_12) = {b = 0}` with `g_12 = gcd(q,k,G-k)`, and
`locus(g_12) <= Z_G` by `LOCUS-ZERO`. Hence

```
Z_G = locus(g_12)  iff  Z_G <= Z_D  iff  Z_G <= {b = 0},
```

which is the `E => D` statement and, equivalently, `Z-G-LOCUS` at
`L = G`. The evidence in the packet is for non-orbit `k`
(`q ∤ k`, `q ∤ (G-k)`), the chain's standing restriction; the statement
itself is not restricted in Sec. 1, so the orbit case is simply not covered
by the packet's evidence (my extended hunt below includes it).

### 2.2 Verdict: OPEN, not proved, not refuted

The verdict is correct. Nothing in the packet proves `E => D`, and nothing
refutes it. What is proved is partial:

- **`PERIOD-WINDOW` (PROVED, correct).** Chaining `D_{s+q} = D_s` for
  `1 <= s <= G-q-1` gives `D_{a+jq} = D_a` for `a in [1,q-1]` and
  `D_{jq} = D_q`; every step stays in `[1,G-1]`, and `D_0` is deliberately
  not connected to `D_q`. Re-derived exactly, and checked on every `E`-zero
  instance of Block I (`16,768` residue checks).
- **`CUT-LAG` (PROVED from audited imports, correct).** `L-IND` gives
  `E_s = L_s` exactly for `G >= s+q+k` (the side condition `s+q <= G-k`),
  and `ID-CUT` gives `L_s = -cut_k` for `s >= k`, `s = rho (mod q)`. The
  import `L-IND` is audited; its `M-IND` step is proved (R-O3ED-4).
- **`ONE-CUT` (correct, arithmetic remark overclaimed).** `cut_k = 0`
  forces `minperiod(p) | gcd(q,k) = g_1`; if `g_1 | g_2` then
  `minperiod | g_12` and `p in locus(g_12) = {b=0}`. The sufficient
  condition sentence is R-O3ED-2: `2k <= G-2q+1` needs `G >= 6q-1`, which
  `G > 5d` does not give (`(10,10,51,19)`: `2k = 38 > 32`), while it does
  hold in the family `G >= 6d+2` (`2,024` checked cases).
- **`TWO-CUT-OBSTRUCTION` (PROVED, correct).** See Item 3.

My own search: for `q <= 10`, `D0 <= 2`, every `rho != 0`, every `G` with
`5d < G < 6d+2` and every `k`, no `E`-zero word has `D_m != 0`
(`674,584` instances at `q <= 8`; `4,450,072` at `q <= 10` with `--long`).
Together with the packet scan (`q <= 12`, `G >= 6d+2`) this covers the
whole O3 band `G > 5d` for every `q <= 10` (the packet family has one `G`
per `(q,d,rho)` above that threshold, so the coverage at `q = 11,12` is
partial). No counterexample was found.

## 3. Item 2: the cone argument

The autocorrelation inequality `|D_tilde_u| <= D_tilde_0` is correct
(Cauchy-Schwarz on `(b_j)_{j>=u}` and `(b_{j-u})_{j>=u}`), and it is
reproduced at `82,240` instance-lag checks.

The derived display is **not** what the note's identity gives. With
`D_tilde` the ordinary autocorrelation, the correct identity is

```
D_tilde_u - D_tilde_{m-u} = D_u - D_{u+m} = D_u - D_{m-u},
```

not `D_tilde_u = D_u - D_{m-u}`. It fails already at
`(q,d,G,k,p,u) = (2,2,14,1,1,3)`: `D_tilde_3 = -11` but `D_3 - D_19 = -10`
(`59,600` of `84,512` checked instance-lag pairs fail the note's identity).
The quantity that is actually controlled is `c_u := D_u - D_{u+m}`, which
is an inner product of `b` with a signed permutation `P_u`
(`(P_u b)_l = b_{l+u}` if `l+u < m`, `-b_{l+u-m}` otherwise). `P_u` is
orthogonal, so `|c_u| <= c_0 = sum b^2` by Cauchy-Schwarz. This is checked
exactly (`84,512` signed-shift and `84,512` `c`-bound checks), and the
displayed consequence `|D_{G+t} - D_{d-t}| = |c_{G+t}| <= sum b^2` is true
and now proved. The cone remains insufficient for the same reason: the
bound does not force `D_m = -sum b^2` to vanish.

The corrected obstruction is R-O3ED-3. `P(t) = 10 - t - t^{-1}` at
`m = 5` does satisfy `P(omega) >= 8` at every root of `omega^5 = -1`
(because `P - 8 = (1-t)(1-t^{-1}) = |1-t|^2 >= 0`) and `P_1 = -1`, but its
middle coefficient is `P_0 = +10`, not negative. The gap polynomial
`D(x) = -x^5 P(x)` has `D(omega) = P(omega) >= 8` at every root (as
`omega^5 = -1`) and middle coefficient `D_5 = -P_0 = -10 < 0`, and is
nonzero: that is the exact obstruction.

## 4. Item 3: the two lag intervals

For `cut_k` the admissible lags are `s >= k`, `s+q <= G-k`, i.e.
`s in [k, G-k-q]`; for `cut_{G-k}` they are `s >= G-k`, `s+q <= k`, i.e.
`s in [G-k, k-q]`. The intervals are disjoint because `G-k > G-k-q`
(the second lower bound exceeds the first upper bound; adding the class
condition `s = rho (mod q)` only shrinks both sets). Checked exactly on
`891` interval pairs with no intersection. The proof's second sentence is
compressed but the first argument is exact.

## 5. Item 4: the exact computations

The packet verifier was rerun unchanged on this branch:

| mode | result | measured time | measured peak |
|---|---|---|---|
| default | `OK` | `19.0` s | `15.8` MB |
| `--deep` | `OK` | `4` m `36` s | (same order) |
| `--mutate` | `OK`, `7/7` | `5.5` s | -- |

(The note's `34` s and `5.5-7.5` min are load-dependent; the counts agree.)

The independent engine recomputes:

- the whole `L = G` family: per-`q` `E`-zero counts
  `40,160,396,628,1252,1400,2488,2944` (default) and
  `4344,3856,8680` more with `--deep`; total `16,105,264`, `E`-zero
  `26,188`, `0` with `D_m != 0`; the audited subfamily counts `2476`
  (`q <= 6`) and `3876` (`q <= 7`) with `44,848`/`134,448` cases;
- `CUT-LAG`: `1162` instance-`k` checks and `148,440` form evaluations,
  `0` failures;
- the exact spans over the full cube, by fraction-free integer
  elimination: at `(10,2,10,62,57)` rank `11`, cut forms `{5}`, target `57`
  not in the span, `cut_5` in the span, `E`-zero = `D`-zero = `{0,1023}`;
  at `(12,1,12,85,6)` rank `13`, cut forms `{6}`,
  `E`-zero = `D`-zero = `{0,4095}`;
- the guardian inequality `|D_tilde_u| <= D_tilde_0` and the corrected
  signed-shift identity (Item 2).

## 6. Item 5: imports

Every import actually used is at its audited scope in repaired form:

- `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, Lemma `E-FIX`: audited chain
  inputs of the normal form.
- Theorem `D-ZERO`: used only through the full `D`-system (`Z_D = locus`),
  as repaired by R-O3SY-1.
- Theorem `LOCUS-ZERO`: used as `locus(g_12) <= Z_G`; its hypothesis
  (`minperiod | g_12`) is exactly the conclusion of `ONE-CUT`.
- Theorem `REFL`: used as the bijection between `k` and `G-k` only
  (R-O3SH-2); the set equality `Z(k) = Z(G-k)` is not claimed.
- Theorem `ID-CUT`: now proved (R-O3PR-2) and used at `s >= k`,
  `s = rho (mod q)`.
- Corollary `L-IND`: used for `E_s = L_s` under `G >= s+q+k` (R-O3L).
- Corollary `SYM-RED`: named as a target, conditional, and not used as a
  premise.

No claim removed by an earlier audit is reintroduced. Recorded and not
used: rotation arguments (refuted at `q = 6`, R-O3SY-1 family), plain
reversal and form permutations (refuted), the ideal-membership route
(`IDEAL-EQUIV`, R-O3ZG), `LIMIT-FORCE(1)` (false, R-O3RZ-1),
`G-DIFF-POS`, the fixed-instance span (R-O3S-5, used here only as an
obstruction, not as a certificate) and the unrestricted periodicity
(R-O3FS-5; `PERIOD-WINDOW` is a statement about `D`, not about `L_s`).
The `M-IND` status is R-O3ED-4.

## 7. Item 6: failed approaches

The five recorded approaches (pure cone, both cuts from `ID-CUT`, rotation,
ideal membership, plain reversal/form permutations) are exactly the
recorded obstructions of the chain, each in repaired form, and none is used
in a proof. Sections 3-5 use none of them. No new failed approach is
introduced.

## 8. Item 7: scope

`O3` and `E16` stay **OPEN**; no leaf is upgraded; milestone 2 is not
claimed complete; exactly `eps = 1/20` appears; there is no Lean file and
no `axiom`, `sorry` or `admit`; `c = 3` is not started. The goal is not
changed and no general lower bound is claimed.

## 9. Item 8: the verifier

**Structure.** Standard library only; exact integers and `Fraction`; no
randomness; no floating point in any decision. Arguments are parsed by
`argparse` flags. Every published count is in `PINS` and compared with
`==` on integers or tuples; there is no substring test. `check` raises
`AssertionError` and no block catches it, so every block failure is fatal
(`main` returns nonzero only by not reaching the final print). The checks
are non-vacuous: the independent engine reproduces every pin.

**Span elimination (R-O3ED-5).** `span_and_zero`'s `reduce_vec` eliminates
existing pivots in increasing order into a dictionary keyed by pivot, but
the stored vectors are not reduced at later pivots, so a reduction can
reintroduce an earlier pivot and overwrite an existing basis entry; it is
not exact Gaussian elimination in general. At both pinned instances the
instrumented run makes `11`/`13` inserts with `0` overwrites, and my exact
fraction-free elimination reproduces rank `11`/`13` and cuts `{5}`/`{6}`,
so the pinned values are correct. The routine should be replaced by exact
elimination (my verifier does not share it).

**Mutations (R-O3ED-6).** The packet's `--mutate` reports `7/7`, but
mutation 7 is `check(1 != -1)`, an arithmetic tautology that exercises no
packet code; the other six are real. My mutation harness runs `12` further
mutations of temporary copies of the packet verifier (never the committed
file): `9` caught, `3` survivors:

| mutation | level | outcome |
|---|---|---|
| `W` sign (`S`/`T` swapped) | statement | caught |
| `E` condition `prev[s-q]` -> `prev[s-q+1]` | statement | **survivor** |
| `E` range extended by one (`top = G+1` in default) | range | **survivor** |
| non-orbit filter weakened | range | caught |
| `cut` sign flipped | statement | caught |
| cut-shift mutation disabled | statement | caught |
| `C` `k` range shortened | range | caught |
| span `s` range shortened | statement | caught |
| `D`-zero count made unconditional | statement | **survivor** |
| cone polynomial sign | statement | caught |
| `A` engine `s` range shortened | range | caught |
| scan `p` range halved | range | caught |

The three survivors are pinned-count weakenings, not false checked
statements: the `E`-system zero set equals the locus in the family, so it
is insensitive to the exact `E` forms (my Block C checks the identity
itself), and `E`-zero = `D`-zero at both span instances, so the `D`-zero
counter is not pinned by its count alone.

## 10. Item 9: the gap-map update

The added O3 paragraph states the packet's claims, is labelled
`UNAUDITED`, and upgrades no label: `E16` stays `OPEN`, `O3` stays `OPEN`,
milestone 2 is not claimed complete and `eps = 1/20` is preserved. R-O3ED-7:
"the full `L = G` scan" is the O3-s0 family with `D0 <= 2`, every `rho`,
and `G` the least value `>= 6d+2` in the class (as the note says), not
every `G` in the O3 band `G > 5d`; the timings `34` s/`8` min are
load-dependent (measured `19` s/`4` m `36` s); and `7/7` includes the
tautology of R-O3ED-6. The `AUDIT-STATUS` is appended below the entry.

## 11. Repairs

- **R-O3ED-1 (Sec. 5.1).** The identity `D_tilde_u = D_u - D_{u+m}` is
  false for the ordinary autocorrelation (counterexample
  `(2,2,14,1,1,3)`). Replaced by
  `D_tilde_u - D_tilde_{m-u} = D_u - D_{m-u}` and by the signed-shift
  identity `c_u = D_u - D_{u+m} = <b, P_u b>` with `P_u` orthogonal, which
  proves `|c_u| <= sum b^2` by Cauchy-Schwarz. The displayed cone bound
  survives with a corrected proof.
- **R-O3ED-2 (Sec. 3.3).** "In the O3 regime `G > 5d >= 5q`, so this
  covers every `k <= 2q-1`" is narrowed: the sufficient condition
  `2k <= G-2q+1` needs `G >= 6q-1`; it holds in the O3-s0 family
  `G >= 6d+2`, but not in the bare regime (`(10,10,51,19)`). The existence
  of the lag at the minimal `G` is a computed, not a proved, fact.
- **R-O3ED-3 (Sec. 5.2).** The middle coefficient of `P = 10-t-t^{-1}` is
  `+10`; the obstruction polynomial is the gap polynomial `-x^5 P(x)`,
  with middle coefficient `-10` and value `>= 8` at every root.
- **R-O3ED-4 (Sec. 3.2, Assumptions).** `M-IND` is OPEN in
  x10-o3-mind-506.md but PROVED (from `D-IND`) in x10-o3-dindfix-506.md,
  R-O3DF-1; the sentence now records both, and the conservative conditional
  reading of `ONE-CUT` is kept.
- **R-O3ED-5 (verifier, `span_and_zero`).** Recorded: the elimination is not
  exact in general (pivot overwrite possible); its pinned outputs are
  correct at both instances. Not repaired in the packet file (the audit
  verifier uses exact elimination).
- **R-O3ED-6 (verifier, Block M).** Recorded: mutation 7 is the tautology
  `1 != -1`; `7/7` is `6` real mutations plus it.
- **R-O3ED-7 (gap-map paragraph).** Recorded in the appended
  `AUDIT-STATUS`: the scan family is the O3-s0 family with the least
  `G >= 6d+2`, the timings are load-dependent and `7/7` includes R-O3ED-6.

None of the repairs weakens a theorem or a finite count; R-O3ED-1 and
R-O3ED-3 replace an invalid proof/example by a valid one with the same
conclusion, and R-O3ED-2 narrows an arithmetical remark.

## 12. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'`
on the near-full band `R1`, gap-map entry E16), `c = 2`, `q ∤ m`: audit
`E => D` at `L = G` -- statement, range, side conditions, whether it is
proved, partial or refuted -- the cone argument, the disjoint lag
intervals, every exact computation, the imports, the failed approaches, the
scope, the verifier and the O3/E16 gap-map update.

**Result.** PASS with repairs R-O3ED-1..4 and caveats R-O3ED-5..6.
`E => D` at `L = G` stays **OPEN**: not proved and not refuted. Proved and
independently reproduced: `PERIOD-WINDOW`, `CUT-LAG` (from the audited
`ID-CUT` and `L-IND`), `ONE-CUT` at `d = q` (and at `d > q` from `L-IND`,
R-O3ED-4), `TWO-CUT-OBSTRUCTION`, the autocorrelation bound and the
corrected signed-shift identity, and the cone obstruction. Computed exact
and reproduced: the `L = G` scan at `q <= 12` (`16,105,264` cases,
`26,188` `E`-zero, `0` bad, `2476`/`3876` at `q <= 6`/`7`), the two spans
(rank `11`, cuts `{5}`; rank `13`, cuts `{6}`) with both zero sets the two
constant words, and an extended search over `G in (5d, 6d+2)` up to
`q = 10` with no counterexample. Three text repairs correct an invalid
autocorrelation identity, an overclaimed arithmetic remark and a
middle-coefficient sign; `O3` and `E16` stay OPEN.

**Epistemic class.** Analytical audit with an independent exact
computation and three text repairs. No new theorem.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the audited
imports of the `c = 2` chain at their audited scope; binary alphabet;
exact arithmetic; non-orbit `k` where the chain states it.

**Evidence.** This file's re-derivations, the independent verifier
[verify_506_x10_o3_ed_audit.py](verify_506_x10_o3_ed_audit.py) (default
`OK`, `--deep --long` `OK`, `--mutate` `9/12` caught plus `3` recorded
survivors; about `19` MB peak), the packet verifier rerun in all three
modes, and the `12` packet mutations.

**Failed approaches.** None new. The packet's recorded obstructions stay in
force and none is retried; the pure-cone route is now obstructed by the
corrected example, and the cut route by the span computations.

**Recommended next packet.** (i) The nonlinear ideal at the span-obstruction
instances: a degree-2 certificate for `cut_{g_12}` at
`(12,1,12,85,6)` or a proof that none exists. (ii) A direct argument at the
central band where no `ID-CUT` lag is accessible, using the `G-k` slip.
(iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3edaudit-20261221`, based on
`origin/research/506-s50-o3ed-20261221` (`4597096a`) with
`origin/optimal-noisy` (`9a3f8423`) merged in; the review, the audit
verifier, the note repairs and the gap-map update are committed there
(signed per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3ED-1 to R-O3ED-4 and caveats R-O3ED-5..6**
