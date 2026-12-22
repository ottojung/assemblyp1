# Independent audit of `x10-o3-kedge2-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-22, PASS with repairs R-O3KE2-1 and
R-O3KE2-2.** The audited packet is
[x10-o3-kedge2-506.md](x10-o3-kedge2-506.md) on
`origin/research/506-s50-o3kedge2-20261222` (tip `6f8dd7a0`), with its exact
verifier [verify_506_x10_o3_kedge2.py](verify_506_x10_o3_kedge2.py) and the
O3 gap-map update. This audit was written on
`research/506-s50-o3kedge2audit-20261222`, based on the packet branch with
`origin/optimal-noisy` (`9e228c1a`) merged in. The independent verifier is
[verify_506_x10_o3_kedge2_audit.py](verify_506_x10_o3_kedge2_audit.py),
written from scratch with **no code shared** with the packet verifier
(standard library only, exact integer arithmetic, no randomness, no
floating point in any decision).

The audit uses the imported results at their audited scopes:
`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, Theorem FULL `d-IND` (R-O3L-1..6),
Theorem K-EDGE (R-O3KE-1..5) and Corollary CLAIM-S-QK (with
CLAIM-S-BAND at `k = q`). `ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)`,
D-IND(G) as a proof input and the strong `D`-system equivalences are not
used. The scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is
unchanged: exactly `eps = 1/20`, `c = 2`, `5m < 6L`, unknown length
`h >= L >= 2`, branching allowed, the estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)`.

Documents consulted before starting, in their repaired forms: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O3
and E16 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all their
`AUDIT-STATUS` paragraphs; [x10-o3-kedge-506.md](x10-o3-kedge-506.md) with
[x10-o3-kedge-506-review.md](x10-o3-kedge-506-review.md) (R-O3KE-1..5);
[x10-o3-band-506.md](x10-o3-band-506.md) with
[x10-o3-band-506-review.md](x10-o3-band-506-review.md) (R-O3BD-1..5);
[x10-o3-kg-506.md](x10-o3-kg-506.md) with
[x10-o3-kg-506-review.md](x10-o3-kg-506-review.md) (R-O3KG-1..8);
[x10-o3-ed-506.md](x10-o3-ed-506.md) with
[x10-o3-ed-506-review.md](x10-o3-ed-506-review.md) (R-O3ED-1..7);
[x10-o3-period-506.md](x10-o3-period-506.md) with
[x10-o3-period-506-review.md](x10-o3-period-506-review.md) (R-O3PR-1..4);
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) with
[x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md)
(R-O3FS-1..6); [x10-o3-idcut-506.md](x10-o3-idcut-506.md) with
[x10-o3-idcut-506-review.md](x10-o3-idcut-506-review.md) (R-O3IC-1..3);
[x10-o3-sym-506.md](x10-o3-sym-506.md) with
[x10-o3-sym-506-review.md](x10-o3-sym-506-review.md) (R-O3SY-1..2);
[x10-o3-limit-506.md](x10-o3-limit-506.md) with
[x10-o3-limit-506-review.md](x10-o3-limit-506-review.md) (R-O3L-1..6);
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) with
[x10-o3-dindfix-506-review.md](x10-o3-dindfix-506-review.md) (R-O3DF-1);
and the earlier O3 notes and reviews through their repair notes and the
gap-map `AUDIT-STATUS` paragraphs. **All repairs stay in force.**

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | The extension of K-EDGE to `d > q`: exact statement, hypotheses, proof line by line; where D-IND is used for the `K` window and at which scope | **PASS** |
| 2 | The exact obstruction if claimed: exact values at the smallest failing instance | **PASS with repair** R-O3KE2-2 |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part independently | **PASS with repair** R-O3KE2-1 |
| 4 | Imports at their audited scope in repaired form; no removed claim reintroduced | **PASS** |
| 5 | Failed approaches recorded, not used | **PASS** |
| 6 | Scope: O3 OPEN, E16 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/`sorry`/`admit` | **PASS** |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous; at least 10 further mutations including statement-level ones | **PASS** (with the `pin` caveat below) |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS** |

AUDIT-STATUS: <<Independent audit `o3kedge2audit-20261222` (2026-12-22), [x10-o3-kedge2-506-review.md](x10-o3-kedge2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_kedge2_audit.py](verify_506_x10_o3_kedge2_audit.py), no shared code, standard library only, `OK` `PA 876`, `PB 71800`, `PD 96932`, `PC 37700/93/1038`, `PE 15456`, `PF 308` and the wider `WB 92800`, `WD 125512`, `WC 35328/103/1134`, `WE 18740`, `WX 35840`, `WK 212684`, `WL 90832` in `4` s, `--deep` `OK` with the packet's deep pins `299568/604876/159152/163/3286`, `--mutate` `12/12`, `15` further packet mutations with `12` caught and `3` explained survivors, `12.9` MB peak): item 1 **PASS** (Theorem K-IND re-derived line by line: induction on `D0`, base `D0 = 1` trivial at `d = q`, and the step is Theorem FULL `d-IND` at the instance `(G, d-q, k)` with the same lag `s`, exactly its audited scope `1 <= s <= G-k`, fixed `G, k, q, s` and `D_s` independence of `d` (R-O3L-1..6); no other hypothesis is used; K-EDGE-EXT (a) is K-IND composed with the audited K-EDGE (a) at `d = q`, and (b) is K-EDGE (b) at `d`; independently `212684` K-IND comparisons and `125512` induction steps on a different family, no failure); item 2 **PASS with repair** R-O3KE2-2 (the exact boundary is reproduced with my own engine: at the smallest instance `(q,d,G,k) = (2,2,2,1)`, `s = 1` and `s = 2` agree for every `p`, and at `s = K+q = 3` the values are `2` versus `3` for `p = (0,1)` and `(1,0)` while the constant words agree `0 = 0`; the sentence is narrowed to record that; the `(3,3,20,1)`, `p = 011` sharpness `7 = 7` then `-14` versus `-13` is reproduced); item 3 **PASS with repair** R-O3KE2-1 (packet verifier rerun: default `OK`, `--deep` `OK`, `--mutate` `OK` `11/11`; every published count is reproduced by an independent bit-mask definitional engine: `876`, `71800`, `96932`, `37700` over `93` instances with `1038` nonzero cuts, `15456`, `308`, both pinned `D` arrays, and the deep `299568`, `604876`, `159152` over `163` with `3286`; my wider family gives `92800`, `125512`, `35328` over `103` with `1134`, `18740`, `35840` with no failure; but the Sec. 4 `d`-shift paragraph said the family had `1 <= k < G` while the verifier scans at most six `k` per instance -- scanning every `k` in the same `q, D0, G` range gives `90832` comparisons, not `15456` -- so the family description is narrowed); item 4 **PASS** (every import is used at its audited scope in repaired form -- TWO-ARC-CLASS, C2-FORM/C2-DEFECT, FULL `d-IND`, K-EDGE, CLAIM-S-QK with CLAIM-S-BAND at `k = q` -- and no removed claim is reintroduced: `LIMIT-FORCE(1)` is not used, rotation arguments are recorded as refuted at `q = 6`, and `ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)` and D-IND(G) are not used as inputs); item 5 **PASS** (every recorded failed approach is checked against its repair note and none is used or retried; the restricted/full `D`-system distinction R-O3SY-1 is respected); item 6 **PASS** (`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean file, axiom, `sorry` or `admit`, `c = 3` not started); item 7 **PASS** (counts literal and asserted, every block failure fatal through `check`/`main`, arguments parsed by exact membership, non-vacuous -- `1038` nonzero cuts in the reproduced range; the `pin` helper prints instead of failing when a pin name is missing, so a removed pin line survives, as my `F` total-pin mutation shows; of `15` further packet mutations `12` are caught and the `3` survivors are explained -- the `dd+q` step is still true by FULL `d-IND`, and the other two remove or weaken a check); item 8 **PASS** (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED`, and upgrades no label -- `O3` and `E16` stay OPEN; the measured default time is `19` s rather than "about `10` s", a load-dependent timing); `O3` stays **OPEN**>>

## 1. Item 1: the extension of K-EDGE to `d > q` (PASS)

**What is claimed.** Theorem K-IND: let `q >= 2`, `d = q D0` with
`D0 >= 1`, `G >= 1`, `1 <= k < G`, `rho = G mod q`, `K = G-k` and
`1 <= s <= K`. Then, as quadratic forms in the binary `q`-periodic word
`p`, `D_s(G+d, k) = D_s(G+q, k)`. Theorem K-EDGE-EXT: under the same
hypotheses and `q | k`, `D_s(G+d) = 0` for `1 <= s <= K` and
`D_{K+q}(G+d) = -cut_rho`.

**Line-by-line check of the proof of K-IND.** It is an induction on `D0`.
For `D0 = 1`, `d = q` and the two instances coincide, so the claim is
trivial. For `D0 >= 2`, `d-q = q(D0-1)` is a positive multiple of `q`, and
Theorem FULL `d-IND` is applied at `(G, d-q, k)` with the same lag `s`:
`D_s(G+d, k) = D_s(G+d-q, k)`. The induction hypothesis for `D0-1` gives
`D_s(G+d-q, k) = D_s(G+q, k)`. Both steps are exact form identities, and
the induction is over the same `s` at every step, so it composes.

**Where D-IND is used and at what scope.** The only input is Theorem FULL
`d-IND` of [x10-o3-limit-506.md](x10-o3-limit-506.md) §2.1, audited
R-O3L-1..6: for `q >= 2`, `d = q D0`, `G >= 1`, `1 <= k < G`,
`rho = G mod q`, `m = G+d` and `1 <= s <= G-k`, the forms `D_s(m+q)` and
`D_s(m)` are equal. That is a statement about `D_s` independence of `d`
with `G, k, q, s` fixed -- exactly what the `K`-window argument needs -- and
the `K`-window proof never leaves its range `s <= K = G-k`. It uses no
`q | k`, no stratum and no `G > 5d`, matching the theorem's stated scope.
The `G`-shift D-IND(G) (R-O3DF-1) is a different statement (it changes `G`)
and is not used as an input.

**K-EDGE-EXT.** (a) is `D_s(G+d) = D_s(G+q)` by K-IND followed by
`D_s(G+q) = 0`, which is Theorem K-EDGE (a) at `d = q` with the same `G`,
`k`, `q` and hence the same `K`. (b) is Theorem K-EDGE (b) at the instance
`d`, which the audited theorem covers for every `d = q D0`. Nothing is
assumed beyond the audited statements.

**Independent recomputation.** Block PB of the audit verifier reproduces the
packet's `71800` K-IND comparisons on its family and block WB adds `92800`
comparisons on a different family (`G in {max(2,d-2), d+2, 5d+1, 6d+4}`,
eight `k` per instance, `q <= 5`, `D0 <= 3`); block PD reproduces `96932`
induction steps and WD adds `125512`; no failure. Block WK scans every `k`
(not only the packet family's six) at
`G in {2,3,5,q,q+1,d-1,d,d+1,2d+1,6d+2,6d+5}`, `q <= 4`, `D0 <= 3`, and
gives `212684` comparisons with no failure; block WL scans the `d`-shift
beyond `K` over every `k` in the packet's `q, D0, G` range and gives
`90832` comparisons with no failure.

## 2. Item 2: the exact obstruction (PASS with repair R-O3KE2-2)

The note claims no obstruction to K-IND itself, but an exact boundary of the
`G`-shift route. At `(q,d,G,k) = (2,2,2,1)` (`D0 = 1`, `G = 2`, `k = 1`,
`K = 1`, `m = 4`), my engine gives for every `p`:

```
s = K   = 1:   D_1(G) = 0,1,1,0   D_1(G+q) = 0,1,1,0
s = K+1 = 2:   D_2(G) = 0,-2,-2,0 D_2(G+q) = 0,-2,-2,0
s = K+q = 3:   D_3(G) = 0,2,2,0   D_3(G+q) = 0,3,3,0
```

for `p = (0,0), (0,1), (1,0), (1,1)`. The instance is componentwise minimal
(`q >= 2`, `D0 >= 1`, `G > k >= 1`), and `s = 3` is the first lag at which a
comparison fails; the constant words agree there too. **Repair R-O3KE2-2:**
the note's sentence "the first failing lag is `s = 3`" is narrowed to say
that the failure at `s = 3` is for the non-constant words. The recorded
`K+1` sharpness at `(3,3,20,1)`, `p = 011`: `D_19 = 7 = 7`, then
`D_20 = -14` versus `-13`, is reproduced exactly.

## 3. Item 3: every exact computation (PASS with repair R-O3KE2-1)

**Packet verifier rerun** (committed file, unmodified):

- default: `OK` (`876`, `71800`, `96932`, `37700`, `15456`, `308`) in `19` s;
- `--deep`: `OK` (`876`, `299568`, `604876`, `159152`, `15456`, `308`) in
  `2` min `13` s;
- `--mutate`: `OK`, `11/11` caught, in `19` s;
- peak memory `12.1` MB.

**Independent recomputation** (bit-mask definitional engine, no shared
code): every one of those counts is reproduced, including the `93`
instances and `1038` nonzero cuts of the K-EDGE block, the `163` and `3286`
deep, and both pinned `D` arrays `(0,1,-2,2)` and
`(0,0,0,0,0,0,0,0,0,0,1,-2)`. The wider audit family gives `92800` K-IND
comparisons, `125512` induction steps, `35328` K-EDGE lags over `103`
instances with `1134` nonzero cuts, `18740` `d`-shift comparisons beyond
`K`, and `35840` all-lag `d`-shift comparisons, all with no failure.

**Repair R-O3KE2-1.** The `d`-shift paragraph in Sec. 4 said "For the family
`q <= 4`, `D0 <= 2`, `1 <= k < G`", but the verifier's family selects `G`
from `{max(2,d-1), d+1, 6d+2, 6d+3}` and at most six `k` per instance; the
pinned `15456` is that family's count. Scanning every `k` in the same
`q, D0, G` range gives `90832` comparisons with no failure, so the
underlying no-failure evidence is stronger than stated, but the count and
the "`1 <= k < G`" description do not match. The paragraph is narrowed to
the verifier's family. The same exact family is now written out in Sec. 6
Block B.

**The note's ledger.** Every row is checked: the Question and Result agree
with the theorems and with the computed boundary; the Epistemic class is
right (K-IND and K-EDGE-EXT (a) are analytical proofs new here, `d-IND-ALL`
is only stated, the rest is imported audited or COMPUTED exact); the
Assumptions are the setting's (`q | d`, `L = G`, binary `q`-periodic `p`,
`q | k` only where K-EDGE is used, `G > 5d` only in Sec. 5); the Evidence
figures are the reproduced ones; the Failed approaches are the recorded
ones (item 5); the Recommended next packet is consistent with the open
state; and the Branch and commit row describes `6f8dd7a0`.

## 4. Item 4: imports (PASS)

Every imported statement is used at its audited scope, in repaired form:

- Theorem FULL `d-IND`: audited at `1 <= s <= G-k` for every `q >= 2`,
  `d = q D0`, `G >= 1`, `1 <= k < G` (R-O3L-1..6). K-IND stays inside.
- Theorem K-EDGE: audited for every `d = q D0`, `q | k`, `k < G`, every
  binary `q`-periodic `p` (R-O3KE-1..5). Both clauses are used exactly so.
- Corollary CLAIM-S-QK: used only as the audited corollary at `L = G`,
  `G > 5d`, `q | k` (`k = q` goes through CLAIM-S-BAND, also audited).
- `TWO-ARC-CLASS` and `C2-FORM`/`C2-DEFECT` in the setting and in the
  definition of `D_s`.

No claim removed by an earlier audit is reintroduced: `LIMIT-FORCE(1)` is
not used (it is false, R-O3RZ-1), rotation arguments are not used (refuted
at `q = 6`, R-O3SY-2), `ID-CUT` is not used as proved (it is a conjecture,
R-O3IC-2), `LIMIT-Z` is not used as proved (R-O3LZ-2), the fixed-instance
span (R-O3S-5), the `d`-step periodicity (R-O3S-2), plain reversal/form
permutations (R-O3S0-6) and the pure cone argument (R-O3ED-1) are not
retried. The note's "i.e. `Z_G = locus(g_12)`" is the audited corollary's
own final sentence (`D-ZERO` used inside the corollary, not as a standalone
input), consistent with R-O3SY-1's restriction to the full `D`-system.

## 5. Item 5: failed approaches (PASS)

The note records the `G`-shift D-IND as a `d`-independence (refuted beyond
`K`), rotation arguments (refuted at `q = 6`, R-O3SY), the ideal-membership
route (R-O3ZG), plain reversal and form permutations (R-O3S0), `ID-CUT`
(R-O3ID-1/R-O3IC-2), `LIMIT-FORCE(1)` (false, R-O3RZ-1), the fixed-instance
span (R-O3S-5), the `d`-step periodicity (R-O3S-2) and the pure cone
argument (R-O3ED). Each repair label exists in the corresponding review,
and none of these is used in any proof of the note.

## 6. Item 6: scope (PASS)

`O3` stays OPEN, `E16` stays OPEN, no leaf is upgraded, milestone 2 is not
complete, exactly `eps = 1/20` is used, and the diff contains only a
Markdown note and a Python verifier: no Lean file, no `axiom`, `sorry` or
`admit`, and `c = 3` is not started. The E16 entry of the gap map is
unchanged and still `OPEN`.

## 7. Item 7: the verifier (PASS, with the `pin` caveat)

- **Counts pinned:** all twelve pinned names of `PINS` and `DEEP_PINS` are
  literals and are compared with `==`; every block's total is pinned.
- **Every block failure fatal:** `check` raises `CheckError`, no block
  catches it, and `main` does not catch it either (`--mutate` catches only
  the mutation runs and re-raises a survivor).
- **Exact parsing:** arguments are exact list membership
  (`"--deep" in argv`), and no output is parsed as a substring.
- **Non-vacuous:** `1038` (`3286` deep) checked words have `cut_rho != 0`,
  and every block count is positive.
- **Caveat:** the `pin` helper prints `PIN name = value` instead of failing
  when a name is absent from the table, so a mutation that deletes a pin
  line survives; my `F` total-pin mutation is such a survivor. This is a
  robustness caveat, not a false claim of the note.
- **Further mutations:** `15` source-level mutations of the packet verifier
  were tried (`--packet-mutations`): `12` are caught. The `3` survivors are
  explained: comparing the induction step at `dd+q` is still true by FULL
  `d-IND`; checking the edge only when `cut_rho != 0` and deleting the `F`
  pin only weaken or remove checks. Statement-level mutations of the K-IND
  comparison (`k+1`, `G+1`, lag shifted, range dropped) and of the K-EDGE
  edge lag are all caught, mostly by the pins.

## 8. Item 8: the gap-map update (PASS)

The paragraph appended to the O3 entry states the reproduced counts, is
labelled `UNAUDITED`, and upgrades no label: `O3` stays `OPEN` and `E16`
stays `OPEN`. Its `15456`-comparison sentence inherits R-O3KE2-1 and is
read as the verifier's family. The default timing "about `10` s" does not
match the note's `17` s nor the measured `19` s; timings are load-dependent
and no mathematical statement depends on it. This `AUDIT-STATUS` is
appended to the O3 entry.

**Evidence.** The line-by-line re-derivations above; the packet verifier
rerun in all modes; the independent verifier
[verify_506_x10_o3_kedge2_audit.py](verify_506_x10_o3_kedge2_audit.py)
(default `OK` in `3` s, `--deep` `OK`, `--mutate` `12/12`,
`--packet-mutations` `15` tried with `12` caught, `12.9` MB peak); the
`212684`-comparison wider K-IND scan; the all-`k` `d`-shift scan of
`90832` comparisons.

**Failed approaches.** None new. The packet's recorded obstructions stay in
force and none is retried; `LIMIT-FORCE(1)`, rotation arguments at `q = 6`,
plain reversal/form permutations, `ID-CUT`, `LIMIT-Z`, D-IND(G) and the
fixed-instance span are not used.

**Recommended next packet.** (i) `d-IND-ALL`: prove the `d`-shift for
`s > K`, e.g. by re-deriving the `R_t1` window when it crosses into the
last run. (ii) The `g_1 < q` part of Claim S, then `Z-G-LOCUS` at `L = G`
for `q ∤ k`. (iii) `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d`.
(iv) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3kedge2audit-20261222`, based on
`origin/research/506-s50-o3kedge2-20261222` (`6f8dd7a0`) with
`origin/optimal-noisy` (`9e228c1a`) contained; this review, the audit
verifier, the note repairs and the gap-map `AUDIT-STATUS` are committed
there (signed commit, `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3KE2-1..R-O3KE2-2 (`O3` stays OPEN, `E16` stays OPEN, no leaf upgraded, milestone 2 not complete)**
