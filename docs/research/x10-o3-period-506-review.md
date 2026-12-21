# Independent audit of x10-o3-period-506.md (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-21, PASS with repairs R-O3PR-1 to
R-O3PR-4.** The audited packet is
[x10-o3-period-506.md](x10-o3-period-506.md) (branch
`research/506-s50-o3period-20261221` at `3ec61b02`) with its verifier
[verify_506_x10_o3_period.py](verify_506_x10_o3_period.py) and its O3
gap-map update. This audit was written from scratch: the verifier
[verify_506_x10_o3_period_audit.py](verify_506_x10_o3_period_audit.py) shares
no code with the packet verifier. Where the packet evaluates bit-mask
popcounts on the `2m` circle, the audit engine represents every `D_s`, `L_s`,
`R(s)`, `Delta_j`, `F(a)`, `e_x` and `cut_t` as an exact multilinear
quadratic form over `p_0..p_{q-1}` (a dictionary of monomials with the
Boolean reduction `p_i^2 = p_i`), builds it from the definitional index maps
of the normal form `S = w+v+z`, `T = w+w`, and compares whole forms. The
machine is `billy-dev`; every run is exact integer arithmetic with no
randomness and no floating point.

Documents read before starting, in their repaired forms: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O3 and
E16 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all their
`AUDIT-STATUS` paragraphs; [x10-o3-forceshort-506.md](x10-o3-forceshort-506.md)
with [x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md)
(R-O3FS-1..6); [x10-o3-idcut-506.md](x10-o3-idcut-506.md) with
[x10-o3-idcut-506-review.md](x10-o3-idcut-506-review.md) (R-O3IC-1..3);
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) with
[x10-o3-s0bound-506-review.md](x10-o3-s0bound-506-review.md) (R-O3SB-1..6);
[x10-o3-short-506.md](x10-o3-short-506.md) with
[x10-o3-short-506-review.md](x10-o3-short-506-review.md) (R-O3SH-1..3); and
the earlier O3 notes and reviews through their repair notes and the gap-map
`AUDIT-STATUS` paragraphs (base chain, `rotcls` chain, `eid`, `ring`,
`span`, `mind`, `dindfix`, `force`, `limit`, `limitz`, `revz`, `s0`, `zglocus`,
`sym`, `short`, `s0bound`, `idcut`, `forceshort`).

The packet is a member of the audited `c = 2` chain. Its imports were checked
against the repaired statements in force: `TWO-ARC-CLASS`
(R-TWOARC-1..5), `C2-FORM`/`C2-DEFECT`/`E-SYSTEM` (R-O3RC2-1), Lemma E-FIX,
Lemma E-RHO0 (R-O3SB-4), Theorem E-FORCE-0, Theorem EFORCE-ROTCLS
(R-O3R-3), Lemma CUT-A-KERNEL, Theorem M-IND (R-O3DF-1), Corollary `L-IND`
(R-O3L), Theorem LIMIT-REDUCTION (`d`-free, R-O3F-2 closed by R-O3L),
Theorem TAIL-CUT / Corollary LIMIT-CONTAIN (R-O3LZ), `LIMIT-Z` (a
CONJECTURE, R-O3LZ-2), Theorem REFL (bijection only, R-O3SH-2), Corollary
SHORT-FORCE (R-O3SH-1..3), Lemma BASIS-2 (audited in the forceshort review)
and Corollary SHORT-CLOSE (R-O3FS-4).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The `PERIOD` claim: what is proved for which `q`, statement and proof line by line, the range, and the sharpness claim at `s = k-1` | **PASS with repair** R-O3PR-2 (a `Delta` index slip inside the `LIMIT-FORM` proof; the theorem is unaffected) |
| 2 | `S0(q,rho,t) <= q+t-1`: proved, computed or open; every side condition | **PASS** (proved from `PERIOD`, `ID-CUT`, `CUT-A-KERNEL` and the audited finite system; both bounds `q+t-1` and `q+rho`; the exact table reproduced at `q <= 9`) |
| 3 | The conditional `SHORT-CLOSE` use: is the hypothesis discharged, not assumed circularly | **PASS** (discharged by Corollary S0-BOUND-STRONG; `L <= G` and non-orbit `k` stated) |
| 4 | Every exact computation: rerun default/`--deep`/`--mutate`, counts pinned, failures fatal; a meaningful part recomputed with own code | **PASS** (all three modes `OK`; every published pin reproduced by independent arithmetic and by the independent form engine at wider ranges) |
| 5 | Imports at audited scope in repaired form; no removed claim reintroduced | **PASS** |
| 6 | Failed approaches recorded, not used, not retried | **PASS** |
| 7 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom/sorry/admit, `c = 3` not started | **PASS with repair** R-O3PR-1 (a header sentence on the middle `k` range is narrowed) |
| 8 | The verifier: exact parsing, non-vacuous; at least 10 further mutations | **PASS with caveats** (`19` further mutations: `16` caught, `3` pinned survivors) |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O3PR-4 (the `1316`/`4438` figures are not reproducible) |

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3PR-2 (Lemma PERIOD re-derived: Theorem LIMIT-FORM `L_s = -R(s) + sum_j Delta_j (F(s+j) - F(rho-s+j))` for `s >= k` has every term `q`-periodic in `s`, so `L_{s+q} = L_s`; Lemma E-ID-BAND is re-derived line by line by the slip decomposition `b = Delta ++ e`, with the `V` term `q`-shift invariant, the `T` difference cancelling the `b Delta` sum, the two `phi` windows equal, and `U_{s+q}-U_s = -sum_{a<q} e_{G-s-q+a} Delta_a`; one slip is corrected in the LIMIT-FORM proof: `phi = -Delta(u)`, not `-Delta(u-rho)`, since `G = rho (mod q)`; the threshold `s >= k` is exact and fails at `s = k-1` (`168` default, `330` deep); the general-`d` E-ID is not reopened); item 2 **PASS** (S0-BOUND-STRONG re-derived: by PERIOD the finite system `{L_1,...,L_{q+t-1}}` contains `-cut_t`, by `s = q+rho` when `rho <= t-1` or by `L_rho = L_{q+rho}` when `rho >= t`, and `cut_t` has no primitive zero by CUT-A-KERNEL, so `S0 <= q+t-1`, and the same with the single form `L_{q+rho}` gives `S0 <= q+rho`; independently the exact `S0` table at `q <= 9` has `240` values, maxima `1,2,3,5,5,9,9,13` and digest `494612219877234458`, exactly the packet's `--deep` pins, with `S0 <= q+t-1` in every case); item 3 **PASS** (SHORT-CLOSE-ALL is SHORT-CLOSE with its hypothesis discharged by S0-BOUND-STRONG, not assumed: `S0 <= 2q-2 <= 4q <= L-q-1`, `G >= 5q+1 >= S0+q+t`, `t` non-orbit, and the chain `LIMIT-REDUCTION -> REFL -> EFORCE-ROTCLS` at audited scopes); item 4 **PASS** (packet verifier rerun default/`--deep`/`--mutate` all `OK`, `10/10`; every published pin reproduced independently by pin arithmetic: `A 6896/216952`, `B 4590/160614`, `C 4590`, `D 330/12804/1974/2609`, `E 168`, `F 120/120`, `H 2304`, `I 28880/33560`, `sharp 168`, and `572/30602` by formula; the independent exact form engine confirms the identities at wider ranges: E-ID-BAND `q <= 8`, LIMIT-FORM and PERIOD `q <= 9` with `k <= 2q`, ID-CUT `q <= 11` with `k <= 2q`, TAIL-LOCUS both ways at `q <= 8` with `I` `28880`/`33560` and deep `172016`/`193168`, range arithmetic `79600`/`319200`); item 5 **PASS** (every used import is at its audited repaired scope -- `M-IND`/`L-IND` for the limit form, `E-FIX`, `C2-DEFECT`, `BASIS-2`, `CUT-A-KERNEL`, `LIMIT-REDUCTION` `d`-free, `REFL` bijection only, `EFORCE-ROTCLS` R-O3R-3, `SHORT-CLOSE` with R-O3FS-4 -- and no removed claim is reintroduced: `LIMIT-FORCE(1)`, the same-instance `G-DIFF-POS`, the fixed-instance span, plain reversal, the set equality and the unrestricted periodicity are recorded and unused, and `LIMIT-Z` is a CONJECTURE); item 6 **PASS** (the failed approaches are recorded and none is used or retried; PERIOD is the restricted `s >= k`, not the refuted unrestricted periodicity); item 7 **PASS with repair** R-O3PR-1 (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean/axiom/`sorry`/`admit`, `c = 3` NOT STARTED; the header sentence saying the reduction condition cannot hold in the middle range is false at `(8,8,44,44,21)` with `rho = 4`, `S0 = 4`, `44 >= 33`, and is narrowed); item 8 **PASS with caveats** (exact membership parsing, pins compared with `==`, every block failure fatal, no substring test, non-vacuous; `19` further mutations on copies: `16` caught, `3` pinned survivors, a still-true `locus size` weakening, a removed LIMIT-FORM check whose counts do not change, and the provably sufficient `S0` cap `2q`); item 9 **PASS with repair** R-O3PR-4 (the O3 paragraph is labelled `UNAUDITED` and upgrades no label, but its `1316`/`4438` "computed cases" are not reproducible -- the committed Block I gives `28880`/`33560` default and `172016`/`193168` deep -- and are corrected; the scaling-route sentence is narrowed by R-O3PR-3); `O3` stays **OPEN**>>

## 1. Item 1: the PERIOD claim

### 1.1 What is proved, for which `q`

Lemma PERIOD of the packet states, for every `q >= 2`, every `rho in [0,q)`,
every `k >= 1` and every `s >= k`, `L_{s+q}(q,rho,k) = L_s(q,rho,k)` as
quadratic forms in `p`. This is stronger than the forceshort PERIOD
(`t < q`, `s >= t`) only in the parameter `k`; it is not the refuted
unrestricted periodicity (R-O3FS-5), and the packet says so.

The proof is not a slip identity and not the old `E-ID` checked identity:
it goes through the new Theorem LIMIT-FORM,
`L_s = -R(s) + sum_j Delta_j (F(s+j) - F(rho-s+j))` for `s >= k`, whose
terms `R`, `F(s+j)`, `F(rho-s+j)` are all `q`-periodic in `s`. Applying the
formula at `s` and at `s+q` (both `>= k`; choose `G >= s+2q+k`, possible
because `L_s` is `(G,d)`-free by the audited M-IND and L-IND) gives
`L_{s+q} = L_s`. The derivation is correct line by line.

### 1.2 Lemma E-ID-BAND and LIMIT-FORM

Lemma E-ID-BAND (`d = q`, `m = G+q`, `G = rho (mod q)`, `0 <= s <= G-q`)

```
D_{s+q} - D_s = sum_{x<G-s-q} e_x e_{x+s+q} - sum_{x<G-s} e_x e_{x+s}
              + sum_{j<q} Delta_j e_{s+j} - sum_{j<q} Delta_j e_{G-s-q+j}
```

is re-derived by hand from `C2-DEFECT`: with `b = (v z) - w = Delta ++ e`
(`b_j = Delta_j` for `j < q`, `b_{q+x} = e_x`), the linear part
`sum_{j<m} b_j (w_{j-s}+w_{j+s})` splits by the circular slips
`p_{j-s+m} = p_{j-s} + Delta_{j-s}` and `p_{j+s-m} = p_{j+s} - Delta_{j+s-rho}`
into `V_s + T_s + U_s`; `V_{s+q} = V_s`; `T_{s+q}-T_s = sum_{j=s}^{s+q-1} b_j Delta_{j-s}`
cancels the `b Delta` part of `Q_{s+q}-Q_s`; `U_{s+q}-U_s = -sum_{a<q} e_{G-s-q+a} Delta_a`
for `s+q <= G`; and `b_{j+s+q} = e_{j+s}` because `j+s < G`. Every index range
used (`s <= G-q` for `U`, `j+s < G`, `m-s > q`) is a consequence of the
stated side conditions. The audit verifier checks the identity as a form
identity for `q <= 8`, every `rho`, every `k in [1,2q]` and every `s <= 2q`
(the packet checks points at `q <= 6`).

Theorem LIMIT-FORM is then re-derived: `e = F + phi` with
`phi = 0` before `G-k` and `phi = -Delta(x+k-rho)` on `[G-k,G)` (the audited
E-FIX instance form); the band difference splits into `P1-P2 = -R(s)` (a
`q`-window) and `Phi1 = Phi2` (both sums run over `k` indices with the same
`F` and the same `phi` argument); the `Delta` boundary is
`sum_j Delta_j (F(s+j) - F(rho-s+j))` because `s >= k` puts both arguments
before `G-k`. The one flaw is the parenthetical
`phi_{x+...} = -Delta_{G-k+u+k-rho} = -Delta(u-rho)`: the index is
`G+u-rho = u (mod q)`, so the value is `-Delta(u)`. The conclusion
`Phi1 = Phi2` is unaffected; the equality of the two sums is what the proof
uses. This is R-O3PR-2.

The audit verifier confirms LIMIT-FORM as a form identity for `q <= 9`,
every `rho`, every `k in [1,2q]` (not only `k < q`) and every `s in [k,3q]`.

### 1.3 The range and sharpness

The range `s >= k` is exactly what the proof needs (the step
`G-s-q+j < G-k` is `j < q <= s+q-k`). It is sharp in the sense that the
identity can fail at `s = k-1`: the packet's Block B counts `168`
`(q,rho,k)` with `k >= 2`, `q <= 9` (`330` deep), and my independent
form-based count at exactly that range reproduces `168` (Block J,
`AJ_sharp`). The packet states sharpness as "can fail", not as a per-`(q,t)`
maximality claim, which is the correct reading; the forceshort per-`(q,t)`
statement (`55` pairs at `q <= 12`) is a different, sharper count and is not
claimed here.

## 2. Item 2: `S0(q,rho,t) <= q+t-1`

The bound is **proved**, not computed and not open. Corollary
S0-BOUND-STRONG gives `S0(q,rho,t) <= min(q+rho, q+t-1)` for `t < q`, from
Lemma PERIOD (now proved), Theorem ID-CUT (now proved), the audited
Proposition FINITE-SYSTEM (proved from PERIOD, now unconditional), and the
audited Lemma CUT-A-KERNEL. The side conditions are exact:

- `t < q` gives `q ∤ t`, so `gcd(q,t) < q`; a primitive common zero would
  have `minperiod | gcd(q,t)`, a contradiction.
- `rho <= t-1` gives `q+rho in [q, q+t-1]`; `rho >= t` gives
  `L_rho = L_{q+rho}` by PERIOD at `s = rho`.
- The second bound `S0 <= q+rho` uses the single form `L_{q+rho} = -cut_t`.

Independently, the exact table at `q <= 9` (Gray-code cube search, exact
forms) has `240` values with maxima `1,2,3,5,5,9,9,13` and digest
`494612219877234458`, which is exactly the packet's `--deep` pin, and every
value satisfies both `S0 <= q+t-1` and `S0 <= q+rho`. The three pinned
values of the chain are reproduced independently: `S0(8,4,21) = 4`,
`S0(8,5,21) = 20`, `S0(13,1,6) = 1`.

## 3. Item 3: the SHORT-CLOSE use

The note claims `E-FORCE` and `ROT-CLS-(1)` at every admissible `d = q`
short-end remainder instance. The hypothesis `S0(q,rho,t) <= q+t-1` of the
audited Corollary SHORT-CLOSE is supplied by item 2, which is proved from
PERIOD and ID-CUT; none of these uses SHORT-CLOSE, so there is no circularity.
The other hypotheses are stated in Corollary SHORT-CLOSE-ALL: `L <= G`
(R-O3FS-4), `G > 5q`, and `k` non-orbit with `t = G-k in [1,q-1]`.
`t` is non-orbit because `q ∤ t` and `q ∤ (G-t) = q ∤ k`. The arithmetic
`S0 <= 2q-2 <= 4q <= L-q-1` (from `L >= 5q+1`) and
`G >= 5q+1 >= S0+q+t` is exact and is checked for `q <= 200`
(`79600` inequalities, reproduced) and `q <= 400` in `--deep` (`319200`).
The transfer `k -> t -> k` uses Theorem REFL only as a bijection
(R-O3SH-2). `ROT-CLS-(1)` at `k` then follows from `E-FORCE` at `k` by
EFORCE-ROTCLS; the note's phrasing "EFORCE-ROTCLS gives ROT-CLS-(1) at `t`,
and REFL transfers it back" is one step longer than needed but not wrong
(the equivalence at `k` and `G-k` is the audited REFL consequence).

## 4. Item 4: the exact computations

The packet verifier was rerun unchanged:

| mode | result | measured time | measured peak |
|---|---|---|---|
| default | `OK` | 6.6 s | 17.9 MB |
| `--deep` | `OK` | 38.5 s and 82.0 s on two runs | 19.6 MB |
| `--mutate` | `OK`, `10/10` | 0.1 s | -- |

(The note's timings `14` s and `70` s are load-dependent; the counts are
exact and agree.)

Every count the packet prints is asserted against `PINS` or `DEEP_PINS`; a
failure raises `CheckError` (uncaught) and the process exits nonzero. I
reproduced the pin arithmetic from the loop definitions (audit Block J):
`A` cases `6896` and checks `216952`; `B` forms `4590`, coordinates
`160614`; `C` forms `4590`; `D` cases `330`, coordinates `12804`, `rho = 0`
slice `1974`, general-`s` `2609`; `E` `168`; `F` `120/120`; `H` REFL pairs
`2304`; `I` `28880/33560`; sharpness `168`. The `--deep` cases
`52208/2187000` (`A`), `572/30602` (`D`) also follow from the same
arithmetic; the remaining deep pins are verified by the `--deep` run.

The independent engine recomputes a meaningful part at wider ranges:
E-ID-BAND as a form identity at `q <= 8`; LIMIT-FORM and PERIOD at `q <= 9`
with `k <= 2q`; ID-CUT at `q <= 11` with `k <= 2q` and the least `s >= k` in
class `rho`; the `S0` table to `q = 9`; TAIL-LOCUS both directions on the
cube at `q <= 8`, including the Block I counts `28880`/`33560` and, at
`q <= 10`, `172016`/`193168`; the range arithmetic; the two definitional
instances with the `E`-system zero set exactly the two constant words; and
Theorem REFL as an exact substitution identity (51 form equalities, i.e. all
`2304` word-lag pairs of the packet). As a further check of the limit form's
`G`-independence (the audited M-IND), `D_s` at `G` and at `G+q` is the same
form for `q <= 7` (`4976` comparisons).

## 5. Item 5: imports

Every import actually used is at its audited scope in repaired form:
`C2-DEFECT` and Lemma E-FIX in Sec. 2; `M-IND` and `L-IND` to define
`L_s`; `BASIS-2` for the basis-point checks; `FINITE-SYSTEM` and
`CUT-A-KERNEL` in Sec. 5.1; `SHORT-CLOSE` (with R-O3FS-4's `L <= G` and
non-orbit `k`), `LIMIT-REDUCTION` (`d`-free), `REFL` (bijection) and
`EFORCE-ROTCLS` (R-O3R-3) in Sec. 5.2; `CUT-A-KERNEL` again in Sec. 5.3.
`TAIL-CUT`/`LIMIT-CONTAIN`, `E-RHO0`, `E-FORCE-0`, `E-SYSTEM` are listed
and unused (harmless).

No claim removed by an earlier audit is reintroduced. The packet records and
does not use: the locus-only `d = q` junction split, `TAIL-CUT`/`BRIDGE` at
`d = q`, the same-instance `G-DIFF-POS`, the fixed-instance span (R-O3S-5),
`LIMIT-FORCE(1)` (false, R-O3RZ-1), the `G`-dependent `S0` bound (R-O3SH-1),
plain reversal (R-O3S0-3), the set equality `Z_L(k) = Z_L(G-k)` (only the
REFL bijection, R-O3SH-2) and the unrestricted periodicity (R-O3FS-5).
`LIMIT-Z` is labelled a CONJECTURE throughout (R-O3LZ-2, R-O3IC-1), and only
Corollary LIMIT-CONTAIN is claimed proved.

## 6. Item 6: failed approaches

The ledger's failed-approach list is the chain's list, each item in repaired
form, and none is used in a proof: I checked each of (i)-(viii) against the
proofs of Secs. 2-5 (none is cited there) and against the review record
(each was refuted or blocked in an audited packet). The new PERIOD is the
restricted statement `s >= k`; the unrestricted periodicity stays refuted
(`539` of `1024` at `q = 8`), so it is not a retry. No new failed approach is
introduced by this packet.

## 7. Item 7: scope

`O3` and `E16` stay **OPEN**; no leaf is upgraded; milestone 2 is not
claimed complete; exactly `eps = 1/20` appears; there is no Lean file and no
`axiom`, `sorry` or `admit`; `c = 3` is NOT STARTED. One header sentence
overclaims the reach of the middle-range obstruction and is narrowed
(R-O3PR-1): "the reduction condition `G >= S0+q+k` cannot hold there for any
`S0 >= 1`" is false for the whole middle range, since at the admissible
non-orbit `(q,d,G,L,k) = (8,8,44,44,21)` with `rho = 4` one has
`S0(8,4,21) = 4` and `G = 44 >= 33 = S0+q+k` (the idcut note records exactly
this; `S0(8,5,21) = 20` is the value at `rho = 5`, where the condition
fails). What is true, and what Sec. 6 says, is that the condition fails near
`k = G` for every `S0 >= 1` (REMAINDER-UNREACHABLE) and that no bound on
`S0` settling the whole middle range is proved.

## 8. Item 8: the verifier

**Structure.** Standard library only, exact integers, no randomness, no
floating point in any decision. Arguments are parsed by exact set membership
(`set(argv[1:]) <= {"--deep","--mutate"}`), so `--deeep` raises and exits
nonzero; every pin is compared with `==` on integers or tuples; there is no
substring test; `check` raises `CheckError` and no block catches it, so every
block failure is fatal. The checks are non-vacuous: the independent engine
reproduces every claim.

**Mutations.** The packet's own `--mutate` runs ten semantic mutations, all
caught. The audit additionally mutates temporary copies of the packet
verifier (never the committed file) and runs the affected block at a
reduced, non-vacuous range; `19` mutations, `16` caught, `3` survivors:

| mutation | level | outcome |
|---|---|---|
| E-ID boundary sign | statement | caught |
| E-ID band window | statement | caught |
| LIMIT-FORM `F` index | statement | caught |
| LIMIT-FORM `Delta` index | statement | caught |
| LIMIT-FORM `R` shift | statement | caught |
| PERIOD `q-1` | statement | caught |
| PERIOD threshold `s >= k+1` | statement | caught (count changes) |
| ID-CUT sign | statement | caught |
| ID-CUT against `-cut_{t+1}` | statement | caught |
| ID-CUT at `s = q` | statement | caught |
| `S0 <= t` bound | statement | caught |
| primitive filter dropped | statement | caught |
| containment branch `rho <= t` | statement | caught |
| REFL offset `rho-1 -> rho` | statement | caught |
| locus size `==` to `<=` | weaker true check | survived |
| prefix `s` range shortened | range | caught (count changes) |
| LIMIT-FORM check removed | check removal | survived (counts unchanged) |
| `S0` cap `6q -> 2q` | weaker cap | survived (provably sufficient) |
| ID-CUT `s` class replaced by `k` | statement | caught |

The survivors do not turn a checked statement into a false one: one is a
weakening to an equally true statement, one removes an assertion without
changing the pinned counts (the pins count evaluations, not values), and one
is a provably sufficient cap (`S0 <= q+t-1 < 2q` on the scanned range).
The counts are pinned but the identities themselves are not re-pinned
independently by the packet verifier -- the independent engine here is what
checks them.

**The audit verifier.** `OK` in about `72` s default, `OK` in about
`2` m `17` s with `--deep`, `OK` in about `8` s with `--packet-mutations`,
`13.3` MB peak -- far below `1.5` GB and the `20`-minute default budget.

## 9. Item 9: the gap-map update

The O3-period paragraph states the packet's claims, is labelled `UNAUDITED`
and upgrades no label: `E16` stays `OPEN` and `O3` stays `OPEN`. Two
corrections are needed, both recorded in the appended `AUDIT-STATUS`:

- R-O3PR-4: "(`1316`/`4438` computed cases, no failure)" is not
  reproducible. The committed Block I gives `28880` prefix and `33560` tail
  evaluations at `q <= 8` (`172016`/`193168` at `q <= 10` with `--deep`), and
  my independent engine reproduces exactly those counts. The paragraph is
  corrected.
- R-O3PR-3: the note's scaling-route sentence is narrowed (Sec. 5.3 of the
  note): the identity is asserted only at `g`-periodic `p`, where both sides
  vanish, so proving it would only re-derive the already-proved inclusion
  `locus(g) <= zeros({L_s : s >= k})`; it would not prove `LIMIT-Z` in full,
  whose missing half is the reverse inclusion.

## 10. Repairs

- **R-O3PR-1** (header, bullet (2)). "the reduction condition
  `G >= S0+q+k` cannot hold there for any `S0 >= 1`" is false for the middle
  range as a whole; narrowed to the boundary fact that it fails at
  `k >= G-q+1` for every `S0 >= 1`, and to "no `S0` bound settling the whole
  range is proved". Counterexample to the old wording:
  `(8,8,44,44,21)`, `rho = 4`, `S0 = 4`, `G = 44 >= 33`.
- **R-O3PR-2** (Sec. 3.1, LIMIT-FORM proof). `-Delta(u-rho)` is corrected to
  `-Delta(u)` (the index is `G+u-rho = u (mod q)`); the conclusion
  `Phi1 = Phi2` is unchanged.
- **R-O3PR-3** (Sec. 5.3, scaling route). "Proving that scaling identity
  would prove LIMIT-Z in full" is withdrawn: the identity is stated only at
  `g`-periodic `p`, where both sides vanish, so it addresses the proved
  inclusion only, not the open reverse inclusion.
- **R-O3PR-4** (gap-map O3 paragraph). The `1316`/`4438` figures are replaced
  by the verifier's actual counts, `28880`/`33560` (default) and
  `172016`/`193168` (`--deep`).

None of the repairs weakens a theorem or a finite count.

## 11. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, `E16`), `c = 2`: independently audit the O3-period
packet -- Lemma PERIOD for all `q`, the bound `S0(q,rho,t) <= q+t-1`, the
conditional `SHORT-CLOSE` use, every exact computation, the imports, the
failed approaches, the scope, the verifier, and the O3 gap-map update.

**Result.** PASS with repairs R-O3PR-1 to R-O3PR-4. The packet's central
claims survive the audit: Lemma E-ID-BAND at `d = q`, Theorem LIMIT-FORM,
Lemma PERIOD for every `q` and every `s >= k`, Theorem ID-CUT
(`L_s = -cut_k` at every `s >= k` with `s = rho (mod q)`), Corollary
S0-BOUND-STRONG (`S0 <= min(q+rho, q+t-1)`), Corollary SHORT-CLOSE-ALL and
Theorem TAIL-LOCUS are all re-derived line by line and independently
recomputed. One proof slip (an index in a `Delta` parenthetical), one
overclaim about the middle range, one unfounded scaling remark and one wrong
pair of numbers in the gap-map paragraph are repaired. No theorem or finite
count is weakened. The middle `k` range, `LIMIT-Z` in full and `c = 3` remain
open; `O3` and `E16` stay OPEN.

**Epistemic class.** Analytical audit with an independent exact computation
and four text repairs. No new theorem.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the audited
imports of the `c = 2` chain at their audited scope; exact arithmetic.

**Evidence.** This file's re-derivations, the independent verifier
[verify_506_x10_o3_period_audit.py](verify_506_x10_o3_period_audit.py)
(`OK` default, `--deep`, `--packet-mutations`; `13.3` MB peak), the packet
verifier rerun in all three modes, and the `19` packet mutations.

**Failed approaches.** None new. The packet's recorded obstructions stay in
force and none is retried; the scaling route it sketches is narrowed to a
remark that cannot prove `LIMIT-Z` (R-O3PR-3).

**Recommended next packet.** (i) The middle `k` range at `d = q`
(`min(k,G-k) >= q`): a non-vanishing argument at `k` itself, since
LIMIT-REDUCTION cannot settle the boundary `k = G-q`; Theorem TAIL-LOCUS
reduces `LIMIT-Z` in full to the reverse inclusion on the prefix `s < k`.
(ii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3periodaudit-20261221`, based on
`origin/research/506-s50-o3period-20261221` (`3ec61b02`) with
`origin/optimal-noisy` merged in; the review, the audit verifier, the note
repairs and the gap-map update are committed there (signed per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3PR-1 to R-O3PR-4**
