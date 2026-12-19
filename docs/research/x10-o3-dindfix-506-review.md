# Independent audit of `x10-o3-dindfix-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-19, PASS with repair R-O3DF-1.** The
audited packet is [x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) (branch
`research/506-s50-o3dindfix-20261219`, tip `1ff9a9cf`), with its verifier
[verify_506_x10_o3_dindfix.py](verify_506_x10_o3_dindfix.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3dindfixaudit-20261219`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The chain this packet builds on was previously audited: `x10-o3-ring-506.md`
(R-O3R-1..6), `x10-o3-span-506.md` (R-O3S-1..5), `x10-o3-mind-506.md`
(R-O3M-1..3), `x10-o3-dind-506.md` (R-O3D-1..2), `x10-o3-eid-506.md`
(R-O3E-1..3), `x10-o3-base11-506.md` (R-O3B11-1..3), the base chain
`base6..10`, and the `ROT-CLS-(1)` chain `rotcls..rotcls5` (R-A1..R-A4,
R-LF1..2, R-RC1-1..6, R-O3RC2-1..5, R-O3RC3-1..6, R-O3R4-1..7,
R-O3R5-1..6). **All repairs stay in force.** The audited statements are used
only at their audited scope: `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`,
`E-SYSTEM` (R-O3RC2-1), Lemma E-FIX, Theorem G-DIFF-POS, `ROT-CLS-ZERO`,
`ROT-CLS-11`, Lemma POS-CORR, Lemma E-RHO0, Theorem E-FORCE-0,
`MID-CLOSED-U`, `BASE-11`, Theorem E-FORCE-SPAN, Theorem EFORCE-ROTCLS and
Lemma CUT-A-KERNEL.

The independent verifier is
[verify_506_x10_o3_dindfix_audit.py](verify_506_x10_o3_dindfix_audit.py),
written **from scratch for this audit with no code shared with the packet
verifier**: it keeps exact sparse multilinear polynomials in `p_0..p_{q-1}`
reduced by `p_i^2 = p_i` (a canonical form, so dict equality is equality on
the whole cube and -- for the period sum -- equality as a polynomial), and it
builds the defect from the *definitional* `2m`-circular pair counts
`n_11(S,s) - n_11(T,s)` with `S = w+v+z`, `T = w+w` and explicit modular
indexing, without the `C2-DEFECT` expansion; the packet verifier evaluates
forms as vectors over the `2^q` points and builds `D_s` from `C2-DEFECT`.
Standard library only, exact integers, no randomness, no floating point in
any decision. Default run: `OK` with mutations (about 7 min); every deep block
`OK` when run in chunks (the full `--deep` process was killed twice from
outside on the loaded machine, see item 7); peak memory `14.7` MB, far below
`1.5 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Theorem D-IND: `D_s(m+q) = D_s(m)` for `1 <= s <= G-k`, proof line by line, exact range, independent definitional recomputation, sharpness at `(3,3,20,1,2,20)` | **PASS** |
| 2 | `M-IND` as a corollary of D-IND, without circularity, same range | **PASS** |
| 3 | The kernel-lag bridge for `k <= d-q`: each step, side conditions, need and availability, the R-O3S-3 witness | **PASS with repair** R-O3DF-1 |
| 4 | Sharpness: `s = K` agrees, `s = K+1` fails, `p = 011` gives `-14` vs `-13` | **PASS** |
| 5 | `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` not claimed closed; `c = 3` not started | **PASS** |
| 6 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, no repaired claim reintroduced, `eps = 1/20`, no new axiom/sorry/admit | **PASS** |
| 7 | The verifier: rerun (default with `--mutate`, `--deep`), counts pinned and asserted, failures fatal, exact parsing, non-vacuous, further and statement-level mutations | **PASS** |
| 8 | The gap-map update: accurate, labelled unaudited, upgrades no label | **PASS** |

The note's own 13-row verdict table, row by row:

| # | Note's row | Audit |
|---|---|---|
| 1 | Theorem D-IND | **confirmed PROVED** (Sec. 2 below; independently recomputed) |
| 2 | The recorded range `s+q <= G-k` | **confirmed** as the `s >= 1` case; `39791` reproduced exactly |
| 3 | Sharpness at `(3,3,20,1,2,20)` | **confirmed COMPUTED exact** (`-14` vs `-13` at `p = 011`) |
| 4 | Lemma M-IND | **confirmed PROVED** (corollary, Sec. 3) |
| 5 | Theorem G-DIFF-POS at the kernel-lag reading | **confirmed PROVED** (imported audited, re-checked definitionally at every bridge instance) |
| 6 | Theorem BRIDGE | **confirmed PROVED** (Sec. 4) |
| 7 | Transfer to the original instance | **confirmed PROVED** (Sec. 4.2) |
| 8 | The arithmetic `k <= d-2q` improved to `k <= d-q` | **confirmed with repair** R-O3DF-1: the k bound is improved; the phrase "the M-IND variant ... is now unconditional" is narrowed |
| 9 | `E-FORCE` for `rho != 0` | **confirmed OPEN** |
| 10 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **confirmed OPEN** |
| 11 | `ROT-CLS-(1)`: `q | m`, and `h < 2d` | **confirmed PROVED** (imported) |
| 12 | `c = 3` | **confirmed NOT STARTED** |
| 13 | O3 / leaves | **confirmed UNCHANGED, O3 OPEN** |

AUDIT-STATUS: <<item 1 **PASS** (Theorem D-IND re-derived line by line -- the three runs of `b`, the `G`-independence of every `R` piece, and `rho_s = 0` as an exact polynomial identity, including `(P1+P2)(m+q) - (P1+P2)(m) = rho_s` -- and recomputed definitionally with an independent verifier: `37140` in-range comparisons with no failure, `18534` of `37140` outside equal, first outside failure `(2,2,15,2,1,14)`); item 2 **PASS** (`M-IND` follows from D-IND at lags `s` and `s+q` with no circularity -- D-IND's proof never uses M-IND -- and the ranges match: `G >= s+q+k` is exactly `s+q <= G-k`; `11527` default / `10526` deep in-range comparisons, no failure, first difference outside `(2,2,14,1,0,13)`); item 3 **PASS with repair** R-O3DF-1 (every bridge step checked independently at the shifted instance -- G-DIFF-POS at kernel lag `s` gives the cross-instance identity, D-IND at lag `s+q` converts it to `E_s(m') = -cut_A`, and the transfer by M-IND steps is in range at every step -- `81` default / `168` deep instances, every side condition; `k <= d-q` is needed (at `k = d-q+1`, `6` of `18` shifted instances already fail), `s > 4d` is needed for the `m > 6d` hypothesis of G-DIFF-POS (the identity itself still held at `s = 4d` in the scan) and makes `L = G'` admissible, `D0 >= 2` is needed for the E-system range; the R-O3S-3 witness `(3,3,2,1,13)` has `D0 = 1` and `k = 2 > d-q = 0`, so it is outside the bridged range and stays unresolved; the row-8 phrase "the M-IND variant ... is now unconditional" is narrowed to its M-IND input); item 4 **PASS** (at `(3,3,20,1,2,20)`, `K = 19`: `s = 19` agrees and `s = 20` differs, definitionally at `p = 011` with `-14` vs `-13`, recomputed exactly); item 5 **PASS** (`E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` stay OPEN -- M-IND is an independence, not a non-vanishing, statement -- and `c = 3` is not started); item 6 **PASS** (O3 OPEN, no leaf upgraded, milestone 2 not complete, no repaired claim reintroduced, exactly `eps = 1/20`, no new axiom/sorry/admit); item 7 **PASS** (packet verifier rerun: default with `--mutate` `OK`, every pinned count reproduced, `11/11` mutations caught; every block result is fatal in `main` by AST, all `13` counted names are pinned, the checks are exact equalities not substrings, and the checks are non-vacuous: my independent verifier reproduces every count and further mutation tests catch the statement-level mutations, while range narrowings are caught by the pins; the full `--deep` run was killed twice from outside on the loaded machine, but every deep block passed individually); item 8 **PASS** (the O3-dindfix gap-map paragraph is accurate, labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN` and O3 stays `OPEN`); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md), the scope lock, and the `c = 2`
  chain at its repaired scope: `dind` (R-O3D-1..2), `mind` (R-O3M-1..3),
  `span` (R-O3S-1..5), `ring` (R-O3R-1..6), `eid` (R-O3E-1..3), `base11`
  (R-O3B11-1..3), the base chain `base6..10`, the `ROT-CLS-(1)` chain
  `rotcls..rotcls5` (R-A1..R-A4, R-LF1..2, R-RC1-1..6, R-O3RC2-1..5,
  R-O3RC3-1..6, R-O3R4-1..7, R-O3R5-1..6), and the imported statements at
  their audited scope (`G-DIFF-POS` in rotcls5 Sec. 2.3, `C2-DEFECT` in c2
  Sec. 1.2, Lemma E-FIX in base6 Sec. 3.1, `E-SYSTEM` in rotcls2 Sec. 2.2).
- Re-derived the note's statements by hand: the three-run decomposition
  (Sec. 2), the period sum, the M-IND corollary, the bridge and the transfer.
- Wrote the independent audit verifier from scratch (sparse multilinear
  polynomials, definitional `2m`-circular defect, exact polynomial
  equality) and ran it at the default and deep bounds in chunks.
- Reran the packet verifier unchanged (default with `--mutate`) and
  mutation-tested mutated copies loaded in memory (the committed file was
  never modified).
- Checked every row of the note's verdict table, the scope statements, and
  the O3 gap-map entry.

## 2. Item 1: Theorem D-IND (PASS)

**The proof, line by line.**

- The three runs of `b` (Sec. 2.1) are correct: `b_j = Delta_j` for
  `j < d`, `b_j = f_k(j-d)` for `d <= j < m-k`, and
  `b_j = f_k(j-d) - Delta_{j+k-rho}` for `m-k <= j < m`. The circular-shift
  identities `w_{(j-s) mod m} = p_{j-s} + [j<s] Delta_{j-s}` and
  `w_{(j+s) mod m} = p_{j+s} - [j>=m-s] Delta_{j+s-rho}` are exact because
  `m ≡ rho (mod q)`.
- The decomposition (2.2) is a definition, not a dropping of terms:
  expanding `Q_s` and the linear part in `b = b0 + c` gives exactly
  `P1+P2+R_lin+R_t1+R_t2+R_cb0+R_b0c+R_cc`.
- Every `R` piece is `G`-independent for `s <= G-k` (Sec. 2.3): I checked
  each range. `R_t1` needs `j < s <= K < m-k` to stay out of the third run;
  `R_t2` needs `j >= m-s >= d+k` to stay out of the first; `R_lin`'s `c`
  support is `[0,d)` (a multiple of `q`) plus the length-`k` window at
  residue `rho-k`; for `R_cb0`, `R_b0c`, `R_cc` the intersections with
  `[0,m-s)` are either fixed ranges or fixed-length windows whose start
  residues are `m-k`, `m-k-s`, `m-s`. No piece depends on `G`.
- The period sum (Sec. 2.4) is exact:
  `(P1+P2)(m+q) - (P1+P2)(m) = sum_c F(c)(p_{c-s}+p_{c+s}+F(c+s))` with
  `F(c) = p_{c+k}-p_c`, and it vanishes as a polynomial by reindexing (I
  re-verified both reindexings; the note's displayed substitutions are
  correct).
- The range `1 <= s <= G-k` is exactly what the proof uses. It does not use
  the non-orbit condition, and the statement is for every `q`-periodic `p`.

**Independent recomputation.** My verifier decides form equality as equality
of canonical multilinear polynomials, with the defect built definitionally
from `n_11(S,s) - n_11(T,s)` (no `C2-DEFECT`, no `E-FIX`). Over the packet's
block-A range (`q <= 4`, `D0 <= 2`, `G` in `[6d+2, 6d+12)`, every `k`,
every `s`) it reproduces exactly the packet's counts: `37140` in-range
comparisons with no failure, `37140` outside of which `18534` are equal,
first outside failure `(2,2,15,2,1,14)` (an orbit `k`, so the first
non-orbit failure is `(3,3,20,1,2,20)`). Over the dind packet's recorded
range (`q <= 4`, `D0 <= 2`, `G` in `[6d+2, 6d+22)`, non-orbit `k`,
`s+q <= G-k`) it reproduces `39791` comparisons with no failure, `53123`
outside of which `28160` are equal, `0` failures with `K-q < s <= K`, and
first failure `(3,3,20,1,2,20)`. Deep: `35656` in range, no failure.

**Sharpness.** At `(q,d,G,k) = (3,3,20,1)`, `K = 19`: `D_19(m) = D_19(m+q)`
exactly, `D_20(m) != D_20(m+q)` (the exact difference has 4 nonzero
monomials), and at `p = 011` the values are `-14` and `-13`. So `s = 20 =
K+1` is really outside the proved range and really fails.

## 3. Item 2: M-IND as a corollary (PASS)

The corollary is `E_s(m+q) - E_s(m) = [D_{s+q}(m+q) - D_{s+q}(m)] -
[D_s(m+q) - D_s(m)]`, and both brackets vanish by Theorem D-IND at lags `s`
and `s+q`. The two applications need `s <= G-k` and `s+q <= G-k`; since
`s >= 1` the second implies the first, so the only condition is
`G >= s+q+k`, exactly M-IND's recorded range. There is no circularity:
Theorem D-IND's proof (Sec. 2) uses only the decomposition and the period
sum, never M-IND or the E-system. The range also matches the recorded
statement in [x10-o3-span-506.md](x10-o3-span-506.md) Sec. 3.3
(`1 <= s <= m-q-1` keeps `s+q < m`, so `D_{s+q}` is defined).

Independent recomputation: `11527` default comparisons inside `G >= s+q+k`
with no failure, `16932` outside of which `5259` differ, first difference
`(2,2,14,1,0,13)`; deep `10526`/`15992`/`5714`, same first. At the first
difference `G = 14 < s+q+k = 13+2+0 = 15`, so it is genuinely outside.

## 4. Item 3: the bridge for `k <= d-q` (PASS with repair R-O3DF-1)

**Every step, independently checked** at each shifted instance
`G' = s+d`, `m' = s+2d`, `s = G' - d`:

1. *G-DIFF-POS at kernel lag `s`.* The imported theorem gives
   `D_{s+q}(m'+q) - D_s(m') = -cut_A`; its hypotheses hold (`m' > 6d` since
   `s > 4d`, and `k <= d-q < d <= s = G'-d`). My verifier checks this
   cross-instance identity definitionally at every bridge instance: no
   failure.
2. *D-IND at lag `s+q`.* `s+q <= G'-k` is exactly `k <= d-q`; my verifier
   checks `D_{s+q}(m'+q) = D_{s+q}(m')` definitionally: no failure.
3. *Conclusion.* `E_s(m') = D_{s+q}(m') - D_s(m') = -cut_A`: checked
   as an exact polynomial identity (`81` instances default, `168` deep).
4. *Transfer.* From the smallest `G0 >= 6d+2` with `G0 ≡ G' (mod q)` up to
   `G'` in steps of `q`, each step is an M-IND step and each intermediate
   satisfies `G >= s+q+k` (checked before every step), ending at
   `E_s(G') = -cut_A`; the final value at `G0` is `-cut_A`: `81`/`168`
   transfers, no failure.

**The side conditions: needed and available.**

- `k <= d-q`: needed. One step past (`k = d-q+1`) the identity already
  fails at `6` of `18` shifted instances in my scan (first
  `(q,d,k,s) = (3,6,4,26)`). Available as a hypothesis of Theorem BRIDGE.
- `s > 4d`: needed for the proof route, because `m' > 6d` is G-DIFF-POS's
  hypothesis. It also makes `L = G'` admissible (`5m' < 6G'` is
  `s > 4d`), which is what the E-system side condition `s <= G'-q-1` uses.
  In my scan the identity itself still held at `s = 4d` (`0` of `18`
  failures), so it is a condition of the proof, not of the truth in the
  scanned range.
- `D0 >= 2`: needed for the E-system range (`d >= q+1`) and for any `k` to
  exist at all (`k <= d-q`); it is a hypothesis of Theorem BRIDGE.

**The R-O3S-3 witness.** `(q,d,k,rho,s) = (3,3,2,1,13)` has `D0 = 1` and
`k = 2 > d-q = 0`, so `s+q <= G'-k` fails (`16 <= 14` is false) and it lies
outside the bridged range. It is **not resolved** by this packet; the bridge
closes `k <= d-q` only. My verifier confirms the span review's facts about
it: `E_13` differs between `G = 16` and `G = 19`, the boundary `E_16(16)` is
`-cut_A`, and `E_13` at `G = 19` is `-cut_A`.

**R-O3DF-1.** Verdict row 8 says "the `M-IND` variant `k <= d-q` of R-O3S-3
is now unconditional". Only its M-IND input is now unconditional: R-O3S-3's
other missing step, the `d`-step periodicity identifying `E_s` with `E_{G'}`
at `m'`, is still not available (it stays COMPUTED in the span note,
R-O3S-2). Theorem BRIDGE is a different route that does not use it. The row
is narrowed accordingly (see Sec. 10).

## 5. Item 4: sharpness (PASS)

At `(q,d,G,k,rho) = (3,3,20,1,2)` (`K = 19`), my own definitional
polynomials give: `D_19(m) = D_19(m+q)` exactly; `D_20(m) != D_20(m+q)`;
at `p = (0,1,1)`, `D_20(m) = -14` and `D_20(m+q) = -13`. The packet's pin
`(3, 3, 20, 1, 2, 20, (0,1,1), -14, -13)` is reproduced exactly.

## 6. Item 5: E-FORCE, ROT-CLS-(1), c = 3 (PASS)

The note does not claim either closed: verdict rows 9 and 10 say OPEN,
Sec. 6 says OPEN, and the header says M-IND "is an independence statement
for the `E_s`, not a non-vanishing statement". `c = 3` is explicitly not
started (row 12, Sec. 6). No statement in the note upgrades
`E-FORCE` for `rho != 0` or `ROT-CLS-(1)` for `h >= 2d`.

## 7. Item 6: scope (PASS)

- O3 stays OPEN, no leaf upgraded, milestone 2 not complete (stated in the
  header, the verdict table, Sec. 6 and the ledger).
- Exactly `eps = 1/20`; no other noise rate is discussed.
- No new axiom, sorry or admit: the branch adds no Lean file, only
  documentation and a Python verifier.
- No claim removed by an earlier audit is reintroduced: I checked the
  target text against the repair lists of the `dind` (R-O3D-1..2), `mind`
  (R-O3M-1..3), `span` (R-O3S-1..5), `ring` (R-O3R-1..6) and `eid`
  (R-O3E-1..3) reviews. In particular it does not repeat the `364/765`
  tally (R-O3M-1), does not call the `(3,3,2,1,13)` witness an `E_s`
  (R-O3M-3), does not claim the `D_s = D_{m-s}` symmetry, does not claim
  `D_{jq} = -j cut_A`, and uses `E-SYSTEM` as unconditional (R-O3RC2-1).
- The M-IND status change from OPEN to PROVED is an intermediate lemma, not
  a leaf; the O3 tree entry `E16` stays `OPEN`.

## 8. Item 7: the verifier (PASS)

**Rerun.** `python3 verify_506_x10_o3_dindfix.py --mutate`:
`OK`, every block pin reproduced (`DEF 9628`, `A (37140, 37140, 18534,
(2,2,15,2,1,14))`, `A0 (39791, 53123, 28160, 0, (3,3,20,1,2,20))`,
`B (8051, 8051)`, `C (11527, 16932, 5259, (2,2,14,1,0,13))`, `D (81, 81)`,
`E (3,3,20,1,2,20,(0,1,1),-14,-13)`), `11/11` mutations caught, exit `0`
(about `252` s on the loaded machine; the note's `167` s is machine-dependent).
The full `--deep` run was killed twice from outside (SIGKILL, no output) on
this shared, loaded machine; every deep block passed when run individually:
`DEF (6487, 43512)`, `A (35656, 35656, 14898, first (2,2,15,2,1,14))`,
`B 13813`, `C (10526, 15992, 5714, first (2,2,14,1,0,13))`, `D (168, 168)`,
`SIDE (32, 12, ...)`, `E`, `W`, `ALG`.

**Counts pinned and asserted.** `13` counted names (`7` blocks times two run
modes, minus `A0_deep` since `A0` always uses the default range) and exactly
`13` `PINS` keys; `pin` returns False on a missing or mismatching entry, so a
silently reduced range fails. My independent verifier reproduces every
default pin (and the deep pins it covers) from a different representation,
so the pins are not self-fulfilling.

**Every block failure is fatal.** By AST: `main` contains exactly one
`ok_all = ok_all and ok` inside the single loop over all seven blocks,
`ok_all = ok_all and caught == total` for the mutations, and
`return 0 if ok_all else 1`.

**Exact parsing, not substring.** The comparisons are tuple/dict equality,
evaluation-vector equality and exact `Fraction` arithmetic; there is no
substring test in any decision.

**Non-vacuity and further mutations.** I loaded mutated copies of the packet
verifier in memory (the committed file was never modified) with pins
disabled on small ranges. The statement-level mutations are caught
semantically: widening the D-IND condition to `s <= K+1` (first in-range
failure), flipping the bridge target sign, and inverting the sharpness
expectations (`s = K` fails / `s = K+1` agrees). Range narrowings
(`A: s < K`, `A0: s+q <= K+1`, `D: k` range, `B`/`C` `s` ranges) and the
`A0` orbit filter are caught only by the pins, which are asserted and fatal;
assertion removals (`A: eq = True`, `B: period check`, `B: invariance check`,
`D: transfer`, `D: redundant side condition`) survive on correct data, as
in every previous audit of this chain -- they are invisible by construction
when the checked fact is true. The side-condition assertion `s+q <= G'-k`
is redundant in the scanned range (it follows from `k <= d-q`), which is why
its removal survives; the bridge identity itself catches the lag mutation.

## 9. Item 8: the gap-map update (PASS)

The O3-dindfix paragraph in [m2-gap-map-506.md](m2-gap-map-506.md) is
accurate on every figure I could recompute (`39791`, the sharpness witness,
`11527`, `81`/`168`, `11/11` mutations), is labelled `UNAUDITED`, and
upgrades no label: the `O3` tree entry `E16` stays `OPEN`, and the paragraph
says O3 stays OPEN and milestone 2 is not complete. It does not repeat any
count from a repaired earlier entry. After this audit an `AUDIT-STATUS` quote
is appended to the entry; it remains an unaudited-packet summary plus an
audit line, not an upgrade of O3. The `23048` deep figure (inherited from the
dind packet's deep scan, whose audit R-O3D-2 pinned it) was not rerun here;
the default `39791` range was reproduced exactly.

## 10. Repairs

- **R-O3DF-1** (note verdict row 8, Sec. 4.2 context). "The `M-IND` variant
  `k <= d-q` of R-O3S-3 is now unconditional" is narrowed: only the M-IND
  input of that variant is now proved; its `d`-step periodicity step is
  still not available (R-O3S-2), and Theorem BRIDGE reaches the interior
  identity by a different route that does not use it. Dated 2026-12-19.

No theorem, finite count or earlier repair is weakened. The D-IND range, the
M-IND corollary, the bridge bound `k <= d-q`, the pins and the sharpness
witness are unchanged.

## 11. Overall

Overall for merge into `optimal-noisy`: **PASS with repair R-O3DF-1.** The
mathematical content is correct and independently reproduced: Theorem D-IND
for `1 <= s <= G-k` (the three-run decomposition, every `R` piece
`G`-independent, the period sum vanishing as a polynomial), M-IND as its
corollary, the kernel-lag bridge `E_s(m') = -cut_A` for `k <= d-q` with its
transfer, and the sharpness witness. Every finite count of the packet
verifier is reproduced by an independent implementation, and the packet
verifier is pinned, fatal-on-failure and non-vacuous. `E-FORCE` for
`rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN; O3 stays OPEN
and no leaf is upgraded; milestone 2 is not complete.
