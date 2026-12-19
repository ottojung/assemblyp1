# Independent audit of `x10-o3-s0-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-19, PASS with repairs R-O3S0-1 to
R-O3S0-6.** The audited packet is [x10-o3-s0-506.md](x10-o3-s0-506.md)
(branch `research/506-s50-o3s0-20261219`, tip `d321dff4`), with its verifier
[verify_506_x10_o3_s0.py](verify_506_x10_o3_s0.py) and the O3 gap-map update.
This review was written on branch `research/506-s50-o3s0audit-20261219`,
based on the packet branch with `origin/optimal-noisy` merged. Issue #506,
milestone 2, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). **O3 stays
OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_s0_audit.py](verify_506_x10_o3_s0_audit.py), written from
scratch for this audit with no code shared with the packet verifier: words are
plain bit masks over the `2m`-circle and the defect is the shift-distance
formula `2 D_s = cut_T(s) - cut_S(s)` (an exact consequence of
`n_11(X,s) = |X| - cut_X(s)/2` for binary `X`), with the definitional ordered
`11`-pair count kept as a cross-check; the packet instead builds `b = Delta ++ e`
as lists and evaluates the `C2-DEFECT` quadratic form. Standard library only,
exact integers, no randomness, no floating point in any decision. Default run:
`OK`, about `8` s; `--deep`: `OK`, about `20` s; peak memory `18.6` MB
(measured), far below `1.5 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Lemma S0-FREE: `S0` is a function of `(q,rho,k)` alone, from M-IND and `L-IND`; no hidden `G`-dependence | **PASS** |
| 2 | Theorem S0-BOUND: `S0 <= 4q ceil((k+q)/q) + q <= 4k + 9q`; arithmetic and derivation from TAIL-CUT | **PASS with repair** R-O3S0-2 |
| 3 | Proposition REMAINDER-UNREACHABLE: at `G-k in [1,q-1]`, `G >= S0+q+k` fails for every `S0 >= 1`; exact remainder | **PASS with repair** R-O3S0-1 |
| 4 | The `k <-> G-k` symmetry: COMPUTED exact (`2699` pairs, `0` asymmetric), NOT proved; count and range | **PASS** |
| 5 | Conjecture Z-G-LOCUS at `L = G` (`1080` cases, `0` exceptions); CONJECTURE label, sample reproduces | **PASS with repair** R-O3S0-4 |
| 6 | Conjecture Z-UNION (`2699` cases, `0` exceptions); label and sample | **PASS** |
| 7 | Theorem LOCUS-ZERO: `locus(gcd(q,k,G-k)) ⊆ Z_L` with `D_s = 0` there; proof | **PASS** |
| 8 | The reversal route refuted exactly; the boundary shift `r = m mod d` | **PASS with repair** R-O3S0-3 |
| 9 | The E-FORCE-without-`S0 = 1` section: exactly what is claimed, no overclaim | **PASS with repair** R-O3S0-6 |
| 10 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, unchanged leaves, `c = 3` not started, no removed claim reintroduced, exactly `eps = 1/20`, no new axiom/sorry/admit | **PASS** |
| 11 | The verifier: rerun; counts pinned and asserted; fatal blocks; exact parsing; not vacuous; further mutations | **PASS with repair** R-O3S0-5 (and caveats) |
| 12 | The gap-map update: accurate, labelled unaudited, upgrades no label | **PASS with repair** R-O3S0-6 |

## 1. Method

- Read the scope lock, the O3 entries of the gap map, the target note and its
  verifier, and the `c = 2` chain at its repaired scope: the `revz`, `limitz`,
  `limit`, `force`, `dindfix`, `mind`, `span`, `ring`, `eid`, `base11` and
  `ROT-CLS-(1)` notes with their reviews (every repair stays in force).
- Re-derived every statement of the target from its definitions, and wrote an
  independent exact verifier that reproduces every finite count of the packet
  (`5056` definitional defect checks, `592`/`1324`/`2699` for the four
  conjecture blocks, `1080` at `L = G`, `2748`/`6414` zeros,
  `0` primitive zeros, `60`/`120` S0 values with maxima `4,7,10,13`, `30`/`45`
  self-pairs, `10`/`62` proper cases, `15` form-sequence comparisons).
- Reran the packet verifier in all three modes and mutated copies of it
  (Sec. 4).

## 2. The note's own verdict table, row by row

| # | Note's row | Audit |
|---|---|---|
| 1 | `S0` independent of `G` and `d` | **confirmed PROVED**, no hidden `G`-dependence (Sec. 3.1) |
| 2 | `S0 <= 4q ceil((k+q)/q)+q <= 4k+9q` | **confirmed PROVED**, arithmetic recomputed (Sec. 3.2) |
| 3 | `G >= S0+q+k` fails at the remainder for every `S0 >= 1` | **confirmed PROVED** (Sec. 3.3) |
| 4 | `locus(g_12) ⊆ Z_L` and `D_s = 0` there | **confirmed PROVED** (Sec. 3.6) |
| 5 | `L = G`: `Z_G = locus(g12)` | **confirmed CONJECTURE**, reproduced `592/1080` (Sec. 3.5) |
| 6 | Every `L`: `Z_L ⊆ locus(g1) ∪ locus(g2)` | **confirmed CONJECTURE**, reproduced `1324/2699` |
| 7 | `D`-system `=` `E`-system at `L = G` | **confirmed COMPUTED** (`592/592`; both equal the locus) |
| 8 | `k <-> G-k` symmetry | **confirmed COMPUTED exact**, not proved; with the self-pair and proper-case breakdown of Sec. 3.4 |
| 9 | Reversal route | **confirmed REFUTED**, witness recomputed (Sec. 3.7) |
| 10 | `E_s` sequences are permutations | **confirmed REFUTED** (`15` comparisons, `0` equal multisets) |
| 11 | E-FORCE/ROT-CLS at `G >= S0+q+k` | **confirmed PROVED with R-O3S0-6**: the range also needs `L >= S0+q+1` (Sec. 3.8) |
| 12 | `E-FORCE` at the remainder | **confirmed OPEN** (no counterexample: `0` primitive zeros) |
| 13 | `ROT-CLS-(1)` for `h >= 2d` | **confirmed OPEN** |
| 14 | `c = 3` | **confirmed NOT STARTED** |
| 15 | O3 / leaves | **confirmed UNCHANGED, O3 OPEN** |

## 3. Mathematical checks

### 3.1 Lemma S0-FREE (item 1)

The proof is correct: `LIMIT-FORCE(q,rho,k,S0)` is a predicate on binary
`q`-periodic words, so its least `S0` is a function of `(q,rho,k)` only. `L_s`
is well defined independently of `G` (M-IND, audited R-O3DF-1) and of `d`
(`L-IND`, audited R-O3L), and `E_s = L_s` at an instance whenever
`s <= G-q-k`. The hidden-`G` check is not vacuous: I recomputed the least
`S0` from the forms at `d in {q,2q,3q}` and at three `G` classes
(`G = 30q+k, 31q+k, 32q+k` adjusted to `rho`) for every `(q,rho,k)`,
`k <= 3q`, `q ∤ k`: `60` cases at `q <= 4` (deep `120` at `q <= 5`), and
`S0` is identical in every case. No bound in terms of `G` can exist, as the
note says.

### 3.2 Theorem S0-BOUND (item 2)

Re-derived exactly. With `d0 = q ceil((q+k)/q)` (the least multiple of `q`
that is `>= q+k`), `D0 = ceil((q+k)/q) >= 2` and `d0 >= q+k`, so TAIL-CUT
(audited R-O3LZ) applies at `s0`, the least `s >= 4d0+1` with
`s = rho (mod q)`: `L_{s0} = -cut_k`. At a primitive `p`, `cut_k(p) = 0` would
make `p` `k`-invariant (`CUT-A-KERNEL`, audited), hence `minperiod(p) | gcd(q,k) < q`,
a contradiction; so `LIMIT-FORCE(q,rho,k,s0)` holds and `S0 <= s0`.
Arithmetic: `d0 <= k+2q-1`, `s0 <= 4d0+q <= 4k+9q-4 < 4k+9q`; checked for
every `q <= 60`, `k <= 6q`, `q ∤ k` (`10620` checks). I also recomputed
`L_{s0} = -cut_k` as an exact evaluation vector at the theorem's own instance
`(d0, G0)` for every `rho`, `k <= 3q`, `q <= 5` (`120` instances), and
`S0 <= s0` from the exact `S0` table. The exact `S0` maxima are `4, 7, 10`
for `q = 2,3,4` and `13` for `q = 5` (deep), as pinned.

**R-O3S0-2.** Sec. 2.4 says "`q = 3`, `k = 8`: bound `51`, exact `1`". The
bound is `51`, but the exact value is `1` only at `rho = 0, 1`; at `rho = 2`
it is `7`. The example is narrowed.

### 3.3 Proposition REMAINDER-UNREACHABLE (item 3)

`t := G-k in [1,q-1]` gives `G-q-k = t-q <= -1`, so `G < q+k <= S0+q+k` for
every `S0 >= 1`; exact (`168` `(q,rho,t)` cases at `q <= 8`, checked against a
`S0`-range up to `4q`). `k = G-q` has `q | G-k` and is an orbit.

**R-O3S0-1.** The note continues "so the non-orbit remainder is exactly
`k in [G-q+1, G-1]`, i.e. `G-k in [1,q-1]` with `q ∤ (G-k)`". The second
description is missing `q ∤ k`: at `q = 3`, `G = 22`, `k = 21` is an orbit
(`q | k`) inside `[G-q+1, G-1]`. The exact set is
`{k in [G-q+1, G-1] : q ∤ k} = {G-t : t in [1,q-1]} \ {rho}` (for `rho != 0`),
which I checked as a set equality in every case. The note is narrowed.

### 3.4 The `k <-> G-k` symmetry (item 4)

The statement is labelled **COMPUTED exact, not proved**, which is correct.
My engine reproduces the packet's counts exactly: `1324` pairs with `0`
asymmetric (default) and `2699` pairs with `0` asymmetric (deep), over
`q <= 6`, `D0 <= 2`, every `rho`, every non-orbit `k`, every admissible `L`.
The range is the packet's family (`G` the least value `>= 6d+2` in the class
`rho`, `L` from the least admissible value to `G`).

Two qualifications, recorded but not repairs (the statement is true as
written): `30` default / `45` deep of the "pairs" are the self-paired
`k = G-k`, which are trivial; and `Z(k)` equals the full `locus(g12)` in all
but `10` default / `62` deep pairs, where the symmetry is then automatic from
the symmetry of `g12`. The `10`/`62` proper pairs are the actual content of
the check. No proof is claimed, and none was found here: the reversal route
is refuted (Sec. 3.7).

### 3.5 Conjectures Z-G-LOCUS and Z-UNION (items 5, 6)

Both are labelled **CONJECTURE (COMPUTED exact)** in the verdict table and in
their section headings, and are never used as proved. Reproduced exactly with
the independent engine: at `L = G`, `592/592` (default) and `1080/1080`
(deep) cases have `Z_G = locus(g12)`; at every `L`, `1324/1324` and
`2699/2699` cases have `Z_L ⊆ locus(g1) ∪ locus(g2)`. `Z-UNION` is not used
anywhere in a proof.

**R-O3S0-4.** Sec. 3.2 says "In particular `Z_G` contains no primitive word
there (the verifier counts `6414` zeros and `0` primitive)". The `6414` is
the total over all `L` in the deep scan; at `L = G` the count is `2476`
(`1224` at `q <= 5`), all non-primitive. The sentence is narrowed.

### 3.6 Theorem LOCUS-ZERO (item 7)

The proof is correct, checked line by line. `g12 = gcd(q,k,G-k)` divides
`G = (G-k)+k` and `q`, hence `rho = G mod q`; so `Delta_a = p_{a+rho} - p_a = 0`
for every `a`. For `z = rot_k(P)`: if `t+k < G`, `z_t = w_{t+k} = p_{t+k} = p_t`;
if `t+k >= G`, `z_t = w_{t+k-G} = p_{t+k-G} = p_{t-(G-k)} = p_t`; in both cases
`P_t = p_t`, so `z = P`. For `j < d`,
`b_j = v_j - w_j = w_{G+j} - w_j = p_{j+rho} - p_j = 0`; for `j >= d`,
`b_j = z_{j-d} - w_j = P_{j-d} - p_j = p_{j-d} - p_j = 0` because `q | d`.
Then `Q_s = 0` and the linear term is `0`, so `D_s = 0`.

Independently: for every `q <= 6` (deep; `q <= 5` default), `D0 <= 2`,
`rho`, non-orbit `k` and `p in locus(g12)` (`1224` default / `2476` deep
checks), I verified `g12 | G`, `g12 | rho`, `z == P`, `b == 0` and
`D_s = 0` for every `1 <= s < m`. I also verified the converses
`{p : b = 0} = locus(g12)` and `{p : all D_s = 0, 1 <= s <= G-1} = locus(g12)`
in all `592` default `L = G` cases, which is what Sec. 3.4's "the conjecture
is exactly `E`-system forces `b = 0`" needs.

### 3.7 The reversal route (item 8)

The pinned witness is exact: at `q = 3`, `d = 3`, `G = 22`, `k = 2`,
`p = 100` (`p_0 = 1`), `s = 1`, one has `E_1^(k)(p) = -2` while
`E_1^(G-k)(rev p) = -1` with `rev p = 001` (`p = 4`). Also `r = m mod d = 25 mod 3 = 1`.

**R-O3S0-3.** The note says `rev(w)` is "shifted by `c = d - r + 1`". The
correct shift is `c ≡ -r (mod d)` (i.e. `d-r` for `r > 0`, `0` at `r = 0`):
`rev(w) = rev(u[:r]) rev(u)^a = rev(u)^infty[d-r : d-r+m]`. I checked this
exhaustively for every `d <= 8`, `m in [d,d+8)` and every `u in {0,1}^d`
(`4080` cases): `c = -r` works in all `4080`, `c = d-r+1` only in `128`
degenerate cases (constant `u`, or `d = 1`). The note is narrowed.

The rest of the explanation is confirmed: `r = 0` (i.e. `d | m`) implies
`rho = 0` (checked for `q <= 7`, `d <= 8q`, `G <= 8q`), but `rho = 0` does not
imply `d | m` (e.g. `q = 2`, `d = 4`, `G = 2`, `r = 2`); and at `r = 0` the
reversal identity `E_s^(k)(p) = E_s^(G-k)(rev p)` holds in `2208` checks
(`q = 2,3`, every `p`, `k`, `s` in range), so "at `r = 0` it does work" is
supported.

### 3.8 The E-FORCE-without-`S0 = 1` section (item 9)

Corollary E-FORCE-TAIL is a correct instantiation: `S_TAIL = 4d0+q >= s0 >= S0`
by S0-BOUND, so `LIMIT-FORCE(q,rho,k,S_TAIL)` holds; with `L >= S_TAIL+q+1`
and `G >= S_TAIL+q+k` the side conditions `S0 <= L-q-1` and `G >= S0+q+k` of
LIMIT-REDUCTION hold, and EFORCE-ROTCLS gives `ROT-CLS-(1)` (its side
condition `L-q-1 >= 1` is automatic here since `S_TAIL >= 9q`). I checked
`S0 <= S_TAIL` for every `(q,rho,k)`, `k <= 3q`, `q <= 5` (`120` cases).

The range is non-vacuous with `k > d-q`: e.g. `q = 2`, `d = 12`, `G = 74`,
`L = 72`, `k = 11` has `S_TAIL = 58`, `L >= 61`, `G >= 71`, `k > d-q = 10`,
and an admissible instance. I scanned `15` such instances at `q = 2,3`,
`D0 in {6,7,8}` directly over every primitive `p`: `0` E-system zeros and `0`
lag-valid `rot_k(P)`, so the corollary's conclusion holds there. It does not
reach the remainder: `G-k = t <= q-1 < S_TAIL+q`.

**R-O3S0-6.** The note's Sec. 5.1 sentence "at `G-k in [1,q-1]` the condition
`G >= S_TAIL+q+k` is `G-k >= S_TAIL+q`, i.e. `1 <= t` but `S_TAIL+q >= q+...`"
is garbled; the exact statement is `t >= S_TAIL+q`, impossible for
`t <= q-1`. The verdict row 11 ("at `G >= S0+q+k`") and the gap-map entry
("at `G >= S_TAIL+q+k`") also omit the required `L >= S_TAIL+q+1`; both are
corrected here and in the map.

The section does not overclaim otherwise: it calls the result a "second
unconditional range", keeps the remainder OPEN, and explicitly records that
it never uses `LIMIT-FORCE(1)` (false, R-O3RZ-1).

### 3.9 Scope (item 10)

Confirmed by reading the note and the exact text checks of the audit
verifier: O3 is OPEN, no leaf is upgraded, milestone 2 is not complete,
`E-FORCE` at the remainder and `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` are OPEN
(rows 12-13), `c = 3` is NOT STARTED (row 14), exactly `eps = 1/20` is used,
and there is no axiom, sorry or admit. No claim removed by an earlier audit is
reintroduced: `LIMIT-FORCE(1)` is explicitly recorded as false (R-O3RZ-1), the
`S0`-conditioned form of the reduction is used, and the fixed-instance span
obstruction (R-O3S-5) is recorded and not retried.

## 4. The verifier (item 11)

Rerun on this machine: default `OK` in `10.4` s, `--deep` `OK` in `40.6` s,
`--mutate` `OK` with `7/7` caught; peak memory `12.9` MB. The packet's note
says about `12` s / `37` s, a few MB. Every block result is fatal in `main`
(`check` raises, `main` is wrapped and returns nonzero), all checks are exact
integer equalities (no substring parsing), and the blocks are non-vacuous:
my independent engine reproduces every count, including the whole deep scan.

The mutation findings (`23` further mutations on copies; `7` caught, `16`
survived):

- **Not pinned (repair R-O3S0-5).** In `--deep`, the `B-E` counts are printed
  but not asserted: replacing `qmax = 6 if deep else 5` by `qmax = 5` still
  prints `OK`. The all-`L` zero count is never pinned: extending the `E`
  range by one form changes the zero total (at `q = 4`, `d = 4`, `G = 29`,
  `k = 2`, `L = 28` the zero set shrinks from `{0,5,10,15}` to `{0,15}`) and
  still prints `OK`. The `I` comparison length `S` is not pinned either:
  narrowing `min(3q, G-q)` to `min(2q, G-q)` keeps both pinned counts.
- **Check removals.** The definitional `A` check replaced by a tautology, and
  the first `F` check deleted, both survive (the counts are unchanged).
- **Indistinguishable weakenings.** `Z == locus` to `Z <= locus`; the union
  check, the inclusion check and the symmetry check to `True`;
  `Dset == locus` to `Dset <= locus`; the `b = 0` half of B2 dropped; the
  `S0` bound weakened by `q`; the `H` witness to `lhs != rhs`; the second
  `F` check restricted to `S0 = 1`; the `G` bound to `8q`. Each is
  equivalent to the original on the scanned data (the strict statements hold
  everywhere in range), so no pin can distinguish it.
- **The `E` sign.** Replacing `if c - a != 0` by `if c + a != 0` survives:
  on the whole default family the two predicates have the same zero sets
  (`1324` cases, `0` differ), so no count changes. The packet's own mutation
  `m1` catches the sign only by comparing against the definitional pair
  count at one point.
- **Caught.** The primitive filter changed to `minperiod == 1` (the `B`
  primitive-zero assertion), the `A`/`G` ranges narrowed (pins), `g12` to
  `g1`, the family `G` shifted, `lmin` one larger, the `S0` primitive filter
  dropped. The packet's own `7/7` are also caught.

So the verifier's claim "every reported count is asserted against a pinned
table" is false as stated; it is narrowed in the note. All surviving
mutations are either unpinned quantities or weakenings that are logically
indistinguishable on the scanned range, not a silently reduced *pinned*
range.

## 5. Repairs applied

- **R-O3S0-1** (Sec. 2.3): the exact remainder set also needs `q ∤ k`.
- **R-O3S0-2** (Sec. 2.4): the `q = 3`, `k = 8` example is `1` only at
  `rho = 0, 1` (`7` at `rho = 2`).
- **R-O3S0-3** (Sec. 4.2): the reversal boundary shift is `c ≡ -r (mod d)`,
  not `d-r+1`.
- **R-O3S0-4** (Sec. 3.2): the `6414` zeros are the all-`L` total; `2476` at
  `L = G` in the deep scan.
- **R-O3S0-5** (Sec. 7): the `--deep` `B-E` counts and the all-`L` zero count
  are printed, not pinned.
- **R-O3S0-6** (Sec. 5.1, verdict row 11, gap map): Corollary E-FORCE-TAIL
  also requires `L >= S_TAIL+q+1`, and the remainder sentence is made exact.

None of the repairs weakens a theorem or a finite count.

## 6. Gap map (item 12)

The O3-s0 entry states the counts I reproduce, is labelled `UNAUDITED`, and
upgrades no label (`E16` stays `OPEN`; O3 stays `OPEN`). The only inaccuracy
is the missing `L >= S_TAIL+q+1` in the E-FORCE-TAIL range (R-O3S0-6). An
audit paragraph and the `AUDIT-STATUS` below are appended to the entry.

## 7. AUDIT-STATUS (appended to the O3 gap-map entry)

AUDIT-STATUS: <<item 1 **PASS** (S0-FREE re-derived: `LIMIT-FORCE` is a predicate on `q`-periodic words, so the least `S0` is a function of `(q,rho,k)`; independently, `S0` is identical over `d in {q,2q,3q}` and three `G` classes in `60` default / `120` deep cases, with `E_s = L_s` asserted for every `s <= G-q-k`; no hidden `G`-dependence); item 2 **PASS with repair** R-O3S0-2 (S0-BOUND re-derived from the audited TAIL-CUT at `d0 = q ceil((q+k)/q)`, `s0` the least `s >= 4d0+1` with `s = rho (mod q)`: `L_{s0} = -cut_k` reproduced exactly in `120` cases at `q <= 5`, `S0 <= s0` at `q <= 5` with maxima `4,7,10,13`, and `4d0+q <= 4k+9q-4 < 4k+9q`; the `q = 3`, `k = 8` example is `1` only at `rho = 0,1` and `7` at `rho = 2`); item 3 **PASS with repair** R-O3S0-1 (REMAINDER-UNREACHABLE is exact: `G-q-k = t-q <= -1`, so no `S0 >= 1` satisfies `G >= S0+q+k`, and `k = G-q` is an orbit; but the exact remainder set also needs `q ∤ k`: `k in [G-q+1,G-1]` with `q ∤ k`, equivalently `G-k in [1,q-1]` and `q ∤ k`, since at `q = 3`, `G = 22` the word `k = 21` is an orbit in the range); item 4 **PASS** (the symmetry is exactly COMPUTED, not proved: the packet's `1324` default / `2699` deep `(k,G-k)` pairs are reproduced with `0` asymmetric; `30`/`45` are self-pairs `k = G-k`, and `10`/`62` pairs have `Z` a proper subset of `locus(g12)` -- the other equalities are between identical locus sets -- so the label COMPUTED is right and the evidence is thin but non-vacuous); item 5 **PASS with repair** R-O3S0-4 (Z-G-LOCUS is labelled a CONJECTURE and reproduced: `592/592` default, `1080/1080` deep at `L = G`; but the `6414` zeros quoted as evidence for `Z_G` are the all-`L` total: `Z_G` has `1224` default / `2476` deep zeros, all non-primitive); item 6 **PASS** (Z-UNION is labelled a CONJECTURE and reproduced exactly: `1324/1324` default, `2699/2699` deep; it is never used as proved); item 7 **PASS** (LOCUS-ZERO re-derived line by line: `g12 | G` and `g12 | rho`, so `Delta = 0`, `z = rot_k(P) = P` by the two shifts, `b = 0` from `q | d`, hence `D_s = 0`; independently `1224`/`2476` (case, locus word) checks with `z = P`, `b = 0`, every `D_s = 0`, and the converses `{b = 0} = locus(g12)` and the full `D`-system `= locus` in `592` cases); item 8 **PASS with repair** R-O3S0-3 (the witness is exact: at `q = 3`, `d = 3`, `G = 22`, `k = 2`, `p = 100`, `s = 1`, `E_1 = -2` at `k` and `-1` at `G-k` on `rev p = 001`; `r = m mod d = 1`, and `rev(w)` is the prefix of `rev(u)^infty` shifted by `c ≡ -r (mod d)`, verified in `4080` cases, while `d-r+1` works only in `128` degenerate cases; `d | m` implies `rho = 0` but not conversely, and at `r = 0` the reversal identity holds in `2208` checks); item 9 **PASS with repair** R-O3S0-6 (E-FORCE-TAIL is a correct consequence of S0-BOUND, LIMIT-REDUCTION and EFORCE-ROTCLS; `S0 <= S_TAIL` in `120` cases; the range is non-vacuous with `k > d-q` (e.g. `q = 2`, `d = 12`, `G = 74`, `L = 72`, `k = 11`) and `15` in-range instances were scanned directly for E-FORCE and ROT-CLS with `0` failures; it does not reach the remainder; the Corollary also needs `L >= S_TAIL+q+1`, missing in the verdict row and the gap map); item 10 **PASS** (`O3` OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit; `E-FORCE` at the remainder and `ROT-CLS-(1)` for `h >= 2d` stay OPEN, `c = 3` not started; no removed claim reintroduced -- `LIMIT-FORCE(1)` is explicitly recorded false (R-O3RZ-1) and R-O3S-5 is recorded); item 11 **PASS with repair** R-O3S0-5 (packet verifier rerun: default `OK` in `10.4` s, `--deep` `OK` in `40.6` s, `--mutate` `7/7` caught, `12.9` MB peak; every default count is pinned or asserted except the all-`L` zero count, but the `--deep` `B-E` counts and the all-`L` zero count are NOT asserted: narrowing the deep range to `q <= 5` still prints `OK`, and extending the `E` range by one form changes the zero count without failing; of `23` further mutations, `7` are caught and `16` survive, all either check removals, mutations indistinguishable on the scanned range (including the `E` sign, whose zero sets coincide there), or changes to unpinned counts); item 12 **PASS with repair** R-O3S0-6 (the O3-s0 entry states the reproduced counts, is labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN`; the E-FORCE-TAIL range needs `L >= S_TAIL+q+1`, and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

## 8. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3, `c = 2`,
`q ∤ m`: independently audit the O3-s0 packet -- the `S0` bound, the
remainder `G-k in [1,q-1]`, and the `k <-> G-k` symmetry -- together with its
verifier and gap-map entry.

**Result.** PASS with repairs R-O3S0-1 to R-O3S0-6. Lemma S0-FREE, Theorem
S0-BOUND, Proposition REMAINDER-UNREACHABLE, Theorem LOCUS-ZERO and Corollary
E-FORCE-TAIL are confirmed; the four computed conjectures (Z-G-LOCUS `1080/1080`,
Z-UNION `2699/2699`, the symmetry `2699` pairs `0` asymmetric, `0` primitive
zeros of `6414`) are reproduced exactly by an independent engine and stay
CONJECTURES; the reversal route is exactly refuted. Six statements are
narrowed (exact remainder set, a `q = 3` example, the reversal shift,
the attribution of `6414`, the pinned-count claim, and the `L` condition of
E-FORCE-TAIL). No theorem or finite count is weakened.

**Epistemic class.** Analytical audit with an independent exact computation.
The independent verifier is a different engine (bit-mask shift distance vs
the packet's list-based quadratic form) and shares no code with the packet
verifier. `O3` stays OPEN.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; the audited `c = 2`
chain at its repaired scope; exact arithmetic; binary `q`-periodic words in
the finite sections.

**Evidence.** [verify_506_x10_o3_s0_audit.py](verify_506_x10_o3_s0_audit.py)
(default `OK`, `--deep` `OK`, `18.6` MB peak) reproducing every packet count,
the mutation runs of Sec. 4, and the repaired note.

**Failed approaches.** None retried: the span route stays refuted (R-O3S-5),
the reversal route stays refuted, and no new proof of the symmetry or of
Z-G-LOCUS was attempted here. The audit found no counterexample to any
computed conjecture.

**Recommended next packet.** (i) Prove `Z_G ⊆ locus(g12)` (equivalently the
`E`-system at `L = G` forces `b = 0`), e.g. by an explicit ideal membership
`cut_{g12} in (E_s) + (p_i^2 - p_i)`; (ii) then the symmetry at `L = G`, and
`Z-UNION` for `L < G`; (iii) pin the deep `B-E` and zero counts in the packet
verifier; (iv) only then `c = 3`.

**Branch and commit.** `research/506-s50-o3s0audit-20261219`, based on the
packet branch `d321dff4` with `origin/optimal-noisy` merged; this review, the
audit verifier, the repaired note and the O3 gap-map `AUDIT-STATUS` are
committed there (signed commit, `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3S0-1 to R-O3S0-6 (applied on this audit branch); O3 stays OPEN.**
