# Independent audit of `x10-o3-revz-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-19, PASS with repairs R-O3RZ-1 and
R-O3RZ-2.** The audited packet is [x10-o3-revz-506.md](x10-o3-revz-506.md)
(branch `research/506-s50-o3revz-20261219`, tip `a67aaeaf`), with its
verifier [verify_506_x10_o3_revz.py](verify_506_x10_o3_revz.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3revzaudit-20261219`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The chain this packet builds on was previously audited: `x10-o3-limitz-506.md`
(R-O3LZ-1..4), `x10-o3-limit-506.md` (R-O3L-1..6), `x10-o3-force-506.md`
(R-O3F-1..4), `x10-o3-dindfix-506.md` (R-O3DF-1), `x10-o3-mind-506.md`
(R-O3M-1..3), `x10-o3-span-506.md` (R-O3S-1..5), `x10-o3-ring-506.md`
(R-O3R-1..6), `x10-o3-eid-506.md` (R-O3E-1..3), `x10-o3-base11-506.md`
(R-O3B11-1..3), the base chain `base6..10`, the `ROT-CLS-(1)` chain
`rotcls..rotcls5` and the `c = 2` reduction `x10-o3-c2-506.md` (R-O3C2-1..7).
**All repairs stay in force.**

The independent verifier is
[verify_506_x10_o3_revz_audit.py](verify_506_x10_o3_revz_audit.py), written
**from scratch for this audit with no code shared with the packet verifier**.
Its engine is independent of the packet's: binary words are bitmasks, the
`c = 2` defect is the difference of ordered circular pair counts of `1`s
(exact bit rotation and `int.bit_count`), and quadratic forms are compared
through their canonical multilinear coefficient vectors (exact integer
Moebius inversion over the cube), never pointwise against the packet's own
formulas. Standard library only, exact integers, no randomness, no floating
point in any decision; every block count is pinned and asserted, and every
failure is fatal. Default run `OK` (`571577` checks) in about `30` s,
`--mutate` `OK` (`571584` checks, `6/6` caught) in about `35` s, peak memory
`15.2` MB (`RUSAGE_CHILDREN` maxrss), far below `1.5` GB.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The defect split at `d = q` for `1 <= s <= G-k` and Lemma START-JUNCTION | **PASS** |
| 2 | Lemma END-JUNCTION (locus, `g`-periodic bracket) | **PASS** |
| 3 | Theorem DEFECT-LOCUS and the exact window | **PASS** |
| 4 | Theorem REV-Z | **PASS** |
| 5 | Theorem LIMIT-Z with the audited containment | **PASS** |
| 6 | Corollary E-FORCE-ALL via LIMIT-REDUCTION with `S0 = 1` | **PASS with repair** R-O3RZ-1 |
| 7 | Corollary ROTCLS-ALL via EFORCE-ROTCLS, every `h >= 2d` | **PASS with repair** R-O3RZ-2 |
| 8 | The exact remainder `G-k in [1,q-1]` stays OPEN | **PASS** |
| 9 | Scope (`c = 3`, O3, leaves, milestone, `eps`, no axiom/sorry/admit) | **PASS** |
| 10 | The verifier (rerun, pins, fatality, exactness, non-vacuity, mutations) | **PASS** |
| 11 | The gap-map update | **PASS with repair** (R-O3RZ-1/2 propagated; audit status appended) |

AUDIT-STATUS: <<item 1 **PASS** (the split at `d = q` re-derived from `C2-DEFECT`: the run structure `b_j = B(j)` on `[0,q)`, `0` on `[q,m-k)`, `-B(-r)` at `m-r`, the slip identities `w_{(j-s) mod m} = p_{j-s} + [j<s]B(j-s)` and its `j+s` twin, `Q_s` split into start-start / end-end / cross with the cross pairs absent exactly for `s <= G-k`, and the `R_t1`/`R_t2` signs; verified with an independent engine at `15644` split instances, every piece against the definitional pair count; Lemma START-JUNCTION re-derived (`P(-s) = P(s)`, the two `B-B` sums are `P(s)`) and checked as an identity of forms for `q <= 8`, every `rho`, `s <= 3q`); item 2 **PASS** (Lemma END-JUNCTION re-derived: at the locus `p` and `B` are `g`-periodic, so each `r`-sum is `K = k/g` times one period, the two `P` terms cancel, and the remainder is the `g`-periodic bracket, zero by the same `S'-symmetry` argument; the bracket identity is checked as a form for `g <= 8`, and the off-locus witness `(q,k,rho,s,p) = (2,1,1,1,01)` reads `1`); item 3 **PASS** (Theorem DEFECT-LOCUS follows from items 1-2; the window `1 <= s <= G-k` is exactly the range the proof covers and is sharp: at `q = 2`, `k = 2`, `rho = 1`, `G = 13`, `p = 10`, `D_12 = 1` while every `s <= G-k = 11` vanishes; independently `109692` in-window evaluations plus `126` edge evaluations at `k in {G-1,G-2}`); item 4 **PASS** (Theorem REV-Z: for `G >= s+q+k` both `s` and `s+q` lie in the window, so `D_s = D_{s+q} = 0` and `E_s = L_s` by the audited `L-IND`; no periodicity, closed form or translation invariance is used; independently `12128` definitional evaluations at the least admissible `G`); item 5 **PASS** (Theorem LIMIT-Z: reverse inclusion is REV-Z, containment is the audited Corollary LIMIT-CONTAIN for `q ∤ k` and trivial for `q | k`, `g = q`; the scopes are compatible -- REV-Z needs no admissibility, LIMIT-CONTAIN needs `d >= q+k` which exists because `L_s` is `d`-free -- and no range condition is dropped); item 6 **PASS with repair** R-O3RZ-1 (the arithmetic `S0 = 1 <= L-q-1` is automatic since `q <= d <= h = m-L` gives `L-q-1 >= 2m/3-1 >= 1`, and `G >= q+k+1` is exactly `G >= S0+q+k` at `S0 = 1`; but `LIMIT-FORCE(q,rho,k,1)` is **FALSE**: at `q = 4`, `rho = 2`, `k = 1`, `p = 0011` (primitive, `k` non-orbit) one has `L_1(p) = 0`, and `(q,d,G,L) = (4,8,46,46)` is admissible and inside the claimed range; the audited TAIL-CUT certificate does not always fit either: at `q = 4`, `rho = 2`, `k = 29`, `G = 46` it needs `S0 = 146 > 13 = G-q-k`; the corollary is narrowed to the `S0`-conditioned statement, and its conclusion, while it held in every direct scan here, is not proved); item 7 **PASS with repair** R-O3RZ-2 (ROTCLS-ALL is derived from E-FORCE-ALL through the audited EFORCE-ROTCLS, so R-O3RZ-1 invalidates it; `h = m-L` is fixed at an instance, so the claim is a family statement over admissible `L`, and the `h >= 2d` part is not established; a direct scan of `34` `h >= 2d` instances with `320` primitive points found `0` E-system zeros and `0` lag-valid words); item 8 **PASS** (the note keeps `k in [G-q+1, G-1]`, `G-k in [1,q-1]`, OPEN: `k = G-q` is an orbit, LIMIT-REDUCTION has no positive `S0` there, E-FORCE-K does not reach it, the `k <-> G-k` symmetry is only computed and the fixed-instance span fails for `k` near `G` (R-O3S-5); no claim is made there); item 9 **PASS** (`c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom/sorry/admit, no repaired claim reintroduced -- the `d`-step periodicity, the per-piece proof, the strong containment and the fixed-instance span all stay removed or unused); item 10 **PASS** (packet verifier rerun: default `OK` `928261`, `--mutate` `OK` `928270` with `8/8` caught, about `15` s, `14.5` MB; every count is an `expect` against `PINS`, `check` raises and `main` returns nonzero, all decisions are exact equalities with no substring test; non-vacuous: the independent engine reproduces Block B `357984`, checks the Block C bracket as a form identity in the same `408` cases the packet evaluates at `52212` points, and reproduces the whole Block G family `1553` instances / `32910` primitive words / `0` E-system zeros / `0` lag-valid; further mutations on copies: every semantic mutation is caught (`G` E-range and lag-range narrowed, primitive filter dropped, `E` sign flipped, `D` window narrowed, `E`/`A`/`C` ranges narrowed, `B` locus filter dropped, `F` prefix cut, `L1` range, `L2` quadratic term, `least_G` one step down), and only removals or weakenings of checks survive, as in every verifier of this chain); item 11 **PASS with repair** (the O3 paragraph is accurate on the reproduced figures, was labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN` and O3 stays `OPEN`; R-O3RZ-1 and R-O3RZ-2 are propagated and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

## 1. Method

- Read the scope lock, the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md), the target note and verifier, and
  the `c = 2` chain at its repaired scope: `limit` (R-O3L-1..6),
  `force` (R-O3F-1..4), `dindfix` (R-O3DF-1), `mind` (R-O3M-1..3),
  `span` (R-O3S-1..5), `ring` (R-O3R-1..6), `limitz` (R-O3LZ-1..4), `c2`
  (R-O3C2-1..7), `eid`, `base11` and the `ROT-CLS-(1)` chain.
- Re-derived every lemma from the definitions (`C2-DEFECT`, the run
  structure of `b`, the slip identities, the two junction identities, the
  `K`-fold reduction over `Z_g`) by hand, then checked each conclusion
  exactly with a from-scratch engine.
- Wrote the independent audit verifier from scratch (bitmask pair counts,
  Moebius form coefficients) and reran it in default and `--mutate` modes.
- Reran the packet verifier in default and `--mutate` modes, and probed
  copies with further statement-level mutations (the committed file was
  never modified; the copies live under `scratch/`, which is not committed).
- Ran the gap-map verifier and the research-docs checker before and after
  the gap-map edit.

## 2. Items 1-3: the split and the two junction lemmas

**The split (Sec. 2.1).** Correct as written. At `d = q`, `G = rho (mod q)`
and `m = G+q`:

- `b_j = A_j - w_j` has `b_j = B(j)` for `j < q` (`v_j = p_{G+j} = p_{j+rho}`),
  `b_j = 0` for `q <= j < m-k` (`t+k < G` on the middle run, so
  `z_t = p_{t+k} = p_t` by `k`-invariance), and `b_{m-r} = -B(-r)` for
  `1 <= r <= k` (`z_t = p_{t+k-G} = p_{t-rho} = p_t + B(t-rho)`).
- The slip identities `w_{(j-s) mod m} = p_{j-s} + [j<s]B(j-s)` and
  `w_{(j+s) mod m} = p_{j+s} - [j+s>=m]B(j+s-rho)` use `m = rho (mod q)`.
- `Q_s` splits into start-start (only `s < q`), end-end (only `s < k`) and
  cross pairs; a cross pair needs `j < q` and `j+s >= m-k`, i.e.
  `s >= G-k+1`, so it is absent in the window. The `R_t1` slip is
  `sum_{j<min(s,q)} B(j)B(j-s)`, and `R_t2` plus the end-end pairs is
  `sum_{r=1}^k B(-r)B(s-r)`.

**Lemma START-JUNCTION.** Correct, and it holds for every `p` (no locus):
with `P(s) := sum_j B(j)B(j+s)` (even by reindexing) the two `B-B` sums are
`P(s)` for every `s`, and `sum_j B(j)(p_{j-s}+p_{j+s}) = S(s+rho)+S(s-rho)-2S(s)`
while `P(s) = 2S(s)-S(s-rho)-S(s+rho)`. Checked as an identity of forms (not
only at samples) for `q <= 8`, every `rho`, `s <= 3q`: `609` cases, zero.

**Lemma END-JUNCTION.** Correct. At the locus `p_{i+k} = p_i`, hence `p` is
`g`-periodic and `B(a) = p_{a+rho}-p_a` is `g`-periodic; every summand of the
`r`-sums is `g`-periodic, so each sum is `K = k/g` times one period. With
`S'(t) := sum_{a<g} p_a p_{a+t}` the linear part is
`-K(S'(s+rho)+S'(s-rho)-2S'(s))` and the quadratic part is
`-K(2S'(s)-S'(s-rho)-S'(s+rho))`. The bracket is the same identity at `g`,
checked exactly as a form for `g <= 8`, every `rho`, `s <= 2g` (`408`
cases). The locus hypothesis is essential: at `q = 2`, `k = 1`, `rho = 1`,
`s = 1`, `p = 01` the end junction reads `1`.

**Theorem DEFECT-LOCUS.** Follows from the split plus the two lemmas. The
window `1 <= s <= G-k` is exactly what the split covers (cross pairs) and
what the lemmas need (no further condition), and it is sharp: at `q = 2`,
`k = 2`, `rho = 1`, `G = 13`, `p = 10`, `D_{G-k+1} = D_12 = 1`. My engine
checked `109692` in-window evaluations at `q <= 6`, `k <= 3q`, `G = rho+5q`
and `rho+6q`, plus `126` edge evaluations at `k in {G-1, G-2}`.

## 3. Item 4: Theorem REV-Z

Correct. For fixed `s`, choose `G = rho (mod q)` with `G >= s+q+k`; then
`s` and `s+q` are both in `[1, G-k]`, so DEFECT-LOCUS at `d = q` gives
`D_s = D_{s+q} = 0`, i.e. `E_s = 0`, and Corollary `L-IND` (audited) gives
`L_s = E_s`. The note's remark that no periodicity, closed form or
translation invariance is used is correct. Independent definitional check:
`12128` evaluations of `L_s` at the least admissible `G`, `q <= 5`,
`k <= 2q`, every `rho`, `s <= 4q`, every locus word: zero.

## 4. Item 5: Theorem LIMIT-Z

Correct. The two inclusions are proved at compatible scopes:

- `locus <= zero set`: REV-Z, no admissibility needed, every `s >= 1`.
- `zero set <= locus`: for `q ∤ k`, Corollary LIMIT-CONTAIN (audited,
  R-O3LZ): `L_{S0} = -cut_k` at the tail `S0 <= 4d+q` with `d >= q+k`
  (exists since `k >= 1`), and Lemma CUT-A-KERNEL; for `q | k`, `g = q` and
  the locus is all of `{0,1}^q`.

No range condition is dropped: `k >= 1` gives `d >= q+k`; the containment
needs no instance data because `L_s` is `d`-free (R-O3L). My Block F checked
at `q <= 4` that the zero set of `L_1..L_{S0}` at the tail index is exactly
the locus (`360` word cases, `68` zeros, no primitive zero), which is the
containment non-vacuously in range.

## 5. Items 6-7: E-FORCE-ALL and ROTCLS-ALL (R-O3RZ-1, R-O3RZ-2)

**R-O3RZ-1 (E-FORCE-ALL).** The arithmetic of the reduction is right:
`S0 = 1 <= L-q-1` is automatic in the two-arc regime (`q <= d <= h = m-L`
gives `L-q-1 >= 2L-m-1 > 2m/3-1 >= 1`), and `G >= q+k+1` is exactly
`G >= S0+q+k`. The defect is the missing hypothesis: `LIMIT-FORCE(q,rho,k,1)`.
Theorem LIMIT-Z bounds the zero set of *all* `L_s`, not of `L_1`, so it gives
no bound on the least `S0`, and `LIMIT-FORCE(...,1)` is false in general:

```
q = 4, rho = 2, k = 1, p = 0011 (primitive, k non-orbit), L_1(p) = 0,
instance (q,d,G,L) = (4,8,46,46): 5m = 270 < 276 = 6L, L <= G, G >= q+k+1.
```

The instance is admissible and inside the corollary's range, and `p` is not
an `E`-system zero there (`E_2 != 0`), so this is a failure of the proof, not
a counterexample to the conclusion. The audited certificate can also miss
the range: at `q = 4`, `rho = 2`, `k = 29`, `G = 46` (`G >= q+k+1`) the
TAIL-CUT `S0` is `146` while `G-q-k = 13`. The corollary stands only in the
`S0`-conditioned form: if `LIMIT-FORCE(q,rho,k,S0)` holds for some
`S0 <= min(L-q-1, G-q-k)`, then `E-FORCE` holds (LIMIT-REDUCTION). The
conclusion was not refuted: my direct scans (`1553` packet-family instances
with `32910` primitive words, and `259` further instances with `5486`
primitive words) found `0` `E`-system zeros.

**R-O3RZ-2 (ROTCLS-ALL).** The proof is E-FORCE-ALL composed with the audited
EFORCE-ROTCLS, so R-O3RZ-1 invalidates it. Note also that `h = m-L` is fixed
at an instance: the corollary is a family statement over every admissible
`L`, and the `h >= 2d` part (the leaf's main open regime) is not established.
A direct scan of `34` instances with `h >= 2d` and `320` primitive points
found `0` `E`-system zeros and `0` lag-valid words, so no counterexample is
known, but nothing is proved there.

## 6. Item 8: the remainder

The note keeps the exact remainder OPEN and claims nothing there. `k = G-q`
is an orbit (`q | G-k`), so the non-orbit remainder is `k in [G-q+1, G-1]`,
equivalently `G-k in [1,q-1]`; there LIMIT-REDUCTION has no positive `S0`,
Theorem E-FORCE-K (`k <= d-q`) does not reach `k` near `G` in the two-arc
regime (`d < m/6 < G`), the `k <-> G-k` symmetry is only COMPUTED, and the
fixed-instance span statement fails for `k` near `G` (R-O3S-5). This is
accurate. After R-O3RZ-1 the *proved* side is smaller than the note claimed,
but the remainder description itself is unchanged.

## 7. Item 9: scope

- `c = 3` not started; O3 OPEN; no leaf upgraded; milestone 2 not claimed
  complete; exactly `eps = 1/20` (the only rate appearing).
- No `axiom`, `sorry` or `admit` in the note or verifier (grep: none; the
  packet touches only `docs/research/`).
- No claim removed by an earlier audit is reintroduced and used: the
  `d`-step periodicity (R-O3S-3, R-O3L-4) is explicitly not used, the
  per-piece proof stays withdrawn, the strong zero-set containment and the
  fixed-instance span stay recorded as false.
- The O3 gap-map tree entry `E16` keeps `LABEL: OPEN` and its original
  `AUDIT-STATUS`; the new paragraph is prose only.

**PASS.**

## 8. Item 10: the verifier

Rerun of [verify_506_x10_o3_revz.py](verify_506_x10_o3_revz.py):

| mode | note | this audit |
|---|---|---|
| default | `OK` `928261`, about `20` s | `OK` `928261`, `15.1` s |
| `--mutate` | `OK` `928270`, `8/8` caught, about `30` s | `OK` `928270`, `16.3` s |

- *Counts pinned and asserted.* `PINS` is a table and every reported count is
  an `expect` (A `78312`; B `357984`; C `52212`; D `182104`; E `54480`;
  F `16368`; G `1553`, `32910`, and `0`/`0`; M `8`), and each mutation's exact
  witness is pinned.
- *Every block failure fatal.* `check` raises `Failure`; `main` catches it and
  returns `1`; all blocks run inside the same `try`.
- *Exact parsing, not substring.* All decisions are equalities of integers,
  tuples, sets or exact forms; there is no substring test.
- *Non-vacuous.* My independent engine reproduces Block B (`357984`
  evaluations exactly), checks the Block C bracket statement as a form
  identity in the same `408` `(g,rho,s)` cases (equivalent to the packet's
  `52212` point evaluations, since a multilinear form vanishing on the cube
  is zero), and reproduces the whole Block G family (`1553` instances,
  `32910` primitive words, `0` `E`-system zeros, `0` lag-valid words)
  exactly, from a different representation.
- *Further mutations* (on copies under `scratch/mut/`, never the committed
  file): semantic mutations are all caught -- `G` `E`-range and lag-range
  narrowed (`6158` / `23204` failures), primitive filter dropped, `E` sign
  flipped, `D` window narrowed, `E`/`A`/`C` ranges narrowed, `B` locus filter
  dropped, `F` prefix cut, `L1` range, `L2` quadratic term, `least_G` one
  step down. Only mutations that remove or weaken a check survive
  (`check(True, ...)`, `expect(x, x)`, a removed pin, a disabled mutation
  whose fake witness keeps the `8/8` pin, the redundant `G < q+k+1` guard),
  which is the standard limitation of a pinned mutation list. The `M` block
  only runs under `--mutate`, so its pins are not exercised in the default
  run.

**PASS**, with that caveat recorded.

## 9. Item 11: the gap-map update

The O3 paragraph added by the packet is accurate on the figures I reproduced
(`928261`, `928270`, `8/8`, the junction decomposition), is labelled
`UNAUDITED`, and upgrades no label: `E16` stays `OPEN` in the tree and the
entry, and the paragraph itself says O3 stays OPEN and milestone 2 is not
complete. With R-O3RZ-1 and R-O3RZ-2 the consequence sentences (E-FORCE
proved at `G >= q+k+1`, ROT-CLS-(1) for every `h` including `h >= 2d`) are
narrowed in the paragraph, and the audit paragraph with the `AUDIT-STATUS`
above is appended. `python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 1226 gap-map checks passed` before and after the edit.

## 10. Repairs applied to the note

- **R-O3RZ-1** (title, intro bullet (1'), verdict rows 7-8, Sec. 5.1, 5.3,
  7, ledger). Corollary E-FORCE-ALL is narrowed: the `S0 = 1` step needs
  `LIMIT-FORCE(q,rho,k,1)`, which is false (`q = 4`, `rho = 2`, `k = 1`,
  `p = 0011`, `L_1 = 0`; the instance `(4,8,46,46)` is admissible and in the
  claimed range), and the audited TAIL-CUT certificate can exceed
  `G-q-k` (`q = 4`, `rho = 2`, `k = 29`, `G = 46`: `S0 = 146 > 13`). The
  corollary is kept only in the `S0`-conditioned form.
- **R-O3RZ-2** (title, intro bullet (1'), verdict row 8, Sec. 5.2, ledger).
  Corollary ROTCLS-ALL inherits R-O3RZ-1 through EFORCE-ROTCLS; the
  `h >= 2d` regime is not established.

Neither repair weakens Theorem LIMIT-Z or the junction lemmas: they concern
only the two consequence corollaries.

## 11. Ledger

**Question.** Is `x10-o3-revz-506.md` correct: is the defect split at `d = q`
exact for `1 <= s <= G-k`; are Lemma START-JUNCTION and Lemma END-JUNCTION
correct (the latter at the locus, reduced to the `g`-periodic bracket); does
Theorem DEFECT-LOCUS give `D_s = 0` on exactly that window; does Theorem
REV-Z follow; does Theorem LIMIT-Z follow with the audited containment at
compatible scopes; do Corollaries E-FORCE-ALL (with `S0 = 1`) and
ROTCLS-ALL (every `h`, including `h >= 2d`) follow with every side
condition; is the remainder kept OPEN; is the scope respected; and is the
verifier sound and non-vacuous?

**Result.** Yes for the split, both junction lemmas, DEFECT-LOCUS, REV-Z and
LIMIT-Z: **`LIMIT-Z` is now proved for every `q >= 2`, `rho in [0,q)` and
`k >= 1`**, the reverse inclusion by the junction decomposition and the
containment by the audited LIMIT-CONTAIN. No for the two consequence
corollaries as stated: `LIMIT-FORCE(q,rho,k,1)` is false (exact witness
`q = 4`, `rho = 2`, `k = 1`, `p = 0011`), so E-FORCE-ALL and ROTCLS-ALL are
not proved by the `S0 = 1` argument; they hold in the `S0`-conditioned form.
Two repairs are applied, both narrowing overclaims.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of the split, the two
lemmas, DEFECT-LOCUS, REV-Z and LIMIT-Z; exact finite computations complete
only for the stated ranges; two exact counterexamples to intermediate claims
(`LIMIT-FORCE` at `S0 = 1`, and the tail-`S0` range fit). No new leaf, no
milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; `G >= L`
in the two-arc instances; binary alphabet; exact arithmetic; `p` ranges over
every binary `q`-periodic word; primitivity and non-orbit only where stated.

**Evidence.** [verify_506_x10_o3_revz_audit.py](verify_506_x10_o3_revz_audit.py)
(default `OK` `571577` checks, `--mutate` `OK` `571584` with `6/6` caught,
about `15.2` MB peak, no code shared with the packet verifier), the packet
verifier rerun in both modes, the exact reproduction of Blocks B, C-bracket
and G by the independent engine, and the mutation probes on copies.

**Failed approaches.** The previous packet's cut-window route was not
needed; the target's own `S0 = 1` route fails on the exact `L_1` witness
recorded above (the correct route is the `S0`-conditioned LIMIT-REDUCTION
with an `S0` certificate that fits `G-q-k`). The `h >= 2d` regime still
needs an `E-FORCE` proof; the `k <-> G-k` symmetry and the fixed-instance
span remain unavailable (R-O3S-5).

**Recommended next packet.** (i) Close the remainder `G-k in [1,q-1]`:
after LIMIT-Z, what is missing is a bound on the least `S0(q,rho,k)` in terms
of `G`, or the `k <-> G-k` symmetry of the zero set. (ii) In parallel, an
`E-FORCE` proof that does not route through a fixed `S0 = 1`. (iii) Only
then `c = 3`.

**Branch and commit.** `research/506-s50-o3revzaudit-20261219`, based on
`origin/research/506-s50-o3revz-20261219` with `origin/optimal-noisy`
merged; the audit verifier, this review, the note repairs and the O3
gap-map audit status are committed there (signed commit, `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3RZ-1 and R-O3RZ-2 (LIMIT-Z, both inclusions, is correct, as are the defect split, both junction lemmas, DEFECT-LOCUS and REV-Z; the E-FORCE-ALL and ROTCLS-ALL corollaries are not established because `LIMIT-FORCE` at `S0 = 1` is false, and O3 stays OPEN with E-FORCE for `rho != 0`, ROT-CLS-(1) for `h >= 2d` and `c = 3` unchanged).**
