# O3 `c = 2`: ID-CUT for all `q` stays a CONJECTURE -- proved only at `rho = 0`, computed exactly at `q <= 9` (`q <= 11` with `--deep`); the middle `k` range at `d = q` stays OPEN with its exact obstruction (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with exact finite checks; not independently
audited.** No Lean formalization, no milestone completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3idcut-20261221`, based on `origin/optimal-noisy`
(`1a11698e`). Exact verifier:
[verify_506_x10_o3_idcut.py](verify_506_x10_o3_idcut.py).

**Audit repair note (2026-12-21, R-O3IC-1, R-O3IC-2, R-O3IC-3).**
Independently audited in [x10-o3-idcut-506-review.md](x10-o3-idcut-506-review.md)
with [verify_506_x10_o3_idcut_audit.py](verify_506_x10_o3_idcut_audit.py)
(written from scratch, no code shared with the packet verifier; a group-ring
big-integer autocorrelation engine). Every computed count is reproduced and
three text statements are narrowed. R-O3IC-1: the full `LIMIT-Z` is a
**CONJECTURE**, not "proved for every `q, rho, k`"; only its containment half
(Corollary LIMIT-CONTAIN) is proved (R-O3LZ-2), and the sentence in Sec. 1 and
the ledger's import list are corrected. R-O3IC-2: `ID-CUT` implies
`LIMIT-FORCE(q,rho,t,q+rho)`, not conversely (the converse is not proved); the
word "Equivalently" in Sec. 2.1 is narrowed. R-O3IC-3: the necessity sentence
"What a proof needs is one of" in Sec. 2.4 is narrowed to a route observation
(no necessity is proved). None of the repairs weakens a theorem or a finite
count.

This packet was asked, in order, to (1) prove ID-CUT for all `q` (a general-`p`
junction analysis at `d = q` avoiding the locus-only failure, or a uniform
ideal membership valid symbolically in `q`, or the exact obstruction);
(2) give a separate argument for the middle `k` range at `d = q`; (3) only
then start `c = 3`; (4) state exactly what is proved and what remains.

What is obtained: **ID-CUT is not proved for general `q`.** It stays a
**CONJECTURE** for all `q`; the only proved case is `rho = 0` (Theorem
ID-CUT-0 below, an imported audited consequence of Lemma E-RHO0), and it is
**COMPUTED exact** on the full binary cube for every `rho` and `t < q` at
`q <= 9` (`q <= 11` with `--deep`). The middle `k` range at `d = q` stays
**OPEN** as a class: no bound on `S0(q,rho,k)` that settles the whole middle
range is proved, so whether LIMIT-REDUCTION's condition `G >= S0+q+k` holds is
a case-by-case computed fact (at `(8,8,44,44,21)` it holds for the instance's
`rho = 4`, where `S0 = 4`, and fails at `rho = 5`, where `S0 = 20`, the value
quoted in the audited review). `c = 3` is **NOT STARTED**.

**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | ID-CUT(q,rho,t): `L_{q+rho} = -cut_t` for every `q`, `rho`, `t < q` | **OPEN** in general; **CONJECTURE** (R-O3SB-6) |
| 2 | The same identity at `rho = 0` | **PROVED** (imported audited: Lemma E-RHO0/E-FORCE-0; restated as Theorem ID-CUT-0) |
| 3 | The identity computed on the full cube, `q <= 9` (`--deep` `q <= 11`) | **COMPUTED exact** (Block A) |
| 4 | Exact hit set `{s : L_s = -cut_t}`, `q <= 6`, `s <= 4q` | **COMPUTED exact** (Block C) |
| 5 | Exact `S0(q,rho,t)`, `t < q`, maxima `1,2,3,5,5,9,9` | **COMPUTED exact** (Block D) |
| 6 | A proof of ID-CUT for all `q` | **OPEN**; exact obstruction in Sec. 2.4 |
| 7 | Conditional closure of the short-end remainder of `d = q` (Theorem D-Q-COND) | **CONDITIONAL** on ID-CUT; narrowed to `min(k,G-k) <= q-1` (R-O3SB-1 stays in force) |
| 8 | Middle `k` range at `d = q` (neither `t = G-k < q` nor its complement) | **OPEN** (Sec. 4) |
| 9 | `E-FORCE` for `rho != 0` in general | **OPEN** |
| 10 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` in general | **OPEN** |
| 11 | `c = 3` | **NOT STARTED** |
| 12 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels used: **PROVED** (a complete argument in this note or an imported
audited theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **CONJECTURE**, **OPEN**,
**CONDITIONAL**, **NOT STARTED**. There is no floating-point computation.

## 1. Setting, notation and the repairs in force

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with `S = X A`, `T = X X`
(Lemma `C2-FORM`, audited): `m` with `5m < 6L`, `d in [1,m)`, `G = m-d`,
`r = m mod d`, `u = w[:d] in {0,1}^d`, `w = u^{floor(m/d)} u[:r]` the
length-`m` prefix of the `d`-periodic word `p = u^infty` (R-RC1-1), `q` the
minimal period of `u` (so `q | d`), `P = w[:G]`, `v = w[G:m]`,
`z = rot_k(P)`, `S = w+v+z`, `T = w+w`, `h := m-L`. In the regime `G >= L`
one has `h >= d`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`,
`Delta_a := p_{a+rho} - p_a`, `F(a) := p_{a+k} - p_a`,
`H(a) := p_{a+k-rho} - p_a` and `cut_t(p) := sum_c (p_c - p_{c+t})^2`.
The defect is `D_s := n_11(S,s) - n_11(T,s)` and
`E_s := D_{s+q} - D_s`. The limit form is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k,
                (well defined by Lemma M-IND and Corollary L-IND, audited)
S0(q,rho,k)  := the least S such that no primitive p has L_s(p) = 0
                for every 1 <= s <= S,
LIMIT-FORCE(q,rho,k,S0): no primitive p has L_s(p) = 0 for every s <= S0.
```

`k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`. `E-FORCE` is `Z_L`
primitive-free; it implies `ROT-CLS-(1)` for every `h` by Theorem
EFORCE-ROTCLS (audited). Theorem REFL (audited) states
`D_s(G,k,p) = D_s(G,G-k,p')` for `p'_j := p_{rho-1-j mod q}`, so `E-FORCE`
and `ROT-CLS-(1)` are equivalent at `k` and `G-k` (the set equality
`Z_L(k) = Z_L(G-k)` is not claimed; only the bijection).

**Repairs in force (not reopened here).** R-O3SB-1..6
([x10-o3-s0bound-506-review.md](x10-o3-s0bound-506-review.md)), R-O3S0-1..6,
R-O3RZ-1..2, R-O3SH-1..3, R-O3LZ-1..4, R-O3L-1..6, R-O3F-1..4, R-O3DF-1,
R-O3M-1..3, R-O3S-1..5, R-O3R-1..6, R-O3E-1..3, R-O3B11-1..3 and the
base/rotcls repairs. The repaired forms used below: Theorem D-Q-COND is
CONDITIONAL on ID-CUT and narrowed to `min(k,G-k) <= q-1` (R-O3SB-1); ID-CUT
is a CONJECTURE (R-O3SB-6); `LIMIT-FORCE(1)` is false (R-O3RZ-1); the
fixed-instance span fails near `G` (R-O3S-5); the exact remainder is
`G-k in [1,q-1]` with `q ∤ k` (R-O3S0-1). The known state: `ROT-CLS-(1)` is
proved for `q | m` and for `q ∤ m` with `h < 2d` (Corollary ROT-CLS-11), and
OPEN in general for `h >= 2d`; the containment half of `LIMIT-Z`
(Corollary LIMIT-CONTAIN) is proved for every `q, rho, k`, while `LIMIT-Z`
in full (zero set = locus) stays a **CONJECTURE** (R-O3LZ-2, R-O3IC-1).

## 2. ID-CUT: what is proved and what is computed

### 2.1 The statement

**ID-CUT(q,rho,t).** For `q >= 2`, `rho in [0,q)` and `1 <= t < q`, as
quadratic forms modulo `p_i^2 - p_i`,

```
L_{q+rho}(q,rho,t) = - cut_t.
```

The all-`q` statement is a **CONJECTURE** (R-O3SB-6). In particular it
would give `LIMIT-FORCE(q,rho,t,q+rho)` (the converse is not proved,
R-O3IC-2): at a primitive `p`, `cut_t(p) = 0` would
make `t` a period of `p` (Lemma CUT-A-KERNEL, audited), so
`minperiod(p) | gcd(q,t) < q` since `q ∤ t`, a contradiction.

### 2.2 The `rho = 0` case (PROVED, imported audited)

**Theorem ID-CUT-0 (imported audited; restated).** Let `rho = 0`. Then for
every `q >= 2`, `k >= 1` and every `s >= 1` with `q | s`,

```
L_s(q,0,k) = - cut_k.
```

This is the `rho = 0` slice of ID-CUT as recorded in
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) §2.3 (from the audited Lemma
E-RHO0, with R-O3SB-4 for the range), and it is the `rho = 0` case of the
audited Theorem E-FORCE-0 of the O3 chain. It is verified here exactly:
Block B checks `L_s = -cut_t` at `s = q, 2q, 3q` for `q <= 8` (`84` cases,
`9228` coordinates, all equal). The general `rho` case is not proved.

### 2.3 Exact evidence (COMPUTED exact)

Block A of [verify_506_x10_o3_idcut.py](verify_506_x10_o3_idcut.py) checks
the identity for every `rho` and every `t < q` at `q = 2..9` (`240` cases,
`59384` coordinates) and `q = 2..11` with `--deep` (`440` cases, `376824`
coordinates), each coordinate an exact integer equality of the two
evaluation vectors on the full binary cube. A multilinear form vanishing on
the cube is zero, so this is an exact check of the form identity in the
stated range; it is **not** a proof for all `q`. Block C scans every
`q <= 6`, every `rho`, every `t < q` and every `s in [1,4q]` (`1400` lags,
`62592` coordinates, `260` hits, `0` exceptions) and reproduces the exact hit
set

```
L_s = -cut_t   <=>   [s = rho (mod q) and s >= q+rho]
                     or [rho >= 1 and t <= rho and s = rho].
```

Block D computes the exact `S0(q,rho,t)` for `t < q` (`112` values at
`q <= 7`, `168` at `q <= 8`), maxima `1,2,3,5,5,9,9` for `q = 2..8`. These
reproduce the pins of [x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) §2.1,
§2.4, §2.5, so the engine here agrees with the audited engine on its range.

### 2.4 The exact obstruction to a proof

The two routes that would suffice are: a general-`p` version of the `d = q` junction
split, or a uniform (in `q`) explicit multiplier family
`-cut_t in (L_1,...,L_{q+rho}) + (p_i^2 - p_i)`. Neither is obtained (this is
a route observation, not a proved necessity, R-O3IC-3).

- **The `d = q` junction split is locus-only** (imported audited). Theorem
  DEFECT-LOCUS splits `D_s = L1(s) + L2(s)` at `d = q` only for a locus word
  `p`; off the locus Lemma END-JUNCTION is false at the pinned witness
  `(q,k,rho,s,p) = (2,1,1,1,01)`, which reads `1`
  ([x10-o3-revz-506.md](x10-o3-revz-506.md) §2.3, audited).
- **TAIL-CUT cannot be applied at `s = q+rho`** (imported audited). Theorem
  TAIL-CUT needs `d >= q+k` and `s >= 4d+1`; at `d = q` and `k = t >= 1` the
  first fails, and at `d = 2q` one needs `s >= 8q+1 > q+rho`.
- **BRIDGE cannot be applied at `d = q`** (imported audited). Theorem BRIDGE
  needs `1 <= k <= d-q`, which is `k <= 0` at `d = q`.
- **`G-DIFF-POS` is a cross-instance identity, and its same-instance reading
  is refuted** (COMPUTED exact, Block G). At `(q,d,G,k) = (4,8,45,14)`,
  `p = 0101`, at the single instance `G = 45`: `D_{G+q} - D_G = -4` while
  `cut_A = cut_{k mod q} = cut_2 = 0` (imported R-O3M-1, reproduced). It
  gives no `E_s = D_{s+q} - D_s` for small `s`.
- **The fixed-instance span certificate fails near `G`** (COMPUTED exact,
  Block H; imported R-O3S-5). At `(q,d,G,L,k) = (4,4,21,21,19)` the exact
  ranks over `Q` are `rank{E_s : 1 <= s <= L-q-1} = 3 < 4 =
  rank{E_s, cut_A}`, so `cut_A` is not in the span of the `E_s` at the
  instance. A proof cannot be a linear-span certificate at the instance.
- **No closed form for `L_s`** (imported audited). `L_s` is not translation
  invariant (R-O3L-6) and `L_{s+q} != L_s` in general, so the circulant
  argument of Theorem E-FORCE-0 does not extend to `rho != 0`.

## 3. `c = 3`

**NOT STARTED**, as instructed. After a full `c = 2` proof, what would be
left is the general `c`-arc reduction: the three-arc period relations and
balance (`C3-PER`, `C3-BAL` in [x10-o3-c2-506.md](x10-o3-c2-506.md) §5) and
the analogous forcing statement for a multiset of arcs, which is not
formulated here. Theorem REFL is specific to the two-arc normal form and
ID-CUT says nothing about `c >= 3`.

## 4. The middle `k` range at `d = q`

**OPEN as a class** (Block F, exact computation).

The proved context is Theorem D-Q-COND (CONDITIONAL on ID-CUT, narrowed by
R-O3SB-1 to `min(k,G-k) <= q-1`): the short-end remainder `G-k in [1,q-1]`
(or its REFL image `k <= q-1`) is closed by ID-CUT, LIMIT-REDUCTION and
EFORCE-ROTCLS, every side condition checked exactly. For middle `k`, i.e.
`q <= k <= G-q` (so `min(k,G-k) >= q`), the proof does not apply because it
needs `t := G-k < q`.

What can be said exactly:

1. **ID-CUT does not extend to middle `k`** (COMPUTED exact). At
   `(q,d,G,L,k) = (8,8,44,44,21)` (admissible: `m = 52`, `5m = 260 < 264 =
   6L`; non-orbit) the comparison `L_{q+rho}(q,rho,k)` against
   `-cut_{k mod q}` fails in `240` of `256` coordinates; in fact no
   `t in [0,q)` matches (`230` mismatches is the minimum, at `t = 2, 6`). So
   ID-CUT's `t < q` scope is essential and the identity is not an identity
   of the limit forms in `k`.
2. **The reduction condition is a case-by-case computed fact** (COMPUTED
   exact). At the instance's own `rho = G mod q = 44 mod 8 = 4`, the exact
   value is `S0(8,4,21) = 4`, so `G = 44 >= 33 = S0+q+k` and
   LIMIT-REDUCTION's condition holds there. The value `20` quoted in the
   audited review is exactly `S0(8,5,21)` (the review's witness sentence
   uses `rho = 5`); at `rho = 5` the condition fails (`44 < 49`). This is a
   finite computed correction to the witness, not to the narrowing: R-O3SB-1
   itself is proved from `t < q` and is untouched, and the set equality of
   zero sets is not involved.
3. **Why the class stays open**: no bound on `S0(q,rho,k)` that settles the
   whole middle range is proved. The audited S0-BOUND gives
   `S0 <= 4k+9q` for `q ∤ k`, which implies the reduction condition
   `G >= S0+q+k` only when `G >= 5k+10q`; for larger `k` nothing is proved,
   and near `k = G` the condition fails for every `S0 >= 1` (Proposition
   REMAINDER-UNREACHABLE, audited, R-O3S0-1: `G-q-k <= -1`). A proof for the
   remaining middle range needs a sharper bound on `S0`, or a different
   non-vanishing argument (e.g. base11's `BASE-11` at the lag `s = G-d`),
   neither of which is obtained here.

## 5. What remains for O3

O3 stays **OPEN**. The exact list after this packet:

- **ID-CUT for general `q`** (open): a general-`p` junction analysis at
  `d = q`, or a uniform ideal membership valid symbolically in `q`.
- **The middle `k` range at `d = q`** (open): a bound on `S0(q,rho,k)` for
  `k >= q`, or another argument.
- **`E-FORCE` for `rho != 0` in general**, **`ROT-CLS-(1)` for `h >= 2d`**
  (open at the class level; `q | m` and `q ∤ m` with `h < 2d` are proved).
- **`c = 3`** (not started), and the rest of the O3 entry's leaves.
- No leaf is upgraded and milestone 2 is not complete.

## 6. Verification

[verify_506_x10_o3_idcut.py](verify_506_x10_o3_idcut.py) (standard library
only, exact integers, exact rationals for the ranks, no randomness, no
floating point in any decision; the `2m`-circle bit-mask pair-count engine).

- **A** (`240` cases, `59384` coordinates; `--deep` `440`, `376824`). ID-CUT
  for every `rho`, `t < q`, `q <= 9` (`q <= 11` deep), on the full cube.
- **B** (`84` cases, `9228` coordinates). Theorem ID-CUT-0 at `s = q,2q,3q`,
  `q <= 8`, `t < q`.
- **C** (`1400` lags, `62592` coordinates, `260` hits). The exact hit set,
  `q <= 6`, `s <= 4q`.
- **D** (`112` values, maxima `(1,2,3,5,5,9)`; `--deep` `168`, maxima
  `(1,2,3,5,5,9,9)`). The exact `S0(q,rho,t)`, `t < q`.
- **E** (`18666200` checks, witness `(8,7,47,41)`). The range arithmetic of
  Theorem D-Q-COND for `q <= 200`, `t < q`, `G in [5q+1,12q]`, and the exact
  witness that `S0 <= 4q` alone does not fit `G = 5q+1`.
- **F** (witness `(8,8,44,44,21)`, `rho = 4`). `min(k,G-k) = 21 >= q`; no
  `cut_t` matches at middle `k`; `S0(8,4,21) = 4` (reduction holds) and
  `S0(8,5,21) = 20` (reduction fails).
- **G** (`-4` vs `0`). The same-instance `G-DIFF-POS` form refuted at
  `(4,8,45,14)`, `p = 0101`.
- **H** (`3 < 4`). The fixed-instance span rank failure at
  `(4,4,21,21,19)` over `Q`.

Every reported count is asserted against a pinned table; every block failure
is fatal (`check` raises `CheckError`, `main` returns nonzero unless every
block passes); eight semantic mutations (`--mutate`) are each asserted to be
caught (`8/8`). Default run `OK` in about `30` s, `--deep` `OK` in about
`34` s, `--mutate` `OK`, peak memory `18.2` MB, far below `1.5` GB and the
`20`-minute default budget. `python3 docs/research/verify_506_m2_gap_map.py`
prints `OK` and `python3 scripts/check-research-docs.py` passes.

## 7. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (near-full
band `R1`), `c = 2`, `q ∤ m`: prove ID-CUT for all `q` (general-`p` junction
analysis at `d = q`, or uniform ideal membership), then the middle `k` range
at `d = q`, then `c = 3`; or the exact obstruction.

**Result.** ID-CUT is **not** proved for general `q`: it stays a
**CONJECTURE**, with the `rho = 0` case **PROVED** (imported audited,
ID-CUT-0) and the general case **COMPUTED exact** on the full cube for
`q <= 9` (`q <= 11` with `--deep`). The exact obstruction is recorded
(locus-only junction split with END-JUNCTION false off locus at
`(2,1,1,1,01)`, TAIL-CUT needing `d >= q+k`, BRIDGE needing `k <= d-q`,
cross-instance `G-DIFF-POS` with its same-instance form refuted at
`(4,8,45,14)`, the fixed-instance span failure at `(4,4,21,21,19)`, no
closed form). The middle `k` range at `d = q` stays **OPEN**: no `S0` bound
that settles it is proved (S0-BOUND's `4k+9q` reaches only `G >= 5k+10q`);
at `(8,8,44,44,21)` the exact values are
`S0(8,4,21) = 4` (the instance's `rho`, reduction condition holds) and
`S0(8,5,21) = 20` (the audited review's quoted value, at `rho = 5`). `c = 3`
is **NOT STARTED**. **O3 stays OPEN; no leaf upgraded; milestone 2 not
complete.**

**Epistemic class.** Imported audited theorems at their audited scope
(ID-CUT-0 from Lemma E-RHO0/E-FORCE-0, D-Q-COND, REFL, LIMIT-REDUCTION,
EFORCE-ROTCLS, TAIL-CUT, BRIDGE, M-IND, `L-IND`, Corollary LIMIT-CONTAIN
(the proved containment half of `LIMIT-Z`)); exact finite
computations complete for the stated ranges only (Blocks A-H); one
CONJECTURE (ID-CUT); open statements (the middle range, `E-FORCE` for
`rho != 0`, `ROT-CLS-(1)` for `h >= 2d`, `c = 3`). No Lean, no general lower
bound, no milestone completion.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; `5m < 6L`;
binary alphabet in the defect and finite sections; `G >= L` (`h >= d`) in
the two-arc sections; `G = rho (mod q)`; exact arithmetic; `p` ranges over
every binary `q`-periodic word; primitivity and non-orbit only where stated.

**Evidence.** Secs. 2-4 and [verify_506_x10_o3_idcut.py](verify_506_x10_o3_idcut.py)
(`240`/`440` identity cases, `59384`/`376824` identity coordinates, `9228`
`rho = 0` coordinates, `1400` lags with `260` hits, `112`/`168` exact `S0`
values, `18666200` range checks, the `4q` witness, the middle-`k` witness
with `S0 = 4` at `rho = 4` and `20` at `rho = 5`, the `G-DIFF-POS`
refutation, the span ranks `3 < 4`, `8/8` semantic mutations; default,
`--deep`, `--mutate` all `OK`), plus the audited statements of the `c = 2`
chain listed in Sec. 1.

**Failed approaches.** (i) Proving ID-CUT from the `d = q` junction split of
[x10-o3-revz-506.md](x10-o3-revz-506.md): the split is proved only at locus
words and the off-locus end junction is false; not retried. (ii) TAIL-CUT at
`d = q` and BRIDGE at `d = q`: their exact hypotheses fail (`d >= q+k`,
`k <= d-q`). (iii) The same-instance reading of `G-DIFF-POS`: refuted
exactly (R-O3M-1, reproduced). (iv) The fixed-instance span certificate near
`G`: fails (R-O3S-5, reproduced). (v) Rotating the word to reduce `rho` to
`0`: the naive equivariance is not an exact identity. Every earlier recorded
obstruction stays in force and was not retried: no closed form for `L_s`, the
Fourier/circulant route, the per-piece `d`-step proof outside its range, the
strong zero-set containment, the plain certificate at `(4,4,27,25,26)`, the
set equality `Z_L(k) = Z_L(G-k)` (only the REFL bijection is proved), the
word-rotation reduction, and every failed approach in the earlier notes and
reviews.

**Recommended next packet.** (i) Prove ID-CUT for all `q`: a general-`p`
version of the `d = q` junction split, or a uniform ideal membership
`-cut_t in (L_1,...,L_{q+rho}) + (p_i^2 - p_i)` valid symbolically in `q`.
(ii) In parallel, the middle range: prove a bound on `S0(q,rho,k)` for
`k >= q`, or extend the `s = G-d` non-vanishing of BASE-11 to the middle
range. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3idcut-20261221`, based on
`origin/optimal-noisy` (`1a11698e`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).
