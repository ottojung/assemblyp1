# O3 `c = 2` at `d = q`: the first nonzero after the front is at lag at most `q` (`S0 <= k`), the exact lag data at `q = 12` and `q = 20`, and the middle-range identity that a constant lag bound still needs (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with one new analytical theorem from audited
imports and exact finite computations; UNAUDITED.** No Lean formalization, no
milestone completion, no leaf upgraded. Issue #506, milestone 2, exactly
`eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3frontperiod-20261223`, based on `origin/optimal-noisy`.
The exact verifier is
[verify_506_x10_o3_frontperiod.py](verify_506_x10_o3_frontperiod.py)
(standard library only, exact integers, no randomness, no floating point in
any decision; default `OK` (`78982` counted checks) in about `2.5` s,
`--mutate` `7/7` semantic mutations detected, `11.7` MB peak).

This packet was asked, after the merged O3 `k`-uniform `S0` audit
(R-O3KU-1..3), for either a `k`-uniform bound on the lag of the first nonzero
coefficient after the front (`<= 2q`, `<= 3q-2` or a constant number of lags)
or the sharpest correct partial result and an exact statement of what is
missing. It continues the audited chain
[x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) (R-O3KU-1..3),
[x10-o3-nonorbit-506.md](x10-o3-nonorbit-506.md) (R-O3NO-1),
[x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) (R-O3FS2-1..2),
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4, R-O3PD-1..2),
[x10-o3-middle-506.md](x10-o3-middle-506.md) (R-O3MD-1..3) and their merged
audits. **All repairs stay in force**; only repaired/audited forms are used.
The refuted routes (`LIMIT-FORCE(1)`, unrestricted periodicity, rotation
closure at `q = 6`, the `q-1` route) are recorded and not retried.

What is obtained:

- (1) **Theorem MID-LAG (PROVED HERE on audited imports, Sec. 2):** for
  every `q >= 2`, `rho in [0,q)` and `k >= 2q+1` with `q ∤ k`,

  ```
  S0(q,rho,k) <= k,
  ```

  equivalently: the first nonzero coefficient after the front is at lag at
  most `q` from `s = k-q`. It improves the audited `S0 <= q+k-1`
  (S0-BOUND-MID) and the merged `S0 <= k+g_2-1` (TAIL-G2) to `S0 <= k`,
  because at a primitive union word `T_k = T_s0 = -cut_k != 0` (the tail is
  `g_2`-periodic and ID-CUT is exact at `s0`).
- (2) **Corollary MID-COVER-LAG (PROVED HERE, Sec. 2.3):** in the window at
  `d = q`, `S0 <= k` covers every instance with `2k <= G-q` (and
  `k <= L-q-1`), a strict superset of the instances covered by Theorem
  MID-COVER-S0 (at `k >= 2q+1`). In the pinned sample of Sec. 2.4 (`q <= 24`, `G = rho+6q`,
  `L = G`) it covers `2300` of `8803` window instances against `1078` for
  `s0 <= G-q-k` (all of them already covered), leaving `6503`.
- (3) **Exact lag data (COMPUTED exact, Sec. 3):** at `q = 12` the largest
  lag over all primitive union words is `2, 4, 4, 2 = g_2 - 2` at the four
  pairs with survivors; the family at `q = 20` (the word
  `00110011001001100110` at `(rho,k) = (14,44)`) already reaches lag `8 =
  g_2 - 2`. The pattern `lag <= g_2 - 2` is an observed regularity, **not a
  theorem**; any constant lag bound is therefore at least `8`, and the proved
  bound is `q`.
- (4) **What is missing (Sec. 4):** an identity for the middle block
  `s in [k-q,k-1]` strong enough to exclude `q` consecutive zeros. The middle
  forms are **not** functions of `W` (merged computed witness), so the
  Fourier argument that proves the front and tail periods does not reach
  them; no such identity is obtained here. The exact data `S0 = k-q+2` at
  `q = 12`, `rho = 2` is data, not a theorem, and is not used as one.

**O3 stays OPEN; E16 stays OPEN; no leaf upgraded; milestone 2 not complete;
`c = 2` not closed here; `c = 3` NOT STARTED.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem MID-LAG: `S0(q,rho,k) <= k` for `q ∤ k`, `k >= 2q+1` | **PROVED HERE** (Sec. 2, on audited imports) |
| 2 | Corollary FRONT-LAG: first nonzero after the front at lag `<= q` | **PROVED HERE** (Sec. 2.2, restatement) |
| 3 | Corollary MID-COVER-LAG: window cover for `2k <= G-q` | **PROVED HERE** (Sec. 2.3, on audited LIMIT-REDUCTION) |
| 4 | The cover counts `2300 / 1078 / 6503` of the sample | **COMPUTED exact** (Sec. 2.4) |
| 5 | `S0 <= k+g_2-1` (TAIL-G2) as the best merged bound | **IMPROVED** by `S0 <= k` |
| 6 | A bound `S0 <= B(q)` depending on `q` only | **REFUTED** (merged, R-O3KU; not contradicted by `S0 <= k`) |
| 7 | Exact `S0(12,2,k) = 20, 32, 44` at `k = 30, 42, 54` | **COMPUTED exact** (Sec. 3.1, reproduces the merged pins) |
| 8 | The lag pattern `lag <= g_2 - 2` at the scanned pairs | **COMPUTED exact** data only; **not proved** |
| 9 | A constant lag bound (independent of `q`) | **OPEN**: no bound known; the data requires `>= 8`; the proved bound is `q` |
| 10 | A middle-range identity for `E_s`, `s in [k-q,k-1]` | **OPEN** (Sec. 4); the middle is not a function of `W` (merged) |
| 11 | The middle window `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q` | **OPEN** (unchanged) |
| 12 | `E-FORCE` for `rho != 0` in general / `ROT-CLS-(1)` for `h >= 2d` | **OPEN** (unchanged) |
| 13 | `c = 3` | **NOT STARTED** |
| 14 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN, E16 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels used: **PROVED** (a complete argument in this note or an imported
audited theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **REFUTED**, **OPEN**,
**CONJECTURE**, **JUDGEMENT**, **NOT STARTED**. There is no floating-point
computation.

## 1. Setting and notation

As in [x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) Sec. 1 (repaired
R-O3KU-1..3). At the limit instance `d = q`, `m = G+q`, `G = rho (mod q)`,
`p = u^infty` binary `q`-periodic, `w = p^infty[:G+q]`, `P = w[:G]`,
`v = w[G:G+q]`, `z = rot_k(P)`, `S = P v z`, `T = w w`, and `e_x = z_x - P_x`.
The defect is `D_s := n_11(S,s) - n_11(T,s)` on the `2m`-circle and
`E_s := D_{s+q} - D_s`. The limit form

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k
                (well defined by Lemma M-IND and independent of d by
                 Corollary L-IND, both audited)
S0(q,rho,k)  := the least S such that no primitive p has L_s(p) = 0
                for every 1 <= s <= S
k is non-orbit  <=>  q does not divide k and q does not divide k-rho
```

is used. `F(a) := p_{a+k} - p_a`, `Delta_a := p_{a+rho} - p_a`,
`H(a) := p_{a+k-rho} - p_a`, `W(x) := P(x)P(x^-1) mod (x^q-1)` (so
`W_s = sum_c p_c p_{c+s}`), `cut_k(p) := sum_c (p_c - p_{c+k})^2 = 2W_0 - 2W_k`,
`locus(g) := {p : p_i = p_{i+g}}`, `g_1 := gcd(q,k)`,
`g_2 := gcd(q,k-rho)`, and `s0 := k + ((rho-k) mod q) = min{s >= k :
s = rho (mod q)}`.

The limit forms used, all audited:

- **FRONT-POLY** (R-O3KU): for `1 <= s <= k-q-1`,
  `L_s = [x^s] M_front W`, `M_front = (x^k-1)(1-x^(rho-k))`;
- **FRONT-ZERO** (R-O3KU): for `k >= 2q+1`, `L_s(p) = 0` on one full front
  period `{1,...,q}` iff `hat p` is supported in `H_1 u H_2` (the Fourier
  loci of `g_1`, `g_2`);
- **TAIL-POLY** (audited LIMIT-FORM): for `s >= k`,
  `L_s = [x^s] M_tail W`, `M_tail = x^(rho-k)(x^k-1)^2`; write
  `T_s := [x^s] M_tail W`;
- **TAIL-SUPPORT** (R-O3KU): for a union word, `T` is supported on `H_2`,
  hence `g_2`-periodic in `s`; for a primitive union word it is not
  identically zero;
- **PERIOD** (R-O3PD): `L_{s+q} = L_s` for `s >= k`;
- **ID-CUT** (R-O3PD): `L_s = -cut_k` for `s >= k`, `s = rho (mod q)`;
- **CUT-A-KERNEL** (R-O3IC, R-O3MD): a primitive `cut_k`-zero has `q | k`;
- **S0-BOUND-MID** (R-O3MD): `S0 <= s0 <= q+k-1`;
- **MID-COVER** / **MID-COVER-S0** (R-O3MD, R-O3FS2 repaired): the window
  reduction of Sec. 2.3.

**Repairs in force (not reopened here).** R-O3KU-1..3, R-O3NO-1,
R-O3FS2-1..2, R-O3MD-1..3, R-O3PD-1..2, R-O3PR-1..4, R-O3LZ-1..4,
R-O3IC-1..3, R-O3SB-1..6, R-O3S0-1..6, R-O3SH-1..3, R-O3FS-1..6,
R-O3RZ-1..2, R-O3L-1..6, R-O3F-1..4, R-O3DF-1, R-O3M-1..3, R-O3S-1..5,
R-O3R-1..6, R-O3E-1..3, R-O3B11-1..3 and the base/rotcls repairs. In
particular: `LIMIT-FORCE(1)` is **false** and is not used; unrestricted
periodicity is **refuted** and only the restricted PERIOD is used;
`LIMIT-Z` is not assumed by any proof here.

## 2. Theorem MID-LAG: `S0 <= k`

### 2.1 Statement and proof

**Theorem MID-LAG.** Let `q >= 2`, `rho in [0,q)` and `k >= 2q+1` with
`q ∤ k`. Then `S0(q,rho,k) <= k`.

*Proof.* Let `p` be primitive with `L_s(p) = 0` for every `1 <= s <= k`. Since
`k >= 2q+1`, the front range `1 <= s <= k-q-1` contains the full period
`{1,...,q}`, so Theorem FRONT-ZERO gives that `hat p` is supported in
`H_1 u H_2`. By Lemma TAIL-SUPPORT, `T` is `g_2`-periodic. Since `s0 >= k`,
`s0 = rho (mod q)` and `s0 = k (mod g_2)` (both are `rho` modulo `g_2`, as
`g_2 | q` and `g_2 | k-rho`), we get `T_k = T_s0`. By Theorem TAIL-POLY at
`s0`, `T_s0 = L_s0`, and by Theorem ID-CUT, `L_s0 = -cut_k`. Lemma
CUT-A-KERNEL gives `cut_k != 0` for a primitive `p` with `q ∤ k`. Hence
`L_k = T_k = -cut_k != 0`, contradicting `L_k = 0`. `[]`

The proof is the audited chain read in the right order: ID-CUT pins the tail
at `s0`, and the `g_2`-period of the tail carries that value back to `s = k`.
It does not use `LIMIT-Z`, the refuted routes, or any new axiom.

### 2.2 Corollary FRONT-LAG

**Corollary FRONT-LAG.** Under the hypotheses of Theorem MID-LAG, for every
primitive `p` the first nonzero of `L_s(p)` is at some `s <= k`; in
particular the lag after the front, `s - (k-q)`, is at most `q`.

This is the `k`-uniform lag bound of the packet question with `C = q` (it is
`k`-uniform but depends on `q`; a bound `S0 <= B(q)` with no `k` is the merged
refutation NO-UNIFORM, which is untouched: `S0 <= k` grows with `k`).

### 2.3 Corollary MID-COVER-LAG and the window

**Corollary MID-COVER-LAG.** Let `q >= 2`, `d = q`, `G = rho (mod q)` with
`G >= 5q+1`, `L` admissible (`5(G+q) < 6L`, `L <= G`), and `k` non-orbit with
`k >= 2q+1`. If `2k <= G-q` and `k <= L-q-1`, then `E-FORCE` holds at the
instance `(q,d,G,L,k)` and `ROT-CLS-(1)` holds for every `h = m-L`.

*Proof.* Theorem MID-LAG gives `S0 <= k`, so `LIMIT-FORCE(q,rho,k,k)` holds
by the definition of `S0`, and `k <= G-q-k` is `2k <= G-q`. The hypotheses
`k <= G-q-k` and `k <= L-q-1` are exactly the two side conditions of Theorem
LIMIT-REDUCTION (audited, `d`-free after R-O3L), which gives `E-FORCE`; then
Theorem EFORCE-ROTCLS (audited) gives `ROT-CLS-(1)`. `[]`

Compare Theorem MID-COVER-S0, which uses `S0 <= s0`, `s0 = k+delta`,
`delta := (rho-k) mod q`: its `G` condition `s0 <= G-q-k` implies
`2k + delta <= G-q`, hence `2k <= G-q`. So every instance covered by
MID-COVER-S0 is covered by MID-COVER-LAG (the `L` condition is the same, at
the same `k >= 2q+1`), and the inclusion is
strict whenever `delta > 0` and there is an instance with
`2k <= G-q < 2k+delta` -- the exact verifier's block H counts the strict
difference in the sample below. Since `s0 >= k`, no converse is claimed.

### 2.4 The pinned sample (COMPUTED exact)

Sample: `q in [2,24]`, every `rho in [0,q)`, `G = rho + 6q`, `L = G`
(admissible: `G > 5q`, so `5(G+q) < 6L`), `k` in the window
`(G-2q+1)/2 < k < (G+2q-1)/2` with `k >= 2q+1`, `q ∤ k` and `k <= L-q-1`
(automatic here). Counts: `8803` window instances, `2300` covered by
`2k <= G-q`, `1078` covered by `s0 <= G-q-k` (all `1078` also covered by
`2k <= G-q`), `6503` covered by neither. The count is a finite exact
computation of the two arithmetic conditions, not a proof of the window
theorem.

## 3. Exact lag data

### 3.1 At `q = 12` (COMPUTED exact)

For the four non-orbit pairs at which primitive union words exist
(`(rho,k) = (2,30), (2,32), (10,28), (10,30)`; `24` words each, `96` in
total), each word's lag is `firstnonzero - (k-q)`:

| `(rho,k)` | `g_1` | `g_2` | words | lag min | lag max |
|---|---|---|---|---|---|
| `(2,30)` | `6` | `4` | `24` | `1` | `2` |
| `(2,32)` | `4` | `6` | `24` | `1` | `4` |
| `(10,28)` | `4` | `6` | `24` | `1` | `4` |
| `(10,30)` | `6` | `4` | `24` | `1` | `2` |

The exact `S0(12,2,k)` values are `20, 32, 44` at `k = 30, 42, 54`
(`= k-q+2`), reproducing the merged pins (R-O3KU, R-O3NO-1); `S0 <= k` holds
with room (`20 <= 30`). In every observed case `lag max = g_2 - 2` and
`lag min = 1`.

### 3.2 At `q = 20` (COMPUTED exact)

The family `p = p_1 + p_2` with `p_1` 4-periodic, `p_2` 10-periodic and
disjoint supports has `120` primitive words. Over the `8` non-orbit pairs
`(rho,k)` with `k in [2q+1,3q]` and `{g_1,g_2} = {4,10}`, the worst lag is
`8 = g_2 - 2`, attained by `p = 00110011001001100110` at `(rho,k) = (14,44)`
(first nonzero at `s = 32 = k-q+8`; `T_k = -cut_k = -4`).

So the lag is not a small constant: it is already `8` at `q = 20`, and any
constant lag bound must be at least `8`. The pattern `lag max = g_2 - 2` is an
observed regularity only; it is not proved, and the exact data at `q = 12`,
`rho = 2` is data, not a theorem.

## 4. What is missing: a middle-range identity

The middle block is `M_j := L_{k-q+j}`, `j = 0..q-1`. What is proved:

- **Remark MID-START (PROVED on audited REFL).** At a primitive union word
  with `q ∤ k` one has `L_{k-q} = 0`. *Proof.* Fix `s = k-q` and any `k'' =
  rho-k (mod q)` with `k'' >= k+1`. Since `k >= s+q`, Theorem REFL at a
  large enough `G` gives `L_s(q,rho,k)(p) = L_s(q,rho,k'')(p')` with
  `p'_j = p_{rho-1-j}` (both at the same `G`), and the limit form of the
  right side is `G`-free by M-IND. At `k''`, `g_1'' = g_2`, `g_2'' = g_1`,
  so `p'` has the same union support `H_1 u H_2`; hence its front form
  vanishes and `L_s(k'') = 0` for `s <= k''-q-1`, which contains
  `s = k-q`. `[]` The exact verifier's block D confirms it in the scan
  (`lag min = 1`, so no scanned word has `L_{k-q} != 0`);
- `L_k = -cut_k != 0` (Theorem MID-LAG);
- `L_{k+q} = L_k` (PERIOD).

What a constant lag bound needs is a statement excluding `q` consecutive
zeros of the block before `s = k`, e.g. an identity for `M_j` in terms of `p`
beyond `W`. The Fourier route that proves the front and tail periods cannot
supply it: the middle forms are **not** functions of `W` (merged computed
witness at `(q,rho,k,s) = (5,2,3,1)`: `00011` and `00110` share
`W = (2,1,0,0,1)` but have `L_1 = -2` and `-1`). The exact data of Sec. 3
suggests `S0 <= k-q+g_2-2` (equivalently lag `<= g_2-2`), which would be
`S0 <= k-(q-g_2+2)`; no proof is obtained (a proper divisor `g_2` of `q` is at
most `q/2` for even `q`, so the gain `q-g_2+2` is at least `q/2+2`).

Arithmetic of the S0 route (PROVED, elementary): if `S0 <= k-q+C` held, then
MID-COVER-LAG-type instances with `2k <= G-C` would be covered. With `C = q`
(Theorem MID-LAG) this is `2k <= G-q`; with the data value `C = 2` it would be
`2k <= G-2`, i.e. every window instance with `k <= (G-2)/2` (and at `k = G/2`,
`G` even, one has `rho = 2k (mod q)` and hence `g_1 = g_2`, so Corollary
SINGLE-LOCUS gives `S0 <= q <= k-q` for `k >= 2q+1` and that boundary instance
is covered too). This is why a constant lag bound is the exact missing input
for the `S0` route; it is not proved here, and the data value is not a
theorem.

## 5. Verification

[verify_506_x10_o3_frontperiod.py](verify_506_x10_o3_frontperiod.py)
(standard library only, exact integers, no randomness, no floating point in
any decision; every block value is compared with `PINS`; a failure raises
`CheckError` and `main` returns nonzero):

- **A** (`4736` naive checks, `39192` band checks). The fast big-integer
  correlation engine against the naive circular `n_11` loop, and the limit
  form against the published `E-ID-BAND` decomposition at `q <= 5`.
- **B** (`4608` front, `6416` tail). The audited front and tail polynomial
  forms at small `q`, every word, every `rho`, `k in [q+2,2q+2]`.
- **C** (`96` words, `7` pairs). Theorem MID-LAG at `q = 12` on the pinned
  union pairs `(2,30),(2,32),(10,28),(10,30),(4,30),(8,30),(6,20)` (`24`
  union words each at the first four, `0` at the last three): `T` is
  `g_2`-periodic, `T_k = T_s0 = -cut_k`, `cut_k > 0`, and the first nonzero is
  at `s <= k`.
- **D** (`maxlag = 4`, `minlag = 1`). The lag table of Sec. 3.1.
- **E** (`S0 = 20,32,44`). Exact `S0(12,2,k)` at `k = 30,42,54` by full
  enumeration of the `4092` primitive words, capped at `k` (a survivor at the
  cap raises instead of being miscounted), and `S0 <= k` asserted.
- **F** (`120` words, `8` pairs, worst lag `8`). The `q = 20` family of
  Sec. 3.2: the theorem is instantiated at a second `q` with a different gcd
  structure, and the worst lag is pinned.
- **H** (`8803/2300/1078/1078/6503`). The window cover counts of Sec. 2.4 by
  exact integer arithmetic, and `1078 = 1078` (every `s0`-covered instance is
  `2k <= G-q`-covered).
- **G** (`--mutate`, `7/7`). Semantic mutations, each of which must raise:
  the tail period with `g_1` instead of `g_2`; the front form past its range
  at `(q,rho,k,s,p) = (3,1,7,5,011)`; an `S0` pin off by one; the union census
  without the primitivity filter; the sign of ID-CUT flipped; a lag off by
  one; the tail formula used in the middle.

Peak memory `11.7` MB, far below `1.5` GB; the default run takes about
`2.5` s, far below `20` minutes. `python3 docs/research/verify_506_m2_gap_map.py`
prints `OK` and `python3 scripts/check-research-docs.py` passes.

## 6. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, `E16`), gap-map entry E16: after the merged O3
`k`-uniform `S0` audit (R-O3KU-1..3), prove a `k`-uniform bound on the lag of
the first nonzero after the front (`<= 2q`, `<= 3q-2` or a constant number of
lags), or the sharpest correct partial result with an exact statement of what
is missing, without claiming O3 closed and without starting `c = 3`.

**Result.** (i) **Theorem MID-LAG is proved** from audited imports:
`S0(q,rho,k) <= k` for every `q ∤ k`, `k >= 2q+1`, i.e. lag `<= q`. The
mechanism is `T_k = T_s0 = L_s0 = -cut_k != 0` at a primitive union word
(`g_2`-periodic tail plus ID-CUT plus CUT-A-KERNEL). This improves the audited
`S0 <= q+k-1` and the merged `S0 <= k+g_2-1`. (ii) Corollary MID-COVER-LAG
covers the window whenever `2k <= G-q`; in the pinned sample it covers `2300`
of `8803` instances against `1078` for MID-COVER-S0. (iii) Exact data: at
`q = 12` the lag maxima are `g_2-2` (`2` or `4`), and at `q = 20` the lag
already reaches `8`; the exact `S0(12,2,k) = 20, 32, 44` at `k = 30,42,54`
are reproduced. (iv) **What is missing:** a middle-range identity (the middle
forms are not functions of `W`), or any proof excluding `q` consecutive
middle zeros; a constant lag bound is OPEN, the observed `g_2-2` pattern is
unproved, and the data is not a theorem. `O3`/`E16` stay OPEN; no leaf
upgraded; milestone 2 not complete; `c = 3` NOT STARTED.

**Epistemic class.** Analytical proof: Theorem MID-LAG, Corollary FRONT-LAG,
Corollary MID-COVER-LAG (elementary arithmetic on the audited
LIMIT-REDUCTION), Remark MID-START (on the audited REFL). Exact finite
computations, complete only for the stated
ranges: verifier blocks A, B, C, D, E, F, H and the cover counts of Sec. 2.4.
Observed regularities, not theorems: `lag max = g_2-2` at the scanned pairs;
`S0 = k-q+2` at `q = 12`, `rho = 2`. Imported audited results at their audited
scope: FRONT-POLY, FRONT-ZERO, TAIL-SUPPORT, TAIL-POLY (LIMIT-FORM), PERIOD,
ID-CUT, CUT-A-KERNEL, S0-BOUND-MID, LIMIT-REDUCTION, EFORCE-ROTCLS,
SINGLE-LOCUS, REFL, M-IND, NO-UNIFORM (context), `E-ID-BAND`. No Lean, no
general lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; `G >= L`
(`h >= d`) where the two-arc instance is used; `G = rho (mod q)`; `d = q`;
binary alphabet; exact integer arithmetic; `p` ranges over every binary
`q`-periodic word; primitivity and non-orbit only where stated.

**Evidence.** Secs. 2-4 and
[verify_506_x10_o3_frontperiod.py](verify_506_x10_o3_frontperiod.py):
`78982` counted checks (`4736` naive engine, `39192` E-ID-BAND, `4608`/`6416`
front/tail, `96` union words over `7` pairs, the lag pins `4/1`, the exact
`S0` pins `20/32/44`, the `q = 20` family `120` words over `8` pairs with worst
lag `8`; the cover counts `8803/2300/1078/1078/6503`); `7/7` mutations
detected; `11.7` MB peak, `2.5` s. Plus the audited
statements of the `c = 2` chain listed in Sec. 1.

**Failed approaches.** None retried: `LIMIT-FORCE(1)` is false (R-O3RZ-1);
unrestricted periodicity is refuted and only the restricted PERIOD is used;
rotation closure is refuted at `q = 6`; the `q-1` route is refuted by the
merged `q = 12` witnesses; `LIMIT-Z` is not assumed. New here: a `k`-uniform
`S0` bound is impossible (merged NO-UNIFORM), so no attempt at one is made;
the middle-range Fourier route is blocked because the middle forms are not
functions of `W`; ID-CUT does not extend to the middle lag `s0-q` (checked
exactly: it fails at `(q,rho,k,s) = (2,1,3,1)`, `p = 01`, value `0` against
`-cut_k = -2`), so the middle cannot be attacked by the ID-CUT identity.

**Recommended next packet.** (i) An independent audit of this note and
verifier, in particular of Theorem MID-LAG's use of TAIL-SUPPORT at `s = k`
and of the `q = 20` family pins. (ii) A middle-range identity for `E_s`
(`s in [k-q,k-1]`): derive the `E-ID-BAND` case split at the boundary
`G-s-q in [A-q+1, A]` explicitly, e.g. by expressing `M_j` in terms of the
partial correlations of `p` over `[A-j, A+q-j)`, with the goal of proving
`S0 <= k-q+g_2-2` (the observed pattern) or at least `S0 <= k-1`. (iii) Only
then revisit the middle window.

**Branch and commit.** `research/506-s50-o3frontperiod-20261223`, based on
`origin/optimal-noisy`; this note, its verifier and the gap-map NOTE are
committed there (signed commit, `Co-authored-by` per AGENTS.md; see the branch
tip for the hash).
