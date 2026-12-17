# O3 `c = 2`, `q ∤ m`: the single-lag Laplacian claim at `s = G-d` first fails at `m = 25`; exact counterexamples, the exact surviving range, and the corrected negative-definiteness statement (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-17** ([x10-o3-rotcls3-506-review.md](x10-o3-rotcls3-506-review.md),
PASS with repairs R-O3RC3-1 to R-O3RC3-6 below). No Lean formalization, no
milestone completion, no leaf upgraded. Issue #506, milestone 2, exactly
`eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3rotcls3-20261217`, based on the integration tip that
contains `origin/optimal-noisy`.

**Audit repair note (2026-12-17, R-O3RC3-1 to R-O3RC3-6).** Independently
audited in [x10-o3-rotcls3-506-review.md](x10-o3-rotcls3-506-review.md) with
[verify_506_x10_o3_rotcls3_audit.py](verify_506_x10_o3_rotcls3_audit.py)
(written from scratch, no code shared with the packet verifier).
R-O3RC3-1: connectivity of `{w > 0}` is claimed only for non-orbit `k`
(Sec. 3 says so, the verdict table and the ledger did not); for an orbit `k`
it already fails at `m = 13`, `L = 11`, `d = 2`, `u = 1`, `k = 1` (`q = 2`).
Nonnegativity does hold for every `k`.
R-O3RC3-2: "from `m = 25` on" and "from `m = 28` on" are first occurrences,
not monotone thresholds: in the scan `m <= 40` no negative weight occurs at
`m = 28` and no disconnected non-orbit positive graph at `m = 29` (the
disconnectedness recurs only at `m = 32, 36, 38, 40`). The title, the
verdict rows and the failed-approaches line (which said `m = 27` for
disconnectedness) are narrowed accordingly.
R-O3RC3-3: in the Sec. 4.1 proof the termwise equality
`Delta_j (p_{j+r}+p_j) = p_{j+r}^2 - p_j^2 = 0` is false for binary `p`; the
correct termwise value is `Delta_j`. The sum over `j < d` vanishes because
`Delta` is `q`-periodic with `sum_{j<q} Delta_j = 0`.
R-O3RC3-4: the sentence "Block B-F use the identity" is false: the packet
verifier's blocks use the `C2-DEFECT` formula, not the zone identity. The
identity is checked independently in the audit verifier (Block D).
R-O3RC3-5: the Sec. 4.3 identity `sum_{edges} (p_i-p_j)^2 = (1/2) sum_c
(p_c-p_{c+k})^2` has a spurious factor `1/2`: with edge multiplicities
`a_ij`, `sum_{i<j} a_ij (p_i-p_j)^2 = sum_c (p_c-p_{c+k})^2 = -p^T a p`
(at `q = 3`, `k = 1`, `p = (1,0,0)` both sides are `2`).
R-O3RC3-6: the packet verifier's Block F kernel regression used `s = 13`
instead of the stated `s = G-d = 17` (both happen to vanish). The verifier is
repaired to use `G - d`; no count changes. No theorem, proof step or finite
count changes otherwise.

**Later repair note (2026-12-17, R-O3R4-6).** The split
`D_{G-d} = -T A_k - C` of Sec. 4.3 defines `C`; with the slip-corrected
correction the exact leading coefficient is `(T-D0) A_k`, i.e.
`C := w - (T-D0) A_k` ([x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md)
Sec. 2.4, audited in
[x10-o3-rotcls4-506-review.md](x10-o3-rotcls4-506-review.md)). The
introduction's summary sentence "negative semidefinite" is too strong: the
quadratic form is not negative semidefinite at `m = 25`, `L = 21`, `d = 4`,
`k = 2` (`v = (119,-9,126,0)`, `v^T M v = 1008 > 0`), and only the binary
reading `D_{G-d}(p) <= 0` for `p in {0,1}^q` is supported. No theorem, proof
step or finite count of this note changes.

This packet continues the `c = 2` chain after the audited packets
[x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) (R-A1..R-A4),
[x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) (R-LF1..R-LF2),
[x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md) (R-RC1-1..R-RC1-6) and
[x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) (R-O3RC2-1..R-O3RC2-5). It
uses only the repaired statements: `E-SYSTEM` is unconditional (proved from
lag-validity alone, R-O3RC2-1); `E-ID` is computed only; the `Q-BLOCK`
no-kernel claim holds only at `a0 = 1` (R-O3RC2-2); the uniform `p·e`
coefficient is `2 (sum_c p_c) sum_t e_t` (R-O3RC2-3); Lemma `D-D` and Theorem
`ROT-CLS-ZERO` hold as repaired (Lemma D-D is the `s = d` identity, and
`ROT-CLS-(1)` is proved when `q | m`).

The packet asked, in order: (1) prove that `-D_{G-d}` is a Laplacian
`sum w_ij (p_i - p_j)^2` with `w_ij >= 0` and connected `{w > 0}` for every
non-orbit rotation `k`, which would settle `ROT-CLS-(1)` for `h < 2d`; (2) if
so, push to `h >= 2d`; (3) alternatively prove `E-ID` for binary anagrams and
that the E-system forces the `q`-orbit; (4) only if `ROT-CLS-(1)` is fully
proved for `q ∤ m`, start the junction census.

What is obtained: (1) is **REFUTED in general**. The Laplacian shape
`-D_{G-d} = sum_{i<j} w_ij (p_i - p_j)^2` holds with *rational* weights, but
the weights are **not all nonnegative** (first at `m = 25`; not monotone,
no negative weight occurs at `m = 28`), and `{w > 0}` is **not always
connected for non-orbit `k`** (first at `m = 28`; for orbit `k` already at
`m = 13`); exact counterexamples are given in Sec. 2. The claim does hold for
**every** instance with `m <= 24` (Sec. 3, exhaustive over every `u` and
every `k`; connectedness only for non-orbit `k`). The form is nevertheless
**negative semidefinite with kernel contained in the words of period `< q`**
in every scanned instance, so `D_{G-d} < 0` still holds at `p = u^infty` for
every non-orbit `k`; this is verified for every `u` up to `m = 40` (default)
and `m = 64` (extended). That is finite evidence, not a proof, so
`ROT-CLS-(1)` for `q ∤ m` stays **OPEN**. (2) is not started (it is
conditional on (1)). (3) is not started. (4) is not started. **O3 stays
OPEN.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `-D_{G-d}` is a Laplacian with `w_ij >= 0` for every instance | **REFUTED** in general: first counterexample `m = 25`, `L = 21`, `d = 4`, `u = 1000`, `k = 2`, `w_12 = -1/2` (COMPUTED exact, Sec. 2.1) |
| 2 | `{w > 0}` is connected for every non-orbit `k` | **REFUTED** in general: first non-orbit counterexample `m = 28`, `L = 24`, `d = 4`, `u = 1000`, `k = 2`, two components (COMPUTED exact, Sec. 2.2); for orbit `k` it already fails at `m = 13`, `L = 11`, `d = 2`, `u = 1`, `k = 1` |
| 3 | The same two statements for every instance with `m <= 24`, every `u`, every `k` | **HOLDS** for nonnegativity with every `k`, and for connectedness with every non-orbit `k` (COMPUTED exact, exhaustive; `1983` forms, Sec. 3); connectedness for orbit `k` is false from `m = 13` |
| 4 | `-D_{G-d} = sum w_ij (p_i - p_j)^2` with rational (signed) weights | **HOLDS** in every scanned instance; `w` is affine in `G` and its `G`-slope is the cycle Laplacian of `<k>` (COMPUTED exact, Sec. 4) |
| 5 | `D_{G-d}(p) <= 0` for every binary `q`-periodic `p`, with equality only for `minperiod(p) < q` | **COMPUTED exact** for every `u` and every non-orbit `k`, `m <= 40` (default) and `m <= 64` (extended), Sec. 5. Not proved |
| 6 | `D_{G-d}(u^infty) < 0` for every non-orbit `k` (single-lag separation) | **COMPUTED exact**, every `u`, `m <= 40` / `m <= 64`; extends the imported `m <= 26` range |
| 7 | `ROT-CLS-(1)` for `q ∤ m` | **OPEN**: no proof; no counterexample in the scanned range |
| 8 | `(S-spectrum)` / `(BAD-FIBRE)` at `c = 2` | **NOT STARTED** (Q1 is open) |
| 9 | `K = 1` equation of `HIGH-ID` | **NOT STARTED** |
| 10 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with the reduction
`S = X A`, `T = X X` (Lemma `C2-FORM`): `m` with `5m < 6L`, `d in [1, m)`,
`G = m - d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z` a multiset permutation of `P`,
`S = w + v + z`, `T = w + w`, and `h := m - L`. In the regime `G >= L`
one has `h >= d` and `m > 6d`.

The defect is `b := (v z) - w`, a length-`m` word, and

```
D_s := n_11(S,s) - n_11(T,s)
     = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m` (Lemma `C2-DEFECT`, binary alphabet). A gap word is
**lag-valid** when `D_s(z) = 0` for every `1 <= s < L`. For `z = rot_k(P)`
write `e_t := z_t - P_t` for `t in [0, G)` and `Delta_j := p_{r+j} - p_j`;
then `b = Delta ++ e`, `Delta` is `q`-periodic with `sum_{j<q} Delta_j = 0`,
and `sum_t e_t = 0` (anagram).

The exact statement under study ([x10-o3-lagfib-506.md](x10-o3-lagfib-506.md)
Sec. 3.4, as repaired):

> **ROT-CLS-(1).** For every `G >= L` instance and every `k in [0, G)` with
> `q ∤ k` and `q ∤ (G-k)`, some lag `1 <= s < L` has `D_s(rot_k(P)) != 0`.

The lag studied in the previous packets and here is `s = G - d = m - 2d`;
it satisfies `1 <= s < L` exactly in the range `h < 2d` (with `h >= d` in
the two-arc regime). All statements below are about this single lag unless
stated otherwise. `p` is always a binary `q`-periodic word; `p = u^infty`
is the instance word.

## 2. Refutation of the nonnegative-Laplacian claim

### 2.1 First negative weight: `m = 25`

**COMPUTED exact.** For `m = 25`, `L = 21`, `d = 4`, `u = 1000`
(`q = 4`, `G = 21`, `r = 1`, `s = G - d = 17`) and `k = 2` (non-orbit:
`k mod q = 2`, `G mod q = 1`), the unique weights with
`-D_{G-d} = sum_{i<j} w_ij (p_i - p_j)^2` are

```
w_01 = 0,  w_02 = 17/2,  w_03 = 1/2,  w_12 = -1/2,  w_13 = 15/2,  w_23 = 0.
```

So `w_12 < 0`: `-D_{G-d}` is not a nonnegative Laplacian. The representation
is unique (the differences `(p_i - p_j)^2` are linearly independent as
functions on `{0,1}^q`), so this is not a choice of basis. The same instance
also has `D_{L-1} = 0` (the imported single-lag counterexample of the
O3-lagfib note) and `D_{G-d}(u^infty) = -9 < 0`, so it does not refute
`ROT-CLS-(1)`; it refutes the Laplacian route.

The previous packet's verifier confirms the same: its own
`laplacian_data` helper returns `None` on this instance (its checked range is
`m <= 17`).

### 2.2 First disconnected positive graph for a non-orbit `k`: `m = 28`

**COMPUTED exact.** For `m = 28`, `L = 24`, `d = 4`, `u = 1000`
(`q = 4`, `G = 24`, `r = 0`, `s = 20`) and `k = 2` (non-orbit: `k mod q = 2`,
`G mod q = 0`), the weights are

```
w_02 = w_13 = 10,   all other w_ij = 0.
```

The graph `{w > 0}` has the two components `{0,2}` and `{1,3}`. The word
`p = u^infty = 1000 1000 ...` is non-constant on the component `{0,2}`
(`p_0 = 1`, `p_2 = 0`), so `D = -10 < 0` still holds. This shows that
connectedness of `{w > 0}` also fails beyond the audited range, independently
of the sign failure (first for a non-orbit `k` at `m = 28`; for an orbit `k`
it already fails at `m = 13`).

### 2.3 What the refutation does and does not show

It does **not** refute `ROT-CLS-(1)`: for every non-orbit `k` in the scanned
instances the single lag `s = G-d` is nonzero at `p = u^infty` (Sec. 5), and
no lag-valid non-orbit rotation exists in the scanned range. It refutes the
claim that this single lag is a Laplacian with nonnegative weights, which was
the proposed proof shape for `h < 2d` (rotcls2 note Sec. 2.5, verdict item 7).
The audited statement there was explicitly COMPUTED for `m <= 17`; the exact
thresholds are now known: the nonnegative-Laplacian statement holds exactly
through `m = 24` (first failure `m = 25`) and connectedness for non-orbit `k`
through `m = 27` (first failure `m = 28`); neither statement is monotone in
`m`.

## 3. The exact surviving range: `m <= 24`

**COMPUTED exact, exhaustive over every `u` and every `k`** (connectedness:
every non-orbit `k`). For every
`G >= L` instance with `5m < 6L`, every `d in [1, h]`, every
`u in {0,1}^d \ {0}` and every `k in [0, G)` such that `1 <= G-d < L`
(`h < 2d`) and `m <= 24`:

- `-D_{G-d} = sum_{i<j} w_ij (p_i - p_j)^2` with no constant and no linear
  part beyond the Laplacian one, and **all `w_ij >= 0`**;
- `{w > 0}` is **connected** for every non-orbit `k`.

There are `1983` such `(m,L,d,u,k)` forms (each checked on all `2^q` binary
`q`-periodic `p`). The first failure of the first statement is `m = 25`
(Sec. 2.1), the first failure of the second is `m = 28` (Sec. 2.2).

## 4. The exact shape of `D_{G-d}` and its leading part

### 4.1 Zone decomposition (PROVED identity)

**PROVED HERE.** In the regime `m > 6d`, with `s = G - d`, the defect is

```
D_s = sum_{j<d} Delta_j e_{G-2d+j}
    + sum_{t<d} e_t (p_t + p_{t+r})
    + sum_{t<d} e_t e_{G-d+t}
    + 2 sum_{t=d}^{G-2d-1} e_t p_{t+d}
    + sum_{t=G-2d}^{G-1} e_t (p_{t-r} + p_t),
```

all `p` and `Delta` indices modulo `d` (equivalently modulo `q`).

*Proof.* In `D_s`, the bracket `w_{j-s} + w_{j+s}` (indices mod `m`) is
`p_{j+r} + p_j` for `j < 2d`, `2 p_j` for `2d <= j < G-d`, and
`p_{j-r} + p_j` for `j >= G-d`; the middle range is nonempty because
`G > 5d`. The `j < d` terms of the first range carry `b_j = Delta_j`, the
`d <= j < 2d` terms carry `b_j = e_{j-d}`; the quadratic part `Q_s` has
`m - s = 2d` terms, `sum_{j<2d} b_j b_{j+m-2d}`, i.e. `sum_{j<d} Delta_j
e_{G-2d+j} + sum_{t<d} e_t e_{G-d+t}`. Finally `Delta_j (p_{j+r} + p_j)
= p_{j+r}^2 - p_j^2 = Delta_j` for binary `p`, and `sum_{j<d} Delta_j = 0`
because `Delta` is `q`-periodic with zero period sum. `[]`

The identity is checked exactly in this audit's verifier (Block D compares
it with `C2-DEFECT` for every `u`, `k` and binary `q`-periodic `p` with
`m <= 40`). The present packet verifier does not test the identity itself:
its Block A compares `C2-DEFECT` with the direct `2m`-circular-word count, and
Blocks B-F use the `C2-DEFECT` formula, not the zone identity.

### 4.2 Residue counting (PROOF SKETCH)

Every summand of Sec. 4.1 is `q`-periodic in its running index, so each
range contributes a *count* of each residue mod `q` times a fixed polynomial.
For the uniform part `e_t = p_{t+k} - p_t` (ignoring the slip at `t >= G-k`),
the counts are `d/q` for the three `d`-ranges, `2d/q` for the `V`-range, and
`floor((G-3d)/q) + [c < rho]` for the `IV`-range. Collecting
`sum_c p_{c+alpha} p_{c+beta} = S_{beta-alpha}` gives

```
D_uni = 2 (S_k - |p|) (G - d - rho) / q + 2 sum_{c<rho} (p_{c+k} p_c - p_c),
S_k := sum_c p_c p_{c+k}.
```

The last sum is the partial-period boundary of the `IV`-range (there are
`floor((G-3d)/q) + [c < rho]` occurrences of residue `c` there); it is not a
slip correction.

The slip (`e_t = p_{t+k-rho} - p_t` for `t >= G-k`) adds corrections supported
on the last `k` values of each range; they are sums of `q`-periodic terms over
ranges whose endpoints are affine in `G`. This is where the `G`-linear weights
come from. The bookkeeping is implemented exactly in the symbolic
computation below; I did not finish a hand transcription of the correction
terms, so the closed form is **COMPUTED**, not proved here.

### 4.3 The leading part is the cycle Laplacian (COMPUTED exact)

**COMPUTED exact.** Write `G = qT + rho` and `w_ij = T a_ij + c_ij`. For every
`q in [3, 7]`, `d in {q, 2q}`, every `rho in [0, q)`, every `k in [0, q)`
with `k mod q != 0`, and every `T` in the scanned range (`m > 6d`), the
matrix `a` is exactly the Laplacian of the union of the cycles generated by
`k` on `Z_q`: each coset of `<k>` gets the cycle `x, x+k, x+2k, ...` with
edge weight `1` (so `a` has `q` unit edges, with multiplicity when the cycle
is shorter). Equivalently

```
D_{G-d} = -T A_k - C,   A_k = cycle Laplacian of <k>,
sum_{i<j} a_ij (p_i - p_j)^2 = sum_c (p_c - p_{c+k})^2 = -p^T a p,
and the kernel of A_k is the space of words invariant under the shift by k
(dimension gcd(q,k)).
```

The last kernel statement is standard (`A_k` is the Laplacian of the cycles
of `<k>`); the identification `a = A_k` is the computed part. The uniform
formula alone would give slope `2`, not `1`: the slip corrections contribute
`-1` times the cycle Laplacian, which is a useful sanity shape for any future
proof.

## 5. The corrected statement: negative semidefiniteness on minimal-period words

**COMPUTED exact, exhaustive over every `u` and every non-orbit `k`.** For
every `G >= L` instance with `5m < 6L`, every `d`, every `u`, every
`k in [0,G)` with `k` not in the `q`-orbit, and every `m <= 40` (default) /
`m <= 64` (extended):

- `D_{G-d}(p) <= 0` for **every** binary `q`-periodic `p`, and
  `D_{G-d}(p) = 0` only if `minperiod(p) < q`;
- in particular `D_{G-d}(u^infty) < 0`, so `s = G-d` witnesses
  `ROT-CLS-(1)` at this lag.

This extends the imported single-lag separation (`m <= 26`) to `m <= 40` /
`m <= 64`, and adds the all-`p` kernel statement. It is finite evidence: it
does not prove `ROT-CLS-(1)` for `q ∤ m`, and O3 stays open. The all-`p`
statement is checked once per `(m, d, k, q)` (the form depends only on these,
not on the specific `u`: two `u`'s with the same minimal period give the same
function on `{0,1}^q`), while the separation statement is checked for every
`u`.

The natural corrected conjecture is:

> **CONJECTURE (corrected Laplacian).** For every instance and every
> `k in [0,G)`, `D_{G-d}(p) <= 0` on binary `q`-periodic words, and
> `D_{G-d}(p) = 0` only if `minperiod(p) < q` (i.e. the kernel is contained
> in the words of smaller period).

The computed data are consistent with it, but it is not proved. If it held,
`ROT-CLS-(1)` would follow for every `h < 2d` instance with `q ∤ k`. The
kernel is **not** exactly the space of words of period dividing `gcd(q,k)`:
at `m = 25`, `d = 4`, `k = 19` (`gcd(4,19) = 1`) the word `p = 0101`
(period `2`) has `D_{G-d} = 0` (verifier Block F). Only the containment in
`period < q` is supported.

## 6. What is not done

- No proof of `ROT-CLS-(1)` for `q ∤ m`. The single-lag route is refuted as a
  proof shape; a proof would need the kernel statement of Sec. 5 in general,
  or a different lag combination.
- Goal 2 (`h >= 2d`) not started; goal 3 (`E-ID` for binary anagrams, then
  the E-system forces the `q`-orbit) not started; goal 4 (junction census)
  not started. `E-ID` remains computed only (R-O3RC2-1), the no-kernel
  claim remains confined to `a0 = 1` (R-O3RC2-2).
- No Lean, no milestone completion, no leaf upgraded.

## 7. Verification

`python3 docs/research/verify_506_x10_o3_rotcls3.py` (standard library only,
exact integers, no randomness, no floating point in any decision; every
instance scan enumerates every `u`):

- **A** (`230`). `C2-DEFECT` against the direct `2m`-circular-word `n_11`
  difference, every `u`, every `k`, every `s`, `m <= 10`.
- **B** (`8`). The two counterexamples of Sec. 2: the exact weights at
  `m = 25` (`w_12 = -1/2`, positive graph connected, actual rotation
  separated) and at `m = 28` (two components); plus the check that
  `D_{G-d}(u^infty) < 0` there.
- **C** (`1983`). The surviving range of Sec. 3: every `u`, every `k`,
  `m <= 24`.
- **D** (`24520` at `m <= 40`; `1296330` at `m <= 64`). Sec. 5: separation for
  every `u` and every non-orbit `k`, and the all-`p` nonpositivity/kernel
  check.
- **E** (`12976`). Sec. 4.3: the `G`-slope of `w` is the cycle Laplacian, for
  `q <= 7`, `d in {q, 2q}`, every `rho`, every `k`, several `T`.
- **F** (`11`). Regressions: the pinned weights `(4,5,3)` at `m = 19`,
  `d = 3`, `u = 100`, `k = 2`; the `m = 37` example `D_6 = 0`, `D_2 = 1`;
  the `m = 25` and `m = 28` examples with `D_{L-1} = 0`; the kernel
  counterexample `m = 25`, `d = 4`, `k = 19`, `p = 0101` with `D_{G-d} = 0`
  although `gcd(4,19) = 1`.

Default run: `45865` checks, `OK`, about `9` s. `--extended` runs Block D to
`m = 64` (about `65` s for Block D on billy-dev). Peak memory is a few tens
of MB, far below `2 GB`.

## 8. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`, case
`c = 2`, in order: (1) prove that for the lag `s = G-d` the form `-D_{G-d}`
is `sum w_ij (p_i - p_j)^2` with `w_ij >= 0` and `{w > 0}` connected for every
non-orbit `k`, which settles `ROT-CLS-(1)` for `h < 2d` (state the exact
range), or give the exact counterexample; (2) if so, push to `h >= 2d`;
(3) alternatively prove `E-ID` for binary anagrams and that the E-system
forces the `q`-orbit; (4) only if `ROT-CLS-(1)` is fully proved for `q ∤ m`,
start the junction census.

**Result.** (1) **Refuted in general.** `-D_{G-d}` is a Laplacian with
rational weights, but the weights are negative at `m = 25` (`L = 21`,
`d = 4`, `u = 1000`, `k = 2`: `w_12 = -1/2`) and the positive graph is
disconnected at `m = 28` for a non-orbit `k` (`L = 24`, `d = 4`,
`u = 1000`, `k = 2`: `w_02 = w_13 = 10`). The claim holds exhaustively for
`m <= 24` (every `u`; nonnegativity for every `k`, connectedness for every
non-orbit `k`; `1983` forms). The correct surviving statement is negative
semidefiniteness with kernel the words of period `< q`: verified for every
`u` and non-orbit `k`, `m <= 40` (default) and `m <= 64` (extended), which
also gives `D_{G-d}(u^infty) < 0` (single-lag separation, extending
`m <= 26`). The `G`-slope of `w` is the cycle Laplacian of `<k>` (computed,
`q <= 7`). (2), (3), (4) **not started.** `ROT-CLS-(1)` for `q ∤ m` stays
open. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Epistemic class.** Analytical proofs: the zone decomposition (Sec. 4.1).
Exact finite computations complete for the stated ranges only: the two
counterexamples, the `m <= 24` exhaustive scan, the negative-semidefiniteness
and separation scans, the cycle-Laplacian slope. A proof sketch with no
completed hand proof: the residue counting of Sec. 4.2. A conjecture with
computed support only: the corrected Laplacian (Sec. 5). Imported audited
results at their audited scope: `TWO-ARC-CLASS`, `C2-FORM`, `C2-DEFECT`,
Lemma `D-D`, `ROT-CLS-ZERO`, `E-SYSTEM`, `ZERO-LAG`, `LAG-FIBRE`. No general
lower bound, no Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; the all-words fibre
convention of `C_506` only where the actual class is invoked (not used here);
`5m < 6L`; binary alphabet in the defect and finite sections; `G >= L`
(`h >= d`, `m > 6d`) in the two-arc sections; exact arithmetic; no primitivity
assumed in the combinatorial statements.

**Evidence.** Secs. 2-5 and
[verify_506_x10_o3_rotcls3.py](verify_506_x10_o3_rotcls3.py) (`45865` exact
checks at the default bounds, `OK`; Block D `1296330` forms at `--extended`).
The imported statements are the audited ones of
[x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md),
[x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) and their reviews.

**Failed approaches.** (i) The single-lag `s = G-d` Laplacian as a proof of
`ROT-CLS-(1)` for `h < 2d`: refuted beyond `m = 24` (negative weights, first
at `m = 25`) and beyond `m = 27` (disconnected positive graph for non-orbit
`k`, first at `m = 28`; neither failure is monotone). (ii) Reading
`-D_{G-d}` as a
nonnegative Laplacian in general: the exact `m = 25` counterexample above.
(iii) A `q`-periodic weighted lag combination (imported): the `p·e` boundary
survives. (iv) The E-system as a complete sufficient system (imported): not
proved.

**Recommended next packet.** (i) Prove the corrected Laplacian conjecture
(Sec. 5) from the residue counting, or find a counterexample to
`D_{G-d}(p) = 0` at `minperiod(p) = q`; the exact formula machinery of Sec. 4
is the concrete starting point (`D = -T A_k - C` with `A_k` known).
(ii) Alternatively prove `E-ID` for binary anagrams and then the E-system
forces the `q`-orbit. (iii) Only then the junction census. (iv) `c = 3` not
started.

**Branch and commit.** `research/506-s50-o3rotcls3-20261217`, based on the
integration tip containing `origin/optimal-noisy`; this note, its verifier
and the O3 gap-map update are committed on that branch (signed commit,
`Co-authored-by` per AGENTS.md).
