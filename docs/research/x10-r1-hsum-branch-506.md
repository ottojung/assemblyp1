# Branch-scale `H_SUM^eta` at `eps = 1/20`: class sums are boundary values of one correlation, an equal-reads sandwich, and the positive `M = O(1)` regime (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note; independently audited in
[x10-r1-hsum-branch-audit-506.md](x10-r1-hsum-branch-audit-506.md)
(PASS with repairs R-B1-R-B4).** Packet
`hsum-branch` (issue #506, milestone 2), branch
`research/506-s50-hsumbranch-20261215`, based on `origin/optimal-noisy`
at `d7d7dae` (merge 170). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) —
exactly `eps = 1/20` symmetric substitution, primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output. No other noise rate is considered; no general lower bound and
no milestone completion is claimed.

Question (this packet): decide whether the branch-scale approximate
class sums `H_SUM^eta(b,B0)` (the weakened hypothesis of Theorem
ETA-SUFF in [x10-r1-hsum-506.md](x10-r1-hsum-506.md), as repaired to
branch scale by audit R-H1 in
[x10-r1-hsum-audit-506.md](x10-r1-hsum-audit-506.md)) can be computed in
worst-case `O(nL)` time; or prove it EQUIV-strength; or avoid class
sums for the `R1 (3C)` family by another certificate.

## 0. Verdict

| Item | Verdict | Where |
|---|---|---|
| Computability of branch-scale `H_SUM^eta` in `O(nL)` | **Open.** No algorithm is exhibited; no lower bound is proved. The question is reduced exactly to a per-read problem `BLOCK-SUM(b)` (up to the `n0` factor) | Theorems BOUNDARY, SANDWICH; `§5` |
| Sandwich | **Proved here.** `H_SUM => H_SUM^eta`, and `H_SUM^eta` re-proves exact `H_SUM` only with a `Theta(B0 n0(L,u))` time blow-up (not `H_SUM` itself), `n0 = ceil(10^7 b^2 L (u+lnL))` | Theorem SANDWICH (`§3`) |
| Consequence for binary cross-correlation | **Proved here.** `H_SUM^eta` gives BIN-CORR in `O(b^2 L^2 (u+lnL))` word-RAM time, not `O(L)`; no EQUIV-strength proof | Corollary SANDWICH-CORR (`§3.3`) |
| Positive regime | **Proved here** (range repaired R-B3). All class sums are computable exactly in `(M+1)L + O(L)` operations, `M = ceil((L-2)/b)`; hence `O(K)L` whenever `M <= K`, i.e. `L <= Kb+2` (equivalently `b >= (L-2)/K`). On `L <= (K+1)b` one still has `M <= K+1` and `O(K)L`. This is a `K`-parameterized family, not the uniform hypothesis `H_SUM`; the remaining open content is the growing-`M` regime `L/b -> infinity` | Theorem M-CONST (`§4`) |
| Exact core of the open problem | **`BLOCK-SUM(b)`** (`§5`): the `M` block sums of `R(s) = sum_t v_t u_{t+s}` (`v = u & shift_x u`) in `O(L)` per read. Known: `O(ML)`, FFT `O(L log L)`, `O(L)` for `M = O(1)`; at `b = 1` it is EQUIV (imported) | `§5` |
| Avoid class sums (packet goal (c)) | **Not attempted.** Nothing here changes what BRANCH-CHI uses | `§6` |

So the decision for this packet: **not decided**; the branch-scale
`H_SUM^eta` is not shown computable in `O(nL)` and not shown
EQUIV-strength. What is proved here is that it sits between exact
`H_SUM` (EQUIV, imported) and exact `H_SUM` at a `Theta(n0)`-factor
(strictness is not proved), that its per-read core is a precise
`M`-output problem, and that this core is linear-time in the
`M = O(1)` regime (for growing `M` it is open, not excluded).
**No milestone is complete.**

Companion finite verifier:
[`verify_506_x10_r1_hsum_branch.py`](verify_506_x10_r1_hsum_branch.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness; 170,617
exact checks; finite instances are labelled evidence for the listed
instances only).

Labels: **proved here**, **imported audited**, **verified finite**
(listed instances only), **open**, **context**.

## 1. Setting, model and imports

### 1.1 Computational model

Word RAM with word size `w = Theta(log(nL))` bits, `n` the number of
reads; one word holds an integer up to a polynomial in `nL` (counters up
to `mL <= nL`, prefix values up to `3L`, products `|J| * X~` up to
`bL <= L^2`).
The input is the `n` reads given as arrays of `L` bits each (hence
`nL` bits, `Theta(nL/w)` words), plus the integers `L`, `x`, `b` (and, in
the branch, `u` only through the tuple length). Preprocessing may use
`O(L)` words, and the output is `M = ceil((L-2)/b) <= L` values, one
word each. All time bounds are worst case over inputs.

### 1.2 Class sums and the branch-scale hypothesis

As in [x10-r1-hsum-506.md](x10-r1-hsum-506.md) `§1` (imported): `eps =
1/20`, `B0 = 2000`, `L1 = 5000`, `R1 (3C)` at the slice `B = L`
(`h = L`), lag set `A_x = Z_L \ {0,-x}`, `|A_x| = L-2`, partitioned into
`M = ceil((L-2)/b)` consecutive classes of sizes `<= b` differing by at
most one. For a read `u` and lag `a`,

```
F_a(u) = #{t in Z_L : u_t = u_{t+x} = u_{t+x+a} = 1}
       = sum_t v_t u_{t+x+a},        v_t := u_t u_{t+x},
```

and for `m` reads the normalized class sum is

```
X_J = (1/m) sum_{r=1..m} (1/|J|) sum_{a in J} F_a(u^(r)).
```

**`H_SUM(b,B0)`** (exact; [x10-r1-sound-506.md](x10-r1-sound-506.md)
`§0.2`, imported verbatim): for every `L > L1`, anchor `x in [1,B0]`,
integer `b >= 1` and every input, all exact normalized class sums in
worst-case `O(nL)` word-RAM operations, constant depending only on
`(b,B0)`.

**`H_SUM^eta(b,B0)`** (branch scale; hsum note `§1.3` with audit repair
R-H1): for every `L > L1`, `x in [1,B0]`, integer `u >= 3` and every
tuple of `m = n0(L,u) := ceil(C_s L (u + ln L))` reads, `C_s = 10^7 b^2`,
a deterministic algorithm outputs `X~_J` for every class `J` with
`max_J |X~_J - X_J| <= eta := 3/(20b)` in worst-case `O(mL)` time and
`O(L)` words of extra space. Inputs are `(reads, L, x, b)` only; no `h`,
no `B`, no `u`. Exact sums satisfy `eta = 0`, so `H_SUM => H_SUM^eta`.

### 1.3 Imports

| Import | Statement | Source | Status |
|---|---|---|---|
| (I-EQUIV) | Exact `H_SUM(b,B0)` is equivalent, for every fixed `b`, to worst-case linear-time BIN-CORR (binary cross-correlation at all lags) | [x10-r1-hsum-506.md](x10-r1-hsum-506.md) Theorem EQUIV, audit PASS | imported audited |
| (I-ETA) | `eta = 3/(20b)` suffices for BRANCH-CHI `(P-complete)` at the same `n0`, gates and `2^{-(u+4)}` allocation | hsum note Theorem ETA-SUFF + Corollary, audit PASS | imported audited |
| (I-PART) | Balanced consecutive partition: `M = ceil((L-2)/b)`, `b_max <= b`, `b_min >= b_max - 1`, `b_min >= b_max/2` for `b_max >= 2` | [x10-r1-bounded-506.md](x10-r1-bounded-506.md) `§2`, sound note `§2.1` | imported audited |
| (I-KINDS) | Named exact algorithms for the profile: per-class scans `Theta(nL^2/b)`, per-read FFT `Theta(nL log L)`, sparse `Theta(nL^2)`, word-packed `Theta(nL^2/w)` | bounded note Theorem B-comp | imported audited |
| (I-GAPR) | `gap_J >= (3/5)/b_max` for every `b`, `x` | [x10-r1-gap-fix-506.md](x10-r1-gap-fix-506.md), audit PASS | imported audited |
| (I-BUDGET) | `N*(L,L,2^-u) >= 10^-8 L(u+lnL)`; `n0 <= 2*10^15 b^2 N*` | sound note (I-X5), `§3.4` | imported audited |

Context only (not an import, not merged into `optimal-noisy`): the
sampling note `x10-r1-hsum-eta-506.md` on branch
`research/506-s50-hsumeta-20261214` and its audit
`x10-r1-hsum-eta-audit-506.md` on
`research/506-s50-hsumetaaudit-20261215` record that Hoeffding
sufficient counts for independent triple sampling exceed the read
budget by `Theta(L/b)`, that shared-position sampling and prefix-sum
class sums do not fit, and that none of these is a lower bound. This
note does not repeat those calculations; it records the exact
deterministic core they all circle around (`§5`).

## 2. Theorem BOUNDARY: class sums are boundary values of one correlation

Fix `L >= 2`, `x in [1,B0]` (so `1 <= x < L`), `b >= 1`, and a binary
read `u in {0,1}^L`. Put `v_t = u_t u_{t+x}` (indices in `Z_L`), let
`Q(q) = sum_{i<q} u_{i mod L}` for integers `q >= 0` (the cyclic prefix
extended by `Q(q+L) = Q(q) + |u|`), and define

```
G(s) = sum_t v_t Q(t+s)  (s >= 0),   R(s) = sum_t v_t u_{t+s}  (s in Z).
```

(`Q` is defined for `q >= 0`; extending it to all integers is possible but
not needed: `G` is used only at nonnegative arguments.)

`R` is `L`-periodic in `s`; `G` is **not** `L`-periodic in general:
`G(s+L) = G(s) + |u| sum_t v_t`, so only its difference `R` is periodic.
On the range used below (`s <= x+L`, `x < L`) one has `Q(t+s) <= 3L`,
hence `G(s) <= 3L^2` and `R(s) <= L`; both are `O(log L)` bits, i.e. a
constant number of `Theta(log(nL))` words (repair R-B1).

**Theorem BOUNDARY (proved here).** *Let `J` be one class of the
balanced partition of `A_x`, with lags `a_1 < ... < a_k` (consecutive in
`A_x`), and `S_J := sum_{a in J} F_a(u)`. Then*

- *(i) `R(s) = G(s+1) - G(s)` for every `s >= 0`;*
- *(ii) `S_J = G(x + a_k + 1) - G(x + a_1) - [a_1 <= L-x <= a_k] * R(0)`;*
- *(iii) `S_J = sum_{a in J} R(x+a)`.*

*Hence the whole class-sum vector is determined by the `M+1` values
`G(x + a^{(1)}), G(x + a^{(2)}), ..., G(x + a^{(M)}+1)` at the class
boundaries (one `O(L)` scan per value), and equivalently by the block
sums of `R` over the shifted partition `{(x+a) mod L : a in J}`.* The
`M+1` arguments are `x+f_1` and `x+l_j+1` for `j = 1..M`, where
`f_j`/`l_j` are the first/last lag of class `j`; when the hole `L-x` lies
strictly between two classes, `x+f_j = x+l_{j-1}+2` and
`G(x+f_j) = G(x+l_{j-1}+1) + R(0)` is one extra scan, already covered by
the `O(L)` term; the displayed `a^{(1)}, ..., a^{(M)}` is shorthand for
these class boundaries.

*Proof.* (i) `G(s+1) - G(s) = sum_t v_t (Q(t+s+1) - Q(t+s)) =
sum_t v_t u_{t+s}` since `Q(q+1) - Q(q) = u_{q mod L}`. (iii)
`F_a(u) = sum_t v_t u_{t+x+a} = R(x+a)`, so summing over `a in J` gives
(iii). (ii) By (i) and (iii), `G(x+a_k+1) - G(x+a_1) =
sum_{s=x+a_1}^{x+a_k} R(s) = sum_{a=a_1}^{a_k} R(x+a) =
S_J + [a_1 <= L-x <= a_k] R(x + (L-x))`, and `x + L - x = L = 0` in
`Z_L`. The lags `a` in the integer interval `[a_1,a_k]` that are not in
`J` are exactly the hole `L-x` when it lies there (classes are
consecutive in `A_x`; at most one class meets the hole, (I-PART)).
`[]`

Verifier [A] checks (ii) and [B] checks (iii) on 6,144 finite instances
(`L = 4..12`, `x in {1,2,3}`, `b in {1,2,3,5}`, all reads for `L <= 8`,
patterned reads above), with the hole correction exercised on 23
instances; [E] checks that the boundary implementation reproduces the
normalized sums `X_J` as exact `Fraction`s on 18,576 checks.

**Remark 2.1 (index forms).** With `P(q) = Q(q) mod L`-style linear
prefixes the same identity reads: class sums are differences of the
correlation of `v` with the prefix array of `u`, i.e. `M+1` entries of a
Toeplitz matrix-vector product (`M+2` across the hole). `R` is `L`-periodic
and is the difference of `G` (`G(s+1)-G(s) = R(s)`; `G` itself is not
periodic, R-B1), so (iii) is a partition of the cyclic correlation `R`
into `M` blocks (the points `x` and `0` are deleted; `0` lies inside one
block when the hole is inside a class and on a boundary when it is
between classes).

## 3. Theorem SANDWICH: branch-scale `eta` is between exact `H_SUM` and its `n0`-fold version

**Theorem SANDWICH (proved here from `§1` definitions).** *Fix
`b >= 1`, `B0 >= 1`.*

- *(i) `H_SUM(b,B0) => H_SUM^eta(b,B0)`.*
- *(ii) `H_SUM^eta(b,B0) =>` exact class sums for every input, anchor
  and read in worst case `O(B0 * n0(L,u) * nL)` word-RAM time, i.e.
  `H_SUM(b,B0)` with its `O(nL)` bound relaxed by the factor
  `Theta(B0 n0(L,u)) = Theta(b^2 L (u + lnL))` (`B0` constant).*

*Proof.* (i) is immediate (`eta = 0`). (ii) Fix one read `u` of length
`L` and one anchor `x`. Feed `H_SUM^eta` the tuple of `m = n0(L,u)`
copies of `u` (a legal input: any tuple of `m` reads). All copies are
equal, so the exact class sum of the tuple is `X_J = (1/m) sum_r
(1/|J|) sum_{a in J} F_a(u) = (1/|J|) sum_{a in J} F_a(u) = k_J/|J|`
with `k_J` an integer. The algorithm returns `X~_J` with
`|X~_J - k_J/|J|| <= eta`, hence `| |J| X~_J - k_J | <= |J| eta <=
b eta = 3/20 < 1/2` (using `|J| <= b`, (I-PART)), so
`k_J = round(|J| X~_J)` is recovered exactly. One call costs
`O(mL) = O(n0 L)`; over `n` reads and `B0` anchors this is
`O(B0 n0 nL)`. `[]`

**Remark 3.1 (sharpness of the constant).** The rounding uses only
`|J| eta < 1/2`. Hence (ii) holds verbatim for every `eta' <= 3/(20b)`
(packet's `eta/2` slack included), and `eta = 3/(20b)` is the audited
choice (I-ETA); the sandwich does not depend on the Bernstein constants.

**Remark 3.2 (randomized variant).** If `H_SUM^eta` is replaced by a
randomized algorithm with failure probability `delta` per input (the
allocation `delta <= 2^{-(u+4)}` is what the packet's goal (a) allows),
(ii) still holds with probability `1 - delta` per call: on the
all-equal-reads input the rounding step is deterministic given the
algorithm's `eta`-accurate output. Randomization does not change the
sandwich.

### 3.3 Corollary SANDWICH-CORR

**Corollary (proved here from (I-EQUIV) and Theorem SANDWICH).**
*`H_SUM^eta(b,B0)` gives BIN-CORR of length `L` in worst-case
`O(b^2 L^2 (u + lnL))` word-RAM time (fixed `b`, `u`).*

*Proof.* Recover exact `H_SUM` by (ii) and apply the forward direction
of (I-EQUIV), whose encoding uses a single read of length
`Lambda = 3 S L + O(b + L1) = O(L)` at anchor `x = 1` (`S = S(b)` fixed):
cost `O(n0(Lambda,u) * Lambda) = O(b^2 L^2 (u + lnL))`. `[]`

This is quadratic, not linear: it is the precise sense in which the
branch-scale hypothesis is **not shown EQUIV-strength** here. The
obstruction to a linear-time replication reduction is arithmetic, not
conjectural: a legal `H_SUM^eta` instance with `Lambda`-bit reads contains
`m = n0(Lambda,u)` reads; its input alone is
`m Lambda = Omega(b^2 Lambda^2 (u + ln Lambda))` bits, and the call's
`O(nL)` word-RAM budget is `O(m Lambda)` word operations. A linear-time
reduction making calls of lengths `Lambda_1, ..., Lambda_k` therefore has
`sum_i m_i Lambda_i = O(L w) = O(L log L)` in word-RAM units (each call's
instance is `m_i Lambda_i` bits, i.e. `m_i Lambda_i / w` words,
`w = Theta(log L)`), hence
`sum_i Lambda_i^2 (u + ln Lambda_i) = O(L log L / b^2)` and a fortiori
`sum_i Lambda_i^2 <= O(L log L / (b^2 u))`; in particular the replication
route `Lambda = Theta(L)` is far outside linear cost. No counting
obstruction beyond this is proved here: short calls are cheap, and whether some
reduction assembles a length-`L` convolution from many short instances is
**open** (none is claimed or refuted here).

## 4. Theorem M-CONST: the positive regime `M = O(1)`

**Theorem M-CONST (proved here).** *For every `L >= 2`, `x in [1,B0]`,
`b >= 1` and read `u`, the balanced class sums `S_J` are computable exactly
in at most `(M+1) L + O(L)` word-RAM additions and `O(L)` extra words,
`M = ceil((L-2)/b)`. Hence for every `K >= 1` and every `L <= Kb+2`
(equivalently `b >= (L-2)/K`), all class sums are exact in
`(K+1)L + O(L) = O(K)L` operations per read. On the larger range
`L <= (K+1)b` one has `M <= K+1` and cost `(K+2)L + O(L) = O(K)L`.
This does **not** establish the uniform hypothesis `H_SUM(b,B0)`, whose
constant may depend only on `(b,B0)`: the displayed constant is `O(K)`
with `K ~ L/b`.*

*Proof.* By Theorem BOUNDARY (ii) it suffices to evaluate `G` at the
`M+1` boundaries: each `G(s) = sum_t v_t Q(t+s)` is `L` products and
additions after one `O(L)` prefix computation, and the `M+1` boundary
values plus the `M` subtractions (and at most one hole correction
`R(0)`, one `O(L)` term) cost at most `(M+1)L + O(L)`. With
`b >= (L-2)/K`, `M = ceil((L-2)/b) <= K`; conversely `M <= K` is exactly
`L <= Kb+2`. For `L <= (K+1)b`, `M <= K+1`, so the cost is at most
`(K+2)L + O(L)`. The constant is `O(K)`, i.e. it depends on the ratio
`L/b`, not only on `(b,B0)`; M-CONST therefore does not prove the uniform
`H_SUM` hypothesis. `[]` Verifier [D] checks `M <= K` and the cost bound
at `b = ceil((L-2)/K)` for `K in {1,2,3,4,10}` and several `L` (it does
not test the larger range `L <= (K+1)b`, where the note's original
`M <= K` claim fails; audit counterexample `K=1, b=3, L=6, M=2`).

**Remark 4.1.** For a fixed `b`, M-CONST gives an `O(K)L` bound on each
range `L <= Kb+2` (and `O(K)L` on `L <= (K+1)b`), with a constant that
grows with `K ~ L/b`. It does not prove the uniform hypothesis
`H_SUM(b,B0)`. The remaining content is the growing-`M` regime
`L/b -> infinity`, where `M = Theta(L/b)`.

## 5. The exact open core: `BLOCK-SUM(b)`

**Problem `BLOCK-SUM(b)`.** *Given `L`, `x in [1,B0]`, `b >= 1` and a
binary read `u` of length `L`, output all `M = ceil((L-2)/b)` class sums
`S_J` exactly in worst-case `O(L)` word-RAM time and `O(L)` extra space.*

By Theorem BOUNDARY this is equivalently: the `M+1` boundary values of
`G`; or the `M` block sums of `R(s) = sum_t v_t u_{t+s}` over the shifted
classes. Its relation to the packet's question is exact:

- `BLOCK-SUM(b) => H_SUM^eta(b,B0)` (compute exactly, sum over reads);
- `H_SUM^eta(b,B0) => BLOCK-SUM(b)` with the time bound `O(L)` relaxed
  to `O(n0(L,u) L)` (Theorem SANDWICH (ii), one call per read).

So the branch-scale question is `BLOCK-SUM(b)` up to the `n0` factor.
What is known about `BLOCK-SUM(b)`:

| Statement | Status |
|---|---|
| `b = 1`: `BLOCK-SUM(1)` is exact `H_SUM(1,B0)`, equivalently linear-time BIN-CORR | (I-EQUIV), **open** |
| `M = O(1)` (`b >= (L-2)/K`): `O(L)` | Theorem M-CONST, **proved here** |
| General `b`: `O(ML) = O(L^2/b)` per read | Theorem BOUNDARY, **proved here** |
| General `b`: `O(L log L)` per read (FFT of the profile, then prefix sums) | (I-KINDS) kind (ii), imported audited |
| General `b`: `O(L)` for `2 <= b << L` | **open** |

The `b = 1` case is the full-strength profile: `F_a = R(x+a)` for all `a`
is exactly the family of binary correlations (I-EQUIV). The `M = O(1)`
case is linear. For general `b` the displayed `O(ML)` and `O(L log L)` are
**both upper bounds** (the better is `O(min(ML, L log L))`), not a
lower-upper bracket: neither is a lower bound, and the only trivial lower
bound is the output size `Omega(M) = Omega(L/b)` (plus reading the input).
It is a subset-output Toeplitz problem (Remark 2.1), and no method in the
notes computes it in `O(L)` for unbounded `M`; the imported refutations
cover kinds (i)-(iv) and the first-stage shapes at the `N*` scale, and the
sampling counts of the context notes are sufficient-condition counts, not
lower bounds (repair R-B4).

**Remark 5.1 (sampling shape, for the record).** With `m = n0` reads, a
per-read estimate of `X_J` from `s` uniformly sampled positions `t`
(all `M` window sums at a sampled `t` cost `O(M)` with a prefix array),
has per-read variance `<= L^2/s` and range `L`; Bernstein gives failure
at most `2 exp(-m s eta^2 / (2L^2)) = 2 exp(-112500 s (u+lnL)/L)`
exactly (`10^7 * 9/800 = 112500`; the `eta L/3` term of the denominator
only improves this), so reaching `2^{-(u+4)}` needs
`s = Omega(L ln(2M/delta)/(112500 (u+lnL)))` and the cost ratio to the
`mL` budget is `L ln(2M/delta)/(112500 b (u+lnL))`, unbounded in `L`.
This is a sufficient-count calculation of the same `Theta(L/b)` shape as
the context notes, not a lower bound. Verifier [D] checks the exact
coefficient `112500`.

## 6. What is not established

- No `O(nL)` algorithm for branch-scale `H_SUM^eta` at fixed `b` with
  `L/b -> infinity`: `BLOCK-SUM(b)` is open (`§5`).
- No lower bound: neither for `H_SUM^eta`, nor for `BLOCK-SUM(b)`, nor
  for BIN-CORR. The sandwich and the cost accounting of `§3.3` are
  reductions and blow-up statements only.
- No EQUIV-strength proof for `H_SUM^eta`; conversely no proof that it is
  strictly weaker. `H_SUM => H_SUM^eta`, and `H_SUM^eta` re-proves exact
  `H_SUM` only at a `Theta(B0 n0)` time factor, is all that is proved.
- Packet goal (c) (avoid class sums by another certificate for the
  `R1 (3C)` family) is **not attempted**; BRANCH-CHI's use of class sums
  is unchanged, and `H_SUM^eta` remains its single hypothesis (I-ETA).
- No statement about other noise rates, no fixed-`L` extension, no
  general lower bound, no milestone completion.

## 7. Finite evidence

`python3 docs/research/verify_506_x10_r1_hsum_branch.py` (standard
library, exact integers/`Fraction`s, no floating point in decisions, no
randomness; **170,617 exact checks**):

- **[A]** Boundary identity Theorem BOUNDARY (ii), 6,144 instances; the
  hole correction is exercised on 23 instances.
- **[B]** Block identity Theorem BOUNDARY (iii), same 6,144 instances.
- **[C]** Rounding constants `|J| eta <= 3/20 < 1/2` for `b <= 500`,
  `|J| <= b`; exact rounding `round(|J| X~) = k` on 18,445 exact
  Fraction checks at worst-case `+/- eta` perturbations; equal reads give
  `X_J = k_J/|J|` exactly.
- **[D]** Operation counts (exact integers): `M = ceil((L-2)/b)`;
  boundary `(M+1)L`, direct `L(L-2)`, bitset `L(L-2)/64`, radix-2 FFT
  `L log2 L`; `M <= K` and cost `<= (K+1)L` at `b >= (L-2)/K`; the
  Bernstein coefficient `112500`.
- **[E]** Reference implementation (Theorem BOUNDARY) against the
  definition `X_J = (1/m) sum_r (1/|J|) sum_{a in J} F_a` as exact
  `Fraction`s, 18,576 checks.
- **[F]** Branch-scale blow-up: `n0 = ceil(10^7 b^2 L(u+lnL))` and the
  equal-reads reduction cost `n0 * L` per read.
- **[G]** Partition facts: `M` classes, cover of `A_x` in order,
  `b_max <= b`, sizes differ by at most one, at most one class meets the
  hole.

Finite checks are evidence for the listed instances only; the universal
statements are proved in `§§2-5`.

## 8. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
  decide whether the branch-scale `H_SUM^eta(b,B0)` (normalized class
  sums to error `3/(20b)` at `m = n0` reads in `O(nL)`) is computable,
  or prove it EQUIV-strength, or avoid class sums for `R1 (3C)`.
- **Result.** (1) Theorem BOUNDARY (**proved here**): class sums are the
  `M+1` boundary values of `G(s) = sum_t v_t Q(t+s)`, equivalently the
  `M` block sums of the cyclic correlation `R(s) = sum_t v_t u_{t+s}`
  (one hole correction at most). (2) Theorem SANDWICH (**proved here**):
  `H_SUM => H_SUM^eta`, and `H_SUM^eta` re-proves exact `H_SUM` only at a
  `Theta(B0 n0(L,u))` time factor via equal-reads rounding
  (`|J| eta <= 3/20 < 1/2`), and hence BIN-CORR in `O(b^2 L^2 (u+lnL))`;
  not EQUIV-strength by this route, with the arithmetic obstruction to
  linear-time replication recorded. (3) Theorem M-CONST (**proved here**):
  exact class sums in `(M+1)L + O(L)` operations; `O(K)L` for `M <= K`,
  i.e. `L <= Kb+2` (and `O(K)L` on `L <= (K+1)b`). This is a
  `K`-parameterized bound, not the uniform `H_SUM`; the open content is
  `L/b -> infinity`. (4) The exact open core is named `BLOCK-SUM(b)`
  (`§5`); `b = 1` is EQUIV (imported), `M = O(1)` is linear (proved),
  general `b` has the two upper bounds `O(L^2/b)` and FFT `O(L log L)`
  with no nontrivial lower bound. No milestone completion.
- **Epistemic class.** Research note. Theorems BOUNDARY, SANDWICH and
  M-CONST are **proved here** from the imported audited facts of `§1.3`;
  finite checks are **verified finite** evidence for listed instances
  only. Independently audited (see the audit note); no Lean/kernel check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)` at
  `h = L = B`, `L > L1`, `x in [1,B0]`, fixed `b`; word-RAM
  `Theta(log(nL))` words with reads given as arrays; imports
  (I-EQUIV), (I-ETA), (I-PART), (I-KINDS), (I-GAPR), (I-BUDGET) at their
  audited scopes.
- **Evidence.** `§§1-5`; verifier
  [verify_506_x10_r1_hsum_branch.py](verify_506_x10_r1_hsum_branch.py)
  (170,617 exact checks, all sections [A]-[G] pass);
  `python3 scripts/check-research-docs.py` passes; `git merge-tree`
  into `origin/optimal-noisy` clean (recorded at commit time).
- **Failed approaches.** Direct profile `O(nL^2)`; FFT `O(nL log L)`
  (over by `Theta(log L)`); per-class scans `O(nL^2/b)`; bitset
  `O(nL^2/w)` (all imported (I-KINDS)); sampling and shared-position
  reuse (context notes, sufficient counts over budget by `Theta(L/b)`,
  not lower bounds); replication to linear-time convolution (blocked by
  the `n0` blow-up, `§3.3`); prefix-sum class sums given the profile
  (`O(L)` but they do not compute the profile, `§2`).
- **Recommended next packet.** (a) `BLOCK-SUM(b)`: an `O(L)`-per-read
  algorithm for the `M = Theta(L/b)` block sums of a binary correlation
  (a subset-output Toeplitz method outside kinds (i)-(iv)), or a proof
  that it is EQUIV-strength for every fixed `b >= 2` (e.g. by recovering
  individual lags from several anchors); (b) a length-`h` accepting
  certificate for `B > L`; (c) `X9'` on `R1reg \ W_R1`.
- **Branch and commit.** `research/506-s50-hsumbranch-20261215`, based
  on `origin/optimal-noisy` at `d7d7dae`; commits signed (Otto Jung,
  GPG `-S`, co-authored by the managed agent identity); pushed to origin
  (verified with `git ls-remote`); no merge into `main`; no GitHub post.
