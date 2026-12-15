# `BLOCK-SUM(b)` at `eps = 1/20` is EQUIV-strength for every fixed `b`: block sums of one binary correlation encode linear binary cross-correlation (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note; not yet independently audited.** Packet
`blocksum` (issue #506, milestone 2), branch
`research/506-s50-blocksum-20261215`, based on `origin/optimal-noisy`.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
— exactly `eps = 1/20` symmetric substitution, primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output. No other noise rate is considered; no general lower bound and
no milestone completion is claimed.

Question: in the exact open core `BLOCK-SUM(b)` of
[x10-r1-hsum-branch-506.md](x10-r1-hsum-branch-506.md) `§5` (the `M =
Theta(L/b)` block sums of the binary cyclic correlation
`R(s) = sum_t v_t u_{t+s}`, `v = u & shift_x(u)`, in `O(L)` per read for
fixed `b >= 2` and growing `M`), can `BLOCK-SUM(b)` be computed in
`O(L)` on the word RAM, or is it EQUIV-strength? Is there a lower bound
in a restricted model? Can the `R1 (3C)` branch avoid `BLOCK-SUM`
entirely?

## 0. Verdict

| Item | Verdict | Where |
|---|---|---|
| `BLOCK-SUM(b)` vs. linear-time `BIN-CORR`, every fixed `b >= 1` | **EQUIV-strength, proved here**: `BLOCK-SUM(b,B0)` in worst-case `O(L)` iff `BIN-CORR` in worst-case `O(L)`. The forward direction is the audited spaced encoding of [x10-r1-hsum-506.md](x10-r1-hsum-506.md) `§2.1` applied to one read; the reverse is elementary | Theorem EQUIV-BLOCK (`§2`) |
| `b >= 2` sweeter than `b = 1`? | **No**: the equivalence holds for every fixed `b`, so all `b` are equally hard. An `O(L)` `BLOCK-SUM(b)` for any fixed `b >= 2` is a linear-time `BIN-CORR` algorithm | Corollary EQUIV-ALL-B (`§2.3`) |
| `BLOCK-SUM(b)` computable in `O(L)`? | **Open**, exactly as `BIN-CORR` is: no `O(L)` algorithm is known and no nontrivial lower bound is known. The known upper bounds are `O(min(ML, L log L)) = O(min(L^2/b, L log L))` per read | `§2.3`, `§4` |
| `H_SUM^eta(b,B0)` after EQUIV-BLOCK | **Still open.** It is solvable using `BLOCK-SUM` (exact sums per read), and `BLOCK-SUM` is solvable using it only at the `Theta(n0)` replication cost; EQUIV-BLOCK does not settle it because that reduction costs `O(n0 L)`, not `O(L)` | `§3` |
| Packet (a): an algorithm outside kinds (i)-(iv) | **None found.** The polyphase identity reduces `BLOCK-SUM(b)` to `b` convolutions of length `L/b` (`O(L log L)` by FFT, `O(L^2/b)` direct); the `v = u & shift_x(u)` structure gives nothing because the encoding family contains arbitrary `BIN-CORR` instances | `§4` |
| Packet (c): restricted-model lower bound | **Proved in two stated restricted models (audit repairs R-QS, R-IM)**: class-sum-query certificates need `Omega(M)` queries in the worst case (`O(1)` chosen classes do not suffice; randomized form bounds the worst-case query count), and `q` non-adaptive interval measurements have at most `2q+1` atoms, so `q >= (M-1)/2` (adaptive idealized measurements locate the spike in `O(log M)` queries but presuppose `R`). No word-RAM lower bound | `§5` |
| Avoid `BLOCK-SUM` on `R1 (3C)`? | **Not proved.** `O(1)` chosen class sums are insufficient (`§5`); a randomized sketch with a proved branch-scale error would itself be an `H_SUM^eta` algorithm, and no `O(L)`-evaluable such sketch is known. `CHI_u` gives `(P-sound)` but not the `argmax` for `(P-complete)` | `§6` |

The decision for this packet: the **exact per-read core is settled as
EQUIV-strength for every fixed `b`**, so the `b >= 2` dimension offers no
easiness, but the **branch-scale approximate multi-read question
`H_SUM^eta` remains open**. Nothing here proves `H_SUM^eta`, an `O(nL)`
algorithm, a word-RAM lower bound, or milestone completion.

Companion finite verifier:
[verify_506_x10_r1_blocksum.py](verify_506_x10_r1_blocksum.py)
(standard library only; exact integers; no floating point in any
decision; no randomness; **1,000,093 exact checks**). Finite instances
are labelled evidence for the listed instances only.

Labels: **proved here**, **imported audited**, **verified finite**
(listed instances only), **open**, **context**.

## 1. Setting, model and definitions

### 1.1 Word-RAM model

As in [x10-r1-hsum-branch-506.md](x10-r1-hsum-branch-506.md) `§1.1`
(imported): word size `w = Theta(log(nL))` bits, one word holds an
integer polynomial in `nL`; the read is an array of `L` bits; `O(L)`
extra words are allowed; time bounds are worst case; constants may
depend on the fixed parameters `(b,B0)`.

### 1.2 The objects

Fix `L >= 2`, anchor `x in [1,B0]` with `x < L`, integer `b >= 1`, and a
binary read `u in {0,1}^L`, indices in `Z_L`. As in the branch note
`§1.2` (imported definitions):

```
v_t = u_t u_{t+x},                 R(s) = sum_t v_t u_{t+s}  (s in Z_L),
A_x = Z_L \ {0,-x},                |A_x| = L-2,
F_a(u) = sum_t v_t u_{t+x+a} = R(x+a)  (a in A_x),
S_J = sum_{a in J} F_a(u),
```

where `A_x` is partitioned into `M = ceil((L-2)/b)` consecutive classes
`J_1,...,J_M` of sizes `<= b` differing by at most one (balanced
partition, imported `(I-PART)`).

**Problem `BLOCK-SUM(b,B0)`** (the branch note `§5`, imported
verbatim). *Given `L`, `x in [1,B0]`, `b >= 1` and a binary read `u` of
length `L`, output all `M = ceil((L-2)/b)` exact class sums `S_J` in
worst-case `O(L)` word-RAM time and `O(L)` extra space.*

**Problem `BIN-CORR`** ([x10-r1-hsum-506.md](x10-r1-hsum-506.md) `§1.3`,
imported). *Given `p, q in {0,1}^L`, compute `c_k = sum_{i=0}^{L-1-k}
p_i q_{i+k}` for all `k = 0,...,L-1` in worst-case word-RAM time.*

**Hypothesis `H_SUM^eta(b,B0)`** (branch note `§1.2`, imported verbatim
from the hsum note with audit repair R-H1). *For every `L > L1`, `x in
[1,B0]`, integer `u >= 3` and every tuple of `m = n0(L,u) :=
ceil(C_s L (u + ln L))` reads (`C_s = 10^7 b^2`), a deterministic
algorithm outputs `X~_J` for every class with `max_J |X~_J - X_J| <=
eta := 3/(20b)`, `X_J = (1/m) sum_r (1/|J|) sum_{a in J} F_a(u^(r))`, in
worst-case `O(mL)` time and `O(L)` extra words.*

### 1.3 What is imported

| Import | Statement | Source | Status |
|---|---|---|---|
| (I-EQUIV) | Exact `H_SUM(b,B0)` is equivalent, for every fixed `b`, to linear-time `BIN-CORR`; the forward direction uses `m = 1` read and anchor `x = 1` | [x10-r1-hsum-506.md](x10-r1-hsum-506.md) `§2.1`, audited in [x10-r1-hsum-audit-506.md](x10-r1-hsum-audit-506.md) | imported audited |
| (I-BOUNDARY) | `S_J = G(x+a_k+1) - G(x+a_1) - [a_1 <= L-x <= a_k] R(0)`, `G(s) = sum_t v_t Q(t+s)`, `Q` the cyclic prefix; and `S_J = sum_{a in J} R(x+a)` | [x10-r1-hsum-branch-506.md](x10-r1-hsum-branch-506.md) Theorem BOUNDARY, re-audited in [x10-r1-hsum-branch-reaudit-506.md](x10-r1-hsum-branch-reaudit-506.md) (PASS) | imported audited |
| (I-SANDWICH) | `H_SUM => H_SUM^eta`, and `H_SUM^eta` re-proves exact `H_SUM` at a `Theta(B0 n0(L,u))` time factor by equal-reads rounding (`|J| eta <= 3/20 < 1/2`) | branch note Theorem SANDWICH, re-audited (PASS) | imported audited |
| (I-KINDS) | Named exact algorithms for the profile: per-class scans `Theta(nL^2/b)`, per-read FFT `Theta(nL log L)`, sparse `Theta(nL^2)`, word-packed `Theta(nL^2/w)` | [x10-r1-bounded-506.md](x10-r1-bounded-506.md) Theorem B-comp | imported audited |
| (I-PART) | Balanced consecutive partition facts: `M = ceil((L-2)/b)`, `b_max <= b`, sizes differ by at most one, at most one class meets the hole `L-x` | branch note `§1.3` | imported audited |

### 1.4 The read law has full support (context)

The branch's reads are iid noisy rotations of a `3C` molecule under
symmetric substitution at `eps = 1/20`. Every binary word `u` has
positive probability under every truth (each base can be observed as `C`
or not with positive probability), so "for every binary read" is the
support of the read law. Correctness, however, is required only with
probability `1-delta`; the time bound is worst case. This distinction
is used honestly in `§2.4`.

## 2. Theorem EQUIV-BLOCK

**Theorem EQUIV-BLOCK (proved here).** *Fix `b >= 1` and `B0 >= 1`. The
following are equivalent:*

- *(i) `BLOCK-SUM(b,B0)` is computable in worst-case `O(L)` word-RAM
  time and `O(L)` space for every `L`, `x in [1,B0]` and read `u`;*
- *(ii) `BIN-CORR` is computable in worst-case `O(L)` word-RAM time.*

*The constants may depend on `b`. The forward direction uses only the
anchor `x = 1`.*

### 2.1 Forward: `BLOCK-SUM(b,B0) =>` linear `BIN-CORR`

This is the spaced encoding of (I-EQUIV) specialized to one read; I
re-derive it here because the point is that it consumes **block sums
only**.

Let `S = S(b)` be the smallest even integer `> b` (`S = 2` for `b = 1`,
`S = 4` for `b in {2,3}`, `S = 6` for `b in {4,5}`, ...). Given
`p, q in {0,1}^L`: if `L <= L1` compute `c_k` naively in
`O(L^2) <= L1 * L = O(L)`. Assume `L > L1`. Put

```
beta   = S L + S + 2            (even),
Lambda = max(beta + 2 S L + b + 16, L1 + 2),
u_{S i} = p_i,  u_{S i + 1} = 1        (0 <= i < L),
u_{beta + S j} = q_j                 (0 <= j < L),
u_t = 0 otherwise.
```

Then `Lambda = O(b L)` (since `S <= b+2`), `Lambda > L1`, and
`u in {0,1}^Lambda`. Run `BLOCK-SUM(b,B0)` on `u` with anchor `x = 1`
and length `Lambda`; it returns every `S_J` in `O(Lambda) = O(L)` time
(`b` fixed).

**Targets.** `a_k := beta - 1 + S k`, `k = 0,...,L-1`. Targets differ by
`S > b >= |J|-1`, so each class contains at most one target (this uses
only consecutiveness and `|J| <= b`, (I-PART), hence neither balanced
placement matters). Let `J_k` be the class containing `a_k`.

**Isolation claim.** `S_{J_k} = c_k` and `F_{a'}(u) = 0` for every
`a' in J_k`, `a' != a_k`.

*Proof.* Write `v_t = u_t u_{t+1}` (here `x = 1`). Nonzero `v_t` occur
only at:

- `t = S i`: `v_t = p_i * 1 = p_i`;
- `t = S i + 1` with `S = 2`: `v_t = 1 * u_{S(i+1)} = p_{i+1}` (`p_L := 0`);
  with `S >= 4`: `v_t = 1 * u_{S i+2} = 0`, since `S i+2` is neither a
  block-`A` position nor one past one;
- all other `t`: `u_t = 0` or `u_{t+1} = 0` (in block `B`, `t = beta+S j`
  has `u_{t+1} = 0` as `S >= 2`).

For `a' in J_k`, `|a' - a_k| <= b-1 < S`. Take `t = S i`. The third
position `s = t+1+a'` does not wrap modulo `Lambda`:
`s <= S(L-1)+1+a_k+b-1 = S(L-1)+a_k+b <= beta + 2S(L-1) + b - 1 < Lambda`
(as `a_k <= beta-1+S(L-1)` and `Lambda >= beta + 2SL + b + 16`), and
`s >= beta - b + 1 > S L + 1`
(as `beta - b + 1 >= S L + 3` since `S > b`), so `s` is outside block
`A`. In block `B`/padding, `u_s = q_j` iff `s = beta + S j`, i.e. iff
`a' = beta - 1 + S(j-i)`. With `|a'-a_k| = S|j-i-k| <= b-1 < S` this
forces `j = i+k` and `a' = a_k`; if `i+k >= L` then `s` is in zero
padding, matching the zero extension in `c_k`. Hence the `t = S i`
terms contribute exactly `c_k` to `F_{a_k}` and `0` to every other
`a' in J_k`. If `S >= 4` there are no remaining `v_t`; if `S = 2`
(i.e. `b = 1`) then `J_k = {a_k}` is a singleton and the `t = 2i+1`
terms land at the odd offset `beta + 2(i+k) + 1` of the `B` region,
where `u = 0` by construction. `[]`

Class identification: the partition boundaries of `A_1` are computed in
one increasing sweep in `O(Lambda)`; the `a_k` increase, so one monotone
pointer assigns each `k` its class in total `O(Lambda)`. Finally
`c_k = S_{J_k}` (one word), so the output is `c_0,...,c_{L-1}` in
`O(Lambda) = O(L)` worst-case time. `[]`

Verifier [A] checks the isolation claim and the class-sum equality on
3,760 exact instances (all `p,q` for `L <= 4`, patterned for `L = 5,6,7`,
`b in {1,2,3,4,5}`, both balanced placements), 14,680 target lags.

### 2.2 Reverse: linear `BIN-CORR => BLOCK-SUM(b,B0)`

Given `u`, `x`, `b`: compute `v_t = u_t u_{t+x}` in `O(L)`. The profile
`R(s) = sum_t v_t u_{t+s}` is the cyclic correlation of `v` and `u`,
which splits into two linear cross-correlations,

```
R(s) = sum_{t=0}^{L-1-s} v_t u_{t+s} + sum_{t=L-s}^{L-1} v_t u_{t+s-L}
     = lin(v,u,s) + lin(u,v,L-s)          (s = 0,...,L-1),
```

where `lin(p,q,k) = sum_i p_i q_{i+k}` (zero extension) and the second
term is `0` at `s = 0`. Each term is an instance of `BIN-CORR` on length
`L` binary inputs, so by (ii) all `R(s)` cost `O(L)`. Then the class sums
are prefix sums of `R` over `A_x` in increasing order,
`S_J = sum_{a in J} R(x+a)` (I-BOUNDARY (iii)), in `O(L)` additions.
Total `O(L)` worst case, `O(L)` space. `[]`

Verifier [B] checks the split identity and `S_J = sum_{a in J}
R(x+a)` against the direct definition on 17,408 exact instances
(`L = 3..8` exhaustive, `L = 9..12` patterned, `x in {1,2,3,L-1}`,
`b in {1,2,3,5}`, both placements).

### 2.3 Corollary EQUIV-ALL-B and what the equivalence says

**Corollary EQUIV-ALL-B (proved here).** *For every fixed `b >= 1`,
`BLOCK-SUM(b,B0)` is in `O(L)` iff `BIN-CORR` is in `O(L)`. In
particular the `b >= 2` instances are EQUIV-strength, not easier than
`b = 1`.*

Equivalently, `BLOCK-SUM(b)` is exactly as hard as computing all lags of
a binary correlation: the balanced partition into `M = Theta(L/b)`
blocks of size `<= b` does not hide the convolution, because the encoding
of `§2.1` places exactly one target lag per block and makes every other
lag of that block vanish identically.

What it does **not** say: it is not a lower bound. No general word-RAM
lower bound for convolution is known (imported, [x10-r1-sound-506.md](x10-r1-sound-506.md)
`§3.0`), so `BLOCK-SUM(b)` could be linear exactly if `BIN-CORR` is.
The known upper bounds per read are `O(M L) = O(L^2/b)` (direct, using
(I-BOUNDARY)) and `O(L log L)` (FFT), i.e. `O(min(L^2/b, L log L))`;
for fixed `b` the direct bound is `Theta(L^2)`.

### 2.4 The average-case caveat (honest scope)

Theorem EQUIV-BLOCK is a statement about the all-inputs exact problem.
The branch needs correctness only with probability `1-delta` over the
read law, while the time bound is worst case. The read law has full
support (`§1.4`), but an algorithm could in principle be `O(L)` on every
input while being exact only on the high-probability reads and wrong on
the rare encoded ones. EQUIV-BLOCK does not exclude such an
average-case algorithm, and none is constructed here. Within the
audited branch proof the hypothesis is the all-inputs `H_SUM^eta`, so
the worst-case statement applies there.

## 3. The branch-scale question after EQUIV-BLOCK

The branch note's sandwich (I-SANDWICH) gives, for fixed `b`:

- `BLOCK-SUM(b) => H_SUM^eta(b,B0)`: compute exact class sums per read,
  then sum over the `m` reads; error `0 <= eta`, cost `O(mL)`;
- `H_SUM^eta(b,B0) => BLOCK-SUM(b)` at `O(n0(L,u) L)` per read: feed
  `n0` copies of one read, round `|J| X~_J` to the nearest integer
  (`|J| eta <= 3/20 < 1/2`).

Combining with Theorem EQUIV-BLOCK:

- an `O(nL)` algorithm for `H_SUM^eta` would give `BLOCK-SUM` in
  `O(n0 L) = O(b^2 L^2 (u+lnL))`; since `BLOCK-SUM` already has the
  `O(L log L)` FFT bound, this is not a contradiction and does **not**
  prove `H_SUM^eta` EQUIV-strength;
- an `O(L)` algorithm for `BLOCK-SUM` would give `H_SUM^eta` in `O(nL)`;
  by EQUIV-BLOCK that is exactly a linear-time `BIN-CORR` algorithm.

So the exact per-read core is EQUIV, and the only slack left between it
and the branch-scale hypothesis is the `Theta(n0)` replication factor
(equivalently, the approximation `eta` at exactly `n0` reads). Whether
that slack is real, i.e. whether `H_SUM^eta` is strictly weaker than
`H_SUM`, is **open**; EQUIV-BLOCK neither proves nor refutes it. No
milestone is complete.

## 4. Packet (a): attempts at an `O(L)` algorithm

### 4.1 Polyphase identity: block sums are a decimated correlation

Let `L = b K` (the general `L` has the same shape with one remainder
class). For `c in [0,b)` and `k in Z_K` put `R_c(k) = R(kb+c)`,
and for `r in [0,b)` let `v_r(i) = v_{ib+r}`, `u_s(i) = u_{ib+s}` be the
polyphases. Then (exact, verifier [B2])

```
R_c(k) = sum_{r=0}^{b-1} corr(v_r, u_{(r+c) mod b}, k + floor((r+c)/b)),
corr(A,B,k) = sum_{i in Z_K} A(i) B(i+k).
```

Hence the `M = Theta(L/b)` block sums are prefix sums of `b`
correlations of length `K = L/b` each. Costs: direct `b K^2 = L^2/b`;
FFT `b * O(K log K) = O(L log(L/b)) = O(L log L)` for fixed `b`; word
packing does not reduce the exponent (`Theta(L^2/w)`, (I-KINDS)). None is
`O(L)`, and for fixed `b` the FFT bound is `Theta(L log L)`.

Equivalently (I-BOUNDARY): the class sums are the `M+1` boundary values
of `G(s) = sum_t v_t Q(t+s)`, and `G(s+1) - G(s) = R(s)`, so computing
`G` at the boundaries is the same decimated-correlation problem. No
sum-over-blocks identity removes the convolution.

### 4.2 The structure `v = u & shift_x(u)` does not help

The encoding of `§2.1` produces, for `b >= 2` (`S >= 4`), a legal read
`u` whose `v` has support exactly `{S i : p_i = 1}` and whose `B` block
carries an arbitrary `q`.
As `p, q` range over all binary pairs, these encoded reads realize
arbitrary `BIN-CORR` instances inside the `BLOCK-SUM` input family.
Therefore any `O(L)` algorithm exploiting only the structure
`v = u & shift_x(u)` would already be a linear-time `BIN-CORR`
algorithm. No such algorithm is known.

### 4.3 Bit-parallel packing

With `w = Theta(log(nL))`-bit words, the direct computation packs `w`
positions per word. For one block `J`, the window sums of `u` over `J`
need `log b` bits per field; summing them against `v` costs
`O(b L / w)` word operations per block in the straightforward packing,
so all `M` blocks cost `O(M b L / w) = O(L^2/w)`, the imported kind (iv),
not `O(L^2/(b w))`. The reason is that `M * b = Theta(L)`: the total
number of lag positions is `L-2` regardless of the block size, so
packing parallelizes over positions but not over blocks. No packing
gives `O(L)`.

### 4.4 Conclusion for (a)

No algorithm outside kinds (i)-(iv) is found, and by Theorem
EQUIV-BLOCK none can exist without solving the open linear-time
`BIN-CORR` problem.

## 5. Packet (c): restricted-model statements

These are deliberately restricted models; they are **not** word-RAM
lower bounds and do not contradict the `O(L)` target or the FFT bound.

### 5.1 Class-sum-query certificates (Model QS)

Fix `L`, `x`, `b`, `M`. Idealize the class sums by the first-order model

```
query J  ->  B_J + gamma * [a0 in J],
```

where `a0` is the spike lag, `B_J` a known background, `gamma > 0` the
class gap (`(3/5)/b_max` in the branch, (I-GAPR)). A certificate may
query classes adaptively and must output the class of `a0`.

**Lemma QS (proved here; randomized form repaired by audit R-QS).**
*Deterministically, every certificate makes at least `M-1` queries in
the worst case. Randomized form: an algorithm making at most `q`
queries on every run (every `a0`, every seed) and correct with
probability `>= 1-delta` for every `a0` satisfies `q >= (1-delta)M - 1`.
Remark: the bound is on the worst-case query count; the expected-count
form is false — random-permutation search uses `(M+1)/2` queries in
expectation with `delta = 0` (audit checker [D6]).*

*Proof.* After `q <= M-2` background answers, at least two classes are
unqueried; their answer vectors are identical (all `B_J`), so one
output cannot be correct for both (deterministic case). Randomized
case: fix the seed and let `Q_bg` be the query set on the
all-background path (every answer `B_J`). Every `a0` outside `Q_bg`
follows that same path, so this seed is correct for at most
`|Q_bg| + 1 <= q + 1` values of `a0` (the queried classes, plus the one
it guesses). Summing `Pr[correct | a0] >= 1-delta` over all `a0` gives
`M(1-delta) <= q + 1`. `[]`

Verifier [D] checks the combinatorial counts. Consequence: **`O(1)`
chosen class sums cannot locate the spike**, for any fixed `b`; the
full set of `M = Theta(L/b)` classes is necessary in this model. This
does not say that computing the `M` class sums requires `M L` time:
`BLOCK-SUM` computes them all in `O(L)` given the correlation, and the
open part is producing the correlation.

### 5.2 Interval measurements (Model IM)

A measurement is `I -> C(I) + gamma [a0 in I]` for an interval `I` of
lags, `C` known; it is evaluable in `O(L)` from `R` by one prefix scan.
A fixed (non-adaptive) set of `q` intervals has an arrangement with at
most `2q+1` atoms, and the answers depend on `a0` only through its
atom.

**Lemma IM (proved here, non-adaptive form; adaptive form repaired by
audit R-IM).** *For a fixed set of `q` interval measurements to
identify `a0` for every `a0`, `q >= (M-1)/2`; evaluated one by one from
`R`, this is `Omega(ML) = Omega(L^2/b)` operations.*

*Remark (adaptive intervals).* Adaptive choice is not covered by the
atom bound: binary search over the ordered classes locates `a0` in
`ceil(log2 M)` idealized measurements (audit checker [D7]). This is not
an avoidance of `BLOCK-SUM`: each measurement presupposes `R`;
computed from the reads it costs `O(L)` per read via BOUNDARY (ii), so
adaptive search over `n` reads costs `O(nL log L)`, no better than
FFT, and the idealized spike model is first-order, so no `O(nL)`
branch algorithm follows.

`BLOCK-SUM` evaluates the `M` disjoint block intervals in `O(L)` from
one prefix scan of `R`, so the non-adaptive bound confirms that the
obstruction is producing `R` (or the block sums directly), not the
interval sums.
Verifier [D] checks `min{q : 2q+1 >= M} = ceil((M-1)/2)` and the atom
bound for fixed interval sets.

### 5.3 Linear measurements

A measurement is `w . R = sum_t v_t (w * u)(t+x)` (cyclic). If `w` has
`s` nonzero entries, it costs `O(s L)` by shift-and-add; if `w` is an
interval, `O(L)` by prefix sums; for general `w` the inner convolution
`w * u` is itself the open problem (FFT `O(L log L)` per measurement).
With `s = O(1)` and `q` measurements, the supports cover at most `q s`
lags along any one root-to-leaf path (the all-background path is what
bounds the count), so `q = Omega(M)` is needed to have every possible
`a0` in some support. Interval measurements (`s` large) are the
adaptive case of `§5.2`: `o(M)` of them identify the spike only in the
idealized model and only given `R`. Thus no family of
`O(L)`-evaluable-per-read linear measurements with `o(M)` measurements
avoiding the correlation is known.

### 5.4 What is not proved

No word-RAM lower bound for `BLOCK-SUM(b)` or `BIN-CORR`. Any
restricted-model lower bound for `BLOCK-SUM(b)` transfers to `BIN-CORR`
in a model closed under the `§2.1` encoding; the answer-oracle models
QS/IM are not obviously such models, and no transfer is claimed for
them. This note proves only the combinatorial lemmas above.

## 6. Can the `R1 (3C)` branch avoid `BLOCK-SUM`?

The branch needs, for `(P-complete)`, the class `J*` containing the
spike lag `a0` (stage 1 is `argmax_J X_J`, stage 2 refines inside it).
Consider the suggested alternatives:

- **Sums at `O(1)` chosen classes.** Insufficient by Lemma QS (R-QS):
  with fewer than `M-1` classes queried (worst case, also randomized),
  two spike positions have the same transcript. The choice cannot be
  data-independent (`a0` is unknown) and adaptivity does not help in
  the idealized model.
- **Randomized sketches with proved error at the branch scale.** A
  sketch that outputs all `X~_J` with `max_J |X~_J - X_J| <= eta'` for
  `eta' < gap/2` and failure inside the `2^{-(u+4)}` allocation is an
  `H_SUM^eta-rand` algorithm; by `§3` an `O(nL)` one would settle the
  branch-scale question. The standard sampling sufficient counts exceed
  the budget by `Theta(L/b)` (imported,
  [x10-r1-hsum-eta-506.md](x10-r1-hsum-eta-506.md)), which is not a lower
  bound but leaves no proved sketch. Evaluating generic random
  measurements costs a convolution each (`§5.3`), so sketches do not
  obviously beat FFT.
- **Other certificates.** `CHI_u` gives `(P-sound)` unconditionally in
  `O(nL)` ([x10-r1-sound-506.md](x10-r1-sound-506.md) Theorem CHI), but
  it does not supply the `argmax` for `(P-complete)`; no other `O(nL)`
  certificate for `(3C)` is proved in the notes.

So **no avoidance is proved**. The sharpest statement is: the exact
per-read class-sum core is EQUIV-strength (`§2`); the `O(1)`-class
route (worst-case queries, R-QS) and the non-adaptive interval route
(R-IM) are ruled out in the stated models, and adaptive idealized
intervals presuppose `R` (`§5`); the only surviving relaxations are
the `n0`-fold branch-scale approximation and the average-case read
law, both open.

## 7. Finite evidence

`python3 docs/research/verify_506_x10_r1_blocksum.py` (standard library,
exact integers, no floating point in decisions, no randomness;
**1,000,093 exact checks**, all pass):

- **[A]** the spaced encoding consumed through block sums: class sum
  `= c_k` and all other lags of the target class vanish; 3,760
  instances, 14,680 target lags, both balanced placements.
- **[B]** `R(s) = lin(v,u,s) + lin(u,v,L-s)` and `S_J = sum_{a in J}
  R(x+a)`; 17,408 instances.
- **[B2]** the polyphase identity of `§4.1`; 9,802 instances.
- **[C]** exact counts: `M = ceil((L-2)/b)`, `M b >= L-2`, `M <= L`,
  polyphase costs `L^2/b` and `L log2(L/b)`, and both orders
  `M L > L log2 L` and `M L < L log2 L` occur.
- **[D]** restricted-model counts: `min{q : 2q+1 >= M} = ceil((M-1)/2)`;
  `q <= M-2` leaves at least two classes with equal transcript.
- **[E]** balanced partition facts (`M` classes, cover, `b_max <= b`,
  sizes differ by at most one, `b_min >= b_max/2`, at most one class
  meets the hole); 57,096 instances, both placements.

## 8. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`: for fixed
  `b >= 2`, is the exact per-read core `BLOCK-SUM(b)` computable in
  `O(L)` word-RAM time, or EQUIV-strength; a restricted-model lower
  bound; and can `R1 (3C)` avoid it?
- **Result.** Theorem EQUIV-BLOCK (**proved here**): for every fixed
  `b >= 1`, `BLOCK-SUM(b,B0)` in `O(L)` iff `BIN-CORR` in `O(L)`; the
  forward direction is the audited spaced encoding (one target lag per
  class, all other lags of the class vanish), the reverse is profile
  split plus prefix sums. Hence `b >= 2` is EQUIV-strength, no `O(L)`
  algorithm is known, and the known bounds are `O(min(L^2/b, L log L))`.
  `H_SUM^eta` remains open, with the `Theta(n0)` replication factor as
  the only slack. Restricted models (audit repairs R-QS, R-IM):
  `Omega(M)` class-sum queries in the worst case (`O(1)` classes
  insufficient) and `q >= (M-1)/2` non-adaptive interval measurements
  (adaptive idealized search presupposes `R`). No avoidance of
  `BLOCK-SUM` on `R1 (3C)` is proved.
  No milestone completion.
- **Epistemic class.** Research note. Theorem EQUIV-BLOCK is **proved
  here** from the imported audited encoding and elementary reductions;
  the restricted-model lemmas are **proved here** in their stated
  models; finite checks are **verified finite** evidence for listed
  instances only. Not independently audited; no Lean/kernel check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)` at
  `h = L = B`, `L > L1`, `x in [1,B0]`; fixed `b`; word-RAM
  `Theta(log(nL))` words; imports of `§1.3` at their audited scopes.
- **Evidence.** `§§1-6`; verifier
  [verify_506_x10_r1_blocksum.py](verify_506_x10_r1_blocksum.py)
  (1,000,093 exact checks); `python3 scripts/check-research-docs.py`;
  `git merge-tree` into `origin/optimal-noisy` (recorded at commit
  time).
- **Failed approaches.** Direct `O(L^2/b)`; FFT `O(L log L)`;
  word-packed `O(L^2/w)`; polyphase decimation `b` convolutions of
  length `L/b` (still `L log L`); boundary identity `G` (equivalent to
  `R`); exploiting `v = u & shift_x(u)` (the encoding family contains
  arbitrary `BIN-CORR` instances); `O(1)` chosen class sums and
  `O(M)`-atom interval certificates (restricted-model lemmas); generic
  sketches (a convolution per measurement).
- **Recommended next packet.** (a) `H_SUM^eta` at exactly `n0` reads:
  prove it `O(nL)` or EQUIV-strength; the `n0`-factor reduction is the
  only known route, so a sharper reduction (or a proof that none
  exists) is the remaining mathematical content; (b) a length-`h`
  accepting certificate for `B > L`; (c) `X9'` on `R1reg \ W_R1`.
- **Branch and commit.** `research/506-s50-blocksum-20261215`, based on
  `origin/optimal-noisy`; signed commit (Otto Jung, GPG `-S`,
  co-authored by the managed agent identity); pushed to origin
  (verified with `git ls-remote`); no merge into `main`; no GitHub post.
