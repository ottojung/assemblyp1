# The `B > L` case for `(P-sound)` and `(P-complete)` at exactly 5%: an exact map (#506, milestone 2)

Status: **research reconciliation note, no new mathematics**, session 50,
2026-12-15, branch `research/506-s50-bgtl-20261215`, based on
`origin/optimal-noisy` at `d7d7dae8`. It maps what is already proved for
**every** `B >= L` and what is proved only at `B = L` in the accepted notes
on `origin/optimal-noisy`, and it identifies exactly which leaves of
[m2-gap-map-506.md](m2-gap-map-506.md) are `B > L` obligations. It proves no
estimator, no lower bound and no milestone completion, and it is not Lean.
The companion attack note is [b-gt-l-width9-506.md](b-gt-l-width9-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion mechanical check:
[`verify_506_b_gt_l_map.py`](verify_506_b_gt_l_map.py) (standard library
only). Every claim below that is tagged in a `CITE` block is checked there:
the note exists, the cited section heading exists, and the quoted string
occurs verbatim in that section (markdown line wrapping treated as one
space). It checks citations, not mathematics, and it does not check any of
the reductions in Sections 1 and 6.

Labels follow the gap map: **PROVED-AUDITED**, **PROVED-UNAUDITED**,
**CONDITIONAL**, **OPEN**, **REFUTED**, plus **SOURCE FACT** for a definition
of the goal and **MAP** for a reduction in this note that is proved here but
about the *statement*, not about an estimator.

## 0. Conventions

`h = |S|` is the truth length, `B` the length ceiling of the comparator,
`m = |g|` the candidate length, `L` the read length, `t = log2(1/delta)`,
`ti = ceil(max(3,t))`, `u >= 3` the integer confidence exponent of Definition
P, `K = ceil(L sqrt(V^L))` with `V = 3307/3136`, `K4` the dense threshold of
composition3, `D = 4^L`, and

```
U = max{u0 in [0,n+L+1] : G u0^4 ti <= nL},   G = 10^9
```

the dispatch ceiling of composition3 §2.2. `N*(B,L,delta)` is the minimax
requirement of composition3 §1.2: the infimum over estimators `A'` that
**may depend on `B`**, `L`, `delta` of the least `n` with supremum error
`<= delta` over `{S in C_506 : |S| <= B}`. `C_506 = C_506(L)` is the truth
class of the scope lock; `C_506(B) = {S in C_506 : |S| <= B}`.

## 1. What "the `B > L` case" means: three readings, and one reduction

The phrase `B > L` occurs in the notes in three formally different senses.
Separating them is the first thing this map does.

1. **The truth is long (`h > L`).** This is the substantive case. The
   regimes `R1 = {L < h < 6L/5}`, `R2 = {6L/5 <= h < K}`,
   `R3 = {K <= h < K4}` and `R4 = {h >= K4}` of the partition `X4`
   (composition3 §X4) are exactly `h > L`, and every branch other than
   `FULLREAD` (`X10'`) has a home class inside one of them. `R0 = {h = L}`
   is `FULLREAD`.
2. **The ceiling exceeds the read length but the truth is short
   (`h = L`, `B > L`).** Here the truth has length `L` and only the
   comparator's ceiling grows.
3. **`N*` as a function of `B`.** `N*(B,L,delta)` is nondecreasing in `B`
   (`X5(1)`), and the target is `N_A <= C N*(B,L,delta)` uniformly in
   `B >= L`.

**MAP 1 (reading 2 is not new content).** For a truth `S` with `|S| = L`
and a ceiling `B > L`, `N*(B,L,delta) >= N*(L,L,delta)` by `X5(1)`, so a
`(P-sound)`-type statement (an error bound under a hypothesis
`n >= C_0 N*(B,L,2^-u)`) proved at `B = L` holds at `B > L` at
`C_0 N*(B,L,2^-u)` as well, because the hypothesis only strengthens.
`(P-complete)`-type statements do not transfer by this argument alone:
their hypothesis `n >= N_q(B,L,u)` changes with `B` and their proofs may
use the `B = L` dispatch, so the `B = L` rows of §3.2 are read at face
value, not transferred. composition3 §5.1 records this use: "`X5(1)`
monotonicity of `N*` in `B` (the `h = L`, `B > L` sub-case)". Hence the
genuine `B > L` obligations are the `h > L` ones.

**MAP 2 ((P-sound) is strongest at `B = h`).** (P-sound) of Definition P is
the statement: for every `B >= L`, every `S in C_506` with `|S| <= B`, every
`u >= 3` and every `n >= C_0 N*(B,L,2^-u)`,
`Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^-u`.
Fix `S`. Since `N*` is nondecreasing in `B` (`X5(1)`), the hypothesis
`n >= C_0 N*(B,L,2^-u)` is weakest at the smallest admissible ceiling
`B = |S|`; there `N*(|S|,L,2^-u) <= N*(B,L,2^-u)`. So the whole `B >= L`
clause for `S` follows from the single instance `B = |S|`, and it is
equivalent to it when `n` is exactly `C_0 N*(|S|,L,2^-u)`. In particular:

* for `h = L` the strongest instance is the **`B = L` slice** (O5, E23);
* for `h > L` the strongest instance is **`B = h > L`**, the `B > L` case.

This is why the gap map can list `(P-sound)` at `B = L` (O5) and the full
`(P-sound)` for `B > L` (inside O4) as separate items: they are the two
disjoint halves of one clause, split by `h = L` versus `h > L`.

**MAP 3 ((P-complete) has no such reduction to `B = |S|`).** (P-complete)
quantifies over `S in H_q`, `B >= |S|` and `n >= N_q(B,L,u)` with
`N_q(B,L,u) <= c_q N*(B,L,2^-u)`. Its read-count hypothesis is easiest at
the largest `B`; the branch's own `N_q` is normally of the form
`c B^4 (u+1)/L` and is stated for all `B >= |S|`. Nothing here is specific
to `B = L`; every `X6'`-`X9'` completeness obligation is a `B > L`
obligation because its home class is `h > L`.

## 2. What `N*` looks like for `B > L`

The `B > L` yardstick is much better understood than the `B = L` one: it has
two-sided polynomial bounds, but they do not match uniformly in `L`.

**PROVED-AUDITED (both sides).**

* Lower: `N*(B,L,delta) >= c_B B^4 t/L` for every `B > L`, absolute
  `c_B = 1/52500` in the composition's bookkeeping (composition3 §X5 item 2;
  the honest source constant is `c0` in the coverage map's `LB_B`). The
  sources are [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7 and [gap-elimination-markers-506.md](gap-elimination-markers-506.md)
  §6 (cited in [nstar-scale-506.md](nstar-scale-506.md) §1).
* Lower, sharpened at the adjacent one-`C` pair:
  `N*(B,L,2^-t) >= (t-2) ln2 * (2/(1.1 v5)) * (B-1)^4/L` for
  `B-1 >= 1000 L`, `v5 = 45472/855`, `t >= 3` (the `B^4` form holds with
  an extra factor `0.998` for `B >= 1000L+1`; nstar-scale §2 Theorem A
  as repaired in nstar-audit item 1b: the pair is `(B-1,B)`, the KL
  bracket is evaluated at `h = B-1`).
* Upper, `B`-polynomial: `N*(B,L,2^-u) <= 4 B^4 (B+u)` for all
  `B >= L >= 2`, `u >= 3` ([psound-wide-506.md](psound-wide-506.md) §4.1
  Lemma Upoly, audited in [psound-wide-audit-506.md](psound-wide-audit-506.md)
  with repairs R-W1..R-W8).
* Upper, `L`-dependent: the dense-split estimator gives `O_L(B^4 t)` and the
  `B >= 2L` ledger records `O(B^4 t V^L)`; at `B = Theta(4^L)` the ledger has
  `Omega(B^4 t/log B)` versus `O(B^{4+log_4 V} t)` (nstar-scale §5).

**OPEN.** The uniform upper bound `N*(B,L,delta) <= C B^4 t/L` for `B > L`
(`X5` item 5, gap-map E08, O8). The gap map records it as not on the critical
path: every `B > L` branch runs at `c_q B^4 t/L` and is compared against the
**lower** bound (composition3 §5.3).

**MAP (what the bounds say together).** For every fixed `L`,
`N* = Theta_L(B^4 t/L)` for `B > L` (nstar-scale §5). Uniformly in `L`,
`c B^4 t/L <= N* <= min(4B^4(B+u), O(B^4 t V^L))` (the second term for
`B >= 2L`, per the §5 ledger; for `B < 2L` only the `O_L(B^4 t)` form is
recorded), so the proved upper-to-lower
ratio is at most `O(min((B+u) L/t, L V^L/t))`: polynomial in `B`, exponential
in `L`. No note on `origin/optimal-noisy` proves a uniform
upper bound of order `B^4 t/L`, and none proves that the order cannot hold.

**Consequence for this packet.** A `B > L` obligation may compare its read
count with the *lower* bound `c_B B^4 t/L` (that is how `c_q` is defined), but
a `B > L` obligation that must hold at the *unknown* `B` can invoke only
`U`, not `B`: `U >= B` is a theorem at the promise (Section 5), `B` itself is
not available.

## 3. Result-by-result: uniform in `B`, or only `B = L`

### 3.1 Holds for every `B >= L` (or is inherently `B > L`)

| Result | Note § | What it gives at `B > L` | Label |
|---|---|---|---|
| `X5(1,2,4)` | composition3 §X5 | monotonicity in `B`; lower bound `c_B B^4 t/L`; `N* >= c_= L(t+ln L)` | PROVED-AUDITED |
| Definition P / V | composition3 §3.2 | both clauses quantify every `B >= |S|`; the verifier is `O(nL)` on every input | PROVED-AUDITED (verifier: E26) |
| `X1'` items 1-4 | composition3 §X1' | `U >= B` at the promise when `B > L`; affordability at `U` | PROVED-AUDITED |
| `X6'` dense `R4`: `(P-complete)` | dense-long-read-sound §0 | home class `{h >= K4}` is inside `h > L`, so every instance is `B > L` | PROVED-AUDITED |
| `X7'` at every fixed `Q`: both halves | x7-q3 §3.2, §4.3 | `H7^Q subset R3 subset {h > L}` | PROVED-AUDITED |
| `X7'` extended arms | x7-residual §2.3; x7-tail §0; x7-multi §2.2 | `(P-sound)` for every truth plus `(P-complete)` on named subclasses of `R3` | PROVED-AUDITED |
| `X8'` on `W_band`, `H_gamma3`: `(P-complete)` | middle-band3-chernoff; r2-low-distance-next | `R2 subset {h > L}` | PROVED-AUDITED |
| `X9'` `(P-complete)` on `W_R1` | regime-r1-cover-audit §0 | `R1reg subset {h > L}` | PROVED-AUDITED |
| `Psi_long` guard for `h > L` | full-read-bl-guard-long §0; full-read-bl-guard-repair | strong `(GUARD)` for all `h > L` at `2^29 L(u+ln L)` completeness / `2^200 N*` soundness | PROVED-AUDITED |
| `h`-correct subclasses P3, P4, P9, P10, P14 | coverage-map §1.1 | read counts `C_Q h^4 t/L` or `O_Q(L^3 t)`, both `<= C B^4 t/L` for `B > L` | PROVED-AUDITED (each) |
| `F*` on `R4`, fixed `L` | short-read-long-genome §0 | promise-certified on `H_{F*} = R4` with `C_0 = c_q = C0(L)`, but its coordinate verifier is `Omega(4^L)`, not `O(nL)`-uniform | PROVED-AUDITED with that limitation |

The `h`-correct rows are algorithms, not certificates: they output a word, and
the coverage map records that most of them certify nothing
(coverage-map §5.2). They matter here because they are the only `B > L`
estimators that exist at the sharp order.

### 3.2 Only at `B = L` (`h = L`)

| Result | Note § | Why it is `B = L` only | Label |
|---|---|---|---|
| `X5(3)` sandwich `10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)` | composition3 §X5 item 3 | it is the `B = L` minimax; for `B > L` only the lower bound transfers | PROVED-AUDITED |
| `V`-branch `(P-sound)` on the full `B=L` class, `C_0 = 2 x 10^12` | alignment-promise-check §0 | truths of length exactly `L`; `L < |S| <= B` not covered | PROVED-AUDITED with that limitation |
| `ACAG`, `Euler`, near-periodic branches | shared-verify §3.1 | `(P-sound)` proved on the `|S| = L` slice only | PROVED-AUDITED at the slice |
| `B = L` composition, `C_BL = 3 x 10^14` | shared-verify §0, Corollary 4.5 | composition restricted to `|S| = L` | PROVED-AUDITED |
| `X10'` decoder remainder | x10-decoder §7 | stated "at `L>=400`" for the full-read branch `h = L` | OPEN (O4/E22) |
| `X10'` slice `(P-sound)` | composition3 §6.4 | the slice `B = L` | OPEN (O5/E23) |
| two-defect family `P2`, `P5`, `P7` | coverage-map §1.1 | `B=L` rows of the coverage map | PROVED-AUDITED at `B = L` |

One of these needs a warning. The `V` branch is *complete* on `H_V` for
`B >= L` (its `N_V` does not depend on `B`), but its `(P-sound)` proof is
written for `h = L` only: the note's imported exact-recovery statement (C) is
stated at `h = L`. The same note records that `(P-sound)` for `B > L` is one
of the three things left for `X10'` (alignment-promise-check §7). The guard
half of `X10'` is *not* in this table: `Psi_long` is the `h > L` half,
supplied (Section 5).

## 4. Which gap-map leaves are `B > L` obligations

The gap map's leaves, read at §3 with the labels of §2 (tree):

| Leaf | Regime / slice | `B > L` obligation? | Why |
|---|---|---|---|
| O1 `X7'` on `R3` | `{K <= h < K4}`, all `B >= h` | **yes, both halves** | `R3 subset {h > L}` |
| O2 `X8'` on `R2_open` | `{6L/5 <= h < K}` | **yes, both halves** | `R2 subset {h > L}` |
| O3 `X9'` on `R1 \ W_R1` | `{L < h < 6L/5}` | **yes, both halves** | `R1reg subset {h > L}` |
| O4 `X10'` remainder | `h = L`, plus the full `(P-sound)` for `B > L` | **partly**: its `B > L` part is the shared `(P-sound)`; its decoder remainder is `B = L` | gap map O4 lists "the full `(P-sound)` for `B > L`" among what remains |
| O5 `X10'` slice `(P-sound)` | `B = L` | **no** | it is the `h = L` half |
| O6 `(H_conn)` | closed | no | E24 |
| O7 shared `(P-sound)` self-check | **all regimes, all `B >= L`** | **yes, in full** | its `B > L` part is exactly the `h > L` `(P-sound)` of every branch |
| O8 `X5(5)` uniform `B > L` upper bound | `B > L` | **yes** | the `N*` upper bound |

So exactly five leaves carry `B > L` content: O1, O2, O3, O7 and O8, and O4
for its `(P-sound)` part. O5 and O6 do not. The map's summary is: the four
branch leaves O1-O3 (with O4's `(P-sound)`) are all `(P-sound)`-blocked at
`B > L`, and O7 is the one shared statement that would discharge the
`(P-sound)` halves at once (gap-map O7: it "would discharge the `(P-sound)`
halves of O1-O5 at once, but each branch still needs its `(P-complete)`
half").

## 5. How the length guard and the full-read results handle unknown `h`

**The estimator is blind, but it has a certified ceiling `U`.** It receives
`n`, `L`, `delta` and the reads, and computes `U` from `n, L` alone. At the
promise `n >= C N*(B,L,delta)` with `C c_B >= (4/3) G`, `B > L` implies
`U >= B >= h` (`X1'` item 3): "if `B > L` then `U >= B`; hence `U < L`
implies `B = L` and `h = L`". This is the only length information the
algorithm ever gets: a ceiling, never `h` or `B`.

**The guard half of the full-read branch (`Psi_long`).** `FULLREAD` (`X10'`)
has home class `H_10 = {S in C_506 : |S| = L}` (composition3 §6.4). For a
truth with `h > L` it must not emit a wrong certificate. `Psi_long` is a
deterministic test on `(reads, g, u)` with `|g| = L` that uses neither `h`
nor `B`, is `O(nL)` worst case, and has strong `(GUARD)`: at
`n >= 2^200 N*(B,L,2^-u)` the probability that *any* length-`L` word is
accepted is at most `2^-u`, for every truth `S in C_506` with `|S| <= B`
(full-read-bl-guard-long §0, Theorem SG-LONG for `h >= 2L`, combined with
Theorem SG-2L of full-read-bl-guard-repair for `L < h < 2L` into Corollary
SG-ALL). This is the `h > L` half of `X10'`'s `(P-sound)`, and it is
supplied. What remains of `X10'` is its `(P-complete)` decoder half on
`H_10` and the `B = L` slice `(P-sound)` (gap map O4/O5).

**Why the full-read branch cannot simply be extended to `h > L`.** The
`V`/`CHI` front ends reject candidates by length. [x10-r1-sound-506.md](x10-r1-sound-506.md)
§0 Proposition B-L-CHI records the exact obstruction: `CHI_u` rejects every
candidate whose encoded length is not `L` deterministically at step 0, so no
branch whose `VERIFY_u` is `CHI_u` can be `(P-complete)` on a home class
containing a truth with `|S| != L`; "`B > L` completeness needs a verifier
that accepts length-`h` candidates and remains open." This is the precise
statement that the length-`h` accepting certificate of the packet would
have to satisfy.

**`h` is not determined by low-order marginals, nor by the width-`k`
normalized spectrum; on `C_506` the full read law does determine it.** The
notes record exact collisions: identical pair signatures for lengths `7k`
and `14k` at `L = 4k+1`, both primitive singleton-fibre truths
(pair-length-collision, coverage-map O6); `h = 2^k - 1` versus `2h` at
`L = 2k+1` for degree-`r` marginals, both in class
(linear-degree-length-collision, coverage-map O7); and, over unrestricted
primitive words, equal normalised pair spectra and equal read laws for
`S = AACC` versus `g = AAACCCAC` at `L = 2` (psound-crosslength §0,
audited; here `g notin C_506(2)` by Theorem R(1) below). On the class
itself, distinct-length words have distinct read laws (Theorem R(3) of
[psound-noncentral-506.md](psound-noncentral-506.md) §3, audited modulo
`(LA-L)`), so `h` is in principle identifiable from the full law on
`C_506`, and class ML recovers `S`, hence `h`, at sufficiently large `n`.
What is not available to a length-blind width-`k` argument is `h` itself:
Lemma A of the attack recovers exactly the normalized spectrum and
`h_min` (with `h = b h_min`, `b` undetermined by that spectrum). Every
`B > L` width-`k` argument must therefore be phrased in terms of `U` and
of the candidate's own spectrum.

## 6. What the map implies for the attack

Three consequences are used in [b-gt-l-width9-506.md](b-gt-l-width9-506.md):

1. The `B > L` `(P-sound)` obligation is the `h > L` case at `B = h`
   (MAP 2), and there `n >= C N* >= C c_B h^4 t/L` is large: the sharp order
   is `h^4/L`, not `L`.
2. The algorithm may use `U >= h` (Section 5), so a test may legitimately
   resolve gaps of size `1/U^2` and below.
3. A certificate that accepts only `|g| = L` candidates can never serve the
   `h > L` branches (Section 5): a length-`h` accepting certificate is
   required.

## 7. Citation index (checked by the companion verifier)

Each line is machine-checked by
[`verify_506_b_gt_l_map.py`](verify_506_b_gt_l_map.py): the note exists, the
section heading exists, and the quoted text occurs verbatim in that section
(markdown line wrapping treated as one space). The verifier checks no
mathematics.

```
CITE composition3-promise-506.md §1.2 The minimax requirement `N*` (comparator knows `B`, not `h`) :: <<This is the goal's definition: the comparator may know `B` but not `h`.>>
CITE composition3-promise-506.md §X5. Yardstick `N*` :: <<**Status: PROVED for items 1-4 as stated:**>>
CITE composition3-promise-506.md §X5. Yardstick `N*` :: <<2. `N*(B,L,delta) >= c_B B^4 t/L` for every `B > L`, with absolute `c_B > 0`;>>
CITE composition3-promise-506.md §X5. Yardstick `N*` :: <<3. `10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)` for every `L >= 2`;>>
CITE composition3-promise-506.md §X5. Yardstick `N*` :: <<The uniform-in-`L` upper bound `N*(B,L,delta) <= C B^4 t/L` for `B > L` (item 5) is **OPEN**>>
CITE composition3-promise-506.md §X1'. Dispatch at the integer exponent :: <<if `B > L` then `U >= B`; hence `U < L` implies `B = L` and `h = L`>>
CITE composition3-promise-506.md §6.4 Per-obligation status :: <<general `H_7` is **OPEN**>>
CITE composition3-promise-506.md §6.4 Per-obligation status :: <<(P-sound) is **OPEN** on the slice `B = L`>>
CITE shared-verify-composition-506.md §0. Verdicts :: <<**PROVED with `C = 2 x 10^15`** (Theorem 4.4) on `R4 u W_R1 u H_gamma3`, and `C_BL = 3 x 10^14` on `H_V u H_ACAG^bal` at `B = L` (Corollary 4.5)>>
CITE m2-gap-map-506.md §O7. Shared `(P-sound)` certificate self-check (E27) :: <<**Slice.** All regimes, all `B >= L`.>>
CITE m2-gap-map-506.md §O7. Shared `(P-sound)` certificate self-check (E27) :: <<would discharge the `(P-sound)` halves of O1-O5 at once, but each branch still needs its `(P-complete)` half>>
CITE x10-r1-sound-506.md §0. Result :: <<In particular the `h = L+1` regime family `S_L = A^{L-1}C` of Theorem REG (bounded note Section 6.3) cannot be covered by the `CHI` wrap, and `B > L` completeness for bounded branches remains open.>>
CITE nstar-scale-506.md §5. Regime ledger :: <<For every fixed L the two recorded sides give N* = Theta_L(B^4 t/L) when B > L>>
CITE nstar-scale-506.md §2. What this note establishes :: <<Consequently N*(B,L,2^-t) >= (t-2) ln2 * (2/(1.1 v5)) * B^4/L for B >= 1000 L and t >= 3.>>
CITE psound-wide-506.md §4.1 :: <<N*(B, L, 2^-u) <= 4 B^4 (B+u).>>
CITE dense-long-read-sound-506.md §0. Verdicts :: <<**PROVED here** (Theorems 5.1, 6.1), conditional on the audited `#550`/`#551`/`#553` imports>>
CITE x7-q3-506.md §3.2 Theorem :: <<**Theorem 3.1 ((P-sound); proved here).**>>
CITE x7-q3-506.md §4.3 Theorem :: <<**Theorem 4.1 ((P-complete); proved here).**>>
CITE full-read-bl-guard-long-506.md §0. Result :: <<**Corollary SG-ALL (proved here from SG-LONG + imported SG-2L).**>>
CITE x10-decoder-506.md §7. What remains of `X10'`, exactly :: <<After Sections 4-6, `X10'` (both clauses on the full `H_10`) is open with the following exact remaining content at `L>=400`.>>
CITE regime-r1-cover-audit-506.md §0. Verdicts :: <<**PASS with stated repairs** (same amplification repair; state the `VERIFY_u` interface)>>
CITE alignment-promise-check-506.md §Status :: <<(P-sound) holds for truths of length exactly `L` at `C_0 = 2e12`, including read-dependent candidates, but truths with `L < |S| <= B` are **not** covered>>
CITE psound-lag-506.md §0. Verdicts :: <<Two-run family blindness (§3): `D_k(g_L) = 2 D_k(S_L)` for **every** `1 <= k <= L-1`>>
```

## 8. Ledger

**Question.** For #506 milestone 2 at exactly `epsilon = 1/20`, what remains
of `(P-sound)` and `(P-complete)` when `B > L`: which merged accepted results
already hold for every `B >= L`, which hold only at `B = L`, which gap-map
leaves are `B > L` obligations, what `N*` is known to be, and how do the
length guard and the full-read branch handle unknown `h`?

**Result.** `B > L` splits into `h = L` and `h > L`; the `h = L` part reduces
to the `B = L` slice by monotonicity of `N*` (MAP 1), and `(P-sound)` is
strongest at `B = |S|` (MAP 2), so the genuine `B > L` obligations are the
`h > L` ones. `N*` for `B > L` has a proved lower bound `c B^4 t/L` (and a
sharpened constant for `B >= 1000L`), proved upper bounds `4 B^4 (B+u)` and
`L`-dependent `O(B^4 t V^L)`, and the uniform `C B^4 t/L` upper bound `X5(5)`
is open; for fixed `L` the order `Theta_L(B^4 t/L)` is settled. The
inherently `B > L` results are `X6'` (complete on `R4`), `X7'` at fixed `Q`
(both halves on `H7^Q`), `X8'`/`X9'` on their audited subclasses
(complete), the `h > L` guard `Psi_long` (strong `(GUARD)` for all `h > L`),
and the `h`-correct subclass algorithms of the coverage map. The `B = L`
only results are the `N*` sandwich, the `V`/`ACAG`/`Euler`/near-periodic
soundness slices, the `B = L` composition, and the `X10'` remainder. The
`B > L` leaves are O1, O2, O3, O7, O8 and the `(P-sound)` part of O4. The
estimator's only length information is the ceiling `U >= B`; `h` is not
determined by low-order marginals or by the width-`k` normalized spectrum
(it is determined by the full read law on `C_506`, Theorem R); and a
verifier that only accepts `|g| = L`
cannot be `(P-complete)` for `h > L`.

**Epistemic class.** Reconciliation of accepted notes (no new mathematics);
the reductions MAP 1-3 are elementary consequences of the cited definitions.
The labels record the audit state of the cited proofs, not my own
verification.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start reads; `t >= 3`;
`N*` with a comparator that knows `B` but not `h`; Definition P with
Definition V; the gap map's labels at `origin/optimal-noisy` `d7d7dae8`.

**Evidence.** The notes cited in §§2-5, each at the section named; the
companion `verify_506_b_gt_l_map.py` (mechanical citation check only).

**Failed approaches.** Treating the `h = L`, `B > L` reading as new content
(it reduces to `B = L`). Reading `X5(5)` as needed by the composition (the
branches are compared with the lower bound). Treating the `V` branch's
`B = L` `(P-sound)` as covering `h > L` (the note says it does not).
Treating the `X10'` guard half as its decoder half.

**Recommended next packet.** The `B > L` part of O7 (Section 6 and
[b-gt-l-width9-506.md](b-gt-l-width9-506.md)): a length-`h` accepting
certificate with worst-case `O(nL)` work whose acceptance implies `g` is a
rotation of `S` at `C_0 N*(B,L,2^-u)` for every `B > L`.

**Branch and commit.** `research/506-s50-bgtl-20261215`, based on
`origin/optimal-noisy` at `d7d7dae8`; this note and
`verify_506_b_gt_l_map.py` are committed on it.
