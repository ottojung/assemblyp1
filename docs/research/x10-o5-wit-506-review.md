# Independent audit of the O5 witness packet: exact `P`, `RES''` nonempty, exact majority margins and `RES'''` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit, PASS with repairs R-W1--R-W2** (repairs applied
on this audit branch). The universal O5 statement stays **OPEN**; no leaf is
upgraded; no general lower bound is claimed; no milestone completion is
claimed.

Session 50, 2026-12-17, branch `research/506-s50-o5witaudit-20261217`, based
on `origin/research/506-s50-o5wit-20261217` at `e609fb14` (`origin/optimal-noisy`
merged first; it was already an ancestor).

Audited: [x10-o5-wit-506.md](x10-o5-wit-506.md), its verifier
[verify_506_x10_o5_wit.py](verify_506_x10_o5_wit.py), and the O5 progress
entry of [m2-gap-map-506.md](m2-gap-map-506.md).

Audit verifier: [verify_506_x10_o5_wit_audit.py](verify_506_x10_o5_wit_audit.py)
(my own, **3380 exact checks, 0 failed**, no code shared with the packet
verifier; peak RSS below 200 MB, far under the 2 GB cap). It uses a
**different CRT prime set** - the 104 largest primes below `7,000,000`
(2365-bit product against the 2363-bit `60^400`) - while the packet uses 105
primes below `6,000,000`; the two sets are disjoint.

Method (independent of the packet's). I wrote my own Aho-Corasick automaton
(trie plus BFS failure links), my own dense step matrices, my own
prefix/suffix trace assembly with the exact interval product for the 16
wrapped origins, and my own final reduction, casting the `152^2`
elementwise products to `int64` **before** summing. Every float64 matmul is
guarded by the exactness assertion `n * (p-1)^2 < 2^53` and by an assertion
that the float result is an exact integer array. The trace identity is
validated here against exhaustive enumeration on three toy models
(2 and 3 letters, `L = 6, 9`, `w = 2, 3`, general match weights) and against
direct dense per-origin modular traces at `L = 34, 35` before it is used at
`L = 400`. Logarithms are my own atanh brackets; `p_loc`, `S_sum` and `Phi`
come from a per-origin 31-window DP (no trace, no Aho-Corasick trace); `R(S)`
from the literal `K`-product profile.

## Verdicts

| item | verdict |
|---|---|
| 1. exact `P` on the four, the a priori bound `60^400`, `3N > 60^400` | **PASS with repair** R-W2 (display only; no value changes) |
| 2. `RES''` nonempty, `RES'` at its audited scope, `Phi <= 0` exact, R-A2 | **PASS** |
| 3. exact `B_r`, majority margins, the `u = 3` union condition, `C_0`, "none breaks the decision" | **PASS** |
| 4. Cor. 4.4, Remark 4.5, Definition 4.6 | **PASS with repair** R-W1 |
| 5. scope, no contradicted merged theorem, failed approaches, the float64 trace | **PASS** |
| 6. the packet verifier (3345 checks) | **PASS with a recorded coverage caveat** |

## Repairs (2026-12-17)

* **R-W1 (Remark 4.5's bound comparison).** The note said the exact bad mass
  is "far below the certified bounds (`Bworst16`)". This is false:
  `Bworst16(76) = 0.007145...` ([x10-o5-far-506.md](x10-o5-far-506.md)) is
  *below* the exact `B_r` here (`(P - 1/10 - margin)/2 <= 0.0769...` at the
  minimum-margin counters). The correct comparison is the multiplicity bound
  `(L - mult(S[p+r]))/60 >= 5.3` of the vote packet, and the sentence is
  narrowed to it. The conclusion - the `B_r` certificate, not the majority
  route, is the loss - is unchanged. This is the only numerically wrong
  statement I found in the note.
* **R-W2 (the exactness display of Section 2).** The partial-sum bound was
  given only as `152 * 57 * p` (valid where one factor is a step matrix) and
  the final reduction as "a sum of 152 products". Products of two reduced
  residues need `152 * p^2`, and the reduction sums `152^2` of them; with
  `p < 6 x 10^6`, `152 * p^2 = 5.47 x 10^15 < 2^53`, so the exactness
  conclusion holds unchanged and every value is confirmed.

Both repairs are applied to the note with dated repair notes.

## 1. The exact P values

Re-derived from scratch: my own CRT over my own prime set reconstructs every
`D_o = T_o - W` with the a priori bound `0 <= D_o <= 60^400` (checked for
every origin), `W` in `[0, 60^400]`, every residue consistent with the
reconstruction, and `0 <= N = sum_o D_o <= 60^400`. The exact `N` equals the
packet's pinned 711-digit integer on all four witnesses, so
`P = N/60^400` is
`0.440338687368672 / 0.439076276061059 / 0.410281486946032 /
0.355798875229175` exactly, and `P_0 = 0.343066020233232 /
0.342359647378304 / 0.313971852066425 / 0.262959168686411` exactly (all are
correct roundings of exact rationals and occur in the note). `3N > 60^400`
holds on all four, exactly `P > 1/3`, so the gate hypothesis fails on each.
The a priori bound is re-derived, not just imported: `T_o = sum` of the
weights of words all of whose hits are at `o`, at most `sum over all words`
`= 60^L`, and `W >= 0`, so `0 <= T_o - W <= 60^L`, and `P <= 1` gives
`N <= 60^L`.

The trace identity itself is (I-TRA) of [x10-o5-trace-506.md](x10-o5-trace-506.md),
stated there for the periodic-defect family. Its proof (Lemma 5.1) uses only
the read model, the anchor windows and the Aho-Corasick synchronisation, no
family-specific structure, so applying it to the four witnesses is legitimate;
my own toy-model and direct-trace validations at general `S` confirm the
implementation independently. This is a scope observation, not a
contradiction of the audited statement.

## 2. `RES''` nonempty

`RES'` membership of the four is (I-RES2) of [x10-o5-res2-506.md](x10-o5-res2-506.md),
audited in [x10-o5-res2-506-review.md](x10-o5-res2-506-review.md) (item 3, PASS
with repairs R-A1/R-A2). Its scope is exactly the slice `B = L`, `L = 400`,
`eps = 1/20`, with `RES'` Definition 6.1 of [x10-o5-res-506.md](x10-o5-res-506.md)
(`SING \ H^(16)`, `R > 3/8`, ARC/SPLITF'/SPLITCLEAN' failure), which is the
scope the witness packet uses.

I recomputed, independently: `SING` with `c* = C` at `p`, primitivity,
`H^(16)` failure (repeated 16-window), 16 distinct anchor windows, 152 AC
states, and `R > 3/8` from the literal product profile
(`R = 0.790353/0.790353/0.868947/1.026135` exact). `Phi = p_loc - S_sum - 1/10`
is recomputed exactly by my own window DP:
`Phi = -0.103364 / -0.103364 / -0.180649 / -0.335217 <= 0`; hence no `u` can
satisfy the `Phi > 0` hypothesis, so none of the four is in `RED`
(Definition 3.2 of the res2 note). Combined with `P > 1/3` (item 1) they are
not in `{P <= 1/3}`, and `RES'' = RES' \ RED \ {P <= 1/3}` (Definition 5.1)
contains them: **`RES''` is nonempty**, exactly as Theorem 4.1 claims, and
repair R-A2 (which asked for `P > 1/3` on a witness) is resolved.

## 3. Exact `B_r` and the majority margins

From the exact `D_o` at every origin I recomputed `B_r = sum_{d in bad(r)} D_d/60^400`
for every counter `16 <= r <= 384` and the true margin `P - 2 B_r - 1/10`.
The minima arise at `r = 50 / 30 / 340 / 80` with
`+0.219197 / +0.185195 / +0.199429 / +0.162959` and the maxima at
`r = 195 / 155 / 205 / 200` with
`+0.340339 / +0.339076 / +0.310281 / +0.255799`; all equal the note's
displays (exact roundings) and the packet's pinned exact rationals. Every
margin is positive (minimum `> 0.16`).

The `u = 3` Hoeffding union condition is
`2L(u+2) Psi^2 = 4000 Psi^2 >= ln 400 + 6 ln 2`, with my own brackets
`ln 400 + 6 ln 2 < 10.151`; at the worst witness `4000 * 0.162959^2 = 106.2...`,
far above. The `C_0` conversion also checks: at `u = 3`, `n = 4L(u+2) = 8000`
and `6 x 10^8 * N* >= 6 x 10^8 * 10^-8 * L * (3 + ln L) > 21000` by
(I-YARD) with `t >= 3` for `delta <= 1/8`. Hence (I-VOTE) gives slice
`(P-sound)` on each witness with `C_0 <= 6 x 10^8`, as Theorem 4.2 claims.

"None breaks the algorithm's decision" is the informal reading of
`(P-sound)`: no verified output can be a wrong rotation with probability more
than `2^-u`. It is not a completeness statement (that `ANCHOR` accepts), and
the note's "Not proved" paragraph says exactly that ("beyond `(P-sound)`").
At the stated scope (`B = L`, `L >= 400`, `S in C_506(L) cap SING`) the claim
is therefore not overclaimed.

## 4. Cor. 4.4, Remark 4.5, Definition 4.6

* **Corollary 4.4** ("every `S in RES'` has `Phi > 0` with the union condition
  or `P <= 1/3`" is false) is correct: the four are in `RES'` with
  `Phi <= 0` (so the first disjunct fails for every `u`) and `P > 1/3` (so the
  second fails). The statement refuted is the certificate dichotomy, exactly
  as worded.
* **Remark 4.5** (the true-margin form holds on the four, open in general) is
  correct: `P > 1/3` and the positive exact margin with the union condition
  coexist, so `P > 1/3` does not imply majority failure; the general statement
  is explicitly left open. Its bound comparison was repaired (R-W1).
* **Definition 4.6** (`RES''' = RES'' \ RED_exact`, no known member) is
  correctly defined and scoped: `RED_exact` is the exact-margin class
  (Definition 4.3) on which (I-VOTE) gives `(P-sound)`; the four witnesses are
  in `RES''` and in `RED_exact`, so no member of `RES'''` is exhibited and its
  nonemptiness is explicitly left open. (Note `RED` is a subclass of
  `RED_exact`, since `Phi > 0` implies the true margin is positive by the res
  packet's `P - 2B_r >= p_loc - S_sum`; the note does not claim the converse
  and its `RED_exact \ RED` example is correct.)

## 5. Scope

O5 stays **OPEN** throughout; no leaf is upgraded; no general lower bound and
no milestone completion is claimed; exactly `eps = 1/20`, slice `B = L`,
`L >= 400`. No merged theorem is contradicted: the note strengthens the res2
note's open items (R-A2 nonemptiness now proved, R-A3's dichotomy refuted only
in its certificate form, consistent with R-A3's own condition that a refutation
needs `P > 1/3`). The failed approaches of Section 6 are correctly stated
(certificate bounds too weak on both sides; `Phi <= 0`; no algebraic
dichotomy, with the `k = 25` family instance having `P_0 = 0.5488... > 1/3`
exactly). The float64 trace concern is not a defect of the shipped code: the
final reduction casts the `152^2` elementwise products to `int64` before
summing (`verify_506_x10_o5_wit.py` line 303), and I confirmed that a float64
sum of the same products rounds while the int64 sum is exact; the packet's
pinned 711-digit `N` also agrees exactly with my independent reconstruction.

## 6. The packet verifier

Rerun from the branch tip: **3345 checks, 0 failed, OK** (residue pass
resumed from its checkpoint; the cached records are re-validated by range
checks and fresh spot residues at two primes). The checks are exact
(`Fraction`/integer, rigorous log brackets). Non-vacuity, by mutations of a
scratch copy (the cache kept valid):

* one digit of `PINNED_N[X8050]` changed: 1 failure, exit 1;
* the note's displayed `P` of `XGEN` truncated: 1 failure, exit 1;
* the trace assembly `G[o+16] @ F[o]` swapped: the `[B]` direct-trace checks fail;
* `P_LOC` changed to `1`: 5 `[D]` failures, exit 1.

Coverage caveat: 3200 of the 3345 checks are the per-origin CRT modulus/range
checks (400 origins times two, four witnesses); the exact values are pinned by
the `N`, margin and `P_0` checks, and the `[D]` checks are inequalities with
slack - a `10^-18` change of `P_LOC` passes - so the exact displays rest on the
pinned comparisons plus my independent verifier. This is a coverage caveat,
not a false claim.

## What is not checked

The all-`L` arguments are checked as proofs on paper, not machine-checked;
the imported statements ((I-RES2), (I-VOTE), (I-GATE), (I-RES-CERT), (I-GEN),
(I-Z), (I-R), (I-TRA), (I-YARD), (I-DEF), (I-E12)) are taken at their audited
scopes, not reproved; in particular ARC/SPLITF'/SPLITCLEAN' failure of the four
is (I-RES2), and `J_near`/`P0l`/`Pupper` are not recomputed here (they are
res2's audited values). No Lean is involved.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-W1--R-W2 (applied on this audit branch); every packet item passes after the repairs and the universal O5 statement stays **OPEN**.
