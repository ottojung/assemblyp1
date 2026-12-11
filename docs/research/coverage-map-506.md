# Exact coverage map for the 5% milestone (#506)

Status: **reconciliation record, independently audited**
(`coverage-selector-audit-506.md`, commit `9b879db`: all 32 rows match their
cited notes; regime boundaries and the uncovered set hold; the de Bruijn
claim passes with a monotonicity repair; section 0.4's claim that the
count-one branch is unreadable is wrong, the branch is readable at `50036d6`),
2026-12-11. It collects what the accepted
notes on `main` and the open results on the #550/#551/#553 branches actually
cover at exactly 5% symmetric substitution noise, and what they do not. It
proves no new estimator theorem and completes no milestone. It is not a Lean
result. One branch named by the task, `research/506-count-one-witness-profiles-20261211`
at `50036d6`, was **not readable** from this checkout or from `origin`
(see §0.4); no row below depends on it.

## 0. Scope, conventions, and evidence labels

### 0.1 Benchmark

The controlling plan is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
The class is primitive oriented circular DNA genomes `S` of unknown length
`h=|S|`, common read length `L`, `h>=L>=2`, with singleton own-length
`L`-spectrum fibre, branching permitted. The input is `n` iid oriented
uniform-start reads of length `L`, each coordinate independently substituted
with probability `1/20`. The estimator receives `L`, `n`, the confidence and
the reads, but neither `h` nor a length ceiling `B`. The target is
`N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, with
worst-case word-RAM time `O(nL)` for `n>=1`, including preprocessing,
guards and explicit output.

### 0.2 Notation

    t = ceil(log2(1/delta)),  delta = 2^-t,  t >= 3
    b = ceil(log2 L),  b_h = ceil(log2 h),  k = h-L
    V = 3307/3136,  U = 59/3136,  c = U/V = 59/3307
    D = 4^L,  K = ceil(L sqrt(V^L))
    LB_B = c0 B^4 t / L     (B > L, adjacent one-C lower bound)
    LB_= = c1 L (t + log2 L) (B = L, full-read two-defect scale)

`LB_B` is the order proved in
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7
(and repeated in the other notes); the constant is not optimized. At `B=L`
the `Theta(L(t+log L))` scale has a proved lower bound from the full-read
two-defect family (reviewed through
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md)) and a
matching *analytical candidate* upper bound in the archived
`full-length-noisy-sharp-506.md`; the latter is not on `main` and is not
re-proved here. The only kernel-checked minimax milestone is the clean
`epsilon=0` one in [clean-operational-minimax-506.md](clean-operational-minimax-506.md);
it is outside this 5% map and is not counted as a row.

### 0.3 Coverage notions and evidence labels

* **Pointwise coverage**: some result gives error `<=delta` for the truth at
  some explicit sample count. This can be much weaker than the benchmark.
* **Competitive coverage**: some single-output, length-blind result gives
  `n <= C N*(B,L,delta)` for an absolute `C`, with worst-case `O(nL)` work.
  This is the notion the milestone needs.
* **Candidate coverage**: the truth's rotation appears in an output list, but
  no selector identifies it. This is weaker than competitive coverage.

Evidence labels: **A** = an independent audit or review of the stated scope is
recorded in the note or its audit record; **U** = no independent audit;
**KC** = a kernel-checked Lean component (the structural count-one and
heavy-cycle theorems, not the 5% estimator). "All-input" means the stated
worst-case work bound holds on undersampled and malformed inputs with explicit
guards and fallbacks; every row with an `O(nL)` claim below is all-input in
that sense.

### 0.4 The unreadable branch

`git cat-file -t 50036d6` fails and `git ls-remote origin` has no ref containing
that commit or a branch named `research/506-count-one-witness-profiles-20261211`.
The branch is therefore neither in the shared object store nor on `origin`.
I did not reconstruct it from the packet text. The de Bruijn question in §5.1
is answered for the standard order-`(L-1)` de Bruijn truth from first
principles and the accessible notes.

## 1. Positive results at 5%

All rows are at exactly `epsilon=1/20`. "LB?" is whether the estimator is
length-blind (receives neither `h` nor `B`); a row marked "only h=L" is
formally length-blind but has no selector for other lengths.
"vs LB" compares the sufficient sample count with `LB_B` for `B>L` and with
`LB_=` at `B=L`.

### 1.1 Positive rows

| ID | Result and file @ commit | Truth class and (h,L) | Sufficient n | vs LB | Runtime and inputs | LB? | Ev. |
|---|---|---|---|---|---|---|---|
| P1 | dense split-sample certificate, [dense-split-certificate-506.md](dense-split-certificate-506.md) @ `78313c4` (main) | every truth in the benchmark; any `h>=L` | `C[4^L + t h^4 V^L(c+1/h)]` | not competitive: ratio `Omega(L V^L)` for `B>L`, exponential at `B=L` | `O(nL+L)` all-input | yes | A |
| P2 | autocorrelation argmax on two defects, [sparse-dense-audit-506.md](sparse-dense-audit-506.md) §2 @ `c0cdad9` (main) | `h=L`, `S_d` (`C` at `0,d`, `A` elsewhere), `L>=5`, `d<=floor((L-1)/2)` | `64 L(t+b)` | at `B=L` matches `LB_=` up to constants | `O(nL log L)` conditional on an exact integer-convolution subroutine; **not** `O(nL)` | yes (no `h` input) | A |
| P3 | bounded-defect reconstruction, [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) @ `e1de87a` (main) | `h>=L`; at most `Q` positions differ from one background letter | `C_Q h^4 t/L` | competitive for `B>L` (`h<=B`); at `B=L` the count `L^3 t` is not | `O_Q(nL+L)` all-input | yes | A |
| P4 | sparse lag changes, [sparse-lag-changes-506.md](sparse-lag-changes-506.md) @ `e1de87a` (main) | `h>=L`; some `p<=min(P,L-1)` has `D_p(S)<=Q` | `C_{P,Q} h^4 t/L` | as P3 | `O_{P,Q}(nL+L)` all-input | yes | A |
| P5 | bounded rotation ambiguity, full length, [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) @ `bbd6359` (main) | `h=L`; subgroup `H0<=Z_L`, order `<=Q`, separation `>=5a` outside `H0` | `(C_Q+1)L(t+b)` | competitive at `B=L` | `O_Q(nL+L)` all-input | only `h=L` | A |
| P6 | near-full rotation ambiguity, [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md) @ `bbd6359` (main) | `5h<6L`, `Q<=31`, (A): separation `>=2k+5a_h` outside order-`<=Q` subgroup | per proposed `h`: `C'_Q h(t+b_h)`; scan guard `C''_Q L^2(t+2b)` | candidate list only; no single-output comparison | `O_Q(nL+L)` guarded | yes | A |
| P7 | separated full-length generator, [separated-alignment-506.md](separated-alignment-506.md) @ `2eb8c1f` (main) | `h=L`; `D(S)^2>=64Lb` | `32 L(t+b)` | competitive at `B=L` | `O(nL+L)` all-input | only `h=L` | A |
| P8 | separated near-full candidate list, same file | `5h<6L`; `D>=2k`, `(D-2k)^2>=96hb_h` | guard `400 L^2(t+2b)` | candidate list only | `O(nL+L)` guarded | yes | A |
| P9 | separated length certificate, [separated-length-certificate-506.md](separated-length-certificate-506.md) @ `8325a29` (main) | band `5h<6L`; `D>=2k+5a_h` | `C1 L(t+b)` at `B=L`; `C2 L^3 t` at `B>L` | competitive both | `O(nL+L)` all-input | yes | A |
| P10 | bounded-ambiguity length certificate, [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) @ `7c9f646` (main) | band; `Q<=6`; (A): `D_s>=2k+12(Q+1)a_h` outside order-`<=Q` subgroup | `O_Q(L(t+log L))` at `B=L`; `O_Q(L^3 t)` at `B>L` | competitive both | `O_Q(nL+L)` all-input | yes | A |
| P11 | filtered count-one window, [filtered-unique-window-506.md](filtered-unique-window-506.md) @ `edb52ac` (main) | band; (A) subgroup separation, any fixed `Q` | certificate `C_Q L^3(t+2)`; conditional composition `O_Q(L(t+log L))` at `B=L`, `O_Q(L^3 t)` at `B>L` | competitive only under the conditional #536 composition | `O_Q(nL+L)` all-input | yes | U |
| P12 | filtered spectrum, [filtered-spectrum-506.md](filtered-spectrum-506.md) @ `edb52ac` (main) | band; (C): at most `Q` starts within `12(Q+1)a` of every anchor | `O_Q(L(t+log L))` at `B=L`; `O_Q(L^3 t)` at `B>L` | competitive both | `O_Q(nL+L)` all-input | yes | U |
| P13 | filtered all lengths, [filtered-all-lengths-506.md](filtered-all-lengths-506.md) @ `edb52ac` (main) | any `h>=L`; (C*) with radius `24(Q+1)a(32Qh)` | `C_Q L(t+log L)` if `h=L`; `C_Q h^3 t` if `h>L` | competitive for `B>L`; matches `B=L` | `O_Q(nL+L)` all-input | yes | U |
| P14 | gap-elimination markers, [gap-elimination-markers-506.md](gap-elimination-markers-506.md) @ `fe8c91b` (main) | `3h<4L`; some labelled pattern of `r<=3` offsets occurs once | `C L^3 t` | competitive `B>L`; **not** at `B=L` | `O(nL+L)` all-input | yes | A |
| P15 | monotone laps, `monotone-lap-certificate-506.md` @ `631eacf` (PR #550 branch) | dense (D): `h^4>=LD`, `h^2>=L^2 V^L`; heavy-cycle condition (A), (B), (C) or (E) | `C_Q h^4 t/L` | competitive `B>L`; does not address `B=L` | `O_Q(nL+L)` all-input | yes | A |
| P16 | dense certified prefix, `dense-certified-prefix-506.md` @ `7238a89` (PR #551 branch) | dense: `h>=64K`, `h^4>=D K^2`; `B>L` | `C N*(B,L,1/20,2^-t)` | competitive by construction in the dense regime | `O(nL+L)` all-input | yes | A (audit at `00e2dad`) |
| P17 | projected dense prefix, `projected-dense-prefix-506.md` @ `9dcdd1f` (PR #553 branch) | dense: `h>=64K`, `h^4>=D K L`; `B>L`; randomized | `C N*` | competitive in the dense regime | `O(nL+L)` all-input | yes | U |

### 1.2 Reading the positive table

* P1 is the only result that covers every truth, and it is exponentially
  non-competitive. The gap is therefore not a missing pointwise estimator
  but a missing *competitive* one outside the listed subclasses.
* P2 is the only result at `B=L` for the high-ambiguity two-defect family, and
  its runtime misses the `O(nL)` target by the per-read convolution
  `log L`. That is the sharp full-read bottleneck in its concrete form.
* P3--P5 and P7--P10 are the audited `O(nL)` positive results on `main`.
  P3/P4 pay `LB_B` at `B>L` but not the `B=L` scale; P5/P7/P9/P10 pay the
  `B=L` scale for their subclasses.
* P6 and P8 are candidate-list generators only. P11--P13 are unreviewed
  analytical candidates. P15--P17 are dense-regime results; they are the only
  rows whose sufficient count is stated directly as a constant multiple of
  `N*` for `B>L` (P3/P4 reach the same comparison through the lower bound).
* The dense regime is the set of very long truths: `h` at least `64K`, which
  is exponential in `L`. It does not contain any `h=L` truth (checked in the
  verifier) and it is disjoint from the near-full band `5h<6L`.

### 1.3 Conditional and support lemmas (not estimators)

| ID | Lemma and file @ commit | Content | Evidence |
|---|---|---|---|
| S1 | single-placement moments, [single-placement-moments-506.md](single-placement-moments-506.md) @ `5c77f1b` (main) | exact degree-`<=6` inverse-channel moment primitive with `O(1)` work per read, uniform over adaptively chosen queries at `m_h=O(h^2(t+b_h))` reads; the length-scanning budget is **conditional on a missing exact deck-reconstruction algorithm** | A |
| S2 | multiplicity bound, [moment-reconciliation-506.md](moment-reconciliation-506.md) §5.5 @ `dccc2d1` (main) | under `V-D(Q)`, a window of multiplicity `m` has `m/h <= Q/min(L,tau)`, so a cluster of `<=Q` windows has mass `<=Q^2/min(L,tau)` | A |
| S3 | count-one fine stage, same note §5.6 | if a supplied pattern has one match, span `s<L`, `q` offsets and `L-s=Omega(L)`, length `h` is recovered from `O_q(h^4/L log(1/delta))` reads in `O_q(nL)`; finding such a pattern is open | A |

S1--S3 are building blocks, not length-blind estimators of the benchmark. S1
is also the source of the `Omega(L)` exact-oracle obstruction in O11.

## 2. Restricted-model obstructions at 5%

These rows do not lower-bound general word-RAM time. Each rules out a named
access or information model. "Any n" means the two truths are indistinguishable
for every sample count in that model.

| ID | Model and file @ commit | What is ruled out | Bound | Ev. |
|---|---|---|---|---|
| O1 | exact clean moment oracle, degree `<=r`, [sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md) §1 @ `429d12e` (main) | `O(log L)`-query bounded-degree moment shortcut at `B=L` | `Omega(L)` individual queries for fixed `r>=2`, `delta<=1/8` | A |
| O2 | capped noisy coordinate access `r<=L/2`, same §2--4 | constant-coordinate sampling made sample-optimal by adaptivity | `n = Omega(L^3 log(1/delta)/r^2)` | A |
| O3 | full-access raw inspections, same §5 | very few raw symbols inspected | `Omega(L^2 log(1/delta))` distinct raw symbols worst case | A |
| O4 | fixed coordinate masks, same §6 | fixed-mask schemes at the `log L` factor | `E sum binom(|T_j|,2) = Omega(L^3 log(L/delta))`, hence `Omega(L^2 log(L/delta))` symbols | A |
| O5 | supplied word, exact placement, same §7 | exact per-read placement as a reconstruction method | Bayes success `Theta(1/L)`, at most `min(1,57^2/L)` per read | A |
| O6 | pair marginals / at most two coordinates per read, [pair-length-collision-506.md](pair-length-collision-506.md) @ `c69f3bf` (main) | length determination from pair statistics | any `n`: two primitive singleton truths of lengths `7k` and `14k` at `L=4k+1` have identical pair signatures (and noisy marginals) | A |
| O7 | degree-`r` marginals / `r` coordinates per read, [linear-degree-length-collision-506.md](linear-degree-length-collision-506.md) @ `7b4271b` (main) | any fixed-degree marginal scheme | any `n`: `r=floor(k/32)` with `h=2^k-1` versus `2h`, `L=2k+1`; even `B=2h` does not determine the length | A |
| O8 | block-histogram sketches, [block-histogram-barrier-506.md](block-histogram-barrier-506.md) @ `ceee0f4` (main) | folding a read into `o(L)` positive histograms at the sharp full-read scale | `(1/M) sum_d E_d[sum_j b_j] >= c L^2(t+log L)`; if all `b_j<=b`, `n>=cL^2(t+log L)/b`. Uniformly shuffled positions: `n=Omega(L^3(t+log L)/b^2)` | A |
| O9 | per-read `b`-bit sketches, [short-sketch-information-506.md](short-sketch-information-506.md) @ `c24728b` (main) | short per-read messages, including adaptive and variable-length ones | fixed maps: `sum_j g_L(b_j)>=cL^2(t+log L)`; adaptive: `E_ref sum_j g_L(b_j)>=cL^2 t`; variable-length: `h_L` in place of `g_L`. Matching one-bit protocols exist in the same restricted model | A core; U for grouped/variable extensions |
| O10 | m-sequence counterexample, [moment-reconciliation-506.md](moment-reconciliation-506.md) §2 @ `dccc2d1` (main) | any uniform five-AP-offset plus one-lag anchor | at `h=127`, `L>=106`, no five-offset pattern has count 1 (positive counts are `>=3`; exactly 3 or 4 at full rank) | A |
| O11 | exact oracle at known `h`, model E degree `<=6`, same note §3 | `O(1)`/`O(log h)` adaptive exact-oracle shortcuts | `Q=Omega(h)` queries; the signed distance set has size `<=30`, `<=15` in half range | A |
| O12 | per-length scanning accounting, same note §4.2 and S1 §3 | scanning every proposed `h` with the fixed `m_h=Theta(h^2(t+b_h))` schedule inside an `O(nL)` target | `Theta(L^4(t+b))` versus an `O(L^4 t)` allowance: a `log L` gap at constant `t`; an accounting obstruction to that scheme only | A |

O8 and O9 do not conflict with O3: the first two restrict what a read may be
compressed to, while O3 counts raw input symbols under full adaptive access.

## 3. What is covered

Ignoring constants and the design-constant parameters, the union of the
positive rows that give a single output with worst-case `O(nL)` work is:

* **At `B=L`**: truths whose rotation-close set is bounded by a fixed `Q`
  (P5), or separated with `D^2>=64Lb` (P7), or satisfying the band separation
  (P9, P10), or satisfying the close-start condition (C) (P12, unaudited).
  Statistically, the two-defect family is also covered at the `B=L` scale
  (P2), but with `O(nL log L)` work.
* **At `B>L`**: bounded-defect truths (P3), sparse-lag truths (P4),
  near-full-band truths with bounded close starts or bounded ambiguity
  (P6, P8--P13), degree-3-marker truths in `3h<4L` (P14), and dense truths
  `h>=K` with cycle restrictions (P15) or `h>=64K` (P16, P17).
* **Everywhere pointwise**: all truths at the exponential sample count of P1.

## 4. The uncovered set

### 4.1 Definition

Fix a tuple `kappa` of design constants (the `Q`'s, `P`, and the various
absolute constants). Let `C_kappa` be the union of the truth classes of the
positive rows that use constants bounded by `kappa` and give either a
competitive single-output `O(nL)` algorithm or a `B=L`-scale `O(nL)`
algorithm. Define

    U(kappa) = { (S,L) : (S,L) is in the benchmark } \ C_kappa.

This is the set relevant to the milestone, because the milestone asks for
**one** algorithm whose constants do not depend on `h`, `B`, `L`, `delta` or
`n`. Every published family that covers a subclass is either parameterized by
a fixed `Q` (or `P,Q`) or restricted to a regime (`h=L`, a band, a dense
range, or an explicit sparse family), and none is uniform over them:

    for every fixed kappa, U(kappa) is nonempty.

The dense-split row P1 is excluded from `C_kappa` because it is not
competitive; it is pointwise coverage of all of `U(kappa)` at an exponential
sample count.

### 4.2 Structural description

`U(kappa)` contains at least the following.

**(a) The `B=L` high-ambiguity core.** All primitive singleton `S` of length
`L` that have more than `Q` close rotations for the chosen `Q`, are not
separated, and do not satisfy (C). The two-defect family `S_d` is an explicit
member for `L-1>Q` (checked for `L=8..60`, `Q=1..6` in the verifier): it has
`L-1` nonzero shifts at Hamming distance `<=4`, while `5a>=5` and
`12(Q+1)a>4`. Even its statistical estimator P2 has `O(nL log L)` work, so it
is outside the strict `O(nL)` target as well.

**(b) The `B>L` middle band.** Truths with

    6L/5 <= h < K        (so not near-full and not #550-dense),

that are not bounded-defect, not sparse-lag, and have no degree-3 unique
marker (automatic since `3h>=4L`). `#551/#553` need `h>=64K>K`. The explicit
witness in the verifier is `L=30`, `h=60`, a primitive singleton-fibre word
formed by concatenating a 30-mer with a two-mutation copy: it has more than
six non-background positions for every background letter, `D_p>6` for every
`1<=p<L` (so it is outside P4 for every `P` at `Q=6`), and it fails `(C*)` at
every `Q=1..6` because that condition's radius
already exceeds `L` while `h>Q`. Here `K=67`, so every dense guard fails.

**(c) The near-full band outside the separation conditions.** Truths with
`5h<6L` for which more than `Q` starts are close to some anchor and the
ambiguity is not confined to a subgroup (so (A) and (C) fail). The m-sequence
of O10 at `h=127`, `L>=106` is a structured example of a high-ambiguity
near-full truth; it is primitive with a singleton spectrum.

**(d) Everywhere else at fixed constants.** For `Q` fixed, a word with more
than `Q` non-background positions and `h>Q` is outside P3; a word with
`D_p>Q` for every `p<=P` is outside P4; and so on. Increasing `kappa` shrinks
`U(kappa)` but never proves a uniform theorem: the constants in P3--P13 grow
with `kappa`, and several notes state explicitly that their `Q` cannot grow
with `L`.

Nonemptiness for an arbitrary fixed `Q` (not only `Q<=6`) follows because
`K/L = V^(L/2)` grows without bound: choose `L>Q` with `2L<K`, and a generic
concatenation `W W'` with a few mutations has more than `Q` non-background
positions and `D_p>Q` for every fixed `p<=P`. Then `h=2L` is below every dense
threshold and outside the near-full and marker bands. The verifier checks the
explicit `Q=6` instance; the general step is this inequality.

### 4.3 What is *not* claimed about U

* `U(kappa)` is not claimed to be hard. No general lower bound is known
  outside the restricted models of §2.
* It is not claimed that `U(kappa)` is invariant under changing `kappa`; only
  the nonemptiness and the explicit witnesses are claimed.
* The count-one branch at `50036d6` was not read, so `U` is the complement of
  the accessible results only.

## 5. The two specific questions

### 5.1 Does the dense certified-prefix regime cover the order-`(L-1)` de Bruijn truth?

Take the standard meaning: `S` is a cyclic de Bruijn sequence of order
`L-1` over the DNA alphabet, so

    h = 4^(L-1),

and every length-`(L-1)` word occurs exactly once.

**Structural membership.** `S` is primitive, all its `(L-1)`-windows are
distinct, and therefore every length-`L` window has multiplicity one. The
de Bruijn graph of its `L`-spectrum has each `(L-1)`-vertex once with one
outgoing and one incoming edge, hence is one directed cycle. Every competitor
with the same `L`-spectrum spells an Euler circuit of that cycle, so it is a
rotation of `S`: the own-length `L`-spectrum fibre is singleton. This is
exactly the benchmark class, and it has `h` count-one windows rather than a
unique one. The verifier constructs such sequences for `L=2..5` and checks
primitivity, distinctness and unit window counts directly.

**Dense arithmetic.** With `K=ceil(L sqrt(V^L))` and `D=4^L`, the verifier
checks exactly:

| L | h=4^(L-1) | K | #550 (D) | #551 `h>=64K`, `h^4>=D K^2` | #553 `h^4>=D K L` |
|--:|--:|--:|:--:|:--:|:--:|
| 2 | 4 | 3 | yes | no | no |
| 3 | 16 | 4 | yes | no | no |
| 4 | 64 | 5 | yes | no | no |
| 5 | 256 | 6 | yes | no | no |
| 6 | 1024 | 8 | yes | **yes** | **yes** |
| 7 | 4096 | 9 | yes | yes | yes |
| 8 | 16384 | 10 | yes | yes | yes |

**Answer.** Yes for `#551` and `#553` as soon as `L>=6` (and for all larger
`L`), with enormous margin. For `L=2..5` they fail only the `h>=64K` guard,
but `#550` still covers the truth: its dense conditions hold and the heavy-edge
set is empty (all window counts are one), so condition (A) is satisfied. Thus
*the whole dense family* covers the order-`(L-1)` de Bruijn truth for every
`L>=2`. The near-full rows never apply to it, since `5h<6L` fails for every
`L>=2` (checked).

**Caveat.** More generally, any truth with all `(L-1)`-windows distinct (a
de Bruijn-order `L-1` word, of length `h<=4^(L-1)`) has an empty heavy-edge
set, so the dense answer depends only on its `h`: `#551/#553` cover it exactly
when `h>=64K`, and `#550` exactly when `h>=K`. If the intended truth was a
length-`L` word (`h=L`), then `h=L<K` and `#551/#553` do not apply at all;
only the `B=L` rows of P5/P7/P9/P10/P12 would. The branch at `50036d6` could
not be read, so I cannot confirm which object it used. The positive answer
above is for the standard de Bruijn sequence of order `L-1`, where
`h=4^(L-1)`.

### 5.2 Do the positive results compose into one length-blind selector?

**Union bound.** Each result is stated at confidence exponent `t`. If `k`
independent branches are run at exponent `t+2` and their failure events are
unioned, the total is `k 2^-(t+2) = (k/4)2^-t`, which is below `2^-t` exactly
for `k<=3` (checked for `t=3..10`). The map has more than three main branches
(`B=L` full-length, near-full, dense, bounded-defect, sparse-lag, marker), so
the naive union at `t+2` fails at `k>=4`. This is repairable: run at
`t' = t + ceil(log2 k) + 2`, which costs a constant factor in every sample
budget and keeps every `O(N*)` comparison intact. So the union bound alone is
not the obstruction.

**Guard conflict.** At `B=L` the `B>L` branches have guards of order `L^3 t`
(P3, P4, P9--P11, P14), while the `B=L` benchmark is only
`Theta(L(t+log L))`: they cannot all run on the same `n` at the sharp
`B=L` scale. The dense branches require `h>=K` (P15) or `h>=64K` (P16, P17),
and `h=L<K<64K` for every `L>=2` (`K>=L+1` since `V>1`; checked for
`L=2..64`). Therefore at `B=L` only the `B=L` branches can contribute. At `B>L`
all guards are below a constant multiple of `N*`, so the sample scales do
compose.

**Selector conflict.** This is the real obstruction. Outside its own truth
class a branch has no correctness guarantee, and most rows do not certify
their output. In particular:

* P6 and P8 return candidate lists with no selector.
* P11--P13 prove correctness only under (A) or (C); on another truth their
  returned length or word is not certified.
* P15's branch decisions are internal and its fine sample block is used once;
  P16/P17 select a certified prefix only in the dense regime.
* The only general certificate is P16's comparable-law prefix certificate,
  and it applies only under the dense conditions.

A composed algorithm would therefore need a cross-branch certificate that
identifies the correct output, or a truth-side hypothesis test that is itself
as strong as the open problem. None of the accessible notes supplies one.

**Answer.** No. The positive results do **not** compose into one length-blind
selector: there is no union-bound conflict that a constant-factor increase in
`t` cannot fix, and no guard conflict at `B>L`, but there is no selector
outside the dense regime, and the `B=L` and `B>L` sample scales cannot coexist
at the `B=L` budget. They compose only as a union of subclass guarantees, and
even that union needs a per-branch certificate that most rows do not provide.

## 6. How the uncovered set can be attacked

The accessible obstructions constrain the routes as follows.

* **Not by low-degree marginals or short sketches** (O6--O9): any uniform
  method must use joint information from a full read, or at least
  `Omega(L)` bits/blocks per read at the sharp scale.
* **Not by capped coordinate access** (O2, O4): a method that inspects only
  `r` coordinates per read needs `Omega(L^3 t/r^2)` reads, so it cannot meet
  the `B=L` scale with `r=o(L)`.
* **Not by per-length exact-moment scans** (O1, O11, O12): they need
  `Omega(L)` queries per length or pay a `log L` accounting gap.
* **Not by fixed five-offset anchors** (O10): separators must depend on the
  candidate structure; the m-sequence has positive counts `>=3` for every
  five-offset pattern.
* **The full-access inspection bound O3 is not an obstruction to `O(nL)`**:
  at the proposed full-length optimum it is `Omega_K(nL)`, consistent with
  the target. It says only that the algorithm must read a linear number of
  raw symbols, which an `O(nL)` algorithm does.

The most promising accessible direction is therefore a full-read, batched,
length-blind method for the `B=L` high-ambiguity core, or a rigorous
superlinear lower bound that would trigger the owner's fallback. The unread
count-one-witness-profiles branch is the natural next thing to audit for the
first direction.

## 7. Verifier

`python3 docs/research/verify_506_coverage_map.py` checks, with exact
integer/rational arithmetic and small explicit instances:

1. order-`(L-1)` de Bruijn truths for `L=2..5`: construction, primitivity,
   distinct `(L-1)`-windows, unit `L`-window counts, and the dense
   inequalities; dense thresholds for `L=2..200` (first `#551`/`#553` hit
   `L=6`);
2. disjointness of the near-full band from `K` and `64K` for `L=2..200`, and
   `L<64K` for `L=2..64`;
3. sample comparisons: dense-split versus `h^4t/L` (ratio increasing for
   `L>=7`), `L^3 t` versus `L(t+log L)` at `B=L`, `h^4<=B^4` and
   `L^3<=B^4/L` at `B>L`, and the near-full `(6/5)^4` factor;
4. union arithmetic: `k` branches at `t+2` fit `2^-t` exactly for `k<=3`,
   fail at `k>=4`; the internal sums of #550, #551 and filtered-spectrum;
   `(t+2)/t<=5/3`;
5. the two-defect `B=L` truth against (A), (C) and the separated premise for
   `L=8..60`, `Q=1..6`;
6. the explicit `L=30`, `h=60` middle-band witness, including its
   singleton-fibre certificate and the failure of every standard dense,
   near-full, marker, bounded-defect, sparse-lag and `(C*)` hypothesis for
   `Q=1..6`.

It does not check the analytical proofs, the unbounded minimax statements, or
the unavailable branch's content.

## 8. Ledger

**Question.** What exactly do the accepted and pending 5% results cover, what
is uncovered, do they cover the order-`(L-1)` de Bruijn truth, and do they
compose into one selector?

**Result.** The accessible positive results cover a union of subclasses:
bounded-defect, sparse-lag, near-full-band with bounded close starts or
bounded rotation ambiguity, degree-3 markers in `3h<4L`, and dense truths
(`h>=K` with cycle conditions, or `h>=64K`). At `B=L` the audited `O(nL)`
coverage is bounded rotation ambiguity, separated truths and the band
conditions; the two-defect family is statistically covered only by an
`O(nL log L)` algorithm. No fixed set of design constants covers the
benchmark: the uncovered set contains the `B=L` high-ambiguity core and the
middle band `6L/5<=h<K` outside the sparse classes. The order-`(L-1)` de
Bruijn truth is covered by the dense family for every `L>=2` (by `#551/#553`
for `L>=6`, by `#550` for `L=2..5`). The results do not compose into one
length-blind selector: the union bound is repairable by a constant factor,
the `B=L`/`B>L` guards conflict at the `B=L` budget, and there is no
cross-branch selector outside the dense regime.

**Epistemic class.** Reconciliation of analytical results. All 5% estimator
statements are analytical (audited or unaudited as marked); the only
kernel-checked ingredients are structural Lean theorems
(`SingletonBESTDegree.exists_count_one`, `heavy_out_unique`,
`not_three_out`, `HeavyCycleSpectrum.branching_unique_of_primitive_singleton`),
not any 5% estimator. The finite checks in §7 are exact computations, not
proofs.

**Assumptions.** The #506 benchmark and scope lock; exactly `epsilon=1/20`;
`t>=3`; each row's own design constants and structural hypothesis; `B>L`
for the dense and `B^4/L` comparisons; the `B=L` benchmark scale uses the
archived upper-bound candidate, while its lower bound is reviewed.

**Evidence.** The notes and branches listed in §§1--2 at the stated commits;
the audit records cited there; and `verify_506_coverage_map.py`.

**Failed approaches.** Reading the count-one-witness-profiles branch failed:
commit `50036d6` is absent from the object store and from `origin` (§0.4).
The map also records the restricted models already refuted or obstructed:
pair and linear-degree marginals, block histograms, short sketches, capped
coordinate access, per-length exact-moment scans, and fixed five-offset
anchors.

**Recommended next packet.** First read and audit
`research/506-count-one-witness-profiles-20261211` (unavailable here) against
this map, in particular whether it supplies a cross-branch selector or a
`B=L` high-ambiguity branch. If it does not, the next packet is a strict
`O(nL)` full-read algorithm for the `B=L` two-defect family at the
`Theta(L(t+log L))` sample scale, or a rigorous word-RAM lower bound that
excludes it and triggers the owner's superlinear fallback.

**Branch and commit.** `research/506-s49-coverage-20261211`; the note and
verifier are committed on that branch (commit recorded in its history).
