# Milestone 2: 5% symmetric substitution noise (epsilon = 1/20) for optimal assembly (#506)

**Status.** Research note; not Lean-checked. No closure claim for milestone 2.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Exactly epsilon = 1/20 symmetric substitution; no other noise rate is
considered.

## Plain-words summary

The milestone-2 target is a single length-blind algorithm with
`N_A <= C N*(B, L, delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` (including preprocessing and
output). The merged family analysis gives a conditional theorem: over the
reduced family `F_min` of 39 proposers, the length-ordered tournament
`LOTOUR-F` meets the target for every truth outside the two open sets
`U(a)` and `U(b)(n, delta)`. Both open sets are nonempty or unbounded, so
the unconditional milestone is not claimed.

## 0. Question

At exactly epsilon = 1/20, under the #506 scope lock (primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads
of common length `L`, the estimator receives neither `h` nor `B`), what
does the merged family analysis establish about the target
`N_A <= C N*(B, L, delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
with worst-case word-RAM `O(nL)` for `n >= 1` (including preprocessing and
output)?

## 1. Sources

- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
  (reduced family `F_min`, the family constants, the open sets `U(a)` and
  `U(b)`, and **Theorem M2-C**, the milestone-2 statement in its current
  conditional form).
- [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
  (the exact length-ordered tournament `LOTOUR`, the fast version
  `LOTOUR-F`, Lemma 1, Lemma 2(c), Lemma TS, Theorem LO-P, Theorem LO-F,
  Proposition 5, and the length-blindness arguments).
- [tournament-composition-506.md](tournament-composition-506.md)
  (branch conditions (B1)-(B4)).
- [m2-plugin-506.md](m2-plugin-506.md) (`N*` monotonicity in `B`, Lemma
  1(b)).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  (scope lock).

## 2. Setup

Use the #506 benchmark: truths `S in C_506(L)` (primitive circular DNA
words whose own-length `L`-spectrum fibre is a singleton), `h = |S| >=
L >= 2`; `n` iid uniform-start oriented reads of common length `L`; the
estimator receives only `n`, `L`, `delta` (or `s = ceil(log2(1/delta))`)
and the reads, never `h` or `B`. Target: for every `B >= L` and
`0 < delta <= 1/8`, `N_A <= C N*(B, L, delta)` uniformly in `B >= L`,
and worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing
and output.

## 3. Analysis

### 3.1 The reduced family `F_min`

The reduced family is rows `1-15, 19-25, 27, 29-40, 42, 44-46`, with
**`k = 39`** (35 distinct algorithms, counting the `R3` branch once). The
family constant is

`C = max(18 max_{q in F_min} c_q + 1, C_LO(39)) >= 18 x 2^4140 + 1`
(equality unless one of the judgement-level constants of rows 17-24 and
29 exceeds `2^4140`, or `K_M > 2^4123`). At `K_M = 10^9`, `C_LO(39) =
6.825 x 10^14` and the LO-F budget is `0.8279 delta`.

### 3.2 Theorem M2-C (milestone 2 in its current conditional form)

**Theorem M2-C.** [proved, composed from the cited audited statements,
with the inputs listed below] For every `L >= 2`, `B >= L`,
`0 < delta <= 1/8`, every `S in C_506(L)` with `|S| <= B` and every
`n >= C N*(B, L, delta)` with `S notin U(a) ∪ U(b)(n, delta)`, the
length-ordered tournament `LOTOUR-F` run with `F_min` outputs a rotation
of `S` with probability at least `1 - delta`. On every input it uses
worst-case `O(nL)` word-RAM work for `n >= 1` (`O(nL + L)` at `n = 0`),
including the branch calls, the membership filter and writing the
output, and it receives only `n`, `L`, `delta` and the reads. So
`LOTOUR-F` over `F_min` is `(C, delta)`-optimal in worst-case `O(nL)`
for every truth outside `U(a) ∪ U(b)(n, delta)`. An `n`-free superset is
obtained by dropping the conditions on `n`.

### 3.3 Length-blindness without `B`

The length-blindness of `LOTOUR-F` comes from Lemma 2(c) of
[length-ordered-tournament-506.md](length-ordered-tournament-506.md)
(two-point bound in the class of the true length) together with the
monotonicity `N*(|S|) <= N*(B)` (m2-plugin Lemma 1(b)). It does not use
a size estimate `B_hat`, `N~` or `X5(5)`. The output rule of Lemma 1
(shortest candidate that no longer-or-equal candidate strongly beats)
needs no contest in which a shorter candidate could beat a longer one.

### 3.4 The open sets `U(a)` and `U(b)`

`U(a)` is the set of truths in `C_506(L)` that lie in no home class of
`F_min`. `U(a)` is nonempty: `SPREAD2` (proved) and `SHADOW`,
`SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P` (membership in `C_506`
numerical) are members. `SPREAD2` is a proved member at `h = L` (prime
`L = 262147`, `k = 55`, `tau_0 = 2901`, `S = C A^{x1 - 1} C A^{L - x1 - 1}` with `x1 = 131000`); the others are numerical members in the band
`2L <= h < K`. `U(b) = U(b)(n, delta)` lies beyond `2^4137.8` letters
and is not excluded. Hence `U(a) ∪ U(b)(n, delta)` is not empty, and
Theorem M2-C is conditional on `S notin U(a) ∪ U(b)(n, delta)`. The
unconditional milestone (with `U(a) = U(b) = empty`) is not claimed.

## 4. What this does not show

- No closure of milestone 2: the unconditional statement
  `N_A <= C N*(B, L, delta)` for every truth (with `U(a) = U(b) = empty`)
  is not proved, and no general lower bound or impossibility result is
  claimed.
- No Lean proof: the Lean endpoints of the clean and noisy ML optimality
  statements are separate; this note records the merged family analysis.
- The open-set memberships (especially the numerical ones) are evidence
  for nonemptiness, not proofs of list-completeness.
- No claim that the residual `U(a) ∪ U(b)(n, delta)` is strictly larger
  than stated; no truth in the difference is exhibited.

## 5. Verifier

[verify_506_m2_optimal_noisy_eps1_20.py](verify_506_m2_optimal_noisy_eps1_20.py)
(stdlib, `python3 -I`). It checks the finite claims that admit a finite
check: the `F_min` row list and `k = 39`; the constant arithmetic
(`C >= 18 x 2^4140 + 1`, `C_LO(39) = 6.825 x 10^14`, budget
`0.8279 delta`); `SPREAD2` (`L = 262147` prime, `k = 55`, `tau_0 = 2901`,
`x1 = 131000`, word form, `|S| = L`); the `U(a)` member names; the
`U(b)` bound; and the local links of this note.

## 6. Ledger

**Question.** At exactly epsilon = 1/20 under the #506 scope lock, what
does the merged family analysis establish about the target
`N_A <= C N*(B, L, delta)` uniformly in `B >= L` and `0 < delta <=
1/8`, with worst-case word-RAM `O(nL)` for `n >= 1`, for a length-blind
estimator that receives neither `h` nor `B`?

**Result.** Theorem M2-C gives a conditional statement: over the reduced
family `F_min` (`k = 39`), the length-ordered tournament `LOTOUR-F`
outputs a rotation of every `S in C_506(L)` with `|S| <= B`,
`n >= C N*(B, L, delta)` and `S notin U(a) ∪ U(b)(n, delta)`, with
worst-case `O(nL)` word-RAM for `n >= 1` (`O(nL + L)` at `n = 0`),
receiving only `n`, `L`, `delta` and the reads; so
`LOTOUR-F` over `F_min` is `(C, delta)`-optimal in worst-case `O(nL)`
for every truth outside `U(a) ∪ U(b)(n, delta)`. The constant satisfies
`C >= 18 x 2^4140 + 1`; `C_LO(39) = 6.825 x 10^14`; the LO-F budget is
`0.8279 delta`. `U(a)` is nonempty (`SPREAD2` proved at `h = L`;
`SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P` numerical in the band
`2L <= h < K`); `U(b)` lies beyond `2^4137.8` letters and is not
excluded. The unconditional milestone is not claimed.

**Epistemic class.** [proved] for Theorem M2-C as a composition of the
cited audited statements (family rows, Theorem LO-P/LO-F, branch
conditions, Lemma 2(c), Proposition 5); [numerical] for the family
constants and the open-set memberships; [judgement] for the equality
caveats of the constant `C`. The open-set memberships are evidence for
nonemptiness, not list-completeness proofs.

**Assumptions.** The #506 scope lock; exactly epsilon = 1/20;
singleton own-length `L`-spectrum fibre truths; `n` iid uniform-start
oriented reads of common length `L`; the estimator receives neither
`h` nor `B`; the cited source facts (family rows, Theorem M2-C, the
open-set descriptions).

**Evidence.** This note; [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
(§2.3, §3, §4, §5); [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
(§§2-7); [tournament-composition-506.md](tournament-composition-506.md);
[m2-plugin-506.md](m2-plugin-506.md); the verifier
[verify_506_m2_optimal_noisy_eps1_20.py](verify_506_m2_optimal_noisy_eps1_20.py).

**Failed approaches.** None (this packet records the merged family
analysis; it does not attempt new mathematics or new lower bounds).

**Recommended next packet.** Finish the remaining inputs of Theorem
M2-C: the `k = 39` arithmetic of LC-K (budget, `C_LO(39)`, `R(k)`),
the open-set questions (the missing `h = L` and band members of `U(a)`,
and a bound on `U(b)`), and the `O(nL)` fast-contest residual pieces
(Theorem LO-F residual and the `B = L` slice).

**Branch and commit.** `packet-506-milestone2-opt-noisy`, based on
`origin/optimal-noisy`; primary commit `9239cc42fea5904bac56a0516bdb83f02932043b` (note + verifier).
