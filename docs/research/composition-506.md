# Composition of the 5% algorithm: one conditional theorem with every open piece named (#506)

Status: **correction (middle-band-certified-audit-506.md): the certified-branch
interface of Definition 3.1 is unsatisfiable together with completeness in
every regime, so the reduction below must be restated with the promise
interface (Definition P of that audit); the audit finds the composition
survives under it, with a selector X3' with larger constants.** Earlier
status: **research composition note, independently audited** in
`composition-audit-506.md` (the reduction `X1`-`X10 => T` passes with
repairs: the comparator knows `B`, not `h`; the dispatch with
`ti = ceil(t)` costs a `4/3` factor in `C`; the full-read gate is an
`X5(4)` condition, not `X1`; the constant of Theorem 3.1 must also carry
`G/c_B` and `4G_=/c_=`; `k <= 16` is asserted, not derived; `X10` omits
the audited `O(nL)` k-mer decoder for `L <= 9` and rigid truths), session 49, 2026-12-11, branch
`research/506-s49-compose-20261211`. It proves no new estimator and no lower
bound. It re-derives the composition steps that no audited note covers (the
dispatch at the real-confidence conversion, the union bound across branches,
the regime partition and the cross-regime certificate hazard) and states the
end-to-end 5% algorithm as one conditional theorem `X1-X10`. `X1-X5` are
proved; `X6-X10` are open, each with the subclasses on which something is
proved named exactly. It is not a Lean result, does not change the #506 goal
and does not complete milestone 2.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly `epsilon = 1/20` symmetric substitution).

Companion finite check:
[`verify_506_composition.py`](verify_506_composition.py) (standard library
only; exact integer/rational arithmetic). It checks the regime arithmetic, the
dispatch inequalities, the confidence conversion and the union bound; it does
not check any analytical proof.

## 0. Scope, conventions and evidence labels

### 0.1 What this note is

This note assembles the accepted and audited piecewise results into the shape
the milestone needs: one length-blind estimator with a cheap dispatch and one
selector, and a theorem of the form "if `X1, ..., X10` then the estimator is
minimax-competitive in `O(nL)`". It deliberately separates

* what is proved (the dispatch, the union bound, the selector interface, the
  regime partition, the `N*` yardstick);
* what is proved only on subclasses (each regime branch); and
* what is open (a certified branch covering each regime).

The lists `X1-X10` are the reduction. `Theorem 3.1` is not a proof of the
target: it is a proof that the target follows from `X1-X10`, and five of the
ten are open.

### 0.2 The notes read

All notes below were read on this branch (whose base is the integration tip
`d37c904` of `s49-integrate-7`, ahead of `origin/optimal-noisy` by the
session's merges), except the middle-band III note and its audit, which are
not on this branch and were read at their own heads:

* the goal and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
* the coverage map [coverage-map-506.md](coverage-map-506.md) and the selector
  [selector-composition-506.md](selector-composition-506.md), both audited in
  [coverage-selector-audit-506.md](coverage-selector-audit-506.md);
* the dense-regime notes `#550`, `#551`, `#553`:
  [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md),
  [dense-certified-prefix-506.md](dense-certified-prefix-506.md),
  [projected-dense-prefix-506.md](projected-dense-prefix-506.md);
* the `B = L` notes:
  [full-read-degeneracy-sharp-rate-506.md](full-read-degeneracy-sharp-rate-506.md)
  and its audit
  [full-read-degeneracy-audit-506.md](full-read-degeneracy-audit-506.md),
  [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) and its audit
  [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md),
  [pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md),
  [pair-class-decoder-506.md](pair-class-decoder-506.md),
  [pinning-autocorrelation-506.md](pinning-autocorrelation-506.md), audited in
  [session49-decoder-pinning-audit-506.md](session49-decoder-pinning-audit-506.md);
* the middle-band notes [middle-band-506.md](middle-band-506.md),
  [three-stage-middle-band-506.md](three-stage-middle-band-506.md) and their
  audit [middle-band-audit-506.md](middle-band-audit-506.md), plus
  `middle-band3-clustering-chernoff-506.md` at `858e75d` on
  `research/506-s49-midband3-20261211` (audited in
  `middle-band3-audit-506.md` at `fe911b0` on
  `research/506-s49-mb3audit-20261211`; neither is on this branch);
* the `N*` notes [nstar-scale-506.md](nstar-scale-506.md),
  [nstar2-separation-506.md](nstar2-separation-506.md),
  [nstar3-uniform-separation-506.md](nstar3-uniform-separation-506.md), audited
  in [nstar-audit-506.md](nstar-audit-506.md) and
  [nstar3-audit-506.md](nstar3-audit-506.md);
* the count-one witness note
  [count-one-witness-profiles-506.md](count-one-witness-profiles-506.md),
  audited at `c43083c`;
* the Lean note [noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md),
  reviewed in [noisy5-lean-review-506.md](noisy5-lean-review-506.md).

Where a note and its audit disagree, this note uses the audit's corrected
statement.

### 0.3 Notation

    t        = log2(1/delta)          (real; the target has 0 < delta <= 1/8, so t >= 3)
    ti       = ceil(max(3,t))         (integer exponent used by integer-t branches)
    b        = ceil(log2 L)
    V        = 3307/3136             (second moment of M(a,Y) under a match)
    u5       = 59/3136              (second moment of M(a,Y) under a mismatch)
    alpha    = 59/56                (max |M(a,Y)|)
    D        = 4^L
    K        = ceil(L sqrt(V^L))      (dense threshold)
    K4       = max(64K, ceil((D K L)^(1/4)))  (dense-prefix threshold, X6)
    U        = max{u in [0,n+L+1] : G u^4 ti <= nL}   (dispatch ceiling; U = 0 if none)
    G        = an absolute constant at least every (N1) branch constant
    G_=      = an absolute constant at least every B=L branch constant

`U` is the *ceiling* (`U` in the dispatch note); `u5` is the channel constant
that some notes also call `U`. They are kept distinct here. The minimax
requirement is `N*(B,L,delta)`; `t` in it is `log2(1/delta)`.

### 0.4 Evidence labels

* **PROVED**: a complete mathematical argument exists in this note or in an
  independently audited note, at the stated scope.
* **PROVED ON A SUBCLASS**: a complete argument exists only for a named
  subclass; the complement is not claimed.
* **CONDITIONAL**: a theorem whose hypotheses are interfaces not currently
  supplied by any branch.
* **OPEN**: no proof at the stated scope.
* **FINITE CHECK**: an exact bounded computation, evidence only.
* **SOURCE FACT**: a definition or a statement of the goal, not a research
  claim.

## 1. The 5% target

### 1.1 Benchmark class (source fact)

Fix `L >= 2`. The truth class `C_506 = C_506(L)` consists of primitive
circular DNA words `S` (alphabet `{A,C,G,T}`) of unknown length `h = |S|`
with `h >= L`, whose own-length `L`-spectrum fibre is a singleton (the
multiset of the `h` length-`L` windows determines `S` up to rotation).
Branching is allowed: the `L`-spectrum graph need not be a single cycle.
A truth `S` has no supplied length `h` and no supplied ceiling `B`.

Reads are `n` iid oriented uniform-start windows of length `L` of `S`, each
coordinate independently substituted with probability `1/20` (symmetric
substitution). The read law is `q_S(y) = (1/L) sum_{r in Z_h} prod_i
K(S_{i+r}, y_i)` with `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`. The
estimator receives `n`, `L`, `delta` and the reads; it receives neither `h`
nor `B`. The comparator in `N*` may know `B`.

### 1.2 The two quantifiers

For a length-blind estimator `A` and a runtime budget, define `N_A(A,B,L,delta)`
as the least `n` such that

    sup over truths S in C_506 with |S| <= B
      Pr[ A(Y_1,...,Y_n) is not a rotation of S ] <= delta,

whenever `A` obeys the runtime budget. The minimax requirement is

    N*(B,L,delta) = the same supremum/infimum without the
                    length-blindness and runtime restrictions
                    (the comparator may know B, h and delta and
                    has unbounded computation).

Both are worst case over truths of length at most `B` and uniform over
`B >= L` and `delta`. This note uses the single-estimator form (one `A` for
all parameters), which implies the per-parameter form.

### 1.3 The target `T`

**Target `T`.** There exist an absolute constant `C` and one randomized
length-blind estimator `A` such that, for every `L >= 2`, every `B >= L`,
every `0 < delta <= 1/8`, every truth `S in C_506` with `|S| <= B`, and every
`n >= C N*(B,L,delta)`,

    Pr[ A(Y_1,...,Y_n) is not a rotation of S ] <= delta,

and `A` uses at most `O(nL)` word-RAM operations in the worst case on every
input (`n >= 1`; `O(nL + L)` at `n = 0`), with words of
`Theta(log(nL+2))` bits, including preprocessing, guards, confidence
decoding and writing the output.

Equivalently `N_A(A,B,L,delta) <= C N*(B,L,delta)` uniformly. The plan's
phrase "for all sufficiently large sample sizes" is exactly the form
`every n >= C N*`.

### 1.4 The yardstick `N*` (what is known)

`N*` is nondecreasing in `B` (the truth class grows). The two boundary
scales `B > L` and `B = L` are settled to constant factors; the uniform
`B > L` upper bound is not:

* `B > L`: `N*(B,L,delta) >= c_B B^4 t/L` with an absolute `c_B > 0`
  ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7; kernel-checked for finite-support comparators in
  [noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md)).
* `B = L`: `10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`
  ([full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §0, audited
  in [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
  §0: PASS for the single-strand oriented read law).
* `B > L`, uniform upper bound: **OPEN**. The best general upper bound is
  the dense-split certificate `C[4^L + t B^4 V^L(...)]`, exponential in `L`,
  and the `N*` notes record that no `O(B^4 t/L)` estimator is known
  uniformly in `L` ([nstar-scale-506.md](nstar-scale-506.md) §5). This is
  not needed for `T` (see `X5`).

Two more yardstick facts are used below: the transposition pair has
`KL = Theta_L(1/h^2)` ([nstar3-uniform-separation-506.md](nstar3-uniform-separation-506.md)
Theorem 1, audited), which refutes the same-length `c/h` conjecture; and the
`k*`-marginal bound is proved only for `k* = 2`, with
`2 lambda^4 = 76832/50625 = 1.517669...` ([nstar2-separation-506.md](nstar2-separation-506.md)
Theorem B; [nstar3-audit-506.md](nstar3-audit-506.md) §4.2 counterexample
`0000101`/`0001001` at `L = 3`). Neither is an estimator.

## 2. The estimator

### 2.1 Shape

One algorithm, one pass of dispatch arithmetic, then a fixed constant number
of branch calls, then a selector. The dispatch uses only `n, L, delta`, so it
is length-blind. The branches are the piecewise algorithms of the notes; each
returns either `ABSTAIN` or a pair `(g, C)` with `g` a circular word and `C` a
certificate. The selector accepts the first verified certificate in a fixed
order and otherwise returns a fixed default `A^L`.

### 2.2 Pseudocode with per-step work bounds

```
A(reads Y_1..Y_n; L, delta):
  # ---- 0. decode and guard (deterministic) ----
  if n = 0: return A^L                              # O(L)
  t  := log2(1/delta)                               # O(min(t,n+1)) after saturation
  if t > n: return A^L                              # sentinel; O(1)
  ti := ceil(max(3,t))                              # O(1)
  b  := ceil(log2 L)                                # O(log L)
  if n < L: return A^L                              # undersampled guard; O(L)
  # ---- 1. dispatch arithmetic (no reads touched) ----
  K  := min{k >= L : k^2 * 3136^L >= L^2 * 3307^L}  # = ceil(L sqrt(V^L))
                                                   # binary search: O(L^2/log n) word ops
  U  := max{u in [0,n+L+1] : G u^4 ti <= nL}        # binary search: O(log n) word ops
  # ---- 2. branch schedule (each call O(nL) worst case) ----
  F := []
  if n >= G_= L (ti+b):
      F += FULLREAD(...)                           # h=L family, X10
  if U >= L:
      F += BOUNDEDDEFECT(...)                      # sparse classes, any h, X9-type
      F += SPARSELAG(...)                          # sparse classes, any h, X9-type
      if U >= K4:
          F += DENSEPREFIX(...)                    # P16/P17, X6
      elif U >= K:
          F += MONOTONELAP(...)                    # #550, X7
      F += NEARFULL(...)                           # X9
      F += MIDDLEBAND(...)                         # X8
  # ---- 3. selector (O(|F| nL) = O(nL)) ----
  for q in F in a fixed order:
      out := q(reads)                              # O(nL)
      if out = (g, C) and VERIFY(C, reads, L, ti):  # O(nL)
          return g
  return A^L                                       # O(L)
```

Notes on the schedule:

* `FULLREAD` is always run when affordable; it is the only family needed
  at `B = L`, and it also covers `h = L` when `B > L`.
* Every `B > L` branch is run when `U >= L`. By `X1` (dispatch), under the
  competitive promise `U >= B >= h`, so this loses nothing; by the same
  lemma, `U < L` certifies `B = L`, so the `B > L` branches are not needed in
  that case.
* `DENSEPREFIX` is gated by `U >= K4`; if `h >= K4` then `U >= h >= K4`,
  so no dense truth is skipped. `MONOTONELAP` is gated by `U >= K`; if
  `h >= K` then `U >= K`.
* `NEARFULL` and `MIDDLEBAND` are called whenever `U >= L`; their internal
  guards decide what they can evaluate. Running a branch outside its class
  is allowed only because the selector requires all-input certificate
  soundness (`X3`); that is precisely where the open pieces are.

### 2.3 Branch table

The "interface" column is what the branch actually supplies today, not what
the composition needs.

| Branch | Truth class it is proved on | Sample scale | Work | Interface today |
|---|---|---|---|---|
| `DENSEPREFIX` P16/P17 | `h >= K4`, `B > L` | `C N*` | `O(nL)` | `h`-correct; checkable prefix certificate sound on the dense subclass |
| `MONOTONELAP` P15 (#550) | `(D)` and `(A)`/`(B)`/`(C)`/`(E)` | `C_Q h^4 t/L` | `O_Q(nL)` | `h`-correct; no selector certificate |
| `MIDDLEBAND` (III Thm 6.1) | `L >= 400`, `6L/5 <= h < K`, `WinSep(2/5-1/L)` | `192 B^4 t/L` | `O(nL)` | `h`-correct; no selector certificate |
| `NEARFULL` P9/P10/P12/P14 | `5h < 6L` subclasses `(A)`, separated, `(C)`, `r<=3` marker | `O(L(t+b))` / `O(L^3 t)` | `O(nL)` | `h`-correct (P12 unaudited); no selector |
| `NEARFULL` P6/P8 | `5h < 6L` under separation | candidate list | `O(nL)` | no selector |
| `FULLREAD` P5/P7/P9/P10/P12 | `h = L` subclasses | `O(L(t+b))` / `O(L^3 t)` | `O(nL)` | `h`-correct (P12 unaudited) |
| `FULLREAD` P2 two-defect | `h = L`, `S_d` | `64 L(t+b)` | `O(nL log L)` | `h`-correct, runtime misses |
| `DENSESPLIT` P1 | every truth | `C[4^L + t h^4 V^L(c+1/h)]` | `O(nL+L)` | fallback only; exponentially non-competitive |

`DENSESPLIT` is the only row for *every* truth; it is exponentially above the
target sample scale for `B > L` and is not scheduled under the target budget.
The bounded-defect and sparse-lag branches are also scheduled (they are
competitive at `B > L`); they are grouped with `NEARFULL`-type rows above
because they are not a new regime.

### 2.4 Work accounting

* Decoding `t`, `b`, `ti` and the guards: `O(t + log L)` word operations,
  saturated against `n`; `O(nL)` for `n >= 1`.
* `K`: `O(log(n+L))` comparisons of `O(L)`-bit integers, i.e. `O(L^2)` word
  operations, which is `O(nL)` under the guard `n >= L`; for `n < L` the
  algorithm has already returned. (Powers by repeated squaring cost a
  geometric series dominated by the last product.)
* `U`: `O(log(n+L))` iterations with saturated `O(1)`-word arithmetic,
  `O(log n) = O(nL)`.
* Branches: a fixed number (at most a dozen) of `O(nL)` calls, so `O(nL)`.
* Certificate verification: `O(nL)` per branch, fixed number, `O(nL)`.
* Output: a word of length at most `U <= n+L+1`, written in `O(n+L) = O(nL)`
  for `n >= 1`.

Total: `O(nL)` worst-case word-RAM on every input, matching the budget
required by `T` independently of the statistical guarantees. The dispatch
itself makes no error: it is exact integer arithmetic.

## 3. The conditional theorem

### 3.1 Certified-branch interface

**Definition 3.1 (certified branch).** A branch is a triple
`q = (H_q, N_q, out_q)` where `H_q` is a set of benchmark truths,
`N_q(B,L,t)` is a sample scale, and `out_q` is a randomized algorithm using
`O(nL)` worst-case bounded-word work that returns `ABSTAIN` or `(g,C)`. It is
*certified* if

1. *(all-input soundness)* for every `L`, every truth `S in C_506` (of any
   length), every `t >= 3` and every read string, if `out_q` returns `(g,C)`
   and `C` verifies then `Pr[g is not a rotation of S] <= 2^-t`;
2. *(completeness on `H_q`)* for every `S in H_q`, every `B >= |S|` and
   `n >= N_q(B,L,t)`, `out_q` returns a verified certificate with probability
   at least `1-2^-t`.

All-input soundness is the strong clause. A branch that is correct only on
`H_q` and is run outside it may return an unchecked wrong answer; this is
exactly what `X3` forbids.

### 3.2 The lemmas

The ten lemmas are stated exactly in §4. Their statuses:

| Lemma | Content | Status |
|---|---|---|
| `X1` | dispatch ceiling and its consequences | **PROVED** |
| `X2` | real-to-integer confidence conversion, union bound, `N*` stability | **PROVED** |
| `X3` | certified selector | **PROVED** (from the interface) |
| `X4` | regime partition of `h >= L` | **PROVED** |
| `X5` | `N*` yardstick | **PROVED** for the two-sided `B=L` scale and the `B>L` lower bound; the uniform `B>L` upper bound is **OPEN** and is not needed |
| `X6` | certified dense branch, `h >= K4` | correctness **PROVED ON A SUBCLASS**; all-input certification **OPEN** |
| `X7` | certified dense-intermediate branch, `K <= h < K4` | **PROVED ON A SUBCLASS** `(D)+(A)-(E)`; general and certification **OPEN** |
| `X8` | certified middle-band branch, `6L/5 <= h < K` | **PROVED ON A SUBCLASS** `W_band`; residual and certification **OPEN** |
| `X9` | certified near-full branch, `L < h < 6L/5` | **PROVED ON SUBCLASSES**; general and selector **OPEN** |
| `X10` | certified full-read branch, `h = L` | **PROVED ON SUBCLASSES**; general and certification **OPEN** |

### 3.3 Main theorem

**Theorem 3.1 (conditional end-to-end).** Suppose `X1-X5` hold and suppose
`X6-X10` hold in their certified-branch form. Then the estimator `A` of §2
satisfies the target `T`: there is an absolute constant `C` (depending only
on `G`, `G_=`, the branch constants and the constants of `X5`) such that for
every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every truth `S in C_506` with
`|S| <= B`, and every `n >= C N*(B,L,delta)`, `A` outputs a rotation of `S`
with probability at least `1-delta` in worst-case `O(nL)` word-RAM work.

*Proof.* Let `t = log2(1/delta) >= 3` and let `k` be the number of branch
calls, `k <= 16`. Set `s = ceil(log2 k) <= 4`, so `t+s >= 3`. Let
`C >= 25 * (4/3) * c_q` for every branch constant `c_q`. Then at the exponent
actually used by a branch (real `t`, or `ti <= (4/3)t`), `X2(a)` gives error
at most `delta`, and `X2(c)` gives
`N_q <= c_q N*(B,L,that exponent) <= 25 c_q N*(B,L,t) <= n`. A single
absolute `C` therefore exists.

Fix `S` with `h <= B` and `n >= C N*(B,L,delta)`. By `X4`, `h` lies in
exactly one of `R0 = {h=L}`, `R1 = (L,6L/5)`, `R2 = [6L/5,K)`,
`R3 = [K,K4)`, `R4 = [K4,infinity)`. The corresponding `Xi` (`X10, X9,
X8, X7, X6` respectively) supplies a certified branch `q` with `S in H_q`.
By the choice of `C`, `N_q <= n`. By `X1`, the branch is scheduled:
at `B = L` the full-read family always runs; at `B > L`, `U >= B` and
every `B^4t/L`-scale branch is affordable, while the dense branches are
affordable directly at `B`. By `X3`, the selector errs with probability at most `2^-(t) = delta`
(union over `k` branches at `t+s`), and its work is `O(k nL) = O(nL)`.
`X2(a)` converts `ti` back to `t`. The dispatcher and selector costs are in
§2.4. ∎

**Corollary 3.2.** `T` follows from `X1-X10`. `X1-X5` are proved; `X6-X10`
are not. Hence this note reduces `T` to the five branch lemmas and proves no
milestone.

**Remark 3.3 (what the theorem is not).** It is not a proof that `X6-X10`
hold, not a new estimator, not a lower bound, and not a claim that any
subclass already composes into the target. The strongest unconditional
composition remains the dense single-branch selector plus the union of
per-branch guarantees ([selector-composition-506.md](selector-composition-506.md)
Theorem 5.1, audited).

## 4. The lemmas

Each lemma is stated exactly, with its status, its regime and its source.
"Regime" means the range of `(B,L,delta)` (or `(B,L,t)`) on which the
statement is made.

### X1. Dispatch

**Statement.** Let `G >= 1`, `t >= 3`, `U = max{u in [0,n+L+1] : G u^4 t <= nL}`
(`U = 0` if the set is empty). Then:

1. for every `B > L`, if `n >= G B^4 t/L` then `U >= B`;
2. if `B > L` and `n >= G B^4 t/L` then `U >= L`;
3. hence, under the promise `n >= C N*(B,L,delta)` with `C c_B >= G`
   (`c_B` from `X5`), `U < L` implies `B = L` and therefore `h = L`;
4. if `U >= L`, every branch with `N_q(B,L,t) <= G' U^4 t/L` for `G' <= G`
   is affordable at `n`.

**Status: PROVED.** Items 1-3 are
[selector-composition-506.md](selector-composition-506.md) Theorem 3.2 and
Corollary 3.3, re-derived in
[coverage-selector-audit-506.md](coverage-selector-audit-506.md) §6.1. Item 4
is the definition of `U`. The audit's repair must be used: for minimax-scale
branches (`N_q = c N*`) item 1 is *not* derivable from the lower bound
`c_B B^4 t/L` (toy counterexample in the audit: `N*(B) = 2^B`, `B = 10`,
`t = 3`, `n = 1024`, `U = 13`, `N*(U) = 8192 > n`); those branches are
affordable directly at the true ceiling `B`, since `n >= C N*(B) >= c N*(B)`.
  
**Regime.** All `B >= L`, all `t >= 3`. The dispatch touches no reads and
has no error. Its cost is in §2.4.

### X2. Confidence conversion and union sharing

**Statement.**

(a) Let `t = log2(1/delta) >= 3` be real and `ti = ceil(t)`. Then
`2^-ti <= 2^-t = delta` and `ti <= (4/3)t`. Consequently a branch proved at
integer exponent `ti`, with sample scale `c * ti`, has error at most `delta`
and sample at most `(4/3) c t`.

(b) Let `k` branches run at exponent `t+s` with `2^s >= k`. Their union
failure is at most `k 2^-(t+s) <= 2^-t`. With `s = ceil(log2 k)` and
`t >= 3`, `(t+s)/t <= 7/3` for `k <= 16`.

(c) *(stability of the minimax requirement)* For every `s >= 0`,
`N*(B,L,t+s) <= 5^{ceil(s/2)} N*(B,L,t)`, uniformly in `B, L`.

*Proof of (c).* Take five independent runs of an optimal estimator at
`N*(B,L,t)` reads and majority-vote the rotation classes. The majority is
wrong only if at least three runs are wrong, so its error is at most
`binom(5,3) 2^{-3t} = 10 * 2^{-3t} <= 2^{-(t+2)}` for `t >= 3`
(`10 <= 2^{2t-2}`). Hence `N*(B,L,t+2) <= 5 N*(B,L,t)`; iterate
`ceil(s/2)` times. This uses neither structure nor an upper bound on `N*`.

**Status: PROVED here** (elementary; (b) is
[selector-composition-506.md](selector-composition-506.md) Lemma 4.1,
audited). The conversion (a) is needed because the notes use integer `t`
(and some use `t = ceil(log2(1/delta))`, others `delta = 2^-t`) while the
target quantifies over real `delta`. The conversion is one-sided: running at
`ti >= t` is allowed because the error only decreases; the sample factor
`ti/t <= 4/3` is absorbed in `C`, and (c) supplies the needed
`N*(ti) <= 5 N*(t)` comparison.

**Regime.** All `delta in (0,1/8]`, `k <= 16`.

### X3. Certified selector

**Statement.** Let `F` be a finite family of certified branches in the sense
of Definition 3.1, and run each `q in F` at exponent `t+s` with
`2^s >= |F|` on the same reads. If the truth `S` lies in `H_q` for some
`q in F` and `n >= N_q(B,L,t+s)`, then the selector (first verified
certificate in a fixed order, else a fixed default) outputs a rotation of
`S` with probability at least `1-2^-t`, in `O(|F| nL) = O(nL)` work.

**Status: PROVED** from `X2(b)` and Definition 3.1
([selector-composition-506.md](selector-composition-506.md) Theorem 4.2;
audit repair: the branch scale is evaluated at exponent `t+s`, not `t`).
This is a theorem about the interface; it does not supply any certified
branch.

**Regime.** All `B >= L`, `t >= 3`, any finite `F`.

### X4. Regime partition

**Statement.** For every `L >= 2`, the five sets

    R0 = {h : h = L}
    R1 = {h : L < h < 6L/5}
    R2 = {h : 6L/5 <= h < K}
    R3 = {h : K <= h < K4}
    R4 = {h : K4 <= h}

partition `{h : h >= L}`. Boundary conventions: `h = 6L/5` (when an
integer) is in `R2` if `6L/5 < K`, and in `R3` if `6L/5 = K` (this happens
at `L = 5`, where `K = 6`); `h = K` is in `R3`; `h = K4` is in `R4`. Also
`L < 6L/5 <= K < K4`, with `K4 >= 64K` since `K4 = max(64K, ceil((DKL)^(1/4)))`.

**Status: PROVED.** `K >= 6L/5 > L` is
[selector-composition-506.md](selector-composition-506.md) Lemma 3.1
(audited); `K < K4` is immediate from `K4 >= 64K > K`. The partition is immediate from the
ordering. Finite check: `verify_506_composition.py` checks the ordering and
the boundary assignments for `L = 2..400`.

**Regime.** All `L >= 2`. Independent of `B` and `delta`.

### X5. Yardstick `N*`

**Statement.** For `t = log2(1/delta)`:

1. `N*(B,L,delta)` is nondecreasing in `B`;
2. `N*(B,L,delta) >= c_B B^4 t/L` for every `B > L`, with absolute
   `c_B > 0`;
3. `10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)` for every
   `L >= 2`;
4. hence `N*(B,L,delta) >= c_= L(t+ln L)` for every `B >= L`, and for
   `b = ceil(log2 L)`, `L(t+b) <= 3L(t+ln L) <= (3/c_=) N*(B,L,delta)`.

**Status: PROVED** for items 1-4 as stated (item 2:
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7 and
the kernel-checked adjacent lower bound in
[noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md);
item 3: [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §0,
audited PASS in
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md);
item 4: `b <= 2 log2 L <= 3 ln L` because `2^b < 2L <= L^2`, and item 3).
The uniform-in-`L` upper bound `N*(B,L,delta) <= C B^4 t/L` for `B > L` is
**OPEN** ([nstar-scale-506.md](nstar-scale-506.md) §5) and is not needed: a
branch at `c B^4 t/L` is competitive against the *lower* bound.

**Regime.** All `B >= L`, `delta in (0,1/8]`.

### X6. Certified dense branch (`R4`)

**Statement.** There is a certified branch `q` with
`H_q = {S in C_506 : |S| >= K4}`, `N_q(B,L,t) <= c_6 N*(B,L,t)` for
`B > L`, `out_q` in `O(nL)` worst-case word-RAM, complete on `H_q`.

**Status: PROVED ON A SUBCLASS.** Correctness on `H_q` (with a checkable
prefix certificate sound and complete on the dense subclass) is proved:

* [dense-certified-prefix-506.md](dense-certified-prefix-506.md) §1
  (deterministic, `h >= 64K`, `h^4 >= D K^2`, `n >= C N*`, `O(nL+L)`),
  audited at `00e2dad` (coverage map P16);
* [projected-dense-prefix-506.md](projected-dense-prefix-506.md) §1
  (randomized, `h >= 64K`, `h^4 >= D K L`, `n >= C N*`, `O(nL+L)`), audited at
  `9dcdd1f` conditional on the audited `#550`/`#551` results (coverage map
  P17).

Together the randomized `#553` condition gives correctness exactly for
`h >= K4 = max(64K, ceil((DKL)^(1/4)))` (the deterministic `#551` needs the
stronger `h^4 >= D K^2`). The all-input soundness clause of Definition 3.1
is **OPEN**: the prefix
certificate controls error only when the true law is in the certified
prefix, and no argument is recorded that a spurious certificate cannot
verify on a non-dense truth. Completeness on `H_q` and the scale are proved.

**Regime.** `B > L` (automatic on `H_q`), `t >= 3`.

### X7. Certified dense-intermediate branch (`R3`)

**Statement.** There is a certified branch `q` with
`H_q = {S in C_506 : K <= |S| < K4}` and `N_q(B,L,t) <= c_7 N*(B,L,t)`.

**Status: PROVED ON A SUBCLASS** `(D)+(A)-(E)`; general `H_q` and
certification **OPEN**. On the subclass,

* `(D)`: `h^4 >= L D`, `h^2 >= L^2 V^L`;
* at least one of `(A)` `P(S)` empty, `(B)` all cycle lengths divide some
  `p <= floor(L/2)`, `(C)` `|P(S)| <= Q` with `4p+2 <= L`, `(E)` every
  `p^2 >= L V^L` (for `P(S)` the set of lengths of simple directed cycles of
  heavy edges);

the estimator is deterministic, length-blind, `h`-correct at
`n >= C_Q h^4 t/L` with `O_Q(nL+L)` work
([monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) §1, two
independent audits both PASS). Since `B > L`, `h^4 <= B^4` and `X5(2)` gives
`N_q <= (C_Q/c_B) N*`. No selector certificate is supplied. The complement
of `(D)+(A)-(E)` in `R3` is **OPEN**.

**Regime.** `B > L`, `t >= 3`.

### X8. Certified middle-band branch (`R2`)

**Statement.** There is a certified branch `q` with
`H_q = {S in C_506 : 6L/5 <= |S| < K}` and `N_q(B,L,t) <= c_8 N*(B,L,t)`.

**Status: PROVED ON A SUBCLASS** `W_band`, namely `L >= L0 = 400`,
`6L/5 <= h < K` and `WinSep(2/5 - 1/L)` (all length-`L` windows pairwise
at Hamming distance at least `2L/5 - 1`); residual and certification
**OPEN**. On `W_band`,

* `Clust` (two-pass leader clustering, pruning, majority) recovers the exact
  window multiset with error `2^-t/6` in `O(nL)` work;
* length discovery equals integer-spectrum recovery, so it outputs `h` and
  `S` up to rotation;
* `n >= C B^4 t/L` with `C = 192` suffices, hence `N_q <= (192/c_B) N*`;
* the degree-`r <= 3` marker branch of
  [gap-elimination-markers-506.md](gap-elimination-markers-506.md) also
  applies on `6L/5 <= h < 4L/3` (where `3h < 4L`), audited.

Sources: `middle-band3-clustering-chernoff-506.md` at `858e75d` Theorem 6.1
(not on this branch), independently audited in
`middle-band3-audit-506.md` at `fe911b0`: main `(O0)` theorem PASS with
stated repairs (the amplification lemma needs `g = t` or the sharper
per-copy failure; the `q2` tail is `0.09803...` per position, not `0.1`).
The residual class `R = {not WinSep, not (C), not (A)}` is open; the earlier
audit [middle-band-audit-506.md](middle-band-audit-506.md) also found that
the `(C)`/`(A)` branches are established only in the near-full band, not in
`R2`.

**Regime.** `B > L`, `t >= 3`, `L >= 400`.

### X9. Certified near-full branch (`R1`)

**Statement.** There is a certified branch `q` with
`H_q = {S in C_506 : L < |S| < 6L/5}` and `N_q(B,L,t) <= c_9 N*(B,L,t)`.

**Status: PROVED ON SUBCLASSES**; general `R1` and a selector **OPEN**. What
is proved in `R1` (all `h`-correct, `O_Q(nL)`):

* `(A)` with `Q <= 6`, bounded-ambiguity length certificate:
  `O_Q(L(t+b))` at `B=L`, `O_Q(L^3 t)` at `B>L`
  ([bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
  audited);
* separated `D >= 2k+5a_h`:
  [separated-length-certificate-506.md](separated-length-certificate-506.md),
  audited;
* `(C)`: [filtered-spectrum-506.md](filtered-spectrum-506.md), **unaudited**;
* degree-`r <= 3` unique marker in `3h < 4L`:
  [gap-elimination-markers-506.md](gap-elimination-markers-506.md), audited
  (this condition spans all of `R1` and the part `6L/5 <= h < 4L/3` of `R2`);
* candidate lists (no selector) under partial rotation ambiguity:
  [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md),
  audited.

Since `B > L` in `R1`, every `O(L^3 t)` scale is at most `O(B^4 t/L)`, so
`N_q <= c N*` with `X5(2)`. No branch covers all of `R1`; the uncovered
truths are described in [coverage-map-506.md](coverage-map-506.md) §4.2(c).

**Regime.** `B > L`, `t >= 3`.

### X10. Certified full-read branch (`R0`)

**Statement.** There is a certified branch `q` with
`H_q = {S in C_506 : |S| = L}` and `N_q(B,L,t) <= c_10 N*(B,L,t)`.

**Status: PROVED ON SUBCLASSES**; the core and certification are **OPEN**.
What is proved at `h = L` (all length-blind, `O_Q(nL)` unless noted):

* bounded rotation ambiguity of order `Q`:
  [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md)
  (`(C_Q+1)L(t+b)`), audited (P5);
* separated `D^2 >= 64Lb`: [separated-alignment-506.md](separated-alignment-506.md)
  (`32L(t+b)`), audited (P7);
* band separation `D >= 2k+5a_h` and bounded ambiguity `Q <= 6`:
  [separated-length-certificate-506.md](separated-length-certificate-506.md),
  [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
  audited (P9/P10);
* `(C)`: [filtered-spectrum-506.md](filtered-spectrum-506.md), **unaudited**
  (P12);
* the two-defect family `S_d = A^{L-2}C^2` at `n = 64L(t+b)` but in
  `O(nL log L)` work ([sparse-dense-audit-506.md](sparse-dense-audit-506.md)
  §2, audited; P2) -- statistically competitive, runtime misses `O(nL)`;
* exact labelled pair counts at the sharp scale `O(L(t+ln L))` in
  `O(nL log L)` work at `h = L`
  ([full-read-degeneracy-sharp-rate-506.md](full-read-degeneracy-sharp-rate-506.md)
  §4.1, audited at `h=L`; the `h>L` clause and the deterministic length test
  were rejected by [full-read-degeneracy-audit-506.md](full-read-degeneracy-audit-506.md)
  §5-6);
* pair-class decoding conditional on a polynomial pair lister and a bounded
  separation order, at `O(nL log L)` work
  ([pair-class-decoder-506.md](pair-class-decoder-506.md) Theorem 6.1,
  audited with the corrected Bernstein coefficients `101.591 L`/`197.608 L`;
  no polynomial lister is known);
* pinning of block words `A^a C^{h-a}` at `n >= 16 B^4 t/L` with `O(nL)`
  work ([pinning-autocorrelation-506.md](pinning-autocorrelation-506.md)
  Theorem 3.3, audited; for the block words that are benchmark truths);
  the letter route pins only truths with bounded
  autocorrelation `Lambda(S) = O(1)`, and the Cramer-Rao floor for arbitrary
  letter-only estimators was **rejected** by the audit.

No `O(nL)` decoder is known for all primitive length-`L` words. The target at
`B=L` is sharp: `N*(L,L) = Theta(L(t+ln L))` by `X5(3)`, so the missing piece
is an `O(nL)` algorithm at that scale, not a better sample scale. All-input
certificate soundness is **OPEN**.

**Regime.** `B >= L`, `t >= 3`.

## 5. Regime coverage, boundaries and the dispatch's own budget

### 5.1 No gap

`X4` partitions every possible `h >= L` into `R0-R4`. For each `Ri`, the
corresponding `Xi` states the certified branch covering `Ri`; `X1-X3` then
make the branches affordable and selectable. Hence, conditionally on
`X6-X10`, every `(B,L,delta)` and every truth with `h <= B` is covered. The
partition is independent of `B` and `delta`; `B` enters only through
`h <= B` and the monotonicity of `N*`.

### 5.2 Boundaries

* `h = L`: in `R0`. `R1` is strict (`h > L`). The near-full predicate
  `5h < 6L` also holds at `h = L`; the split `R0`/`R1` is a convention, and
  `X10` handles `h = L` in all cases `B >= L`.
* `5h = 6L` (`h = 6L/5`): `R2` starts here (`5h >= 6L`) when
  `6L/5 < K`; `R1` is `5h < 6L`. At `L = 5`, `K = 6 = 6L/5`, so this point is
  in `R3` and `R2` is empty. The two notes' predicates are exact complements
  at this boundary.
* `h = K`: `R3` starts here; `R2` is `h < K`. `K = ceil(L sqrt(V^L))` is
  computed exactly by integer comparison; the dense notes use `h >= K`.
* `h = K4`: `R4` starts here; `R3` is `h < K4`. Here
  `K4 = max(64K, ceil((DKL)^(1/4)))`: the dense-prefix branches need both
  `h >= 64K` and a fourth-power condition (`h^4 >= D K L` for `#553`,
  stronger `h^4 >= D K^2` for the deterministic `#551`), so `64K` alone
  would overclaim `R4`.
* `B = L`: only `h = L` is possible; `X10` applies. `B > L`: all five
  regimes are possible, and `U >= B` by `X1`.
* `delta = 1/8`: `t = 3`, the smallest exponent used by every note.

The verifier checks all boundary assignments for `L = 2..400`.

### 5.3 The dispatch's error and cost

The dispatch is deterministic: `K` is an exact integer and `U` is an exact
maximum over an integer interval. It has **no statistical error**. Its two
caveats are exact statements:

1. `U` is a ceiling, not the length: `U >= h`, but `U` can be much larger
   than `h`. Hence `U < L` is informative (it forces `B = L` under the
   promise), while `U >= L` does not identify the regime. The branch
   decisions in §2.2 are therefore "run everything affordable", not "run the
   branch matching `h`".
2. The certificate `U < L => B = L` is sound only under the competitive
   promise `n >= C N*`. Outside it, `U < L` is only a budget fact. This is
   the standard meaning of the competitive regime, not an extra requirement
   on the algorithm.

Cost: §2.4, `O(L^2 + log n) = O(nL)` under the guard `n >= L`.

### 5.4 Cross-regime certificate hazard (why all-input soundness is needed)

Suppose a branch is sound only on its own subclass `H_q` (the situation of
every branch in §2.3). Run it on a truth outside `H_q`. It may return a
verified certificate for a wrong genome. If another branch also certifies the
truth, the selector may pick the wrong certificate first. The dispatch does
not decide the regime (`U` is only a ceiling), so the hazard is real. Definition
3.1's all-input soundness is exactly the condition that removes it; no
branch in the repository is proved to satisfy it. This is part of `X6-X10`,
not a defect of the dispatch.

### 5.5 Union and confidence budget

With `k <= 16` branches at `t+s`, `s = ceil(log2 k)`, the total error is at
most `k 2^-(t+s) <= 2^-t = delta` (`X2(b)`), and the sample overhead is at
most `(t+s)/t <= 7/3`; the integer conversion adds at most `4/3`
(`X2(a)`) and a factor at most `25` in `N*` (`X2(c)`). The total constant is
an absolute product of these, absorbed in `C`.

## 6. Open lemmas ranked

### 6.1 Ranking criterion

"Blocked" is measured by the width of the `h`-interval at fixed `L` for
which no certified `O(nL)` branch covers the truth, using the partition of
`X4` and the statuses of `X6-X10`. This is a stated proxy: it counts lengths,
not truths or hardness, and it says nothing about `N*`. A second column
records the gap that remains even without the certification requirement
(i.e. if a selector could magically know the regime).

For `L = 30` (`K = 67`, `K4 = 219407`) and `L = 100` (`K = 1423`,
`K4 = 21867594310230391`):

| Regime | integer `h` (L=30) | integer `h` (L=100) | certified now | correct-but-uncertified | open even without certification |
|---|---:|---:|---|---|---|
| `R0` `h=L` | 1 | 1 | none | subclasses of `X10` | all primitive `L`-words outside them |
| `R1` `L<h<6L/5` | 5 | 19 | none | subclasses of `X9` | general near-full |
| `R2` `6L/5<=h<K` | 31 | 1303 | none | `W_band` | residual `R` (and `(C)`/`(A)` in band) |
| `R3` `K<=h<K4` | 219340 | 21867594310228968 | none | `(D)+(A)-(E)` | complement of `(D)+(A)-(E)` |
| `R4` `h>=K4` | infinite | infinite | `DENSEPREFIX` (on subclass) | -- | all-input soundness |

(The script computes these counts exactly.)

### 6.2 Ranking

1. **`X7` (dense-intermediate, `R3`).** Blocks the widest interval,
   `K4-K ~ (DKL)^(1/4)` lengths at each `L`, and has no certified branch at all; even
   without certification only `(D)+(A)-(E)` is correct. This is the largest
   uncovered part of the benchmark by the width proxy.
2. **`X8` (middle band, `R2`).** Blocks `~K` lengths. Correctness is proved
   on `W_band` only; the residual `R` is open and the `(C)`/`(A)` branches are
   not established here. No certificate.
3. **`X9` (near-full, `R1`).** Blocks `~L/5` lengths; several audited
   subclasses exist, but no branch covers the band and no selector exists.
4. **`X10` (`h=L`).** Blocks one length, but it is the sharp boundary:
   `N*(L,L) = Theta(L(t+ln L))` is now a theorem, and no `O(nL)` decoder is
   known for all primitive `L`-words. Under a "boundary criticality" ranking
   instead of width, this is first.
5. **`X6` (dense, `R4`).** Blocks nothing covered today (it is the only
   certificate-bearing branch, and it is correct on its subclass), but its
   all-input soundness is the hazard that would matter as soon as another
   branch is certified. It is last by blocked width but first by "already
   largely proved".

### 6.3 What does not block `T`

* A uniform-in-`L` upper bound `N*(B,L) <= C B^4 t/L` for `B > L` (open,
  `X5`): a branch at `c B^4 t/L` is competitive against the lower bound.
* The `N*` sharp constant, the exact `k*`-separation, and the pair/pinning
  routes: they refine the yardstick or subroutes, they are not branches of
  the target.
* The Lean `B=L` lower bound: milestone 3, not milestone 2 (the analytical
  `B=L` sharp theorem is already audited).

## 7. Supporting results and failed routes (read but not used as branches)

* **`N*` notes.** `N*(L,L) = Theta(L(t+ln L))` is now proved both ways
  (`X5(3)`); at `B>L` only `c B^4 t/L` is proved below, and the upper bound
  is `O(B^4 t V^L)` by dense-split, so the uniform-in-`L` value is open. The
  same-length `c/h` conjecture is **refuted** (`KL <= c/h` for
  `h >= max(112L, 8L alpha/c)`, Theorem A of nstar2, audited); the
  transposition pair is `Theta_L(1/h^2)`; the `k*`-marginal bound is proved
  only for `k* = 2`; the frequency pre-filter's `O(B^4 t/L)` rate **fails**
  (honest letter-frequency cost `O(B^4 t)`), while its integer survivor
  lemma is correct.
* **Count-one witness.** If a count-one pattern of degree `r <= R` and span
  `(1-eta)L` exists, a length certificate at `C G^4 t/L` reads and `O(nL)`
  work is proved ([count-one-witness-profiles-506.md](count-one-witness-profiles-506.md)
  Theorem 1, audited; it certifies the length only). The de Bruijn truth of
  order `L-1` has no bounded-degree count-one pattern with `m = Omega(L)`
  (Theorem 2, audited), so this route cannot be made uniform from the
  promises. It is not a genome decoder.
* **Pair classes and pinning.** Exact pair counts at the sharp rate cost
  `O(nL log L)`; pair data do not determine a word (`L = 6` collision); the
  pair-class size bound holds only on the integral-phase subfamily; the
  pinning route is uniform only for bounded autocorrelation or block words.
  None gives an `O(nL)` decoder for the `B=L` core.
* **Middle-band notes I/II.** The m-sequence count-one obstruction is a
  restricted-route statement, not a lower bound; the three-stage plan's
  clustering, composition, `(CR)` and general `(MIX)` claims fail as stated
  and are replaced by the audit's `(O0)-(O4)`. Only the `WinSep` branch
  survives as a positive (`X8`).
* **Lean.** `Noisy5ChannelAlgebra` and `Noisy5AdjacentLower` are
  kernel-checked (41 theorems, only `propext`, `Classical.choice`,
  `Quot.sound`): the 5% channel algebra, and `N* >= B^4 log(1/delta)/(684 v5 L)`
  for `B > L` for finite-support `Feasible5` comparators, with
  `Nstar5_lower` conditional on an existence proof. The `B = L` lower bound
  is **not formalized**; the review records it as open in Lean even though
  the analytical sharp theorem now exists. No 5% upper bound or runtime is
  formalized.

## 8. Finite verifier

`python3 docs/research/verify_506_composition.py` checks, with exact
integer/rational arithmetic:

1. `K = ceil(L sqrt(V^L))` and `K4 = max(64K, ceil((DKL)^(1/4)))` by exact
   integer comparison, `K > L`, `5K >= 6L` and `K < K4` for `L = 2..400`;
2. the regime ordering and partition, including every boundary
   `h in {L-1,L,L+1}`, around `ceil(6L/5)`, `K`, `K4` for the same range;
3. the dispatch: `G B^4 t <= nL` implies `U >= B` for a grid of
   `(L,t,G,B)`; `U < L` implies no `B > L` at that budget; and the audit's
   toy counterexample showing that `(N1)` is not derivable from the lower
   bound;
4. the confidence conversion `ceil(t) <= 4t/3` for `t >= 3` and
   `2^-ceil(t) <= 2^-t`, and the union bound `k 2^-(t+ceil(log2 k)) <= 2^-t`
   for `k <= 16`, `t = 3..64`, with overhead `(t+s)/t <= 7/3`;
5. the scale comparisons `B^4 t/L >= L^3 t` for `B > L`,
   `h^4 <= B^4`, and `b <= 3 ln L` reduced to the exact integer
   `2^b < L^2`;
6. the dense/de Bruijn arithmetic: for `L = 6..200`, `h = 4^(L-1)`
   satisfies `h >= 64K`, `h^4 >= 4^L K^2` and `h^4 >= 4^L K L`;
7. the width counts of the ranking table for `L = 30` and `L = 100`;
8. `(D)` implies `h >= K` (integer ceiling).

It does not check the analytical proofs of any note, the unbounded minimax
statements, or the open lemmas.

## 9. Ledger

**Question.** Can the 5% results be written as one end-to-end length-blind
algorithm with a single dispatch, and exactly which lemmas are open?

**Result.** Yes in conditional form: `Theorem 3.1` reduces the target `T` to
`X1-X10`. `X1` (dispatch), `X2` (confidence conversion and union bound),
`X3` (certified selector), `X4` (regime partition) and `X5` (the `N*`
yardstick, including the now-proved sharp `B=L` scale) are proved. `X6-X10`
are the five regime branches: dense `h>=K4` (correct on the subclass,
certification open), dense-intermediate `K<=h<K4` (proved only under
`(D)+(A)-(E)`), middle band `6L/5<=h<K` (proved only on `W_band`), near-full
`L<h<6L/5` (proved on subclasses), and full-read `h=L` (proved on
subclasses, no `O(nL)` decoder for all primitive words). No branch is
certified in the all-input sense needed by the selector. The regimes
partition every `h>=L` with no gap; the dispatch has no statistical error,
costs `O(nL)`, and its `U<L` certificate is sound only under the competitive
promise.

**Epistemic class.** Composition of analytical results. The dispatch,
union bound, selector interface and partition are proofs (re-derived,
building on audited notes). The branch statements are analytical results,
audited or unaudited as marked; `X6-X10` are not proved. The `B=L` sharp
`N*` is an audited analytical theorem, not Lean. The only kernel-checked
5% items are the channel algebra and the `B>L` adjacent lower bound. Finite
checks are exact computations, not proofs.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented reads; `t >= 3`; each branch's own
design constants and structural hypotheses; the audited lower bounds of
`X5`.

**Evidence.** The notes and audits listed in §0.2 at their stated commits;
`verify_506_composition.py`.

**Failed approaches.** The deterministic `h=L` versus `h>L` test (not
observable; audit of the full-read note). Deriving the dense branches'
affordability from the lower bound `c_B B^4t/L` (audit toy counterexample).
Composing `h`-correct branches without a certificate
([selector-composition-506.md](selector-composition-506.md) Theorem 4.3).
The same-length `c/h` separation conjecture (refuted). The frequency
pre-filter at `O(B^4t/L)` (rate fails). The pair-only decoder (`L=6`
collision). The count-one witness route as a uniform route (de Bruijn
obstruction).

**Recommended next packet.** Attack `X8`/`X10` first: a certified `B=L`
branch for the high-ambiguity core at `O(L(t+b))` would settle the sharp
boundary, and the `WinSep` middle-band branch is the only regime with a
proved `O(nL)` positive that lacks a selector certificate. In parallel,
`X7` needs either a certificate for the `#550` chain or an argument covering
`[K,K4)` outside `(D)+(A)-(E)`. The cross-regime hazard (§5.4) is a
distinct, possibly cheaper target: prove all-input soundness for one branch.

**Branch and commit.** `research/506-s49-compose-20261211`; the note and
verifier are committed on this branch (commit in its history).
