# Promise composition of the 5% algorithm: `X1'`-`X10'` => `T` after the certified-branch obstruction (#506)

Status: **research composition note, independently audited** in
`composition2-audit-506.md`: the implication holds with stated repairs (the
scheduled BOUNDEDDEFECT and SPARSELAG branches need obligations or removal;
VERIFY must be defined and run at exponent `u`; guard-inactivity and
output-length lines are missing). Promise-soundness suffices only once every
branch obligation is proved on its full home class; **with the present
subclass branches a truth outside every proved class can be mis-decoded
silently.** Two status rows are out of date: same-length separation is proved
for all `k*` in `nstar6-same-length-support-506.md`, and the cross-length
bound is superseded by `nstar7-cross-length-kstar3-506.md` Theorem 1 (with
its audit repairs); cross-length (US) stays open. Session 49, 2026-12-11, branch
`research/506-s49-compose2-20261211`. It restates the reduction
`X1-X10 => T` of [composition-506.md](composition-506.md) with the promise
interface **Definition P** of
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
§4.1, because that audit (Theorem 3.3, §3) proves the literal certified
branch of Definition 3.1 unsatisfiable in every composition regime. It
carries every repair recorded in
[composition-audit-506.md](composition-audit-506.md) and the later audits.
It proves the composition theorem and the selector under Definition P in
full, states each obligation `Xi'` precisely, and records for each one what
is proved on which subclass, what is open, and what is refuted under the old
interface. It supplies **no new estimator**, **no lower bound**, **no Lean
formalization** and **no milestone completion**. Milestone 2 remains open.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`
symmetric substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite check:
[`verify_506_composition2.py`](verify_506_composition2.py) (standard library
only; exact integer and `Fraction` arithmetic, with rigorous rational
brackets for the two logarithms it needs). It checks the finite and exact
claims listed in §8; it does not check any analytical proof.

## 0. Scope, sources and conventions

### 0.1 What this note is

The reduction is the same one as in the composition note: one length-blind
estimator `A` consisting of a dispatch, a fixed family of branch calls and a
selector; a theorem "if the obligations hold then `A` meets the target `T`";
and an obligation list in which the branch statements are the open work.
The change is the interface. Definition 3.1 required *all-input soundness*:
a branch run on any truth of any length must not verify a wrong answer. The
middle-band certified note and its audit show this cannot coexist with
completeness on a simple truth, for any work budget. Definition P replaces
it by *promise soundness*: the soundness clause is required only at sample
sizes above the competitive promise `n >= C_0 N*(B,L,delta)`, which is
exactly the regime in which the target is stated. Under that interface the
selector proof survives, with a `k+1` union bound and the same constant
repairs.

### 0.2 Sources read

Read on this branch (`origin/optimal-noisy` at `af312f8` unless marked):

* the controlling plan and scope lock
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
* [composition-506.md](composition-506.md) and its audit
  [composition-audit-506.md](composition-audit-506.md);
* [middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
  and its audit [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
  (Definition 3.1 obstruction, Definition P, selector `X3'`, Lemmas 5.2-5.3,
  Proposition 5.4);
* the `N*` line: [nstar-scale-506.md](nstar-scale-506.md),
  [nstar2-separation-506.md](nstar2-separation-506.md),
  [nstar3-uniform-separation-506.md](nstar3-uniform-separation-506.md),
  [nstar4-uniform-separation-506.md](nstar4-uniform-separation-506.md)
  with [nstar4-audit-506.md](nstar4-audit-506.md),
  [nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
  with [nstar5-audit-506.md](nstar5-audit-506.md);
* the `B = L` line:
  [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) and
  [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md),
  [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  and
  [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md),
  [alignability-split-full-read-506.md](alignability-split-full-read-506.md)
  and [alignability-split-audit-506.md](alignability-split-audit-506.md),
  [pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md),
  [pair-class-decoder-506.md](pair-class-decoder-506.md),
  [pinning-autocorrelation-506.md](pinning-autocorrelation-506.md),
  [full-read-degeneracy-sharp-rate-506.md](full-read-degeneracy-sharp-rate-506.md)
  and its audit;
* the middle band:
  [middle-band-506.md](middle-band-506.md),
  [three-stage-middle-band-506.md](three-stage-middle-band-506.md),
  [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
  with [middle-band3-audit-506.md](middle-band3-audit-506.md),
  [middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
  [middle-band4-audit-506.md](middle-band4-audit-506.md);
* the dense line:
  [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md),
  [dense-certified-prefix-506.md](dense-certified-prefix-506.md),
  [projected-dense-prefix-506.md](projected-dense-prefix-506.md),
  [dense-split-certificate-506.md](dense-split-certificate-506.md);
* the near-full and full-read subclasses:
  [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
  [separated-length-certificate-506.md](separated-length-certificate-506.md),
  [filtered-spectrum-506.md](filtered-spectrum-506.md),
  [gap-elimination-markers-506.md](gap-elimination-markers-506.md),
  [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md),
  [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md),
  [separated-alignment-506.md](separated-alignment-506.md),
  [sparse-dense-audit-506.md](sparse-dense-audit-506.md);
* the coverage registry [coverage-map-506.md](coverage-map-506.md) and the
  selector [selector-composition-506.md](selector-composition-506.md) with
  [coverage-selector-audit-506.md](coverage-selector-audit-506.md);
* the `B > L` lower bound
  [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7 and the kernel-checked companion
  [noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md)
  with [noisy5-lean-review-506.md](noisy5-lean-review-506.md).

Where a note and its audit disagree, the audit's corrected statement is used.

### 0.3 Notation

    t        = log2(1/delta)          (real; 0 < delta <= 1/8, so t >= 3)
    ti       = ceil(max(3,t)) = ceil(t)
    b        = ceil(log2 L)
    V        = 3307/3136             (second moment of M(a,Y) under a match)
    u5       = 59/3136              (second moment of M(a,Y) under a mismatch)
    alpha    = 59/56                (max |M(a,Y)|)
    D        = 4^L
    K        = ceil(L sqrt(V^L))     (dense threshold)
    K4       = max(64K, ceil((D K L)^(1/4)))  (dense-prefix threshold)
    U        = max{u in [0,n+L+1] : G u^4 ti <= nL}   (dispatch ceiling; U=0 if none)
    G        = an absolute constant at least every (N1)-branch constant
    G_=      = an absolute constant at least every B=L branch constant
    k        = number of scheduled branch calls (design cap k <= 16)
    s        = ceil(log2(k+1))       (so 2^s >= k+1; s <= 5 for k <= 16)
    u        = ti + s               (integer exponent used by every branch)

`U` is the dispatch ceiling; `u5` is the channel constant that some notes
also call `U`. They are kept distinct. `[S]` is the rotation class of `S`.
`N*(B,L,delta)` is the minimax requirement of §1.2.

### 0.4 Evidence labels

* **PROVED**: a complete argument exists in this note or in an
  independently audited note, at the stated scope.
* **PROVED ON A SUBCLASS**: a complete argument exists only for a named
  subclass; the complement is not claimed.
* **CONDITIONAL**: a theorem whose hypotheses are interfaces not supplied by
  any branch.
* **OPEN**: no proof at the stated scope.
* **REFUTED**: a named statement is false, with the refutation cited.
* **FINITE CHECK**: an exact bounded computation; evidence only.
* **SOURCE FACT**: a definition or a statement of the goal, not a research
  claim.
* **CONJECTURE**: explicitly unproved, kept separate from the above.

## 1. The target and the yardstick

### 1.1 Benchmark (source fact)

Fix `L >= 2`. The truth class `C_506 = C_506(L)` consists of primitive
circular DNA words `S` over `{A,C,G,T}` of unknown length `h = |S| >= L`
whose own-length `L`-spectrum fibre is a singleton (the multiset of the `h`
length-`L` windows determines `S` up to rotation). Branching is allowed: the
`L`-spectrum graph need not be a single cycle. A truth has no supplied
length `h` and no supplied ceiling `B`.

Reads are `n` iid oriented uniform-start length-`L` windows of `S`, each
coordinate independently substituted with probability `1/20`:
`q_S(y) = (1/h) sum_{r in Z_h} prod_i K(S_{i+r}, y_i)` with `K(a,a) = 19/20`
and `K(a,b) = 1/60` for `a != b`. The estimator receives `n`, `L`, `delta`
and the reads.

### 1.2 The minimax requirement `N*` (comparator knows `B`, not `h`)

For `L >= 2`, `B >= L` and `0 < delta <= 1/8`, define

    N*(B,L,delta) = inf { n >= 0 : there is a (possibly randomized,
                     computationally unrestricted) estimator A' that may
                     depend on B, L, delta, and for which
                     sup_{S in C_506, |S| <= B}
                       Pr[ A'(Y_1..Y_n) is not a rotation of S ] <= delta }.

This is the goal's definition: the comparator may know `B` but not `h`.
It corrects the parenthetical of [composition-506.md](composition-506.md)
§1.2 ("the comparator may know `B, h`"), as [composition-audit-506.md](composition-audit-506.md)
§1.2 requires. The correction is not cosmetic: the adjacent-length lower
bound of `X5` compares two truths of different lengths, which an `h`-knowing
comparator separates without reads.

### 1.3 The target `T`

**Target `T`.** There exist an absolute constant `C` and one randomized
length-blind estimator `A` such that, for every `L >= 2`, every `B >= L`,
every `0 < delta <= 1/8`, every `S in C_506` with `|S| <= B`, and every
`n >= C N*(B,L,delta)`,

    Pr[ A(Y_1,...,Y_n) is not a rotation of S ] <= delta,

and `A` uses at most `O(nL)` word-RAM operations in the worst case on every
input (`n >= 1`; `O(nL + L)` at `n = 0`), with words of
`Theta(log(nL+2))` bits, including preprocessing, guards, confidence
decoding and writing the output.

Equivalently `N_A(A,B,L,delta) <= C N*(B,L,delta)` uniformly, where
`N_A` is the least `n` at which the length-blind `A` with its runtime budget
achieves supremum error `<= delta`.

## 2. The estimator and its schedule

### 2.1 Shape

One pass of dispatch arithmetic (using only `n, L, delta`), a fixed number
of branch calls, then a selector. Every branch returns `ABSTAIN` or a pair
`(g,C)` with `g` a circular word and `C` a certificate; the selector
accepts the first verified certificate in a fixed order and otherwise
returns a fixed default `A^L`.

### 2.2 Schedule (independent gates)

The gates below are **independent**: every branch whose gate holds is run.
This differs from the pseudocode of the composition note, where
`DENSEPREFIX` and `MONOTONELAP` were in an `elif` chain. The difference
matters: `U` is only a ceiling, so a truth with `K <= h < K4` can have
`U >= K4`, and an `elif` would then skip the only branch covering `R3`.
Running both costs at most one more `O(nL)` call and changes no constant
class.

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
  U  := max{u in [0,n+L+1] : G u^4 ti <= nL}        # U = 0 if the set is empty
  # ---- 2. branch schedule: every gate that holds is run ----
  F := []
  if n >= G_= L (ti+b):
      F += FULLREAD(...)                           # h=L family, X10'
  if U >= L:
      F += BOUNDEDDEFECT(...)                      # sparse classes, any h
      F += SPARSELAG(...)                          # sparse classes, any h
      if U >= K4: F += DENSEPREFIX(...)             # X6'
      if U >= K:  F += MONOTONELAP(...)             # X7'
      F += NEARFULL(...)                           # X9'
      F += MIDDLEBAND(...)                         # X8'
  # ---- 3. selector (O(|F| nL) = O(nL)) ----
  for q in F in a fixed order:
      out := q(reads)                              # O(nL)
      if out = (g, C) and VERIFY(C, reads, L, ti):  # O(nL)
          return g
  return A^L                                       # O(L)
```

`K` and `U` are exact integers. The dispatch has no statistical error.

### 2.3 The branch cap `k <= 16` (design invariant, not derived)

The schedule has seven top-level entries (`FULLREAD`, `BOUNDEDDEFECT`,
`SPARSELAG`, `DENSEPREFIX`, `MONOTONELAP`, `NEARFULL`, `MIDDLEBAND`), and
`FULLREAD` and `NEARFULL` are families whose sub-branches are not enumerated
in the source notes. The cap `k <= 16` is therefore an asserted design
invariant of the implementation, as [composition-audit-506.md](composition-audit-506.md)
§3.2 item 3 says, not a consequence of §2.2. Nothing in the proof depends on
the value 16: for any fixed `k`, `s = ceil(log2(k+1))` is fixed and the union
bound and the stability factor are absolute. Only the displayed numbers
(`s <= 5`, `5^3 = 125`) depend on the cap.

### 2.4 Work accounting (worst case, word-RAM)

* Guards and `t`, `b`, `ti`: `O(t + log L)`, saturated against `n`;
  `O(nL)` for `n >= 1`.
* `K`: binary search with `O(L)`-bit integers, `O(L^2)` word operations,
  which is `O(nL)` under `n >= L`.
* `U`: `O(log(n+L))` iterations of saturated `O(1)`-word arithmetic.
* Branches and certificate verification: a fixed number (at most `k`) of
  `O(nL)` calls.
* Output: a word of length at most `U <= n+L+1`, written in `O(n+L)`.

Total `O(nL)` on every input with `n >= 1`, and `O(L)` at `n = 0`.

## 3. The promise interface

### 3.1 Why Definition 3.1 is unusable (source: audited)

**Theorem 3.3'** ([middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
§2.4 and §8, after the repairs R0, R1, Lemma 3.2'; the original is
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
Theorem 3.3). Let `L >= 2`, let `g in C_506` have a simple spectrum,
`t >= 3` an integer, and let `q` be any branch (any work budget, any
randomness) that is complete on `g` at exponent `t` (for some `B_0 >= |g|`
and `n >= N_q(B_0,L,t)`). Then `q` violates all-input soundness on some
truth `S_k in C_506` with `|S_k| -> infinity`.

The proof builds a family `S_k` of primitive singleton-fibre truths with
read laws converging to `q_g` at rate `O(1/|S_k|)`; no work budget is used.
[Mid-band-certified-audit §3](middle-band-certified-audit-506.md) applies it
to the composition's interval home classes: `R2` unconditionally (audited
`W_band`), `R0` and `R4` by explicit simple truths (`A^{L-1}C`, a binary de
Bruijn cycle), and `R1`/`R3` modulo the random-word existence repair. Hence
**Definition 3.1 is unsatisfiable in every regime** in which a branch is
complete on a qualifying simple truth.

### 3.2 Definition P (promise-certified branch)

Notation: `u >= 3` is an integer exponent, `N*(B,L,2^-u)` is §1.2, and all
probabilities are over the reads `Y ~ q_S^{tensor n}` and the branch's coins
(the reading R0 of the audit; "every read string" is deleted).

**Definition P.** A branch `q = (H_q, N_q, out_q)`, with
`out_q` in worst-case `O(nL)` word-RAM work, is *promise-certified* with
constants `C_0 >= 1` and `c_q` if:

* **(P-complete)** for every `S in H_q`, every `B >= |S|`, every integer
  `u >= 3`, and every `n >= N_q(B,L,u)` with
  `N_q(B,L,u) <= c_q N*(B,L,2^-u)`,
  `out_q` returns a verified certificate for a rotation of `S` with
  probability at least `1 - 2^-u`;
* **(P-sound)** for every `L >= 2`, every `B >= L`, every `S in C_506` with
  `|S| <= B`, every integer `u >= 3`, and every
  `n >= C_0 N*(B,L,2^-u)`,
  `Pr[ out_q returns a verified (g,C) with g not a rotation of S ] <= 2^-u`.

`H_q` is the *promise class* (home class). (P-sound) quantifies over all
truths `<= B`, including truths outside `H_q`; it is strongest at `B = |S|`
because `N*` is nondecreasing in `B`. (P-complete) is the strengthened form
of the audit: it asks for a verified *correct* output, not merely a verified
certificate.

### 3.3 The selector `X3'`

**Proposition X3'** ([middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
§4.2). Let `F` be a finite family of promise-certified branches,
`k = |F|`, run each at exponent `u = t+s` with `t >= 3` and `2^s >= k+1`.
Suppose the truth `S` lies in `H_{q*}` for some `q* in F`, `|S| <= B`,
`n >= N_{q*}(B,L,u)` and `n >= C_0 N*(B,L,2^-u)` for every `q in F`
(`C_0 = max_q C_{0,q}`). Then the first-verified-certificate selector
outputs a rotation of `S` with probability at least `1-2^-t`, in
`O(knL) = O(nL)` work.

*Proof.* The selector errs only if (i) some branch returns a verified wrong
word, or (ii) the designated `q*` fails to return a verified rotation. By
(P-sound) at the true `(S,B,n,u)`, each branch's event (i) has probability
at most `2^-u`; the union is `k 2^-u`. By (P-complete), (ii) has probability
at most `2^-u`. Total `(k+1)2^-u <= 2^-t` because `2^s >= k+1` and
`u >= t+s`. The selector's work is one call and one verification per
branch. ∎

## 4. The obligations `X1'`-`X10'`

Each branch obligation has the same four parts: promise class `H_q`; read
count `N_q(B,L,u) <= c_q N*(B,L,2^-u)`; error bounds (P-complete and
P-sound); work `O(nL)` worst-case word-RAM. `X1'`-`X5'` are lemmas about the
dispatch and the yardstick.

### X1'. Dispatch at the integer exponent

**Statement.** Let `G >= 1`, `t >= 3`, `ti = ceil(max(3,t))` and
`U = max{u in [0,n+L+1] : G u^4 ti <= nL}` (`U = 0` if the set is empty).
Then:

1. for every `B >= L`, if `n >= G B^4 ti / L` then `U >= B`;
2. if `B > L` and `n >= G B^4 ti/L` then `U >= L`;
3. under the promise `n >= C N*(B,L,delta)` with `C c_B >= (4/3) G`
   (`c_B` from `X5(2)`), if `B > L` then `U >= B`; hence `U < L` implies
   `B = L` and `h = L`;
4. if `U >= L`, every branch with `N_q(B,L,u) <= G' U^4 ti/L` for
   `G' <= G` is affordable at `n`.

**Status: PROVED** (arithmetic). Items 1-3 are
[selector-composition-506.md](selector-composition-506.md) Theorem 3.2 and
Corollary 3.3 re-derived in [coverage-selector-audit-506.md](coverage-selector-audit-506.md)
§6.1, with the integer-exponent repair of
[composition-audit-506.md](composition-audit-506.md) §2.1.

*Proof.* (1) `nL >= G B^4 ti`, so `B` belongs to the set defining `U`; and
`B <= n+L+1` since `n >= G B^4 ti/L >= B^4/L >= B` for `B >= L >= 2` and
`G >= 1`, `ti >= 3`. Hence `U >= B`.

(2) is (1) with `B > L`.

(3) By `X5(2)`, `n >= C N* >= C c_B B^4 t/L >= (4/3) G B^4 t/L >= G B^4 ti/L`
because `ti <= (4/3)t` (`X2'(a)`). Then `U >= B` by (1). If `U < L` and
`B > L`, this is a contradiction, so `B = L`, and `h <= B = L` with
`h >= L` gives `h = L`.

(4) `G' U^4 ti <= G U^4 ti <= nL` by definition of `U`, so
`N_q <= G' U^4 ti/L <= n`. ∎

**The `4/3` factor is real.** The counterexample of
[composition-audit-506.md](composition-audit-506.md) §2.1: `L = 2`, `B = 3`,
`G = 1`, `t = 31/10`, `ti = 4`, `n = 126`. Then
`n = 126 >= G B^4 t/L = 125.55`, but `G B^4 ti = 324 > nL = 252`, so
`U_ti = 2 < B = 3` while `U_t = 3`. The repair is the constant condition
`C c_B >= (4/3)G` of item 3, or computing `U` with `floor(t)` saturated at
3 instead of `ti`.

**Regime.** All `B >= L`, all `t >= 3`. No reads are touched; no error.

### X2'. Confidence conversion, union bound and `N*` stability

**Statement.**

(a) For `t >= 3`, `ti = ceil(t)`: `2^-ti <= 2^-t` and `ti <= t+1 <= (4/3)t`.

(b) With `k` branches and one designated branch, all at exponent
`u = ti+s` with `2^s >= k+1`: `(k+1) 2^-u <= 2^-t`. For `k <= 16`,
`s <= 5`, `u <= t+6`, `u/t <= 3`, and
`5^{ceil((u-t)/2)} <= 5^3 = 125`.

(c) For every `s' >= 0`, `N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)`,
uniformly in `B,L`.

**Status: PROVED** (elementary; (b) is
[selector-composition-506.md](selector-composition-506.md) Lemma 4.1, audited;
(c) is [composition-506.md](composition-506.md) `X2(c)`, re-derived in
[composition-audit-506.md](composition-audit-506.md) §2.2).

*Proof.* (a) `ceil(t) >= t` and `ceil(t) <= t+1`; `t+1 <= (4/3)t` iff
`1 <= t/3`, i.e. `t >= 3`.

(b) `(k+1)2^-(t+s) <= 2^-t` iff `k+1 <= 2^s`. `k <= 16` gives
`k+1 <= 17 <= 32 = 2^5`, so `s <= 5`. `u <= t+1+5 = t+6`, and `t >= 3`
gives `(t+6)/t <= 3`. `u-t <= 6` gives `ceil((u-t)/2) <= 3`.

(c) Take five independent runs of an optimal estimator at `N*(B,L,t)`
reads and majority-vote the rotation classes. The majority is wrong only if
at least three runs are wrong, so its error is at most
`binom(5,3) 2^{-3t} = 10 * 2^{-3t} <= 2^{-(t+2)}` for `t >= 3`
(`10 <= 2^{2t-2}`). Hence `N*(B,L,t+2) <= 5 N*(B,L,t)`; iterate
`ceil(s'/2)` times. ∎

### X3'. Promise selector

This is Proposition X3' of §3.3. **Status: PROVED** from Definition P.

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
`L < 6L/5 <= K < K4`, and `K4 >= 64K`.

**Status: PROVED.** `K >= 6L/5 > L` is
[selector-composition-506.md](selector-composition-506.md) Lemma 3.1
(audited in [coverage-selector-audit-506.md](coverage-selector-audit-506.md)
§3); `K4 >= 64K > K` is by definition. The partition follows from the
ordering. Finite check: `verify_506_composition2.py` block 1 checks the
ordering and every boundary for `L = 2..300`.

**Regime.** All `L >= 2`; independent of `B`, `delta`.

### X5. Yardstick `N*`

**Statement.** For `t = log2(1/delta)`:

1. `N*(B,L,delta)` is nondecreasing in `B`;
2. `N*(B,L,delta) >= c_B B^4 t/L` for every `B > L`, with absolute
   `c_B > 0`;
3. `10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)` for every
   `L >= 2`;
4. hence `N*(B,L,delta) >= c_= L(t+ln L)` for every `B >= L`, and with
   `b = ceil(log2 L)`, `L(t+b) <= 3L(t+ln L) <= (3/c_=) N*(B,L,delta)`.

**Status: PROVED** for items 1-4 as stated:

* item 2: [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7, audited; the adjacent lower bound is kernel-checked for finite-support
  `Feasible5` comparators in
  [noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md)
  (packaged `Nstar5_lower` is conditional on an existence proof, as
  [noisy5-lean-review-506.md](noisy5-lean-review-506.md) records);
* item 3: [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §0,
  audited PASS for the single-strand oriented read law in
  [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
  §0;
* items 1 and 4: immediate from the definitions and `2^b < 2L <= L^2`
  (so `b < 2 log2 L < 3 ln L`).

The uniform-in-`L` upper bound `N*(B,L,delta) <= C B^4 t/L` for `B > L` is
**OPEN** ([nstar-scale-506.md](nstar-scale-506.md) §5); it is not needed by
this reduction, because a branch at `c B^4 t/L` is compared against the
*lower* bound. The pair-separation route to that upper bound is only partly
proved; see §6.2 and §6.3.

### X6'. Promise-certified dense branch (`R4`)

**Statement.** There are constants `c_6`, `C_{0,6}` and a length-blind
randomized `out_6` with `H_6 = {S in C_506 : |S| >= K4}`, worst-case
`O(nL)` word-RAM work, such that for every `u >= 3`:

* `N_6(B,L,u) <= c_6 N*(B,L,2^-u)` for every `B >= |S|` (automatically
  `B > L` on `H_6`);
* (P-complete) for every `S in H_6`, `B >= |S|`,
  `n >= N_6(B,L,u)`: `out_6` returns a verified certificate for a rotation
  of `S` with probability `>= 1-2^-u`;
* (P-sound) for every `S in C_506` with `|S| <= B`,
  `n >= C_{0,6} N*(B,L,2^-u)`: `out_6` returns a verified `(g,C)` with `g`
  not a rotation of `S` with probability `<= 2^-u`.

### X7'. Promise-certified dense-intermediate branch (`R3`)

Same template with `H_7 = {S in C_506 : K <= |S| < K4}`, constants
`c_7, C_{0,7}`, algorithm `out_7`, `O(nL)` work.

### X8'. Promise-certified middle-band branch (`R2`)

Same template with `H_8 = {S in C_506 : 6L/5 <= |S| < K}`, constants
`c_8, C_{0,8}`, algorithm `out_8`, `O(nL)` work.

### X9'. Promise-certified near-full branch (`R1`)

Same template with `H_9 = {S in C_506 : L < |S| < 6L/5}`, constants
`c_9, C_{0,9}`, algorithm `out_9`, `O(nL)` work.

### X10'. Promise-certified full-read branch (`R0`)

Same template with `H_10 = {S in C_506 : |S| = L}`, constants
`c_10, C_{0,10}`, algorithm `out_10`, `O(nL)` work. At `B = L` the read count
is compared with the sharp scale `N*(L,L,delta) = Theta(L(t+ln L))`.

## 5. The composition theorem

**Theorem 3.1' (promise composition).** Suppose `X1'`, `X2'`, `X4`, `X5`
(items 1-4) hold and suppose `X6'`-`X10'` hold, with constants `c_q` and
`C_{0,q}` for the branches `q` of a family `F`, `k = |F| <= 16`. Let
`s = ceil(log2(k+1)) <= 5`, `u = ti+s`, and choose an absolute

    C >= max{ 1, 125 C_{0,q}, 125 c_q for every q in F,
              (4/3) G / c_B,  4 G_= / c_= }.

Then the estimator `A` of §2 satisfies the target `T` with this `C`: for
every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every `S in C_506` with
`|S| <= B`, and every `n >= C N*(B,L,delta)`,

    Pr[ A is not a rotation of S ] <= delta,

in worst-case `O(nL)` word-RAM work.

*Proof.*

*Parameters.* `t = log2(1/delta) >= 3`, `ti = ceil(t)`, and by `X2'(a)`
`t <= ti <= (4/3)t`. `u = ti+s <= t+6`. Work is §2.4, `O(nL)`.

*Fix* `L, B, delta, S` with `h = |S| <= B` and `n >= C N*(B,L,delta)`. Let
`q*` be the branch covering `S`'s regime, supplied by `X4` and `X6'`-`X10'`.

*Scheduling.* Two cases.

(i) `B = L`. Then `h = L`, so `S in H_10`. By `X5(4)`,
`L(t+b) <= (3/c_=) N*(B,L,t)`. With `ti <= (4/3)t`,

    G_= L(ti+b) <= G_= (4/3) L(t+b) <= (4 G_= / c_=) N* <= n

because `C c_= >= 4 G_=`. Hence `FULLREAD` is scheduled.

(ii) `B > L`. By `X1'(3)` (which uses `C c_B >= (4/3)G`), `U >= B >= h`.
If `h >= K4` then `U >= K4`, so `DENSEPREFIX` is scheduled. If
`K <= h < K4` then `U >= K`, so `MONOTONELAP` is scheduled. If
`6L/5 <= h < K` or `L < h < 6L/5`, then `U >= L`, so `MIDDLEBAND` and
`NEARFULL` are scheduled. If `h = L`, the `B = L` argument (i) applies to
`FULLREAD` because `N*(B,L,t) >= N*(L,L,t)` (X5 item 1), and `X10'`'s
branch is scheduled.

In every case the branch `q*` whose home class contains `S` is in `F`.

*Read count.* By `X2'(c)` with `s' = u-t <= 6`,

    N_{q*}(B,L,u) <= c_{q*} N*(B,L,2^-u)
                   <= c_{q*} 5^{ceil((u-t)/2)} N*(B,L,t)
                   <= 125 c_{q*} N*(B,L,t) <= n,

since `C >= 125 c_{q*}` and `n >= C N*`.

*Soundness hypotheses.* For every scheduled `q`, again by `X2'(c)`,

    C_0 N*(B,L,2^-u) <= 125 C_0 N*(B,L,t) <= C N*(B,L,t) <= n,

with `C_0 = max_q C_{0,q}` and `C >= 125 C_{0,q}`. So (P-sound) applies to
every scheduled `q` at the true `(S,B,u,n)`, and (P-complete) applies to
`q*`.

*Error.* Let `E_q` be "branch `q` returns a verified word not a rotation of
`S`", and `E_*` be "`q*` returns no verified rotation". Then
`Pr[E_q] <= 2^-u` by (P-sound), `Pr[E_*] <= 2^-u` by (P-complete). On the
complement of all these events the selector returns a rotation of `S`: the
first verified certificate it accepts is either `q*`'s rotation or an
earlier one, which is not wrong. By `X2'(b)`,

    Pr[error] <= (k+1) 2^-u <= 2^-t = delta.

∎

**Corollary 3.2'.** `T` follows from `X1'`-`X10'` (with `X1'`-`X5'` as
proved lemmas). Since `X6'`-`X10'` are not proved in general, this note
proves no milestone.

**Remark 3.3' (what the theorem is not).** It is not a new estimator, not a
lower bound, and not a claim that any subclass already composes into the
target. It also does not say that promise-certified branches exist: the
P-sound clauses are open for every branch (§6).

## 6. Status of each obligation

### 6.1 Summary table

Status of the *promise* obligation first; the status under the old
Definition 3.1 interface in the last column, where it differs.

| Obligation | Promise class `H_q` | Read count | Work | (P-complete) | (P-sound) | Old Def. 3.1 |
|---|---|---|---|---|---|---|
| `X1'` dispatch | all | exact arithmetic | `O(L^2+log n)` | n/a | n/a | PROVED |
| `X2'` conversion | all | n/a | `O(1)` | n/a | n/a | PROVED |
| `X3'` selector | any finite family | as branches | `O(knL)` | n/a | n/a | PROVED |
| `X4` partition | all | n/a | `O(1)` | n/a | n/a | PROVED |
| `X5` yardstick | all | `N*` itself | n/a | items 1-4 PROVED | n/a | item 5 (uniform upper) OPEN |
| `X6'` | `h >= K4` | `c_6 N*` | `O(nL)` | PROVED ON `H_6` | OPEN | REFUTED for large `L` |
| `X7'` | `K <= h < K4` | `c_7 N*` | `O(nL)` | PROVED ON `(D)+(A)-(E)` | OPEN | REFUTED mod. R2 |
| `X8'` | `6L/5 <= h < K` | `c_8 N*` | `O(nL)` | PROVED ON `W_band` | OPEN | REFUTED |
| `X9'` | `L < h < 6L/5` | `c_9 N*` | `O(nL)` | PROVED ON SUBCLASSES | OPEN | REFUTED mod. R2 |
| `X10'` | `h = L` | `c_10 N*` | `O(nL)` | PROVED ON SUBCLASSES | OPEN | REFUTED |

"REFUTED mod. R2" means: Theorem 3.3' applies once a simple truth exists in
the interval; the existence is a sketched union bound in
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §3
(repair R2), not a full proof. "REFUTED" for `R0`/`R2`/`R4` is unconditional
in that audit.

### 6.2 New findings since the composition note

**(F1) `nstar4` Theorem A is invalid for `k* >= 3`.**
[nstar4-audit-506.md](nstar4-audit-506.md) §1.2 finds that the bridge step
"KL of a mixture >= weighted sum of per-component KL" uses joint convexity
in the wrong direction (the affinity is concave, so `1-rho` of the mixture
is at most the average). The statement `KL >= lambda^2/h^2` is **PROVED for
`k* <= 2`** by repaired arguments (§1.3: `k* = 1` exactly, `k* = 2` via the
exact two-letter collapse and `||delta||_1 >= 4`) and **OPEN for
`k* >= 3`** (§1.4). Finite same-length census `h <= 6`: minimum ratio 3.33,
consistency evidence only. The audit also corrects `2 lambda^4`:
`2 lambda^4 = 76832/50625 = 1.517669...`, while the note's `1.417` is
`2 lambda^5`. This is a yardstick-route finding, not an estimator: it
affects the `(US)` route to a uniform `B > L` upper bound and the
`k* = Theta(L)` case.

**(F2) Cross-length bounds.**
[nstar5-audit-506.md](nstar5-audit-506.md) certifies a class witness
`S = 000111`, `T = 00001111`, `L = 2` with `k* = 2` and exact
`KL = 0.013655491 < 2 lambda^4/h'^2 = 0.023713580`. Hence the unqualified
`k* = 2` bound `2 lambda^4/h'^2` is **REFUTED** for `h` not dividing `h'`;
the audited `nstar3` summary needs the hypothesis `h | h'`. What survives
(§1.3, §3, §4.1, §4.2, §5):

* non-proportional compositions (`k* = 1`):
  `KL >= 2 lambda^2/(h^2 h'^2) >= 2 lambda^2/B^4` **PROVED**;
* proportional, `k* = 2`:
  `KL >= 8 lambda^4 g^2/(h^2 h'^2) >= 32 lambda^4/B^4` **PROVED**
  (`g = gcd(h,h') >= 2` for primitive survivors, §2.1);
* proportional, general `k*`: only
  `KL >= 2 (28/31)^{2L} g^2/(h^2 h'^2) >= 8 (28/31)^{2L}/B^4`
  **PROVED**; the four-entry step giving the constant 8 is false for
  tensors (§4.2);
* `(US)`: `KL >= c L/B^4` uniformly is **OPEN** in the `k* >= 3` rows
  (same-length and cross-length); no counterexample was found.

**(F3) The `bldecode4` dispatch failure.**
[alignability-split-audit-506.md](alignability-split-audit-506.md) §5
verdict `D1 FAIL`: the `B = L` algorithm runs the Eulerian decoder only when
every vertex has out-degree 1, but claims coverage of the 9-mer-rigid class.
The witness `S = A^{L-1}C` (`L >= 10`) is 9-mer rigid (the verifier enumerates
Eulerian circuits for `L = 10..14` and finds one rotation class) yet has
out-degree `L-8 >= 2` at `A^8`, so it is sent to the alignment branch where
`(H)` fails. The corrected coverage is `(H)` union the out-degree-1 class,
with error `<= 3 delta` under the sum hypothesis (repair `D2`), and the exact
uncovered set is `{W_max > L/10} cap {out-degree != 1}` plus guard aborts
(`D3 FAIL` as stated). This is a `B = L` route, so it bears on `X10'`
P-complete; it is not a certified branch and does not prove `X10'`.

**(F4) Proposition 5.4 fails as a usable interface.** The
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §6
records four independent failures of the score self-check of
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
Proposition 5.4: the range bound `q_g(y) <= 1/h_g` is false (exact
counterexample `q_{A^{99}C}(AAA) = 166421/200000 > 1/100`); the step
`n >= C c_B B^4 t/L >= L^3 t` drops `c_B` and needs `C c_B >= 1`; the
`B = L` case is not covered by the Hoeffding exponent (it is `O(t/L)`, not
`>= 4t`); and the expectation `E_{q_g}s_g` is not shown computable in
`O(h_g L)`. Moreover the constant score-separation hypothesis is **false**
for close pairs: for `g_B = A^{B-1}C` and `S_B = A^{B-2}C` the mean gap
tends to 0 (`2.7 x 10^{-4}` at `B = 200`, `L = 3`), so the threshold test
accepts the wrong candidate. `(O3)` (an exact `O(L)`-per-read evaluation of
`q_g`) and `|g| <= B` remain assumed and open. This bears directly on
`X8'` P-sound: the score route is not a promise-sound self-check.

### 6.3 Per-obligation status

**`X1'`. PROVED** (all truths, arithmetic). Sources:
[selector-composition-506.md](selector-composition-506.md) Theorem 3.2,
Corollary 3.3; [coverage-selector-audit-506.md](coverage-selector-audit-506.md)
§6.1; the `ti` repair from
[composition-audit-506.md](composition-audit-506.md) §2.1. The dispatch's
`U < L => B = L` certificate is sound only under the competitive promise.

**`X2'`. PROVED** (all truths, arithmetic).
[composition-audit-506.md](composition-audit-506.md) §2.2.

**`X3'`. PROVED** from Definition P,
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
§4.2.

**`X4`. PROVED** (all `L`),
[selector-composition-506.md](selector-composition-506.md) Lemma 3.1,
audited.

**`X5`. PROVED for items 1-4** as cited in §4. The uniform `B > L` upper
bound (item 5) is **OPEN**; the `(US)` pair-separation route to it has the
statuses `(F1)`-`(F2)`. It is not needed by Theorem 3.1'.

**`X6'` (dense, `R4`).** (P-complete) **PROVED ON `H_6`**: correctness on
`h >= K4` with a checkable prefix certificate is
[dense-certified-prefix-506.md](dense-certified-prefix-506.md) §1 (audited at
`00e2dad`, coverage row P16) and
[projected-dense-prefix-506.md](projected-dense-prefix-506.md) §1 (audited at
`9dcdd1f` conditional on the audited `#550`/`#551`, row P17); the read scale
is `C N*` by construction. (P-sound) **OPEN**: no argument is recorded that a
spurious certificate cannot verify on a non-dense truth
([composition-506.md](composition-506.md) `X6`). Under Definition 3.1 the
branch is **REFUTED for all large `L`** by Theorem 3.3' applied to the binary
de Bruijn cycle of order `L-1`
([middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §3).

**`X7'` (dense intermediate, `R3`).** (P-complete) **PROVED ON THE SUBCLASS**
`(D)+(A)-(E)` of [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
§1: deterministic, length-blind, `h`-correct at `n >= C_Q h^4 t/L` in
`O_Q(nL+L)`, two independent audits PASS. Since `B > L` on `R3`, `X5(2)`
gives `c_7 = C_Q/c_B`. General `H_7` **OPEN**. (P-sound) **OPEN**. Under
Definition 3.1: **REFUTED modulo the R2 existence repair**.

**`X8'` (middle band, `R2`).** (P-complete) **PROVED ON `W_band`**:
`L >= 400`, `6L/5 <= h < K`, `WinSep(2/5-1/L)`, read scale
`192 B^4 t/L` (so `c_8 = 192/c_B`), `O(nL)` work
([middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
Theorem 6.1, audited PASS with repairs in
[middle-band3-audit-506.md](middle-band3-audit-506.md); length narrowing on
`(C1)` is [middle-band4-c1-length-506.md](middle-band4-c1-length-506.md)
Theorem 2.1, audited in
[middle-band4-audit-506.md](middle-band4-audit-506.md)). The residual
`R = {not WinSep, not (C), not (A)}` is **OPEN**; `(C)` and `(A)` are
established only in the near-full band. (P-sound) **OPEN**; the score route
is `(F4)`. Under Definition 3.1: **REFUTED unconditionally** (Theorem 3.3,
Corollary 3.4).

**`X9'` (near-full, `R1`).** (P-complete) **PROVED ON SUBCLASSES**:
`(A)` with `Q <= 6` at `O_Q(L(t+b))` (`B=L`) / `O_Q(L^3 t)` (`B>L`)
([bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
audited); separated `D >= 2k+5a_h`
([separated-length-certificate-506.md](separated-length-certificate-506.md),
audited); `(C)` ([filtered-spectrum-506.md](filtered-spectrum-506.md),
**unaudited**); degree-`r <= 3` unique marker in `3h < 4L`
([gap-elimination-markers-506.md](gap-elimination-markers-506.md), audited);
candidate lists under partial rotation ambiguity
([partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md),
audited). These are `O(L^3 t) <= c B^4 t/L` scales for `B > L`, so
`c_9` exists on the union. No branch covers all of `R1`
([coverage-map-506.md](coverage-map-506.md) §4.2(c)). (P-sound) **OPEN**.
Under Definition 3.1: **REFUTED modulo R2**.

**`X10'` (`h = L`).** (P-complete) **PROVED ON SUBCLASSES**:

* the `O(nL)` `k`-mer decoder at `n = ceil(14000 L(t+ln L))`, `k = min(9,L)`,
  which decodes every primitive truth when `L <= 9` and every `k`-mer-rigid
  truth for any `L`, with `O(L)` words of space
  ([linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  Theorem A, audited PASS `A1`-`A5` in
  [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md)
  §0). Since `14000 <= 15000` and `N* >= 10^{-8}L(t+ln L)`, one may take
  `c_10 = 1.4 x 10^{12}`. The same note's Theorem B (audited PASS `B1`-`B2`)
  shows no fixed-width `k`-mer spectrum determines every primitive truth
  (`k = 9`, `L = 30`), an obstruction to that method only;
* bounded rotation ambiguity ([bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md),
  audited, P5);
* separated `D^2 >= 64Lb` ([separated-alignment-506.md](separated-alignment-506.md),
  audited, P7);
* band separation and bounded ambiguity
  ([separated-length-certificate-506.md](separated-length-certificate-506.md),
  [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
  audited, P9/P10);
* `(C)` ([filtered-spectrum-506.md](filtered-spectrum-506.md),
  **unaudited**, P12);
* the alignability split under `(H)` and the sum hypothesis at
  `O(nL)` (the `bldecode4` route, `(F3)`), not a certified branch;
* the two-defect family in `O(nL log L)` (runtime misses), pair-class
  decoding conditional on a polynomial pair lister, and pinning for block
  words ([sparse-dense-audit-506.md](sparse-dense-audit-506.md) §2,
  [pair-class-decoder-506.md](pair-class-decoder-506.md) Theorem 6.1,
  [pinning-autocorrelation-506.md](pinning-autocorrelation-506.md)
  Theorem 3.3, all audited); these are supporting results, not `O(nL)`
  `X10'` branches.

No `O(nL)` decoder is known for all primitive length-`L` words; the target at
`B=L` is sharp, `N*(L,L) = Theta(L(t+ln L))`, so the missing piece is an
`O(nL)` algorithm at that scale, not a better sample scale. (P-sound)
**OPEN**. Under Definition 3.1: **REFUTED unconditionally** by the simple
truth `A^{L-1}C`.

## 7. The smallest open set and its order

### 7.1 The smallest set

Within the architecture of §2, milestone 2 (the analytical form `T`) is
finished exactly when each of the five branch obligations is
promise-certified and covers its regime:

    { X6', X7', X8', X9', X10' }.

This set is sufficient by Theorem 3.1' and minimal for the architecture:
the five home classes are disjoint and their union is `{h >= L}` by `X4`;
no proved branch covers two of them. If a single promise-certified branch
covering several adjacent regimes were constructed, the set would shrink,
but none is known.

The P-sound half is shared work: a single generic `O(nL)` promise-sound
self-check (a certificate verifier that no scheduled branch can fool) would
discharge the (P-sound) clause of all five at once. The irreducible core is
therefore

    { P-sound self-check }  union  { P-complete on each of R0..R4 },

six statements, or five if each branch's P-sound is proved separately.

### 7.2 Order by coverage

I use the width proxy of [composition-506.md](composition-506.md) §6.1: the
number of integer lengths `h` in the regime at fixed `L`. It counts lengths,
not truths or hardness. For `L = 30` (`K = 67`, `K4 = 219407`) and
`L = 100` (`K = 1423`, `K4 = 21867594310228968`):

| Regime | `h` count, `L=30` | `h` count, `L=100` | Obligation |
|---|---:|---:|---|
| `R4`, `h >= K4` | infinite | infinite | `X6'` |
| `R3`, `K <= h < K4` | 219340 | 21867594310228968 | `X7'` |
| `R2`, `6L/5 <= h < K` | 31 | 1303 | `X8'` |
| `R1`, `L < h < 6L/5` | 5 | 19 | `X9'` |
| `R0`, `h = L` | 1 | 1 | `X10'` |

By raw width the order is `X6'`, `X7'`, `X8'`, `X9'`, `X10'`. By *missing*
(P-complete) width it is `X7'`, `X8'`, `X9'`, `X10'`, `X6'`, because `X6'`
is already complete on all of `H_6`. By hardness and criticality the
composition note's alternative order puts `X10'` first: it is the sharp
boundary `N*(L,L) = Theta(L(t+ln L))`, where the target sample scale is
proved exactly and only the `O(nL)` decoder is missing.

My recommended work order is: (1) a generic promise-sound self-check
(shared), (2) `X10'` and `X8'`, where positive `O(nL)` estimators already
exist on audited subclasses and the self-check is the only missing
statistical piece, (3) `X7'`, whose general home class has no correct branch
at all, (4) `X9'`, and (5) `X6'`'s P-sound, which is the same shared
self-check applied to the one branch that is already complete.

### 7.3 Is a linear-time obstruction plausible?

"Plausible" means: do the known obstructions suggest that no `O(nL)`
algorithm can do the job, in which case the owner's fallback (fastest
achievable superlinear) would apply? This is a judgement, not a theorem;
no general linear-time lower bound is proved anywhere below.

* **`X6'` (P-sound only).** No. The branch already runs in `O(nL)`; the
  missing piece is statistical soundness, not time. Exact `L`-mer counting
  per read is `O(L)`, so an `O(nL)` self-check is available in principle.
  A linear-time obstruction is **not plausible**; a *statistical*
  obstruction (cross-regime false certificates) is the real risk.
* **`X7'` (general `R3`).** No. The monotone-lap certificate is already
  `O_Q(nL+L)` on its subclass, and the regime is interpolated between the
  middle band (`h < K`) and the dense regime (`h >= K4`), both of which have
  `O(nL)` positives. A linear-time obstruction is **not plausible**; the
  open part is structural/sample-scale.
* **`X8'` (residual `R2`).** No. The `WinSep` branch is `O(nL)`, and the
  clustering route is `O(nL)`. The failed score self-check `(F4)` is a
  statistical failure, not a time obstruction. **Not plausible**.
* **`X9'` (general `R1`).** No. Several audited subclasses run in `O(nL)`;
  the band has width `L/5` and no known hard family. **Not plausible**.
* **`X10'` (`B=L` core).** **Plausible for the known routes, not proved for
  the problem.** The sharp pair front end needs all `L` lag correlations and
  costs `O(nL log L)` by FFT; under the standard word-RAM convolution
  conjecture that route cannot be `O(nL)`
  ([linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  §5, labelled a conjecture in the audit `C4`). The fixed-width `k`-mer
  spectrum cannot determine every primitive truth (Theorem B, an
  obstruction to that method). No `O(nL)` decoder for all primitive words
  is known. So an obstruction is plausible for every currently known
  `O(nL)` route, but no lower bound against arbitrary algorithms exists.
  This is the one obligation where the fallback might eventually be needed.

## 8. Finite verifier

`python3 docs/research/verify_506_composition2.py` checks, with exact
integer and `Fraction` arithmetic (and rigorous rational log brackets where
a logarithm is load-bearing):

1. the thresholds `K`, `K4`, their ordering, `K >= 6L/5`, and the regime
   partition with every boundary for `L = 2..300`;
2. the dispatch at integer `ti`: the implication of `X1'(1)`, the
   `ti`/`t` counterexample `L=2, B=3, t=31/10, n=126`, and the `4/3` repair;
3. the confidence arithmetic: `ceil(t) <= 4t/3`, the `k+1` union bound for
   `k <= 16` with `s = ceil(log2(k+1)) <= 5`, `(t+6)/t <= 3`, and
   `5^3 = 125`;
4. the `X5` sample-scale comparisons: `2^b < 2L < L^2`, `B^4/L >= L^3`,
   `14000 <= 15000`, and `14000/10^{-8} = 1.4 x 10^{12}`;
5. the dense/de Bruijn arithmetic `h >= 64K` and `h^4 >= 4^L K L` for
   `h = 4^{L-1}`, `L = 6..120`;
6. the ranking widths of §7.2 for `L = 30` and `L = 100`;
7. the `nstar4` repairs: `2 lambda^4 = 76832/50625`, `8 lambda^4 >= lambda^2`,
   and the abstract counterexample to the invalid bridge;
8. the `nstar5` witness arithmetic: `g = 2`, `||D||_1 = 4g/(h h') = 1/6`,
   the three bound orderings, and a rigorous certified KL bracket below
   `2 lambda^4/h'^2`;
9. the `bldecode4` dispatch witness: `A^{L-1}C` is 9-mer rigid (Eulerian
   enumeration, `L = 10..13`) while `A^8` has out-degree `L-8 >= 2`;
10. the Proposition 5.4 range counterexample
    `q_{A^{99}C}(AAA) = 166421/200000 > 1/100`;
11. the obstruction/promise arithmetic: the large-`k` exclusion product at
    `L = 2`, the coupling bound, and `1-2^{1-t}-2^{-(t+1)} >= 2^{-t}`;
12. the constant bookkeeping of Theorem 3.1' on sample constants;
13. the `B=L` `L`-mer decoder finite instances: the `L`-mer multiset
    determines the rotation class for every DNA word with `L <= 5`.

It does not check the analytical proofs, the minimax statements, or the open
branch lemmas. The computations are evidence for the finite instances only.

## 9. Ledger

**Question.** After the certified-branch obstruction, does the composition
`X1-X10 => T` survive with the promise interface Definition P, what is the
precise obligation list, what is each obligation's present status, and what
is the smallest set of open statements that would finish milestone 2?

**Result.** Yes, the reduction survives: with Definition P (promise
soundness above `n >= C_0 N*`, verified-correct completeness on `H_q`), the
selector `X3'` and the composition theorem hold, with `s = ceil(log2(k+1))`
(the `k+1` union repair), the `4/3` dispatch factor from `ti = ceil(t)`, the
`X5(4)` full-read gate, and the explicit constants
`C >= max{125 C_0, 125 c_q, (4/3)G/c_B, 4G_=/c_=}`. `X1'`-`X5'` are proved;
`X6'`-`X10'` are proved only on the named subclasses of §6, and every
(P-sound) clause is open. Definition 3.1 is refuted in every regime by
Theorem 3.3'. The new findings are integrated: `nstar4` Theorem A is
invalid for `k* >= 3` (repaired for `k* <= 2`), the cross-length `(US)`
frontier is `(F2)`, the `bldecode4` dispatch covers `(H)` union out-degree-1
rather than the rigid class, and Proposition 5.4 fails as a usable
self-check. The smallest open set is the five promise branches, with the
P-sound half shared; a linear-time obstruction is plausible only for
`X10'`, and only for the known routes.

**Epistemic class.** Composition of analytical results. The promise
selector and the composition theorem are proofs (re-derived here from the
audited interface); the dispatch, union bound and partition are proofs
building on audited notes; the branch statements are analytical results,
audited or unaudited as marked, and none is proved in general. The `B=L`
sharp `N*` and the `B>L` lower bound are audited analytical theorems (the
latter with a kernel-checked companion), not Lean claims of this note.
Finite checks are exact computations, not proofs.

**Assumptions.** The `#506` benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented reads; `t >= 3`; the
`k <= 16` design cap; each branch's own design constants and structural
hypotheses; the audited lower bounds of `X5`; Definition P as the interface.

**Evidence.** The notes and audits listed in §0.2 at their stated commits;
the proofs of §§4-5; `verify_506_composition2.py`.

**Failed approaches.** Definition 3.1 as the interface (refuted by
Theorem 3.3' in every regime). The score self-check of Proposition 5.4
(range bound, `C c_B` step, `B=L` case, expectation computability, constant
separation; `(F4)`). The four-entry tensor bound for `k* >= 3` cross-length
pairs (`(F2)`). The affinity bridge of `nstar4` Theorem A for `k* >= 3`
(`(F1)`). The `bldecode4` dispatch as a cover of the rigid class (`(F3)`).
Deriving dense-branch affordability from the lower bound `c_B B^4 t/L`
(composition audit's toy counterexample). Composing `h`-correct branches
without a certificate ([selector-composition-506.md](selector-composition-506.md)
Theorem 4.3).

**Recommended next packet.** Attack the shared (P-sound) obligation first:
design an `O(nL)` certificate self-check with a proved `B`-scaled separation
lemma (spectrum-count goodness-of-fit at the candidate length, or a
two-sided comparison against a computable reference law), and dispose of
`(O3)` and `|g| <= B`. In parallel, `X10'`/`X8'` have audited `O(nL)`
positives and only need the self-check; `X7'` needs a correct general branch
before any certificate.

**Branch and commit.** `research/506-s49-compose2-20261211`; this note and
`verify_506_composition2.py` are committed on it (see the branch history).
