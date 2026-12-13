# Promise composition, repaired: `X1'`-`X10'` => `T` with an explicit verifier interface and the full-home-class condition (#506)

Status: **research composition note, supersedes `composition2-promise-506.md` (which is not edited).** Session 49, 2026-12-11, branch `research/506-s49-compose3-20261211`, base `origin/optimal-noisy` at `5616033`. It applies every interface repair recorded in [composition2-audit-506.md](composition2-audit-506.md) §8 and updates the status against [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) (with its audit) and [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) (with its audit). **The composition theorem below is conditional: promise-soundness gives the target `T` only when every branch obligation holds on its full home class `H_q`, both (P-complete) and (P-sound). With the present subclass branches, (P-sound) is proved for no branch and (P-complete) only on subclasses, so silent mis-decoding of a truth outside every proved class is possible; Remark 3.3'' gives a concrete mechanism.** Cross-length `(US)` is **not** needed by the theorem (§5.3); the theorem uses only the lower-bound side of `X5` (items 1-4, in particular `X5(2)` and `X5(3)`), never the uniform upper bound `X5(5)`. This note supplies **no new estimator**, **no lower bound**, **no Lean formalization** and **no milestone completion**; milestone 2 remains open. It is independently audited in
[composition3-audit-506.md](composition3-audit-506.md): all six interface
repairs pass, Theorem 3.1'' is a valid conditional implication with an
absolute constant that uses only `X5` items 1-4 and never `(US)`, and the
silent-mis-decode witness recomputes exactly. Status-level corrections from
the audit: the nstar8 and `B=L` dispatch rows are stale (both are now
audited, and the dispatch still does not discharge `X10'`); the same-length
row is `8 lambda^4` only for `k* >= 2` (`k* = 1` gives `2 lambda^2`); the
`4^B` union bound costs `2B`, not `B`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check:
[`verify_506_composition3.py`](verify_506_composition3.py) (standard library only; exact integer and `Fraction` arithmetic, with a repaired rigorous rational bracket for `ln 2`). It checks the finite and exact claims listed in §8; it does not check any analytical proof.

## 0. Scope, sources and conventions

### 0.1 What this note is, and the repairs it applies

This note restates the reduction `X1-X10 => T` of [composition-506.md](composition-506.md) in the promise interface **Definition P** of [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §4.1, exactly as [composition2-promise-506.md](composition2-promise-506.md) did, and then repairs that note. It is self-contained for the statement of the target, the estimator, the interface, the obligations and the composition theorem; proofs of the branch facts are cited to their notes.

The audit's repairs, and where each is applied:

| Audit repair (composition2-audit §8) | Where applied here |
|---|---|
| The scheduled `BOUNDEDDEFECT`/`SPARSELAG` calls need obligations `X9a'`/`X9b'` or removal | **Removed** from the schedule (§2.2); documented in §4.6 |
| `VERIFY` undefined and called at the wrong exponent | **`VERIFY_u` defined** in §3.2 and called at `u = ti+s` in §2.2, §3.3, Theorem 3.1'' |
| Guard inactivity under the promise unstated | **Lemma G** in the proof of Theorem 3.1'' (§5.1), with the extra absolute term `10^8` in `C` |
| Output length claimed `<= U` | **Replaced** in §2.4 by "bounded by the branch's `O(nL)` work" |
| `h`-correct subclass results labelled (P-complete) | **Relabelled** "`h`-correct on SPEC; verified form OPEN" in §6.1, §6.4 |
| `X6'`: P17, not P16, covers all of `H_6`; scale derivation | **Corrected** in §6.4 |
| `(F1)` same-length `k* >= 3` still open | **Corrected**: nstar6 proves it for all `k*` (§6.2) |
| `(F2)` cross-length general bound | **Corrected**: nstar7 Theorem 1, with its audit repairs (§6.2) |
| Sources stale | **Re-pinned** in §0.2 to `5616033` and the nstar6/nstar7 notes |
| Invalid `ln 2` bracket in the verifier | **Repaired** by the `atanh(1/3)` bracket in `verify_506_composition3.py` (§8) |
| Silent mis-decode not stated explicitly | **Remark 3.3''** and the status line |

### 0.2 Sources read

Read in this worktree at `origin/optimal-noisy` = `5616033` unless marked:

| Document | Where | Status used here |
|---|---|---|
| [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) | here | scope lock |
| [composition-506.md](composition-506.md) with [composition-audit-506.md](composition-audit-506.md) | here | audited, corrected |
| [composition2-promise-506.md](composition2-promise-506.md) with [composition2-audit-506.md](composition2-audit-506.md) | here (composition2 at `de7dcec`) | audited, superseded here |
| [middle-band-certified-branch-506.md](middle-band-certified-branch-506.md) with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) | here | audited, corrected |
| [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with [nstar6-audit-506.md](nstar6-audit-506.md) | here | audited (no FAIL) |
| [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) with [nstar7-audit-506.md](nstar7-audit-506.md) | here | audited (Theorem 1 PASS; Theorem 2 with repairs) |
| [nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md) with [nstar5-audit-506.md](nstar5-audit-506.md) | here | audited |
| [nstar4-uniform-separation-506.md](nstar4-uniform-separation-506.md) with [nstar4-audit-506.md](nstar4-audit-506.md) | here | audited (Theorem A invalid for `k* >= 3`) |
| [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7, [noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md), [noisy5-lean-review-506.md](noisy5-lean-review-506.md) | here | audited / kernel-checked companion |
| [noisy5-statistical-fano-506.md](noisy5-statistical-fano-506.md), [noisy5-two-defect-lower-review-506.md](noisy5-two-defect-lower-review-506.md) | here | kernel-checked `B=L` `ln L` term; review PASS |
| [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md) | here | audited |
| `nstar8-cross-length-us-506.md` | branch `research/506-s49-nstar8-20261211` at `d7b5f6e` | **UNAUDITED context**, not relied on |
| `full-read-dispatch-506.md` | branch `research/506-s49-bldisp-20261211` at `6ff8e42` | **UNAUDITED context**, not relied on |

The remaining branch-line sources (dense, middle band, near-full, full read, coverage) are those of [composition2-promise-506.md](composition2-promise-506.md) §0.2, with the corrections of §6. Where a note and its audit disagree, the audit's corrected statement is used.

### 0.3 Notation

```
t        = log2(1/delta)          (real; 0 < delta <= 1/8, so t >= 3)
ti       = ceil(max(3,t)) = ceil(t)
b        = ceil(log2 L)
lambda   = 14/15                 (5% channel: K = lambda I + (1-lambda) Pi)
V        = 3307/3136             (second moment of M(a,Y) under a match)
u5       = 59/3136              (second moment of M(a,Y) under a mismatch)
alpha    = 59/56                (max |M(a,Y)|)
D        = 4^L
K        = ceil(L sqrt(V^L))     (dense threshold)
K4       = max(64K, ceil((D K L)^(1/4)))  (dense-prefix threshold)
U        = max{u in [0,n+L+1] : G u^4 ti <= nL}  (dispatch ceiling; U=0 if none)
G        = absolute constant at least every branch's (N1) constant
G_=      = absolute constant at least every B=L branch constant
k        = number of scheduled branch calls (design cap k <= 16)
s        = ceil(log2(k+1))       (so 2^s >= k+1; s <= 5 for k <= 16)
u        = ti + s               (integer exponent used by every branch)
VERIFY_u = the fixed O(nL) certificate verifier of Definition V
```

`(N1)` is the branch scale condition `N_q(B,L,t) <= G B^4 t/L` for `B > L` of [selector-composition-506.md](selector-composition-506.md) line 103; `G` is the dispatch constant from there, not an undefined "(N1)-branch constant". `U` (dispatch ceiling) and `u5` (channel constant) are distinct from the exponent `u`. `[S]` is the rotation class of `S`. `N*(B,L,delta)` is the minimax requirement of §1.2. `C_506 = C_506(L)` is the truth class of §1.1, and `C_506(B) = {S in C_506 : |S| <= B}`.

### 0.4 Evidence labels

* **PROVED**: a complete argument exists in this note or in an independently audited note, at the stated scope.
* **PROVED ON A SUBCLASS**: a complete argument exists only for a named subclass; the complement is not claimed.
* **CONDITIONAL**: a theorem whose hypotheses are interfaces not supplied by any branch.
* **OPEN**: no proof at the stated scope.
* **REFUTED**: a named statement is false, with the refutation cited.
* **FINITE CHECK**: an exact bounded computation; evidence only.
* **SOURCE FACT**: a definition or a statement of the goal, not a research claim.
* **UNAUDITED**: read from a branch note that has no independent audit; recorded as context, never used in a proof.
* **CONJECTURE**: explicitly unproved, kept separate from the above.

## 1. The target and the yardstick

### 1.1 Benchmark (source fact)

Fix `L >= 2`. The truth class `C_506 = C_506(L)` consists of primitive circular DNA words `S` over `{A,C,G,T}` of unknown length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton (the multiset of the `h` length-`L` windows determines `S` up to rotation). Branching is allowed: the `L`-spectrum graph need not be a single cycle. A truth has no supplied length `h` and no supplied ceiling `B`.

Reads are `n` iid oriented uniform-start length-`L` windows of `S`, each coordinate independently substituted with probability `1/20`:
`q_S(y) = (1/h) sum_{r in Z_h} prod_i K(S_{i+r}, y_i)` with `K(a,a) = 19/20` and `K(a,b) = 1/60` for `a != b`. The estimator receives `n`, `L`, `delta` and the reads.

### 1.2 The minimax requirement `N*` (comparator knows `B`, not `h`)

For `L >= 2`, `B >= L` and `0 < delta <= 1/8`, define

```
N*(B,L,delta) = inf { n >= 0 : there is a (possibly randomized,
                 computationally unrestricted) estimator A' that may
                 depend on B, L, delta, and for which
                 sup_{S in C_506, |S| <= B}
                   Pr[ A'(Y_1..Y_n) is not a rotation of S ] <= delta }.
```

This is the goal's definition: the comparator may know `B` but not `h`. It corrects the parenthetical of [composition-506.md](composition-506.md) §1.2 ("the comparator may know `B, h`"), as [composition-audit-506.md](composition-audit-506.md) §1.2 requires. The correction is not cosmetic: the adjacent-length lower bound of `X5(2)` compares two truths of different lengths, which an `h`-knowing comparator separates without reads.

### 1.3 The target `T`

**Target `T`.** There exist an absolute constant `C` and one randomized length-blind estimator `A` such that, for every `L >= 2`, every `B >= L`, every `0 < delta <= 1/8`, every `S in C_506` with `|S| <= B`, and every `n >= C N*(B,L,delta)`,

```
Pr[ A(Y_1,...,Y_n) is not a rotation of S ] <= delta,
```

and `A` uses at most `O(nL)` word-RAM operations in the worst case on every input (`n >= 1`; `O(nL + L)` at `n = 0`), with words of `Theta(log(nL+2))` bits, including preprocessing, guards, confidence decoding and writing the output.

Equivalently `N_A(A,B,L,delta) <= C N*(B,L,delta)` uniformly, where `N_A` is the least `n` at which the length-blind `A` with its runtime budget achieves supremum error `<= delta`.

## 2. The estimator and its schedule

### 2.1 Shape

One pass of dispatch arithmetic (using only `n, L, delta`), a fixed number of branch calls, then a selector. Every branch returns `ABSTAIN` or a pair `(g,C)` with `g` a circular word and `C` a certificate; the selector accepts the first certificate that `VERIFY_u` accepts in a fixed order and otherwise returns a fixed default `A^L`.

### 2.2 Schedule (independent gates, five regime families)

The gates are **independent**: every branch whose gate holds is run. This differs from the pseudocode of the composition note, where `DENSEPREFIX` and `MONOTONELAP` were in an `elif` chain. `U` is only a ceiling, so a truth with `K <= h < K4` can have `U >= K4`, and an `elif` would then skip the only branch covering `R3`. Running both costs at most one more `O(nL)` call and changes no constant class.

The two calls `BOUNDEDDEFECT` and `SPARSELAG` of the composition2 schedule are **removed** (§4.6).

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
      if U >= K4: F += DENSEPREFIX(...)             # X6'
      if U >= K:  F += MONOTONELAP(...)             # X7'
      F += NEARFULL(...)                           # X9'
      F += MIDDLEBAND(...)                         # X8'
  # ---- 3. selector (O(|F| nL) = O(nL)) ----
  s := ceil(log2(|F|+1)); u := ti+s
  for q in F in a fixed order:
      out := q(reads)                              # O(nL)
      if out = (g, C) and VERIFY_u(C, reads, L):    # O(nL); Definition V, exponent u
          return g
  return A^L                                       # O(L)
```

`K` and `U` are exact integers. The dispatch has no statistical error.

### 2.3 The branch cap `k <= 16` (design invariant, not derived)

The schedule has five top-level entries (`FULLREAD`, `DENSEPREFIX`, `MONOTONELAP`, `NEARFULL`, `MIDDLEBAND`), and `FULLREAD` and `NEARFULL` are families whose sub-branches are not enumerated in the source notes. The cap `k <= 16` is therefore an asserted design invariant of the implementation, as [composition-audit-506.md](composition-audit-506.md) §3.2 item 3 says, not a consequence of §2.2. **Every scheduled call must be enumerated and counted in `k`, including the sub-branches of `FULLREAD` and `NEARFULL`**, so that `k` is an actual finite family size. Nothing in the proof depends on the value 16: for any fixed `k`, `s = ceil(log2(k+1))` is fixed and the union bound and the stability factor are absolute. Only the displayed numbers (`s <= 5`, `5^3 = 125`) depend on the cap.

### 2.4 Work accounting (worst case, word-RAM)

* Guards and `t`, `b`, `ti`: `O(t + log L)`, saturated against `n`; `O(nL)` for `n >= 1`.
* `K`: binary search with `O(L)`-bit integers, `O(L^2)` word operations, which is `O(nL)` under `n >= L`.
* `U`: `O(log(n+L))` iterations of saturated `O(1)`-word arithmetic.
* Branches: a fixed number (at most `k`) of `O(nL)` calls, each including writing its output word `g`.
* Certificate verification: `k` calls to `VERIFY_u`, each `O(nL)` by Definition V.
* Output: the selector returns a branch's word `g`; **`|g|` is at most what the accepting branch wrote, and that write is inside the branch's `O(nL)` work bound**. No separate bound `|g| <= U` is claimed or needed; writing the output costs `O(nL)` in the worst case.

Total `O(nL)` on every input with `n >= 1`, and `O(L)` at `n = 0`.

## 3. The promise interface

### 3.1 Why Definition 3.1 is unusable (source: audited)

**Theorem 3.3'** ([middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §2.4 and §8, after the repairs R0, R1, Lemma 3.2'; the original is [middle-band-certified-branch-506.md](middle-band-certified-branch-506.md) Theorem 3.3). Let `L >= 2`, let `g in C_506` have a simple spectrum, `t >= 3` an integer, and let `q` be any branch (any work budget, any randomness) that is complete on `g` at exponent `t` (for some `B_0 >= |g|` and `n >= N_q(B_0,L,t)`). Then `q` violates all-input soundness on some truth `S_k in C_506` with `|S_k| -> infinity`.

The proof builds a family `S_k` of primitive singleton-fibre truths with read laws converging to `q_g` at rate `O(1/|S_k|)`; no work budget is used. [Middle-band-certified-audit §3](middle-band-certified-audit-506.md) applies it to the composition's interval home classes: `R2` unconditionally (audited `W_band`), `R0` and `R4` by explicit simple truths (`A^{L-1}C`, a binary de Bruijn cycle), and `R1`/`R3` modulo the random-word existence repair. Hence **Definition 3.1 is unsatisfiable in every regime** in which a branch is complete on a qualifying simple truth.

### 3.2 The verifier Definition V and the promise interface Definition P

**Definition V (certificate verifier).** For every integer `u >= 3`, `VERIFY_u` is a fixed deterministic predicate on `(C, Y_1..Y_n, L)` with worst-case `O(nL)` word-RAM work, and it is part of the branch interface: a branch `q` run at exponent `u` returns either `ABSTAIN` or a pair `(g,C)` with `VERIFY_u(C, Y_1..Y_n, L) = accept`. Such a pair is called *verified*. **No soundness is assumed of `VERIFY_u`**: acceptance does not by itself imply that `g` is a rotation of the truth. The only guarantee against a wrong verified output is the branch's (P-sound) clause below. Making `VERIFY_u` stricter makes (P-sound) easier and (P-complete) harder; the theorem needs both.

**Definition P (promise-certified branch).** A branch `q = (H_q, N_q, out_q)`, with `out_q` in worst-case `O(nL)` word-RAM work and using `VERIFY_u`, is *promise-certified* with constants `C_0 >= 1` and `c_q` if:

* **(P-complete)** for every `S in H_q`, every `B >= |S|`, every integer `u >= 3`, and every `n >= N_q(B,L,u)` with `N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q` returns a verified certificate for a rotation of `S` with probability at least `1 - 2^-u`;
* **(P-sound)** for every `L >= 2`, every `B >= L`, every `S in C_506` with `|S| <= B`, every integer `u >= 3`, and every `n >= C_0 N*(B,L,2^-u)`, `Pr[ out_q returns a verified (g,C) with g not a rotation of S ] <= 2^-u`.

`H_q` is the *promise class* (home class), a subset of `C_506`. (P-sound) quantifies over all truths `<= B`, including truths outside `H_q`; it is strongest at `B = |S|` because `N*` is nondecreasing in `B`. All probabilities are over the reads `Y ~ q_S^{tensor n}` and the branch's coins.

**The full-home-class condition.** Theorem 3.1'' is conditional on (P-complete) on the *full* `H_q`, not on a subclass, and on (P-sound) for every branch. If only a subclass `H_q^0 ⊊ H_q` is proved correct, then a truth in `H_q \ H_q^0` is outside every proved home class, and the selector has no proved error bound on it: a wrong verified word, if produced, is returned silently. §5.2 makes this explicit with a concrete verifier failure.

### 3.3 The selector `X3'`

**Proposition X3'** ([middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §4.2, with `VERIFY_u`). Let `F` be a finite family of promise-certified branches, `k = |F|`, run each at exponent `u = t+s` with `t >= 3` and `2^s >= k+1`. Suppose the truth `S` lies in `H_{q*}` for some `q* in F`, `|S| <= B`, `n >= N_{q*}(B,L,u)` and `n >= C_0 N*(B,L,2^-u)` for every `q in F` (`C_0 = max_q C_{0,q}`). Then the first-verified-certificate selector, using `VERIFY_u`, outputs a rotation of `S` with probability at least `1-2^-t`, in `O(knL) = O(nL)` work.

*Proof.* The selector errs only if (i) some branch returns a verified wrong word, or (ii) the designated `q*` fails to return a verified rotation. By (P-sound) at the true `(S,B,n,u)`, each branch's event (i) has probability at most `2^-u`; the union is `k 2^-u`. By (P-complete), (ii) has probability at most `2^-u`. Total `(k+1)2^-u <= 2^-t` because `2^s >= k+1` and `u >= t+s`. The selector's work is one call and one verification per branch. ∎

## 4. The obligations `X1'`-`X10'`

Each branch obligation has the same four parts: promise class `H_q`; read count `N_q(B,L,u) <= c_q N*(B,L,2^-u)`; error bounds (P-complete) and (P-sound); work `O(nL)` worst-case word-RAM. `X1'`-`X5'` are lemmas about the dispatch and the yardstick.

### X1'. Dispatch at the integer exponent

**Statement.** Let `G >= 1`, `t >= 3`, `ti = ceil(max(3,t))` and `U = max{u in [0,n+L+1] : G u^4 ti <= nL}` (`U = 0` if the set is empty). Then:

1. for every `B >= L`, if `n >= G B^4 ti / L` then `U >= B`;
2. if `B > L` and `n >= G B^4 ti/L` then `U >= L`;
3. under the promise `n >= C N*(B,L,delta)` with `C c_B >= (4/3) G` (`c_B` from `X5(2)`), if `B > L` then `U >= B`; hence `U < L` implies `B = L` and `h = L`;
4. if `U >= L`, every branch with `N_q(B,L,u) <= G' U^4 ti/L` for `G' <= G` is affordable at `n`.

**Status: PROVED** (arithmetic). Items 1-3 are [selector-composition-506.md](selector-composition-506.md) Theorem 3.2 and Corollary 3.3 re-derived in [coverage-selector-audit-506.md](coverage-selector-audit-506.md) §6.1, with the integer-exponent repair of [composition-audit-506.md](composition-audit-506.md) §2.1.

*Proof.* (1) `nL >= G B^4 ti`, so `B` belongs to the set defining `U`; and `B <= n+L+1` since `n >= G B^4 ti/L >= B^4/L >= B` for `B >= L >= 2` and `G >= 1`, `ti >= 3`. Hence `U >= B`.

(2) is (1) with `B > L`.

(3) By `X5(2)`, `n >= C N* >= C c_B B^4 t/L >= (4/3) G B^4 t/L >= G B^4 ti/L` because `ti <= (4/3)t` (`X2'(a)`). Then `U >= B` by (1). If `U < L` and `B > L`, this is a contradiction, so `B = L`, and `h <= B = L` with `h >= L` gives `h = L`.

(4) `G' U^4 ti <= G U^4 ti <= nL` by definition of `U`, so `N_q <= G' U^4 ti/L <= n`. ∎

**The `4/3` factor is real.** The counterexample of [composition-audit-506.md](composition-audit-506.md) §2.1: `L = 2`, `B = 3`, `G = 1`, `t = 31/10`, `ti = 4`, `n = 126`. Then `n = 126 >= G B^4 t/L = 125.55`, but `G B^4 ti = 324 > nL = 252`, so `U_ti = 2 < B = 3` while `U_t = 3`. The repair is the constant condition `C c_B >= (4/3)G` of item 3, or computing `U` with `floor(t)` saturated at 3 instead of `ti`.

**Regime.** All `B >= L`, all `t >= 3`. No reads are touched; no error.

### X2'. Confidence conversion, union bound and `N*` stability

**Statement.**

(a) For `t >= 3`, `ti = ceil(t)`: `2^-ti <= 2^-t` and `ti <= t+1 <= (4/3)t`.

(b) With `k` branches and one designated branch, all at exponent `u = ti+s` with `2^s >= k+1`: `(k+1) 2^-u <= 2^-t`. For `k <= 16`, `s <= 5`, `u <= t+6`, `u/t <= 3`, and `5^{ceil((u-t)/2)} <= 5^3 = 125`.

(c) For every `s' >= 0`, `N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)`, uniformly in `B,L`.

**Status: PROVED** (elementary; (b) is [selector-composition-506.md](selector-composition-506.md) Lemma 4.1, audited; (c) is [composition-506.md](composition-506.md) `X2(c)`, re-derived in [composition-audit-506.md](composition-audit-506.md) §2.2).

*Proof.* (a) `ceil(t) >= t` and `ceil(t) <= t+1`; `t+1 <= (4/3)t` iff `1 <= t/3`, i.e. `t >= 3`.

(b) `(k+1)2^-(t+s) <= 2^-t` iff `k+1 <= 2^s`. `k <= 16` gives `k+1 <= 17 <= 32 = 2^5`, so `s <= 5`. `u <= t+1+5 = t+6`, and `t >= 3` gives `(t+6)/t <= 3`. `u-t <= 6` gives `ceil((u-t)/2) <= 3`.

(c) Take five independent runs of an optimal estimator at `N*(B,L,t)` reads and majority-vote the rotation classes. The majority is wrong only if at least three runs are wrong, so its error is at most `binom(5,3) 2^{-3t} = 10 * 2^{-3t} <= 2^{-(t+2)}` for `t >= 3` (`10 <= 2^{2t-2}`). Hence `N*(B,L,t+2) <= 5 N*(B,L,t)`; iterate `ceil(s'/2)` times and use monotonicity of `N*` in the exponent for odd `s'`. ∎

*Remark.* `N*` is an infimum; all uses take an estimator at `N* + eta` and let `eta -> 0`. No constant changes.

### X3'. Promise selector

This is Proposition X3' of §3.3. **Status: PROVED** from Definition P and Definition V.

### X4. Regime partition

**Statement.** For every `L >= 2`, the five sets

```
R0 = {h : h = L}
R1 = {h : L < h < 6L/5}
R2 = {h : 6L/5 <= h < K}
R3 = {h : K <= h < K4}
R4 = {h : K4 <= h}
```

partition `{h : h >= L}`. Boundary conventions: `h = 6L/5` (when an integer) is in `R2` if `6L/5 < K`, and in `R3` if `6L/5 = K` (this happens at `L = 5`, where `K = 6`); `h = K` is in `R3`; `h = K4` is in `R4`. Also `L < 6L/5 <= K < K4`, and `K4 >= 64K`.

**Status: PROVED.** `K >= 6L/5 > L` is [selector-composition-506.md](selector-composition-506.md) Lemma 3.1 (audited in [coverage-selector-audit-506.md](coverage-selector-audit-506.md) §3); `K4 >= 64K > K` is by definition. The partition follows from the ordering. Finite check: `verify_506_composition3.py` block [A] checks the ordering and every boundary for `L = 2..300`.

**Regime.** All `L >= 2`; independent of `B`, `delta`.

### X5. Yardstick `N*`

**Statement.** For `t = log2(1/delta)`:

1. `N*(B,L,delta)` is nondecreasing in `B`;
2. `N*(B,L,delta) >= c_B B^4 t/L` for every `B > L`, with absolute `c_B > 0`;
3. `10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)` for every `L >= 2`;
4. hence `N*(B,L,delta) >= c_= L(t+ln L)` for every `B >= L`, and with `b = ceil(log2 L)`, `L(t+b) <= 3L(t+ln L) <= (3/c_=) N*(B,L,delta)`.

**Status: PROVED for items 1-4 as stated:**

* item 2: [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7, audited; the adjacent lower bound is kernel-checked for finite-support `Feasible5` comparators in [noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md) (packaged `Nstar5_lower` is conditional on an existence proof, as [noisy5-lean-review-506.md](noisy5-lean-review-506.md) records);
* item 3: [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §0, audited PASS for the single-strand oriented read law in [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md) §0; the `ln L` term of the lower bound is now also kernel-checked in the statistical Fano layer ([noisy5-statistical-fano-506.md](noisy5-statistical-fano-506.md), review PASS in [noisy5-statistical-fano-review-506.md](noisy5-statistical-fano-review-506.md)) and the two-defect combined lower bound is reviewed in [noisy5-two-defect-lower-review-506.md](noisy5-two-defect-lower-review-506.md);
* items 1 and 4: immediate from the definitions and `2^b < 2L <= L^2` (so `b < 2 log2 L < 3 ln L`).

The uniform-in-`L` upper bound `N*(B,L,delta) <= C B^4 t/L` for `B > L` (item 5) is **OPEN** ([nstar-scale-506.md](nstar-scale-506.md) §5); it is not needed by this reduction, because a branch at `c B^4 t/L` is compared against the *lower* bound (§5.3). The pair-separation route to that upper bound is only partly proved; see §6.2 and §6.3.

### X6'. Promise-certified dense branch (`R4`)

**Statement.** There are constants `c_6`, `C_{0,6}` and a length-blind randomized `out_6` with `H_6 = {S in C_506 : |S| >= K4}`, worst-case `O(nL)` word-RAM work, such that for every `u >= 3`:

* `N_6(B,L,u) <= c_6 N*(B,L,2^-u)` for every `B >= |S|` (automatically `B > L` on `H_6`);
* (P-complete) for every `S in H_6`, `B >= |S|`, `n >= N_6(B,L,u)`: `out_6` returns a verified certificate for a rotation of `S` with probability `>= 1-2^-u`;
* (P-sound) for every `S in C_506` with `|S| <= B`, `n >= C_{0,6} N*(B,L,2^-u)`: `out_6` returns a verified `(g,C)` with `g` not a rotation of `S` with probability `<= 2^-u`.

### X7'. Promise-certified dense-intermediate branch (`R3`)

Same template with `H_7 = {S in C_506 : K <= |S| < K4}`, constants `c_7, C_{0,7}`, algorithm `out_7`, `O(nL)` work.

### X8'. Promise-certified middle-band branch (`R2`)

Same template with `H_8 = {S in C_506 : 6L/5 <= |S| < K}`, constants `c_8, C_{0,8}`, algorithm `out_8`, `O(nL)` work.

### X9'. Promise-certified near-full branch (`R1`)

Same template with `H_9 = {S in C_506 : L < |S| < 6L/5}`, constants `c_9, C_{0,9}`, algorithm `out_9`, `O(nL)` work.

### X10'. Promise-certified full-read branch (`R0`)

Same template with `H_10 = {S in C_506 : |S| = L}`, constants `c_10, C_{0,10}`, algorithm `out_10`, `O(nL)` work. At `B = L` the read count is compared with the sharp scale `N*(L,L,delta) = Theta(L(t+ln L))`. On `RES \ H_R1` the 9-mer-singleton part `H_T` is closed (audited with repairs), the remainder is the words with a repeated 9-mer, and spectrum-only methods cannot close `RES \ H_R1`. On the three-`C` part of the middle piece, the bounded-gap subfamily `H_bnd` is closed (audited with repairs), with the remainder as stated in [x10-cand3-506.md](x10-cand3-506.md).

### 4.6 The removed sparse calls (repair of the composition2 schedule)

The composition2 schedule also called `BOUNDEDDEFECT(...)` and `SPARSELAG(...)` whenever `U >= L`. No obligation in `X6'`-`X10'` covers them: their home classes were never defined as subsets of `C_506` ("sparse classes, any `h`" is not a length-defined promise class), their (P-sound)/(P-complete) clauses were unstated, and their constants `c_q, C_{0,q}` did not enter `C`. The selector's union bound charges every scheduled call, so they cannot be left unaccounted.

This note **removes both calls**. Nothing is lost for Theorem 3.1'': the five home classes `H_6`-`H_10` partition `{h >= L}` (`X4`), so every `S in C_506` is covered by one of the five remaining families. The sparse subclasses those calls were meant to serve remain recorded in the `X9'`/`X10'` statuses of §6.4 (separated, bounded-ambiguity, filtered-spectrum, sparse-lag subclasses).

*Alternative not taken:* add obligations `X9a'`/`X9b'` with explicit `H_q ⊆ C_506`, scales `N_q <= c_q N*`, both error clauses and `O(nL)` work, and count them in `k`. That is a larger change, and the source notes do not supply the home classes or the scales, so it would be an interface with empty content.

## 5. The composition theorem

### 5.1 Theorem 3.1''

**Theorem 3.1'' (promise composition, repaired).** Suppose `X1'`, `X2'`, `X4` and `X5` (items 1-4) hold, and suppose `X6'`-`X10'` hold on their full home classes: a finite family `F` of promise-certified branches with home classes `H_q` and constants `c_q`, `C_{0,q}`, such that for every `L >= 2` and every `S in C_506` there is `q* in F` with `S in H_{q*}`, and `k = |F| <= 16` counts every scheduled call. Let `s = ceil(log2(k+1)) <= 5`, `u = ti+s`, and choose an absolute

```
C >= max{ 1, 10^8, 125 C_{0,q}, 125 c_q for every q in F,
          (4/3) G / c_B,  4 G_= / c_= }.
```

Then the estimator `A` of §2 satisfies the target `T` with this `C`: for every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every `S in C_506` with `|S| <= B`, and every `n >= C N*(B,L,delta)`,

```
Pr[ A is not a rotation of S ] <= delta,
```

in worst-case `O(nL)` word-RAM work.

**The hypothesis is the full home class.** The conclusion holds only under `X6'`-`X10'` as stated, i.e. (P-complete) on the whole `H_q` and (P-sound) for every branch. With a branch proved correct only on a subclass, the theorem does not apply to truths outside it; see Remark 3.3''.

*Proof.*

*Parameters.* `t = log2(1/delta) >= 3`, `ti = ceil(t)`, and by `X2'(a)` `t <= ti <= (4/3)t`. `u = ti+s <= t+6`. Work is §2.4, `O(nL)`.

*Guard inactivity (Lemma G).* If `B > L`, then by `X5(2)` `N* >= c_B B^4 t/L >= c_B L^3 t`; with `C c_B >= (4/3)G >= 4/3`, `L >= 2` and `t >= 3`,
`n >= C N* >= (4/3)L^3 t >= max(L,t)`.
If `B = L`, then by `X5(3)` `N* >= 10^{-8} L(t+ln L)`; with `C >= 10^8`,
`n >= L(t+ln L) >= max(L,t)`.
So `t <= n` and `n >= L`: both guards of §2.2 are inactive. Also `N* > 0` by the same lower bounds, so `n >= 1` and the `n = 0` case is vacuous at the promise.

*Fix* `L, B, delta, S` with `h = |S| <= B` and `n >= C N*(B,L,delta)`. Let `q*` be a branch with `S in H_{q*}`, supplied by the covering hypothesis.

*Scheduling.* Two cases.

(i) `B = L`. Then `h = L`, so `S in H_10`. By `X5(4)`,
`L(t+b) <= (3/c_=) N*(B,L,t)`. With `L(ti+b) <= (4/3)L(t+b)` (from `ti <= t+1` and `t >= 3`; `3ti <= 4t+b` since `3 <= t+b`),

```
G_= L(ti+b) <= G_= (4/3) L(t+b) <= (4 G_= / c_=) N* <= n
```

because `C c_= >= 4 G_=`. Hence `FULLREAD` is scheduled.

(ii) `B > L`. By `X1'(3)` (which uses `C c_B >= (4/3)G`), `U >= B >= h`.
If `h >= K4` then `U >= K4`, so `DENSEPREFIX` is scheduled. If `K <= h < K4` then `U >= K`, so `MONOTONELAP` is scheduled. If `6L/5 <= h < K` or `L < h < 6L/5`, then `U >= L`, so `MIDDLEBAND` and `NEARFULL` are scheduled. If `h = L`, the `B = L` argument (i) applies to `FULLREAD` because `N*(B,L,t) >= N*(L,L,t)` (`X5` item 1), and `X10'`'s branch is scheduled.

In every case the branch `q*` whose home class contains `S` is in `F`.

*Read count.* By `X2'(c)` with `s' = u-t <= 6`,

```
N_{q*}(B,L,u) <= c_{q*} N*(B,L,2^-u)
               <= c_{q*} 5^{ceil((u-t)/2)} N*(B,L,t)
               <= 125 c_{q*} N*(B,L,t) <= n,
```

since `C >= 125 c_{q*}` and `n >= C N*`.

*Soundness hypotheses.* For every scheduled `q`, again by `X2'(c)`,

```
C_0 N*(B,L,2^-u) <= 125 C_0 N*(B,L,t) <= C N*(B,L,t) <= n,
```

with `C_0 = max_q C_{0,q}` and `C >= 125 C_{0,q}`. So (P-sound) applies to every scheduled `q` at the true `(S,B,u,n)`, and (P-complete) applies to `q*`.

*Error.* Let `E_q` be "branch `q` returns a `VERIFY_u`-verified word not a rotation of `S`", and `E_*` be "`q*` returns no verified rotation". Then `Pr[E_q] <= 2^-u` by (P-sound), `Pr[E_*] <= 2^-u` by (P-complete). On the complement of all these events the selector returns a rotation of `S`: the first certificate `VERIFY_u` accepts is either `q*`'s rotation or an earlier one, which is not wrong. By `X2'(b)`,

```
Pr[error] <= (k+1) 2^-u <= 2^-t = delta.
```

∎

**Corollary 3.2''.** `T` follows from `X1'`-`X10'` (with `X1'`-`X5'` as proved lemmas). Since `X6'`-`X10'` are not proved in general, this note proves no milestone.

### 5.2 Remark 3.3'' (what the theorem is not; silent mis-decoding)

The theorem is not a new estimator, not a lower bound, and not a claim that any subclass already composes into the target. It does not say that promise-certified branches exist: (P-sound) is open for every branch (§6).

Moreover, **promise-soundness is only a conditional guarantee**. It gives the target when each branch's (P-sound) and (P-complete) hold on its full home class. If a branch is correct only on a subclass `H_q^0` and (P-sound) is unproved, then a truth `S in H_q \ H_q^0` can be mis-decoded silently: the selector has no error bound outside the proved class and returns the first certificate that `VERIFY_u` accepts. With today's branches this is not merely hypothetical: **no branch has a proved (P-sound) clause, and every (P-complete) clause is proved only on a subclass (or, for `X6'`, on its full class but without (P-sound))**.

*Concrete mechanism.* The only candidate verifier on record is the score self-check of [middle-band-certified-branch-506.md](middle-band-certified-branch-506.md) Proposition 5.4, which accepts a candidate `g` when `|T - E_{q_g}s_g| <= 1/8`, `T = (1/n) sum_i log q_g(Y_i)`. Its score-separation hypothesis is **false** for close pairs ([middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §6.3): at `L = 3`, `B = 200`, the class truth `S_B = A^{B-2}C` and the non-rotation candidate `g_B = A^{B-1}C` satisfy `KL(q_S||q_g) < 10^{-6}` and mean gap `E_{q_g}s_g - E_{q_S}s_g = 2.67 x 10^{-4} < 1/8` (rigorous finite bracket in `verify_506_composition3.py` block [K]), so the test accepts the wrong candidate with probability tending to `1`. Both words are primitive with singleton `L`-spectrum fibre. A branch emitting `g_B` on `S_B` (which the audited notes do not rule out outside `(D)+(A)-(E)`) together with this verifier would therefore produce a silently accepted wrong output. This is a concrete verifier failure; it is not a claim that a present branch does emit `g_B`.

### 5.3 Proposition 5.1'' (the theorem does not need cross-length (US))

**(US)** is the statement `KL(q_S||q_T) >= c L/B^4` for an absolute `c > 0`, uniformly over class pairs `L <= h < h' <= B` (and its same-length analogue).

**Proposition 5.1''.** The proof of Theorem 3.1'' uses no pairwise separation statement, and in particular no cross-length `(US)`. It uses only:

* `X5(1)` monotonicity of `N*` in `B` (the `h = L`, `B > L` sub-case);
* `X5(2)` the lower bound `N* >= c_B B^4 t/L` for `B > L` (through `X1'(3)`);
* `X5(3)`-`X5(4)` the `B = L` sandwich and `N* >= c_= L(t+ln L)` (through the `FULLREAD` gate, the guard lemma and `X5(4)`).

*Proof.* Inspect the uses of `X5` in §5.1: the guard lemma (items 2 and 3), the scheduling case (i) (items 3-4 and 1) and case (ii) (`X1'(3)`, i.e. item 2 and item 1 when `h = L`). The read-count and soundness steps use `X2'(c)` only. No step uses `N* <= C B^4 t/L` (`X5` item 5) and no step compares two read laws. ∎

*Why (US) would not even give item 5.* A per-pair bound `KL >= cL/B^4` controls a single pair at `n ~ B^4 t/(cL)` reads, but `X5(5)` quantifies over all truths `|S| <= B`, of which there are about `4^B`. A union bound over them loses a factor `B` in the exponent, requiring `n ~ (t+B) B^4/L`, not `B^4 t/L`. So even a full proof of `(US)` would not by itself prove the uniform upper bound; item 5 needs more (a global packing or a direct estimator at the sharp scale). The theorem uses the *lower* bound because that is the direction in which a branch at scale `c B^4 t/L` is compared with `N*`.

## 6. Status of each obligation

### 6.1 Summary table

Status of the *promise* obligation first; the status under the old Definition 3.1 interface is in the last column, where it differs. A dagger marks a row that mentions an **UNAUDITED** branch note; those are context only and are not counted as proved.

| Obligation | Promise class `H_q` | Read count | Work | (P-complete) | (P-sound) | Old Def. 3.1 |
|---|---|---|---|---|---|---|
| `X1'` dispatch | all | exact arithmetic | `O(L^2+log n)` | n/a | n/a | PROVED |
| `X2'` conversion | all | n/a | `O(1)` | n/a | n/a | PROVED |
| `X3'` selector | any finite family | as branches | `O(knL)` | n/a | n/a | PROVED |
| `X4` partition | all | n/a | `O(1)` | n/a | n/a | PROVED |
| `X5` yardstick | all | `N*` itself | n/a | items 1-4 PROVED | n/a | item 5 (uniform upper) OPEN |
| `X6'` | `h >= K4` | `c_6 N*` | `O(nL)` | PROVED on `H_6` (P17) | OPEN | REFUTED for large `L` |
| `X7'` | `K <= h < K4` | `c_7 N*` | `O(nL)` | `h`-correct on `(D)+(A)-(E)`; verified form OPEN; general `H_7` OPEN | OPEN | REFUTED mod. R2 |
| `X8'` | `6L/5 <= h < K` | `c_8 N*` | `O(nL)` | `h`-correct on `W_band`; verified form OPEN; residual OPEN | OPEN | REFUTED (`L >= 400`) |
| `X9'` | `L < h < 6L/5` | `c_9 N*` | `O(nL)` | `h`-correct on subclasses; verified form OPEN; all of `R1` OPEN | OPEN | REFUTED mod. R2 |
| `X10'` | `h = L` | `c_10 N*` | `O(nL)` | `H_R1` closed on the slice (audited); elsewhere `h`-correct on subclasses, verified form OPEN† | guard half **supplied for all `|S| > L` for the modified test `Psi_long`**: `h >= 2L` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new, audited PASS with repairs R-1..R-3 and verifier items V-1..V-2), `L < |S| < 2L` by [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L (after its audit repairs R-1..R-8); Theorem SG as stated for `Psi_U` remains OPEN because Lemma CV is refuted in [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md); `F12` composite promise-certified on `H_R1` with `Psi_long` in place of `Psi_U` (long note R-2; slice clauses audited); slice half OPEN on `(RES \ H_R1) u ((SUPERLIN \ COVER) \ (A_dag u H_R1)) u (NP1-home \ VC)` | REFUTED |

"REFUTED mod. R2" means: Theorem 3.3' applies once a simple truth exists in the interval; the existence is a sketched union bound in [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §3 (repair R2), not a full proof. "REFUTED" for `R0`/`R2`/`R4` is unconditional in that audit; the `R2` refutation is at `L >= 400`, where `W_band` is nonempty, which suffices to refute the universal statement.

### 6.2 Yardstick-route status (not needed by Theorem 3.1'')

These rows update `(F1)`/`(F2)` of [composition2-promise-506.md](composition2-promise-506.md). The last two are unaudited context and are not used.

| Route | Status | Source |
|---|---|---|
| same-length `(US)`: `KL >= 8 lambda^4 L/B^4` for every `k*` | **PROVED** (audited) | nstar6 Theorem + [nstar6-audit-506.md](nstar6-audit-506.md) |
| cross-length, non-proportional (`k* = 1`): `KL >= 2 lambda^2/(h^2 h'^2)` | PROVED | nstar3/nstar5, audited |
| cross-length, proportional `k* = 2`: `KL >= 8 lambda^4 g^2/(h^2h'^2)` | PROVED | nstar5, audited |
| cross-length, proportional `k* >= 2`: `KL >= 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2h'^2)` | **PROVED** (audited, Theorem 1 PASS) | [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) + [nstar7-audit-506.md](nstar7-audit-506.md) |
| `g = 3`, `d = (2,1)` structure: `k* = 3`, `||D_3||_1 >= 4/(3ab)` | PROVED with repairs (equal 2-window laws, `L >= 3`, `a | c1(S)`, `b | c1(T)`) | nstar7 Theorem 2 + audit §3 |
| cross-length `(US)` uniformly in `L` | **OPEN**; no counterexample found | nstar7 §6; `nstar8-cross-length-us-506.md` (unaudited) §8 |
| strongest unconditional cross-length bound, Lemma A (BEST structure), Theorem 2/3/4, spread subclass | **UNAUDITED** | `nstar8-cross-length-us-506.md` at `d7b5f6e` |
| `B = L` dispatch: R1 rigidity certificate, `(H)` alignment coverage, exact covered class | **UNAUDITED** | `full-read-dispatch-506.md` at `6ff8e42` |

### 6.3 Corrections to the previous findings

**(F1) Corrected: same-length separation is proved for all `k*`.** [nstar4-audit-506.md](nstar4-audit-506.md) §1.2 found the convexity bridge of nstar4 Theorem A invalid for `k* >= 3`. [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md), audited with no FAIL in [nstar6-audit-506.md](nstar6-audit-506.md), proves without any convexity step: for `D = p_S - p_T` and `m` the first non-zero marginal order, `KL(q_S||q_T) >= (1/2)(4 lambda^2)^m/h^2`. Since `4 lambda^2 = 784/225 > 1`, `m >= 2` (equal compositions, i.e. `k* >= 2`) gives `KL >= 8 lambda^4/h^2 = (307328/50625)/h^2 >= 8 lambda^4 L/B^4`. The audit's corrections: `k* >= 2` already suffices, and the comparison with the `k* = L` family in nstar6 §5 is reversed (the upper bound is larger), without changing that family's non-counterexample conclusion. The statement "OPEN for `k* >= 3`" is superseded.

**(F2) Corrected: the cross-length proportional bound is upgraded.** nstar7 Theorem 1, audited PASS, proves
`KL >= 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2h'^2)` for proportional pairs with `k* >= 2`, improving the audited `2 (28/31)^{2L} g^2/(h^2h'^2)` by the factor `4 lambda^4 (28/31)^{2k*-4-2L} >= 4 lambda^4 (28/31)^{-4} ~= 4.56`. Theorem 2 (`g = 3`, `d = (2,1)`) is proved with the audits' repairs. `(US)` stays **OPEN** for cross-length pairs; the normalized bound misses every pair with `L > (32 lambda^4/c)(28/31)^{2k*-4}` (`L > 19.8/c` at `k* = 3`). The sum-of-triples variance obstruction is a method obstruction on the clustered family; its random-sign/Azuma remarks are heuristics, not proofs.

**(F3) The `bldecode4` dispatch failure.** [alignability-split-audit-506.md](alignability-split-audit-506.md) §5 verdict `D1 FAIL`: the `B = L` algorithm runs the Eulerian decoder only when every vertex has out-degree 1, but claims coverage of the 9-mer-rigid class. The witness `S = A^{L-1}C` (`L >= 10`) is 9-mer rigid (the verifier enumerates Eulerian circuits for `L = 10..14` and finds one rotation class) yet has out-degree `L-8 >= 2` at `A^8`, so it is sent to the alignment branch where `(H)` fails. The corrected coverage is `(H)` union the out-degree-1 class, with error `<= 3 delta` under the sum hypothesis (repair `D2`), and the exact uncovered set is `{W_max > L/10} cap {out-degree != 1}` plus guard aborts (`D3 FAIL` as stated). This is a `B = L` route bearing on `X10'`; it is not a certified branch.

**(F4) Proposition 5.4 fails as a usable interface.** [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §6 records four independent failures of the score self-check: the range bound `q_g(y) <= 1/h_g` is false (exact counterexample `q_{A^{99}C}(AAA) = 166421/200000 > 1/100`); the step `n >= C c_B B^4 t/L >= L^3 t` drops `c_B`; the `B = L` case is not covered by the Hoeffding exponent; and the expectation `E_{q_g}s_g` is not shown computable in `O(h_g L)`. Moreover the score-separation hypothesis is false for close pairs (§5.2), so the threshold test accepts the wrong candidate. `(O3)` and `|g| <= B` remain assumed and open.

### 6.4 Per-obligation status

**`X1'`. PROVED** (all truths, arithmetic). Sources: [selector-composition-506.md](selector-composition-506.md) Theorem 3.2, Corollary 3.3; [coverage-selector-audit-506.md](coverage-selector-audit-506.md) §6.1; the `ti` repair from [composition-audit-506.md](composition-audit-506.md) §2.1. The dispatch's `U < L => B = L` certificate is sound only under the competitive promise.

**`X2'`. PROVED** (all truths, arithmetic). [composition-audit-506.md](composition-audit-506.md) §2.2.

**`X3'`. PROVED** from Definitions P and V, [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §4.2.

**`X4`. PROVED** (all `L`), [selector-composition-506.md](selector-composition-506.md) Lemma 3.1, audited.

**`X5`. PROVED for items 1-4** as cited in §4. The uniform `B > L` upper bound (item 5) is **OPEN** and not needed (§5.3). The `(US)` route to it now has the statuses of §6.2.

**`X6'` (dense, `R4`).** (P-complete) **PROVED ON `H_6`**: the note covering all of `H_6 = {h >= K4}` is the projected dense prefix [projected-dense-prefix-506.md](projected-dense-prefix-506.md) §1 (coverage row P17, audited at `9dcdd1f`, conditional on the audited `#550`/`#551`), because its proved condition `h^4 >= D K L` matches `K4`'s definition; [dense-certified-prefix-506.md](dense-certified-prefix-506.md) §1 (P16, audited at `00e2dad`) proves the strictly stronger `h^4 >= D K^2` and is not the covering one. The scale is `c_6 N*` by the dense-regime `N*` comparison of P16/P17, with `B > L` automatic on `H_6`. (P-sound) **OPEN**: no argument bounds spurious verification on non-dense truths. Under Definition 3.1 the branch is **REFUTED for all large `L`** by Theorem 3.3' applied to the binary de Bruijn cycle of order `L-1`.

**`X7'` (dense intermediate, `R3`).** `h`-correct **ON THE SUBCLASS** `(D)+(A)-(E)` of [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) §1: deterministic, length-blind, `h`-correct at `n >= C_Q h^4 t/L` in `O_Q(nL+L)`, two independent audits PASS. It supplies no verified certificate, so the verified form is **OPEN**; general `H_7` is **OPEN**; (P-sound) is **OPEN**. Since `B > L` on `R3`, `X5(2)` gives `c_7 = C_Q/c_B`. Under Definition 3.1: **REFUTED modulo the R2 existence repair**.

**`X8'` (middle band, `R2`).** `h`-correct **ON `W_band`**: `L >= 400`, `6L/5 <= h < K`, `WinSep(2/5-1/L)`, read scale `192 B^4 t/L` (so `c_8 = 192/c_B`), `O(nL)` work ([middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md) Theorem 6.1, audited PASS with repairs in [middle-band3-audit-506.md](middle-band3-audit-506.md); length narrowing on `(C1)` is [middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) Theorem 2.1, audited in [middle-band4-audit-506.md](middle-band4-audit-506.md)). The verified form is **OPEN**; the residual `R = {not WinSep, not (C), not (A)}` is **OPEN**; (P-sound) is **OPEN**; the score route is `(F4)`. Under Definition 3.1: **REFUTED** (unconditional at `L >= 400`).

**`X9'` (near-full, `R1`).** `h`-correct **ON SUBCLASSES**: `(A)` with `Q <= 6` at `O_Q(L(t+b))` (`B=L`) / `O_Q(L^3 t)` (`B>L`) ([bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md), audited); separated `D >= 2k+5a_h` ([separated-length-certificate-506.md](separated-length-certificate-506.md), audited); `(C)` ([filtered-spectrum-506.md](filtered-spectrum-506.md), **unaudited**); degree-`r <= 3` unique marker in `3h < 4L` ([gap-elimination-markers-506.md](gap-elimination-markers-506.md), audited); candidate lists under partial rotation ambiguity ([partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md), audited). These are `O(L^3 t) <= c B^4 t/L` scales for `B > L`, so `c_9` exists on the union. The verified form is **OPEN**; no branch covers all of `R1` ([coverage-map-506.md](coverage-map-506.md) §4.2(c)); (P-sound) is **OPEN**. Under Definition 3.1: **REFUTED modulo R2**.

**`X10'` (`h = L`).** `h`-correct **ON SUBCLASSES**:

* the `O(nL)` `k`-mer decoder at `n = ceil(14000 L(t+ln L))`, `k = min(9,L)`, which decodes every primitive truth when `L <= 9` and every `k`-mer-rigid truth for any `L`, with `O(L)` words of space ([linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Theorem A, audited PASS `A1`-`A5` in [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md) §0). Since `14000 <= 15000` and `N* >= 10^{-8}L(t+ln L)`, one may take `c_10 = 1.4 x 10^{12}`. Theorem B (audited PASS `B1`-`B2`) shows no fixed-width `k`-mer spectrum determines every primitive truth (`k = 9`, `L = 30`), an obstruction to that method only;
* bounded rotation ambiguity ([bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md), audited, P5);
* separated `D^2 >= 64Lb` ([separated-alignment-506.md](separated-alignment-506.md), audited, P7);
* band separation and bounded ambiguity ([separated-length-certificate-506.md](separated-length-certificate-506.md), [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md), audited, P9/P10);
* `(C)` ([filtered-spectrum-506.md](filtered-spectrum-506.md), **unaudited**, P12);
* the alignability split under `(H)` and the sum hypothesis at `O(nL)` (the `bldecode4` route, `(F3)`), not a certified branch;
* the two-defect family in `O(nL log L)` (runtime misses), pair-class decoding conditional on a polynomial pair lister, and pinning for block words ([sparse-dense-audit-506.md](sparse-dense-audit-506.md) §2, [pair-class-decoder-506.md](pair-class-decoder-506.md) Theorem 6.1, [pinning-autocorrelation-506.md](pinning-autocorrelation-506.md) Theorem 3.3, all audited); these are supporting results, not `O(nL)` `X10'` branches.

* **`H_R1` (new, audited):** `H_R1` closed on the slice (audited): the tag-12 `R1mult` Euler branch of [x10-decoder-506.md](x10-decoder-506.md) is `(P-complete)` on `H_R1` at `c_R1 = 3x10^12` and slice `(P-sound)` at `C0 = 3x10^12`, `O(nL)` on every input ([x10-decoder-506.md](x10-decoder-506.md) Theorems R12-C/R12-S/V12, independently audited PASS with repairs R-1 to R-4 at `2f7a4fd8`). `F12` composite promise-certified on `H_R1`: conditional on the strong guard `Theorem SG` (audited PASS with repairs R-1..R-6 at the time, but **now OPEN**: Lemma CV is refuted in [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md); on `L < |S| < 2L` its `(L,2L)` part is restored for `Psi_U'` by [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L), `out12 /\ Psi_U` would be fully promise-certified on `H_R1` with `C0 <= 2^208` and `c <= 2^56`, `O(nL)` ([x10-decoder-506.md](x10-decoder-506.md) Theorem F12); the `Psi_U` half is open. Open remainder: `(RES \ H_R1) u ((SUPERLIN \ COVER) \ (A_dag u H_R1)) u (NP1-home \ VC)` ([x10-decoder-506.md](x10-decoder-506.md) Section 6.2).

Apart from the `H_R1` branch, every one of these is `h`-correct without an `O(nL)` certificate accepted by a fixed `VERIFY_u`, so the verified form is **OPEN** even on the listed subclasses. Several scales are `O(L(t+b))` at `B = L`, which is `<= c N*` only via `X5(4)` (`t+b <= 3(t+ln L)`). No `O(nL)` decoder is known for all primitive length-`L` words; the target at `B=L` is sharp, so the missing piece is an `O(nL)` algorithm at that scale, not a better sample scale. (P-sound) is **OPEN** on the slice `B = L`; its guard half (the `|S| > L` truths) is now supplied for [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)'s modified test `Psi_long` (new, audited) for `h >= 2L`, together with Theorem SG-2L for `L < |S| < 2L`; the earlier route via [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) Theorem SG for `Psi_U` is **OPEN** because Lemma CV is refuted ([lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)), so `X10'` needs both halves: `(P-complete)` on the full `H_10` plus `(P-sound)` on the slice (a slice-sound certificate verifier is sufficient, not necessary); after the `H_R1` branch above, that decoder half is open exactly on the remainder `(RES \ H_R1) u ((SUPERLIN \ COVER) \ (A_dag u H_R1)) u (NP1-home \ VC)`. On the `NP1-home` piece, `(P-complete)` on `NP1-home \ VC` is closed by the audited folding amplification (`c_q = 3.15 x 10^11`), the slice `(P-sound)` certificate there remains open (ALIGN/NOBIAS), and the 9-mer spectrum cannot separate the two open pieces jointly (certified pair `S`, `S'` with `D(S) = D(S')`, `[S] != [S']`; a joint obstruction only, not a word-RAM lower bound). Under Definition 3.1: **REFUTED unconditionally** by the simple truth `A^{L-1}C`.

† **UNAUDITED context for `X10'`:** `full-read-dispatch-506.md` on `research/506-s49-bldisp-20261211` at `6ff8e42` proposes a `B=L` dispatch with an R1 rigidity certificate and alignment coverage of `(H)` for `L >= 100`, claiming the exact covered class `{R1} ∪ {L >= 100, (H)}` and a promise-certified Euler branch. It is not audited; it is not counted in any status above, and its alignment branch is not (P-sound).

## 7. The remaining open obligations

### 7.1 The smallest set

Within the architecture of §2, milestone 2 (the analytical form `T`) is finished exactly when each of the five branch obligations is promise-certified on its full home class and covers its regime:

```
{ X6', X7', X8', X9', X10' }.
```

This set is sufficient by Theorem 3.1'' and minimal for the architecture: the five home classes are disjoint and their union is `{h >= L}` by `X4`; no proved branch covers two of them. If a single promise-certified branch covering several adjacent regimes were constructed, the set would shrink, but none is known.

A single generic `O(nL)` promise-sound self-check (a certificate verifier that no scheduled branch can fool) would discharge the (P-sound) half of all five at once. That decomposition `{P-sound self-check} ∪ {P-complete on each of R0..R4}` is a useful heuristic, not a proven decomposition: a generic self-check still needs a per-regime acceptance (verifier-completeness) proof. The honest count is five branch obligations, each with two halves.

### 7.2 What each needs

Ordered by the recommended work order (interface repairs are already done here). "Smallest first" is by the remaining gap, not by regime width.

| Order | Obligation | Proved now | What it needs |
|---|---|---|---|
| 0 | interface | this note | nothing further for the interface itself; audits of this note |
| 1 | shared (P-sound) | nothing | an `O(nL)` certificate self-check with a proved `B`-scaled separation lemma (e.g. spectrum-count goodness-of-fit at the candidate length, or a two-sided comparison against a computable reference law); dispose of `(O3)` and `|g| <= B` |
| 2 | `X10'` (`R0`) | `h`-correct on the subclasses of §6.4 | an `O(nL)` decoder for all primitive length-`L` words at `n = Theta(L(t+ln L))`, an `O(nL)` certificate for it accepted by `VERIFY_u`, and (P-sound) on the slice `B = L` (the `|S| > L` guard half is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) for `h >= 2L` plus [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L for `L < |S| < 2L`; the earlier `Psi_U` route via Theorem SG stayed **OPEN** after the Lemma CV refutation) |
| 3 | `X8'` (`R2`) | `h`-correct on `W_band`, `L >= 400` | a correct `O(nL)` branch on the residual `{not WinSep, not (C), not (A)}`, a certificate, and (P-sound) |
| 4 | `X7'` (`R3`) | `h`-correct on `(D)+(A)-(E)` | a correct general `R3` branch first (none exists for all of `H_7`), then a certificate and (P-sound) |
| 5 | `X9'` (`R1`) | `h`-correct on several subclasses | a branch covering all of `R1` (none exists), a certificate, and (P-sound) |
| 6 | `X6'` (`R4`) | (P-complete) on all of `H_6` (P17) | only (P-sound) and the verifier; falls out if item 1 is proved generically |

The order is the audit's: interface first, then the shared self-check, then `X10'`/`X8'` (audited `O(nL)` positives exist), then `X7'` (no correct general branch), then `X9'`, then `X6'`'s (P-sound), whose placement is moot if the shared self-check is proved.

### 7.3 Is a linear-time obstruction plausible?

"Plausible" means: do the known obstructions suggest that no `O(nL)` algorithm can do the job, in which case the owner's fallback (fastest achievable superlinear) would apply? This is a judgement, not a theorem; no general linear-time lower bound is proved anywhere below.

* **`X6'` (P-sound only).** No. The branch already runs in `O(nL)`; the missing piece is statistical soundness, not time. Exact `L`-mer counting per read is `O(L)`, so an `O(nL)` self-check is available in principle. A linear-time obstruction is **not plausible**; a *statistical* obstruction (cross-regime false certificates) is the real risk.
* **`X7'` (general `R3`).** No. The monotone-lap certificate is already `O_Q(nL+L)` on its subclass, and the regime interpolates between the middle band and the dense regime, both of which have `O(nL)` positives. **Not plausible**; the open part is structural/sample-scale.
* **`X8'` (residual `R2`).** No. The `WinSep` branch is `O(nL)` and the clustering route is `O(nL)`. The failed score self-check `(F4)` is a statistical failure, not a time obstruction. **Not plausible**.
* **`X9'` (general `R1`).** No. Several audited subclasses run in `O(nL)`; the band has width `L/5` and no known hard family. **Not plausible**.
* **`X10'` (`B=L` core).** **Plausible for the known routes, not proved for the problem.** The sharp pair front end needs all `L` lag correlations and costs `O(nL log L)` by FFT; under the standard word-RAM convolution conjecture that route cannot be `O(nL)` ([linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) §5, labelled a conjecture in the audit `C4`). The fixed-width `k`-mer spectrum cannot determine every primitive truth (Theorem B). No `O(nL)` decoder for all primitive words is known. The unaudited `B=L` dispatch† certifies rigidity for the R1 structural class only, not for every truth. So an obstruction is plausible for every currently known `O(nL)` route, but no lower bound against arbitrary algorithms exists. This is the one obligation where the fallback might eventually be needed.

## 8. Finite verifier

`python3 docs/research/verify_506_composition3.py` checks, with exact integer and `Fraction` arithmetic (and rigorous rational brackets where a logarithm is load-bearing):

1. `[A]` the thresholds `K`, `K4`, their ordering, `K >= 6L/5`, and the regime partition with every boundary for `L = 2..300`; the widths of §7.2 for `L = 30`, `L = 100`;
2. `[B]` the dispatch at integer `ti`: the implication of `X1'(1)`, the `ti`/`t` counterexample `L=2, B=3, t=31/10, n=126`, and the `4/3` repair;
3. `[C]` the confidence arithmetic: `ceil(t) <= 4t/3`, the exact integer comparison `2^-ti <= 2^-t` (not a tautology), the `k+1` union bound for `k <= 16` with `s = ceil(log2(k+1)) <= 5`, `(t+6)/t <= 3`, and `5^3 = 125`;
4. `[D]` guard inactivity (Lemma G): with `c_B = 1/52500`, `c_= = 10^-8`, `G = G_= = 1`, `C = max{(4/3)G/c_B, 10^8}`, the inequalities `C c_B L^3 t >= L`, `C c_B L^3 t >= t`, `C 10^-8 L t >= L`, `C 10^-8 L t >= t` on a grid of `L >= 2`, `t >= 3` (using `t + ln L >= t` and `t >= 3`);
5. `[E]` the `X5` sample-scale comparisons: `2^b < 2L < L^2`, `B^4/L >= L^3`, `14000 <= 15000`, and `14000/10^{-8} = 1.4 x 10^{12}`;
6. `[F]` the dense/de Bruijn arithmetic `h >= 64K` and `h^4 >= 4^L K L` for `h = 4^{L-1}`, `L = 6..120`, and `2^{L-1} >= K4` for the range where it holds (finite evidence for the Definition 3.1 refutation);
7. `[G]` the nstar6 constants: `8 lambda^4 = 307328/50625`, `(1/2)(4 lambda^2)^m >= 8 lambda^4` for `2 <= m <= 60`, and `1/h^2 >= L/B^4` on a grid;
8. `[H]` the nstar7 constants: `lambda * 30/31 = 28/31`, the dominance factor `4 lambda^4 (28/31)^{-4} > 4`, `32 lambda^4 (28/31)^2 ~= 19.81`, and `8 lambda^4 (28/31)^2/9 ~= 0.550`;
9. `[I]` the `bldecode4` dispatch witness: `A^{L-1}C` is 9-mer rigid (Eulerian enumeration, `L = 10..13`) while `A^8` has out-degree `L-8 >= 2`;
10. `[J]` the Proposition 5.4 range counterexample `q_{A^{99}C}(AAA) = 166421/200000 > 1/100`;
11. `[K]` the silent-mis-decode witness of Remark 3.3'': `A^{198}C` and `A^{199}C` have singleton 3-spectrum fibres (Eulerian enumeration), and for `L = 3` the certified brackets give `KL(q_S||q_g) < 10^{-6}` and mean gap `< 1/8`;
12. `[L]` the constant bookkeeping of Theorem 3.1'' on sample constants;
13. `[M]` the `B=L` `L`-mer decoder finite instances: the `L`-mer multiset determines the rotation class for every DNA word with `L <= 5`;
14. `[N]` the `ln 2` repair: the composition2 alternating-series upper bound is below the new `atanh(1/3)` lower bound (so the old bracket excluded `ln 2`), and the new bracket lies inside `(0.693147, 0.693148)` with width `< 10^{-12}`.

It does not check the analytical proofs, the minimax statements, or the open branch lemmas. The computations are evidence for the finite instances only.

## 9. Ledger

**Question.** After the certified-branch obstruction and the independent audit of the promise composition note, what is the repaired composition `X1'-X10' => T` under Definition P with an explicit verifier, does it need cross-length `(US)`, what is each obligation's present status including nstar6/nstar7, and what is the smallest remaining open set?

**Result.** The reduction survives with the audit's interface repairs applied: `VERIFY_u` is defined at exponent `u` (Definition V); the unaccounted `BOUNDEDDEFECT`/`SPARSELAG` calls are removed; guard inactivity is proved (Lemma G, with the `10^8` term in `C`); the output-length claim is replaced by the branch work bound; every scheduled sub-branch is counted in `k`. Theorem 3.1'' is conditional and explicitly so: it gives `T` only if every branch obligation holds on its full home class, and with today's subclass branches silent mis-decoding is possible (Remark 3.3'', with the concrete score-test witness `A^{198}C`/`A^{199}C` at `L = 3`). The theorem does **not** need cross-length `(US)`; it uses only the lower-bound side of `X5` (items 1-4, in particular `X5(2)` and `X5(3)`; Proposition 5.1''). Same-length separation is now proved for all `k*` (nstar6, audited) and the cross-length proportional bound is nstar7 Theorem 1 (audited), with `(US)` still open cross-length. `X1'`-`X5'` are proved; `X6'`-`X10'` are proved only on the named subclasses, and every (P-sound) clause is open. The smallest open set is the five promise branches, with the P-sound half shared.

**Epistemic class.** Composition of analytical results. The promise selector and the composition theorem are proofs (re-derived here from the audited interface); the dispatch, union bound and partition are proofs building on audited notes; the branch statements are analytical results, audited or unaudited as marked, and none is proved in general. The `B=L` sharp `N*` and the `B>L` lower bound are audited analytical theorems (the latter with a kernel-checked companion), not Lean claims of this note. Finite checks are exact computations, not proofs. The nstar8 and bldisp branches are unaudited context.

**Assumptions.** The `#506` benchmark and scope lock; exactly `epsilon = 1/20`; single-strand oriented reads; `t >= 3`; the `k <= 16` design cap with every call enumerated; each branch's own design constants and structural hypotheses; the audited lower bounds of `X5`; Definition P with Definition V as the interface.

**Evidence.** The notes and audits listed in §0.2 at their stated commits; the proofs of §§3-5; `verify_506_composition3.py`.

**Failed approaches.** Definition 3.1 as the interface (refuted by Theorem 3.3' in every regime). The score self-check of Proposition 5.4 (range bound, `C c_B` step, `B=L` case, expectation computability, false separation; `(F4)` and §5.2). The four-entry tensor bound for `k* >= 3` cross-length pairs (superseded by nstar7 Theorem 1). The affinity bridge of nstar4 Theorem A (superseded by nstar6 for same length). The `bldecode4` dispatch as a cover of the rigid class (`(F3)`). Deriving dense-branch affordability from the lower bound `c_B B^4 t/L` (the dispatch's toy counterexample). Composing `h`-correct branches without a certificate ([selector-composition-506.md](selector-composition-506.md) Theorem 4.3). Scheduling branches with no obligation (the sparse calls). Assuming `(US)` gives `X5(5)` (the union bound over `4^B` truths).

**Recommended next packet.** Attack the shared (P-sound) obligation first: design an `O(nL)` certificate self-check with a proved `B`-scaled separation lemma (spectrum-count goodness-of-fit at the candidate length, or a two-sided comparison against a computable reference law), and dispose of `(O3)` and `|g| <= B`. In parallel, `X10'`/`X8'` have audited `O(nL)` positives and only need the self-check; `X7'` needs a correct general branch before any certificate. Audit this note before relying on it.

**Branch and commit.** `research/506-s49-compose3-20261211`; this note and `verify_506_composition3.py` are committed on it (see the branch history).
