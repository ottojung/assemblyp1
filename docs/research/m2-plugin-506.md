# The statistical target of M2 holds for an unrestricted estimator (plug-in on the budget)

**Date:** 2026-12-23
**Branch:** research/506-s51-plugin-20261223, based on origin/optimal-noisy
**Scope:** exactly epsilon = 1/20 symmetric substitution; truths `S in C_506(L)` (primitive circular DNA words with singleton own-length L-spectrum fibre, `|S| >= L >= 2`, branching allowed); `n` iid uniform-start oriented reads of common length `L`; the estimator receives `n`, `L`, the confidence input and the reads, never `|S|` or `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8` (gap map §1, statement `T`, without its runtime clause).

## Plain-words summary

The merged statistical-core note says that even a slow 5% method is not known to exist. That is not right. A short argument gives one: from the number of reads, work out the longest genome length the reads are enough for, then run the best possible decision rule for genomes up to that length. This rule is correct whenever the competitor (who is told the length bound) is, up to a factor of 3 in the number of reads. The rule is extremely slow, so it does not settle milestone 2. It shows that the open problems are all about speed and certification, not about whether the information is there.

## 1. Definitions used (as in the merged record)

`C_B = { S in C_506(L) : |S| <= B }`. For `0 < delta <= 1/8`, `N*(B,L,delta)` is the least `m` such that some randomized comparator `T` (it may depend on `B, L, m, delta`; no computation bound) satisfies `sup_{S in C_B} Pr_S[ T(Y_1..Y_m) is not a rotation of S ] <= delta`; `N* = infinity` if there is no such `m`. This is the yardstick of the gap map (§1) and of composition3 §X5. The confidence input is `s = ceil(log2(1/delta))` as in the clean milestone (clean-operational-minimax-506.md, "Operational model"); write `delta_s = 2^(-s)`, so `delta/2 < delta_s <= delta` and `s >= 3`.

## 2. Three elementary lemmas

**Lemma 1 (monotonicity).** [proved] (a) If a comparator achieves error `<= delta` at `m` reads, one achieves it at every `m' >= m` (ignore the extra reads). (b) `N*(B,L,delta) <= N*(B',L,delta)` for `B <= B'` (since `C_B ⊆ C_B'`). (c) `N*(B,L,delta) <= N*(B,L,delta')` for `delta' <= delta`.

**Lemma 2 (confidence halving costs a factor 3).** [proved] For `0 < delta <= 1/8`, `N*(B,L,delta/2) <= 3 N*(B,L,delta)`.

*Proof.* If `m = N*(B,L,delta)` is infinite there is nothing to prove. Otherwise let `T` attain error `<= delta` at `m` reads. Given `3m` reads, split them into three blocks of `m` consecutive reads; the blocks are independent and each is an iid sample of size `m` from the same law. Run `T` on each block with independent internal randomness, giving `W_1, W_2, W_3`. Output a `W_i` whose rotation class contains at least two of the three outputs, and `W_1` if there is none. If at least two outputs are rotations of `S`, they share the rotation class of `S`, no other class can hold two of three outputs, and the output is a rotation of `S`. So the error is at most `Pr[at least two blocks wrong] <= 3 delta^2 <= 3 delta/8 < delta/2` by independence and `delta <= 1/8`. ∎

**Lemma 3 (the budget bounds the length).** [proved, from the Lean-verified clean milestone] For fixed `L` and `delta`, `N*(B,L,delta) -> infinity` as `B -> infinity`. Hence for every `n` the set `{ B >= L : N*(B,L,delta) <= n }` is finite.

*Proof.* Write `N*_0` for the clean (epsilon = 0) yardstick over the same class. Any epsilon = 1/20 comparator gives a clean comparator with the same error at the same `m`: apply the symmetric substitution channel to each base of the clean reads with fresh randomness, which produces exactly the epsilon = 1/20 read law, then run the noisy comparator. So `N*_0(B,L,delta) <= N*(B,L,delta)`. The clean milestone (PR #531, clean-operational-minimax-506.md, "Exact statement") proves `N*_0 >= F log(1/delta)/24` with `F = B^2(B-L)/L` for `B > L`, which tends to infinity. ∎

## 3. The plug-in estimator and the theorem

**Estimator `A`.** Input `n, L, s` and the reads. Let `delta_s = 2^(-s)`. If no `B >= L` has `N*(B,L,delta_s) <= n`, output a fixed word. Otherwise let `B_hat` be the largest such `B` (it exists by Lemma 3) and output `T_hat(Y_1..Y_n)`, where `T_hat` is a randomized comparator with supremum error `<= delta_s` over `C_{B_hat}` at `n` reads (it exists by the definition of `N*` and Lemma 1(a)).

**Theorem P (statistical target, unrestricted running time).** [proved] For every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every `S in C_506(L)` with `|S| <= B`, and every `n >= 3 N*(B,L,delta)`,

```
Pr[ A(n, L, ceil(log2(1/delta)), Y_1..Y_n) is not a rotation of S ] <= delta.
```

So the length-blind `A` satisfies `N_A <= 3 N*(B,L,delta)` uniformly in `B >= L`, `L >= 2` and `0 < delta <= 1/8`.

*Proof.* Let `delta_s` be as above, so `delta/2 < delta_s <= delta`. By Lemma 1(c) and Lemma 2, `N*(B,L,delta_s) <= N*(B,L,delta/2) <= 3 N*(B,L,delta) <= n`. So `B` is in the set of Lemma 3, the set is non-empty, `B_hat` is defined and `B <= B_hat`. Hence `S in C_B ⊆ C_{B_hat}`, and `T_hat` errs with probability at most `delta_s <= delta` on `S`. ∎

**Computability.** [proved] For a fixed `(B, L, m, delta_s)` the class `C_B` and the read space are finite, all read probabilities are rational (epsilon = 1/20, uniform starts), and the existence of a randomized comparator with supremum error `<= delta_s` is the feasibility of a finite linear program with rational data; a feasible point is a comparator. So `N*(B,L,delta_s)` (by search in `m`, using Lemma 1(a) and Lemma 3 to stop the search over `B`) and `T_hat` are computable, and `A` is a computable randomized algorithm. Its running time is astronomically superlinear; Theorem P says nothing about the `O(nL)` clause.

**Randomization.** Statement `T` allows a randomized estimator (gap map §1), so Theorem P is in the form `T` needs except for the runtime clause. A deterministic version is not claimed here.

## 4. Consequences for the merged record (proposed corrections; no other note edited)

1. **m2-stat-core-506.md §1 and §4** state "Result: NO. The merged notes do not prove the statistical target with unbounded running time" and "The statistical target with unbounded running time is NOT KNOWN to be achievable". With Theorem P this is false as a statement about the target; it is true only as "the composition3 route does not yet deliver it". Proposed correction: replace the headline by "YES with an unrestricted (exponential-time) estimator, by Theorem P (m2-plugin-506.md); what is open is the `O(nL)` clause, which composition3 reduces to `X7'`-`X10'`."
2. **m2-stat-core-506.md §3** classifies O3 and O5 as STATISTICAL ("would remain even with unbounded running time"). By Theorem P no difficulty of the target survives with unbounded running time, so the right class for O3 and O5 is ALGORITHMIC or INTERFACE (their blockers are missing proofs about structured `O(nL)` branch procedures and their certificates). [judgement on the class; the theorem behind it is proved]
3. **Route.** [judgement] The milestone is a question about computation only: is there an `O(nL)` procedure that matches Theorem P up to a constant factor? Under the owner's fallback clause, any obstruction must therefore be a lower bound on running time at this statistical target; a statistical lower bound cannot be the obstruction.

## 5. A reduction that the plug-in suggests (for the `O(nL)` clause)

**Proposition R.** [proved] Suppose (a) there are an absolute `K >= 1` and a function `N~(B,L,s)` with `N*(B,L,2^(-s)) <= N~(B,L,s) <= K N*(B,L,2^(-s))`, nondecreasing in `B`, such that `B_hat = max{ B >= L : K' N~(B,L,s) <= n }` (or "none") is computable in `O(nL + L)` word operations; and (b) there are an absolute `K' >= 1` and, for each `B`, a randomized algorithm `A_B` (receiving `B`, `n`, `L`, `s`, reads) running in `O(nL + L)` word operations, uniformly in `B`, with error `<= 2^(-s)` on every `S in C_B` whenever `n >= K' N*(B,L,2^(-s))`. Then the length-blind algorithm "compute `B_hat`; output `A_{B_hat}`" runs in `O(nL + L)` and satisfies `N_A <= 3 K K' N*(B,L,delta)` for all `B >= L`, `0 < delta <= 1/8`.

*Proof.* As for Theorem P: if `n >= 3KK' N*(B,L,delta)` then `K' N~(B,L,s) <= K K' N*(B,L,delta_s) <= 3 K K' N*(B,L,delta) <= n`, so `B <= B_hat`, and `n >= K' N~(B_hat,L,s) >= K' N*(B_hat,L,delta_s)`, so `A_{B_hat}` errs with probability at most `delta_s <= delta` on `S in C_{B_hat}`. ∎

Item (a) is a two-sided bound on `N*` of explicit form. At `B = L` it is X5(3)-X5(4) (PROVED-AUDITED, E07). For `B > L` the lower half is X5(2) (PROVED-AUDITED) and the upper half is exactly the uniform upper bound X5(5) (OPEN, gap map E08, leaf O8, currently marked "not on the critical path"). Item (b) is the known-length-bound problem in `O(nL)`, which is the content of the branch obligations; Proposition R does not make (b) easier and does not remove the (P-sound) issue, because `A_{B_hat}` must still handle every length `h <= B_hat` without knowing `h`. [judgement] Its use is that it isolates the only length-blindness cost (a factor `3K`) and shows that O8 becomes critical for any route that passes through a known-bound algorithm instead of composition3's Proposition 5.1''.

## Ledger

**Question:** Is the M2 statistical target achievable by some length-blind estimator when running time is unrestricted?

**Result:** Yes. Theorem P: the plug-in estimator `A` (largest length bound the budget pays for, then a minimax comparator for that bound) has `N_A <= 3 N*(B,L,delta)` uniformly in `L >= 2`, `B >= L`, `0 < delta <= 1/8`; it is computable and randomized; its running time is not `O(nL)`. Proposition R reduces the `O(nL)` version to an explicit two-sided bound on `N*` (X5(2) with X5(5), and E07 at `B = L`) plus a known-bound `O(nL)` algorithm.

**Epistemic class:** proved (Lemmas 1-3, Theorem P, computability, Proposition R); Lemma 3 imports the Lean-verified clean lower bound of PR #531; classification changes and route statements in §4-§5 are judgement. No leaf closed, M2 not claimed, no Lean, scope lock unchanged.

**Assumptions:** the yardstick `N*` and statement `T` exactly as in the gap map §1 and composition3 §X5; the confidence input `s = ceil(log2(1/delta))` of the clean milestone; randomized estimators allowed (as in `T`).

**Evidence:** the proofs above; [verify_506_m2_plugin.py](verify_506_m2_plugin.py) checks the exact arithmetic used (Lemma 2's `3 delta^2 <= delta/2` on `(0, 1/8]`, `delta/2 < 2^(-ceil(log2(1/delta))) <= delta` on a dyadic and non-dyadic grid, `s >= 3`, and the composition of factors in Theorem P and Proposition R) and that the epsilon = 1/20 single-base channel is a probability matrix (it is used in Lemma 3 only as a channel one can apply oneself).

**Failed approaches:** none tried; the obstruction recorded in m2-stat-core §2 is an obstruction to the composition3 route, not to the target.

**Recommended next packet:** an independent audit of this note (in particular Lemma 3's simulation step and the reading of `N*` and of the confidence input), then, if it passes, record the correction in the gap map and re-rank O8 for any route through Proposition R.
