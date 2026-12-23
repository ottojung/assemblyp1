# Tournament composition: the `(P-sound)` half of every branch can be replaced by a head-to-head likelihood test (#506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary); independently audited, PASS with repairs R-TC-1..R-TC-8 ([tournament-composition-506-review.md](tournament-composition-506-review.md)), repairs applied in place; not Lean-checked.** Session 51, 2026-12-23, branch `research/506-s51-tournament-20261223`, based on `origin/optimal-noisy` at `6e29c8ce`. No leaf label is changed, milestone 2 is not claimed, and nothing here is `O(nL)` except the branches themselves. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); class `C_506(L)`, yardstick `N*` and Definition P as in [composition3-promise-506.md](composition3-promise-506.md) §1.2 and §3.2; the `B`-known variant as in [knownb-506.md](knownb-506.md) §1.2.

## Plain-words summary

Today every piece of the planned method must also prove that it never gives a confident wrong answer on genomes outside its own range (the "soundness" half). Most of the open work is that half. This note shows a way around it: let each piece propose an answer from one half of the reads, then let the proposals compete two at a time on the other half, each pair judged by which proposal explains those reads better. If the true genome is among the proposals, it beats every other proposal, because a two-way contest is never harder than the full problem the yardstick measures. So the pieces only need to find the right answer on their own range. They need no certificate and no soundness proof. The price is speed: judging the contests exactly takes time proportional to reads times genome length, not reads alone. So this gives a polynomial-time method, not the straight-line one, and it isolates one clean speed question: compare two given candidate genomes on all the reads in straight-line time.

## 1. Setting

Fix `L >= 2`. For a circular word `g` of length `h >= L`, the law of one read is

```
P_g(y) = (1/h) * sum_{i in Z_h} prod_{j=0}^{L-1} K(g_{i+j}, y_j),   y in {A,C,G,T}^L,
K(a,a) = 19/20,  K(a,b) = 1/60 (a != b).
```

`P_g` depends only on `h` and the multiset `Spec_L(g)` of the `h` cyclic length-`L` windows of `g`. `C_B = { S in C_506(L) : |S| <= B }` and `N*(B,L,delta)` is the least `m` at which some randomized comparator (it may depend on `B, L, m, delta`) has supremum rotation error `<= delta` over `C_B` ([m2-plugin-506.md](m2-plugin-506.md) §1).

**Raw completeness.** A branch `q` with home class `H_q ⊆ C_506(L)` is *raw-complete* with constant `c_q` if for every `S in H_q`, `B >= |S|`, integer `u >= 3` and `n >= c_q N*(B,L,2^-u)`, its output (a word or "decline") is a rotation of `S` with probability at least `1 - 2^-u`, and it runs in worst-case `O(nL)` word-RAM work (repair R-TC-8). Every branch that is `(P-complete)` in Definition P is raw-complete with the same constant (drop the certificate). Raw completeness is **implied by** the "`h`-correct without a certificate" results that several merged notes prove on subclasses (for example E11, E14, and the `X9'` subclasses listed in [knownb-506.md](knownb-506.md) §3.1), after converting their explicit read counts to multiples of `N*` through the proved `X5` lower bounds (repair R-TC-3: `c_q = C/c_B` for `B >= h > L`, and the `X5(3)` scale at `h = L`); those results did not count under Definition P, and they count here.

## 2. Two lemmas

**Lemma 1 (two-point problems are no harder than the class).** [proved] Let `S, g in C_B` with `g` not a rotation of `S`, `0 < delta'' <= 1/8`, and `m >= N*(B,L,delta'')`. Let `Lambda_m(S,g) = sum_{r=1}^m log( P_S(Y_r) / P_g(Y_r) )`. Then

```
Pr_S[ Lambda_m(S,g) <= 0 ] <= 2 delta''.
```

*Proof.* Let `T` be a comparator with supremum error `<= delta''` over `C_B` at `m' = N*(B,L,delta'')` reads; by Lemma 1(a) of [m2-plugin-506.md](m2-plugin-506.md) one also exists at `m` reads (ignore extra reads). The binary test `phi = 1[T(Y) is a rotation of S]` has `Pr_S[phi = 0] <= delta''` and `Pr_g[phi = 1] <= delta''` (under `g`, an output that is a rotation of `S` is not a rotation of `g`). For any test, `Pr_S[phi=0] + Pr_g[phi=1] >= sum_y min(P_S^m(y), P_g^m(y))` (randomized tests included: the sum is an average of deterministic tests' sums). The test "declare not-`S` iff `P_S^m(y) <= P_g^m(y)`" attains exactly that minimum, with ties charged to `S`: `Pr_S[Lambda_m <= 0] + Pr_g[Lambda_m > 0] = sum_y min(P_S^m, P_g^m)`. Hence `Pr_S[Lambda_m <= 0] <= 2 delta''`. ∎

**Lemma 2 (membership in `C_506(L)` is decidable in polynomial time).** [proved] For a circular word `g` of length `h >= L`, primitivity takes `O(h)` time, and, for **primitive** `g` (checked first; repair R-TC-2: the criterion fails for `g = AAAA`, `L = 2`), the singleton-fibre condition holds iff

```
ec(G_g) = prod_{x} m_x!,
```

where `G_g` is the de Bruijn multigraph with one vertex per distinct `(L-1)`-window and one edge per cyclic `L`-window of `g` (multiplicity `m_x` for each distinct `L`-window `x`), and `ec` is the number of Eulerian circuits counted as cyclic edge sequences with edges distinguished. By the BEST theorem `ec(G) = t_w(G) prod_v (deg^+(v)-1)!`, with `t_w` a Laplacian minor determinant, so the test costs `poly(h)` exact arithmetic.

*Proof.* Every circular word `w` of length `h` with `Spec_L(w) = Spec_L(g)` (the fibre, rotation classes) traces an Eulerian circuit of `G_g` read through edge labels, and conversely every Eulerian circuit spells such a word. A distinguished-edge cyclic circuit determines its label word; a fixed fibre member `w` with rotation-symmetry order `sigma(w)` (`sigma = 1` iff `w` is primitive) is spelled by exactly `prod_x m_x! / sigma(w)` distinguished cyclic circuits (assign the `m_x` copies of each label to its `m_x` occurrences; rotations fixing `w` identify `sigma(w)` assignments). So `ec(G_g) = sum_{w in fibre} prod_x m_x! / sigma(w)`. The member `g` (primitive) contributes `prod m_x!`, every other member contributes a positive amount. ∎

At `h = L` the fibre condition is automatic (a cyclic word of length `L` is its own `L`-spectrum up to rotation).

## 3. The tournament composition

**Algorithm `TOUR_B`** (inputs `n`, `L`, `delta`, `B`, reads; a fixed finite family `F = (q_1..q_k)` of raw-complete branches whose home classes cover `C_506(L)`).

1. Split the reads: the first `n_1 = floor(n/2)` and the last `n_2 = n - n_1`.
2. Run every branch on the first half (with `u = ti + 1`, `ti = ceil(max(3, log2(1/delta)))`); collect the outputs. Keep a candidate `g` only if `L <= |g| <= B` and `g in C_506(L)` (Lemma 2). Reduce to one representative per rotation class. Call the survivors `G` (`|G| <= k`).
3. On the second half compute `Lambda(g,g') = sum_{r} log(P_g(Y_r)/P_{g'}(Y_r))` for all ordered pairs in `G`.
4. Output the `g in G` with `Lambda(g,g') > 0` for every other `g' in G`, if there is one; otherwise output `A^L`.

At most one `g` can satisfy step 4, since `Lambda(g,g') = -Lambda(g',g)`.

**Theorem TC.** [proved] For every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, `S in C_B`, and every

```
n >= 2 max( max_q c_q * 9 N*(B,L,delta),  3^{2 + ceil(log2 k)} N*(B,L,delta) ) + 1,
```

`TOUR_B` outputs a rotation of `S` with probability at least `1 - delta`.

*Proof.* Let `q*` be a branch with `S in H_{q*}`. With `u = ti + 1`, `delta/4 <= 2^-u <= delta/2 <= 1/16`, and `N*(B,L,2^-u) <= N*(B,L,delta/4) <= 9 N*(B,L,delta)` by Lemma 1(c) and two applications of Lemma 2 of [m2-plugin-506.md](m2-plugin-506.md) (repair R-TC-1; the first version used the monotonicity in the wrong direction). So `n_1 >= c_{q*} N*(B,L,2^-u)` and the event `E` "`q*` outputs a rotation of `S`" has probability at least `1 - delta/2`. On `E`, `S in G` because `S in C_B`. Condition on the first half; the second half is independent of it, so `G` is fixed and every `g in G` other than `S` is in `C_B` and not a rotation of `S`. Put `delta'' = delta/(4k) <= 1/8`. Iterating Lemma 2 of m2-plugin `2 + ceil(log2 k)` times, `N*(B,L,delta'') <= 3^{2+ceil(log2 k)} N*(B,L,delta) <= n_2`. By Lemma 1, each of the at most `k-1` other candidates has `Pr_S[Lambda(S,g) <= 0] <= 2 delta''`, so with probability at least `1 - 2(k-1)delta'' >= 1 - delta/2`, `S` beats every other candidate and is output. ∎

**Running time.** [proved] Step 2 is `k` branch calls, `O(nL)` each, plus `k` membership tests, `poly(B)`. Step 3 evaluates `P_g(y)` (a positive rational) for every candidate on every second-half read directly from the definition, `O(k n B L)` rational operations, and decides each sign exactly by comparing the two positive rationals `prod_r P_g(Y_r)` and `prod_r P_{g'}(Y_r)`; over all ordered pairs this is `O(k^2 n B L)` rational operations on numbers of polynomially many bits (repair R-TC-4). So the whole algorithm runs in time polynomial in `n`, `B` and `L`. It is **not** `O(nL)`.

**Remark (constants).** With the merged design cap `k <= 16`, `3^{2+4} = 729`. With the merged branch envelope `c_q <= 1.4 x 10^13` ([knownb-506.md](knownb-506.md) §4.1), Theorem TC gives `C <= 2 x 9 x 1.4 x 10^13 + 1 < 3 x 10^14` (raw constants after R-TC-1; a branch's `c_q` can only drop when its certificate is not required).

## 4. What this changes, and what it does not

1. **`(P-sound)` is not needed in polynomial time.** [proved, Theorem TC] With `B` known, the statistical target with `C < 3 x 10^14` holds in polynomial time as soon as the home classes of raw-complete branches cover `C_506(L)`. Every `(P-sound)` obligation (all of O5, all of O7, the `(P-sound)` halves of `X7'`-`X9'`, and the `X10'` guard half `E20` for `|S| > L`; repair R-TC-7), every certificate, `VERIFY_u` and Definition V drop out of this version.
2. **What stays open for this version.** [judgement on the record] Raw completeness on all of `C_506(L)`: `X7'` on `Res400`, `X8'` on `R2 \ (W_band u H_gamma3)`, `X9'` on `R1` minus its `h`-correct subclasses, `X10'` on the decoder remainder (O4), each as a correctness statement only.
3. **Length-blind.** [proved, conditional] Combining Theorem TC with Proposition R of m2-plugin needs a two-sided computable proxy for `N*`, i.e. `X5(5)` (O8, OPEN): the step `B_hat = max{B : K' N~(B) <= n}` gives `B <= B_hat` from the proved half, and `n_2 >= N*(B_hat, ...)` needs the open upper half. Composition3 avoids `X5(5)` by using `(P-sound)`; the tournament trades one for the other. With `TOUR_B`, Proposition R's item (b) holds in polynomial time, so the length-blind polynomial-time version is conditional on `X5(5)` alone (repair R-TC-7).
4. **The two speed questions this isolates.** [open] (a) *Fast pairwise likelihood* (pinned by repair R-TC-6). Input: `n`, `L`, reads `Y_1..Y_n`, and two words `g, g'` with `L <= |g|, |g'| <= B`, both in `C_506(L)`. Model: word-RAM with words of `Theta(log(nL+2))` bits; cost `O(nL + |g| + |g'|)` worst case. Output: either the exact strict sign of `Lambda(g,g')` with ties charged against the first word, or any two-sided test `phi` with `Pr_g[phi = 0] + Pr_{g'}[phi = 1] <= C' (sum_y min(P_g^m, P_{g'}^m))` at `m = n/C''` reads, for absolute `C', C''`, which is all Theorem TC uses. (b) *Fast membership* (repair R-TC-5): the `C_506(L)` test of Lemma 2 is `poly(B)`; under `n >= C N*` the `X5(2)` bound gives `B = O((nL)^{1/4})`, which does not by itself make a schoolbook Laplacian determinant `O(nL)`, so an `O(nL)` membership test (or a tournament that does not need one) is a second open question. With (a) and (b), `TOUR_B` itself is `O(nL)` and the `B`-known milestone-2 target reduces to raw completeness alone. The direct evaluation in (a) is `O(nBL)`; the difficulty is reads whose plausible positions are many, as in repeats. [heuristic] Only reads that fall near a place where `g` and `g'` differ change `Lambda`, which is the structure a fast method could exploit.

## 5. Finite verifier

[verify_506_tournament_composition.py](verify_506_tournament_composition.py) (standard library only, exact `Fraction`s) checks:

* **[A] Lemma 1's two-test inequality** on random small distribution pairs, exhaustively over all deterministic tests on supports of size `<= 8`: every test's error sum is at least `sum min(P,Q)`, and the likelihood-ratio test with ties charged to the first hypothesis attains it.
* **[B] Lemma 2 against brute force:** for every circular word over `{A,C,G,T}` of length `h <= 7` and every `2 <= L <= h`, the BEST-theorem count equals `sum_{w in fibre} prod m_x!/sigma(w)` computed by enumerating the fibre, and the criterion `ec = prod m_x!` agrees with "fibre is a single rotation class" for every primitive word.
* **[C] read laws** at `L <= 3`, `h <= 4`: `P_g` sums to `1` and depends only on `(h, Spec_L(g))`.
* **[D] the constants** of Theorem TC: the union bound `2(k-1) delta/(4k) <= delta/2`, `3^{2+ceil(log2 k)}` for `k = 1..16`, and the Remark's bound.

## Ledger

**Question:** Can the `(P-sound)` obligations of the composition be avoided?

**Result:** Yes in polynomial time, with `B` known: Theorem TC replaces certificates and `(P-sound)` by a pairwise likelihood tournament on fresh reads, so only raw completeness on a cover of `C_506(L)` remains; `C < 3 x 10^14` with the merged constants (after audit repair R-TC-1). Length-blindness then needs `X5(5)`. The `O(nL)` version reduces to two open speed questions, fast pairwise likelihood and fast membership (§4.4).

**Epistemic class:** proved (Lemmas 1-2, Theorem TC, running time); judgement in §4 items 2-3 about which merged results transfer; open item §4.4. Not audited.

**Assumptions:** the scope lock; `N*`, `C_506(L)` and Definition P as merged; the comparator in `N*` may be randomized; exact rational arithmetic in step 3.

**Evidence:** proofs above; the finite verifier.

**Failed approaches:** none tried in this note. A one-candidate goodness-of-fit check was already ruled out (composition3 §5.2); the tournament differs because it never calibrates a single candidate, it only compares two.

**Recommended next packet:** an independent audit of this note; then attack fast pairwise likelihood (§4.4), first at `B = L`, where every read is a noisy rotation and `Lambda(g,g')` changes only through rotations of `g` and `g'` that differ near the read.
