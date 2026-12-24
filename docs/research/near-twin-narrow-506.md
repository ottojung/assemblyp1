# Near-twins at `B > L`: never same-length, only for `B L > 1.4 x 10^8`, and gone when reads are short (#506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary); independently audited, PASS with repairs R-NT-1..R-NT-9 ([near-twin-narrow-506-review.md](near-twin-narrow-506-review.md), audit checker [verify_506_near_twin_narrow_audit.py](verify_506_near_twin_narrow_audit.py)), repairs applied in place; not Lean-checked.** Session 51, 2026-12-24, branch `research/506-s51-neartwin-20261224`, based on `origin/optimal-noisy` at `53eaa334`. It narrows the open item of [tournament-bgl-506.md](tournament-bgl-506.md) §5 (exact contests against near-twins). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Plain-words summary.** The fast tournament for genomes longer than one read stays slow only when the true genome has a "near-twin": another allowed genome whose reads look almost the same. This note shows three things. Two allowed genomes of the same length are never near-twins. Near-twins of different lengths can exist only when the genome size limit times the read length is above about 140 million. And when reads are short compared with the size limit (about `1.5 log2 B + 11` letters or fewer), every read can be looked up in a precomputed table, so every contest is fast and the whole run takes straight-line time in the worst case, for every true genome. A simple time limit also makes the old fast tournament straight-line time in every case when the true genome has no near-twin. What is left open is a true genome with a near-twin of a different length, together with long reads.

## 1. Setting

As in [tournament-bgl-506.md](tournament-bgl-506.md) §1: `B > L` known, truths in `C_B` (the members of `C_506(L)` of length between `L` and `B`), `t = log2(1/delta) >= 3`, `k <= 16` raw-complete branches, `lambda = 14/15`, and the promise `n >= C N* >= C c_B B^4 t/L` (`X5(2)`). For a circular word `w` of length `h >= L`, `c_w(x)` is the number of starts whose cyclic `L`-window is `x`, `p_w = c_w/h` its window law, and `q_w = K^{tensor L} p_w` its read law. `D_B` is the Bhattacharyya distance and `TV` the total-variation distance. A near-twin of `S` is a `g in C_B`, not a rotation of `S`, with `D_B(q_S, q_g) < kappa L/B^3`, `kappa = 18.08/(C c_B)` (`3.16 x 10^-9` at `C = 3 x 10^14`).

## 2. Every pair of the class is separated by `1/lcm(h, h')`

**Lemma D (members have distinct window laws).** [proved] If `S in C_506(L)`, then `gcd_x c_S(x) = 1`. If `S, g in C_506(L)` and `g` is not a rotation of `S`, then `p_S != p_g`.

*Proof.* Let `d = gcd c_S >= 2`. The de Bruijn multigraph of `c_S/d` is balanced and connected (same support), so it has an Eulerian circuit; it spells a circular word `w_0` of length `h/d`, and `w_0^d` has cyclic window counts `c_S`. So `w_0^d` lies in the fibre of `S`; it is not primitive, hence not a rotation of the primitive `S`, and the fibre is not a singleton, a contradiction. Now suppose `p_S = p_g` with lengths `h <= h'`. Then `c_g = (h'/h) c_S`, and since `gcd c_S = 1` and `c_g` is integral, `r = h'/h` is an integer. If `r = 1` the spectra agree, so `g` is in the singleton fibre of `S`, a rotation of `S`. If `r >= 2`, `S^r` has counts `c_g`, so it lies in the fibre of `g`, is not primitive, and the fibre of `g` is not a singleton, a contradiction. ∎

**Lemma S (separation of any two members).** [proved] For `S, g in C_506(L)` of lengths `h, h'`, `g` not a rotation of `S`:

```
TV(q_S, q_g) >= lambda / lcm(h, h'),     D_B(q_S, q_g) >= lambda^2 / (2 lcm(h, h')^2) = (98/225) / lcm(h, h')^2.
```

*Proof.* `D = p_S - p_g` is non-zero (Lemma D) with total mass zero, so `m = min{|J| : J nonempty, D_J != 0}` exists and `m >= 1`. Lemmas 1 and 2 of [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) use only these two facts, not equal lengths: `D_J` has support at least `2^m` and `(q_S)_J - (q_g)_J = K^{tensor m} D_J = lambda^m D_J` for `|J| = m`. Every entry of `D_J` is `a/h - b/h'` with integers `a, b`, a multiple of `1/lcm(h, h')`. So, by data processing for the `J`-marginal, `TV(q_S, q_g) >= (1/2) lambda^m ||D_J||_1 >= (1/2)(2 lambda)^m / lcm >= lambda/lcm`, since `2 lambda > 1`. Finally `TV <= sqrt(1 - BC^2)` (Le Cam), so `D_B = -ln BC >= -(1/2) ln(1 - TV^2) >= TV^2/2`. ∎

**Corollary 1 (same-length competitors are never near-twins).** [proved] If `|g| = |S| = h <= B`, then `D_B >= (98/225)/h^2 >= (98/225)/B^2 > kappa/B^2 >= kappa L/B^3`. This is the transfer suggested in repair R-BG-9 of [tournament-bgl-506-review.md](tournament-bgl-506-review.md), now for every `h >= L`.

**Corollary 2 (near-twins need a large `B L`).** [proved] A near-twin `g` of `S` has `|g| != |S|`, `lcm(|S|, |g|) > sqrt(98 B^3/(225 kappa L))`, and, since `lcm <= B^2`, `B L > (98/225)/kappa`. With `kappa` computed at `C = 3 x 10^14` that is `B L > 1.377 x 10^8` (a smaller constant `C` gives a larger `kappa` and a smaller threshold); below it, under the promise, `TOUR2_B` of [tournament-bgl-506.md](tournament-bgl-506.md) is `O(nL)` with probability at least `1 - delta` for every truth, and Corollary 3 makes that worst case (repair R-NT-1).

**Corollary 3 (time-capped `TOUR2_B`).** [proved] Let `TOUR2'_B` be `TOUR2_B` with its exact phase aborted after `K nL` word operations (output `A^L`), for a fixed constant `K` covering the other phases. It costs `O(nL)` in the worst case. For a truth without a near-twin, correctness in [tournament-bgl-506.md](tournament-bgl-506.md) Theorem TOUR2 item 2 uses only the events `E` and E4, on which the exact phase never runs, so `TOUR2'_B` is correct with probability at least `1 - delta`. In particular, when `B L <= 1.377 x 10^8` it is correct with probability at least `1 - delta` for every truth and worst-case `O(nL)` (repair R-NT-5).

**Remark (consequence, not used).** Pinsker on the same marginal gives `KL(q_S || q_g) >= (1/2)(4 lambda^2)^m / lcm(h, h')^2`, which removes the exponential factors of the general proportional bound of nstar5 and of Theorem 1 of [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md); it does not give (US), since `lcm` can be about `B^2` and the factor `L` is missing. No label of those notes is changed here (repair R-NT-9).

## 3. Short reads: a table makes every contest fast

**Guard T.** `4^L (B + 1) <= n`, evaluated in `O(1)` by comparing bit lengths first (`2L + bitlen(B + 1)` against `bitlen(n)`), with an exact comparison on a tie.

**Algorithm `TOUR3_B`.** As `TOUR_B` of [tournament-composition-506.md](tournament-composition-506.md) §3 (first half to the `k` branches; candidates `G` filtered by Lemma M with Guard M of [tournament-bgl-506.md](tournament-bgl-506.md)), with the second half handled as follows when Guard T holds (otherwise run `TOUR2_B`). For each `g in G`, build a table `l^_g(y)`, `y in Sigma^L`, of the log-likelihood `ln q_g(y)` rounded as in Lemma R of [tournament-bgl-506.md](tournament-bgl-506.md) to absolute accuracy `1/(2 n_2)`. Turn each second-half read into its index in `[0, 4^L)`, which takes `O(1/c0)` words since `4^L <= n` and words have at least `c0 log2(nL + 2)` bits (repair R-NT-2). For every pair, `Lambda^(g, g') = sum_r (l^_g(Y_r) - l^_{g'}(Y_r))`; `g` beats `g'` iff `Lambda^(g, g') > 0`. Output the unique candidate that beats all others, else `A^L`.

**Theorem T.** [proved] Under Guard T, with `delta'' = delta/(4 e k)` and the tournament read term `3^8 N*` in place of `3^{2 + ceil(log2 k)} N*` inside Theorem TC's maximum:

1. *Correctness.* For every truth `S in C_B`, `TOUR3_B` outputs a rotation of `S` with probability at least `1 - delta` once `n >= C N*` (the constant of Theorem TC, still `< 3 x 10^14` under the conditions of [tournament-bgl-506.md](tournament-bgl-506.md)).
2. *Worst-case time.* It costs `O(nL)` word operations in the worst case, plus the branch calls (`O(nL)` each by assumption).
3. *When Guard T is automatic.* Under the promise with `C = 3 x 10^14`, Guard T holds whenever `4^L L <= (9/4) C c_B B^3`, which includes every `L <= min(3000, 1.5 log2 B + 11)`.

*Proof.* (Accuracy.) Each read's term is within `1/n_2` of `ln(q_g(Y_r)/q_{g'}(Y_r))`, so `|Lambda^ - Lambda| <= 1`, and `Lambda^` is exactly antisymmetric, so at most one candidate beats all others.

(Item 1.) As in Theorem TC, with probability at least `1 - delta/2` some branch outputs `S`, so `S in G`; condition on the first half. For `g in G` other than `S`, `S` fails to beat `g` only if `Lambda(S, g) <= 1`. Under `P_S^m`, `Pr_S[Lambda <= 1] = sum_{y : P_S(y) <= e P_g(y)} P_S(y) <= sum_y min(P_S, e P_g) <= e sum_y min(P_S, P_g)`, and the proof of Lemma 1 of [tournament-composition-506.md](tournament-composition-506.md) shows `sum_y min(P_S^m, P_g^m) <= 2 delta''` once `m >= N*(B, L, delta'')`. So each failure has probability at most `2 e delta'' = delta/(2k)`, and over the `k - 1` others at most `delta/2`. Since `4 e k <= 2^8` for `k <= 16`, `delta'' >= delta/2^8`, and eight applications of Lemma 2 of [m2-plugin-506.md](m2-plugin-506.md) (each halving legal because `delta/2^i <= 1/8`) give `N*(B, L, delta'') <= 3^8 N*(B, L, delta) <= n_2`; the read term `2 x 3^8 + 1` is negligible, so the bound `C < 3 x 10^14` is unchanged (repair R-NT-4).

(Item 2.) The tables cost `k 4^L` entries at `O(BL)` each by Lemma R (after its `o(nL)` logarithm preprocessing), that is `O(k 4^L B L) = O(k nL)` under Guard T; indexing costs `O(L)` per read; the contests cost `O(k^2 n_2)` lookups and additions on `O(1)`-word fixed-point values. Guard M and Lemma M cost at most `nL` as in [tournament-bgl-506.md](tournament-bgl-506.md). In total `O(k^2 nL) = O(nL)`.

(Item 3.) With `n >= 3 C c_B B^4/L` and `B + 1 <= 4B/3`, Guard T follows from `4^L (4/3) B <= 3 C c_B B^4/L`. At `C c_B = 5.716 x 10^9` the right side is `1.286 x 10^10 B^3`, and `L <= 1.5 log2 B + 11` gives `4^L L <= 4^11 B^3 L <= 4^11 x 3000 B^3 = 1.258 x 10^10 B^3` for `L <= 3000` (repair R-NT-3; the cap is needed, since `4^11 x 3068` already exceeds the bound); the verifier also checks Guard T directly on a grid. ∎

## 4. What is left

[open] *A truth with a near-twin when Guard T fails* (repair R-NT-5): by Corollaries 1–3 and Theorem T everything else is correct with probability at least `1 - delta` and worst-case `O(nL)`. Such a truth `S` has a near-twin `g in C_B` with `|g| != |S|`, `lcm(|S|, |g|) > sqrt(98 B^3/(225 kappa L))` and `B L > 1.377 x 10^8`, and Guard T failing under the promise needs `4^L L > 1.286 x 10^10 B^3`, that is `L > 1.5 log2 B + 16.8 - 0.5 log2 L` (repair R-NT-6; between that and `1.5 log2 B + 11` Guard T is simply tested at run time). For these the exact phase of `TOUR2_B` is correct but costs `O(k^2 n B L)`. Ideas not yet worked out: (a) evaluating `q_g(y)` from the distinct windows of `g` close to `y` only, which needs a near-neighbour bound for the specific words that can be near-twins; (b) a structure theorem for cross-length near-twins (the known ones, the bounded-defect families of `X5(2)`, have `O(L)` distinct windows, which would make each likelihood cost `O(L^2)`, so `O(nL^2)` in total; amortization or incremental updates across reads would still be needed for `O(nL)`, repair R-NT-7).

## 5. Verifier

[verify_506_near_twin_narrow.py](verify_506_near_twin_narrow.py) (standard library, `python3 -I`, under a second) checks:

* **[A]** Lemma D's consequences exhaustively: coprime window counts and pairwise distinct window laws for all members of `C_506(L)` over two letters up to length 7 (`L = 2`) and 8 (`L = 3, 4`), and over three letters up to length 5 (`L = 2, 3`), with brute-force fibres. The Eulerian-circuit step itself (including `h/d < L`) is checked by the audit checker, not here (repair R-NT-8).
* **[B]** Lemma S on floating-point read laws: `TV >= lambda/lcm`, `D_B >= lambda^2/(2 lcm^2)` and Le Cam's inequality, on all (or 6000 random) pairs of members (4269 pairs; the smallest `TV lcm/lambda` seen is 1.033, so the bound is nearly tight).
* **[C]** The threshold inequality `Pr_P[P <= e Q] <= e sum min(P, Q)` on random product laws.
* **[D]** Constants: the `B L` threshold `1.377 x 10^8`, `98/225`, `4 e k <= 2^8`, a (trivial) read-term comparison, and Guard T on a grid of `(B, L)`, also in exact arithmetic over the stated region.
* **[E]** The table contest with entries rounded to the grid `1/(2m)`, within Theorem T's accuracy `1/(2 n_2)`: rounded sums within 1 of the exact log-likelihood ratio, exactly antisymmetric, and with the exact sign whenever `|Lambda| > 1`.

The independent audit checker [verify_506_near_twin_narrow_audit.py](verify_506_near_twin_narrow_audit.py) adds brute-force fibres over `ACGT`, the explicit Eulerian-circuit construction of Lemma D on 4651 words (883 with `h/d < L`), exact integer and `Fraction` read laws for Lemma S on 26886 pairs (23818 cross-length) with the support and collapse lemmas re-checked at different lengths, the threshold inequality in exact arithmetic with adversarial rounding at exactly `1/(2 n_2)`, and the constants in 60-digit arithmetic.

Mutation check: raising the bound of Lemma S by 5% makes [B] fail 53 times (first on `AAC` vs `ACC`, `L = 2`).

## Ledger

**Question:** can contests against near-twins be avoided or made fast at `B > L`?

**Result:** partly. Same-length members are never near-twins (Corollary 1); near-twins need `B L > 1.377 x 10^8` and a large `lcm` of two different lengths (Corollary 2); the time-capped `TOUR2_B` is worst-case `O(nL)` and correct for truths without a near-twin (Corollary 3); under Guard T (short reads, automatic for `L <= min(3000, 1.5 log2 B + 11)`) `TOUR3_B` is correct for every truth and `O(nL)` in the worst case (Theorem T). Open: a truth with a near-twin when Guard T fails.

**Epistemic class:** proved (Lemmas D, S, Corollaries, Theorem T), reusing nstar6's Lemmas 1–2 and Lemma 1's proof of the tournament note; exact finite checks. Independently audited: PASS with repairs R-NT-1..R-NT-9, applied in place.

**Evidence:** proofs above; the finite verifier; the independent audit and its checker.

**Failed approaches:** subsampling the near-twin contest to `t/D_B` reads: with only the bound of Lemma S this costs a factor `B L/(C c_B)` too much. Computing all window mismatches per read by convolution: the output alone has size `n B`.

**Recommended next packet:** the structure of cross-length near-twins, idea (b) of §4 (whether every pair with `D_B < kappa L/B^3` has `O(L)` distinct windows), paired with a likelihood evaluation that is `O(L)` amortized per read.
