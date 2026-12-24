# The tournament for genomes longer than one read: membership is fast, and contests are fast except for nearly indistinguishable pairs (#506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary, with one cited prime-number estimate used only for a running-time bound); independently audited, PASS with repairs R-BG-1..R-BG-10 ([tournament-bgl-506-review.md](tournament-bgl-506-review.md), audit checker [verify_506_tournament_bgl_audit.py](verify_506_tournament_bgl_audit.py)), repairs applied in place; not Lean-checked.** Session 51, 2026-12-24, branch `research/506-s51-bgl-20261224`, based on `origin/optimal-noisy` at `9073cf34`. It works on the two speed questions of [tournament-composition-506.md](tournament-composition-506.md) §4.4 for `B > L`. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

When the genome can be longer than one read, the best possible number of reads is already very large: at least a fixed constant times `B^4 t / L` (`X5(2)`, proved and audited). That large budget pays for two things the tournament needed. First, checking whether a candidate is an allowed genome (the "one genome per read spectrum" test) can be done exactly in about `B^4` steps by computing a determinant modulo many small primes. Second, every head-to-head contest can first be run cheaply on a `1/B` fraction of the reads, using the likelihood rounded to within 1. The cheap run settles every contest involving the true genome unless the true genome has a near-twin: another allowed word whose read distribution is almost the same (Bhattacharyya distance below a tiny constant times `L/B^3`). The known hardest pair of the class, two one-`C` words of adjacent lengths, is such a near-twin once `B` is very large. Only then does the tournament fall back to the slow exact contest on all reads. So the tournament is correct for every genome, and straight-line time with probability at least `1 - delta` for every genome that has no such near-twin.

## 1. Setting

As in [tournament-composition-506.md](tournament-composition-506.md) §1 and §3, with `B` known: truths `S in C_506(L)` with `L <= h = |S| <= B`; each read is the length-`L` window of `S` at a uniform start, through the `1/20` substitution channel; `q_g` is the read law of a circular word `g`; `t = log2(1/delta) >= 3`; `k <= 16` raw-complete branches; word-RAM with `Theta(log(nL + 2))`-bit words. For read laws `p, q`, the Bhattacharyya coefficient is `BC(p, q) = sum_y sqrt(p(y) q(y))` and the distance `D_B(p, q) = -ln BC(p, q)`.

Throughout `B > L`. The yardstick fact used is `X5(2)` ([composition3-promise-506.md](composition3-promise-506.md) §X5, PROVED-AUDITED; [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7):

`N*(B, L, delta) >= c_B B^4 t / L`, with `c_B = ln 2 / (684 v5)`, `v5 = 45472/855`, so `c_B > 1.9 x 10^-5`.

Hence, under the promise `n >= C N*(B, L, delta)`, `nL >= C c_B B^4 t >= 3 C c_B B^4`.

## 2. Fast membership (speed question (b))

**Lemma M.** [proved] There is an absolute `K_M` such that, for a circular word `g` of length `h >= L >= 2`, the test "`g in C_506(L)`" of Lemma 2 of [tournament-composition-506.md](tournament-composition-506.md) can be decided **deterministically and exactly** in at most `K_M h^4` word operations.

*Algorithm.* (i) Primitivity in `O(h)`; if not primitive, reject. (ii) Build the de Bruijn multigraph `G_g` (vertices: distinct cyclic `(L-1)`-windows, `V <= h`; one edge per cyclic `L`-window) by sorting the `h` windows, `O(hL log h) <= O(h^3)` (as `L < h` or `L = h`). (iii) Let `need = 2h + h ceil(log2 h) + 1`. Sieve the primes up to `X`, doubling `X` from 2 until `sum_{p <= X} floor(log2 p) >= need`. (iv) For each prime `p <= X`, compute modulo `p` the Laplacian-minor determinant `t_w(G_g)`, the products `prod_v (deg^+(v) - 1)!` and `prod_x m_x!`, and compare `t_w prod_v (deg^+(v)-1)!` with `prod_x m_x!`. Accept iff they agree modulo every prime.

*Correctness.* By the BEST theorem, `ec(G_g) = t_w(G_g) prod_v (deg^+(v) - 1)!`, and by Lemma 2 of the tournament note, `ec(G_g) = sum_{w in fibre} prod_x m_x! / sigma(w)`. So `Delta := ec - prod_x m_x! >= 0`, with equality iff the fibre is the single rotation class of `g` (for primitive `g`). Also `ec <= |fibre| prod_x m_x! <= 4^h h!` because there are at most `4^h` rotation classes of length `h` and `prod_x m_x! <= h!` (the `m_x` sum to `h`). So `0 <= Delta < 4^h h!`. The product of the primes `p <= X` is at least `2^{sum floor(log2 p)} >= 2^{need} > 4^h h!` (since `h! <= h^h <= 2^{h ceil(log2 h)}`). If `Delta` vanishes modulo every such prime, it is divisible by their product and so `Delta = 0`. Conversely `Delta = 0` passes every test.

*Cost.* By Rosser and Schoenfeld (1962), `theta(x) = sum_{p <= x} ln p > x (1 - 1/ln x) >= x/2` for `x >= 41` and `pi(x) < 1.26 x / ln x` for `x > 1`. So `sum_{p<=x} floor(log2 p) >= theta(x)/ln 2 - pi(x)`, the rule stops at `X = O(h log h)` (the verifier checks `X <= 8(h log2 h + 2h) + 64` and at most `3h + 20` primes for `h <= 20000`), the sieve costs `O(X log log X)`, there are `O(h)` primes, and each prime costs `O(V^3 + h) = O(h^3)` operations on numbers below `X^2`, which fit in `O(1)` words: words have at least `c0 log2(nL+2)` bits for the model's constant `c0`, and under the guard below `X^2 <= poly(nL)`, so each residue uses `O(1/c0)` words (repair R-BG-1; `K_M` depends on `c0`). Total `O(h^4)`. ∎

The cited estimate is used only for the running-time bound; correctness is checked exactly by the stopping rule.

**Guard M.** If `nL < K_M k B^4` (evaluated by comparing bit lengths first, so in `O(1)` after `B` is read), the tournament outputs `A^L` without testing membership. Under the promise, `nL >= 3 C c_B B^4 >= K_M k B^4` as soon as `C >= 16 K_M / (3 c_B)`, so the guard never fires. With the guard, the membership tests cost at most `K_M k B^4 <= nL` in every run. This answers speed question (b) of the tournament note for `B > L`; at `B = L` it was already empty.

## 3. Cheap contests on a `1/B` fraction of the reads (speed question (a))

**Lemma R (rounded log-likelihoods).** [proved, after repair R-BG-2] For circular words `g, g'` with `|g|, |g'| <= B` and `m <= n` reads, a value `Lambda^(g, g')` with `|Lambda^ - Lambda(g, g')| <= 1` can be computed in `O(m (|g| + |g'|) L)` word operations plus a one-time preprocessing of `o(nL)` operations, where `Lambda(g, g') = sum_r ln(q_g(Y_r)/q_{g'}(Y_r))`. It is defined as `Lambda^(g, g') = sum_r (l^_g(Y_r) - l^_{g'}(Y_r))` with one deterministic fixed-point value `l^_g(y)` per `(g, y)`, so `Lambda^(g, g') = -Lambda^(g', g)` exactly (repair R-BG-3).

*Proof.* `q_g(y) = (1/|g|) 60^{-L} sum_phi 57^{L - mm(y, g_phi)}`, with `g_phi` the window at start `phi`; all `|g|` mismatch counts cost `O(|g| L)`. With `M = min_phi mm(y, g_phi)`, `ln q_g(y) = -ln |g| - L ln 60 + (L - M) ln 57 + ln sum_phi 57^{-(mm - M)}`, and the last sum lies in `[1, |g|]`. Computing each logarithm and `ln 57`, `ln 60`, `ln |g|` to absolute accuracy `1/(8mL)` with `b = O(log(nL))`-bit fixed point (`O(1)` words, since `m <= n` and `|g| <= B <= (nL)^{1/4}` under the guard) gives each read's log-ratio to accuracy `3/(4m)`, hence `|Lambda^ - Lambda| <= 1`. A logarithm to `b` bits is not a word-RAM primitive, so first build a table of `ln(1 + a 2^{-s})` for `0 <= a < 2^s`, `s = ceil((1/2) log2(nL))`: `o(nL)` entries, each built in `O(b)` operations, `o(nL)` in total. Each later logarithm then takes `O(b/s) = O(1)` range-reduction steps plus `O(1)` series terms (repair R-BG-2). ∎

**Two facts about likelihood ratios.** [proved, standard] For laws `q_S, q_g` and `m` independent reads from `q_S`:

* (Markov) `Pr_S[Lambda(g, S) >= a] <= e^{-a}`, since `E_S e^{Lambda(g,S)} = 1`.
* (Bhattacharyya–Chernoff) `Pr_S[Lambda(S, g) <= a] <= e^{a/2} BC(q_S, q_g)^m = e^{a/2 - m D_B(q_S, q_g)}`, since `E_S e^{-Lambda(S,g)/2} = BC^m`.

**Algorithm `TOUR2_B`** (`B > L`; inputs as `TOUR_B`).

0. Guard M. Split the reads into halves as in `TOUR_B`; run the `k` branches on the first half; keep the candidates with `L <= |g| <= B`, primitive and in `C_506(L)` (Lemma M); one representative per rotation class; call the set `G`.
1. *Cheap phase.* Let `m' = floor(n_2 / B)`, `delta'' = delta/(8 e k)`, `eta = ln(1/delta'')`. On the first `m'` second-half reads compute `Lambda^(g, g')` for all pairs (Lemma R). Say `g` **strongly beats** `g'` if `Lambda^(g, g') >= eta`. If some `g in G` strongly beats every other member of `G`, output it. (At most one can, since `Lambda^(g, g') = -Lambda^(g', g)` and `eta > 0`.)
2. *Exact phase.* Otherwise let `P` be the members of `G` that nobody strongly beats. Decide every pair in `P` by the exact sign of `Lambda` on **all** `n_2` second-half reads (as in `TOUR_B`, exact rational comparison). Output the unique member of `P` that beats every other member of `P`, if there is one; otherwise `A^L`.

**Definition (near-twin).** For `S in C_506(L)` with `|S| <= B`, a **near-twin** is a word `g in C_506(L)`, `|g| <= B`, not a rotation of `S`, with `D_B(q_S, q_g) < kappa L / B^3`, where `kappa = 18.08 / (C c_B)` (`kappa < 1.1 x 10^-8` at `C = 3 x 10^14`).

**Theorem TOUR2.** [proved] Let `C` be Theorem TC's constant with `3^7` in place of `3^{2 + ceil(log2 k)} = 3^6` inside TC's maximum (still dominated by the first-half term `9 c_q N*`), enlarged if needed so that `C >= 16 K_M/(3 c_B)`. The guard term is `2.80 x 10^14` at `K_M = 10^9`, above TC's `2.52 x 10^14` but below `3 x 10^14`, so the merged bound `C < 3 x 10^14` stands if `K_M <= 10^9`; `K_M` is not quantified here (repair R-BG-4, R-BG-5). Then for every `B > L`, `0 < delta <= 1/8` and `S in C_506(L)` with `|S| <= B`, at `n >= C N*(B, L, delta)`:

1. *Correctness.* `TOUR2_B` outputs a rotation of `S` with probability at least `1 - delta`.
2. *Speed.* If `S` has no near-twin, then with probability at least `1 - delta` the exact phase is not run, and the whole run costs `O(k^2 nL)` word operations.
3. *Worst case of the cheap part.* For every `n >= 1`, the guard, the membership tests and the cheap phase cost `O(k^2 nL)`.

*Proof.* Let `E` be the first-half event of Theorem TC (`S in G`), probability at least `1 - delta/2`. Condition on the first half, so `G` is fixed.

(E2) No `g in G` strongly beats `S`: strong beating needs `Lambda(g, S) >= eta - 1`, which by Markov has probability at most `e delta''`; over the at most `k - 1` others, at most `(k-1) e delta'' <= delta/8`.

(E3) `S` beats every `g in G \ {S}` in the exact contest on all `n_2` reads: by Lemma 1 of the tournament note with `delta''' = delta/(8k)`, each fails with probability at most `2 delta'''` once `n_2 >= N*(B, L, delta''')`; over the others at most `delta/4`. Since `delta''' >= delta/2^7`, seven applications of Lemma 2 of [m2-plugin-506.md](m2-plugin-506.md) give `N*(B, L, delta''') <= 3^7 N*(B, L, delta)`, which `n_2 >= n/2` covers by the read term. These are events about the second-half reads for each fixed pair, so the data-dependent set `P` does not matter.

On `E`, E2 and E3 (probability at least `1 - delta`): if the cheap phase outputs some `g`, then `g` strongly beats `S` unless `g = S`, so by E2 it outputs `S`. Otherwise `S in P` by E2, `S` beats every other member of `P` by E3, and no other member beats `S`, so the exact phase outputs `S`. This is item 1. (The output rule is checked exhaustively for `k <= 4` in the verifier, part [E].)

(E4) `S` strongly beats every other member of `G`: it suffices that `Lambda(S, g) >= eta + 1`, which by Bhattacharyya–Chernoff fails with probability at most `sqrt(e/delta'') e^{-m' D_B(q_S, q_g)}`. This is at most `delta''` when `m' D_B >= 1.5 eta + 0.5`, and `1.5 eta + 0.5 <= 4.52 t` for `t >= 3`, `k <= 16` (verifier [A]). Under the promise, `m' >= n_2/B - 1 >= n/(2B) - 1 >= (C c_B / 4) B^3 t / L` (the last step because `(C c_B/2) B^3 t/L >= 108 >= 2` for `B >= 3`, `t >= 3`, `C c_B >= 16/3`), so `D_B(q_S, q_g) >= kappa L/B^3` gives `m' D_B >= 4.52 t`. If `S` has no near-twin this holds for every member of `G` other than `S` (they are in `C_506(L)`, have length at most `B` and are not rotations of `S`). Over the others the failure is at most `(k-1) delta'' <= delta/8`. On `E` and E4 (E2 is not needed here), the cheap phase outputs `S` and the exact phase is not run; the total failure is at most `delta/2 + delta/8 < delta`. This is item 2, with the costs of item 3.

(Item 3.) The branch calls are `O(nL)` each by assumption. The guard is `O(1)`; if it passes, membership costs at most `K_M k B^4 <= nL`; one representative per rotation class costs `O(k^2 B)`; the cheap phase costs `O(k m' B L) + O(k^2 m') + o(nL) = O(k^2 nL)` by Lemma R, since `m' B <= n_2`. ∎

## 4. Which truths have near-twins

[proved] The hardest pairs behind `X5(2)` are near-twins: for `g = A^{B-2}C` and `g' = A^{B-1}C`, [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7 shows `KL(q_g || q_{g'}) <= 57 L v5 / ((B-1)^2 B^2)`, and `D_B <= KL/2`, so `D_B = O(L/B^4) < kappa L/B^3` once `B` exceeds an absolute constant; by that bound, `B >= 4.8 x 10^11` suffices at `C = 3 x 10^14` (the actual `D_B` suggests about `B > 6 x 10^8`). So the exact phase cannot be avoided for every truth by this argument alone.

[judgement] The near-twin threshold `kappa L/B^3` is a factor of about `kappa B/1516` from the `X5(2)` one-`C` pair, whose `D_B = O(L/B^4)`; whether harder pairs exist is open (`X5(5)`, (US)). For two words of the **same** length, the audit sketches (R-BG-9) that the ingredients of the Theorem of [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) (collapse and support lemmas, valid for any `h >= L`) give a total-variation bound that, combined with `TV <= sqrt(1 - BC^2)` and monotonicity of `BC` under marginalization as in Lemma 2.1 of [full-read-length-guard-506.md](full-read-length-guard-506.md), yields `D_B >= (98/225)/h^2 >= (98/225)/B^2`, far above `kappa L/B^3`; so same-length competitors would never be near-twins. That transfer is not checked here for `h > 2L` and is not claimed. Near-twins would then be words of a different length whose window frequencies agree to within `O(sqrt(L)/B^{3/2})`, such as the bounded-defect families of `X5(2)`.

## 5. What this leaves open

[open] *Exact contests against near-twins at `B > L`:* a test that decides `(S, g)` with `D_B(q_S, q_g) < kappa L/B^3` with the two-sided guarantee of [tournament-composition-506.md](tournament-composition-506.md) §4.4, in `O(nL)` worst case. The exact phase above is polynomial (`O(k^2 n B L)` rational operations).

[open] Raw completeness on all of `C_506(L)` (unchanged), and length-blindness (still needs `X5(5)`).

## 6. Finite verifier

[verify_506_tournament_bgl.py](verify_506_tournament_bgl.py) (standard library only):

* **[A]** the constants: `c_B`; the error split `(k-1) e delta'' + (k-1) 2 delta''' <= delta/2`; `ln(1/delta'') <= 2.68 t` and `1.5 ln(1/delta'') + 0.5 <= 4.52 t` for `3 <= t < 300`, `k <= 16`; the read term `2 x 3^7`; `kappa`.
* **[B]** Lemma M: for every primitive circular word of length `h <= 7` and every `2 <= L <= h` (18432 cases, 2024 of them not singleton-fibre), the BEST criterion and the CRT test with the stopping rule both agree with brute-force fibre enumeration, and `0 <= ec - prod m_x! < 4^h h!`.
* **[C]** the stopping rule: `X <= 8(h log2 h + 2h) + 64` and at most `3h + 20` primes, for every `h = 2..20000`.
* **[D]** the Markov and Bhattacharyya–Chernoff inequalities, exactly enumerated for every ordered pair of 18 small primitive words (lengths 2–4, `L = 2`) and `m = 1..4` reads.
* **[E]** the output rule of `TOUR2_B`, exhaustively for `k <= 4`: the truth is output on E2 and E3, and on E4 it is the cheap phase that returns it (the check fails if the cheap phase is deleted, repair R-BG-8).

The independent audit checker [verify_506_tournament_bgl_audit.py](verify_506_tournament_bgl_audit.py) adds: membership by exact BEST and by its own CRT test against brute-force fibres for all primitive words of length up to 8 (75552 cases); the exact prime-product inequality for `h <= 1200` and the stopping-rule bounds for every `h <= 20000`; the Rosser–Schoenfeld estimates at their worst points up to `2 x 10^6`; an `L = 3` tiny model for the likelihood facts and `D_B <= KL/2`; Lemma R's rounding against a 60-digit reference; the output rule on 60000 random instances; and the constants on a real grid of `t`.

Mutation checks: stopping the prime search at `need = 1` makes [B] fail 1284 times; shrinking the Chernoff bound by a factor 1.3 makes [D] fail; deleting the cheap phase makes [E] fail 448 times.

## Ledger

**Question:** For `B > L`, can the tournament's membership test and pairwise contests be made `O(nL)`?

**Result:** Membership: yes, deterministically, in `O(k B^4) <= O(nL)` under the promise (via `X5(2)`), with a guard that keeps it `O(nL)` for every `n`. Contests: a cheap phase with exact rounded likelihoods on `floor(n_2/B)` reads, `O(k^2 nL)`, settles every contest involving the truth unless the truth has a near-twin (`D_B < kappa L/B^3`, `kappa < 1.1 x 10^-8`); with an exact fallback the tournament `TOUR2_B` is correct for every truth, and `O(nL)` with probability at least `1 - delta` for every truth without a near-twin. The hardest pairs of `X5(2)` are near-twins.

**Epistemic class:** proved (Lemma M; Lemma R and Theorem TOUR2 items 2–3 after repair R-BG-2); the cost bound of Lemma M cites Rosser–Schoenfeld; `K_M` is not quantified; judgement in §4. Independently audited: PASS with repairs R-BG-1..R-BG-10, applied in place ([tournament-bgl-506-review.md](tournament-bgl-506-review.md)).

**Assumptions:** the scope lock; `B` known; Theorem TC and Lemma 1–2 of the tournament note; Lemma 2 of m2-plugin; `X5(2)`; word-RAM with `Theta(log(nL+2))`-bit words.

**Evidence:** proofs above; the finite verifier; the independent audit and its checker.

**Failed approaches:** a per-read vote with constant margin, as at `B = L`, cannot work here: two candidates that differ in one place share most of their windows, so most reads are uninformative for them.

**Recommended next packet:** check the same-length transfer of §4 for `h > 2L` (R-BG-9), which would narrow near-twins to cross-length pairs; then the exact contest against cross-length near-twins in `O(nL)` (§5), and whether the bounded-defect families of `X5(2)` are the only near-twins.
