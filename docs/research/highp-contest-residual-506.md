# HIGH-P near-twin contest residual: log-close rivals at high period (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-25, branch `research/506-s51-highpcontest-20261225`, based on `origin/optimal-noisy` at `fe033c59`. It records, in one place, the remaining contest residual for truths whose list-completeness obstruction is the HIGH-P regime (a planted stretch of period above `p_R(L)` and at most `floor((L-1)/2)`), as scope-lock priority 6 asks for "B > L near-twin residual (lowest priority): precise statement and obstruction". It composes the already audited `B > L` near-twin residual ([blgt-contest-residual-506.md](blgt-contest-residual-506.md)) with the HIGH-P witness facts ([highp-witness-506.md](highp-witness-506.md)) and the high-threshold instance ([periodic-run-counts-506.md](periodic-run-counts-506.md), Proposition HI). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

`B > L >= 2` is known; truths are `S in C_B` (primitive circular words of length `|S|` between `L` and `B` with singleton own-length `L`-spectrum fibre). Reads are independent uniform-start cyclic `L`-windows seen through the exact `1/20` symmetric substitution channel; `q_g` is the read law of `g`. `N*(B, L, delta)` is the unrestricted minimax sample requirement; `t = log2(1/delta) >= 3`; `k <= 16` raw-complete branches. `D_B` is the Bhattacharyya distance, `BC` the Bhattacharyya coefficient, `TV` total variation, `lambda = 14/15`. `C c_B = 5.716 x 10^9` at `C = 3 x 10^14`. A near-twin of `S` is a word `g in C_B`, not a rotation of `S`, with `D_B(q_S, q_g) < kappa L/B^3`, `kappa = 18.08/(C c_B)` (`3.163 x 10^-9` at `C = 3 x 10^14`) [imported: tournament-bgl-506.md, Definition (near-twin)].

**HIGH-P regime.** A truth `S` is in the HIGH-P regime when it contains a maximal stretch whose smallest period `p` satisfies

`p_R(L) = floor((L - 1 - floor(L/2))/2) < p <= floor((L - 1)/2)`,

so the stretch is not a run window at the low threshold `p_R(L)` (clause (R1) of `H_RR` fails there) but is a run window at the high threshold `floor((L-1)/2)` (Proposition HI of [periodic-run-counts-506.md](periodic-run-counts-506.md)). Such a truth is listed by the high-threshold instances `XREP-RMs+` / `XREP-RMm+` (Proposition HI' of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md); the plain high-threshold `XREP-R+` instance is Proposition HI of [periodic-run-counts-506.md](periodic-run-counts-506.md)) and by the low-threshold family only through other rows; the concrete witness HIGH-P has `L = 1000`, `h = 5100`, `p = 300`, `p_R(1000) = 249`, `floor((L-1)/2) = 499`, and `dmin = 149` [proved: highp-witness-506.md, blocks A-D].

For a cross-length pair `S, g` with lengths `h, h' <= B`, write `g0 = gcd(h, h')`, `a = h/g0`, `b = h'/g0`, `lcm = lcm(h, h') = a b g0`; `p_w^{(n)}` is the level-`n` cyclic-window law; `k(S,g)` is the first differing level; `J` is Lemma J's inclusion-minimal separating set, `m = |J|`, `d = diam(J)`, `N = L - d`; `f_* = lcm D_J`; `Gamma(S,g) = D_B(q_S,q_g) lcm^2`; `beta(f_*)` is the background spread of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) §1. `G0 = 0.0111 C` (`3.33 x 10^12` at `C = 3 x 10^14`).

## 2. Settled part (imported)

### 2.1 Cheap phase settles every non-near-twin truth (`TOUR2_B`)

[imported: tournament-bgl-506.md, Theorem TOUR2; near-twin-narrow-506.md, Corollary 1] Under the promise `n >= C N*(B,L,delta)` (with the theorem's guard constant), `TOUR2_B` is correct with probability at least `1 - delta` for every `S in C_B`. If `S` has no near-twin, then with probability at least `1 - delta` the cheap phase outputs `S` and the exact phase is not run; the whole run costs `O(k^2 nL)` word operations. Same-length competitors are never near-twins: if `|g| = |S| = h <= B` then `D_B(q_S, q_g) >= (98/225)/h^2 >= (98/225)/B^2 > kappa L/B^3` (Lemma S / Corollary 1 of near-twin-narrow). Therefore the cheap phase settles every contest involving a truth that has no cross-length near-twin, including every HIGH-P-regime truth that has none.

### 2.2 Time-capped worst-case form

[imported: near-twin-narrow-506.md, Corollary 3] `TOUR2'_B` (cheap phase plus exact phase aborted after `K nL` word operations, else output `A^L`) costs `O(nL)` in the worst case. For a truth without a near-twin it is correct with probability at least `1 - delta`.

### 2.3 Short-read table route

[imported: near-twin-narrow-506.md, Theorem T] Under Guard T, `4^L (B + 1) <= n`, `TOUR3_B` is correct for every truth `S in C_B` with probability at least `1 - delta` (at `n >= C N*`) and costs `O(nL)` in the worst case. Under the promise with `C = 3 x 10^14`, Guard T holds whenever `4^L L <= (9/4) C c_B B^3`, in particular for `L <= min(3000, 1.5 log2 B + 11)`.

### 2.4 HIGH-P truths are listed by the high-threshold instance

[imported: periodic-run-counts-506.md, Proposition HI; highp-witness-506.md, block D] At the high threshold `tau+ = floor((L-1)/2)`, the class `H_RR+(L)` contains every HIGH-P-regime truth, and the high-threshold `XREP-R+` instance (Proposition HI) returns it, with clause (R7); the two `+` instances `XREP-RMs+` / `XREP-RMm+` (Proposition HI' of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)) also list it. Thus list completeness for HIGH-P truths is settled once those `+` instances are added to the family (two branches, map step 4 of [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)); the low-threshold family `F_min` leaves them in `U(a)` at `L >= 400` (map v2 §3.4). This is a list-completeness fact, not a contest fact; it matters here only because a listed truth is what enters the contest residual.

## 3. The residual (precise obstruction)

Write `U_HP(n, delta; B, L)` for the HIGH-P near-twin contest residual: truths `S in C_B` that (i) lie in the HIGH-P regime (a maximal stretch of period `p` with `p_R(L) < p <= floor((L-1)/2)`), (ii) are listed (so they enter the contest stage), and (iii) are not resolved at sample size `n >= C N*(B, L, delta)` and confidence `delta` by the sufficient conditions of §2 together with the fast menu of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) / [near-twin-residual-506.md](near-twin-residual-506.md).

**Proposition (HIGH-P near-twin residual boundary).** [proved here by composition of imported audited statements] Fix `B > L >= 2`, `0 < delta <= 1/8`, `k <= 16`, and `n >= C N*(B, L, delta)` in the `TOUR2_B` / `TOUR5_B` regime. For every `S in C_B` in the HIGH-P regime:

(a) `S notin U_HP(n, delta; B, L)` if `S` has no near-twin (cheap phase / `TOUR2'_B`, §2.1-2.2).

(b) `S notin U_HP(n, delta; B, L)` if Guard T holds (`4^L (B + 1) <= n`), in particular if `L <= min(3000, 1.5 log2 B + 11)` under the promise at `C = 3 x 10^14` (`TOUR3_B`, §2.3).

(c) Consequently, a necessary condition for `S in U_HP(n, delta; B, L)` is the conjunction

- `S` has a cross-length near-twin `g in C_B`, `|g| != |S|`, `D_B(q_S, q_g) < kappa L/B^3`;
- `B L > (98/225)/kappa > 1.377 x 10^8` and `lcm(|S|, |g|) > sqrt(98 B^3/(225 kappa L))` (same-length exclusion and the `lcm` lower bound);
- Guard T fails; under the promise this forces `4^L L > 1.286 x 10^10 B^3`, i.e. `L > 1.5 log2 B + 16.8 - 0.5 log2 L`;
- the pair `(S, g)` is in the `TOUR5_B` residual class (R1)-(R3): `Gamma(S, g) > G0 = 0.0111 C` (`3.33 x 10^12` at `C = 3 x 10^14`), `L*lcm^2/B^4 > 5.5 x 10^8`, and every aggregated menu item fails its certificate (for `f_*` this means `(1 + beta(f_*))(L/N)(lcm/B^2)^2 > 2.1 x 10^7` and `(1 + beta(f_*)) Gamma/N > 1.26 x 10^11`).

(d) (**Narrowed obstruction, imported from Theorem R of near-twin-residual-506.md.**) For every such residual pair `(S, g)`,

- `g0 = gcd(|S|, |g|) < sqrt(L/5.5 x 10^8)`, so `g0 = 1` whenever `L < 2.2 x 10^9`;
- both length quotients `a = |S|/g0`, `b = |g|/g0` exceed `sqrt(5.5 x 10^8 L) > 5.5 x 10^8`;
- the first differing level satisfies `k(S, g) <= g0` (in particular different letter compositions when `g0 = 1`);
- Lemma J's separating set has diameter `k - 1` and `N = L - k + 1 > L(1 - 2 x 10^-9)`, so the "spanning separating set" branch of (R3) is impossible and the remaining obstruction is spread: `beta(f_*) > 2.1 x 10^7 g0^2 (1 - 2 x 10^-9) - 1 >= 2.09 x 10^7` (and every product contrast also fails its certificate);
- all but at most `g0` distinct `L`-windows of `S` (and of `g`) carry `D != 0`.

(e) (**High-period interaction, judgement.)** A HIGH-P-regime truth carries a maximal stretch of period `p` with `p_R(L) < p <= floor((L-1)/2)`. Theorem R already forces `g0 < sqrt(L/5.5 x 10^8)` and `k(S,g) <= g0`. For `L` below `2.2 x 10^9` this is `g0 = 1` and `k = 1`, i.e. the two words have different letter compositions. The planted `p`-periodic stretch of `S` contributes `p`-periodic windows (at least `floor((stretch length)/p) >= 2` of them at the same phase) whose letter composition is that of the period word `P`; for `g` to be a near-twin, its window law must match `S`'s to within `kappa L/B^3`, so any `p`-periodic component of `g` must have the same letter composition as `P` to within that tolerance. No construction achieving this while also satisfying the spread bound `beta(f_*) > 2.09 x 10^7` is known; the two-region heuristic of [near-twin-residual-506.md](near-twin-residual-506.md) §3 suggests none exists for any `L`, but that is a heuristic for one model, not a theorem. This item is not a proof of emptiness.

(f) (**Route closed.)** No pair with equal level-`(L-1)` window laws lies in this residual (`g0 >= L` would contradict (R2), Corollary N1 of near-twin-residual-506.md). The explicit equal-`(L-1)`-law family `A^a (A^{L-2}C)^a` vs `A^{a+1}(A^{L-2}C)^{a+1}` is a genuine near-twin for large `a` but has `Gamma <= 8.07 x 10^4 < G0` for every `L`, hence is resolved (Proposition E / Corollary N1).

*Proof.* (a) is §2.1-2.2. (b) is §2.3. (c) collects §2.1, Corollary 2 / Theorem T / Guard-T condition of [near-twin-narrow-506.md](near-twin-narrow-506.md), and Theorem 5 / residual class (R1)-(R3) of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (with the combined dispatch of Theorem 5, repair R-UN-5). The `B L` threshold uses `kappa = 18.08/(C c_B) = 3.163 x 10^-9` at `C = 3 x 10^14`. (d) is Theorem R of [near-twin-residual-506.md](near-twin-residual-506.md), which uses Lemmas GCD/MH/K/GJ/DV and Corollary A of the uniform note. (e) is judgement, recorded as such. (f) is Corollary N1 and Proposition E of [near-twin-residual-506.md](near-twin-residual-506.md). QED.

## 4. Quantified boundary

The boundary is explicit (at `C = 3 x 10^14` unless stated):

- HIGH-P regime condition: `p_R(L) = floor((L - 1 - floor(L/2))/2) < p <= floor((L - 1)/2)`. At `L = 1000`: `249 < p <= 499`; the witness uses `p = 300`.
- concrete witness HIGH-P: `L = 1000`, `h = 5100`, `p = 300`, `dmin = 149`, `tau_LW(1000, 5100) = 223`, `tier(1000) = 289`, `2L/5 - 1 = 399`; outside `H_LW`, `H_gamma3`, `W_band` because `149 < 223, 289, 399`.
- near-twin distance threshold: `D_B(q_S, q_g) < kappa L/B^3`, `kappa = 3.163 x 10^-9`.
- same-length exclusion: `D_B >= (98/225)/B^2` for `|g| = |S| <= B` (never near-twin).
- existence/geometry threshold: `B L > (98/225)/kappa > 1.377 x 10^8` and `lcm > sqrt(98 B^3/(225 kappa L))`.
- short-read settled region (Guard T): `L <= min(3000, 1.5 log2 B + 11)` (and always testable by `4^L (B + 1) <= n`).
- gain threshold (R1): `Gamma > G0 = 3.33 x 10^12`, hence `B L > G0/kappa = 1.053 x 10^21`.
- `B^4 / lcm` threshold (R2): `L*lcm^2/B^4 > 5.5 x 10^8`.
- common-divisor / first-difference obstruction: `g0 < sqrt(L/5.5 x 10^8)`, `k(S, g) <= g0`.
- shift/spread obstruction: `N > L(1 - 2 x 10^-9)`, `beta(f_*) > 2.1 x 10^7 g0^2 (1 - 2 x 10^-9) - 1`.

No residual pair is known. Known families (one-`C` pairs; de Bruijn/Theorem P pairs; the explicit equal-`(L-1)`-law family) are resolved as pairs [imported: Corollary F' and Proposition E of near-twin-residual-506.md; Proposition F of uniform-near-twin-contest-506.md].

## 5. What this does not claim

- No claim that `U_HP` is empty, nor that any HIGH-P truth fails the full tournament.
- No claim of milestone 2 completion (list completeness on `C_506(L)` remains open; the `+` instances are proved but not merged into `F_min`).
- No claim that the high-period interaction (§3(e)) is proved; it is judgement.
- No new probabilistic/combinatorial closure argument; (a)-(d), (f) are composition/contrapositive of imported audited statements plus arithmetic.
- The `O(n B L)` cost of the exact fallback in `TOUR2_B` and the open problem of an `O(nL)` exact contest against a residual near-twin remain open (tournament-bgl-506.md §5; near-twin-narrow-506.md §4).

## 6. Evidence / verifier

The finite verifier [verify_506_highp_contest_residual.py](verify_506_highp_contest_residual.py) checks the arithmetic/finite claims used in the boundary:

- [A] constants `c_B`, `C c_B`, `kappa`, `(98/225)/kappa`, `G0`, `G0/kappa`, and the `B L > 1.377 x 10^8` / `1.053 x 10^21` thresholds.
- [B] Guard-T arithmetic: `4^L L <= (9/4) C c_B B^3` under `L <= min(3000, 1.5 log2 B + 11)`, and the failure form `L > 1.5 log2 B + 16.8 - 0.5 log2 L`.
- [C] Theorem R arithmetic: `g0 < sqrt(L/5.5e8)` implies `g0 = 1` for `L < 2.2e9`; `N/L > 1 - 2e-9`; `beta(f_*)` lower bound `2.1e7*g0^2*(1-2e-9) - 1 >= 2.09e7`; quotient lower bound `> 5.5e8`.
- [D] HIGH-P witness facts: `L = 1000`, `h = 5100`, `p = 300` with `249 < 300 <= 499`, `dmin = 149 < 223, 289, 399`, `p_R(1000) = 249`, `floor((L-1)/2) = 499`.
- [E] Composition sanity: same-length `D_B` lower bound vs near-twin threshold on small primitive words; cross-length `lcm`/`gcd` arithmetic on sampled length pairs.

Run: `python3 -I docs/research/verify_506_highp_contest_residual.py` (prints `OK`). Mutation: `python3 -I docs/research/verify_506_highp_contest_residual.py --mutate` (prints `MUTATION FAIL` and exits nonzero).

## References

- [tournament-bgl-506.md](tournament-bgl-506.md) (TOUR2_B, near-twin definition, Lemma M/R)
- [near-twin-narrow-506.md](near-twin-narrow-506.md) (same-length exclusion, Guard T / TOUR3_B, Corollaries 2-3)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (TOUR5_B, Theorem G, Corollary A, residual class R1-R3)
- [near-twin-residual-506.md](near-twin-residual-506.md) (Theorem R, Corollary N1, Proposition E)
- [blgt-contest-residual-506.md](blgt-contest-residual-506.md) (`B > L` near-twin contest residual, analogous form)
- [bl-contest-residual-506.md](bl-contest-residual-506.md) (`B = L` contest residual, analogous form)
- [periodic-run-counts-506.md](periodic-run-counts-506.md) (HIGH-P obstruction, Proposition HI)
- [highp-witness-506.md](highp-witness-506.md) (concrete HIGH-P witness)
- [cross-length-near-twin-506.md](cross-length-near-twin-506.md) (Lemma J, cross-length setup)
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (map, HIGH-P in §3.4)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock)

## Ledger

**Question:** For truths in the HIGH-P regime (a planted stretch of period above `p_R(L)` and at most `floor((L-1)/2)`), what does the cheap phase settle in the contest stage, and what is the explicit remaining boundary of the `B > L` near-twin contest residual?

**Result:** Partially settled. Every HIGH-P truth without a cross-length near-twin is resolved by `TOUR2'_B` with probability at least `1 - delta` in worst-case `O(nL)` (same-length competitors are never near-twins; Guard T settles the short-read case). The residual boundary is exactly the `B > L` near-twin residual boundary (blgt) restricted to HIGH-P truths: a cross-length near-twin with `B L > 1.377 x 10^8`, Guard T failing, residual class (R1)-(R3) with `Gamma > 3.33 x 10^12`, `L*lcm^2/B^4 > 5.5 x 10^8`, and every menu certificate failing; narrowed by Theorem R to `g0 < sqrt(L/5.5 x 10^8)` (so `g0 = 1` for `L < 2.2 x 10^9`), `k <= g0`, `N > L(1 - 2 x 10^-9)`, and `beta(f_*) > 2.09 x 10^7`. The high-period interaction (whether a `p`-periodic stretch can coexist with these conditions) is judgement, not proved; no residual pair is known. The equal-`(L-1)`-law route is closed (Corollary N1).

**Epistemic class:** composition/contrapositive of imported audited statements (tournament-bgl, near-twin-narrow, uniform-near-twin-contest, near-twin-residual, blgt-contest-residual, periodic-run-counts Proposition HI, highp-witness) plus arithmetic; §3(e) is judgement. Not Lean-checked.

**Assumptions:** scope lock (epsilon = 1/20, primitive circular singleton-fibre truths, branching permitted); `B` known; Theorem TC, Lemma M/R of tournament-bgl; `X5(2)`; word-RAM with `Theta(log(nL+2))`-bit words; HIGH-P regime as defined in §1.

**Evidence:** proofs/composition above; the finite verifier `verify_506_highp_contest_residual.py` (arithmetic and HIGH-P witness facts); independent audit pending.

**Failed approaches:** none new; the high-period interaction remains open because no construction of a residual pair with a `p`-periodic stretch is known, and the two-region heuristic is not a proof.

**Recommended next packet:** (a) prove or refute the high-period interaction of §3(e) (whether a truth with a stretch of period `p_R(L) < p <= floor((L-1)/2)` can have a near-twin satisfying Theorem R's spread bound); (b) add the `+` instances to `F_min` (`k = 41`) so HIGH-P truths are listed, then re-run the contest residual at `k = 41`; (c) construct or rule out a residual pair with `g0 = 1`, `k = 1`, and a `p`-periodic stretch, as the first concrete target of near-twin-residual §6(c).
