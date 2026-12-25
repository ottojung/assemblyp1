# Review: Contest residuals beyond C/R(k) (#506, exactly `epsilon = 1/20`)

**Overall for merge into `optimal-noisy`: PASS with repairs R-CR-1..R-CR-3 (applied in place).**

This review consolidates the two contest-residual notes of priority 6 from the HANDOVER:
"B = L contest residual (log-close rivals)" and "B > L near-twin residual".

## 1. Scope and status

The HANDOVER item 6 divides priority 6 into two sub-items:

- **B = L contest residual (log-close rivals):** addressed by `bl-contest-residual-506.md`
- **B > L near-twin residual:** addressed by `near-twin-residual-506.md`

Both notes are research notes (not Lean-checked), carry no milestone 2 closure claim, and have already been independently audited with in-place repairs. This review records the repairs, verifies the arithmetic, and gives an overall assessment for merge.

## 2. `bl-contest-residual-506.md` (B = L contest residual)

**File:** `docs/research/bl-contest-residual-506.md`  
**Audit:** `docs/research/bl-contest-residual-506-review.md` (PASS with repairs R-BLCR-1..R-BLCR-3, applied in place)  
**Verifier:** `verify_506_bl_contest_residual.py` (`OK`, `--mutate` detects injected boundary mutation, exit 1)

### Settled part (imported, audited)

- **LO-CP / size threshold (§2.1).** The cheap phase resolves every listed truth with `|S| <= L_cp(C,k)`, where `L_cp(C,k) = (1-10^-6)(1-1/C) * C / R(k)` and `R(k) = 4.02/ln 2 + 42 + 6 log2 k`. At the family constant `C >= 18 * 2^4140 + 1`, `L_cp` is `2^4137.857` for `k=39` and `2^4137.831` for `k=46`. At `C = C_LO(k)`, `L_cp` is `8.58 x 10^12` for `k=39` and `9.95 x 10^12` for `k=46`. (Verifier [A] checks the `R(k)` formula and table values.)

- **SEP* cheap vote for `tau_*(L)`-separated truths (§2.2).** If `S` is `tau_*(L)`-separated (`tau_*(L) = ceil((ln(2.5L) + ln(8.7L))/1.255)`), then every length-`L` non-rotation rival `g` is SEP* (`beta^ <= 0.405`, `|beta^ - beta| <= 0.005`), and the SEP*-tour resolves it with probability >= `1-delta` at `n >= C N*(L,L,delta)`. (Imported from `tournament-bl-logsep-506.md`; Verifier [B] checks `f = (sqrt(57)+1)/30` brackets, `ln(1/f) >= 1.255`, and the `d_log/tau_*` formula values.)

### The residual (precise obstruction, §3)

Write `U_BL(n, delta; k, C)` for the B=L contest residual: listed truths `S in C_506(L) \ U(a)`, `|S| = L`, not resolved at family size `k`, read count `n >= C N*(L,L,delta)`, confidence `delta`.

**Proposition (B=L residual boundary).** Fix `k <= 128` and an admissible family constant `C`. For every `S in P_L` and every `n, delta` in the LO-F regime with `n >= C N*(L,L,delta)`:

- (a) `S notin U_BL` if `L <= L_cp(C,k)` (LO-CP cheap phase).
- (b) `S notin U_BL` if `S` is `tau_*(L)`-separated (SEP* cheap vote, at `n >= C N*(L,L,delta)`).
- (c) Consequently, a necessary condition for `S in U_BL` is the conjunction:
  - `L > L_cp(C,k)`;
  - `S` is not `tau_*(L)`-separated: some `s != 0` has `D_S(s) < tau_*(L) = ceil((ln(2.5L) + ln(8.7L))/1.255)`;
  - there exists a length-`L` rival `g in P_L`, not a rotation of `S`, such that the pair `(g,S)` is not SEP* (`beta^ > 0.405`, hence `beta(g,S) > 0.40`);
  - the LO-F table/promise guards do not already resolve it: `4^L (L + 1) > n` and no `B' > L` has `n >= C N*(B', L, delta)`.
- (d) (**Log-close obstruction, imported from Lemma S.**) For every rival `g` witnessing the non-SEP* condition in (c) (so `beta(g,S) > 0.40`):
  - `d(g, S) = min_rho mm(g, rot_rho S) < d_log(L) := ln(L/0.40)/1.255` (the two words agree except at fewer than `d_log(L)` positions, up to best rotation); and
  - both `S` and `g` have a non-zero shift with self-distance `< tau_*(L)` (each is `O(ln L)`-near-periodic).
  - *Proof.* (a) is §2.1. (b) is §2.2. (c) is the contrapositive of (a),(b) together with the definition of SEP* failure and the two map-v2 §4 guards. (d) is Lemma S of `tournament-bl-logsep-506.md` applied to a non-rotation pair with `beta(g,S) > 0.40`.

**Repairs applied in place (R-BLCR-1..R-BLCR-3):**

- **R-BLCR-1 (threshold precision).** The target conflated "not SEP*" with `beta > 0.405`. Formally SEP* fails when `beta^ > 0.405`, which implies `beta > 0.40` but is not equivalent. Repaired: (c) now states the map-v2 `beta > 0.405` record as a separate record; (d) states the sufficient obstruction as `beta > 0.40` (Lemma S hypothesis), not `beta > 0.405`.

- **R-BLCR-2 (B=L guard omission).** The target's necessary-condition list omitted two map-v2 §4 B=L guards: the table guard `4^L (L+1) > n` (LO-F(3)(a)) and the escape "no `B' > L` has `n >= C N*(B', L, delta)`". Repaired by adding both guards to (c), qualifying the `U_BL` definition as assuming the B=L promise, and making (b) cite `N*(L,L,delta)`.

- **R-BLCR-3 (minor wording).** §2.2 first sentence said "resolves..." without the probability qualifier; repaired to include "with probability at least `1-delta` at `n >= C N*(L,L,delta)`".

**Verifier:** `verify_506_bl_contest_residual.py` — 3361 checks pass; `--mutate` detects the injected arithmetic boundary mutation and reports `MUTATION FAIL` / exit 1 (the mutation is in the `R(39)` boundary value; the verifier's label is confusing but the exit mode is the intended one).

## 3. `near-twin-residual-506.md` (B > L near-twin residual)

**File:** `docs/research/near-twin-residual-506.md`  
**Audit:** `docs/research/near-twin-residual-506-review.md` (PASS with repairs R-NR-1..R-NR-8, applied in the merged version)  
**Verifier:** `verify_506_near_twin_residual.py` (`OK: 672300 checks passed`; `--mutate` asserts false strengthening of Lemma K, fails 61231 checks; built-in mutations detected)

### Plain-words summary

The residual class (R1)–(R3) of Theorem 5 / `TOUR5_B` consists of truths `S` that fail only if they have a near-twin `g in C_B` with:
- (R1) `Gamma = D_B lcm^2 > G0 = 0.0111 C` (gain above threshold)
- (R2) `L lcm^2 / B^4 > 5.54 x 10^8` (the negation of Theorem 5(3)(b); rounded to `5.5 x 10^8`)
- (R3) every menu item fails its certificate

This note narrows the residual to structural + spread conditions.

### Structure lemmas (proved, from audited cited lemmas)

- **Lemma GCD.** For any two words of lengths `h, h' <= B`, `L lcm^2 / B^4 <= L / g0^2`. Hence (R2) implies `g0 < sqrt(L / 5.5 x 10^8)`, and both length quotients `a, b > sqrt(5.5 x 10^8 L) > 5.5 x 10^8`. In particular `g0 = 1` whenever `L < 2.2 x 10^9`.

- **Lemma MH (Morse–Hedlund).** If `w` is primitive of length `h >= 2`, then `P_w(n) >= min(n + 1, h)` for every `n >= 0`.

- **Lemma K (the first difference is no longer than the common divisor).** Let `S, g` be primitive circular words of lengths `h, h' >= L` with `p_S != p_g`. Then the first differing level `k(S,g) <= g0 = gcd(|S|, |g|)`. Equivalently, if `p_S^{(j)} = p_g^{(j)}` for some `1 <= j < min(h, h')`, then `g0 >= j + 1`. (Verifier [A] checks Lemma MH on primitive necklaces up to length 14/8/6; Verifier [B] checks Lemma K on 102373 pairs; 411 tight with `k = g0 >= 2`.)

- **Lemma GJ (greedy set).** For any pair with `p_S != p_g` (both lengths `>= L`), the greedy pass of Lemma J returns `J subseteq {L - k + 1, ..., L}` containing both `L - k + 1` and `L`. So `d = max J - min J = k - 1` and the number of allowed shifts is `N = L - k + 1`. (Verifier [C] checks on 55355 cases.)

- **Lemma DV (where the two laws differ).** `lcm D(x) = b c_S(x) - a c_g(x)` for every `L`-window `x`. Hence `D(x) != 0` whenever `a` does not divide `c_S(x)` (and symmetrically for `b`), and at most `g0` distinct windows of `S` have a positive count divisible by `a`. (Verifier [D] checks on the same 55355 cases.)

### The residual, narrowed (Theorem R, proved)

**Theorem R.** Let `g` be a near-twin of the truth `S` lying in the residual class (R1)–(R3) of Theorem 5 of `uniform-near-twin-contest-506.md`. Then:

1. **Lengths:** `g0 = gcd(|S|, |g|) < sqrt(L/5.5 x 10^8)` and both length quotients `a, b > sqrt(5.5 x 10^8 L) > 5.5 x 10^8`. In particular `g0 = 1` whenever `L < 2.2 x 10^9`.
2. **Short first difference:** the first differing level satisfies `k <= g0 < sqrt(L/5.5 x 10^8)`. Equivalently, the two genomes have **different** level-`g0` laws.
3. **Wide shifts:** the menu's separating set `J` has diameter `k - 1` and `N = L - k + 1 > L (1 - 2 x 10^-9)`. So the alternative "the separating set spans nearly the whole read" of (R3) never occurs; (R3) for `f_* = lcm D_J` instead forces `beta(f_*) > 2.1 x 10^7 g0^2 (1 - 2 x 10^-9) - 1 (>= 2.09 x 10^7)`, and every product contrast of the menu fails its own certificate as well.
4. **Spread-out difference:** all but at most `g0` of the distinct `L`-windows of `S` (and of `g`) carry a non-zero `D`; the windows of `S` where `D = 0` all have counts that are positive multiples of `a > 5.5 x 10^8`.
5. **Low short-range complexity (if `k >= 2`):** `S` and `g` have at most `g0` distinct `(k-1)`-windows, and every `(k-1)`-window count of `S` (of `g`) is a multiple of `|S|/|d| >= a` (of `|g|/|d| >= b`), with `|d|` as in Lemma K.

*Proof.* (1) Lemma GCD. (2) Lemma K (with `S, g in C_B` primitive and `p_S != p_g`, Lemma D). (3) Lemma GJ; `k - 1 < sqrt(L/5.5 x 10^8)` and `L > 5.5 x 10^8` give `(k-1)/L < 1/sqrt(5.5 x 10^8 L) < 2 x 10^-9`. Corollary A's failure forces the displayed bound. (4) Lemma DV and `P_S(L) >= min(L + 1, h)` (Lemma MH). (5) Lemma K's proof: `c_S^{(k-1)} = a' d` with `a' = |S|/|d|` and `|d| <= g0`.

**So the residual question is now a pure spread question about pairs with coprime-like lengths (`g0` tiny), whose window statistics differ already at a short stretch length, and whose main score drifts enormously along the genome (spread above `2.1 x 10^7` times `gcd^2`).**

### Judgement: two-region model (not proved)

[judgement, corrected per repair R-NR-2] In a two-region model (genome consists of two long stretches of different letter composition), the score's spread is about `beta ~ L rho (1 - rho) |Delta c|^2`, and the gain is about `Gamma ~ lcm^2 (rho - rho')^2 / (8 rho (1 - rho))`. The model gives `(1 + beta) Gamma ~ Phi L / 8`, and with Lemma LC the `f_*` certificate succeeds whenever `(1 + beta) Gamma / (N Phi) <= c_m C`, `c_m = lambda^{2m}/(288 m (1 + m^2))` (corrected denominator; earlier printed `399.3 m (1 + m^2)` was twice the sharp one). So in this model there is no residual pair for any `L`. The inequality "gain times spread `<= c L`" with gain measured against the bare minimum is likely false for two-region pairs with large `Phi`; the right target is `(1 + beta(f_*)) Gamma <= c_m N Phi(f_*)`, which is weaker and suffices for every `L`. This is a heuristic for one model, not a theorem.

**Corollary N1.** If `p_S^{(L-1)} = p_g^{(L-1)}` (equal `(L-1)`-window laws), then `g0 >= L`, so (R2) fails and the one-marginal contest is certified under the promise for every `L`. More generally (R2) fails whenever the two laws agree at some level `j >= sqrt(L/5.5 x 10^8)`.

**Proposition E (a near-twin family with equal `(L-1)`-window laws).** For `L >= 3` and `a >= 1` let `S_a = A^a (A^{L-2} C)^a`, of length `aL`. Then:
1. `S_a in C_506(L)`, and its `(L-1)`-spectrum is `a` times the indicator of `L` windows (`A^{L-1}` and the `L - 1` rotations of `A^{L-2}C`); so `S_a, S_{a'}` have equal `(L-1)`-window laws for all `a, a'`, and `gcd(aL, a'L) >= L`.
2. For `b = a + 1`: `lcm = a b L` and `lcm D = -(e_A - e_C) (x) e_{A^{L-2}} (x) (e_A - e_C)` (entries `-1` at `A^L` and `C A^{L-2} C`, `+1` at `A^{L-1} C` and `C A^{L-1}`); the first differing level is `L`, `J = {1, L}`, `N = 1`.
3. `Gamma(S_a, S_{a+1}) = D_B lcm^2 <= U := lambda^4 Sigma/2 = 80612.2...` for every `L >= 3`, `a >= 1`, where `Sigma = 212463.2...` is the exact rational of the proof. In particular `Gamma < G0` (Theorem G resolves the pair) for every `L`.
4. With `B = (a + 1) L`, `S_{a+1}` is a near-twin of `S_a` (and conversely) as soon as `U (a + 1) < kappa a^2`, which holds for every `a >= a0 = 25486781130667` (about `2.5 x 10^13`, exact with a rigorous lower bound on `kappa`).

*Proof.* (1) Window counts and Eulerian circuit / uniqueness of the fibre (one rotation class). (2) Count difference `b c_{S_a} - a c_{S_b}`. (3) `chi^2` bound and `D_B <= U / lcm^2`. (4) `D_B <= U / lcm^2` and `kappa L / B^3 = kappa / (b^3 L^2)`; `U / lcm^2 = U / (a^2 b^2 L^2)`; the inequality `U (a + 1) < kappa a^2` gives the threshold.

[numerical] The true gain is far below `U` for small `L`: exact read laws give `Gamma = 2.47, 4.84, 10.1` at `L = 3`, `a = 2, 8, 32`, and `4.64, 9.10, 18.6` at `L = 6` ([F]). The bound `U` is valid but loose by about 57x: the exact structural `chi^2 lcm^2 / 2` grows with `L` and levels off near `1.41 x 10^3` (72 at `L = 3`, 563 at `L = 1000`, 1392 at `L = 10^5`, 1412 at `L = 10^6`), and `Gamma <= 281` on the audited grid `L <= 3000`. So route (2) gives exactly the requested kind of pair (equal `(L-1)`-window laws, large length quotients, a genuine near-twin, `N = 1`, every shift-aggregated contest useless) for **every** read length, and it is harmless twice over: its gain is bounded by an absolute constant, and its lengths share the factor `L`.

**Corollary F'.** [proved]
- *Theorem P pairs, any two members.* `S_k, S_{k+j}` have lengths `kp, (k+j)p` with `p = 2^r >= L`, so `g0 >= p >= L` and (R2) fails (Corollary N1): every such pair is resolved by Theorem 5(3)(b), for every `L`, adjacent or not.
- *One-`C` pairs, any two lengths.* For `S = A^{h-1}C, g = A^{h'-1}C` with `L + 1 <= h < h'`, the first differing level is 1, `J` is a singleton, and the menu's `f_* = ((h'-h)/g0)(e_C - e_A)` has `<e_C - e_A, D_J> = 2(h' - h)/(h h') >= 2/lcm`, `Var(W) <= 1`, `E f(Y)^2 <= 1`, `R = 2L` and `lcm >= h' >= L + 2`, so `e >= 0.205 L / lcm^2`; under the promise `n_2 e >= 0.1 C c_B t - 1 >> 2.08 t`. So all one-`C` pairs are resolved for every `L`.

This replaces the auditor's sketch (judgement) for the non-adjacent pairs by a proof. Theorem 5(2) for a truth in these families still needs all of its near-twins resolved, and the full set of near-twins of such a truth is not known (only that each lies outside or inside the residual according to Theorem R).

**Repairs applied in the merged version (R-NR-1..R-NR-8):**

- **R-NR-1 (spread lower bound, sketch -> audit).** The original version claimed "above about `2 x 10^7` for the main score (proved), and, by an audit sketch not proved here, also for the alternative scores when reads are shorter than about `2.2 x 10^9` letters". Repaired: the proven bound `beta(f_*) > 2.09 x 10^7 g0^2 (1 - 2 x 10^-9) - 1` (Theorem R(3)) is now stated explicitly; the "audit sketch" for alternative scores is replaced by a reference to the model estimate, not a proved claim.

- **R-NR-2 (two-region judgement correction).** The two-region estimate paragraph was rewritten to correct the inequality direction and the role of `Phi`: the earlier version compared against the bare minimum `Phi = 2^m` used by (R1) and `Q_B`; the corrected version keeps `Phi = ||lcm D_J||^2` and uses the weaker but valid inequality `(1 + beta(f_*)) Gamma <= c_m N Phi(f_*)`, which suffices for every `L` and is the right target for the model.

- **R-NR-3 (gain table loose bound).** The numerical gain table was annotated: `U` is valid but loose by about 57x; the exact structural `chi^2 lcm^2 / 2` levels off near `1.41 x 10^3`; `Gamma <= 281` on the audited grid `L <= 3000`. The earlier printed denominator `399.3 m (1 + m^2)` was corrected to the sharp `288 m (1 + m^2)` (per repair R-SG-1 of `spread-gain-506-review.md`).

- **R-NR-4 (more generally, any two Theorem P words).** Proved: any two Theorem P words, with any de Bruijn background `u` and any orders `r, r'` with `2^r, 2^{r'} >= L`, have `g0 >= min(p, p') >= L`, so every such pair fails (R2) and is resolved by Theorem 5(3)(b). Same argument as Corollary N1.

- **R-NR-5 (explicit family gain too low).** The explicit family `S_a = A^a (A^{L-2} C)^a` vs `S_{a+1}` has gain `Gamma <= 8.1 x 10^4 < G0` for every `L` (well below the Theorem G threshold), so "equal statistics up to `L - 1`" is not a source of hard pairs. The gain is at most `8.1 x 10^4` (at most `1.85 x 10^5` times the certified minimum), far below the threshold.

- **R-NR-6 (Theorem 5(2) still needs near-twin resolution).** Theorem 5(2) for a truth in the Theorem P or one-`C` families still needs all of its near-twins resolved; the full set of near-twins of such a truth is not known (only that each lies outside or inside the residual according to Theorem R).

- **R-NR-7 (mutate mode built-in mutations).** The verifier's `--mutate` mode asserts the false strengthening `k <= g0 - 1` of Lemma K and fails 61231 checks (first `AC`/`AAC`); this is a built-in mutation detection, not a claim about the proof. The claim "`J` lies in the last `k - 1` positions" fails on every case; a `chi^2` bound 50 times smaller fails; a mis-stated spectrum `(a+1) 1` is detected.

- **R-NR-8 (Theorem P / one-`C` pairs now proved settled).** Corollary F' and the one-`C` computation replace the auditor's sketch (judgement) for the non-adjacent pairs by a proof. Theorem P pairs any two members and one-`C` pairs any two lengths are now resolved for every `L`; the full set of near-twins is not known but each lies outside or inside the residual per Theorem R.

**Verifier:** `verify_506_near_twin_residual.py` — 672300 checks pass (exhaustive small-word checks of Lemmas MH, K, GJ, DV; exact `Fraction` chi-square for Proposition E; rational constants). `--mutate` asserts the false strengthening `k <= g0 - 1` of Lemma K and fails 61231 checks (first `AC`/`AAC`); built-in mutations are detected (R-NR-7). Not covered: Theorem R's use of Corollary A and Theorem 5 (imported, audited), Corollary F' beyond the arithmetic, and Proposition E(3)–(4) for large `L` and `a` except through the exact constant.

## 4. Overall assessment for merge

Both contest-residual notes of priority 6 have been independently audited, with repairs applied in place. The arithmetic and finite checks are verified by the respective verifiers. Neither note claims milestone 2 completion or a general lower bound.

**Repairs summary:**
- R-BLCR-1..R-BLCR-3: threshold precision, guard omission, wording (bl-contest-residual-506.md)
- R-NR-1..R-NR-8: spread lower bound, two-region judgement correction, gain table loose bound, more generally any two Theorem P words, explicit family gain too low, mutate mode, Theorem P/one-`C` pairs now proved settled (near-twin-residual-506.md)

**Overall for merge into `optimal-noisy`: PASS with repairs R-CR-1..R-CR-8 (R-BLCR-1..R-BLCR-3 and R-NR-1..R-NR-8, applied in place).**

No leaf labels are changed, no milestone is claimed, and the scope lock `joint-input-linear-goal-506.md` is respected throughout.

## 5. Evidence

- `python3 -I docs/research/verify_506_bl_contest_residual.py` -> `OK: 3361 checks passed`
- `python3 -I docs/research/verify_506_bl_contest_residual.py --mutate` -> `MUTATION FAIL` (injected boundary mutation detected)
- `python3 -I docs/research/verify_506_near_twin_residual.py` -> `OK: 672300 checks passed`
- `python3 -I docs/research/verify_506_near_twin_residual.py --mutate` -> `FAILED: 61231 of 672300` (built-in mutation of Lemma K); the note's own `--mutate` summary matches
- `python3 scripts/check-research-docs.py` -> passes (required research documentation integrity checks)