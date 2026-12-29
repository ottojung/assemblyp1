# `B = L` contest residual: log-close rivals (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-25, branch `research/506-s51-blcontest-20261225`, based on `origin/optimal-noisy` at `950bada8e`. It records, in one place, the remaining `B = L` contest residual of the length-ordered tournament route, as the scope lock asks for priority 6: "B=L contest residual (log-close rivals) - precise statement and obstruction". No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

`L >= 2` is the read length, `S in C_506(L)` a truth of length `|S| = L` (a primitive circular word of length `L` with singleton own-length `L`-spectrum fibre, i.e. `S in P_L` in the notation of [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §0). Reads are independent uniform-start cyclic `L`-windows seen through the exact `1/20` symmetric substitution channel. `N*(B, L, delta)` is the unrestricted minimax sample requirement over the class with length at most `B` (comparator may know `B`); `t = log2(1/delta) >= 3`. `k` is the fast-family size, `R(k) = 4.02/ln 2 + 42 + 6 log2 k`, and `C` is the family constant (`C >= 18 * 2^4140 + 1` for every family containing `SHORT`, [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §1.3).

For two length-`L` words `g, g'`, `mm` is Hamming distance, `D_w(s) = mm(w, rot_s w)`, `d(g, g') = min_rho mm(g', rot_rho g)`, `f = (sqrt(57) + 1)/30`, and `beta(g, g') = sum_{theta in Z_L} f^{mm(rot_theta g', g)}`. The profile is symmetric and rotation-invariant; `beta <= L f^{d(g,g')}`. `d_0(L) = ceil(ln(8L)/1.255)` and `tau_*(L) = ceil((ln(2.5L) + ln(8.7L))/1.255)`. A word is `tau_*(L)`-separated if `D_w(s) >= tau_*(L)` for every `s != 0`. A pair of non-rotations is SEP* if a deterministic fixed-point computation gives `beta^ <= 0.405` with `|beta^ - beta| <= 0.005` (so `beta <= 0.41`); SEP* implies the cheap majority-vote contest of Lemma C of [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (imported). [imported: tournament-bl-logsep-506.md, §§1-3]

## 2. Settled part

### 2.1 Cheap phase / LO-CP size threshold (imported)

[imported: list-completeness-map-v2-506.md, §4 "Fast for every truth below a constant size (cheap phase, LO-CP)"; length-ordered-tournament-506.md, Theorem LO-F(3)(d) / Proposition LO-CP as named there] For family size `k <= 128`, every listed truth with

`|S| <= (1 - 10^-6)(1 - 1/C) * C / R(k)`

is resolved by the cheap phase alone. At `|S| = L` this is the explicit size condition

`L <= L_cp(C,k) := (1 - 10^-6)(1 - 1/C) * C / R(k)`.

Numerical values [numerical, exact rational brackets; map v2 §4]: at the family constant `C >= 18 * 2^4140 + 1`, `L_cp` is `2^4137.857` for `k = 39` and `2^4137.831` for `k = 46`; at the smallest admissible contest constant `C = C_LO(k)`, `L_cp` is `8.58 * 10^12` for `k = 39` and `9.95 * 10^12` for `k = 46`.

This settles the whole `B = L` contest residual below `L_cp(C,k)`: below that size there is no `B = L` contest obstruction (the cheap phase resolves the truth, provided it is listed). It does **not** settle any `L > L_cp(C,k)`.

### 2.2 SEP* cheap vote for `tau_*(L)`-separated truths (imported)

[imported: tournament-bl-logsep-506.md, Lemma S, Corollary, Theorem SEP*-TOUR] If `S` is `tau_*(L)`-separated, then for every length-`L` non-rotation `g` the pair `(S, g)` is SEP* (Lemma S contrapositive: `beta(g,S) > 0.40` would force a non-zero shift of `S` with `D_S(s) < tau_*(L)`). Therefore `SEPTOUR*_L` (the tournament with SEP replaced by SEP*) resolves every `tau_*(L)`-separated truth with probability at least `1 - delta` at `n >= C N*(L,L,delta)`: no exact contest is run, and the vote phase costs `O(k^2 m_1 L^2) = O(nL)` (Theorem SEP*-TOUR items 1-3). This is a cheap contest in the per-pair sense (majority of `m_1 = ceil(ln(4k/delta)/0.0162)` votes), and it applies at every `L`, including `L > L_cp(C,k)`.

## 3. The residual (precise obstruction)

Write `U_BL(n, delta; k, C)` for the `B = L` contest residual: listed truths `S in C_506(L) \ U(a)`, `|S| = L`, that are not resolved at family size `k`, read count `n >= C N*(L,L,delta)`, and confidence `delta` by the sufficient conditions recorded in [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §4.

**Proposition (B=L residual boundary).** [proved here by composition of imported audited statements] Fix `k <= 128` and an admissible family constant `C`. For every `S in P_L` and every `n, delta` in the LO-F regime with `n >= C N*(L,L,delta)`:

(a) `S notin U_BL(n,delta;k,C)` if `L <= L_cp(C,k)` (LO-CP cheap phase).

(b) `S notin U_BL(n,delta;k,C)` if `S` is `tau_*(L)`-separated (SEP* cheap vote, at `n >= C N*(L,L,delta)`).

(c) Consequently, a necessary condition for `S in U_BL(n,delta;k,C)` is the conjunction

* `L > L_cp(C,k)`;
* `S` is not `tau_*(L)`-separated: some `s != 0` has `D_S(s) < tau_*(L) = ceil((ln(2.5L) + ln(8.7L))/1.255)`;
* there exists a length-`L` rival `g in P_L`, not a rotation of `S`, such that the pair `(g,S)` is not SEP* (no SEP* certificate: `beta^ > 0.405`, hence `beta(g,S) > 0.40`); and
* the LO-F table/promise guards do not already resolve it: `4^L (L + 1) > n` and no `B' > L` has `n >= C N*(B', L, delta)` [imported: list-completeness-map-v2-506.md, §4].

(d) (**Log-close obstruction, imported from Lemma S.**) For every rival `g` witnessing the non-SEP* condition in (c) (so `beta(g,S) > 0.40`), both of the following hold:
* `d(g, S) = min_rho mm(g, rot_rho S) < d_log(L) := ln(L/0.40)/1.255` (the two words agree except at fewer than `d_log(L)` positions, up to the best rotation); and
* both `S` and `g` have a non-zero shift with self-distance `< tau_*(L)` (each is `O(ln L)`-near-periodic).

*Proof.* (a) is §2.1. (b) is §2.2: under the SEP*-TOUR guarantee the truth is resolved with probability at least $1-delta$ and no exact contest is run; in particular the LO-F sufficient-condition menu resolves it (SEP* is a listed menu item in map v2 §4). (c) is the contrapositive of (a),(b) together with the definition of SEP* failure (`beta^ > 0.405` implies `beta > 0.40`, and conversely non-SEP* in the residual means no SEP* certificate) and the two map-v2 §4 guards. (The map records the residual as `beta > 0.405`; the formally sufficient non-SEP* obstruction used here is `beta(g,S) > 0.40$.) (d) is Lemma S of [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) applied to a non-rotation pair with `beta(g,S) > 0.40$.  QED.

## 4. Quantified boundary

The boundary is explicit:

- size threshold: `L_cp(C,k) = (1 - 10^-6)(1 - 1/C) * C / R(k)`, `R(k) = 4.02/ln2 + 42 + 6 log2(k)`.
- self-near-period threshold: `tau_*(L) = ceil((ln(2.5L) + ln(8.7L))/1.255) = Theta(ln L)`.
- rival-closeness threshold: `d_log(L) = ln(L/0.40)/1.255 = Theta(ln L)`.
- vote/profile threshold: `beta > 0.405` (not SEP*); equivalently the sufficient cheap condition is `beta^ <= 0.405`.

For reference, at `L=10^6`, `tau_*(L)=25` and `d_log(L) < 12`; at `L=2^4138` the cheap-phase size threshold is already passed at the family constant, but the obstruction still requires the two log-closeness / log-near-periodicity conditions. The obstruction is therefore a **log-close, log-near-periodic** same-length rival condition, not merely a large-`L` condition.

## 3.3 B>L near-twin residual

As a necessary obstruction condition beyond the cheap phase and SEP*/near-twin sufficient conditions, a truth `S` with `|S| = L` can remain unresolved only if it has a near-twin `g` of length `|g| > L` satisfying the following:

1. **Length-gcd bound:** `g0 = gcd(L, |g|) < sqrt(L / 5.5 × 10^8)`, and both quotients `a = L / g0`, `b = |g| / g0 > sqrt(5.5 × 10^8 L) > 5.5 × 10^8`. In particular `g0 = 1` whenever `L < 2.2 × 10^9`.

2. **Short first difference:** the two genomes have different level-`g0` laws, with the first differing window at level `k <= g0`.

3. **Wide shifts:** the menu separating set `J` has diameter `k-1`, `N = L - k + 1 > L(1 - 2 × 10^-9)`; and `beta(f_*) > 2.09 × 10^7` (more precisely `> 2.1 × 10^7 g0^2 (1 - 2 × 10^-9) - 1`), with every product contrast failing its certificate.

4. **Spread-out difference:** all but at most `g0` of the distinct `L`-windows of `S` (and of `g`) carry non-zero `D`; windows with `D = 0` have counts positive multiples of `a > 5.5 × 10^8`.

5. **Low short-range complexity** (if `k >= 2`): at most `g0` distinct `(k-1)`-windows, with counts multiples of `L/|d| >= a`.

So Family II is a **tiny-gcd, short-first-difference, huge-spread** cross-length pair condition. This is a necessary-condition obstruction, not a failure certificate. No member of this residual family is known beyond the fixed sizes settled by the cheap phase.

## 5. What this does not claim

- No claim that `U_BL` is empty.
- No claim that any `tau_*`-non-separated truth is unresolved in the full tournament (a non-SEP* pair may still be resolved by another LO-F menu item or by an exact contest; the proposition gives a necessary obstruction, not a failure certificate).
- No claim about the existence of `B > L` near-twin residual pairs; the above conditions describe a necessary obstruction shape that has not been exhibited for the given model. No member of the residual family is known beyond the fixed sizes settled by the cheap phase.
- No claim of milestone 2 completion.
- No new probabilistic or combinatorial closure argument; the above are necessary-condition obstructions derived from imported audited statements plus arithmetic.

## 6. Evidence / verifier

The finite verifier [verify_506_bl_contest_residual.py](verify_506_bl_contest_residual.py) checks the arithmetic/finite claims used in the boundary:

- [A] $R(k)$ formula and the table values used here ($k=39,46$) against exact rational/log brackets; $L_cp$ monotonicity in $C$ and the reported $k=39,46$ numbers at the family constant / $C_LO$ scale.
- [B] $f=(sqrt(57)+1)/30$ brackets, $ln(1/f)>=1.255$, and $beta <= L f^d$ implies the $d_0$ formula; $d_log(L)$ and $tau_*(L)$ formula values on a grid and selected points.
- [C] Lemma-S style finite witness: exhaustive small-$L$ check that for random/structured non-rotation pairs with $beta>0.40$ (upper-bracket computation) the two conclusions $d < d_log(L)$ and both self-distances $< tau_*(L)$ hold (sanity check, not the proof).
- [D] Composition sanity: for sampled $tau_*(L)$-separated words, every non-rotation pair is SEP* by the beta bound; for sampled non-separated words, non-SEP* witnesses satisfy the log-close obstruction.

The proof of Proposition (a)-(d) is the composition recorded above; [C],[D] are finite sanity checks only.

Run: `python3 -I docs/research/verify_506_bl_contest_residual.py` (prints `OK`). Mutation: `python3 -I docs/research/verify_506_bl_contest_residual.py --mutate` (prints `MUTATION FAIL` and exits nonzero).

## References

- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (LO-CP / residual summary, §4)
- [length-ordered-tournament-506.md](length-ordered-tournament-506.md) (LO-F / cheap-phase route)
- [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (SEP vote, Lemma C/V1/V2)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) (Lemma V3, SEP*, Lemma S, SEPTOUR*)
- [tournament-composition-506.md](tournament-composition-506.md) (tournament composition)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock)
