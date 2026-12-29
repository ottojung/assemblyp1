# `B = L` log-close rivals: orbit-to-composition combined obstruction (next step) (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-29, branch `research/506-s51-bl-logclose-orbitnext2-20261229`, based on `origin/optimal-noisy`. It is the next small exact step on Family I (B=L log-close rivals) after the orbit note [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md), the profile note [bl-logclose-profile-506.md](bl-logclose-profile-506.md), and the first orbit extension [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md). No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

As in [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md), [bl-logclose-profile-506.md](bl-logclose-profile-506.md), and [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md): `L >= 2`, `S, g in P_L` (primitive circular length-`L` words, singleton own-length `L`-spectrum fibre), not rotations of each other. `mm` Hamming distance, `rot_rho` cyclic rotation, `e_rho := mm(rot_rho g, S)`, `d(g,S)=min_rho e_rho`, `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`, `beta(g,S)=sum_rho f^{e_rho}`. A pair is non-SEP* when `beta(g,S) > 0.40`. `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`, `tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)`. For `L>=2`, `d_log(L)+d2_log(L) <= tau_*(L)` (imported). `D_w(s) := mm(w, rot_s w)`. `Q := sum_{a in {A,C,G,T}} n_a(S) n_a(g)` is the letter-count overlap, so `sum_rho e_rho = L^2 - Q`.

## 2. Imported facts used

- Imported Lemma S ([tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)): `beta(g,S)>0.40` implies `d(g,S) < d_log(L)` and both `S,g` have a nonzero shift with self-distance `< tau_*(L)`.
- [bl-logclose-profile](bl-logclose-profile-506.md) Proposition: for non-SEP* pairs, `e_(1)=d(g,S) < d_log(L)`, `e_(2) < d2_log(L)`, `e_(1)+e_(2) < tau_*(L)`; profile-sum identity `sum_rho e_rho = L^2 - Q`; and polarization.
- [bl-logclose-orbit](bl-logclose-orbit-506.md) Proposition: for non-SEP* pairs, with `rho1,rho2` attaining the two smallest profile values, `delta := rho2-rho1 (mod L)` is nonzero, `D_g(delta) <= e_(1)+e_(2) < tau_*(L)` and `D_g(delta) >= 2` (primitivity); the orbit `O_delta = {rho1 + k delta mod L}` has size `m = L/gcd(L,delta)`; along it `D_g(k delta) <= k D_g(delta)` and `|e_{rho1+(k+1)delta}-e_{rho1+k delta}| <= D_g(delta)`, hence `e_{rho1+k delta} <= e_(1)+k D_g(delta)`.
- [bl-logclose-orbitnext](bl-logclose-orbitnext-506.md) Lemmas 1-6: universal `Q >= 2L - tau_*(L) + 1`; `m = 2` threshold when `Q < 3L - 4 tau_*(L) + 4`; small-gcd `Q + a >= 2L + R_full(D,e1)` with `R_full = sum_{k=2}^{t}(L - e1 - kD)`; close-point count `N_close(tau_*)`; combination.

## 3. New exact lemmas (next step)

Let `e1 := e_(1)`, `e2s := e_(2)` (second sorted profile value), `a := e1 + e2s`, `D := D_g(delta)`, `m := L/gcd(L,delta)`. All statements assume a non-SEP* B=L rival pair. Labels: [proved] unless noted.

### Lemma N1 (Full-orbit reduction) [proved]

Along the entire orbit, the Lipschitz upper bound `e_{rho1+k delta} <= e1 + k D` (for `k = 0, ..., m-1`) gives

`Q >= R_fullorbit := sum_{k=0}^{m-1} max(0, L - (e1 + k D))`.

Equivalently, `Q >= m L - sum_{k=0}^{m-1} min(L, e1 + k D)`.

*Proof.* The orbit has `m` points, each at most `min(L, e1+kD)`; the remaining `L-m` profile positions are at most `L`. Hence `L^2 - Q = sum_rho e_rho <= (L-m)L + sum_{k=0}^{m-1} min(L, e1+kD)`. Rearranging yields the claim. QED.

*Scope note.* This is the full-orbit analogue of the `k=2..m-1` reduction `R_ub` in [bl-logclose-orbitnext](bl-logclose-orbitnext-506.md) Lemma 2, but it keeps the first two orbit points under their Lipschitz caps rather than replacing them by the exact values `e1,e2s`. It is not uniformly comparable to the orbitnext Lemma 2 bound `Q + a >= 2L + R_ub`: it keeps the first two orbit points under their Lipschitz caps instead of replacing them by the exact values `e1, e2s`; Lemma N2 takes the maximum of the two lower bounds. It is self-contained and monotone in `D`.

### Lemma N2 (Combined Q lower bound) [proved]

Combining Lemma N1 with the orbitnext Lemma 2 reduction `Q + a >= 2L + R_ub` (where `R_ub = sum_{k=2}^{m-1} max(0, L - (e1 + k D))`), every non-SEP* pair satisfies

`Q >= max( 2L - a + R_ub,  R_fullorbit )`.

In particular, `Q >= 2L - a + R_ub` (the orbitnext bound) and `Q >= R_fullorbit` (Lemma N1) hold simultaneously.

*Proof.* Both lower bounds are proved; `Q` is at least their maximum. QED.

### Lemma N3 (Orbit mass upper bound) [proved]

The orbit sum is at least `m e1` (each orbit point has value at least `e1`, the global minimum). Therefore

`Q <= L^2 - m e1`.

Combining with Lemma N1 gives the necessary (and checkable) inequality

`R_fullorbit <= L^2 - m e1`.

*Proof.* `sum_{k=0}^{m-1} e_{rho1+k delta} >= m e1`, so the total sum `L^2 - Q >= m e1 + 0` (non-orbit terms nonnegative), i.e. `Q <= L^2 - m e1`. Together with Lemma N1, `R_fullorbit <= Q <= L^2 - m e1`. QED.

### Lemma N4 (Flat minimum along the orbit) [proved]

Let `e2s := e_(2)` be the second sorted profile value. If `e2s > e1` and `D > 0`, then for every integer `k` with `0 <= k <= floor((e2s - 1 - e1)/D)` we have `e1 + k D < e2s`, so the Lipschitz bound forces

`e_{rho1+k delta} <= e1 + k D < e2s`.

Since `e2s` is the second-smallest profile value overall, any such orbit point must attain the minimum `e1`. Hence at least

`N_flat := min( m, floor((e2s - 1 - e1)/D) + 1 )`

orbit points have profile value exactly `e1`. If `e2s = e1` (a tie at the minimum), then `N_flat >= 1` trivially (rho1 is a minimizer on the orbit); the global multiplicity of `e1` is at least 2, but those minimizers need not lie on the orbit.

*Proof.* For `k <= floor((e2s-1-e1)/D)`, we have `e1 + kD <= e2s - 1 < e2s`. By the orbit Lipschitz (imported), `e_{rho1+k delta} <= e1 + kD < e2s`. Since `e2s` is the second smallest value in the whole profile, no value can lie strictly between `e1` and `e2s`; therefore the orbit point's value equals `e1`. Counting `k = 0, ..., floor((e2s-1-e1)/D)` but capped by the orbit size `m` gives `N_flat`. QED.

### Lemma N5 (Combined necessary conditions) [proved]

Combining Lemmas N1-N4 with the orbitnext results:

1. Every non-SEP* B=L rival pair satisfies `Q >= max(2L - a + R_ub, R_fullorbit)` and `Q <= L^2 - m e1`, so `R_fullorbit <= L^2 - m e1`.
2. If `e2s > e1`, at least `N_flat` orbit points are flat at the minimum `e1`; in particular, if `D` is small then many orbit points are forced to be minimizers.
3. The universal floor `Q >= 2L - tau_*(L) + 1` (orbitnext Lemma 1) still applies; the `m = 2` threshold and small-gcd `R_full` constraints (orbitnext Lemmas 3 and 5) still apply.

No emptiness conclusion follows: these are necessary conditions, not failure certificates.

## 4. Quantitative reading

- Full-orbit floor: `R_fullorbit = sum_{k=0}^{m-1} max(0, L - e1 - kD)`. For `D = 1` this is about `L^2/2` (when `m = L`), so `Q` must be at least about `L^2/2` in the densest near-period case. This is compatible with `Q <= L^2` but forces very close letter counts.
- Upper side: `Q <= L^2 - m e1`. For `e1 = O(log L)` and `m` large, this is about `L^2`, so it is not restrictive by itself; the force comes from the lower bound.
- Flat minimum: if `D` is small, `floor((e2s-1-e1)/D)` is large, so many orbit points are forced to be minimizers. This is a strong structural statement about near-periodic rivals: their closest-alignment orbit is largely flat at the minimum distance.
- The two bounds together (`R_fullorbit <= L^2 - m e1`) are checkable and tight enough to constrain `D` relative to `e1, e2s, m`.

## 5. What this does not claim

- No claim that Family I is empty.
- No closure of the B=L residual or of milestone 2.
- No general lower bound; Lemmas N1-N5 are necessary conditions on non-SEP* pairs, not failure certificates.
- No Lean-checked statement.
- No leaf label upgrade; the verifier is a finite sanity check.

## 6. Evidence / verifier

Finite verifier: [verify_506_bl_logclose_orbitnext2.py](verify_506_bl_logclose_orbitnext2.py). It checks:

- [A] imported identities (sum identity, `d_log + d2_log <= tau_*`) and constants (regression from prior notes).
- [B] Lemma N1 `Q >= R_fullorbit` on exhaustive small `L` and seeded larger `L`.
- [C] Lemma N2 combined lower bound `Q >= max(2L - a + R_ub, R_fullorbit)`.
- [D] Lemma N3 upper bound `Q <= L^2 - m e1` and combined `R_fullorbit <= L^2 - m e1`.
- [E] Lemma N4 flat-minimum count on exhaustive small `L` and seeded larger `L`.
- [F] Lemma N5 combination sanity (lower <= upper).
- [G] mutation: `python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py --mutate` prints `MUTATION FAIL` and exits 1.

Run: `python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py` prints `OK`.

## 7. Recommended next packet

Use the flat-minimum count and the combined bounds to constrain `D`: either show that the forced flat orbit (many minimizers) is incompatible with primitivity of `g` (a primitive word cannot have too many rotations at the same minimum distance from `S`), or exhibit a candidate pair meeting all constraints. Combine with the near-twin (Family II) spread case for a unified residual treatment.

## Ledger

**Question:** Extend the B=L log-close orbit constraints (orbitnext) by combining the full-orbit Lipschitz reduction with the orbit mass upper bound and the flat-minimum count, to obtain checkable necessary conditions on `Q`, `D`, and the orbit structure of non-SEP* B=L rival pairs.

**Result:** Lemmas N1-N5: every non-SEP* B=L rival pair satisfies `Q >= max(2L - a + R_ub, R_fullorbit)` and `Q <= L^2 - m e1`, hence `R_fullorbit <= L^2 - m e1`; if `e2s > e1`, at least `N_flat = min(m, floor((e2s-1-e1)/D)+1)` orbit points are flat at the minimum `e1`. No emptiness or closure claim.

**Epistemic class:** [proved] for Lemmas N1-N4 by elementary counting/triangle inequality plus imported orbit/profile propositions; [numerical] for the small-L checks; no Lean-checked statement.

**Assumptions:** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon = 1/20`; imported Lemma S, profile and orbit propositions and orbitnext Lemmas 1-6; `g,S in P_L` primitive; `L >= 2`.

**Evidence:** [verify_506_bl_logclose_orbitnext2.py](verify_506_bl_logclose_orbitnext2.py) (`OK`); `--mutate` fails; `scripts/check-research-docs.py` (to be run).

**Failed approaches:** none new; this packet extracts necessary conditions, not a closure.

**Recommended next packet:** Constrain `D` via the forced flat orbit and test compatibility with primitivity; or combine with Family II spread case.

**Branch:** `research/506-s51-bl-logclose-orbitnext2-20261229`
**Commit:** (this commit)

Overall for merge into optimal-noisy: **not audit-ready; unaudited research note.**
