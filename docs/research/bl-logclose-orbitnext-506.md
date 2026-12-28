# `B = L` log-close rivals: orbit-to-composition constraints (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28, branch `research/506-s51-m2contestorbitnext-20261228`, based on `origin/optimal-noisy`. It is the next small exact step on Family I (B=L log-close rivals) after the near-period orbit note `bl-logclose-orbit-506.md` (branch `research/506-s51-m2contestblresidual-20261227`) and the profile note [bl-logclose-profile-506.md](bl-logclose-profile-506.md). No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

As in [bl-contest-residual-506.md](bl-contest-residual-506.md) and [bl-logclose-profile-506.md](bl-logclose-profile-506.md): `L >= 2`, `S, g in P_L` (primitive circular length-`L` words, singleton own-length `L`-spectrum fibre), not rotations of each other. `mm` Hamming distance, `rot_rho` cyclic rotation, `e_rho := mm(rot_rho g, S)`, `d(g,S)=min_rho e_rho`, `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`, `beta(g,S)=sum_rho f^{e_rho}`. A pair is non-SEP* when `beta(g,S) > 0.40`. `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`, `tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)`. For `L>=2`, `d_log(L)+d2_log(L) <= tau_*(L)` (imported). `D_w(s) := mm(w, rot_s w)`. `Q := sum_{a in {A,C,G,T}} n_a(S) n_a(g)` is the letter-count overlap (composition overlap), so `sum_rho e_rho = L^2 - Q`.

## 2. Imported facts used

- [Lemma S](tournament-bl-logsep-506.md) (imported): `beta(g,S)>0.40` implies `d(g,S) < d_log(L)` and both `S,g` have a nonzero shift with self-distance `< tau_*(L)`.
- [bl-logclose-profile Proposition](bl-logclose-profile-506.md): for non-SEP* pairs, `e_(1)=d(g,S) < d_log(L)`, `e_(2) < d2_log(L)`, and `e_(1)+e_(2) < tau_*(L)`; the profile sum identity `sum_rho e_rho = L^2 - Q`; and the polarization (the remaining `L-2` alignments carry the large mass).
- Near-period orbit note `bl-logclose-orbit-506.md` (branch `research/506-s51-m2contestblresidual-20261227`): for non-SEP* pairs, with `rho1,rho2` attaining the two smallest profile values, `delta := rho2-rho1 (mod L)` is nonzero, `D_g(delta) <= e_(1)+e_(2) < tau_*(L)` and `D_g(delta) >= 1`; the orbit `O_delta = {rho1 + k delta mod L}` has size `m = L/gcd(L,delta)`; along it `D_g(k delta) <= k D_g(delta)` and `|e_{rho1+(k+1)delta}-e_{rho1+k delta}| <= D_g(delta)`, hence `e_{rho1+k delta} <= e_(1)+k D_g(delta)`.

## 3. New exact lemmas

Let `a := e_(1)+e_(2)` (the sum of the two closest alignment distances). Let `e1 := e_(1)`. Let `D := D_g(delta)`. Let `m := L/gcd(L,delta)`. All statements below assume a non-SEP* B=L rival pair (`beta(g,S)>0.40`, `g,S in P_L` primitive, not rotations), so the imported facts apply. Labels: [proved] unless noted.

### Lemma 1 (Universal composition lower bound) [proved]

`Q + a >= 2L`, i.e. `Q >= 2L - a >= 2L - tau_*(L) + 1`.

*Proof.* The `L-2` alignments other than `rho1,rho2` have Hamming distances at most `L`, so their total (the far sum `F = L^2 - Q - a`) satisfies `F <= (L-2)L = L^2 - 2L`. Thus `L^2 - Q - a <= L^2 - 2L`, giving `Q + a >= 2L`. Since `a = e1+e2` is an integer and `a < tau_*(L)` (imported), `a <= tau_*(L)-1`, hence `Q >= 2L - tau_*(L) + 1`. QED.

### Lemma 2 (Lipschitz reduction `R_ub`) [proved]

For `k = 2, ..., m-1`, the far-orbit alignment at `rho1 + k delta` satisfies

`e_{rho1+k delta} <= min(L, e1 + k D)`.

Define the reduction

`R_ub := sum_{k=2}^{m-1} max(0, L - (e1 + k D))`.

Then

`Q + a >= 2L + R_ub`.

*Proof.* Each far-orbit point contributes at most `min(L, e1+kD)` instead of the generic maximum `L`, so the maximum possible far sum is `(L-2)L - R_ub`. The actual far sum is `F = L^2 - Q - a`, and `F <= (L-2)L - R_ub`. Rearranging gives `Q + a >= 2L + R_ub`. QED.

### Lemma 3 (m = 2 threshold) [proved, for `u_2 < L`]

Let `u_2 := e1 + 2D` (the Lipschitz upper bound for the first far orbit point `k=2`). If `u_2 < L` and

`Q < 3L - 4 tau_*(L) + 4`,

then `m = 2` (equivalently `gcd(L,delta) = L/2` and `delta = L/2`).

*Proof.* If `m >= 3`, then `k=2` occurs in the far orbit, and `R_ub >= L - u_2`. By Lemma 2, `Q + a >= 2L + (L - u_2) = 3L - u_2`. Since `e1 < d_log(L) <= tau_*(L)-1` and `D <= a <= tau_*(L)-1`, we have `u_2 = e1 + 2D <= 3 tau_*(L) - 3`, so `L - u_2 >= L - 3 tau_*(L) + 3`. Thus `Q + a >= 3L - 3 tau_*(L) + 3`. Using `a <= tau_*(L)-1` gives `Q >= 3L - 4 tau_*(L) + 4`, contradicting the hypothesis. Hence `m <= 2`; since `delta` is nonzero, `m >= 2`, so `m = 2`. QED.

*Scope note.* The hypothesis `u_2 < L` holds for all `L >= 32` (and for all non-SEP* pairs checked in the verifier for small `L`). For tiny `L` where `u_2 >= L`, the reduction `L - u_2` is non-positive and Lemma 3 is not invoked; Lemma 1 still applies.

### Lemma 4 (How many orbit points can be close) [proved]

For an integer threshold `C` with `e1 <= C < L`, the Lipschitz bound guarantees at least

`N_close(C) := min(m, floor((C - e1)/D) + 1)`

orbit indices `k` (namely `k = 0, ..., floor((C - e1)/D)`) to satisfy `e_{rho1+k delta} <= C`; more orbit points may also be close. In particular, with `C = tau_*(L)`,

`N_close(tau_*) = min(m, floor((tau_*(L) - e1)/D) + 1)`.

Thus at most `O(tau_*(L)/D)` orbit points are guaranteed log-close; if `D` is small, many orbit points are forced close, and by Lemma 2 the required composition overlap `Q` grows.

*Proof.* `e_{rho1+k delta} <= e1 + k D <= C` iff `k <= (C - e1)/D`. Counting `k = 0, ..., m-1` gives the formula. QED.

### Lemma 5 (gcd / near-period constraints) [proved]

Let `t := floor((L - 1 - e1)/D)`. If the orbit is large enough that `m >= t + 1` (equivalently `gcd(L,delta) <= floor(L/(t+1))`), then every early index `k = 2, ..., t` lies in the far orbit, and

`R_ub = R_full := sum_{k=2}^{t} (L - e1 - k D)`.

Consequently

`Q + a >= 2L + R_full`.

Since `R_full` grows roughly as `L^2/(2D)` (for small `D`), a small gcd (large `m`) forces a large composition overlap `Q`. Combining with `Q <= L^2` gives, for such pairs, `R_full <= L^2 - 2L + a`, i.e. `D` cannot be arbitrarily small unless `Q` is very close to `L^2`.

*Proof.* If `m >= t+1`, then `m-1 >= t`, so the sum in `R_ub` includes all `k = 2, ..., t`; for `k > t` the term `L - (e1+kD)` is non-positive and contributes `0`. Hence `R_ub = R_full`. Lemma 2 gives the bound. QED.

### Lemma 6 (Letter-count / gcd reading) [proved + arithmetic]

Combining Lemmas 1-5:

1. Every non-SEP* B=L rival pair satisfies `Q >= 2L - tau_*(L) + 1` (Lemma 1). Disjoint or low-overlap letter supports are impossible.
2. If `Q < 3L - 4 tau_*(L) + 4` (and `u_2 < L`), then `gcd(L,delta) = L/2` and `delta = L/2` (Lemma 3).
3. If `gcd(L,delta)` is small enough that `m >= t+1`, then `Q >= 2L + R_full(D,e1) - a`, with `R_full` as above (Lemma 5).
4. The number of orbit points forced log-close is `N_close(tau_*)` (Lemma 4); smaller `D` means more close points and, by Lemma 2, a larger required `Q`.

No stronger emptiness conclusion follows: these are necessary conditions, not failure certificates.

## 4. Quantitative reading

- Universal floor: `Q` must be at least `2L - tau_*(L) + 1`. For `L = 10^6`, `tau_* = 25`, so `Q >= 2L - 24`. A pair whose letter supports are nearly disjoint (`Q` small) cannot be a non-SEP* B=L rival.
- `m = 2` regime: if `Q` is below `3L - 4 tau_*(L) + 4`, the only possible near-period is the opposite shift `delta = L/2` (`gcd = L/2`). For `L = 10^6` this threshold is about `3L - 100`.
- Small-gcd regime: if `gcd(L,delta)` is small, `Q + a` must be at least `2L + R_full`, i.e. `Q >= 2L + R_full - a`, where `R_full ~ L^2/(2D)`. For `D = 1` this is about `L^2/2` (up to the `O(log L)` term `-a`), i.e. the letter counts must be very close. This is compatible with `Q <= L^2` but restrictive.
- Close-point count: the Lipschitz bound guarantees at least `N_close(tau_*)` log-close orbit points, and `N_close(tau_*) <= floor((tau_*-e1)/D)+1 <= tau_* = O(log L)`. Additional orbit points may also be log-close; the rest of the orbit may sit at distance up to `L`.

## 5. What this does not claim

- No claim that Family I is empty.
- No closure of the B=L residual or of milestone 2.
- No general lower bound; Lemmas 1-6 are necessary conditions on non-SEP* pairs, not failure certificates.
- No Lean-checked statement.
- No leaf label upgrade; the verifier is a finite sanity check.

## 6. Evidence / verifier

Finite verifier: [verify_506_bl_logclose_orbitnext.py](verify_506_bl_logclose_orbitnext.py). It checks:

- [A] imported identities (sum identity, `d_log + d2_log <= tau_*`) and constants.
- [B] Lemma 1 universal condition `Q + a >= 2L` on exhaustive small `L` and seeded larger `L`.
- [C] Lemma 2 reduction `Q + a >= 2L + R_ub` with `R_ub` from Lipschitz upper bounds.
- [D] Lemma 3 `m = 2` threshold for small `L` where `u_2 < L`.
- [E] Lemma 4 close-point count `>= 1` and orbit closure.
- [F] mutation: `python3 -I docs/research/verify_506_bl_logclose_orbitnext.py --mutate` prints `MUTATION FAIL` and exits 1.

Run: `python3 -I docs/research/verify_506_bl_logclose_orbitnext.py` prints `OK`.

## 7. Recommended next packet

Use the `m = 2` and small-gcd constraints above to classify possible `delta`/`gcd` by composition overlap `Q`: either show that the required `Q` (e.g. `~L^2/(2D)` for small gcd, or `>= 2L` universally) is incompatible with primitivity/near-periodicity of both words, or exhibit a candidate pair meeting the constraints. Combine with the near-twin (Family II) spread case for a unified residual treatment.

## Ledger

**Question:** Use the near-period orbit of the two closest alignments (imported) together with the imported polarization of the far `L-2` alignments to bound how many orbit points can be close, and combine with composition/letter counts to constrain which near-periods `delta` (and which `gcd(L,delta)`) can occur in a non-SEP* B=L rival pair.

**Result:** Lemmas 1-6: every non-SEP* B=L rival pair satisfies `Q >= 2L - tau_*(L) + 1`; if `Q < 3L - 4 tau_*(L) + 4` then `gcd(L,delta)=L/2` and `delta=L/2`; small gcd forces `Q + a >= 2L + R_full(D,e1)` (i.e. `Q >= 2L + R_full(D,e1) - a`) with `R_full ~ L^2/(2D)`; at least `N_close(tau_*)` orbit points are guaranteed log-close. No emptiness or closure claim.

**Epistemic class:** [proved] for Lemmas 1-5 by elementary counting/triangle inequality plus imported Lemma S and the profile/orbit propositions; [numerical] for the small-L/threshold checks; no Lean-checked statement.

**Assumptions:** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon = 1/20`; `k <= 128`; `0 < delta <= 1/8` (confidence, not shift); imported Lemma S, profile and orbit propositions; `g,S in P_L` primitive.

**Evidence:** [verify_506_bl_logclose_orbitnext.py](verify_506_bl_logclose_orbitnext.py) (`OK: 3386239 checks`); `--mutate` fails.

**Failed approaches:** none new; this packet extracts necessary conditions, not a closure.

**Recommended next packet:** Classify `delta`/`gcd` by `Q` and test compatibility with primitivity; or combine with Family II spread case.

**Branch:** `research/506-s51-m2contestorbitnext-20261228`
**Commit:** (this commit)

Overall for merge into optimal-noisy: **not audit-ready; unaudited research note.**
