# `B = L` log-close: E2 (two-mutation) `S`-profile SEP* certificate (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (certificate/obstruction); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31, branch `research/506-s51-bl-logclose-e2-next-20261231`, based on `origin/optimal-noisy`. It gives one next explicit E2/log-close subclass certificate beyond the generic C/R(k) / log-close residual boundary: for a fixed truth `S in P_L`, the self-distance profile of `S` alone certifies that every best-alignment two-mutation rival (`d(g,S)=2`) is SEP*. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

As in [bl-contest-residual-506.md](bl-contest-residual-506.md) and [bl-logclose-profile-506.md](bl-logclose-profile-506.md): `L >= 2`, `S, g in P_L` (primitive circular length-`L` words, singleton own-length `L`-spectrum fibre), not rotations of each other. `mm` is Hamming distance, `rot_rho` is cyclic rotation by `rho mod L`, `e_rho(g,S) := mm(rot_rho g, S)`, `d(g,S)=min_rho e_rho(g,S) = e_(1)`, `D_S(s) := mm(S, rot_s S)`. `f = (sqrt(57)+1)/30`, `ln(1/f) >= 1.255` (imported), and `beta(g,S)=sum_{rho in Z_L} f^{e_rho(g,S)}`. A pair is SEP* when a deterministic fixed-point computation gives `beta^ <= 0.405` with `|beta^ - beta| <= 0.005` (so `beta <= 0.41`); SEP* implies the cheap majority-vote contest of Lemma C of [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (imported). [imported: tournament-bl-logsep-506.md, §§1-3; tournament-bl-sep-506.md Lemma C]

The E2 (two-mutation) subclass is the set of rival pairs with best-alignment distance exactly `2`:

`E2(S) := { g in P_L : g not a rotation of S and d(g,S) = 2 }`.

Equivalently, after rotating `g` to its best alignment, `g` differs from `S` at exactly two positions `i != j` (a two-mutation mismatch pattern); the cyclic gap `p = min(j-i mod L, i-j mod L) in {1, ..., floor(L/2)}` is arbitrary. The "non-adjacent" E2 subclass is the further restriction `p >= 2`.

## 2. S-only profile upper bound

For an integer `m >= 1`, define the `S`-only bounded-mutation bound

`B_m(S) := sum_{rho=0}^{L-1} f^{max(m, D_S(rho) - m)}`.

Note `D_S(0)=0`, so the `rho=0` term is `f^m`. For `rho != 0`, primitivity of `S` gives `D_S(rho) >= 2`.

**Lemma (bounded-mutation S-profile bound).** [proved] Let `m >= 1` and let `g` be any length-`L` circular word with `d(g,S)=m`. Then for every `rho in Z_L`,

`e_rho(g,S) >= max(m, D_S(rho) - m)`,

and consequently

`beta(g,S) <= B_m(S)`.

*Proof.* The lower bound `e_rho(g,S) >= m` is the definition of `d(g,S)=min_rho e_rho(g,S)`. For the self-distance lower bound, by the triangle inequality for cyclic Hamming distance,

`D_S(rho) = mm(S, rot_rho S) <= mm(S, rot_rho g) + mm(rot_rho g, rot_rho S) = e_rho(g,S) + mm(g,S) = e_rho(g,S) + m`,

where the last equality uses rotation invariance `mm(rot_rho g, rot_rho S)=mm(g,S)` and the best-alignment normalization `mm(g,S)=d(g,S)=m` (if needed, rotate `g` first; `beta` and `d` are rotation-invariant). Hence `e_rho(g,S) >= D_S(rho)-m`. Combining the two lower bounds gives `e_rho(g,S) >= max(m, D_S(rho)-m)`. Since `0 < f < 1`, the map `x |-> f^x` is decreasing, so `f^{e_rho(g,S)} <= f^{max(m,D_S(rho)-m)}`. Summing over `rho in Z_L` gives `beta(g,S) <= B_m(S)`. QED.

## 3. E2 certificate / obstruction

**Proposition (E2 S-profile SEP* certificate).** [proved] Fix `S in P_L`, `L >= 2`.

(a) (**S-only certificate.**) If `B_2(S) <= 0.40`, then every two-mutation rival `g in E2(S)` is SEP* (in particular `beta(g,S) <= 0.40`), and therefore the cheap majority-vote contest of Lemma C resolves the pair `(S,g)` at `O(k^2 m_1 L^2)` vote cost (imported Lemma C / SEP*-TOUR route), with no exact contest.

(b) (**Obstruction form.**) Conversely, every non-SEP* two-mutation rival `g in E2(S)` (i.e. `d(g,S)=2` and `beta(g,S) > 0.40`) satisfies

`B_2(S) >= beta(g,S) > 0.40`.

In particular, non-SEP* E2 rivals can exist only for truths `S` whose self-distance profile is heavy enough that `B_2(S) > 0.40`.

(c) (**Bounded-mutation form.**) More generally, for any fixed `m >= 1`, `B_m(S) <= 0.40` certifies every distance-`m` rival of `S` as SEP*; any non-SEP* distance-`m` rival forces `B_m(S) > 0.40`.

*Proof.* (a) Apply the Lemma with `m=2`: `beta(g,S) <= B_2(S) <= 0.40`. Since SEP* is the certified condition `beta^ <= 0.405` (and `beta <= 0.40` is sufficient for the underlying bound used by the cheap vote route), this puts the pair in the cheap SEP* regime; the imported Lemma C / SEP*-TOUR consequence gives the vote resolution. (b) is the contrapositive of the Lemma inequality. (c) is the same argument for general `m`. QED.

*Remark (non-adjacent E2).* The certificate is uniform over the mismatch gap `p` of the two mutations. The non-adjacent subclass (`p >= 2`) is therefore certified whenever `B_2(S) <= 0.40`; the obstruction `B_2(S) > 0.40` is necessary for a non-SEP* non-adjacent E2 rival but not sufficient (it does not determine the gap or the actual letters).

*Remark (scope boundary).* This is an `S`-only sufficient certificate / necessary obstruction for the explicit bounded-mutation subclass. It does not claim that `B_2(S) <= 0.40` holds for all relevant `S`, does not exclude non-SEP* E2 rivals, does not treat `m >= 3`, and does not close the B=L residual or milestone 2.

## 4. Quantitative reading

`B_2(S) = f^2 + sum_{rho!=0} f^{max(2, D_S(rho)-2)}`. Since `f^2 < 0.08123`, the certificate is dominated by how many shifts `rho` have small self-distance `D_S(rho)` (near-periods of `S`). For a `tau_*`-separated truth (`D_S(rho) >= tau_*(L)` for all `rho!=0`), every term except `rho=0` is at most `f^{max(2,tau_*(L)-2)}`, so `B_2(S) <= f^2 + (L-1) f^{max(2,tau_*(L)-2)}`; this is consistent with (and weaker in form than) the imported SEP* separation route, which already certifies all non-rotation rivals for separated `S`. The new content is the explicit S-only certificate/obstruction specialized to the E2 (and bounded-mutation) subclass, usable also when `S` is not fully `tau_*`-separated but its self-distance profile is light enough.

## 5. Evidence / verifier

Finite verifier: [verify_506_bl_logclose_e2_sprofile.py](verify_506_bl_logclose_e2_sprofile.py).
It checks:
- [A] the Lemma inequality `beta(g,S) <= B_m(S)` for sampled/exhaustive small pairs with exact best-alignment distance `m` (including `m=2`, adjacent and non-adjacent gaps);
- [B] the E2 certificate consequence: whenever `B_2(S) <= 0.40`, sampled E2 rivals satisfy `beta(g,S) <= 0.40`;
- [C] the obstruction direction: sampled non-SEP* E2 rivals satisfy `B_2(S) > 0.40`;
- [D] arithmetic sanity for `f`, `f^2`, and the `B_2` formula;
- [E] mutation: `python3 -I docs/research/verify_506_bl_logclose_e2_sprofile.py --mutate` prints `MUTATION FAIL` and exits 1.

Run: `python3 -I docs/research/verify_506_bl_logclose_e2_sprofile.py` prints `OK`.

## 6. What this does not claim

- No claim that Family I (B=L log-close residual) is empty.
- No claim that `B_2(S) <= 0.40` holds for every relevant truth `S`.
- No closure of the B=L residual or of milestone 2.
- No general lower bound.
- No Lean-checked statement.

## References

- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [tournament-bl-sep-506.md](tournament-bl-sep-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one next explicit E2/log-close subclass (B=L, exactly `epsilon=1/20`) with a fast certificate or obstruction, beyond C/R(k).

**Result:** For the E2 two-mutation subclass `E2(S)={g : d(g,S)=2}`, the `S`-only self-distance bound `B_2(S)=sum_rho f^{max(2,D_S(rho)-2)}` is an upper bound on `beta(g,S)` for every `g in E2(S)`. Therefore `B_2(S) <= 0.40` is a fast S-only SEP* certificate for all E2 rivals (including non-adjacent gaps), while any non-SEP* E2 rival is an obstruction forcing `B_2(S) > 0.40`. General bounded-mutation form `B_m(S)` stated. No closure claim.

**Epistemic class:** [proved] by triangle inequality and monotonicity of `f^x`; finite verifier sanity checks; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; imported SEP*/Lemma C route; `g,S in P_L` primitive.

**Evidence:** [verify_506_bl_logclose_e2_sprofile.py](verify_506_bl_logclose_e2_sprofile.py) (`OK`); `--mutate` fails.

**Failed approaches:** none (small certificate/obstruction extraction, not a closure attempt).

**Recommended next packet:** combine `B_2(S)` with the orbit/near-period constraints for non-SEP* S (where `B_2(S)>0.40`) to narrow which near-period structures can actually admit an E2 rival, or extend to `m=3` bounded-mutation class.

**Branch:** `research/506-s51-bl-logclose-e2-next-20261231`
**Commit:** (this commit)

Overall for merge into optimal-noisy: **not audit-ready; unaudited research note.**
