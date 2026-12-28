# `B=L` balanced residual: C-e2 certificate attempt/clarification (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (clarification + explicit obstruction/witness + finite checks); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28, branch `packet-506-bl-balanced-ce2-s51`, based on `origin/optimal-noisy`. It attempts/clarifies certificate C-e2 of [bl-balanced-residual-506.md](bl-balanced-residual-506.md) for balanced equal-composition primitive pairs. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and assumptions (imported)

`L >= 4`, `4 | L`, read length `L`, `B = L`. `P_L` is the set of primitive circular length-`L` words with singleton own-length `L`-spectrum fibre (for own length `L` this is the same as primitive circular length-`L` words up to rotation, since the `L`-window multiset is the rotation orbit). A *balanced equal-composition pair* is `S,g in P_L`, not rotations of each other, with `n_a(S)=n_a(g)=L/4` for every `a in {A,C,G,T}` (hence `Q(S,g)=L^2/4` and `sum_rho e_rho = 3L^2/4`).

`mm` is Hamming distance, `rot_rho` cyclic rotation, `e_rho := mm(rot_rho g, S)`, `e_(1) <= ... <= e_(L)` sorted profile, `d(g,S)=e_(1)`. `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`, `beta(g,S)=sum_{rho in Z_L} f^{e_rho}`. A non-SEP* pair is one with `beta(g,S)>0.40`. Thresholds: `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`.

**Certificate C-e2 (from bl-balanced-residual §3).** For a non-rotation pair,
$$
e_{(2)}(g,S) \ge d2_{log}(L) \implies \beta(g,S) \le 0.40.
$$
(Equivalent name: the second-closest alignment is not log-close.)

## 1. C-e2 is a sufficient certificate (proved, elementary)

**Proposition 1 (C-e2 sufficiency).** [proved] Let `S,g` be non-rotation length-`L` circular words and let `e_(1) <= ... <= e_(L)` be the sorted alignment profile. If `e_(2) >= d2_log(L)`, then `beta(g,S) <= f^{e_(1)} + (L-1) f^{e_(2)} <= f + 0.115 < 0.40`.

*Proof.* Since `S,g` are not rotations, `e_(1) >= 1`. The function `x |-> f^x` is decreasing. Using `e_(j) >= e_(2)` for `j>=2`,
`beta(g,S) = f^{e_(1)} + sum_{j>=2} f^{e_(j)} <= f^{e_(1)} + (L-1) f^{e_(2)} <= f + (L-1) f^{d2_log(L)}`.
And `f^{d2_log(L)} = exp(-ln(1/f) * ln((L-1)/0.115)/1.255) <= 0.115/(L-1)` because `ln(1/f) >= 1.255`. Therefore `beta(g,S) <= f + 0.115 <= 0.2849945 + 0.115 = 0.3999945 < 0.40`. QED.

*Note.* The same argument gives the e1-certificate: `e_(1) >= d_log(L)` implies `beta(g,S) <= L f^{e_(1)} <= 0.40` (imported Lemma S contrapositive).

## 2. The C-e2 premise is not universal (explicit obstruction/witness)

**Proposition 2 (the C-e2 premise fails on explicit balanced pairs).** [proved by finite witness] There exist balanced equal-composition primitive non-rotation pairs with `e_(2) < d2_log(L)` and `beta(g,S) <= 0.40`. Hence C-e2 is sufficient but not necessary for BAL-BL-SEP, and its premise is not universal for balanced equal-composition primitive pairs.

*Witnesses (exact).*

- `L=4`, `d2_log(4)=2.5988`, so C-e2 requires `e_(2) >= 3`. Witness: `g=ACGT`, `S=ATGC` (balanced, primitive, non-rotation), profile `[2,2,4,4]`, `e_(2)=2 < 2.5988`, `beta=0.1756377 <= 0.40`, `sum e_rho=12=3L^2/4`.
- `L=8`, `d2_log(8)=3.2739`, so C-e2 requires `e_(2) >= 4`. Witness: `g=AACGTTCG`, `S=ACGATCGT` (balanced, primitive, non-rotation), profile `[2,2,6,6,8,8,8,8]`, `e_(2)=2 < 3.2739`, `beta=0.1636894 <= 0.40`, `sum e_rho=48=3L^2/4`.

Both witnesses satisfy the balanced identities (`n_a=L/4`, `Q=L^2/4`, `sum e_rho=3L^2/4`) and are not non-SEP* (`beta <= 0.40`). They fail the C-e2 premise only because the second-closest alignment is still log-close while the remaining alignments are far.

**Finite scan (evidence).** Exhaustive canonical-rep scans over balanced equal-composition primitive pairs:
- `L=4`: 3 canonical pairs where the C-e2 premise fails, 0 with `beta>0.40` (max beta among premise-failing pairs 0.17564).
- `L=8`: 510 canonical pairs where the C-e2 premise fails out of 48516, 0 with `beta>0.40` (max beta among premise-failing pairs 0.16926, attained at a pair with `e_2=2`, profile `[2,2,4,8,8,8,8,8]`; the explicit witness above has `e_2=2`, beta 0.16369).

Sampled checks (deterministic seed): `L=12` (19900 sampled canonical pairs) found no `beta>0.40` and no failure of the C-e2 premise at the integer threshold (`d2_log(12)=3.634`, so a premise failure would need `e_2<=3`; sampled minimum `e_2` was 4). This is finite evidence only.

## 3. Why the orbit/polarization constraints do not force C-e2

The bl-logclose-orbit / bl-logclose-orbitnext constraints (and the `Q=L^2/4` polarization) give necessary conditions for a non-SEP* balanced witness, but they do not force `e_(2) >= d2_log(L)`.

**Orbit-sum necessary condition (derived from imported orbit Lipschitz and balanced sum identity).** For a closest-alignment shift `delta=rho2-rho1 != 0` with `D_g(delta)=D <= e_(1)+e_(2)`, orbit Lipschitz gives `e_{rho1+k delta} <= min(L, e_(1)+kD)`. With orbit size `m=L/gcd(L,delta)` and `sum e_rho = 3L^2/4`,
$$
S_{lip}(m,e_{(1)},D;L) := \sum_{k=0}^{m-1} \min(L, e_{(1)}+kD) \;\ge\; mL - L^2/4.
$$
This is a necessary condition for the pair to exist with these parameters.

**Obstruction to using this as a C-e2 proof.** [proved by arithmetic check] For the relevant balanced lengths checked (`L=8,12,16,20,24,40,100`), this condition is satisfiable with `D` as small as 1 or 2 for every divisor orbit size `m|L`, including cases with `e_(1)+e_(2) < d_log(L)+d2_log(L)`. Therefore the orbit-sum/polarization constraint alone does not imply `e_(2) >= d2_log(L)` and cannot certify C-e2. (Verifier [D] fixes `e_(1)=1`, which is conservative for this non-forcing claim because larger `e_(1)` makes `S_lip` larger and the condition easier to satisfy.)

This matches the explicit witnesses: a small `e_(2)` is compatible with the Lipschitz orbit condition because the remaining `L-m` alignments can carry the large polarization mass.

## 4. Sufficient conditions / what remains

**Sufficient conditions for C-e2 (proved).**
- (C-e2) `e_(2)(g,S) >= d2_log(L)` (definition).
- Equivalent integer form: `e_(2)(g,S) >= ceil(d2_log(L))` since `e_(2)` is an integer.
- Special-case sufficient condition for the full BAL-BL-SEP (not C-e2 but same goal): `e_(1)(g,S) >= d_log(L)` implies `beta(g,S) <= 0.40` (Lemma S / C-e1).

**What remains open.**
- (O-Ce2-universal) The C-e2 premise is not universal for balanced equal-composition primitive pairs (witnessed above): some balanced pairs have `e_(2) < d2_log(L)`. So C-e2 cannot close BAL-BL-SEP by itself (the implication is correct but not always applicable).
- (O1, imported) It remains open whether any balanced equal-composition non-SEP* pair exists (`beta>0.40`). A non-SEP* witness would in particular satisfy `e_(2) < d2_log(L)` (contrapositive of Proposition 1) and would be a genuine obstruction to BAL-BL-SEP, not just to C-e2.
- (O-structure) Closing BAL-BL-SEP would require either a stronger certificate than C-e2 (using the full profile / orbit / balanced-composition structure beyond the 2-term truncation) or an explicit balanced non-SEP* witness.

## 5. What this does not claim

- No claim that balanced non-SEP* pairs do not exist.
- No closure of BAL-BL-SEP, the B=L residual, Family I, or milestone 2.
- No general lower bound.
- No Lean-checked statement.
- The finite scans are sanity evidence only.

## 6. Evidence / verifier

Verifier: [verify_506_bl_balanced_ce2.py](verify_506_bl_balanced_ce2.py) (stdlib only, deterministic). It checks:

- [A] arithmetic: `f`, `ln(1/f)`, `d_log/d2_log` values, and the C-e2 implication algebra (`f + (L-1)*f^{d2_log(L)} < 0.40` for sampled `L`).
- [B] explicit witnesses: the `L=4` and `L=8` balanced primitive non-rotation pairs have `e_(2) < d2_log(L)` but `beta <= 0.40`, and satisfy balanced identities.
- [C] finite scans: exhaustive balanced canonical-rep pairs for `L=4,8` find C-e2-premise failures but no `beta>0.40` (pins: `L=4` 3 failures, max beta among them 0.1756377; `L=8` 510 failures, max beta among them 0.1692583); deterministic sampled scan for `L=12` finds no `beta>0.40` and no C-e2-premise failure.
- [D] orbit-sum non-forcing: for `L=8,12,16,20,24,40,100` the Lipschitz orbit-sum necessary condition is satisfiable with small `D <= floor(d_log(L)+d2_log(L))-1` (as small as 1 or 2) for every divisor orbit size `m|L`, with `e_(1)=1` fixed conservatively (so orbit/polarization does not force C-e2).
- [E] contrapositive consistency: for every scanned pair, `beta>0.40` would imply `e_(2) < d2_log(L)` (vacuously true here since no `beta>0.40` found); and `e_(2) >= d2_log(L)` implies `beta <= 0.40`.

Run: `python3 -I docs/research/verify_506_bl_balanced_ce2.py` prints `OK`.
Mutation: `python3 -I docs/research/verify_506_bl_balanced_ce2.py --mutate` prints `MUTATION FAIL` and exits 1.

## References

- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt/clarify certificate C-e2 for balanced equal-composition primitive pairs: prove it under explicit sufficient conditions, or give an explicit obstruction/witness showing why C-e2 fails and what remains.

**Result:** Proved C-e2 sufficiency (Proposition 1): for a non-rotation pair, `e_(2) >= d2_log(L)` implies `beta <= f + 0.115 < 0.40`. Gave explicit balanced primitive non-rotation witnesses where the C-e2 premise fails but BAL-BL-SEP still holds (`L=4`: `ACGT/ATGC`, profile `[2,2,4,4]`, `e_2=2 < 2.599`, `beta=0.176`; `L=8`: `AACGTTCG/ACGATCGT`, profile `[2,2,6,6,8,8,8,8]`, `e_2=2 < 3.274`, `beta=0.164`). Showed by arithmetic that the orbit-sum/Lipschitz+polarization necessary condition does not force C-e2 for checked `L`. Conclusion: C-e2 is sufficient but its premise is not universal; it cannot close BAL-BL-SEP alone. The open question remains O1 (existence of any balanced non-SEP* pair).

**Epistemic class:** proved elementary implication (Prop 1) + explicit finite witnesses (Prop 2) + finite/arithmetic checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition definition as in bl-balanced-residual §0.

**Evidence:** [verify_506_bl_balanced_ce2.py](verify_506_bl_balanced_ce2.py) (`OK`); `--mutate` fails.

**Failed approaches:** orbit-sum/Lipschitz+polarization route does not force `e_(2)` large (necessary condition satisfiable with small `D`).

**Recommended next packet:** search for an actual balanced non-SEP* witness (`beta>0.40`) by targeted optimization over balanced pairs (maximize beta / minimize e_(2) profile mass on far alignments), or prove a stronger full-profile certificate using the balanced-composition structure beyond the 2-term C-e2 truncation.

**Branch:** `packet-506-bl-balanced-ce2-s51`
**Commit:** (this commit)
