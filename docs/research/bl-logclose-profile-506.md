# `B = L` log-close rivals: alignment-profile obstruction (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-27, branch `research/506-s51-contestresiduals5-20261226`, based on `origin/optimal-noisy`. It sharpens Family I (B=L log-close rivals) of [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md) / [bl-contest-residual-506.md](bl-contest-residual-506.md) by stating the exact alignment-profile constraints forced by a non-SEP* same-length rival pair. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

As in [bl-contest-residual-506.md](bl-contest-residual-506.md) and [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md): `L >= 2`, `S,g in P_L` (primitive circular length-`L` words, singleton own-length `L`-spectrum fibre), not rotations of each other. `mm` is Hamming distance, `rot_rho` is cyclic rotation by `rho`, `e_rho := mm(rot_rho g, S)` for `rho in Z_L`, `d(g,S)=min_rho e_rho`, `f = (sqrt(57)+1)/30`, `ln(1/f) >= 1.255`, and `beta(g,S)=sum_{rho in Z_L} f^{e_rho}`. A pair is non-SEP* when `beta(g,S) > 0.40` (the SEP* certificate fails; equivalently no certified `beta^ <= 0.405`). `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`, `tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)`. For `L>=2`, `d_log(L)+d2_log(L) <= tau_*(L)` (Lemma S proof, imported).

## 2. Exact profile obstruction

Let `e_(1) <= ... <= e_(L)` be the sorted alignment profile and let `n_a(w)` be the number of letters `a` in `w`.

**Proposition (B=L log-close profile obstruction).** [proved] Assume `beta(g,S) > 0.40` (a non-SEP* B=L rival pair). Then:

1. (*Profile-sum identity.*) `sum_{rho=0}^{L-1} e_rho = L^2 - sum_{a in {A,C,G,T}} n_a(S) n_a(g)`.
2. (*Best alignment is log-close.*) `e_(1) = d(g,S) < d_log(L)`.
3. (*Second alignment is log-close; both words are near-periodic.*) `e_(2) < d2_log(L)`. Consequently (triangle inequality, as in Lemma S) the two closest alignments in this profile yield a nonzero shift `s_g` with `D_g(s_g) <= e_(1)+e_(2) < d_log(L)+d2_log(L) <= tau_*(L)`, and applying the same argument to the symmetric profile `e'_rho = mm(rot_rho S,g)` (the same multiset) yields a nonzero shift `s_S` with `D_S(s_S) < tau_*(L)`. (The two shifts may differ.)
4. (*Profile-count bounds.*) For every integer `D >= 0`, `m(D) := #{rho : e_rho <= D}` satisfies
   - `m(D) <= beta(g,S) / f^D`, and
   - `beta(g,S) <= m(D) + (L-m(D)) * f^{D+1}`; hence `m(D) >= (beta(g,S) - L f^{D+1}) / (1-f^{D+1}) >= (0.40 - L f^{D+1}) / (1-f^{D+1})` whenever the denominator is positive.
5. (*Polarization / mean-of-rest.*) The `L-2` farthest alignments carry total mass `L^2 - sum_a n_a(S)n_a(g) - e_(1)-e_(2)`, hence average at least `(L^2 - sum_a n_a(S)n_a(g) - d_log(L) - d2_log(L)) / (L-2)` (for `L>2`).

*Proof.* (1) Expand `e_rho = sum_{j=0}^{L-1} 1[g_{j+rho mod L} != S_j]`, swap sums, and use `sum_{rho} 1[g_{j+rho}=a] = n_a(g)`: `sum_rho e_rho = sum_j (L-n_{S_j}(g)) = L^2 - sum_j n_{S_j}(g) = L^2 - sum_a n_a(S)n_a(g)`. (2) As in Lemma S(1): `0.40 < beta <= L f^{e_(1)}`. (3) Let `rho1` attain `e_(1)`. Since `f^{e_(1)} <= f < 0.285`, `sum_{rho!=rho1} f^{e_rho} > 0.115`; some `rho2!=rho1` has `f^{e_(2)} <= f^{e_{rho2}} > 0.115/(L-1)`, giving `e_(2) < ln((L-1)/0.115)/1.255 = d2_log(L)`. For the near-period of `g`, `D_g(rho2-rho1)=mm(rot_{rho2}g,rot_{rho1}g) <= mm(rot_{rho2}g,S)+mm(S,rot_{rho1}g)=e_(2)+e_(1) < tau_*(L)`. The symmetric profile `e'_rho=mm(rot_rho S,g)` is the same multiset and gives the analogous bound for `S` (Lemma S). (4) For `e_rho<=D`, `f^{e_rho}>=f^D`; for `e_rho>=D+1`, `f^{e_rho}<=f^{D+1}` and also `<=1`. Therefore `m(D) f^D <= sum_{rho:e_rho<=D} f^{e_rho} <= beta` and `beta <= sum_{rho:e_rho<=D} 1 + sum_{rho:e_rho>D} f^{D+1} = m(D) + (L-m(D))f^{D+1}`. Rearrange the latter using `1-f^{D+1}>0` for `D+1>=1`. (5) is (1) minus the two smallest terms and (2)-(3).  QED.

*Remark (scope).* (2)-(3) repackage the Lemma S proof at profile level (making `e_(2)` explicit) and (1),(4),(5) add exact sum/count constraints. This does **not** close Family I: it is a necessary-condition obstruction on any non-SEP* log-close rival pair.

## 3. Quantitative reading

For a balanced same-composition pair (`n_a(S)=n_a(g)=L/4`), (1) gives `sum_rho e_rho = 3L^2/4` (average `3L/4`), while (2)-(3) force two alignments at distance `O(log L)`. Thus the profile is sharply polarized: two log-close alignments and `L-2` alignments carrying average `~3L/4 - O(log L / L)`.

The count bound (4) is useful as a profile-shape constraint (it lower-bounds how many alignments can be within distance `D` once `beta` is large), but its coarse upper endpoint is weak: at `D = floor(d2_log(L))` it gives at most `beta <= m(D) + (L-m(D)) f^{D+1} <= 1 + (L-1) f^{D+1} < 1.115`, not `<= 0.40`. The actual `beta <= 0.40` contrapositive is the direct Lemma-S/(3) argument (using `e_(1) >= 1`, since `S,g` are not rotations): if `e_(2) >= d2_log(L)`, then `beta <= f^{e_(1)} + (L-1) f^{e_(2)} < f + (L-1)*0.115/(L-1) < 0.285 + 0.115 = 0.40`. The verifier checks this direct contrapositive on sampled profiles/pairs.

## 4. Evidence / verifier

Finite verifier: [verify_506_bl_logclose_profile.py](verify_506_bl_logclose_profile.py).
It checks:
- [A] profile-sum identity (1) on exhaustive small pairs and random pairs;
- [B] bounds (2)-(3) on all/exhaustive non-SEP* witnesses found (small `L` exhaustive, larger `L` seeded);
- [C] count bounds (4) as algebraic inequalities and on sampled profiles;
- [D] polarization average (5) on sampled witnesses;
- [E] direct contrapositive sanity (Lemma S/(3)): on all sampled pairs/profiles, `e_(2) >= d2_log(L)` implies `beta <= 0.40`; plus the algebraic threshold identity `f^{d2_log(L)} = 0.115/(L-1)` and the weaker coarse bound-(4) endpoint as a regression check.

Run: `python3 -I docs/research/verify_506_bl_logclose_profile.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_logclose_profile.py --mutate` (prints `MUTATION FAIL`, exit 1).

## 5. What this does not claim

- No claim that Family I is empty.
- No closure of the B=L residual or of milestone 2.
- No general lower bound.
- No Lean-checked statement.

## References

- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [tournament-bl-sep-506.md](tournament-bl-sep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one fresh small exact obstruction for the B=L log-close rivals residual (Family I) beyond C/R(k), with no closure claim.

**Result:** For any non-SEP* same-length rival pair (`beta(g,S)>0.40`, `|S|=|g|=L`), the alignment profile `e_rho=mm(rot_rho g,S)` satisfies the exact sum identity `sum_rho e_rho = L^2 - sum_a n_a(S)n_a(g)`, the explicit two-alignment bounds `e_(1)<d_log(L)`, `e_(2)<d2_log(L)`, a common near-period `D_S(rho2-rho1), D_g(rho2-rho1) <= e_(1)+e_(2) < tau_*(L)`, and the profile-count bounds `m(D) <= beta/f^D`, `beta <= m(D)+(L-m(D))f^{D+1}` (hence a lower bound on `m(D)` from `beta>0.40`). The remaining `L-2` alignments carry the large residual sum, so the profile is polarized (two log-close alignments, rest carrying ~3L/4 average mass in the balanced case).

**Epistemic class:** proved in this note by elementary counting/triangle inequality and the imported Lemma S proof; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `lambda=14/15`; `L>=2`; non-SEP* B=L pair as in Family I.

**Evidence:** [verify_506_bl_logclose_profile.py](verify_506_bl_logclose_profile.py) (`OK`); `--mutate` fails.

**Failed approaches:** none (small obstruction extraction, not a closure attempt).

**Recommended next packet:** use the profile-count/lower-bound form to constrain possible near-period structures of log-close rivals (e.g. rule out profiles with exactly two close alignments unless the common near-period and composition satisfy the sum identity tightly), or combine with the LO-CP/SEP* route to isolate which near-periodic S can actually admit a non-SEP* rival.

**Branch:** `research/506-s51-contestresiduals5-20261226`
**Commit:** (this commit)
