# `B = L` balanced residual: status map after merged notes (#506, exactly `epsilon = 1/20`)

Status: **small exact research map/status summary (no closure claim); not Lean-checked.** Session 51, 2026-12-29, branch `research/506-s51-bl-balanced-residual-map-20261229`, based on `origin/optimal-noisy`. It summarizes the `B = L` balanced equal-composition residual sub-cases after the cited merged notes, separating proved/excluded items, finite-checked evidence, and open items. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Scope and assumptions (imported)

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive circular length-`L` words with singleton own-length `L`-spectrum fibre, not rotations of each other. Balanced equal-composition means `n_a(S)=n_a(g)=L/4` for every `a in {A,C,G,T}`, hence `Q=L^2/4` and `sum_rho e_rho = 3L^2/4` ([bl-logclose-profile-506.md](bl-logclose-profile-506.md); [bl-balanced-residual-506.md](bl-balanced-residual-506.md) §0).

`e_rho := mm(rot_rho g,S)`, sorted `e_(1)<=...<=e_(L)`, `e1:=e_(1)`, `e2:=e_(2)`, `a:=e1+e2`, `D_g(delta):=mm(g,rot_delta g)`. `f=(sqrt(57)+1)/30`, `ln(1/f)>=1.255`. `beta(g,S)=sum_rho f^{e_rho}`; non-SEP* means `beta(g,S)>0.40`. Thresholds: `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`, `tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)`. `L_cp(C,k)` is the LO-CP cheap-phase size threshold ([list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §4; [bl-contest-residual-506.md](bl-contest-residual-506.md) §2.1).

Balanced is the same-composition `Q=L^2/4` subcase of the `B=L` contest residual, not the bal-meter pair-balance condition of [bal-meter-506.md](bal-meter-506.md) / [balanced-highp-period2-506.md](balanced-highp-period2-506.md).

## 1. Case/status table

Labels: **proved** = proved in the cited note / elementary composition stated there; **imported** = cited audited/imported statement; **finite-checked** = finite exhaustive/sampled/arithmetic check only; **open** = not closed. "Closed" means the named subcase is excluded from the balanced non-SEP* residual by the cited argument; it does not mean the balanced residual is empty.

| ID | Sub-case / claim | Status | Evidence class | Source |
|---|---|---|---|---|
| E1 | Same-length near-twin branch excluded for `B=L` (balanced residual is inside Family I / non-SEP*). | closed | imported | [bl-balanced-residual-506.md](bl-balanced-residual-506.md) E1; [near-twin-narrow-506.md](near-twin-narrow-506.md) Cor. 1 |
| E2 | Cheap phase / SEP* already closed: `L <= L_cp(C,k)` or `S` `tau_*(L)`-separated / every rival SEP*. | closed | imported | [bl-balanced-residual-506.md](bl-balanced-residual-506.md) E2; [bl-contest-residual-506.md](bl-contest-residual-506.md) §2; [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) |
| E3 | Log-close necessary condition for balanced non-SEP* witness: `beta>0.40 => e1 < d_log(L), e2 < d2_log(L)`, and both words `O(log L)`-near-periodic. | closed (necessary condition) | imported | [bl-balanced-residual-506.md](bl-balanced-residual-506.md) E3; [bl-logclose-profile-506.md](bl-logclose-profile-506.md) |
| E4 | Direct C-e2 contrapositive: for a non-rotation pair, `e2 >= d2_log(L) => beta <= f^{e1} + (L-1)f^{e2} <= f+0.115 < 0.40`. | closed (sufficient certificate) | proved elementary | [bl-balanced-residual-506.md](bl-balanced-residual-506.md) E4; [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) Prop. 1 |
| E5 | Balanced high-`Q` regime: `Q=L^2/4`; orbitnext small-`Q` trigger `Q < 3L - 4tau_*(L)+4` is false for every `L>=8` (and `L=4` is below the relevant `L_cp` regime); no forced `m=2`/opposite-shift from that trigger. | closed (trigger unavailable) | proved arithmetic | [bl-balanced-residual-506.md](bl-balanced-residual-506.md) E5; [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md) |
| E6 | Orbit/Lipschitz constraints apply but do not close: need `D_g(delta)<=e1+e2<tau_*(L)`, Lipschitz, and balanced deficit `R_full(D,e1) <= L^2/4 + a - 2L` when `m>=t+1`; necessary only. | open (necessary only) | imported | [bl-balanced-residual-506.md](bl-balanced-residual-506.md) E6; [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md); [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md) |
| E7 | Small finite balanced sanity: no non-SEP* balanced witness found in checked ranges (`L=4` exhaustive over all balanced-word pairs; `L=8` exhaustive over 2520 balanced words against 40 reps + 5000 random pairs; `L=12` sampled 4000; `L=20` sampled 2000). | no witness found (checked range) | finite-checked | [bl-balanced-residual-506.md](bl-balanced-residual-506.md) E7; [verify_506_bl_balanced_residual.py](verify_506_bl_balanced_residual.py) |
| CE2-P1 | C-e2 sufficiency (same implication as E4). | closed (sufficient certificate) | proved elementary | [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) Prop. 1 |
| CE2-P2 | C-e2 premise is not universal for balanced equal-composition primitive pairs: explicit witnesses `L=4` `ACGT/ATGC` profile `[2,2,4,4]`, `e2=2 < d2_log(4)=2.5988`, `beta=0.1756377`; `L=8` `AACGTTCG/ACGATCGT` profile `[2,2,6,6,8,8,8,8]`, `e2=2 < d2_log(8)=3.2739`, `beta=0.1636894`. | obstruction (C-e2 not universal) | proved by finite witness + finite scan | [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) Prop. 2; [verify_506_bl_balanced_ce2.py](verify_506_bl_balanced_ce2.py) |
| CE2-scan | Exhaustive/sampled C-e2-premise-failure scan: `L=4` has 3 canonical failing pairs (max beta 0.1756377); `L=8` has 510/48516 (max beta 0.1692583); `L=12` sampled 19900 canonical pairs found no `beta>0.40` and no C-e2-premise failure at integer threshold. | no non-SEP* witness found (checked range) | finite-checked | [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) §2; [verify_506_bl_balanced_ce2.py](verify_506_bl_balanced_ce2.py) |
| CE2-O | Orbit-sum/Lipschitz+polarization necessary condition does not force C-e2 (satisfiable with small `D` for checked `L,m`). | obstruction to orbit-sum route | finite-checked arithmetic | [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) §3; [verify_506_bl_balanced_ce2.py](verify_506_bl_balanced_ce2.py) [D] |
| FP | Full-profile polarization sandwich: `f^{e1}+f^{e2}+(L-2)f^{M/(L-2)} <= beta <= f^{e1}+f^{e2}+Phi(L,e1,e2)`, `M=3L^2/4-e1-e2`. Balanced composition forces `e1>=2` (no `(1,*)`). Upper bound certifies SEP* for all feasible Lemma-S candidate `(e1,e2)` except `(2,2)` (`L>=20`), `(2,3)` (`L>=60`), `(3,3)` (`L>=72`), and a few larger-`L` small pairs (e.g. `(2,4)` at `L>=196`). Lower bound forces no feasible balanced profile non-SEP*. (Thresholds are the full-profile upper-bound cutoffs as checked mechanically; the source note states the coarser `L>=80`/`L>=200` boundaries.) | partial closure of candidate set / open on remaining small pairs | proved elementary + finite table | [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md) §1-§2; [verify_506_bl_balanced_fullprofile_polar.py](verify_506_bl_balanced_fullprofile_polar.py) |
| D2 | First real orbit case `D>=2` (primitivity excludes `D=0,1`). `D=2` full-orbit deficit: `R_full(2,e1)=(q-1)^2` if `L-e1` odd, else `q(q-1)` (`q=floor((L-1-e1)/2)`); condition `a>=B2(L,e1)`. For balanced `L>=8`: `e1=1 => e2>=3` (constant, weaker than C-e2); `e1>=2 => B2(L,e1)-e1<=4-L/2<=0` (vacuous). | obstruction (D=2 route too weak for C-e2) | proved elementary + finite monotonicity check | [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md) Prop. 2, Cor. 3; [verify_506_bl_balanced_d2_orbit.py](verify_506_bl_balanced_d2_orbit.py) |
| D2-obs | `(2,2)` checked refinement: balanced primitive `(2,2)` pairs in checked ranges (`L=8` exhaustive; `L=12,16` sampled) all have `D_g(delta)=4` (not 2/3), exactly two alignments at distance 2, and `beta < 0.40`. Witness: `S=ACGATCGT, g=AACGTTCG`, `L=8`, profile `[2,2,6,6,8,8,8,8]`, `D=4`, `beta=0.1636894`. `m=2` orbit corner is vacuous. | finite-checked obstruction / no witness | finite-checked | [bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md) §1-§2; [verify_506_bl_balanced_d2_obstruction.py](verify_506_bl_balanced_d2_obstruction.py) |

## 2. What is proved closed / obstructed

- **Closed as residual subcases (imported/proved):** same-length near-twin branch (E1); cheap-phase and `tau_*`-separated / SEP* cases (E2); the log-close necessary condition (E3); C-e2 as a sufficient certificate (E4/CE2-P1); the orbitnext small-`Q` trigger is unavailable in the balanced high-`Q` regime (E5).
- **Obstructed routes (do not close BAL-BL-SEP):** C-e2 premise is not universal (CE2-P2, explicit balanced witnesses with `e2 < d2_log(L)` but `beta<=0.40`); orbit-sum/Lipschitz+polarization alone does not force C-e2 (CE2-O); D=2 full-orbit deficit is too weak / vacuous for relevant `e1>=2` and gives only `e2>=3` at `e1=1` (D2); full-profile upper bound leaves small feasible pairs `(2,2),(2,3),(3,3),...` uncertified (FP).
- **Finite-checked non-witness evidence only:** no balanced non-SEP* witness found in the checked ranges of E7/CE2-scan; checked `(2,2)` pairs have `D=4` and `beta<0.40` (D2-obs). These are not exhaustive proofs.

## 3. What remains open

- **O1 (balanced non-SEP* existence).** Open: does any balanced equal-composition non-SEP* pair `(S,g)` exist (`beta(g,S)>0.40`, `S,g in P_L` not rotations, `n_a=L/4`) for some `L > L_cp(C,k)`? (from [bl-balanced-residual-506.md](bl-balanced-residual-506.md) O1).
- **O2 (uniform closure).** Open: a uniform certificate closing the balanced `B=L` residual for all relevant `L` (e.g. BAL-BL-SEP / C-beta / stronger full-profile-orbit certificate). (O2).
- **O3 (balanced near-periodic structure).** Open: exclude or construct a balanced primitive pair whose two closest alignments are log-close while the remaining `L-2` alignments carry total mass `3L^2/4-e1-e2` with `beta>0.40`. (O3).
- **O-Ce2-universal (resolved negatively as a route).** The C-e2 premise is not universal (CE2-P2); C-e2 cannot close BAL-BL-SEP by itself. The remaining question is not "prove C-e2 universally" but "prove a stronger certificate or find a non-SEP* witness".
- **FP remaining candidate set (open, narrowed).** After FP, feasible Lemma-S candidates not certified SEP* by the full-profile upper bound are only small `(e1,e2)` with `e1>=2`: `(2,2)` for `L>=20`, plus `(2,3)` for `L>=60`, plus `(3,3)` for `L>=72`, plus a few larger-`L` small pairs (e.g. `(2,4)` at `L>=196`; coarser source-note statement: `L>=80`/`L>=200`). No feasible profile is forced non-SEP* by the lower bound.
- **D2-obs generalization (open).** The checked `D=4` invariant for `(2,2)` is finite evidence only; proving/refuting `D=4` for all balanced `(2,2)` pairs is open.

## 4. Open-set labels

No open-set labels change. This note is a status summary inside the existing `B=L` contest residual / balanced residual boundary:

- `U_BL(n,delta;k,C)` remains as defined in [bl-contest-residual-506.md](bl-contest-residual-506.md) §3.
- `U(a)` / `U(b)(n,delta)` remain as defined in [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3-§4.
- The balanced equal-composition case remains a subcase of the Family-I / non-SEP* `B=L` residual (O1-O3 remain open in [bl-balanced-residual-506.md](bl-balanced-residual-506.md)).

The task requested reading `docs/research/bl-balanced-d2next-506.md`; no such file exists on `origin/optimal-noisy` at this packet's base (`950bada8e` ancestry / current `origin/optimal-noisy` snapshot). The closest existing d2 notes read are [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md) and [bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md); this summary does not assume contents of a missing note.

## 5. Recommended next packet (conservative)

One small packet only: either (a) prove or refute the checked `D=4` invariant for balanced `(2,2)` pairs in general (a structural proof would narrow FP's first remaining case; a counterexample would be a concrete witness object), or (b) targeted finite search for an actual balanced non-SEP* witness in the FP-remaining candidate set `(2,2),(2,3),(3,3),...` with the orbit/deficit constraints enforced. Do not claim closure from either direction without a proof/witness.

## Evidence / verifier

Verifier: [verify_506_bl_balanced_residual_map.py](verify_506_bl_balanced_residual_map.py) (stdlib only, deterministic). It checks:

- [A] numeric thresholds/formulas used by the table (`ln(1/f)`, `d_log/d2_log/tau_*`, `f+0.115<0.40`, balanced `Q`/sum identities, Lemma-3 trigger false for `L>=8`).
- [B] D2 formula cases (`B2(L,1)=4`, vacuous for `e1>=2` on balanced `L>=8`, D=2 closed forms match direct sum).
- [C] full-profile remaining-case table sanity (`(2,2)` uncertified from `L>=20`, `(2,3)` from `L>=60`, `(3,3)` from `L>=80`, `(2,4)` at `L>=200`; `(1,1)` infeasible and not forced non-SEP*; no feasible profile forced non-SEP* for checked `L`).
- [D] explicit CE2/D2-obstruction witnesses and beta/profile values.
- [E] note-table presence: the note contains the required case IDs and the "No open-set labels change" statement.

Run: `python3 -I docs/research/verify_506_bl_balanced_residual_map.py` prints `OK`.
Mutation: `python3 -I docs/research/verify_506_bl_balanced_residual_map.py --mutate` flips one boundary check and exits 1 (reports `FAIL`).

## References

- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
- [bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give an exact, conservative status summary of the `B=L` balanced residual sub-cases after the merged notes: what is proved closed/obstructed, what is finite-checked only, what remains open, and which open-set labels change.

**Result:** Mapped the balanced `B=L` equal-composition residual into case IDs E1-E7, CE2-P1/P2/scan/O, FP, D2, D2-obs. Closed as subcases/certificates: E1-E5 and C-e2 sufficiency. Obstructed/insufficient routes: C-e2 premise not universal (explicit witnesses), orbit-sum/polarization does not force C-e2, D=2 deficit is weak/vacuous for relevant `e1>=2`, full-profile upper bound leaves only small feasible `(e1,e2)` candidates `(2,2),(2,3),(3,3),...` uncertified. Finite-checked only: no balanced non-SEP* witness in checked ranges; `(2,2)` checked pairs have `D=4`, exactly two distance-2 alignments, `beta<0.40`. Open: O1/O2/O3, FP remaining candidate set, D2-obs generalization. No open-set labels change.

**Epistemic class:** status-map composition of cited proved/imported/finite-checked results; no new closure claim. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition definition (`Q=L^2/4`); cited notes as sources of record. The requested `bl-balanced-d2next-506.md` is absent on the base snapshot; d2-orbit and d2-obstruction were used instead.

**Evidence:** [verify_506_bl_balanced_residual_map.py](verify_506_bl_balanced_residual_map.py) (`python3 -I`, `--mutate` supported) checks the note's numeric thresholds/formulas, D2/full-profile case table, explicit witnesses, and required case IDs/label statement.

**Failed approaches:** none (map packet, not a closure attempt).

**Recommended next packet:** prove/refute `D=4` for all balanced `(2,2)` pairs, or run a targeted non-SEP* witness search over FP-remaining candidates with orbit/deficit constraints.

**Branch/commit:** `research/506-s51-bl-balanced-residual-map-20261229` / (this commit)
