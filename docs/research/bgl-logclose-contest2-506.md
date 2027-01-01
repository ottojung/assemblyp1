# B=L log-close E2 residual: uniform same-pair composition-difference certificate and same-composition obstruction (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (one proved certificate subclass + one explicit obstruction/witness); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31, branch `research/506-s51-bgl-logclose-contest2-20261231`, based on `origin/optimal-noisy`. It takes the next exact step on the B=L log-close rivals contest residual (HANDOVER priority 6 / [bl-contest-residual-506.md](bl-contest-residual-506.md), [bl-balanced-logclose-contest-residual-506.md](bl-balanced-logclose-contest-residual-506.md), [bl-e2-onemutation-contest-certificate-506.md](bl-e2-onemutation-contest-certificate-506.md), blogclose-contest-residual-followup-506.md (followup note)). No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`).

## 1. Setting (imported)

As in the imported notes: `L>=2`, `S,g in P_L` are primitive circular length-`L` words, not rotations. `mm` is Hamming distance, `rot_rho` cyclic rotation, `e_rho := mm(rot_rho g, S)`, `e_(1) <= ... <= e_(L)` the sorted alignment profile, `d(g,S)=e_(1)`, `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`. The residual obstruction class is `E_2(L) := {(g,S): e_(1)<d_log(L), e_(2)<d2_log(L)}` [imported]. The one-mutation subclass `E_2^1(L) := {E_2(L): e_(1)=1}` is already certified by the alignment-free composition-difference vote of blogclose-contest-residual-followup-506.md (followup note). The channel is the exact `epsilon=1/20` symmetric substitution channel on oriented cyclic `L`-windows with uniform start. The estimator receives neither `G` nor `B`.

## 2. Certified contest for the uniform same-pair subclass

Name the **uniform same-pair subclass** of the remaining residual:

`E_2^{sp}(L) := { (g,S) in E_2(L) : e_(1) >= 2 and there is a best alignment rho0 with all e_(1) mismatch positions carrying the same ordered letter pair (x,y), i.e. S_{rho0 position}=x, (rot_{rho0} g)_{that position}=y }`.

For such a pair, normalize to `rho0=0`, so `mm(S,g)=t := e_(1) >= 2`, and every mismatch position has `S_i=x`, `g_i=y`.

**Proposition (uniform same-pair composition-difference certificate).** [proved here; finite witness]

(a) (*Rotation-invariant mean gap.*) Let `D(Y) := #{j : Y_j==x} - #{j : Y_j==y}`. Under truth `S`, `E[D(Y)|S] = (14/15)(n_x(S)-n_y(S))`. Under truth `g`, `E[D(Y)|g] = (14/15)(n_x(S)-n_y(S)-2t)`. Hence the gap is `E[D(Y)|S]-E[D(Y)|g] = (28/15) t`, independent of `L`, rotation, and all off-mismatch positions.

(b) (*Per-read Hoeffding certificate.*) Each `Z_j := 1[Y_j==x]-1[Y_j==y]` lies in `[-1,1]`. The vote `V(Y):=S` if `D(Y) > m0`, `V(Y):=g` if `D(Y) < m0`, tie `S`, with `m0 := (14/15)(n_x(S)-n_y(S)-t)`, satisfies `P_S(V(Y)!=S) <= exp(-98 t^2/(225 L))` and `P_g(V(Y)!=g) <= exp(-98 t^2/(225 L))`.

(c) (*Multi-read certified contest.*) For `m` independent reads, the threshold decision `V_m := S` iff `(1/m) sum_i D(Y^i) > m0` (tie `S`) satisfies `P(error) <= delta/(4k)` whenever

`m >= m_sp(L,t,delta,k) := ceil(225 L ln(4k/delta) / (98 t^2))`.

The contest is alignment-free: `O(L)` per read, `O(m L + L^2)` total including the one-time best-alignment/mutation-position identification. Since `t>=2`, the sample bound is at most one quarter of the one-mutation bound of blogclose-contest-residual-followup-506.md (followup note).

(d) (*Explicit certified witness.*) `W_sp`: `S="AATCTCCC"`, `g="CCTCTCCC"`, `L=8`. Both are primitive and not rotations. The identity alignment is best, with mismatches at positions 0 and 1, both `A -> C`, so `t=2`, `x=A`, `y=C`. The sorted profile is `[2,3,4,5,5,5,6,6]`, so `e_(1)=2 < d_log(8)` and `e_(2)=3 < d2_log(8)`; hence `W_sp in E_2^{sp}(8)`. Counts: `n_A(S)=2`, `n_C(S)=4`, so `E[D|S]=-28/15`, `E[D|g]=-84/15`, gap `56/15`, midpoint `m0=-56/15`. At `k=16`, `delta=1/8`, the certified threshold is `m_sp(8,2,1/8,16)=29` reads.

*Proof.* (a) At a mismatch position `q` with `S_q=x`, `g_q=y`, the read position corresponding to `q` has true letter `x` under `S` and `y` under `g`; by the `epsilon=1/20` symmetric substitution law its contribution to `E[Z_q]` is `+14/15` under `S` and `-14/15` under `g`, difference `28/15`. At every other position `S` and `g` agree; if the common letter is `x` (resp. `y`, other), both truths give `+14/15` (resp. `-14/15`, `0`), so the difference is 0. There are `t` mismatch positions, giving gap `(28/15)t`. (b),(c) are Hoeffding as in blogclose-contest-residual-followup-506.md (followup note), with margin `(14/15)t`. (d) is a finite check (verifier). QED.

## 3. Fail-closed obstruction: same-composition pairs

The composition-difference route cannot certify pairs whose best-alignment mismatch set does not admit a letter pair with a count difference. The extreme case is **same-composition** pairs, where `n_a(S)=n_a(g)` for every letter `a`. Then for every ordered pair `(a,b)`, `n_a(S)-n_b(S) = n_a(g)-n_b(g)`, so every composition-difference statistic `D_{a,b}` has zero gap and the Hoeffding certificate of Section 2 is vacuous. This is a fail-closed obstruction for the composition-difference route, not a claim that no other contest works.

**Witness `W_sc`.** `S="AAAAAACC"`, `g="CAAAAACA"`, `L=8`. Both primitive, not rotations, same composition (`A:6, C:2`). Profile `[2,2,2,2,4,4,4,4]`, so `e_(1)=2 < d_log(8)` and `e_(2)=2 < d2_log(8)`; hence `W_sc in E_2(8)` with `e_(1)>=2`. The mismatch set is not a single letter pair in the uniform sense (it contains an `A->C` swap that is compensated by composition), and all composition-difference gaps are 0. Thus `W_sc` is an explicit obstruction witness for the composition-difference route on `E_2(L) \ E_2^1(L)`.

## 4. What this gives (and does not give)

- Gives a **proved certified contest** for the explicit subclass `E_2^{sp}(L)` (uniform same-pair mismatches): alignment-free composition-difference vote with `O(L log(k/delta)/t^2)` samples and `O(L)` per read.
- Gives an **explicit fail-closed obstruction** (`W_sc`) showing the composition-difference gap can vanish on same-composition `E_2` pairs with `e_(1)>=2`.
- Does **not** cover all of `E_2(L) \ E_2^1(L)` (in particular same-composition and mixed-letter-pair mismatch sets).
- Does **not** close `E_2(L)`, does **not** close `U_BL`, does **not** prove any general lower bound, and does **not** claim milestone 2 completion.

## 5. Evidence / verifier

Verifier: [verify_506_bgl_logclose_contest2.py](verify_506_bgl_logclose_contest2.py).

Checks: [A] constants/formulas; [B] `W_sp` (primitivity, non-rotation, profile, E2 conditions, same-pair mismatches, counts, mean gap, midpoint, threshold); [C] `W_sc` (primitivity, non-rotation, profile, E2 conditions, equal composition, zero gaps for all letter pairs); [D] Hoeffding exponent arithmetic; [E] Monte Carlo sanity on `W_sp`.

Run: `python3 -I docs/research/verify_506_bgl_logclose_contest2.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bgl_logclose_contest2.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [bl-balanced-logclose-contest-residual-506.md](bl-balanced-logclose-contest-residual-506.md)
- [bl-e2-onemutation-contest-certificate-506.md](bl-e2-onemutation-contest-certificate-506.md)
- blogclose-contest-residual-followup-506.md (followup note)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one precise, checkable statement about the B=L log-close rivals contest residual beyond C/R(k): either a certified cheap contest for a concrete subclass, or an exact obstruction/witness showing why the existing cheap contest does not cover it.

**Result:** For the uniform same-pair subclass `E_2^{sp}(L) := {E_2(L): e_(1)>=2 and all best-alignment mismatches share one ordered letter pair (x,y)}`, the alignment-free composition-difference statistic `D(Y)=#x-#y` has rotation-invariant mean gap `(28/15)t` with `t=e_(1)>=2`, giving a certified two-sided contest with error `<= delta/(4k)` at `m >= ceil(225 L ln(4k/delta)/(98 t^2))` reads, `O(L)` per read. `W_sp` (`AATCTCCC` vs `CCTCTCCC`, `L=8`, `t=2`) is an explicit certified witness. Separately, `W_sc` (`AAAAAACC` vs `CAAAAACA`, `L=8`, same composition, profile `[2,2,2,2,4,4,4,4]`) is an explicit fail-closed obstruction witness showing all composition-difference gaps vanish on same-composition `E_2` pairs. Remaining residual: mixed-letter-pair mismatch sets outside `E_2^{sp}`.

**Epistemic class:** proved (elementary expectation + Hoeffding concentration) plus finite witness computation/Monte Carlo sanity; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `L>=2`; B=L; primitive non-rotation pairs; best alignment with the stated mismatch structure.

**Evidence:** [verify_506_bgl_logclose_contest2.py](verify_506_bgl_logclose_contest2.py) (`OK`); `--mutate` fails.

**Failed approaches:** composition-difference route is vacuous on same-composition pairs (zero gap for every letter pair); mixed multi-letter mismatch sets not yet certified.

**Recommended next packet:** either (i) a multi-letter linear statistic with an explicit gap bound for mixed-letter-pair mismatch sets, or (ii) an obstruction witness showing such a mixed set can make every fixed composition-difference gap vanish.

**Branch:** `research/506-s51-bgl-logclose-contest2-20261231`
**Commit:** (this commit)
