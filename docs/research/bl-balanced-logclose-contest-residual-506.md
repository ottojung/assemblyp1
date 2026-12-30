# B=L balanced-composition log-close contest residual: SEP* certificate and explicit obstruction (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (one proved certificate subclass + one explicit obstruction/witness); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-30, branch `research/506-s51-bl-balanced-logclose-contest-residual-20261230`, based on `origin/optimal-noisy`. It sharpens the B=L log-close rivals residual ([bl-contest-residual-506.md](bl-contest-residual-506.md), [bl-logclose-profile-506.md](bl-logclose-profile-506.md)) on the explicit balanced-composition subclass. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`).

## 1. Setting (imported)

As in [bl-contest-residual-506.md](bl-contest-residual-506.md): `L >= 2`, `S,g in P_L` are primitive circular length-`L` words (at `h=L` this is `C_506(L)`) that are not rotations of each other. `mm` is Hamming distance, `rot_rho` cyclic rotation, `e_rho := mm(rot_rho g, S)`, `e_(1) <= ... <= e_(L)` the sorted alignment profile, `d(g,S)=e_(1)`, `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255` (imported), `beta(g,S)=sum_{rho} f^{e_rho}`. A pair is SEP* if the deterministic fixed-point computation certifies `beta^ <= 0.405` (hence `beta <= 0.41`); non-SEP* means no such certificate, in particular `beta(g,S) > 0.40` in the residual boundary used here [imported: tournament-bl-logsep-506.md, Definition SEP* / Lemma S]. `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`, `tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)`. LO-CP cheap phase settles every listed truth with `L <= L_cp(C,k)=(1-10^-6)(1-1/C)C/R(k)` [imported: list-completeness-map-v2-506.md §4].

A word has **balanced composition** if `max_{a in {A,C,G,T}} n_a(w) - min_a n_a(w) <= 1` (exactly balanced when `4|L`); a pair is **balanced-composition** if both words are. A pair is **balanced same-composition** if moreover `n_a(S)=n_a(g)` for all `a`.

## 2. Proved certificate on an explicit subclass

**Proposition (balanced log-close SEP* certificate / obstruction).** [proved] Let `S,g in P_L` be not rotations, with `d(g,S) < d_log(L)` (log-close).

(a) (*SEP* certificate subclass, fast.*) If `e_(2) >= d2_log(L)`, then
`beta(g,S) <= f^{e_(1)} + (L-1) f^{e_(2)} <= f + (L-1) f^{d2_log(L)} < 0.285 + 0.115 = 0.40`.
Therefore the pair is SEP* (certifiable by the existing `O(L^2)` profile/beta computation) and the cheap majority-vote contest of Lemma C / SEP*-TOUR applies [imported: tournament-bl-logsep-506.md]. This is a checkable certificate: compute the sorted profile and test `e_(2)`.

(b) (*Residual obstruction, beyond C/R(k).*) Consequently a non-SEP* log-close pair can occur only in the complement subclass
`E_2(L) := { (g,S) : e_(1) < d_log(L),  e_(2) < d2_log(L) }`,
and then also `D_S(s), D_g(s') < tau_*(L)` for some nonzero shifts `s,s'` and the profile-count bounds of [bl-logclose-profile-506.md] hold [imported: Lemma S, bl-logclose-profile Proposition]. This is the exact remaining B=L obstruction after the cheap phase/SEP* route: for `L > L_cp(C,k)` it is not removed by C/R(k).

(c) (*Balanced-composition profile constraint.*) The profile-sum identity is
`sum_{rho=0}^{L-1} e_rho = L^2 - sum_{a in {A,C,G,T}} n_a(S) n_a(g)` [proved: bl-logclose-profile]. For a balanced same-composition pair with `4|L`, this is exactly `3L^2/4`. Hence on that explicit subclass a non-SEP* witness must satisfy (b) while also carrying total alignment mass `3L^2/4 - e_(1)-e_(2)` on the remaining `L-2` alignments, i.e. mean at least `(3L^2/4 - d_log(L)-d2_log(L))/(L-2) = 3L/4 + 3/2 - O(log L / L)` (polarized profile; the `+3/2` comes from `(3L^2/4)/(L-2)=3L/4+3L/(2(L-2))`).

*Proof.* (a) `e_(1)=d(g,S) >= 1` since not rotations, and `f^{e_(1)} <= f < 0.285`. For the other `L-1` alignments, `e_rho >= e_(2) >= d2_log(L)`, so `sum_{rho!=rho1} f^{e_rho} <= (L-1) f^{d2_log(L)} = (L-1) exp(-ln(1/f) * ln((L-1)/0.115)/1.255) <= (L-1) exp(-ln((L-1)/0.115)) = 0.115` using `ln(1/f) >= 1.255`. Thus `beta < 0.40`. (b) is the contrapositive of (a) together with Lemma S and the imported profile proposition. (c) is the profile-sum identity with `n_a(S)=n_a(g)=L/4` and (b)'s upper bound on `e_(1)+e_(2)`. QED.

## 3. Explicit obstruction witness (non-vacuousness)

**Witness W1 (explicit, checkable).** [proved by finite computation] Let
`S = GGATGCATGCAT` (`L=12`, primitive, composition `A:3,C:2,G:4,T:3`, spread 2) and
`g = GAATGCATGCAT` (one mutation at position 2, primitive, composition `A:4,C:2,G:3,T:3`, spread 2).
Then `S,g` are not rotations, `d(S,g)=e_(1)=1 < d_log(12)`, and the sorted alignment profile is
`[1, 2, 2, 10, 10, 10, 12, 12, 12, 12, 12, 12]`.
Therefore `e_(2)=2 < d2_log(12)`, `e_(1)+e_(2)=3 < tau_*(12)`, the profile-sum identity holds (`107 = 12^2 - (3*4 + 2*2 + 4*3 + 3*3)`), and
`beta(g,S) = 0.44745... > 0.405`.
Hence this pair lies in `E_2(12)` and is **not certified by the existing SEP* cheap contest** (it fails the `beta^ <= 0.405` certificate). The cheap profile test of Proposition 2(a) does detect the obstruction (`e_(2)=2 < d2_log(12)`), but the SEP* majority-vote certificate itself does not cover this pair.

*Scope of the witness.* [judgement] `L=12` is below the C/R(k) cheap-phase range relevant to the uniform M2 statement and is handled by the small-L branch in the actual family; W1 is used only as a concrete non-vacuity witness that the SEP* cheap contest is insufficient on some near-balanced (spread 2) B=L log-close pair. It does not instantiate `U_BL` at large `L`.

## 4. What this gives (and does not give)

- Gives a **proved fast certificate on an explicit subclass**: B=L log-close pairs with `e_(2) >= d2_log(L)` are SEP*-certified in `O(L^2)` by the existing profile computation (Proposition 2(a)).
- Gives an **exact obstruction/witness** on the complement: non-SEP* log-close pairs are exactly confined to `E_2(L)` with the profile constraints (2(b,c)), and W1 is an explicit near-balanced (spread 2) witness showing this obstruction is non-vacuous.
- Does **not** give a fast contest for pairs in `E_2(L)`.
- Does **not** close `U_BL`, does **not** prove any general lower bound, and does **not** claim milestone 2 completion.

## 5. Evidence / verifier

Finite verifier: [verify_506_bl_balanced_logclose_contest_residual.py](verify_506_bl_balanced_logclose_contest_residual.py).

Checks: [A] constants/formulas; [B] profile-sum identity on sampled/exact cases; [C] balanced same-composition sum `3L^2/4` when `4|L`; [D] algebraic SEP* certificate bound `f + (L-1)f^{d2_log(L)} < 0.40`; [E] witness W1 (primitivity, non-rotation, profile, beta, obstruction conditions, count bounds); [F] sampled/exhaustive sanity that every found non-SEP* log-close pair has `e_(1)<d_log`, `e_(2)<d2_log`, `e_(1)+e_(2)<tau_*`.

Run: `python3 -I docs/research/verify_506_bl_balanced_logclose_contest_residual.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_balanced_logclose_contest_residual.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [tournament-bl-sep-506.md](tournament-bl-sep-506.md)
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one precise, checkable statement about the B=L log-close rivals contest residual beyond C/R(k): either a proved fast contest/certificate on an explicit subclass, or an exact obstruction/witness showing why the existing cheap contest does not cover it.

**Result:** Proposition 2 gives both (small, explicit): (a) a proved fast `O(L^2)` SEP* certificate for the explicit subclass of B=L log-close pairs with `e_(2) >= d2_log(L)` (`beta < f+0.115 < 0.40`); (b) the exact complement obstruction `E_2(L)` (non-SEP* log-close pairs require `e_(1)<d_log(L), e_(2)<d2_log(L)`, near-periodic shifts, and the polarized profile-sum constraint, specializing to mean `3L/4+3/2-O(log L/L)` on balanced same-composition pairs); (c) explicit near-balanced (spread 2) witness W1 (`L=12`) with `beta=0.44745>0.405`, showing the existing SEP* cheap contest does not certify every near-balanced B=L log-close pair (W1 is not balanced-composition by the spread-1 definition).

**Epistemic class:** proved (elementary composition + imported Lemma S/profile identity) plus finite witness computation; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `lambda=14/15`; `L>=2`; B=L (`|S|=|g|=L`).

**Evidence:** [verify_506_bl_balanced_logclose_contest_residual.py](verify_506_bl_balanced_logclose_contest_residual.py) (`OK`); `--mutate` fails.

**Failed approaches:** none (small obstruction/certificate extraction, not a closure attempt).

**Recommended next packet:** either (i) an exact fast contest for the `E_2(L)` one-mutation/two-close-alignment subclass (e.g. direct one-position likelihood-ratio contest after best-alignment identification), or (ii) rule out `E_2(L)` membership for balanced-composition truths by combining the profile-sum constraint with the C_506(L) singleton-fibre condition.

**Branch:** `research/506-s51-bl-balanced-logclose-contest-residual-20261230`
**Commit:** (this commit)
