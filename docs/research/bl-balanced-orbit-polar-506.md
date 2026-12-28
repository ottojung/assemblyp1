# `B = L` balanced orbit-polarization deficit (exactly `epsilon = 1/20`)

Status: **small exact research note (one orbit-Lipschitz/polarization lemma);
not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28,
branch `packet-506-bl-balanced-orbit-polar-s51`, based on
`origin/optimal-noisy`. It gives one explicit orbit-Lipschitz/polarization
lemma for balanced equal-composition `B=L` pairs (`Q=L^2/4`) and records
whether it supports or obstructs certificate `C-e2` of
[bl-balanced-residual-506.md](bl-balanced-residual-506.md). No leaf label is
changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 2` is the read length, `B = L`, `S,g in P_L` are primitive circular
length-`L` words (singleton own-length `L`-spectrum fibre), not rotations of
each other. `mm` is Hamming distance, `rot_rho` is cyclic rotation,
`e_rho := mm(rot_rho g, S)`, `e_(1) <= ... <= e_(L)` is the sorted profile,
`e1 := e_(1) = d(g,S)`, `e2 := e_(2)`, `a := e1+e2`. `D_w(s)=mm(w,rot_s w)`.
`f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`. `beta(g,S)=sum_rho f^{e_rho}`.
`d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`,
`tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)`. `Q := sum_a n_a(S)n_a(g)`.

**Balanced equal-composition case.** `4 | L` and `n_a(S)=n_a(g)=L/4` for every
`a in {A,C,G,T}`, hence `Q=L^2/4` and `sum_rho e_rho = L^2-Q = 3L^2/4`
(profile-sum identity, [bl-logclose-profile-506.md](bl-logclose-profile-506.md)).

Imported:

- (S) Lemma S / profile note: a non-SEP* pair (`beta>0.40`) has `e1 < d_log(L)`,
  `e2 < d2_log(L)`, `a < tau_*(L)`, and for a non-rotation pair `e1>=1`.
  [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md),
  [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- (O) Orbit Lipschitz: for the two closest alignments, `delta:=rho2-rho1 != 0`,
  `D := D_g(delta) = mm(g,rot_delta g) <= a < tau_*(L)`, `D>=1`, and
  `e_{rho1+k*delta} <= e1 + k*D` for `k>=0`.
  [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- (C-e2) Direct contrapositive: for a non-rotation pair, `e2 >= d2_log(L)`
  implies `beta <= f^{e1} + (L-1) f^{e2} <= f + 0.115 < 0.40`.
  [bl-balanced-residual-506.md](bl-balanced-residual-506.md) (E4)

## 1. Lemma (balanced orbit-Lipschitz/polarization deficit)

Let `S,g` be a balanced equal-composition non-rotation pair (`Q=L^2/4`), let
`rho1,rho2` attain `e1,e2`, `delta=rho2-rho1 (mod L) != 0`,
`D=D_g(delta) >= 1`, `m := L/gcd(L,delta) >= 2`, and
`t := floor((L-1-e1)/D)`.

**(1) Orbit-Lipschitz envelope (imported).** For every `k>=0`,
`e_{rho1+k*delta} <= min(L, e1 + k*D)`.

**(2) Balanced polarization deficit.** Define
`R_ub(m,D,e1) := sum_{k=2}^{min(m-1,t)} (L - e1 - k*D)` (empty sum `0`).
Then
`R_ub(m,D,e1) <= L^2/4 + a - 2L`.

*Proof.* The orbit `O_delta={rho1+k*delta : k=0,...,m-1}` has size `m`. The far
orbit points `k=2,...,m-1` satisfy `e_{rho1+k*delta} <= min(L,e1+kD)` by (1).
The `L-m` non-orbit points satisfy `e_rho <= L`. Therefore
`3L^2/4 = sum_rho e_rho <= e1+e2 + sum_{k=2}^{m-1} min(L,e1+kD) + (L-m)*L`.
Rearranging gives
`sum_{k=2}^{m-1} max(0, L-e1-kD) <= L^2/4 + a - 2L`.
For `k>t`, `L-e1-kD <= 0`, so the left side is `R_ub(m,D,e1)`. QED.

**(3) Full-orbit specialization.** If `m >= t+1` (equivalently
`gcd(L,delta) <= floor(L/(t+1))`), then
`R_full(D,e1) := sum_{k=2}^{t} (L-e1-kD) <= L^2/4 + a - 2L`.
Moreover `R_full(D,e1) = (t-1)(L-e1) - D*(t*(t+1)/2 - 1)` (closed form, exact
integer arithmetic).

*Proof.* `m>=t+1` makes every `k=2,...,t` a far orbit index; for `k>t` the term
is non-positive. The closed form is `sum_{k=2}^{t}(L-e1) - D*sum_{k=2}^{t}k`.
QED.

**(4) D=1 full-orbit obstruction (explicit).** Assume `D=1` and `m >= t+1`
(for `e1>=1` this means `m==L`, i.e. `gcd(L,delta)==1`, since `t=L-1-e1` and
the only divisor of `L` at least `L-e1` is `L` when `e1 < L/2`). Then
`R_full(1,e1) = (L-e1-2)(L-e1-1)/2`, and (3) gives the necessary condition
`a = e1+e2 >= B1(L,e1)`, where
`B1(L,e1) := (L-e1-2)(L-e1-1)/2 - L^2/4 - e1 + 2L`.
In particular
`B1(L,1) = L^2/4 - L/2 + 2` and `B1(L,2) = L^2/4 - 3L/2 + 4`.

*Proof.* Substitute `D=1`, `t=L-1-e1` in (3). QED.

## 2. Consequence for C-e2 (supports / obstructs, exact)

Let `S,g` be a balanced non-rotation pair in the non-SEP* candidate regime
`a = e1+e2 < tau_*(L)` (necessary by (S); equivalently, failure of this regime
is harmless for C-e2).

**Supports C-e2 (D=1, full orbit excluded).** For every `L>=8` and every
`1 <= e1 <= e2` with `e1+e2 < tau_*(L)`,
`B1(L,e1) = L^2/4 - (2e1-1)*L/2 + (e1^2+e1+2)/2`.
In the non-SEP* range `e1 < d_log(L) < tau_*(L) = O(log L)`, so
`B1(L,e1) = L^2/4 + O(L log L)`, which is > `tau_*(L)` for all `L>=8`
(checked exactly in the verifier for the relevant range `1 <= e1 < d_log(L)`,
`L>=8`, `4|L`). Concretely `B1(L,1)=L^2/4-L/2+2 > tau_*(L)` for all `L>=8`.
Therefore a balanced non-SEP* candidate cannot have `D=D_g(delta)==1` and full
orbit `m>=t+1`; in particular no balanced non-SEP* candidate has `D==1` and
`gcd(L,delta)==1` for `L>=8`. This excludes the `D==1` large-orbit corner of
the balanced non-SEP* search space.

**Obstructs closure-by-this-route (D>=2 remains).** The same polarization budget
is `R_full(D,e1) <= L^2/4 + a - 2L`, but `R_full(D,e1) ~ L^2/(2D)`. For
`D>=2` this is `<= ~L^2/4`, which is compatible with the right-hand side up to
the `O(L log L)` margin. For example `D=2`, `e1=1`, even `L=2p` gives
`R_full(2,1)=(p-2)^2` and the condition `e2 >= 3`, which is weak (far below
`d2_log(L)` for relevant `L`). Thus the orbit-Lipschitz/polarization deficit does **not** force
`e2 >= d2_log(L)` in general and does **not** imply C-e2.

**Net effect.** The lemma is a small exact structural constraint: it rules out
the `D==1` full-orbit balanced non-SEP* corner, but leaves the `D>=2` regime
(and small-orbit regimes where `R_ub` is small) open. It neither proves nor
refutes C-e2.

## 3. What this does not claim

- No claim that balanced non-SEP* pairs do not exist.
- No proof of C-e2 and no closure of the balanced residual or Family I.
- No general lower bound, no Lean-checked statement.
- The D=1 exclusion is only in the full-orbit regime `m>=t+1`; small-orbit
  D=1 cases (where present) are not excluded by this lemma.

## 4. Evidence / verifier

Verifier: [verify_506_bl_balanced_orbit_polar.py](verify_506_bl_balanced_orbit_polar.py)
(stdlib only, deterministic). Checks:

- [A] constants and imported identities (`ln(1/f)`, `d_log/d2_log/tau_*`,
  `sum e_rho=3L^2/4`, `Q=L^2/4`).
- [B] Lemma (2): `R_ub(m,D,e1) <= L^2/4 + a - 2L` on exhaustive balanced pairs
  for `L=4,8` and sampled balanced pairs for `L=12,16,20`.
- [C] Lemma (3)-(4): closed form of `R_full`, D=1 formula, and the inequality
  `B1(L,1) > tau_*(L)` for all relevant `L` (exact integer arithmetic).
- [D] D=2 boundary: exact small-L values show the condition is vacuous/weak
  (obstruction to closure-by-this-route), while D=1 is impossible in the
  non-SEP* range.
- [E] Mutation: `--mutate` flips the D=1 obstruction threshold and fails.

Run: `python3 -I docs/research/verify_506_bl_balanced_orbit_polar.py` prints
`OK`. `--mutate` prints `MUTATION FAIL` and exits 1.

## References

- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one explicit orbit-Lipschitz/polarization lemma for balanced
equal-composition `B=L` pairs (`Q=L^2/4`) that supports or obstructs `C-e2`.

**Result:** Proved the balanced orbit-polarization deficit
`R_ub(m,D,e1)=sum_{k=2}^{min(m-1,t)}(L-e1-kD) <= L^2/4 + a - 2L` (from orbit
Lipschitz plus `Q=L^2/4`). In the full-orbit regime this gives
`R_full(D,e1) <= L^2/4+a-2L`. For `D==1` this forces
`a >= B1(L,e1) ~ L^2/4`, which is incompatible with the non-SEP* necessary
range `a < tau_*(L)` for `L>=8` (supports C-e2 by excluding the D=1 full-orbit
corner). For `D>=2` the bound is compatible with `a < tau_*(L)` (e.g. D=2,e1=1
gives only `e2>=3`), so it obstructs closure of C-e2 by this route.

**Epistemic class:** proved elementary counting/Lipschitz algebra + finite
exact checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` pairs (`4|L`, `Q=L^2/4`);
imported orbit/profile facts cited above.

**Evidence:** [verify_506_bl_balanced_orbit_polar.py](verify_506_bl_balanced_orbit_polar.py)
(`OK`); `--mutate` fails.

**Failed approaches:** none (boundary extraction, not a closure attempt).

**Recommended next packet:** combine the deficit with the small-orbit case
(`m < t+1`, i.e. large `gcd(L,delta)`) and/or a lower bound on `D=D_g(delta)`
for primitive balanced words to decide whether D>=2 can actually occur together
with `a < tau_*(L)` and `Q=L^2/4`; alternatively search for an explicit balanced
non-SEP* witness satisfying the deficit constraint.

**Branch:** `packet-506-bl-balanced-orbit-polar-s51`
**Commit:** (this commit)
