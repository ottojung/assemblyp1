# `B = L` balanced orbit deficit: first real case `D >= 2` (exactly `epsilon = 1/20`)

Status: **small exact research note (one explicit D=2 deficit formula/condition);
not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28,
branch `packet-506-bl-balanced-d2-orbit-s51`, based on
`origin/optimal-noisy`. It analyzes the first real case `D >= 2` of the
balanced orbit-polarization deficit (primitivity excludes `D == 1`), gives an
explicit closed formula/condition for `D = 2`, and records what it
implies/obstructs for certificate `C-e2`. No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 2` is the read length, `B = L`, `S,g in P_L` are primitive circular
length-`L` words (singleton own-length `L`-spectrum fibre), not rotations of
each other. `mm` is Hamming distance, `rot_rho` is cyclic rotation,
`e_rho := mm(rot_rho g, S)`, `e_(1) <= ... <= e_(L)` is the sorted profile,
`e1 := e_(1) = d(g,S)`, `e2 := e_(2)`, `a := e1+e2`. `D_w(s)=mm(w,rot_s w)`.
`f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`. `beta(g,S)=sum_rho f^{e_rho}`.
`d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`.

**Balanced equal-composition case.** `4 | L` and `n_a(S)=n_a(g)=L/4` for every
`a in {A,C,G,T}`, hence `Q=L^2/4` and `sum_rho e_rho = L^2-Q = 3L^2/4`
(profile-sum identity, [bl-logclose-profile-506.md](bl-logclose-profile-506.md)).

Imported:

- (S) Lemma S / profile note: a non-SEP* pair (`beta>0.40`) has `e1 < d_log(L)`,
  `e2 < d2_log(L)`, `a < tau_*(L)`, and for a non-rotation pair `e1>=1`.
  [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md),
  [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- (O) Orbit Lipschitz: for the two closest alignments, `delta:=rho2-rho1 != 0`,
  `D := D_g(delta) = mm(g,rot_delta g) <= a < tau_*(L)`, and
  `e_{rho1+k*delta} <= e1 + k*D` for `k>=0`.
  [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- (P) Primitivity excludes `D==0,1`: for primitive `g` and `delta != 0 (mod L)`,
  `D_g(delta) >= 2`. Reason: the shift `i -> i+delta (mod L)` partitions `Z_L`
  into cycles of length `m=L/gcd(L,delta)>=2`; on every non-constant cycle the
  number of mismatch positions is `>=2` (a cyclic word cannot change value only
  once around a cycle), and if all cycles were constant then `rot_delta g=g`, a
  nontrivial period contradicting primitivity. `D_g(delta)=0` is the same
  contradiction. This is Proposition 1 of
  [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md). (For a 4-letter alphabet
  `D` may be odd, e.g. 3, so `D>=2` is the correct first real case.)
- (Def) Balanced orbit-polarization deficit (algebra of
  [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md) Lemma 2/5 with
  `Q=L^2/4`; the same deficit algebra is stated in the unmerged packet
  `bl-balanced-orbit-polar-506.md` on branch
  `packet-506-bl-balanced-orbit-polar-s51`, whose independent audit
  `bl-balanced-orbit-polar-506-audit.md` on
  `research/506-s51-audit-bl-balanced-orbit-polar` confirms this deficit but
  flags that packet's `D==1` exclusion as vacuous for primitive pairs and its
  `B1` formula as a transcription error; those files are not on this branch):
  for a balanced equal-composition non-rotation pair,
  `m=L/gcd(L,delta)>=2`, `t:=floor((L-1-e1)/D)`,
  `R_ub(m,D,e1) := sum_{k=2}^{min(m-1,t)} (L-e1-kD) <= L^2/4 + a - 2L`.
  If `m >= t+1` (full orbit), this is
  `R_full(D,e1) := sum_{k=2}^{t} (L-e1-kD) <= L^2/4 + a - 2L`.
- (C-e2) C-e2 sufficient certificate: for a non-rotation pair,
  `e2 >= d2_log(L)` implies `beta(g,S) <= f^{e1} + (L-1) f^{e2} <= f + 0.115 < 0.40`.
  [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) Proposition 1.

## 1. General full-orbit deficit formula

Let `D>=1` be an integer and `q:=floor((L-1-e1)/D)`, `r:=(L-1-e1) mod D`,
`0 <= r < D`, so `q=t` and `L-1-e1 = qD+r`.

**Lemma 1 (closed form, elementary).** [proved] For `q>=2`,
`R_full(D,e1) = (q-1) * (D*(q-2)/2 + (r+1))`.
For `q<=1`, `R_full(D,e1)=0`.

*Proof.* `R_full(D,e1)=sum_{k=2}^{q}(L-e1-kD)=(q-1)(L-e1)-D*(q(q+1)/2-1)`.
Substituting `L-e1=qD+r+1` gives
`(q-1)(qD+r+1)-D*q(q+1)/2 + D = D*q(q-3)/2 + D + (q-1)(r+1) = (q-1)(D*(q-2)/2 + r+1)`.
The `q<=1` case is an empty sum. QED.

## 2. First real case `D=2`: explicit formula and condition

By (P), `D==0` and `D==1` are impossible for primitive `g` and `delta!=0`; thus
the first real case is `D>=2`, and `D=2` is its minimal instance.

Assume `D=2` and `m >= t+1` (full orbit). Write `q=floor((L-1-e1)/2)`,
`r=(L-1-e1) mod 2 in {0,1}`.

**Proposition 2 (D=2 deficit, exact).** [proved]

1. (Closed form.)
   - if `L-e1` is odd (`r=0`, `q=(L-e1-1)/2`): `R_full(2,e1) = (q-1)^2 = (L-e1-3)^2/4`;
   - if `L-e1` is even (`r=1`, `q=(L-e1-2)/2`): `R_full(2,e1) = q(q-1) = (L-e1-2)(L-e1-4)/4`.

2. (Deficit condition.) The full-orbit balanced deficit is equivalent to
   `a = e1+e2 >= B2(L,e1)`, where `B2(L,e1) := R_full(2,e1) - L^2/4 + 2L`, i.e.
   - `L-e1` odd: `B2(L,e1) = (1-e1)*L/2 + (e1+3)^2/4`;
   - `L-e1` even: `B2(L,e1) = (1-e1)*L/2 + (e1+2)(e1+4)/4`.

3. (Small-e1 values.) For balanced lengths (`4|L`, hence `L` is even):
   - `e1=1` (`L-e1` odd): `B2(L,1) = 4`, so the condition is `e2 >= 3`.
   - `e1=2` (`L-e1` even): `B2(L,2) = 6 - L/2`.
   - `e1=3` (`L-e1` odd): `B2(L,3) = 9 - L`.
   In particular for `e1=1` the D=2 full-orbit deficit is exactly the constant
   lower bound `e2 >= 3`, independent of `L`.

*Proof.* (1) is Lemma 1 with `D=2`: `R_full = (q-1)(2*(q-2)/2 + r+1) = (q-1)(q-1+r)`.
(2) is (Def): `R_full <= L^2/4 + a - 2L <=> a >= R_full - L^2/4 + 2L`.
For `L-e1` odd, `(L-e1-3)^2/4 - L^2/4 + 2L = ((1-e1)L/2 + (e1+3)^2/4)` by direct
expansion: `(L-(e1+3))^2 - L^2 + 8L = -2(e1+3)L + (e1+3)^2 + 8L = 2(1-e1)L + (e1+3)^2`.
For `L-e1` even, `(L-e1-2)(L-e1-4)/4 - L^2/4 + 2L = ((1-e1)L/2 + (e1+2)(e1+4)/4)`
by direct expansion: `(L-(e1+2))(L-(e1+4)) - L^2 + 8L = -(2e1+6)L + (e1+2)(e1+4) + 8L = 2(1-e1)L + (e1+2)(e1+4)`.
(3) is substitution. QED.

## 3. Consequence for C-e2 (obstruction, exact)

**Corollary 3 (D=2 does not force C-e2).** [proved]

1. (D=2 full orbit is weak.) For balanced `4|L` and `e1=1`, the D=2 full-orbit
   deficit condition is `e2 >= 3` (Proposition 2(3)), whereas C-e2 would require
   `e2 >= d2_log(L) = ln((L-1)/0.115)/1.255`. Since `d2_log(8)=3.27...`,
   `d2_log(12)=3.63...`, and `d2_log(L)` grows logarithmically, the D=2 deficit
   is strictly weaker than C-e2 for every relevant `L>=8` (and is not even
   integer-tight at `L=8`, where C-e2 needs `e2>=4` but D=2 gives only `e2>=3`).
   For `e1>=2`, `B2(L,e1) - e1 <= 6-L/2 - 2 = 4-L/2 <= 0` for `L>=8`, so the D=2
   condition is vacuous.

2. (Small-orbit regime is weaker.) If `m < t+1`, then
   `R_ub(m,2,e1) <= R_full(2,e1)` (fewer positive terms), hence the D=2 deficit
   condition is no stronger than in the full-orbit case.

3. (D>=3 is no stronger than D=2 in the checked range / first real obstruction.)
   The deficit right-hand side is `L^2/4 + a - 2L` (independent of `D`), while
   `R_full(D,e1)` is the sum of `t-1` terms with steeper decrement `D`. Exact
   checks (verifier [D]) show `R_full(D,e1) <= R_full(2,e1)` for the relevant
   balanced ranges tested (`D>=2`, `e1>=1`, `4|L`, `a < tau_*(L)`), so larger
   `D` does not rescue C-e2 by this route. (This is a checked monotonicity
   statement, not used as a proof step.)

*Proof of (1)-(2).* (1) is Proposition 2(3) compared with C-e2's threshold
`d2_log(L)`. (2) is termwise: `R_ub` omits positive terms
`L-e1-kD > 0` for `k>=m`. QED.

**Net effect.** The D=2 orbit-polarization deficit is an exact but weak
necessary condition: it is compatible with very small `e2` (e.g. `e2=3` when
`e1=1`) and therefore does **not** imply C-e2 and does **not** close the
balanced B=L residual or Family I. It does, however, give the correct
first-real-case formula showing that the polarization/nearest-orbit deficit
route has no force against C-e2 already at `D=2`.

## 4. What this does not claim

- No claim that balanced non-SEP* pairs do not exist.
- No proof of C-e2 and no closure of the balanced residual or Family I.
- No general lower bound, no Lean-checked statement.
- No claim that a D=2 balanced near-periodic non-SEP* witness exists.
- The D>=3 monotonicity remark in Corollary 3(3) is finite-checked evidence,
  not a general proof.

## 5. Evidence / verifier

Verifier: [verify_506_bl_balanced_d2_orbit.py](verify_506_bl_balanced_d2_orbit.py)
(stdlib only, deterministic). Checks:

- [A] constants and imported identities (`ln(1/f)`, `d_log/d2_log/tau_*`,
  `sum e_rho=3L^2/4`, `Q=L^2/4`).
- [B] Lemma 1 closed form for `R_full(D,e1)` against direct summation over
  representative `(L,e1,D)`.
- [C] Proposition 2: D=2 closed forms and `B2(L,e1)` formulas, including the
  `e1=1 => e2>=3` case, on balanced lengths `4|L`.
- [D] Corollary 3 obstruction: D=2 deficit is weaker than C-e2
  (`B2(L,1)-1 < ceil(d2_log(L))` for relevant `L`), small-orbit weakening, and
  D>=3 no-stronger-than-D=2 check on tested ranges.
- [E] Actual balanced-pair sanity: for exhaustive/sampled balanced primitive
  pairs, `D_g(delta) >= 2`, the deficit inequality holds, and D=2 cases satisfy
  Proposition 2.
- [F] Mutation: `--mutate` flips the D=2 e1=1 constant bound and fails.

Run: `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` prints
`OK`. `--mutate` prints `MUTATION FAIL` and exits 1.

## References

- [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md)
- `bl-balanced-orbit-polar-506.md` (unmerged packet, branch
  `packet-506-bl-balanced-orbit-polar-s51`; audited in
  `bl-balanced-orbit-polar-506-audit.md` on
  `research/506-s51-audit-bl-balanced-orbit-polar`; not on this branch)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Analyze the first real `D>=2` case (primitivity excludes `D==1`)
of the balanced B=L orbit deficit: give an explicit D=2 deficit formula/condition
and determine what it implies/obstructs for C-e2.

**Result:** For primitive balanced equal-composition non-rotation pairs,
`D=D_g(delta)>=2`. The full-orbit balanced deficit has closed form
`R_full(D,e1)=(q-1)(D*(q-2)/2+r+1)` (`q=floor((L-1-e1)/D)`, `r=(L-1-e1) mod D`).
For `D=2` this gives `R_full(2,e1)=(q-1)^2` when `L-e1` is odd and
`q(q-1)` when `L-e1` is even, yielding the explicit condition
`a=e1+e2 >= B2(L,e1)` with `B2(L,1)=4` (i.e. `e2>=3`) and
`B2(L,e1)-e1 <= 4-L/2 <= 0` for `e1>=2` on balanced `L>=8` (vacuous). This is far weaker than
C-e2's threshold `e2 >= d2_log(L) ~ log L`, so D=2 (and, by the checked
monotonicity, larger D / small-orbit cases) does not force C-e2. It obstructs
closure of C-e2 by the orbit-polarization deficit route at the first real case.

**Epistemic class:** proved elementary counting/algebra (Lemma 1, Proposition 2,
Corollary 3(1)-(2)); finite monotonicity/witness checks (Corollary 3(3),
pair sanity). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` pairs (`4|L`, `Q=L^2/4`);
primitive non-rotation pair; imported orbit/profile facts cited above.

**Evidence:** [verify_506_bl_balanced_d2_orbit.py](verify_506_bl_balanced_d2_orbit.py)
(`OK`); `--mutate` fails.

**Failed approaches:** none (boundary extraction, not a closure attempt).

**Recommended next packet:** move past the nearest-orbit deficit route for C-e2:
either (a) find/prove a stronger full-profile certificate using balanced
composition beyond the two-term/orbit-envelope truncation, or (b) search for an
explicit balanced non-SEP* witness (must satisfy `e2 < d2_log(L)`, `D>=2`, and
the deficit bound).

**Branch:** `packet-506-bl-balanced-d2-orbit-s51`
**Commit:** (this commit)
