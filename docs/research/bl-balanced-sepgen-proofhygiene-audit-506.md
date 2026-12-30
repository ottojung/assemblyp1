# Audit: bl-balanced sepgen proof-hygiene note (#506, milestone 2)

## Scope
Independent audit of
[bl-balanced-sepgen-proofhygiene-506.md](bl-balanced-sepgen-proofhygiene-506.md)
and its original verifier
[verify_506_bl_balanced_sepgen_proofhygiene.py](verify_506_bl_balanced_sepgen_proofhygiene.py),
session 51, 2026-12-30.

Scope lock (unchanged): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre, unknown `h >= L >= 2`; branching allowed; common
read length `L`; `n` iid uniform-start oriented reads; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`,
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`.  No other noise
rate, no general lower bound, no milestone completion claim.

## Verdict
**FAIL (as submitted) / PASS (after repairs R-BLB1..R-BLB8 applied in this packet).**

The note's core arithmetic identities (channel constants, K_M sieve bounds,
row-constant algebra, guard arithmetic) check out, but the submitted note had
substantive proof-hygiene defects: garbled L=31 boundary prose, a stale
exhaustive-range claim, and an invalid closure route that cited a Bernstein
bound at `D0=tau_0(L)` even though that Bernstein bound is above `1/(1000 L)`
for 2638 values in `L=31..2865`.  The original verifier was non-semantic
(substring checks + 5 string mutations) and did not detect these defects.

## Findings

### F1 (substantive): §1.4 Bernstein-at-D0 is not a valid closure route
The note claimed `p_cmp(L,D) <= exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0))` for
`D>=D0` and "It suffices to prove the binding case at D0=tau_0(L)".  The
monotone Bernstein envelope is a valid probability upper bound, but
`exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0)) > 1/(1000 L)` for 2638 values of
`L` in `31..2865` (first 31, last 2865, worst ratio `16.716252...` at
`L=38, D0=26`).  Therefore Bernstein-at-D0 does not establish the target.
The actual closure uses the exact Chernoff exponent `Ew` exhaustively over
`L=31..50000` plus the analytic tail, as in
[sepgen-r4close-506.md](sepgen-r4close-506.md) /
[sepgen-r4close-506-audit.md](sepgen-r4close-506-audit.md).
Repair: R-BLB3, R-BLB4.

### F2 (substantive prose): §1.2 garbled tau_0(31) boundary
Submitted text: `tau_0(31) = 25 < 3*31^2/(4*30) = 24.025... is false; actually
tau_0(31) = 24 ... so L=31 is not vacuous by this bound`.  The arithmetic was
right in the correction but the lead sentence was self-contradictory/garbled.
Correct values: `tau_0(30)=24 > 675/29=23.275...` (last vacuous by averaging
bound); `tau_0(31)=24 < 2883/120=24.025...` (not vacuous by averaging bound).
Repair: R-BLB1.

### F3 (stale claim): §1.3 / §1.6 range and provenance
Submitted §1.3 claimed "finite verifier checks this on `L = 31..2000` and a
sparse grid to `10^12`" and §1.6 said "49970 values checked" but did not make
the exhaustive true-Chernoff range / non-Bernstein nature explicit.  The real
exhaustive certificate is `L=31..50000` (true Chernoff), worst
`p_cmp*L = 0.0002659447321` at `L=35, D=25`.  Repair: R-BLB2, R-BLB3, R-BLB6
text.

### F4 (formula inconsistency): §2.2 per-prime count
§2.2 stated Gaussian elimination costs `<= 4*h^3 + 6*h^2 + 6*h` and total per
prime `<= 4*h^3 + 9*h^2 + 10*h`, but §2.3 used the formula
`P(h)*(h^3 + 3*h^2 + 4*h) + ...` and km-quantified-506.md D4 derives
`<= h^3` (conservative cubic) plus `<=3*h^2+4*h`, total `<= h^3+3*h^2+4*h`.
The `4*h^3...` text was inconsistent with the formula used.  Repair: R-BLB5.

### F5 (overclaim): §2.3 monotonicity wording
"T/h^4 ... ratio decreases thereafter" is false (14 local increases over
`h=2..20000`; max still at `h=2`, value `95/8=11.875`).  The bound holds but is
not monotone.  Repair: R-BLB6.

### F6 (justification gap): §3.2.3 `J <= 3L`
The coarse bound `K <= 33*L^2` gives only `J <= ceil(log2(33*L^2))`, which is
`8 > 6` at `L=2`; the exact `L=2` value is `K=20`, `J=5 <= 6`.  The intended
bound is true by exact finite check, but the stated justification was
insufficient at `L=2`.  Repair: R-BLB7.

### F7 (logic direction): §3.2.4 K_M equality caveat
The note said the quantified `K_M <= 64` makes the `K_M > 2^4123` clause
"disprovable..." but also wrote confusing `K_M <= 64 << 2^4123` and a
self-contradictory summary.  Correct direction: quantified `K_M <= 64 <= 2^4123`
means the `K_M > 2^4123` disjunct is false, so it cannot rescue the
equality/judgement caveat.  Row 29 also now has explicit
`C_Q(Q)=160000*(8*Q^2*16^Q+2)` from monotone-lap-cq-506.md (R-MLC-1).  Repair:
R-BLB8.

### F8 (verifier weakness): original verifier non-semantic
`verify_506_bl_balanced_sepgen_proofhygiene.py` checked substring presence and
5 string mutations; it did not recompute Chernoff exponents, tau_0 boundaries,
K_M sieve, or row algebra.  It therefore could not detect F1-F7.  Repair:
added [verify_506_bl_balanced_sepgen_proofhygiene_audit.py](verify_506_bl_balanced_sepgen_proofhygiene_audit.py).

## Repairs applied (R-BLB1..R-BLB8)
- **R-BLB1**: fixed §1.2 tau_0(30/31) boundary prose; added near-integer
  ambiguity note (min distance >1e-7 on 31..50000).
- **R-BLB2**: replaced stale `31..2000 + sparse grid to 10^12` claim with
  exhaustive true-Chernoff `31..50000` certificate and worst-case value.
- **R-BLB3**: rewrote §1.4 to separate valid Bernstein monotone envelope from
  the insufficient Bernstein-at-D0 target; cited sepgen-r4close true-Chernoff
  closure.
- **R-BLB4**: rewrote §1.5 to state Bernstein is a valid weaker probability
  upper bound (`Ew_B <= Ew` in checked ranges), sufficient for the
  `L>=50000` tail, not sufficient at small-L D0.
- **R-BLB5**: made §2.2 per-prime formula consistent with km-quantified D4 /
  §2.3 (`<= h^3 + 3*h^2 + 4*h`).
- **R-BLB6**: removed false "decreases thereafter"; recorded 14 local
  increases and the N_mod provenance (row-constants-506.md) with finite maxima.
- **R-BLB7**: justified `J<=3L` by exact finite check and recorded `L=2`
  exact `K=20, J=5` caveat (coarse `33*L^2` alone insufficient at L=2).
- **R-BLB8**: corrected K_M equality-caveat direction and recorded row-29
  explicit `C_Q(Q)=160000*(8*Q^2*16^Q+2)`.

## Evidence (this packet)
- `python3 -I docs/research/verify_506_bl_balanced_sepgen_proofhygiene.py` -> OK.
- `python3 -I docs/research/verify_506_bl_balanced_sepgen_proofhygiene_audit.py` -> OK
  (190265 checks; exhaustive `L=31..50000` worst `p_cmp*L=0.000265944732` at
  `L=35,D=25`; `K_M max T/h^4=11.875000` at `h=2`; Bernstein-D0 failures=2638).
- `python3 -I docs/research/verify_506_bl_balanced_sepgen_proofhygiene_audit.py --mutate`
  -> `OK: 13/13 semantic mutations caught`.
- `python3 scripts/check-research-docs.py` -> `OK: research docs check passed`.

## Failed approaches / non-conclusions
- Bernstein-at-D0 is not a proof of `p_cmp(L,tau_0(L)) <= 1/(1000L)` for the
  full `L>=31` range (fails 2638 cases).  This does not refute the target; the
  exact Chernoff certificate closes it.
- No milestone-2 closure claim. No other noise rate. No general lower bound.

## Recommended next packet
Return to a substantive #506 milestone-2 frontier per HANDOVER priorities
(BAL/TWO meter or spread-case obstruction), or quantify `C_word(c0)` under the
project word-RAM convention to make `K_M` a single named constant.  This audit
packet is hygiene-only.

## Epistemic class
`[proved]` for the arithmetic/finite claims checked by the audit verifier.
`[imported]` for cited probabilistic/number-theoretic ingredients
(sepgen/r4close/K_M/RS/X5) as recorded in the cited audited notes.
No closure claim.
