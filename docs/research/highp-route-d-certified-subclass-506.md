# HIGH-P route-D certified subclass and pure-periodic pair-balance obstruction (#506, exactly `epsilon = 1/20`)

Status: small exact research note; not Lean-checked. 2026-12-31, written on
`research/506-s51-highp-followup3-20261231` based on `origin/optimal-noisy`.
Builds on [bal-highp-506.md](bal-highp-506.md) (BAL pair meter on HIGH-P,
audited, PASS with repair R-BALM-1; Proposition HIGH-P-PM/HIGH-P-BAL-OB),
[m2-highp-followup-506.md](m2-highp-followup-506.md) (HIGH-P meter
interaction with XREP-RM), [highp-witness-506.md](highp-witness-506.md)
(explicit HIGH-P witness), [periodic-run-counts-506.md](periodic-run-counts-506.md)
(low/high thresholds, `H_RR+`, Proposition HI), [bal-meter-506.md](bal-meter-506.md)
(Lemma PM routes A/D), and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged
note is edited, no `XREP-RM` branch is added, and milestone 2 is not claimed.
Labels: [proved] for direct algebra/cited lemmas; [numerical] for finite
checks. Links are relative to `docs/research/`.

## 0. Setup (imported)

`S` is a primitive circular word of length `h > L >= 2` over `{A,C,G,T}`.
The channel is `K(a|a)=19/20`, `K(b|a)=1/60` for `b != a`; inverse channel
`M(w,y)` (`59/56` on a match, `-1/56` otherwise), `rho = 3307/3136`,
`R = 59/56`. `G_S` is the order-`lambda` de Bruijn multigraph of `S`
(`lambda = L-1`). For a contiguous pair `q`, `f_q := c_S(q)` is its cyclic
count in `S`; for a run class of primitive period `p`, `n_q := #{phi in Z_p :
P^inf[phi,phi+2)=q}`. `delta_q := p f_q - n_q h` (Lemma PM(3), `J=1`).
`m := p * floor((L-1)/p)`, `p_R(L) = floor((L-1-floor(L/2))/2)`.

HIGH-P regime (imported): a truth `S in C_506(L)` whose run decomposition at
the high threshold `tau_+ = floor((L-1)/2)` has `J=1` run class of period `p`
with `p_R(L) < p <= tau_+`.

## 1. Definition (HIGH-P route-D certified subclass)

**Definition (HP-Dcert).** [proved definition] `HP-Dcert(L)` is the set of
HIGH-P-regime truths `S in C_506(L)` (one high-threshold run class, primitive
period `p`, `p_R(L) < p <= floor((L-1)/2)`, with `p <= h/4`) for which there
exists a contiguous pair `q` with
`delta_q(S) != 0` and `m V_q(S,L) <= delta_q(S)^2`,
where `h=|S|`, `m = p * floor((L-1)/p)`, and `V_q(S,L)` is the spatial variance
of the pair indicator over cyclic length-`m` windows (Lemma PM(6)).

## 2. Route-D certification (instantiated)

**Proposition 1 (HP-Dcert route-D certification).** [proved from Lemma PM(6)]
Let `S in HP-Dcert(L)` with witness pair `q` and run class `(P,p)`, and let
`m = p * floor((L-1)/p)`. Lemma PM(6) (route D, `J=1`) applies: with
`delta_q = p f_q - n_q h != 0` and `m V_q <= delta_q^2`, the pair statistic
`Z_q` yields an estimate `h^` with `|h^ - h| <= 4p/11`; when `p <= h/4` this
margin is `< p/2`, so the integer winding is recovered by rounding and `h` is
recovered exactly. The Bernstein read count at failure probability `2^{-12}` is
`B_D(q) = ceil((54 rho^2 h^4/(m delta_q^2) + 18 V_q h^4/delta_q^2 + 2(R^2+1) h^2/|delta_q|) * ln(8192))`.

*Proof.* Direct instantiation of Lemma PM(6) in
[bal-meter-506.md](bal-meter-506.md): `HP-Dcert(L)` supplies its hypotheses
(`J=1`, `delta_q != 0`, `m V_q <= delta_q^2`). The margin and cost formulas are
those of Lemma PM(6). QED.

*Remark (parameter sanity).* For the certified witness below `p=300 <= h/4 =
1275` and `4p/11 = 1200/11 < 150 = p/2`, so the rounding recovers the integer
winding uniquely.

## 3. Concrete witness membership

**Proposition 2 (HIGH-P witness is in HP-Dcert).** [numerical, verified]
For the explicit HIGH-P witness (`L=1000`, `h=5100`, `p=300`, `P` as in
[highp-witness-506.md](highp-witness-506.md)), the high-threshold run
decomposition has `J=1` and period `300` with `p_R(1000)=249 < 300 <= 499` and
`p=300 <= h/4 = 1275`. For pair `q=CC` (`f_CC=347`, `n_CC=29`,
`delta_CC=-43800`) we have `delta_CC != 0` and `m V_CC <= delta_CC^2`
(`m=900`). Therefore HIGH-P is in `HP-Dcert(1000)`, and
`B_D(CC)=244896 <= 12,886,097.14 = c_B h^4/L` (`c_B=1/52500`).

The same route-D condition holds for all 16 contiguous pairs on this witness
(checked in [verify_506_bal_highp.py](verify_506_bal_highp.py)); `CC` is the
cheapest. This is a witness membership/cost fact, not a class closure.

## 4. Pure-periodic pair-balance obstruction

**Proposition 3 (pure-periodic pair/letter balance).** [proved] Let
`S = P^{h/p}` be purely periodic, where `P` is a primitive word of period
`p >= 1` and `h` is a positive multiple of `p`. Then for every contiguous pair
`q`, `f_q(S) = (h/p) n_q(P)` and
`delta_q(S) = p f_q(S) - n_q(P) h = 0`.
For every letter `b`, `f_b(S) = (h/p) n_b(P)` and
`delta_b(S) = p f_b(S) - n_b(P) h = 0`.

Consequently Lemma PM route D fails for every pair (and the single-letter
route-D condition fails for every letter) because the signal `delta` is zero.
Lemma PM route A is also non-informative for length: if `n_q(P)=0` then
`f_q(S)=0` as well, so an absent pair carries no nonzero count. Therefore a
purely periodic HIGH-P-regime truth lies outside `HP-Dcert(L)` and outside
the single-letter route-D meter, unless a different nonzero-signal statistic
is supplied.

*Proof.* In `S=P^{h/p}` every cyclic window of length 2 is a cyclic window of
`P` repeated `h/p` times, giving `f_q=(h/p)n_q`; the letter case is identical.
Substitution gives `delta_q = p*(h/p)*n_q - n_q*h = 0` and
`delta_b = p*(h/p)*n_b - n_b*h = 0`. The route-D failure is the
`delta==0` hypothesis failure in Lemma PM(6) / the single-letter route-D
condition. For route A, `n_q==0` implies `f_q==0`. QED.

**Concrete check.** [numerical] For `P` the HIGH-P period word (length 300,
primitive) and `S_pure = P^{17}` (`h=5100`), the verifier confirms
`delta_q(S_pure)=0` and `delta_b(S_pure)=0` for all 16 pairs and 4 letters.
The note does **not** claim `S_pure in C_506(1000)`; the algebraic obstruction
applies to any purely periodic `S=P^{h/p}`.

## 5. What this does not show

- No proof that a purely periodic HIGH-P-regime truth exists in `C_506(L)`;
  Proposition 3 is an obstruction conditional on pure periodicity.
- No proof that every balanced (all-`delta_q==0`) HIGH-P truth is purely
  periodic; non-pure balanced cases are open (cf. Proposition HIGH-P-BAL-OB in
  [bal-highp-506.md](bal-highp-506.md)).
- No structural/list-completeness claim: a truth outside `HP-Dcert(L)` may
  still be listed by high-threshold structural clauses (e.g. (R4)/(R1)-(R7) in
  `H_RR+`); this note is only about the pair/letter route-D meter.
- No XREP-RM branch, no `c_RM`/family-size change, no Lean proof, no M2
  closure claim.

## 6. Verifier

[verify_506_highp_route_d_certified_subclass.py](verify_506_highp_route_d_certified_subclass.py)
(standard library, `python3 -I`) checks blocks [A]-[D]:

- **[A]** HIGH-P witness parameters/high-threshold `J=1` class and
  `q=CC` route-D certification (`delta_CC!=0`, `m V_CC <= delta_CC^2`,
  `B_D(CC)=244896`, budget comparison).
- **[B]** Pure-periodic algebra on `S_pure = P^{17}`: all pair and letter
  `delta` values are zero and `f = (h/p)n`.
- **[C]** Route-D margin/budget arithmetic (`4p/11 < p/2`, `p <= h/4`).
- **[D]** Local link targets of this note resolve.

Run: `python3 -I docs/research/verify_506_highp_route_d_certified_subclass.py`.
Mutation: `python3 -I docs/research/verify_506_highp_route_d_certified_subclass.py --mutate`.

## Ledger

**Question.** HANDOVER priority 4 (HIGH-P follow-up, #506 M2, exact
`epsilon=1/20`): give one small exact HIGH-P certified subclass with explicit
parameters/cost, or a sharp obstruction.

**Result.** Defined `HP-Dcert(L)`: HIGH-P-regime (`J=1`, high-threshold period
`p_R(L) < p <= floor((L-1)/2)`) truths admitting some contiguous pair `q` with
`delta_q != 0` and `m V_q <= delta_q^2`. Proposition 1 (from Lemma PM(6)) gives
the explicit route-D winding recovery and Bernstein cost `B_D(q)`. Proposition 2
places the explicit HIGH-P witness in `HP-Dcert(1000)` via `CC` with
`B_D(CC)=244896 <= 12,886,097.14`. Proposition 3 gives the sharp pure-periodic
obstruction: for `S=P^{h/p}`, every pair and letter delta is zero, so route D
and single-letter route D fail for all symbols (and route A is non-informative).
No M2 closure claim.

**Epistemic class.** [proved]: Definition, Proposition 1 (Lemma PM(6)
instantiation), Proposition 3 algebra. [numerical]: Proposition 2 and concrete
pure-periodic check.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
imported audited results of [bal-meter-506.md](bal-meter-506.md),
[bal-highp-506.md](bal-highp-506.md), [highp-witness-506.md](highp-witness-506.md),
[periodic-run-counts-506.md](periodic-run-counts-506.md),
[m2-highp-followup-506.md](m2-highp-followup-506.md).

**Evidence.** [verify_506_highp_route_d_certified_subclass.py](verify_506_highp_route_d_certified_subclass.py)
(OK, `--mutate` fails every block); [verify_506_bal_highp.py](verify_506_bal_highp.py).

**Failed approaches.** None new; this packages the existing HIGH-P meter fact as
a named subclass and records the pure-periodic obstruction sharply.

**Recommended next packet.** (a) Construct or rule out a purely periodic (or
all-`delta_q==0`) HIGH-P-regime truth in `C_506(L)`; (b) a certifiable
combined-pair / non-pair statistic for the all-`delta_q==0` high-period case.
Each remains below M2 closure.

**Branch and commit.** `research/506-s51-highp-followup3-20261231`, based on
`origin/optimal-noisy`.
