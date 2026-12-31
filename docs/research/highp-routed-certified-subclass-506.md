# HIGH-P route-D certified subclass (explicit parameters/cost) (#506, M2, epsilon=1/20)

**Status.** Small exact checked step (research note, not audited, not Lean-checked). 2026-12-31, written on `research/506-s51-bl-balanced-highp-followup2-20261231` based on `origin/optimal-noisy`. Builds on [bal-highp-506.md](bal-highp-506.md) (HIGH-P witness, route D on one instance), [balanced-highp-period-506.md](balanced-highp-period-506.md) (balanced high-period obstruction/residue), [bal-meter-506.md](bal-meter-506.md) (Lemma PM / route D), [highp-witness-506.md](highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem, no milestone claim, no Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/`R_meter`.

## 0. Question

Follow up [bal-highp-506.md](bal-highp-506.md): the HIGH-P witness is certified by Lemma PM route D on a pair with large `|delta_q|`. This note isolates the corresponding **concrete certified subclass** (a checkable condition with explicit parameters and cost), and records the complementary sharp obstruction (balanced high-period). It does not claim M2 closure.

## 1. Setup (imported)

`S` is a primitive circular word of length `h > L >= 2` over `{A,C,G,T}`. The channel/noise constants are as in [bal-meter-506.md](bal-meter-506.md): `rho = 3307/3136`, `R = 59/56`. For a contiguous pair `q`, `f_q` is its cyclic count in `S`; for a run class of primitive period `p` with run word `P`, `n_q` is the number of phase occurrences of `q` in `P` per period. For `J=1`, `delta_q(S) := p*f_q(S) - n_q(P)*h` and `V_q(S) := (1/h) * sum_{s=0}^{h-1} (cnt_q(s,m)/m - f_q/h)^2`, where `m := p*floor((L-1)/p)` and `cnt_q(s,m)` counts `q` in the first `m` pair positions of the length-`L` read window starting at `s` (Lemma PM, [bal-meter-506.md](bal-meter-506.md), audited dependencies as stated there).

HIGH-P parameters fixed for the explicit family below: `L=1000`, `h=5100`, `p=300`, `R_run=1100`, `p_R(L)=249`, `p_high(L)=floor((L-1)/2)=499`, `m=900`, `h/4=1275`.

## 2. Definition (HP-RD certified subclass)

**Definition (HP-RD).** Fix `L>=2`, `h>4p`, and `p` with `p_R(L) < p <= floor((L-1)/2)`. A primitive circular `S in C_506(L)` of length `h` is in `HP-RD(L,h,p)` if:

1. its high-threshold run analysis (`tau_+ = floor((L-1)/2)`) has `J=1` dominant run class of primitive period `p` (a HIGH-P instance in the sense of [highp-witness-506.md](highp-witness-506.md) / [periodic-run-counts-506.md](periodic-run-counts-506.md));
2. there exists a contiguous pair `q` with `delta_q(S) != 0` and `m*V_q(S) <= delta_q(S)^2`, where `m=p*floor((L-1)/p)`.

The pair `q` is a *route-D certificate* for `S`.

## 3. Certification (exact, parameters/cost)

**Proposition (HP-RD certification).** [proved from Lemma PM(6); finite checks in verifier] Let `S in HP-RD(L,h,p)` with certificate pair `q`. Then route D of Lemma PM applies:

1. `J=1`, `p <= h/4`, `delta_q != 0`, and `m*V_q <= delta_q^2`.
2. The rounding margin is `|h^ - h| <= 4p/11 < p/2` (using `p<=h/4`), so the winding number `w = round((h^ - C)/p)` is recovered exactly and the output length is `h`.
3. The Bernstein read count at failure probability `2^{-12}` is
   `B_D(q) = ceil((54 rho^2 h^4/(m delta_q^2) + 18 V_q h^4/delta_q^2 + 2(R^2+1) h^2/|delta_q|) * ln(8192))`,
   which is explicit in `(h,p,m,delta_q,V_q)`.

*Proof.* This is Lemma PM(6) ([bal-meter-506.md](bal-meter-506.md)) specialized to the HP-RD condition; the margin uses `p<=h/4` exactly as in Lemma PM(6). QED.

**Corollary (universal sufficient condition).** [proved] For any `J=1` instance and any pair `q`, `V_q(S) <= 1` (since `d_{q,s} := cnt_q(s,m)/m - n_q/p` lies in `[-1,1]`). Therefore the variance condition in Definition HP-RD(2) is implied by `|delta_q(S)| >= ceil(sqrt(m))` (equivalently `m <= delta_q(S)^2`). This is sufficient, not necessary (the witness has much smaller `V_q`).

## 4. Concrete certified family (explicit)

Fix `L=1000, h=5100, p=300, R_run=1100, m=900`, and the deterministic primitive period-300 word `P` from the HIGH-P witness ([highp-witness-506.md](highp-witness-506.md), seed `50642` continuation). For `seed in {50642,50643,50644,50645}` define
`S_seed = base_seed[:2000] + P^inf[0,1100) + base_seed[2000:]`, where `base_seed` is 4000 letters from `Random(seed)` (the same construction shape as HIGH-P, with the same `P` and different base). `S_50642` is exactly the canonical HIGH-P witness.

Verifier [A]-[B] confirms for every member:
- `S_seed in C_506(1000)`, low threshold `J=0`, `R1` fails; high threshold `H_RR+` member, `J=1`, one run class of period `300` (so HP-RD(1) holds).
- all `n_q > 0`; some pair has `|delta_q| >= 30 = ceil(sqrt(m))`; the route-D condition holds for a best pair; the cost is below the budget `c_B h^4/L` (`c_B=1/52500`, budget `12886097.14`).

| member | best route-D pair `q` | `delta_q` | `V_q` | `B_D(q)` | budget `c_B*h^4/L` |
|---|---:|---:|---:|---:|---:|
| `seed50642` (canonical HIGH-P) | `CC` | `-43800` | `0.000180037` | `244896` | `12886097.14` |
| `seed50643` | `CC` | `-41400` | `0.000263541` | `278073` | `12886097.14` |
| `seed50644` | `CC` | `-33300` | `0.000115807` | `407961` | `12886097.14` |
| `seed50645` | `CC` | `-45900` | `0.000275554` | `228960` | `12886097.14` |

(The exact per-member best pair/cost values for seeds 50643-50645 are computed by the verifier and are part of the checked evidence; the canonical row is pinned to the existing HIGH-P note.)

Thus these four explicit instances lie in `HP-RD(1000,5100,300)` and are route-D certified with explicit cost. This is a concrete finite certified subclass, not a closure of the HIGH-P class.

## 5. Sharp obstruction (complement)

The complement inside HIGH-P is the balanced case `delta_q = 0` for all pairs. By the identity `delta_q = p*f_q - n_q*h`, this is exactly `f_q = (h/p)n_q` for all `q` (Lemma BHP-1 in [balanced-highp-period-506.md](balanced-highp-period-506.md)). Route D is inapplicable whenever `delta_q=0` (and route A is inapplicable when `n_q>0`).

This obstruction is real but its HIGH-P-parameter status remains open: [balanced-highp-period-506.md](balanced-highp-period-506.md) proves pair-count realizability (Eulerian) for the HIGH-P target and gives a small primitive non-pure-periodic balanced analog (`S=ACAACAAACAAC`, `p=3,h=12`) that is a `J=1` `H_RR+` member at `L=7/8`; however no balanced HIGH-P-parameter `C_506(1000)` instance is constructed and no impossibility obstruction is proved. Therefore the balanced high-period complement is a sharp open obstruction/residue, not a closed class.

## 6. What this does not show

- No M2 closure and no "no larger obstruction" claim.
- No proof that every HIGH-P instance is in `HP-RD` (balanced instances would be outside it).
- No balanced HIGH-P-parameter construction and no impossibility proof for the balanced case.
- No change to `H_RM`, `R_struct`, `R_meter`, `c_RM`, or the list-completeness map.
- No XREP-RM branch is added; no Lean proof.
- The finite family is evidence of non-emptiness of the subclass, not a density/probability claim.

## 7. Verifier

[verify_506_highp_routed_subclass.py](verify_506_highp_routed_subclass.py) (standard library, `python3 -I`, run from `docs/research/`) checks:

- **[A]** Structural HIGH-P conditions for the four explicit family members (canonical witness equality, `C_506`, low-threshold `J=0`/R1 fail, high-threshold `J=1` period-300 `H_RR+` member, parameter identities).
- **[B]** Route-D certification for every member: all `n_q>0`, some `|delta_q|>=ceil(sqrt(m))`, a route-D applicable best pair exists, `B_D` below budget, margin `4p/11<p/2`; canonical member pinned to `CC`, `delta=-43800`, `B_D=244896`.
- **[C]** Universal bound `V_q <= 1` (and `d_{q,s} in [-1,1]` samples), and implication `|delta_q|>=ceil(sqrt(m)) => m*V_q<=delta_q^2`.
- **[D]** Balanced-complement algebraic identity; canonical witness non-balanced; small balanced analog (`ACAACAAACAAC`, `L=7/8`) is balanced and `J=1` `H_RR+` member but not a HIGH-P-parameter instance.
- **[E]** Local link targets resolve.

Run: `python3 -I docs/research/verify_506_highp_routed_subclass.py`. Mutation: `python3 -I docs/research/verify_506_highp_routed_subclass.py --mutate`.

## Ledger

**Question.** HANDOVER priority 4 (HIGH-P follow-up, #506 M2, epsilon=1/20): give one concrete HIGH-P certified subclass with explicit parameters/cost, or a sharp obstruction. No M2 closure.

**Result.** Defined `HP-RD(L,h,p)`: J=1 high-period `C_506(L)` instances (`p_R(L)<p<=floor((L-1)/2)`, `p<=h/4`) admitting a pair `q` with `delta_q!=0` and `m*V_q<=delta_q^2`. Lemma PM(6) certifies every member by route D with explicit margin `4p/11<p/2` and explicit Bernstein cost `B_D(q)`. Universal sufficient condition: `V_q<=1`, hence `|delta_q|>=ceil(sqrt(m))` suffices. An explicit four-member family (canonical HIGH-P witness and three deterministic base variants, `L=1000,h=5100,p=300,m=900`) is fully certified; the canonical member has `q=CC`, `delta=-43800`, `B_D=244896 <= 12886097.14 = c_B*h^4/L`. The balanced complement (`delta_q==0` all q) remains the sharp obstruction/residue: real at small parameters but no HIGH-P-parameter balanced `C_506` instance constructed and no impossibility proved.

**Epistemic class.** [proved]: HP-RD certification is Lemma PM(6) specialization; V_q<=1 bound; algebraic balanced identity. [numerical]: explicit family parameters/counts/costs and small-analog rr_analysis membership. [judgement]: subclass framing, non-density interpretation. No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of [bal-meter-506.md](bal-meter-506.md), [bal-highp-506.md](bal-highp-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [highp-witness-506.md](highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md).

**Evidence.** [verify_506_highp_routed_subclass.py](verify_506_highp_routed_subclass.py) (`OK`, `--mutate` fails every block); [verify_506_bal_highp.py](verify_506_bal_highp.py) (canonical witness); [verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py) (balanced analog).

**Failed approaches.** No attempt to close the balanced HIGH-P-parameter residue; it is recorded as the sharp obstruction.

**Recommended next packet.** Either construct a balanced HIGH-P-parameter `C_506(1000)` instance (realizing the obstruction inside HIGH-P) or prove an obstruction for all-balanced `J=1` high-period instances at `p=300,h=5100`; both remain below M2 closure.

**Branch and commit.** `research/506-s51-bl-balanced-highp-followup2-20261231`, based on `origin/optimal-noisy`.
