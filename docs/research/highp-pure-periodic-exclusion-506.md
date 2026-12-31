# HIGH-P pure-periodic exclusion and balanced-meter residual boundary (#506, exactly `epsilon = 1/20`)

Status: small exact research note; not audited; not Lean-checked. 2026-12-31, written on `research/506-s51-bl-balanced-highp-followup4-20261231` based on `origin/optimal-noisy`. Builds on `bl-balanced-highp-meter-506.md` (merged handover context) (HIGH-P meter/certificate candidate), `highp-route-d-certified-subclass-506.md` (merged handover context) (`HP-Dcert(L)` and pure-periodic delta obstruction), [balanced-highp-period-506.md](balanced-highp-period-506.md) (pair-count realizability / BHP-P analog), [bal-highp-506.md](bal-highp-506.md) (BAL pair meter on HIGH-P), [highp-witness-506.md](highp-witness-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md), [bal-meter-506.md](bal-meter-506.md), and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no `XREP-RM` branch is added, and milestone 2 is not claimed. Labels: [proved] for algebra/definitions, [numerical] for finite checks. Links are relative to `docs/research/`.

## 0. Setup (imported)

`S` is a primitive circular word of length `h > L >= 2` over `{A,C,G,T}`. For a contiguous pair `q`, `f_q(S)` is its cyclic count in `S`; for a run class of primitive period `p`, `n_q(P)` is the cyclic pair count in the period word `P`. For `J=1`, `delta_q(S) := p f_q(S) - n_q(P) h` and `delta_b(S) := p f_b(S) - n_b(P) h` (Lemma PM, [bal-meter-506.md](bal-meter-506.md)). HIGH-P regime: one high-threshold run class, primitive period `p`, `p_R(L) < p <= floor((L-1)/2)` [periodic-run-counts-506.md](periodic-run-counts-506.md).

## 1. Pure-periodic exclusion (sharp obstruction)

**Proposition 1 (pure-periodic HIGH-P is excluded by primitivity).** [proved]
Let `P` be a word of primitive period `p>=1` and let `k := h/p` be an integer with `k >= 2`. Then the purely periodic circular word `S_pure := P^k` is a proper power and therefore not primitive.

Consequently no purely periodic HIGH-P-regime truth belongs to `C_506(L)`: a HIGH-P-regime truth has `p <= floor((L-1)/2) < L < h`, and a pure periodic representation `S=P^{h/p}` would require integer `k=h/p >= 2` (since `p < h` and `p | h`), contradicting primitivity of `S` required by `C_506(L)`.

*Proof.* `S_pure = P^k` with `k>=2` is by definition a proper repetition. The HIGH-P inequalities give `p < h`; if also `p | h` then `k=h/p` is an integer >=2. QED.

*Concrete HIGH-P check.* [numerical] For the HIGH-P witness parameters (`L=1000`, `h=5100`, `p=300`, `k=17`) the word `P^{17}` is non-primitive, while the actual witness `S` is primitive and not a pure repetition of `P` (it is `base[:2000] + P^inf[0,1100) + base[2000:]`).

## 2. Pair/letter delta identity

**Lemma 2 (pair deltas sum to letter deltas).** [proved] For any circular word `S` of length `h` and period word `P` of length `p`,
`delta_b(S) = \sum_{c in {A,C,G,T}} delta_{b c}(S) = \sum_{a in {A,C,G,T}} delta_{a b}(S)`
for every letter `b`, where `delta_q`/`delta_b` use the same `(S,P,p,h)`.

*Proof.* For a circular word, `f_b(S) = \sum_c f_{b c}(S) = \sum_a f_{a b}(S)` and likewise `n_b(P) = \sum_c n_{b c}(P) = \sum_a n_{a b}(P)`. Multiplying the pair identities by `p` and subtracting `h` times the period-word identities gives the claim. QED.

**Corollary 2a.** [proved] If `delta_q(S)=0` for all contiguous pairs `q`, then `delta_b(S)=0` for all letters `b`.

## 3. Residual boundary (HIGH-P balanced-meter case)

**Proposition 3 (HIGH-P route-D / balanced boundary).** [proved partition + imported facts]
Fix a HIGH-P-regime truth `S in C_506(L)` with run class `(P,p)`. Exactly one of the following holds.

(i) **Nonzero-delta (meter-candidate) case.** Some contiguous pair `q` has `delta_q(S) != 0` (equivalently, the genome is not pair-proportional to `P` on that pair). Then Lemma PM route D is applicable to that pair subject to `m V_q(S,L) <= delta_q(S)^2` and `p <= h/4`; this is the `HP-Dcert(L)` condition of `highp-route-d-certified-subclass-506.md` (merged handover context). The explicit HIGH-P witness is in this case: `q=CC` has `delta_CC=-43800 != 0`, `m V_CC <= delta_CC^2` (`m=900`), and `B_D(CC)=244896 <= 12,886,097.14` [numerical, imported from the route-D certified subclass / bal-highp notes].

(ii) **All-pair-delta-zero (balanced-meter failure) case.** `delta_q(S)=0` for all pairs, hence also `delta_b(S)=0` for all letters by Corollary 2a. Therefore every pair/letter route-D meter fails by the zero-signal condition, and route A is non-informative when a symbol is absent (imported: `highp-route-d-certified-subclass-506.md` (merged handover context), Proposition 3 / Lemma PM). By Proposition 1 this case cannot be realized by a pure periodic `S=P^{h/p}` in `C_506(L)`.

*Residual after exclusion.* The remaining all-zero case is exactly: a non-pure-periodic primitive HIGH-P-regime truth in `C_506(L)` whose cyclic pair counts are proportional to the run word (`f_q = (h/p) n_q` for all `q`). This case is not constructed here and not ruled out here. A small non-pure-periodic primitive pair-balanced analog exists (`S=ACAACAAACAAC`, `P=AAC`, `h=12`, `p=3`, all `delta_q=0`, not a rotation of `P^4`) [numerical, imported: [balanced-highp-period-506.md](balanced-highp-period-506.md) Witness BHP-P]; it is not claimed to be a HIGH-P-regime `C_506(1000)` instance.

## 4. What this does not show

- No construction of a non-pure-periodic all-delta-zero HIGH-P-regime truth in `C_506(L)`.
- No impossibility proof for such a non-pure-periodic balanced HIGH-P truth.
- No general theorem that every HIGH-P truth lies in `HP-Dcert(L)`.
- No structural/list-completeness closure, no XREP-RM branch, no `c_RM`/family-size change, no Lean proof, no M2 closure claim.

## 5. Verifier

[verify_506_highp_pure_periodic_exclusion.py](verify_506_highp_pure_periodic_exclusion.py) (standard library, `python3 -I`) checks:
- **[A]** Pure-periodic exclusion: `P^k` non-primitive for `k>=2`, HIGH-P parameters force `k>=2`, actual HIGH-P witness is primitive.
- **[B]** Delta identity: letter delta equals outgoing/incoming pair-delta sums; all-pair-zero implies all-letter-zero (HIGH-P, `S_pure`, BHP-P).
- **[C]** Boundary partition: HIGH-P witness has nonzero delta (certified case); `S_pure` all-zero but non-primitive; BHP-P all-zero, primitive, non-pure-periodic (residual shape).
- **[D]** Local link targets resolve.

Run: `python3 -I docs/research/verify_506_highp_pure_periodic_exclusion.py`.
Mutation: `python3 -I docs/research/verify_506_highp_pure_periodic_exclusion.py --mutate`.

## Ledger

**Question.** HANDOVER priority 4 (HIGH-P follow-up, #506 M2, exact `epsilon=1/20`): give one small exact HIGH-P certified subclass with explicit parameters/cost, or a sharp obstruction.

**Result.** Sharp obstruction + boundary: a purely periodic HIGH-P-regime truth `S=P^{h/p}` would be a proper power (`h/p>=2`) and hence non-primitive, so it is excluded from `C_506(L)` (Proposition 1). Combined with the pair/letter delta-sum identity (Lemma 2/Corollary 2a) and the imported route-D obstruction on zero deltas, this sharpens the balanced HIGH-P residual to: either some nonzero delta exists (the `HP-Dcert(L)` route-D meter candidate; HIGH-P witness certified by `CC`, `B_D(CC)=244896`) or all pair/letter deltas are zero but the word is non-pure-periodic. A small non-pure-periodic primitive balanced analog exists, while no such HIGH-P-regime `C_506(L)` instance is constructed or ruled out. No M2 closure claim.

**Epistemic class.** [proved]: Proposition 1, Lemma 2, Corollary 2a, Proposition 3 partition/exclusion. [numerical]: HIGH-P and BHP-P finite checks.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited/checked results cited above.

**Evidence.** [verify_506_highp_pure_periodic_exclusion.py](verify_506_highp_pure_periodic_exclusion.py) (`--mutate` fails every block); `verify_506_highp_route_d_certified_subclass.py`, [verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py), [verify_506_bal_highp.py](verify_506_bal_highp.py).

**Failed approaches.** None (finite algebraic exclusion/boundary note).

**Recommended next packet.** Construct or rule out a non-pure-periodic primitive all-`delta_q==0` HIGH-P-regime truth in `C_506(L)` (pair-proportional to a high-period run word but not a pure power), or supply a certifiable non-pair statistic for that residual. Below M2 closure.

**Branch and commit.** `research/506-s51-bl-balanced-highp-followup4-20261231`, based on `origin/optimal-noisy`.

Overall for merge into optimal-noisy: **unaudited research**.
