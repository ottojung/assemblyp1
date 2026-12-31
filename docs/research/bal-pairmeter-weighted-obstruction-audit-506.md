# Independent audit: BAL weighted pair-form obstruction packet (#506 M2)

**Status.** Independent audit note. No M2 closure claim.

**Scope lock (audited).** Exactly `epsilon = 1/20` symmetric substitution,
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads
of common length `L`, estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only M2 BAL pair-meter budget question is in scope.

**Audited packet.** `docs/research/bal-pairmeter-weighted-obstruction-506.md`
and `docs/research/verify_506_bal_pairmeter_weighted_obstruction.py`
(merged as `76cbd95c2`, merge `70cc93d828`; audit base
`origin/optimal-noisy` tip `12413fd63f`, which contains that merge).

## Verdict

- Scope lock statement: **PASS** (matches #506 M2 scope lock; no other noise
  rates, no general lower bound, no closure claim).
- "Research packet without audit" acceptable: **PASS** (packet is explicitly
  labeled research/checked-step with no closure claim; audit was still
  required before promotion).
- Math/finite claims: **FAIL** (core weighted-inheritance proof is invalid for
  real/rational weights; stated ratio bound is numerically inconsistent with
  the formula/name; one equality is false; verifier does not check the main
  claim).
- Overall: **FAIL** (do not promote the weighted-inheritance proposition as
  proved).

## Findings

### F1 (FAIL, proof gap / false bound). 0/1 subset minimum does not control real weights.

The note claims (Proposition WEIGHTED-OBSTRUCTION proof): "the minimum of
`V2(w) / delta_w^2` over all nonzero weight vectors `w` (with real rational
entries) is at least the minimum over the 0/1 subset {0,1}^16 ... because any
real weight vector can be scaled and rounded to a 0/1 subset without
increasing the ratio..." and "convex combinations of the 0/1 subset
quantities". This is not a valid argument. For a quadratic/linear Rayleigh
quotient `w^T B w / (d^T w)^2`, the continuous minimum need not be bounded by
the {0,1} vertex minimum.

Concrete counterexample (computed from the same channel constants, max over the
16 reference pairs `r in Sigma^2`): `w = (w_AA,w_CC,w_AC,w_CA) = (1,1,-1,-1)`
over the four active pairs gives `delta_w = 26*(1+1-(-1)-(-1)) = 104`,
`V2(w) = max_r E[(G_AA+G_CC-G_AC-G_CA)^2 | r] = 1.2314205018742188`
(attained at `r=AA`), and
`Ratio_m(w) = 54*ln(8192)*L/(m*c_B) * V2(w)/delta_w^2 = 2914.278...`,
which is far below the note's claimed lower bound `9828.57`. The 0/1 best among
these four pairs is `10536.52` (`AA+CC` or `AC+CA`). Therefore the stated bound
`Bcert_m(w) >= 9828.57 * c_B*h^4/L` is false as a universal weighted bound.

This counterexample does **not** refute budget infeasibility (2914 > 1), but it
does refute the note's proof and its stated numerical lower bound.

### F2 (FAIL, numeric inconsistency). m/L ratio label mismatch.

Using the note's own formula
`Ratio(w) = 54 * V2(w) * ln(8192) * L / (m * c_B * delta_w^2)` with
`V2_min=1.0403400438619326`, `|delta|=52`, `m=998`, gives
`Ratio_m = 9848.270...` (and `Bcert_m = 117,241,314,011` reads). The value
`9828.57` is the L-denominator ratio `54*V2*ln(8192)/(c_B*delta^2) = 9828.574`
(`Bcert_L = 117,006,831,383`). The note names `Bcert_m`/uses `m` in the formula
but reports the L-denominator number `9828.57`. The imported source note
`bl-balanced-bal-pairmeter-candidate-506.md` reports both numbers correctly.

### F3 (FAIL, false equality). `1.0403400438619326/52^2 = 1/2599.000...` is false.

`1.0403400438619326/2704 = 0.00038474114048...` while
`1/2599 = 0.00038476337053...` (difference ~2.22e-8; `2599*1.0403400438619326
= 2703.84377`, not `2704`). The note states this as an equality.

### F4 (FAIL, epistemic label). "Exact rational arithmetic" is overstated.

The computation uses `ln(8192)=13*ln(2)` as a floating-point value
(`math.log` in the verifier). This is not exact rational arithmetic.

### F5 (FAIL, verifier coverage). Verifier does not test the main claim.

`verify_506_bal_pairmeter_weighted_obstruction.py` checks constants (A), the
m-constant/ratio arithmetic against a hardcoded 0/1 baseline (B), a circular
V2/delta^2 self-consistency (C), the delta formula for a few selected 4-weight
vectors (D), and link/phrase presence (L). It never computes `V2(w)` for any
weighted combination, never checks a non-0/1 weight, and never tests the
claimed universal lower bound. Block C's "recomputed" value is algebraically
derived from the same inputs it compares against, so it cannot catch a wrong
baseline. The verifier therefore passes despite F1-F3.

## Scope-lock check

The packet stays within #506 M2 scope (epsilon 1/20, BAL pair-meter budget
question, no other noise rates, no closure claim). The failure is in the
mathematical claim/evidence, not scope drift.

## Recommended repair

1. Replace Proposition WEIGHTED-OBSTRUCTION with a correctly scoped statement.
   Either: (a) prove a true continuous lower bound for `min_{w:delta_w!=0}
   max_r w^T B(r) w / (d^T w)^2` (Rayleigh-quotient/SDP style) and report the
   resulting ratio; or (b) restrict the claim to 0/1 subsets (already covered by
   `bl-balanced-bal-pairmeter-candidate-506.md`) and do not claim real-weight
   inheritance.
2. Fix the m/L ratio naming (`9848.27` for `Bcert_m` formula, or rename to
   `Bcert_L`).
3. Remove the false `= 1/2599.000...` equality and the "exact rational
   arithmetic" label where ln is used.
4. Strengthen the verifier to compute `V2(w)` for explicit non-0/1 weight
   vectors (including the counterexample) and to check the repaired bound.
5. Keep the no-closure / no-budget-feasibility-claim discipline explicit.

## Ledger

- Question: independent audit of the merged BAL weighted pair-form obstruction
  packet for #506 M2 (epsilon=1/20).
- Result: FAIL. Scope lock is respected and "research packet without audit" is
  acceptable as a packet label, but the weighted-inheritance proof is invalid
  for real/rational weights and the stated universal ratio lower bound is
  false (counterexample `w=(1,1,-1,-1)`, ratio 2914.28 < 9828.57). Numeric
  m/L naming and a false equality are also present; verifier does not cover the
  main claim.
- Epistemic class: audit finding (finite numerical counterexample + logical
  proof-gap identification). No M2 closure claim.
- Assumptions: scope lock of #506 M2; channel constants from the audited BAL
  notes; arithmetic checked in float as in the source verifier.
- Evidence: this note;
  `python3 -I docs/research/verify_506_bal_pairmeter_weighted_obstruction.py`
  (passes but insufficient); audit verifier
  `python3 -I docs/research/verify_506_bal_pairmeter_weighted_obstruction_audit.py`.
- Failed approaches: accepting the 0/1-to-real "convex combination" argument.
- Recommended next packet: repair the packet by proving a true continuous
  Rayleigh-quotient lower bound for weighted pair forms (or restrict to 0/1),
  then re-audit.
- Branch and commit: see git log on this audit branch (based on
  `origin/optimal-noisy` / local tip containing 70cc93d828).
