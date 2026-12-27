# Balanced-pair-composition witness for the HIGH-P obstruction (#506, M2)

**Status.** Small exact checked step (explicit witness). No closure claim for
milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 HIGH-P balanced-obstruction question below is in scope.

## 0. Question

[bal-highp-506.md](bal-highp-506.md) §3 names the residual obstruction for
the BAL pair meter on high-period instances: route D requires `delta_q != 0`
for some contiguous pair `q`, while a balanced case has `delta_q == 0` for all
`q`. The note states that a purely periodic genome `S = P^(h/p)` would be
balanced, but also notes the open case is non-pure-periodic.

This note records one small exact checked step: the pure-repetition case is
non-primitive (hence outside `C_506`) when `h/p >= 2`, and a primitive
non-pure-periodic balanced pair-composition witness exists at small
parameters. This clarifies the obstruction; it does not construct or rule out
a balanced HIGH-P-parameter `C_506(L)` truth.

## 1. Sources

- [bal-highp-506.md](bal-highp-506.md) and
  [bal-highp-506-review.md](bal-highp-506-review.md) (HIGH-P route-D
  certification; balanced obstruction §3).
- [bal-meter-506.md](bal-meter-506.md) and
  [bal-meter-506-review.md](bal-meter-506-review.md) (Lemma PM, route D,
  Proposition BAL-OB).
- [xreprm-remaining-506.md](xreprm-remaining-506.md) (XREP-RM residual).
- [highp-witness-506.md](highp-witness-506.md) (HIGH-P witness parameters).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Balanced condition and pure repetition

**Lemma BHP-1 (balanced condition; proved by algebra).** Let `S` be a
primitive circular word of length `h` and let `P` be a primitive period-`p`
run word (`p >= 1`, `p | h` allowed algebraically). For every contiguous pair
`q` over `{A,C,G,T}`, let `f_q := c_S(q)` and `n_q := c_P(q)` be the cyclic
pair counts. Define `delta_q := p f_q - n_q h`. Then

`delta_q == 0  for all q  iff  f_q == (h/p) * n_q  for all q`.

*Proof.* Rearrangement of `delta_q = p f_q - n_q h`. The sum identity is
consistent: `sum_q f_q = h` and `sum_q (h/p)*n_q = (h/p)*p = h`. ∎

**Lemma BHP-2 (pure repetition is non-primitive; proved).** If `P` is a
nonempty word and `k >= 2`, then `S := P^k` is not primitive as a circular
word. In particular, for the HIGH-P parameters `|P|=300`, `h=5100`, `k=17`,
the pure repetition `P^17` is non-primitive and therefore not in `C_506`.

*Proof.* `S = P^k` has period `|P| < |S|` (since `k>=2`), so its minimal
period divides `|P|` and is strictly less than `|S|`. The project
primitivity test is `(S+S).find(S,1) == len(S)`, which fails for `P^k`,
`k>=2`. The HIGH-P values are checked by the verifier. ∎

**Consequence (judgement, scope-limited).** The "purely periodic genome
`S=P^(h/p)`" balanced example is algebraically balanced but lies outside the
`C_506` primitive-truth class whenever `h/p >= 2`. Therefore the balanced
obstruction in [bal-highp-506.md](bal-highp-506.md) §3, when restricted to
`C_506` truths, is not witnessed by pure repetition.

## 3. Explicit primitive balanced pair-composition witness

**Witness BHP-W (finite).** Let `P = AAC` (`p=3`, primitive) and
`S = AAACAC` (`h=6`, primitive). Then

- `n_AA=n_AC=n_CA=1`, `n_q=0` otherwise;
- `f_AA=f_AC=f_CA=2`, `f_q=0` otherwise;
- `f_q == (h/p) * n_q == 2 * n_q` for all 16 contiguous pairs `q`;
- `delta_q == p*f_q - n_q*h == 0` for all 16 pairs;
- `S` is not a cyclic rotation of `P^(h/p) = AACAAC`.

Thus `S` is a primitive non-pure-periodic circular word whose pair-count
vector is exactly proportional to the pair-count vector of the period-`p`
word `P`. The route-D pair meter is blind on every pair for this `(S,P)`
pair-composition, even though `S` is not a pure repetition of `P`.

*Check.* Verified by
[verify_506_balanced_highp_witness.py](verify_506_balanced_highp_witness.py)
block [A].

## 4. HIGH-P consequence

For the HIGH-P witness (`L=1000`, `h=5100`, `p=300`, `P` as in
[highp-witness-506.md](highp-witness-506.md)), the balanced condition would be
`f_q == 17 * n_q` for every pair `q` (Lemma BHP-1 with `h/p=17`). The actual
HIGH-P witness has `delta_q != 0` for all 16 pairs (block [C]; already
established in [bal-highp-506.md](bal-highp-506.md) §1), so it is not
balanced.

The small witness BHP-W shows that "primitive + non-pure-periodic + all
`delta_q==0`" is not vacuous as a pair-count phenomenon. It does **not**
show that a balanced primitive truth exists in `C_506(1000)` with the
HIGH-P parameters `(p=300,h=5100)` and a run class of period 300. Constructing
or ruling out such a HIGH-P-parameter balanced `C_506` instance remains open.

## 5. What this does not show

- No balanced HIGH-P-parameter `C_506(L)` instance is constructed.
- No impossibility proof for balanced HIGH-P-parameter `C_506(L)` instances.
- No change to `H_RM`, `R_struct`, `R_meter`, `c_RM`, or the
  [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) status.
- No XREP-RM branch is added.
- No claim that route D fails for HIGH-P in general (the existing HIGH-P
  witness is certified by route D).
- No Lean proof. No milestone-2 completion claim.

## 6. Verifier

[verify_506_balanced_highp_witness.py](verify_506_balanced_highp_witness.py)
(standard library, `python3 -I`). It checks: [A] the small primitive
balanced-pair-composition witness and its delta/f-count identities; [B]
pure-repetition non-primitivity including the HIGH-P parameters; [C] HIGH-P
non-balance and the `f_q == 17*n_q` reformulation; [D] local link targets.
`--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: is the balanced-high-period obstruction (`delta_q == 0` for all
  pairs) vacuous in `C_506`, and what is one explicit checked witness?
- Result: pure repetition `P^(h/p)` is balanced algebraically but non-primitive
  when `h/p >= 2` (Lemma BHP-2), so it is not a `C_506` witness. A small
  primitive non-pure-periodic balanced pair-composition witness exists
  (`S=AAACAC`, `P=AAC`, `h=6`, `p=3`, all `delta_q==0`, not a rotation of
  `P^2`) (Witness BHP-W). The HIGH-P witness is not balanced (`f_q != 17*n_q`
  for all 16 pairs). No balanced HIGH-P-parameter `C_506(1000)` instance is
  constructed or ruled out.
- Epistemic class: proved algebraic lemmas; finite witness checks; no M2
  closure claim.
- Assumptions: scope lock of #506 M2; imported HIGH-P witness construction.
- Evidence: this note, `python3 -I docs/research/verify_506_balanced_highp_witness.py`
  (`OK`), `--mutate` fails.
- Failed approaches: pure periodic repetition as a `C_506` balanced witness
  (non-primitive).
- Recommended next packet: construct or rule out a primitive `C_506(1000)`
  truth with a period-300 run class and all pair deltas zero (or prove a
  structural obstruction), below M2 closure.
