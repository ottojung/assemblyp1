# Balanced-pair non-pure witness for the J=1 pair meter (algebraic obstruction) (#506, M2)

**Status.** Exact small algebraic obstruction/witness note. No closure claim for
milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular
singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`,
branching permitted, n iid uniform-start oriented reads of common length L, the
estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. Only the M2 residual question stated below is
in scope.

## 0. Question

[bal-meter-506.md](bal-meter-506.md) proves Lemma PM (contiguous-pair meter) and
Proposition BAL-OB: for `J=1`, `p=2` over `{a,b}`, pair-balance
(`delta_q = 0` for every pair `q`) forces `S = (ab)^{h/2}`. The HIGH-P packet
[bal-highp-506.md](bal-highp-506.md) leaves open the balanced high-period case:
for `p=300` over four letters, can all `delta_q` vanish on a non-pure `J=1`
truth, defeating route D?

This note gives one small exact checked step: a simple-cycle generalization of
BAL-OB and an explicit non-pure balanced-pair witness showing the simple-cycle
hypothesis is necessary. It is an algebraic obstruction witness; it does not
construct a member of `C_506(L)` and does not close any residual class.

## 1. Sources

- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, Proposition BAL-OB;
  audit PASS with repair R-BALM-1).
- [bal-pair-witness-506.md](bal-pair-witness-506.md) (run-rich rare-pair
  budget obstruction; different obstruction).
- [bal-highp-506.md](bal-highp-506.md) / [bal-two-meters-506.md](bal-two-meters-506.md)
  / [bal-highp-packet-20261226.md](bal-highp-packet-20261226.md) (HIGH-P
  route-D certification and open balanced case).
- [highp-witness-506.md](highp-witness-506.md) (HIGH-P witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Algebraic setting

Let `S` be a circular word of length `h` and let `P` be a primitive circular
word of period `p` with `p | h`. For a contiguous pair `q`,
`f_q := c_S(q)` and `n_q := c_P(q)` are cyclic pair counts, and
`delta_q := p f_q - n_q h` (Lemma PM(3), `J=1` form with `C=h-pw` and
`F_q` the non-cycle pair count; equivalently the winding-free combination
`p f_q - n_q h = p F_q - n_q C`). [proved, imported]

`P` is a **simple cycle** if every letter appears exactly once in `P`
(equivalently the pair multigraph of `P` is a single directed cycle with
in/out degree 1 at every vertex).

## 3. Lemma (simple-cycle pair-balance forces purity)

**Lemma SC-PB.** [proved]

Assume `J=1` notation as above. Then:

1. `sum_q delta_q = 0`.
2. `delta_q = 0` for all pairs `q` iff `f_q = (h/p) n_q` for all `q`.
3. If `delta_q = 0` for all `q`, then `f_q = 0` for every pair `q` not in the
   support of `P`.
4. If, in addition, `P` is a simple cycle and `S` uses only letters of `P`,
   then `S = P^{h/p}` up to rotation (hence `S` is purely `P`-periodic).

*Proof.* (1) `sum_q f_q = h`, `sum_q n_q = p`, so
`sum_q delta_q = p h - p h = 0`. (2) is the definition. (3) follows because
`n_q = 0` implies `f_q = 0`. (4) Under (2),(3), the directed pair-multigraph of
`S` has exactly edge `q` with multiplicity `(h/p) n_q`. Since `P` is a simple
cycle, `n_q in {0,1}` and the support is one directed cycle through every
letter of `P` exactly once. A circular Eulerian tour of `(h/p)` copies of that
single cycle is uniquely determined up to rotation: at every vertex there is
only one outgoing edge, so the tour must follow `P` repeatedly. Therefore
`S` is a rotation of `P^{h/p}`. ∎

*Remark.* Proposition BAL-OB is the `p=2`, `P=ab` instance of (4). [proved,
imported]

## 4. Obstruction witness: simple-cycle hypothesis is necessary

**Witness NPB (non-pure balanced pair).** [numerical/finite]

Let `P = ABAC` (`p=4`, primitive, non-simple: `A` appears twice, so
`out_A = in_A = 2`) and let
`S = ABABACAC` (`h=8 = 2p`).

Then:

- `f_S = f_{P^2} = {AB:2, BA:2, AC:2, CA:2}` (same pair multiset as `P^2`).
- `n_P = {AB:1, BA:1, AC:1, CA:1}`.
- `delta_q = p f_q - n_q h = 4*f_q - 8*n_q = 0` for all `q`.
- `S` is primitive and not a rotation of `P^2`:
  `P^2 = ABACABAC` has trace `AB,BA,AC,CA,AB,BA,AC,CA`, while
  `S   = ABABACAC` has trace `AB,BA,AB,BA,AC,CA,AC,CA`.
- The difference is an Eulerian splice at vertex `A` (degree 2): the pure tour
  follows `BA -> AC` and `CA -> AB`; the spliced tour follows `BA -> AB` and
  `CA -> AC`.

Consequently Lemma SC-PB(4) fails without the simple-cycle hypothesis: a
non-pure `J=1` algebraic genome can have all pair balances `delta_q = 0`.
For such a genome, Lemma PM route D gives no signal for any contiguous pair,
and route A gives no signal because no pair is absent from `P`. [proved from
the witness and Lemma PM]

## 5. Consequence for HIGH-P / balanced high-period case

The HIGH-P run word `P` has length 300 over `{A,C,G,T}`; every letter appears
many times and every vertex of its pair graph has in/out degree >= 2
[finite check on the actual HIGH-P witness]. Therefore Lemma SC-PB(4) does not
apply to HIGH-P.

This means the balanced-case obstruction recorded in
[bal-highp-506.md](bal-highp-506.md) / [bal-highp-packet-20261226.md](bal-highp-packet-20261226.md)
is real as an algebraic mechanism: pair-balance is not ruled out by the
simple-cycle argument when `p` is large and `P` is not a simple cycle. This
note does **not** construct a balanced non-pure member of `C_506(1000)` with
the HIGH-P period structure, and does **not** prove such a member exists.

## 6. What this does not claim

- No construction of a balanced non-pure truth in `C_506(L)` (the witness is
  algebraic, not a certified `C_506`/`H_RR+` member).
- No closure of BAL, TWO, SHADOW, SAMECTX, (R5), (R6+), `h==L`, or high-period
  instances.
- No new XREP-RM branch, no change to `c_RM`, no family-size count.
- No claim that a balanced high-period `C_506` witness exists or does not exist.
- No Lean proof. No milestone-2 completion claim.

## 7. Verifier

[verify_506_bal_pair_balance_obstruction.py](verify_506_bal_pair_balance_obstruction.py)
(standard library, `python3 -I`, runs from `docs/research/`) checks blocks
[A]-[E]:

- **[A]** witness `P=ABAC`, `S=ABABACAC`: primitivity, non-simple-cycle,
  non-rotation, pair-count equality, `delta_q==0`, traces.
- **[B]** simple-cycle finite instances: `p=2` exhaustive no-`AA/CC` implies
  alternation; `p=3,4` pure-cycle exhaustions/instances.
- **[C]** splicing mechanism at degree-2 vertex `A`.
- **[D]** HIGH-P `P` is primitive, non-simple-cycle, all letters/vertices have
  degree >= 2 (mechanism connection only).
- **[E]** local link targets resolve.

Run: `python3 -I docs/research/verify_506_bal_pair_balance_obstruction.py`.
Mutation: `python3 -I docs/research/verify_506_bal_pair_balance_obstruction.py --mutate`.

Not checked: imported Lemma PM/Proposition BAL-OB proofs; any `C_506`
membership for the algebraic witness; existence/non-existence of a balanced
non-pure HIGH-P truth.

## Ledger

**Question.** HANDOVER priority 4 (BAL/HIGH-P meters): produce one small exact
checked step (meter statement, explicit constant/witness, or obstruction)
building on merged BAL/TWO/HIGH-P notes.

**Result.** Lemma SC-PB gives the simple-cycle generalization of BAL-OB:
for `J=1`, `delta_q==0` for all pairs iff `f_q=(h/p)n_q`; if `P` is a simple
cycle this forces `S=P^{h/p}`. Witness NPB gives an explicit non-pure balanced
counterexample when `P` is not a simple cycle (`P=ABAC`, `S=ABABACAC`,
same pair multiset as `P^2`, all `delta_q==0`, different Eulerian splice at a
degree-2 vertex). The actual HIGH-P run word is non-simple-cycle (all four
letters with in/out degree >= 2), so the balanced high-period route-D
obstruction is not ruled out by BAL-OB's simple-cycle argument. No balanced
non-pure `C_506` HIGH-P witness is constructed.

**Epistemic class.** [proved]: Lemma SC-PB and the witness consequence. [numerical/finite]:
explicit witness traces/counts, simple-cycle exhaustions, HIGH-P degree check.
[judgement]: mechanism relevance to HIGH-P balanced-case obstruction. No closure
claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
imported audited Lemma PM / BAL-OB from [bal-meter-506.md](bal-meter-506.md).

**Evidence.** [verify_506_bal_pair_balance_obstruction.py](verify_506_bal_pair_balance_obstruction.py)
(`OK: 82 checks passed (5 blocks: A B C D E)`, `--mutate` catches all 5 blocks);
`python3 scripts/check-research-docs.py` passes.

**Failed approaches.** No closure attempt. The note records an obstruction
mechanism only; it does not search for a balanced non-pure `C_506` HIGH-P
instance.

**Recommended next packet.** Either (a) construct or rule out a balanced
non-pure `J=1` truth in `C_506(L)` with a high-period run word (all
`delta_q==0`), or (b) give a budget-feasible combined-pair / longer-`r` meter
for the balanced case under explicit hypotheses.

**Branch and commit.** `research/506-s51-m2balmeter-20261226`, based on
`origin/optimal-noisy`.
