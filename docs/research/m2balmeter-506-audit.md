# Independent audit: BAL pair-balance obstruction witness `origin/research/506-s51-m2balmeter-20261226` at `4fd9fca9` (#506, M2, audit)

**Date:** 2026-12-27
**Audit target:** commit `4fd9fca957140a24a2abdb17ff994e9ef280fbbc`
(`docs/research/bal-pair-balance-obstruction-506.md`,
`docs/research/verify_506_bal_pair_balance_obstruction.py`) on
`origin/research/506-s51-m2balmeter-20261226`, audited in worktree
`m2balmeteraudit` on branch `research/506-s51-m2balmeteraudit-20261226`,
based on `origin/optimal-noisy` at `b92adf71a05d44e99214eaeb7aac6766773c82c8`.
Audited against the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and the imported,
audited notes it cites:
[bal-meter-506.md](bal-meter-506.md) (Lemma PM, Proposition BAL-OB; audit PASS with
repair R-BALM-1),
[bal-pair-witness-506.md](bal-pair-witness-506.md),
[bal-highp-506.md](bal-highp-506.md),
[bal-two-meters-506.md](bal-two-meters-506.md),
[bal-highp-packet-20261226.md](bal-highp-packet-20261226.md),
[highp-witness-506.md](highp-witness-506.md).

## 0. Verdict

**PASS (no repairs needed).** The note states a small exact algebraic
obstruction/witness for the balanced J=1 pair-meter case: Lemma SC-PB
generalizes BAL-OB to simple-cycle run words, and Witness NPB gives an explicit
non-pure balanced-pair counterexample when the simple-cycle hypothesis fails
(`P=ABAC`, `S=ABABACAC`, same pair multiset as `P^2`, all `delta_q==0`,
different Eulerian splice at a degree-2 vertex). The note makes no new theorem
for `C_506`, no closure claim, no XREP-RM branch, no change to `c_RM`, no
family-size count, and no milestone-2 completion claim. Scope lock is intact.
The target commit is merge-clean against `origin/optimal-noisy` (two-file
addition only; no conflicts). The verifier passes and `--mutate` catches every
block (by the verifier's documented exit-1 convention). Non-blocking
observations are in section 4.

## 1. Checks

### [A] Files and merge-cleanliness
- Target diff vs `origin/optimal-noisy` is exactly two added files:
  `docs/research/bal-pair-balance-obstruction-506.md`,
  `docs/research/verify_506_bal_pair_balance_obstruction.py`. (check)
- Merge base is `e5f46f94dc61a55ba4efa6d46eea2319b839c657` (on
  `origin/optimal-noisy`, ancestor of tip `b92adf71`); `git merge-tree` shows
  only the two file additions, no conflicts. Merge-clean. (check)
- Target is based on `origin/optimal-noisy` (ancestor commit), not on `main`.
  (check)

### [B] Verifier (run in clean detached worktree of target commit)
- `python3 -I docs/research/verify_506_bal_pair_balance_obstruction.py`
  -> `OK: 82 checks passed (5 blocks: A B C D E)`, exit 0. (check)
- `python3 -I docs/research/verify_506_bal_pair_balance_obstruction.py --mutate`
  -> `MUTATION: 5/5 blocks caught`, exit 1 (verifier contract: exit 1 means all
  expected blocks caught; exit 2 would mean a missed mutation). (check)

### [C] Documentation integrity
- `python3 -I scripts/check-research-docs.py` in clean target worktree
  -> `research documentation integrity checks passed`. (check)

### [D] Scope and claim check
- Scope lock terms present and match the controlling plan: exactly
  `epsilon = 1/20` symmetric substitution, primitive circular singleton
  own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`,
  branching permitted, `n` iid uniform-start oriented reads of common length
  `L`, estimator receives neither `h` nor `B`, target
  `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
  worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
  (check)
- No other noise rate, no fixed-L extension, no known-length-only algorithm,
  no heterogeneous read lengths, no exact leading constants, no unrelated
  auxiliary research. (check)
- No closure claim: section 6 explicitly disclaims construction of a balanced
  non-pure truth in `C_506(L)`, closure of BAL/TWO/SHADOW/SAMECTX/(R5)/(R6+)/
  `h==L`/high-period instances, new XREP-RM branch, change to `c_RM`,
  family-size count, existence/non-existence of a balanced non-pure HIGH-P
  truth, Lean proof, and milestone-2 completion. (check)
- No `sorry`/`admit`/`axiom` introduced (documentation + Python verifier only).
  (check)

## 2. Statement checks

### 2.1 Lemma SC-PB (section 3)
- (1) `sum_q delta_q = p*h - p*h = 0` follows from `sum_q f_q = h`,
  `sum_q n_q = p`. (check)
- (2) `delta_q == 0 iff f_q = (h/p) n_q` is the definition. (check)
- (3) `n_q == 0 => f_q == 0` is immediate from (2). (check)
- (4) Simple-cycle forcing: for a simple cycle `P`, `n_q in {0,1}` and support
  is one directed cycle through every letter of `P` once; under (2),(3) the
  directed pair multigraph of `S` is `(h/p)` copies of that cycle, and a
  circular Euler tour of a constant-outdegree-1 directed cycle is uniquely the
  repeated `P` tour up to rotation. Hence `S = P^{h/p}` up to rotation.
  (check)
- The hypothesis "S uses only letters of P" is sufficient and harmless; it is
  also implied by (2),(3) and circularity (a letter used by `S` but absent from
  `P` would force a zero-count pair contradiction). Non-blocking. (check)
- The note's summary of Proposition BAL-OB as the `p=2, P=ab` instance of (4)
  matches [bal-meter-506.md](bal-meter-506.md) Proposition BAL-OB (balanced
  pair composition over `{a,b}` forces alternation/pure `(ab)^{h/2}`). (check)

### 2.2 Witness NPB (section 4)
- `P=ABAC` (`p=4`): primitive, non-simple-cycle (`A` appears twice,
  `out_A=in_A=2`). (check)
- `S=ABABACAC` (`h=8=2p`): primitive, not a rotation of `P^2=ABACABAC`.
  (check)
- Pair counts: `f_S = f_{P^2} = {AB:2,BA:2,AC:2,CA:2}`,
  `n_P = {AB:1,BA:1,AC:1,CA:1}`, so `delta_q = 4*f_q - 8*n_q = 0` for all
  four pairs. (check)
- Traces: `P^2` gives `AB,BA,AC,CA,AB,BA,AC,CA`; `S` gives
  `AB,BA,AB,BA,AC,CA,AC,CA` — a degree-2 Eulerian splice at vertex `A`
  (`BA->AC, CA->AB` in pure tour vs `BA->AB, CA->AC` in spliced tour). (check)
- Consequence is correctly scoped: route D gives no signal because all
  `delta_q==0`; route A gives no signal because no pair is absent from `P`.
  This is an algebraic obstruction witness, not a `C_506`/`H_RR+` member.
  (check)

### 2.3 HIGH-P mechanism connection (section 5)
- The note claims only a mechanism connection: the actual HIGH-P run word `P`
  (length 300, `{A,C,G,T}`) is non-simple-cycle with all letters/vertices of
  in/out degree >= 2, so Lemma SC-PB(4) does not apply. The verifier confirms
  this on the actual HIGH-P witness via `verify_506_highp_witness.make_highp()`.
  (check)
- The note does not construct a balanced non-pure HIGH-P `C_506` witness and
  does not claim existence/non-existence. (check)

### 2.4 Epistemic labeling
- [proved]: Lemma SC-PB and the witness consequence. (check)
- [numerical/finite]: explicit witness traces/counts, simple-cycle
  exhaustions/instances, HIGH-P degree check. (check)
- [judgement]: mechanism relevance to HIGH-P balanced-case obstruction.
  (check)
- "Not checked" section is present and accurate (imported PM/BAL-OB proofs;
  no `C_506` membership for witness; no balanced non-pure HIGH-P
  existence/non-existence). (check)

## 3. Verifier audit

- Standard library only; runs with `python3 -I` from `docs/research/`.
- Imports only local audited verifiers `verify_506_highp_witness` and
  `verify_506_periodic_run_counts` for the actual HIGH-P witness construction
  and primitivity helper. No network, no external deps. (check)
- Block [A]: checks witness sizes, primitivity, non-simple-cycle, non-rotation,
  pair-count equality, `delta_q==0`, and exact traces. (check)
- Block [B]: finite simple-cycle sanity checks (`p=2` pure and exhaustive
  no-`AA/CC` => alternation for `k=1..5`; `p=3` pure and exhaustive
  only-cycle-pairs => pure for `k=1..3`; `p=4` pure for `k=1..3`). These are
  supporting finite instances, not a substitute for the note's proof.
  (check)
- Block [C]: confirms degree-2 splice mechanism and zero route-D signal on the
  splice. (check)
- Block [D]: confirms actual HIGH-P `P` structural properties (length 300,
  primitive, over ACGT, all used, min letter count > 1, not simple cycle,
  in/out degree equality and >=2). No spurious HIGH-P balance claim. (check)
- Block [E]: resolves local markdown links in the note. (check)
- Mutation contract: `--mutate` injects one false assertion per block and exits
  1 only when all 5 expected blocks are caught; exits 2 on miss. All 5 caught.
  (check)

## 4. Non-blocking observations

1. **`p | h` algebraic setting is narrower than general J=1.** Section 2 assumes
   `p | h` and Lemma SC-PB(4) concludes `S = P^{h/p}`. This is the right
   algebraic setting for the witness and for the HIGH-P-like `p|h` case, and the
   note does not claim `C_506` membership or a general J=1 classification.
   A future note extending to `p ∤ h` would need to state the `h = C + p*w`
   decomposition explicitly; not required here.
2. **"J=1 notation as above" is informal.** SC-PB uses only word/count
   notation (`f_q, n_q, delta_q, p, h`), not the full J=1 de Bruijn graph
   structure. The meaning is clear and the proof is self-contained.
3. **Redundant `S uses only letters of P` hypothesis.** Implied by (2),(3) and
   circularity; harmless to keep as an explicit sufficient condition.
4. **Target branch is behind `origin/optimal-noisy` tip.** Merge base is
   `e5f46f94` (ancestor of current tip `b92adf71`); merge is clean because the
   packet adds only two new files.
5. **`--mutate` exits 1 on success.** This is the verifier's documented
   contract (exit 2 on miss), but differs from the common "exit 0 means pass"
   convention; audit commands should treat "5/5 blocks caught, exit 1" as pass.

## 5. Scope-lock confirmation

The packet is strictly inside the #506 M2 scope lock: it studies the balanced
`J=1` pair-meter obstruction at exactly `epsilon=1/20` for primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, and gives only an algebraic witness/mechanism note. It does not
change the target, rates, model, or completion status.

**Audit result:** PASS (no repairs needed).
