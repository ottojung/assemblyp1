# Controlling research plan: verified input-linear assembly at 0% and 5% noise

Owner directive, December 8, 2026. Supersedes the earlier broad computational
research agenda. Protect against scope creep.

## Four milestones (in order)

- [x] Formalize the existing clean input-linear statistically optimal
  reconstruction algorithm in Lean, including statistical upper and lower
  bounds and worst-case runtime. Merged in [PR #531](https://github.com/ottojung/assemblyp1/pull/531).
  See the [verification record](clean-operational-minimax-506.md#lean-endpoints).
- [ ] Discover and independently audit an input-linear statistically optimal
  reconstruction algorithm for exactly 5% symmetric substitution noise.
- [ ] Formalize the 5% algorithm and its runtime and statistical guarantees
  in Lean.
- [ ] Integrate both verified results into Section 8 of the paper, including
  formal endpoints, epistemic ledger, proof links and relevant documentation.

## 5% research handoff

The [optimal-noisy branch](https://github.com/ottojung/assemblyp1/tree/optimal-noisy)
holds ongoing work for milestones 2–4. The
[December 17 milestone 2 gap map](https://github.com/ottojung/assemblyp1/blob/5e35fb1df689ecba5f7e469ca0ca1b4ea716b88c/docs/research/m2-gap-map-506.md)
records the audited scope and remaining proof obligations at that revision.

- The input-linear composition is still conditional. Its uncovered cases
  include the dense-intermediate and middle bands, the near-full band,
  and the full-read decoder and soundness requirements (O1–O5).
- The order-15 Euler branch's connectivity lemma (O6) is closed. The
  shared soundness certificate (O7) is open, and even a proof of it would
  leave branch completeness to establish. The uniform minimax upper bound
  labelled O8 is open and is outside the composition's critical path.
- The December 16 audits narrowed specific claims without closing a
  branch. See the
  [near-full audit](https://github.com/ottojung/assemblyp1/blob/31014e761f2df625e8cc9510550918a97b73facd/docs/research/x10-o3-crot-506-review.md),
  the [full-read information audit](https://github.com/ottojung/assemblyp1/blob/31014e761f2df625e8cc9510550918a97b73facd/docs/research/x10-o4-info-506-review.md),
  and the [full-read soundness audit](https://github.com/ottojung/assemblyp1/blob/31014e761f2df625e8cc9510550918a97b73facd/docs/research/x10-o5-gate-506-review.md).
  The [q15 Lean guard audit](https://github.com/ottojung/assemblyp1/blob/e3ba3aae95b26b09673ab31ea3e60b17fa8e17b1/docs/research/lean-506-guard-q15-review-506.md)
  adds kernel-checked evidence for parts of the guard.
- The latest [near-full reduction audit](https://github.com/ottojung/assemblyp1/blob/1dcd34264435f1694234b5c83f5b24221d3acd18/docs/research/x10-o3-step-506-review.md)
  confirms counterexamples to both proposed reduction steps for C2-ROT.
  C2-ROT and O3 remain open. The [local-limit audit](https://github.com/ottojung/assemblyp1/blob/1dcd34264435f1694234b5c83f5b24221d3acd18/docs/research/lemmaw-llt-506-review.md)
  verifies a conditional criterion with repairs. The required estimate
  (6.1), Lemma W, and O7 remain open, and E27 keeps its existing label.

- The [O5 residual-class audit](https://github.com/ottojung/assemblyp1/blob/67bd1cb73b8bf1dbdd1f11dfaaa8332e8ab4f453/docs/research/x10-o5-res2-506-review.md)
  independently confirms four finite cases outside the two available
  certificates. Their true vote margins and the universal full-read
  soundness obligation O5 remain open.
- [PR #631](https://github.com/ottojung/assemblyp1/pull/631) added the
  audited upper-bound evidence to the gap map. The audit accepted scoped
  results with repairs. The full-read decoder obligation O4 and milestone 2
  both remain open.

The December 17 audits add scoped evidence for the near-full band (O3),
the full-read decoder and soundness obligations (O4 and O5), and the
shared soundness certificate (O7). The pinned map includes the later
independent audits for O3, O5, and O7. The latest
[O3 audit](https://github.com/ottojung/assemblyp1/blob/5e35fb1df689ecba5f7e469ca0ca1b4ea716b88c/docs/research/x10-o3-rotcls3-506-review.md)
accepted its scoped results with repairs and left O3 open. O4, O5, and O7
also remain open.
The [q17 Lean audit](https://github.com/ottojung/assemblyp1/blob/c6578c1d07f29e19d9f56a3b166b23941e87d76e/docs/research/lean-506-guard-q17-review-506.md)
extends the checked parts of the guard. The whole-guard runtime obligation
E43 remains open.

The earlier reviewed evidence below remains pinned to `5bb7580`.

- The [shared verifier and selector audit](https://github.com/ottojung/assemblyp1/blob/5bb75804e85072613e94e1f315d3dc76a2ca14b7/docs/research/shared-verify-composition-audit-506.md)
  verifies the input-linear composition on the union of covered classes.
  The [long-read coverage ledger](https://github.com/ottojung/assemblyp1/blob/5bb75804e85072613e94e1f315d3dc76a2ca14b7/docs/research/long-read-branches-shared-verify-506.md#53-exact-conditional-completion-and-remaining-opens)
  specifies the remaining coverage and certification obligations for
  `L >= 400`. The [tier-B extension](https://github.com/ottojung/assemblyp1/blob/5bb75804e85072613e94e1f315d3dc76a2ca14b7/docs/research/r2-tier-b-shared-retune-506.md)
  expands the covered middle band from `L = 410` onward.
- The [two-lag verifier](np1-two-lag-certificate-506.md) gives a
  promise-certified branch for the one-defect full-read home class using
  the audited folding decoder and strong length guard. The other full-read
  decoder cases and the full 5% milestone remain open.
- The [minimax lower bound](https://github.com/ottojung/assemblyp1/blob/5bb75804e85072613e94e1f315d3dc76a2ca14b7/docs/research/noisy5-lower-bound-assembly-lean-506.md)
  is kernel-checked uniformly in `B`, `L`, and the target error.
  The [full-read concentration lemma](https://github.com/ottojung/assemblyp1/blob/5bb75804e85072613e94e1f315d3dc76a2ca14b7/docs/research/noisy5-bl-upper-bound-lean-506.md)
  is kernel-checked conditional on its per-query tail hypothesis.

## Unchanged benchmark

Primitive circular DNA genomes of unknown length G>=L>=2, singleton
own-length spectrum fibre, branching permitted. Observe n oriented iid
uniform-start reads of common variable length L. The estimator receives
neither G nor B. The two channels are epsilon=0 and epsilon=1/20 only.

For each B>=L and 0<delta<=1/8, N* is the unrestricted minimax sample
requirement over this class with length at most B, allowing a randomized
competitor that knows B. Seek a single length-blind algorithm at each rate
with N_A <= C_epsilon N* uniformly in B,L,delta, for all sufficiently large
sample sizes. Exact leading constants are not required.

Worst-case word-RAM time O(nL) for n>=1 (O(nL+L) including empty inputs),
including preprocessing, bounded-word arithmetic and explicit output.
Account for confidence encoding. Runtime must hold on undersampled inputs
as well. Formalize actual algorithmic complexity, not only an abstract
statistical selector. If a rigorous lower bound excludes linear time at
the same statistical target, preserve the owner's prior fallback:
seek the fastest achievable superlinear algorithm, and state the precise
obstruction. Failed constructions are not impossibility proofs.

## Scope lock

No other noise rates or rate intervals, fixed-L extensions, known-length-only
algorithms, heterogeneous read lengths, practical engineering, performance
benchmarks, exact leading constants or unrelated auxiliary research.
Supporting lemmas, computations and tests are allowed only to close a named
milestone obligation. Agent allocation follows these milestones, not a quota
of new research problems. Preserve all existing results and evidence levels.
Do not introduce sorry, admit or axioms or promote unverified claims.

The fixed-L milestone at commit 5e58795 and PR #507 remain preserved.
PR #507 contains the clean all-length analytical algorithm; PR #518 is
relevant only insofar as it advances the 5% target. Issues #483/#505 are
deferred independent computational fronts. Issue #517 is a separate
owner-directed statistical question; this plan does not amend it.
Issue #506 tracks the four milestones. Historical policy is in Git history.
