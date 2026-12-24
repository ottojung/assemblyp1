# Independent check: `lean-506-lr-markov-506` / `LikelihoodRatioMarkov.lean` (Lemma 2(a) soundness, #506)

**Date:** 2026-12-24
**Reviewer:** independent check (this session; did not author the target)
**Audit target:** branch `origin/research/506-s51-leanmarkov-20261224` at
`644b3b90bd42d1d12521fac0804c4aae84c21e99` ("Add finite likelihood-ratio Markov lemma for #506").
**Base / reference:** `origin/optimal-noisy` (current `100b4e43`), merged into the review branch
(`git merge-tree` against `origin/optimal-noisy` clean; merge commit `9a81925a` on the review branch).
The target branch grows from `1b7720a2`, which is an ancestor of `origin/optimal-noisy`.
**Scope lock (read):** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2: exactly `epsilon = 1/20`, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator
gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`).
This review changes no goal and makes no completion claim.

## Verdict

**Overall: FAIL** — Items 1 and 4 PASS (statement faithful to Lemma 2(a) soundness step;
module registered; `check-research-docs.py` passes). Items 2 and 3 are not independently
confirmed in this session: root build and live `#print axioms` were not completed because the
shared machine already had an active Lean build running (`lake build --wfail` in another
assemblyp1 worktree, observed) and the packet/AGENTS rule requires at most one Lean build at a
time; subsequent single-file `lake env lean` attempts on the cached Mathlib imports did not
finish within a bounded wait on the contended machine. No `sorry`/`admit`/`axiom` appears in
the target source, and the author note reports `lake build AssemblyP1.LikelihoodRatioMarkov`
succeeded with axioms only `propext`, `Classical.choice`, `Quot.sound`; that report is not
independently re-verified here.

## 1. Statement match against Lemma 2(a) ("truth not beaten (Markov)")

Cited source: [length-ordered-tournament-506.md](length-ordered-tournament-506.md),
Lemma 2, part (a) and its proof:

> (a) *Markov, no class needed.* For every word `g'` and every `Q > 0`,
> `Pr_S[ prod_r q_{g'}(Y_r) >= Q prod_r q_S(Y_r) ] <= 1/Q`. If `|Lambda^ - Lambda| <= 1`,
> then `Pr_S[Lambda^(g', S) >= eta] <= e^{1 - eta}`.
>
> *Proof.* (a) `E_S[q_{g'}(Y)/q_S(Y)] = sum_y q_{g'}(y) = 1`, so the product has mean 1 by
> independence; Markov. The second form: `Lambda^ >= eta` forces `Lambda >= eta - 1`.

Target Lean (`AssemblyP1.LikelihoodRatioMarkov`):

```lean
theorem lr_markov {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hq1 : ∑ ω, q ω ≤ 1) (Q : ℝ) (hQ : 0 < Q) :
    ∑ ω ∈ Finset.univ.filter (fun ω => Q * p ω ≤ q ω), p ω ≤ 1 / Q

theorem lr_markov_pi {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (_hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1) (n : ℕ) (Q : ℝ) (hQ : 0 < Q) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Ω =>
        Q * (∏ i : Fin n, p (y i)) ≤ ∏ i : Fin n, q (y i)),
      ∏ i : Fin n, p (y i) ≤ 1 / Q
```

| Lemma 2(a) element | Lean | Verdict |
| --- | --- | --- |
| True law `p = q_S`, rival `q = q_{g'}` | `p q : Ω → ℝ` | PASS (generic; faithful abstraction) |
| Finite outcome space / reads | `[Fintype Ω]`; product `Fin n → Ω` | PASS (finite-sum form; matches note's finite/probability mass) |
| Nonnegativity | `hp : ∀ ω, 0 ≤ p ω`, `hq : ∀ ω, 0 ≤ q ω` | PASS |
| Rival total mass `≤ 1` (proof uses `= 1`) | `hq1 : ∑ ω, q ω ≤ 1` in `lr_markov`; `hq1 : ∑ ω, q ω = 1` in `lr_markov_pi` | PASS (`≤ 1` is a mild, sound generalization for the one-read bound; product bridge needs exact `= 1`) |
| True total mass | not required by `lr_markov`; `_hp1 : ∑ ω, p ω = 1` in `lr_markov_pi` (unused) | PASS / minor note: `_hp1` is unused, so `lr_markov_pi` is slightly less general than its proof allows; not unsound and consistent with "laws" summing to 1 |
| `Q > 0` | `hQ : 0 < Q` | PASS |
| Event `prod q_{g'} >= Q * prod q_S` | `Q * p ω ≤ q ω` / `Q * ∏ p(y i) ≤ ∏ q(y i)` (cross-multiplied) | PASS (equivalent when `p>0`; harmless when `p=0` since such outcomes contribute zero p-mass; avoids division by zero) |
| Bound `<= 1/Q` on `p`-mass / probability | `∑ ... , p ω ≤ 1 / Q` | PASS (same inequality) |
| Product / iid lift | `sum_prod_pi_eq_pow` via `Fintype.prod_sum`; `lr_markov_pi` applies `lr_markov` to product weights | PASS (faithful finite Fubini/independence identity) |
| Second form `|Lambda^ - Lambda| <= 1 => Pr_S[Lambda^(g',S) >= eta] <= e^{1-eta}` | not formalized | PASS (explicitly out of scope in note; only the Markov soundness step claimed) |

**Conclusion (item 1): PASS.** `lr_markov` faithfully captures the one-outcome finite Markov
cross-multiplication step of Lemma 2(a); `lr_markov_pi` faithfully captures the n-iid-read
product lift. The hypotheses, event direction, and bound match the cited lemma. The
cross-multiplied event is the right formalization choice. The only minor looseness is the
unused `_hp1` hypothesis in `lr_markov_pi` (not a correctness problem).

## 2. Root build

**FAIL (not completed in this session).** I attempted `lake build AssemblyP1` (and then
`lake build AssemblyP1.LikelihoodRatioMarkov` / single-file `lake env lean` compilation) in
this worktree after `lake exe cache get` completed successfully (Mathlib cache decompressed;
`Mathlib/Data/Real/Basic.olean` present). The root build did not finish within the bounded
wait, and the specific-module builds also did not produce an olean within bounded waits. During
the attempt I observed another active Lean build on the shared machine:
`lake build --wfail` in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/` (PID 292014,
long-running). Per the packet rule "Run at most one Lean build at a time" and the shared-machine
constraint, I did not start another contending build after confirming contention. I left no
background lean/lake processes from this session.

## 3. Axioms / sorry check

**FAIL (live `#print axioms` not independently re-verified).** Static source check:

- `AssemblyP1/LikelihoodRatioMarkov.lean` contains no `sorry`, no `admit`, and no `axiom`
  declaration (python scan).
- The file ends with `#print axioms lr_markov` and `#print axioms lr_markov_pi` (and the root
  `AssemblyP1.lean` also prints both axioms).
- The proof uses only finite-sum algebra (`Finset.mul_sum`, `Finset.sum_le_sum`,
  `Finset.sum_nonneg`, `Finset.sum_add_sum_compl`, `Fintype.prod_sum`) and `classical`; this
  is consistent with the author-reported axiom set `propext`, `Classical.choice`, `Quot.sound`
  and with no `sorryAx` / no new axiom.

However, I did not execute a live `#print axioms` in this session (blocked by the same build
contention as item 2), so the required "report exactly what appears" cannot be satisfied by
execution here.

## 4. Registration and research-docs check

**PASS.**

- `AssemblyP1.lean` imports `AssemblyP1.LikelihoodRatioMarkov` and contains
  `#print axioms AssemblyP1.LikelihoodRatioMarkov.lr_markov` and
  `#print axioms AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi`.
- `python3 scripts/check-research-docs.py` passed (`research documentation integrity checks passed`).

## Scope / non-claims

- No goal, noise rate, or milestone-2 claim changed.
- No `B`/`h`/`X5(5)`/`N*` claim added.
- The Lean result is only the finite Markov soundness step (Lemma 2(a) cross-multiplication /
  product lift), not completeness, not the tournament algorithm, not the noisy read model, and
  not a connection to project read-law types (`tupleLikelihood` / `IsPmf`).

## Evidence

- Target source inspected: `AssemblyP1/LikelihoodRatioMarkov.lean`, `AssemblyP1.lean` diff,
  `docs/research/lean-506-lr-markov-506.md`.
- Cited lemma inspected: [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
  Lemma 2(a) and proof; [length-ordered-tournament-506-review.md](length-ordered-tournament-506-review.md)
  (audit PASS with repairs, confirms Lemma 2(a)).
- Static checks: no `sorry`/`admit`/`axiom` in source; import + `#print axioms` present in
  `AssemblyP1.lean`; `git merge-tree` against `origin/optimal-noisy` clean.
- Build/axiom execution: not independently completed (shared-machine contention; no own
  background build left running). Author note claims clean compile and standard axioms only.

## Recommended next packet

Re-run `lake build AssemblyP1` / `#print axioms` for the two theorems on an uncontended machine
or after the existing shared build completes, and record the exact axiom lines; then this review
can be upgraded to Overall PASS if the axioms are only `propext`, `Classical.choice`, `Quot.sound`.
Separately (as the author note suggests), connect `lr_markov_pi` to the project read-law types
(`tupleLikelihood` / `IsPmf` / noisy read law) so Lemma 2(a) is stated over the tournament read
model.
