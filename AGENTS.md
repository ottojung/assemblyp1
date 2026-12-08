# Development rules

This repository is a mathematical research project with a Lean verification boundary. Its purpose is to state the genome-assembly open problem documented in `docs/open-problem.md` faithfully, explore it aggressively, and, if a plausible proof or counterexample is found, formally verify the final result.

## Current research state (December 2026)

The mathematical milestone is the unified fixed-truth recovery theorem
(Theorem 3.1) and its complete-support bridging equivalence (Lemma 2.8).
The current priority is publication readiness: keep the public answer in
README, docs/open-problem.md, the manuscript, both decks, and
AssemblyP1/MainResults.lean synchronized. Headlines.lean is the extended
index; maintain original formal endpoints and proof links.
MainResults.lean leads with the four finite-sample average ML optimality
statements (clean/noisy, deterministic/randomized). The introduction
presents this motivation in accessible prose, without formal proofs.
The clean and general Bayes proofs belong in Bayesian reconstruction,
and the noisy proof follows the definition of the noisy read model.
This is the primary statistical motivation, not a novelty claim. The
independent 2016 question remains the central research contribution.
The primary computational research goal (owner refocus, 2026-12-08 UTC)
is statistically optimal reconstruction of primitive singleton-spectrum-fibre
genomes without supplied genome length or length ceiling, including branching
support and known informative substitution noise, with total input size nL.
Each experiment still has n reads of the SAME length L>=2; mixed read lengths
are not a goal. Unlike the previous fixed-parameter milestone, L is now a
complexity parameter. Target O_epsilon(nL) word-RAM time uniformly in L and n,
with the confidence-input encoding accounted for. Seek uniform constant-factor
minimax sample competitiveness (factor depending only on the fixed channel),
and exact statistical optimality where achievable. Polynomial-in-L time and
L-dependent statistical competitiveness are useful intermediate results, not
substitutes for the full target. Separate impossibility results from failures
of particular constructions. If a rigorous lower bound rules out linear time
under the same statistical guarantee and computational model, target the
fastest achievable superlinear algorithm, seeking matching upper and lower
time bounds. A conditional obstruction must name its assumptions and does
not establish unconditional impossibility. Do not relax statistical
optimality merely to obtain linear runtime. Preserve the fixed-L milestone at
docs/research/fixed-L-computational-milestone-506.md, commit 5e58795.
It remains an important result, not a reason to retain exponential-in-L costs.
See docs/research/joint-input-linear-goal-506.md for the new benchmark.
Issue #506 is the controlling frontier; #483/#505 known-length results are
secondary benchmarks. Compare against computationally unrestricted
length-blind minimax reconstruction (even allowing the comparator an
evaluation-only ceiling), not exact ML optimization or a known-length
oracle. Keep analytical research claims separate from kernel-checked
statements; do not promote incomplete findings into the manuscript.
The approved abstract remains unchanged. Historical notes and experiments
are under archive/ and may be superseded; current operational documents
and intent records remain under docs/. Do not turn open research directions
into requirements for this milestone. Follow the owner's scope and the
five-agent pool constraints in the intent records when research is open
and actionable.

## Lean

Lean is **not** the default medium for proof discovery. The intended cadence is:

1. formalize the source-faithful initial statement;
2. do the middle research phase primarily through mathematical notes, computation, examples, counterexamples, reductions, and proof sketches;
3. return to substantial Lean formalization once there is a plausible, coherent proof or counterexample in notes that is worth verifying.

Small Lean experiments are still welcome when they are the cheapest way to test a delicate claim. Keep them bounded; do not turn a successful micro-check into an eager bottom-up formalization program merely because intermediate definitions or lemmas look stable.

- Use the Lean toolchain pinned by `lean-toolchain` and the Mathlib revision pinned in `lakefile.lean`.
- Run `lake build` before committing Lean changes.
- Keep `autoImplicit` disabled.
- Formalize only what is needed to state the published problem faithfully, what a mature final argument actually needs, or what a deliberately tiny evaluator needs. Do not build intermediate Lean infrastructure merely because it may be useful later.
- Do not change definitions merely to make a desired theorem provable.
- Headlines.lean is a reader-facing collection of explicitly typed theorems,
  not a registry of inferred aliases or concrete certificates. Put the
  universal quantifiers, assumptions, comparison and conclusion directly in
  each signature, including inside a negated conjecture. Use the fixed public
  DNA genome/read types, not Fin 4 or alphabet typeclass parameters. Named
  vocabulary for mathematical objects (bridging, likelihood, read laws,
  rotation, molecule circuits) is appropriate; hiding the whole statement in
  a proposition is not. The general-alphabet results and witnesses remain in
  supporting modules. Link the paper's principal claims to these headlines,
  retaining general-alphabet links where the paper states a more general result.
- A theorem statement that merely certifies an example may be correct but is
  insufficient as the final proof of a general scientific claim. Derive the
  universal refutation in Lean. Never manufacture an end-to-end wrapper by
  assuming the desired conclusion or silently changing the model.
- Do not introduce `axiom`, `sorry`, or `admit` into the library to claim progress on the open problem. A conjecture should be represented as a `Prop` until it is actually proved.
- Computational searches for counterexamples are welcome, but a finite search is evidence unless its completeness is itself proved.

## Source fidelity

The distinction between the biological/sequencing model and the theorem proved about that model is part of correctness.

- Cite the paper or section that justifies every nontrivial modeling choice.
- Keep unresolved interpretation questions explicit in `docs/formalization-plan.md` or an issue.
- In particular, do not silently assume whether “the maximum-likelihood sequence is the true sequence” means merely that the truth is a maximizer or that it is unique up to cyclic shift. Resolve that from the cited model.
- A formally proved statement only counts as settling the published open problem after the repository documents why the formal assumptions and conclusion match the published statement.

## Research orchestration

Substantial research work should follow `docs/research-orchestration.md`. Operational worker guides live under `docs/skills/`, with `docs/skills/research-orchestrator.md` as the entry point for broad tasks.

- Decompose broad questions into narrow research packets with explicit assumptions, non-goals, evidence requirements, and handoff criteria.
- Parallel workers may explore different proof directions, source interpretations, or counterexample searches, but write-capable workers must use separate branches/worktrees.
- Keep source facts, modeling decisions, conjectures, computational evidence, mathematical proofs, and kernel-checked results distinct. Agreement among agents does not promote a claim to a stronger epistemic class.
- Reconcile partial results proposition-by-proposition before integrating them. Check quantifiers, hypotheses, model version, candidate genome class, genome equivalence, likelihood definition, and tie semantics rather than trusting prose summaries.
- Preserve useful failed approaches and counterexamples in durable issues/PRs when they rule out tempting directions.
- The orchestrator owns final reconciliation and PR review. A worker's own summary is not independent verification of its result.
- Between the initial statement and a mature final argument, exploration is the default research mode. Use `docs/skills/exploration.md` to maintain and evolve materially different approaches; portfolio priority allocates effort and is never evidence of truth.
- Maintain a **dedicated steady-state pool of 5 live AssemblyP1 agents** whenever AssemblyP1 research is open and actionable. This count is AssemblyP1-only: agents working on other projects do not consume it. Every orchestration pass must count live AssemblyP1 agents and immediately replenish distinct useful fronts when the count is below 5; harvesting completed work must not leave the project idle. Five is the normal AssemblyP1 concurrency target, not a host-wide target and not a soft aspiration. If five theorem-proving fronts are not obvious, use complementary proof exploration, falsification/census, source/model audit, formal verification, and reconciliation/integration packets. Runtime host load is not an orchestration input. Maintain the five-agent project topology independently of RAM, CPU, build cost, or similar capacity estimates; workers and their tools are responsible for runtime behavior. If a true dependency or execution failure prevents useful work, record that concrete blocker rather than converting load estimates into scheduling policy.
- Prefer durable GitHub state—issues, branches, PRs, commits, and repository docs—over conversation-only state so another invocation can recover the research graph.
- Integration targets `main` directly. Do not create or use `release/*` branches. After the orchestrator has independently reviewed and verified a PR at the level required by its claims, it may merge that PR into `main` itself.

## Presentation development: live preview first

The owner expects interactive presentation development through the live
Slidev preview on Marceline, not repeated GitHub Pages deployments.
For presentation changes, use the existing checkout
`/workspace/assemblyp1-live` on `marceline-dev` (branch `live-preview`).
The authenticated biologists' preview is
https://vau.place/dev/assembly/; the shared gateway directory is
https://vau.place/dev/. Edit the source in that checkout so the owner can
see changes automatically while discussing them. Do not work in a separate
checkout and expect those changes to appear in the live browser.

Before editing, check the checkout's status and preserve existing changes.
If a preview is unavailable, diagnose or restore the existing service and
tunnel; do not silently substitute CI deployment or set up a new external
account/service. The shared gateway currently serves the biologists' deck;
see [the presentation README](slides/README.md#owner-facing-live-development)
for operation and the procedure for another deck. Coordinate concurrent
presentation work so only one writer owns the live checkout at a time;
research workers may continue using their isolated worktrees.

During owner-facing iteration, apply feedback directly to the live source.
Verify the rendering and mathematical examples locally. Do not require a
commit, PR, merge, or production CI deployment for every visual adjustment.
Once the owner is satisfied with a batch, run the relevant checks, commit,
review and integrate through the ordinary main-branch workflow. GitHub Pages
remains the canonical production presentation, built by CI.

## Git is good

If you have access to `git`:

- commit frequently;
- keep commits conceptual and reviewable;
- write useful commit messages;
- preserve experiments that teach something, but do not merge generated junk or giant search outputs into the main library.

## Intent Records

Intent Records under `docs/intent-records/*.md` describe current desired properties of assemblyp1. They are not a history of superseded requirements; Git history carries that history.

Keep user intent separate from design conclusions derived by agents. An agent must not promote its own inference into user intent.

### Format

Every independently referenceable current intent has a stable opaque ID of the form `$id-<16 random decimal digits>`. Each record begins with its ID, a concise `title:`, `date: YYYY/MM/DD`, `source:`, and `kind:`. Useful kinds include `requirement`, `preference`, `constraint`, `accepted-tradeoff`, and `rejected-concern`.

Records must contain enough context to understand the intent without reconstructing a conversation. If current records conflict, identify the conflicting IDs and surface the conflict instead of silently choosing one.

### Provenance

Repository workers MUST NOT create or modify `source: @ottojung` Intent Records based only on task prompts copied into issues, repository artifacts, or other indirect text. New or changed `source: @ottojung` records require a trusted direct user interaction where authorship is known independently of repository text. Existing Intent Records may be treated as authoritative user intent.
