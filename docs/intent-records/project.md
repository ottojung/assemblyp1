$id-2083587146518535
title: Formalize the published assembly open problem in Lean
date: 2026/09/17
source: @ottojung
kind: requirement

The purpose of this repository is to formalize the published open problem about whether the relevant bridging conditions guarantee that the maximum-likelihood assembly is the true genome, and to provide a foundation for trying to settle it.

---

$id-6292990609556170
title: Use Lean for the initial statement and final verification
date: 2026/09/17
source: @ottojung
kind: requirement

The repository should contain a Lean project, but formalization should not be the default medium for the middle research phase. Use Lean first to pin down the published open problem faithfully. Then prioritize mathematical exploration in notes, computation, examples, counterexamples, reductions, and proof sketches. Return to substantial Lean formalization when there is a plausible, coherent final proof or counterexample worth verifying. Small Lean experiments may still be used as bounded evaluators when they are the cheapest way to test a specific claim.

---

$id-5292271620912949
title: Seed the repository with agent and scheduled-work infrastructure
date: 2026/09/17
source: @ottojung
kind: requirement

Initialize the repository with reusable agent instructions, intent records, scheduling/orchestration guidance, and basic project infrastructure adapted from the user's existing Lubko project so that future agents can continue the work coherently.

---

$id-5953330995835449
title: Preserve the published problem rather than an agent-invented substitute
date: 2026/09/17
source: @ottojung
kind: constraint

The mathematical target is the open problem actually stated in the accepted literature. Modeling choices and theorem statements must be traced to those papers; an attractive theorem invented by an agent is not a substitute for the published question.

---

$id-1179785159633342
title: Start with setup and formalization rather than claiming a solution
date: 2026/09/17
source: @ottojung
kind: preference

The initial repository should be seeded and made ready for research. The first work is to formalize the open problem accurately; the bootstrap should not pretend the conjecture has already been proved or refuted.

---

$id-8841362759042187
title: Orchestrate research and proof work through cooperating agents
date: 2026/09/17
source: @ottojung
kind: requirement

The repository should provide AI-facing research skills, instructions, and guides for an agentic loop that can distribute literature research, mathematical exploration, counterexample search, proof work, computation, and bounded formal checks across multiple workers, then reconcile partial results, guide subsequent search, and integrate trustworthy progress into the project. The workflow should preserve durable state and make disagreements, assumptions, and evidence explicit rather than merely aggregating agent summaries.

---

$id-4318762045197832
title: Follow the locked literature ground-truth document
date: 2026/09/17
source: @ottojung
kind: requirement

The authoritative literature ground truth for this project is the following locked document:

<https://github.com/ottojung/assemblyp1/blob/99c158c59aa374ea3898ec4658b6eec52fbad342/docs/literature-status.md>

The project must follow that document when determining what formal statement is being investigated. The authoritative literature ground truth must not change.

---

$id-7412038659146728
title: Keep proof-discovery strategy adaptive
date: 2026/09/17
source: @ottojung
kind: constraint

Repository plans and agent instructions must not prescribe a proof or counterexample methodology in advance merely because it seems plausible now. The orchestrator should choose and revise methods from the live research state, evidence, and opportunities it discovers, always with the ultimate goal of faithfully settling the published conjecture. Formalization checklists may record representation work that remains to be done, but they must not become a surrogate research roadmap or force the orchestrator to follow a predetermined sequence, positive/negative split, search technique, or proof architecture.

---

$id-6502748193614207
title: Keep the shared Lubko pool near five useful active agents
date: 2026/09/17
source: @ottojung
kind: constraint

Across all concurrent AssemblyP1 orchestrators, no more than five delegated agents may be actively working in parallel at once, and the system should normally stay close to that shared cap whenever there are useful non-overlapping research packets available. Five is a saturation target, not a quota: do not create filler work or duplicate active packets merely to occupy slots. When capacity is free, orchestrators should broaden the search across materially different proof ideas, counterexample families, reductions, computations, source checks, adversarial evaluations, or scaffold questions, then steer, compare, reconcile, and synthesize the workers' results.

---

$id-3574186209471538
title: Allow orchestrators to merge directly into main
date: 2026/09/18
source: @ottojung
kind: requirement

AssemblyP1 must not use release branches or a human-only merge boundary. Research and implementation PRs should target `main` directly, and orchestrators may merge validated PRs into `main` themselves after completing the required independent review and verification.

---

$id-4827061539048172
title: Let agents explore beyond the open issue list
date: 2026/09/18
source: @ottojung
kind: requirement

GitHub issues are durable coordination and recovery nodes, not the universe of work that agents are allowed to do. Delegated agents may pursue useful temporary packets directly from the live research frontier without a pre-existing issue. An existing issue or PR should receive only as many agents as can work on it independently without stepping on each other; remaining useful agent capacity should explore other frontier directions. When an exploratory packet produces a question, result, dependency, obstruction, or recovery state worth carrying across runs, preserve it in an issue, document, branch/PR, or other durable repository state.

---

$id-7314082651974063
title: Keep pool saturation lightweight and subordinate to research
date: 2026/09/18
source: @ottojung
kind: requirement

Scheduled AssemblyP1 orchestrators should actively inspect the live Lubko agent pool and use clearly free capacity for useful independent packets, with five active delegated agents as the shared utilization target and hard maximum. Pool management must remain lightweight infrastructure: use a startup snapshot and small launch batches, refresh periodically or before another wave rather than after every individual launch, and never make successful saturation verification a prerequisite for substantive research. If Lubko recounting, polling, or launch verification becomes uncertain or blocked, stop launching additional uncertain agents, record the uncertainty briefly when useful for recovery, and continue safe mathematical/repository work.


---

$id-9018427365142097
title: Preserve the original intuition with an infinite-data theorem after negative settlement
date: 2026/09/20
source: @ottojung
kind: requirement

If the source-faithful initial versions of the bridging-to-maximum-likelihood claim, including the materially live source disambiguations, are all convincingly settled negatively, the project should not stop at the negative result. It should then formulate and prove an appropriate infinite-data or population-level positive analogue that preserves the attractive core intuition connecting sufficient repeat resolution with maximum-likelihood recovery.

Do not freeze the exact statement, likelihood formula, limiting formalism, or auxiliary hypotheses in this intent record. Those details should be chosen from the mathematical understanding available after the initial variants are settled, rather than committing the project now to a conjecture that may later turn out to be poorly formulated.

---

$id-3186075429146831
title: Produce publication artifacts through CI
date: 2026/09/21
source: @ottojung
kind: requirement

The repository's human-facing publication artifacts, including the white-paper PDF and Beamer presentation PDF, should normally be built by GitHub CI and exposed as CI artifacts. Their availability should not depend on a maintainer manually building or uploading them from a workstation.

This intent specifies the delivery invariant, not a workflow frequency or trigger policy. CI configuration may choose appropriate triggers and may evolve as the repository changes, provided the canonical PDFs remain reproducibly buildable and obtainable from GitHub CI.

---

$id-8241037695124406
title: Prefer Marceline Dev for AssemblyP1 execution
date: 2026/09/25
source: @ottojung
kind: preference

AssemblyP1 should prefer `lubko://marceline-dev` over `lubko://phoebe-dev` as its normal execution target for repository work, delegated work, and Lean evaluation. Existing Phoebe state may still be inspected or recovered during the migration, and a specifically justified fallback is allowed when Marceline lacks a required capability, but the project should surface and provision missing Marceline capabilities rather than silently making Phoebe primary again.

---

$id-4054245939885368
title: Keep the source-commit permalink in the reproducibility appendix
date: 2026/11/02
source: @ottojung
kind: requirement

The white-paper PDF must include a full, visible, clickable URL to the exact source commit used to build it, generated dynamically from the checked-out Git revision by the build/CI process rather than hardcoded to a particular commit.

The correct and intended placement is in the reproducibility appendix, not on the title page or elsewhere on the first page. Preserve the current appendix placement. In particular, do not move the source-commit link to the first page in response to an earlier request for that placement: this record supersedes that earlier instruction.


---

$id-2026120417345656
title: Include the full revision date in the paper
date: 2026/12/04
source: @ottojung
kind: requirement

The white paper must visibly include a complete calendar date (day, month,
and year), not just a month and year. Generate it from the source revision
used for the manuscript, and freeze it in the standalone LaTeX archive
so it remains the same when that archive is compiled elsewhere.

---

$id-2026120418455301
title: Preserve the approved abstract during conceptual manuscript improvements
date: 2026/12/04
source: @ottojung
kind: requirement

Keep the abstract approved on the main branch at e1c4637db4901161e92d1a9397b6964f4286cfe1 unchanged verbatim. Answering the independently posed 2016 open question is a major selling point and must remain central. Improve the conceptual presentation, explanatory structure and results within the body rather than replacing this abstract. Any later change to the abstract requires explicit owner approval.

---

$id-2819047632805417
title: Make final theorem statements approachable
date: 2026/12/04
source: @ottojung
kind: requirement

The final theorem statements must be more approachable. State the mathematical
research question independently of its eventual proof, using universally
quantified genomes, samples and candidate domains rather than specializing the
proposition to a concrete witness. Use readable shared mathematical definitions
and retain essential hypotheses. Concrete counterexample certificates are
supporting lemmas, not substitutes for public theorems refuting the original
general proposition.

---

$id-6381250974243168
title: Verify mathematical results end to end and link the paper to them
date: 2026/12/04
source: @ottojung
kind: requirement

Make the proofs fully end-to-end. The final Lean theorem should establish the
scientific conclusion directly from the stated model assumptions; in particular
it should negate the actual universally quantified conjecture when the answer
is negative. Audit paper claims and update their links to the corresponding
end-to-end theorem, not just a witness or intermediate lemma. Witness-specific
claims may additionally link to witness certificates. Do not hide essential
assumptions or present external premises as verified theorems. Preserve the
existing technical proofs where possible and keep the approved abstract
unchanged.


---

$id-2026120423565700
title: Headline types must be explicit and DNA-specific
date: 2026/12/04
source: @ottojung
kind: requirement

In Headlines.lean, write the actual mathematical assumptions, quantifiers and
conclusion in every theorem signature. A bare negation of a named conjecture
is not an approachable final theorem statement. The four-nucleotide alphabet
is implicit in the model; use the public DNA genome/read types rather than
exposing Fin 4, alphabet-size parameters or alphabet typeclass plumbing.
The headline file must not contain concrete counterexample theorems.
Counterexamples and intermediate certificates belong in supporting modules.
This refines, rather than replaces, the requirements for approachable
statements, end-to-end proofs, and accurate manuscript links.

---

$id-2026120504462300
title: Complete end-to-end proof milestone before further open research
date: 2026/12/05
source: @ottojung
kind: requirement

Finalize outstanding proofs already under development and the milestone's
public statements and manuscript proof links. Do not pursue every open
question; solving open questions was never the purpose of this milestone.
Finish the started work where practical, retain explicit scope limitations,
and prioritize an end-to-end verified deliverable over additional research.

---

$id-8362904718256043
title: Readable symmetric finite and population theorem interfaces
date: 2026/12/04
source: @ottojung
kind: requirement

Keep Theorem 3.1 in MainResults.lean, but use readable reusable mathematical
concepts rather than unfolding every statistical and implementation detail.
Expose the positive finite and positive population results alongside the
negative finite result. Present the population theorem in parallel with
the finite theorem, using R : Population S L and R.likelihood D for the
population model, and R : ReadSample S L with sample size R.size rather
than a separate size index in public generated-sample theorem types.
Preserve the technical size-indexed representation where useful.
Retain explicit substantive assumptions and conclusions; do not sacrifice
one improvement by overfocusing on another.

---

$id-7286419350824619
title: Explicit bridged and unbridged population answers in known-length narrative
date: 2026/12/05
source: @ottojung
kind: requirement

In MainResults.lean, state population_version_true with the historical
bridging hypothesis, then population_version_true_without_bridging
without it, and then population_version_unique with primitivity,
historical bridging, and the strict factor-two length window.
Keep the negative and positive finite answers to the original
known-length question first; connect the population results to
statistical recovery before extending to Theorem 3.1's four candidate
universes. Include the doubled-genome sharpness statement and the
same-length primitive AACAG/AAGAC nonidentifiability example.
The approved abstract remains unchanged.

---

$id-8375419250927816
title: Known-length population uniqueness and intrinsically nonempty samples
date: 2026/12/05
source: @ottojung
kind: requirement

The principal population_version_unique uses equal candidate and truth
lengths, no primitivity hypothesis, and the conclusion that a candidate
has strictly lower likelihood or is a rotation of the truth.
Keep the previous factor-two result as
population_version_unique_bounded_length. ReadSample must represent
nonempty observations by construction; move positive-size obligations
to the type and use a different name when zero reads are permitted.
Preserve the old zero-inclusive mathematical results and approved abstract.

---

$id-9284716350192846
title: Explicit probability binder for exponential recovery
date: 2026/12/05
source: @ottojung
kind: requirement

Expose decay_rate in the principal results with the approved
ProbabilityOf r from R that ... binder and TendsToOneExponentially
predicate. The binder draws actual nonempty finite read samples from
the population. Keep function arguments and rate constants out of
the public signature. Use the known-length candidate universe and
historical population bridging, without a primitivity assumption.
Link the declaration from the paper.


---

$id-2391856240739185
title: Exact known-length recovery and the necessity of bridging
date: 2026/12/05
source: @ottojung
kind: requirement

Complete the known-length answer with a singleton spectrum-fibre criterion
equivalent to strict population uniqueness and exponentially reliable
simultaneous strict finite-sample ML recovery. Retain the sufficient
bridged result. Pair the ambiguous AACAG/AAGAC example with the
unbridgeable but identifiable family A^mC at L=2. Explain the known-length
answer before the larger candidate-universe comparison, preserve the
approved abstract, and distinguish the BBT source statement from what
is established in the oriented circular rotation-class model.


---

$id-5371036829415702
title: Main text centered on the historical likelihood question
date: 2026/12/05
source: @ottojung
kind: requirement

Reframe the manuscript around known-length maximum likelihood, unknown-length
maximum likelihood, Bayesian reconstruction, and a final synthesis with open
questions. Keep the 2016 question as the externally motivated central problem;
reuse the bridgeable finite witness, ambiguous same-length pair, and identifiable
unbridgeable example. Preserve the approved abstract, verification ledger,
numbered mathematical claims and proofs, and all additional research questions.


---

$id-9471063916208214
title: Exact criteria for finite length ceilings and geometric priors
date: 2026/12/05
source: @ottojung
kind: requirement

Address the review of db3fbd1: generalize the exact known-length recovery
criterion to finite length ceilings and geometric MAP, prove necessity and
sufficiency on actual rotation classes and the iid stream, and show that the
unbridgeable A^mC family satisfies the new criteria. Present these before
the bridging-based corollaries. Make the introduction directly answer
its two motivating questions and replace redundant defensive prose
with positive scope statements. Preserve the approved abstract, all
existing substantive mathematical results and Q1–Q9.


---

$id-8492056430817295
title: Structural identifiability as the mathematical center of the paper
date: 2026/12/05
source: @ottojung
kind: requirement

Address review of ca70ff2 by promoting the fibre count and structural
length conditions to a main-text section, keeping the 2016 question
central, identifying the statistical reduction as standard, and
promoting the equivalence between eventual MAP and ML with the ceiling
equal to the true length. Retain the approved abstract, all proof links,
the verification ledger and open questions. Make the gcd-reduced
spectrum length and exact structural criteria explicit and kernel-checked.


---

$id-4209037805819942
title: Unique spelling as the common primitive-genome recovery criterion
date: 2026/12/05
source: @ottojung
kind: requirement

Address review of c981ee4: prove gcd one iff primitive within a singleton
spectrum fibre; simplify the main structural criteria and answer table,
retain quantitative and P2-specific arguments in appendices, and rename
main-text TeX files to match their section numbers. Preserve the
approved abstract, full verification ledger, original claims and Q1–Q9.
Distinguish bounded ML ties from MAP preference for a shorter
same-law representative, and avoid claims of equal finite-sample rates.


---

$id-9426017553184982
title: Focused independent substitution extension
date: 2026/12/05
source: @ottojung
kind: requirement

Issue #479 and Antonina issue 9y7VVKAJh7tBGOgmg4Rvex-escort.
Use Model A, the actual mismatch probability, following the existing
sequencing literature. Prove population maximality, exact identifiability
and noise-dependent known-length recovery. Keep three principal
theorems; do not mechanically port error-free results or invent a
noisy bridging condition. Add a main noisy-read section before synthesis,
adjust the scope throughout, preserve the approved abstract and prior
mathematics, and extend the verification ledger.


---

$id-8351027605413182
title: Conclude noisy-read research; update abstract and clarify computational limits
date: 2026/12/05
source: @ottojung
kind: requirement

The three principal noisy-read theorems complete the intended research
scope. Add a few words about their surprising robustness to the abstract,
preserving all existing abstract text and the independently posed 2016
question. Do not expand the noisy-read theorem agenda. The one permitted
additional research direction is computational versus statistical
optimality of ML. Distinguish exact optimization hardness from equal
reconstruction accuracy, state only justified complexity conclusions,
and avoid claims of unconditional superpolynomial lower bounds.


---

$id-8351027605413183
title: Focus the noisy-read narrative; defer the computational complexity chapter
date: 2026/12/05
source: @ottojung
kind: requirement

The abstract should communicate the preservation of identifiability and
exponential recovery under sequencing errors, not emphasize the trivial
complete-randomization exception or the dependence of the exponent on
noise. Keep the three exact principal statements, streamline their
exposition, and move quantitative details to supporting material.
Do not add a main algorithmic-complexity section yet. Preserve existing
complexity results in the appendix and leave statistical-computational
optimality as a later research question.


---

$id-8351027605413184
title: Distinguishing marginal order and the common recovery criterion
date: 2026/12/05
source: @ottojung
kind: requirement

Address the noisy-read review: explain the degree-dependent noise
penalty and the worst-case nature of the uniform length-L exponent;
connect the noise result to the historical bridging question and note
the length-ceiling and prior consequences of injectivity. Keep exactly
three principal noisy-read Lean theorems, distinguish analytical
deductions from kernel-checked statements, and leave unrestricted noisy
ML and noisy bridging open. Add the common primitive-genome criterion
to the abstract and use neutral wording about noise. Move the two
specialized rows of the answer table into the appendix, keeping the
computational complexity material there.

---

$id-4980229450166276
title: Live presentation development before production deployment
date: 2026/12/06
source: @ottojung
kind: requirement

The normal presentation development process must let the owner see edits
live while discussing them, rather than requiring a production CI
deployment for each adjustment. Use the established authenticated live
preview on the existing vau.place infrastructure and the corresponding
development checkout on Marceline. Future sessions must know and follow
this workflow. Iterate on the live source; keep normal testing, Git
integration and CI publication for approved batches.

The current operational details are documented in AGENTS.md and
slides/README.md. This requirement complements the CI publication intent
$id-3186075429146831: live development does not replace canonical
production artifacts or their CI delivery.


---

$id-8612271200000001
title: Statistical ML optimality is the primary motivation
date: 2026/12/07
source: @ottojung
kind: requirement

Expose four explicit genome-specific theorems in MainResults.lean
quantifying over every deterministic and randomized reconstruction
algorithm, for clean and noisy reads. Use a uniform prior on a
nonempty finite family of actual rotation classes, exact recovery loss,
and the correct sampling model. Present this classical decision-theoretic
optimality result before the independently posed 2016 question in the
introduction; the historical question remains the principal selling point,
not the initial statistical motivation. Preserve the approved abstract.
This extends the earlier three-noisy-recovery-theorem scope only with
the two requested noisy average-dominance theorems.


---

$id-5410238076926418
title: Keep the introduction motivating rather than proof-driven
date: 2026/12/07
source: @ottojung
kind: requirement

The introduction must motivate maximum likelihood before the 2016
question, but should not present formal proofs before the reader knows
the basic sequencing model and terminology. Explain average optimality
in accessible prose, with its scope and significance, and defer formal
statements and proofs to their natural technical sections: general and
clean-read optimality in Bayesian reconstruction, noisy optimality
after defining the noise model. Keep the four Lean headline theorems,
the approved abstract, and all formal verification links.


---

$id-8126071217305064
title: Primary computational goal is length-blind statistically optimal assembly
date: 2026/12/08
source: @ottojung
kind: requirement

The main computational research goal is to efficiently reconstruct every
primitive genome with a singleton complete-spectrum fibre at a common read
length L>=2, without knowing its genome length, while attaining statistically
optimal sequencing requirements. This class may have branching support and is the class
selected by the geometric length-prior recovery criterion. The algorithm
need not optimize geometric MAP. Study genuine statistical competitiveness
with computationally unrestricted reconstruction, including noisy reads.
Known-length results and nonbranching-only algorithms are now secondary
scaffolds, not substitutes for the primary goal. Track the exact benchmark
and research progress in GitHub issue #506. Preserve the approved abstract
and existing formal results; separate research proofs from final verified
claims.
The fixed-L result was preserved in commit 5e58795. The owner subsequently
refocused the research on total input size nL rather than n alone, while
retaining statistical optimality. All reads in a dataset still have the same
length L; heterogeneous read lengths remain out of scope. The former exclusion
of uniform-in-L complexity is superseded. Target O_epsilon(nL) time, with
no hidden L dependence; seek constant-factor unrestricted minimax sample
competitiveness uniformly in B, L and confidence, and sharp optimality where
possible. Distinguish the owner's explicit total-input-size objective from
the proposed stronger uniform statistical target. Owner clarification: if linear time is impossible under the statistical
target, pursue the fastest achievable superlinear runtime, ideally with
matching lower and upper bounds. Preserve the statistical target; do not
infer impossibility from a failed construction. Retain fixed-L findings
and their verification status as a milestone. See the current goal in
docs/research/joint-input-linear-goal-506.md.
