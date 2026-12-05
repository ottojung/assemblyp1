# AssemblyP1 — The Most Likely Genome

**A mathematical study of genome assembly, maximum likelihood, and statistical identifiability, with formal proofs in Lean.**

Genome assembly aims to reconstruct a long DNA sequence from short fragments
called reads. One approach fits reads together using their overlaps. Another
selects the genome under which the observed reads are most probable.

When overlap-based reconstruction recovers the true genome, does maximum
likelihood necessarily favor that same genome? This question was posed by
[Shomorony et al. (2016)](https://doi.org/10.1093/bioinformatics/btw450).
AssemblyP1 shows that the answer is no, and investigates the conditions under
which likelihood-based reconstruction succeeds or fails.

## Read the research

- **[Read the paper (PDF)](https://ottojung.github.io/assemblyp1/assemblyp1-white-paper.pdf)** — *The Most Likely Genome*, by Vitaliy Mysak.
- [Presentation for programmers](https://ottojung.github.io/assemblyp1/programmers/) — the graph and algorithmic perspective.
- [Presentation for biologists](https://ottojung.github.io/assemblyp1/biologists/) — the sequencing and reconstruction perspective.
- [Verification index](docs/verification.md) — mathematical claims, corresponding Lean theorems, and independent computational checks.

## Main results

A read bridges a repeat when it extends across the repeat into its
surrounding sequence. Suitable bridging and coverage conditions allow
overlap-based reconstruction to resolve ambiguities caused by repeats.

- **Finite-sample failure.** Repeat-bridging conditions alone do not guarantee
  maximum-likelihood recovery, even when the true genome length is known,
  read direction is retained, and every possible read type of the truth has
  been observed. Under an additional restriction to candidates containing
  exactly the observed read types, a feasible candidate of the correct
  length must be the truth up to rotation. At known length, the joint
  probability of bridging and a wrong candidate tying or beating the truth
  has a type-count bound that does not enumerate candidate genomes.
- **Population likelihood and identifiability.** To separate sampling fluctuations from intrinsic ambiguity, we replace
  observed frequencies by exact read probabilities. The true genome always
  maximizes the resulting expected log-likelihood. Other genomes may tie if they induce
  the same read distribution. Structural restrictions on repeats and
  periodicity can guarantee uniqueness.
- **Statistical recovery.** For a finite candidate family in which the truth
  has a distinct read distribution, the probability that any wrong candidate
  ties or beats the truth is bounded by an exponentially decreasing
  function of the number of reads. Nevertheless, the actual probability
  of correct selection need not increase monotonically with sample size.
- **Unrestricted genome length.** The probability that the truth is a
  likelihood maximizer tends to zero if its read-support graph branches,
  and to one otherwise (not necessarily as the unique maximizer). Even the existence of a maximizing genome
  is not guaranteed.
- **Length priors.** A suitably decaying geometric prior on genome length guarantees a
  maximum-a-posteriori (MAP) estimate for samples of positive marginal
  probability. Under the stated repeat and primitivity conditions,
  the true genome is almost surely the unique MAP estimate for all
  sufficiently large samples, up to rotation.

These are theoretical results, primarily for circular genomes sampled by
independent, uniformly positioned, error-free reads of fixed length.
The paper distinguishes oriented reads from reverse-complement molecule
observations and states the assumptions for each result. It does not
claim to provide a practical genome assembler.

Even when unrestricted genome maximum likelihood fails, approximately
optimal read laws converge to the true read law. For a fixed branching truth
with bridgeable complete read support, historical bridging and strict
unrestricted likelihood failure occur jointly with probability tending to one.

## Read the formal results

Start with [Headlines.lean](AssemblyP1/Headlines.lean). Its theorem
signatures expose the assumptions, quantifiers and conclusions using the
common DNA model. They do not require unfolding a separate conjecture to
understand the answer. The file contains no concrete witness theorems.

The [read model](AssemblyP1/DNAReadModel.lean) and
[canonical molecule model](AssemblyP1/DNAMolecules.lean) define the
mathematical vocabulary. The general-alphabet proofs, concrete certificates
and detailed coverage of the manuscript are indexed in
[docs/verification.md](docs/verification.md).

## A small counterexample

Consider the circular genome `AAACCACC` and the following eight reads of
length three:

```text
AAA  AAA  AAA  AAC  ACC  CCA  CAC  CAA
```

The reads satisfy the historical bridging conditions and include every
distinct length-three read of the true genome. Yet the alternative
`AAAACACC`, also eight bases long, assigns this sample twice the likelihood
of the truth.

Both candidates can generate every observed read. Their probabilities
differ because the multiplicities of their read types differ. See the
[general refutations](AssemblyP1/Headlines.lean) and the
[formal witness](AssemblyP1/HistoricalOrientedWitnesses.lean) for the
exact calculation and bridging verification.

## Formal verification

The repository contains Lean 4 formalizations of the principal results,
including the historical counterexamples and restricted uniqueness theorem,
population identifiability, finite-sample and almost-sure recovery,
unrestricted likelihood asymptotics, and geometric-prior MAP consistency.

Start with [Headlines.lean](AssemblyP1/Headlines.lean) and the
[verification index](docs/verification.md) to find precise theorem
statements and their hypotheses. The index distinguishes kernel-checked
results from mathematical proofs and computational evidence that have not
been fully formalized.

With [Lean installed](https://lean-lang.org/install/), build the formal
library from the repository root:

```sh
lake build --wfail
```

The Lean and Mathlib versions are pinned to v4.34.0. Continuous integration
also replays the library through `leanchecker` and audits its axiom
dependencies.

For manuscript and presentation builds, see the
[paper build instructions](paper/README.md) and
[presentation build instructions](slides/README.md).

## Citation and license

For citations, see [CITATION.cff](CITATION.cff) and the
[versioned paper releases](https://github.com/ottojung/assemblyp1/releases).
The [latest PDF](https://ottojung.github.io/assemblyp1/assemblyp1-white-paper.pdf)
and [standalone LaTeX source](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-arxiv-source.zip)
track successful builds of the main branch; use a versioned release when
citing a particular revision.

Code is free software under the [GNU GPL v3 or later](LICENSE).
Current original manuscript and presentation content is licensed under
[CC BY-SA 4.0](LICENSE.paper). Earlier grants and third-party rights
remain valid as described in the license.
