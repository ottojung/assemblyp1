---
theme: default
title: "Can we trust our genome assemblies?"
info: |
  An animated exploration of the limits of short-read genome reconstruction.
colorSchema: dark
lineNumbers: false
drawings:
  persist: false
transition: fade
routerMode: hash
mdc: true
defaults:
  class: bio-deck
layout: cover
---

# Can we trust our genome assemblies?

### What sequencing can tell us — and what it cannot

AssemblyP1 · December 5, 2026

<HomeLink label="Choose another audience" />

<!--
25–35 minutes, depending on interaction. Audience: biologists and genomicists.
Let the audience make predictions. The single circular genome, oriented,
uniform-start model is deliberate, not the complete HIV sequencing pipeline.
-->

---

# What exactly did we observe?

We sequence fragments. The genome itself is hidden.

<BioSequencing />

<!--
First draw one read, then auto-sample for a few seconds. Show wraparound
reads and repetitions. The starting position is visible to the audience
but not the assembler. Every draw is uniform with replacement. Paper §1–2.
-->

---

# Our controlled experiment

<BioCircle genome="ACGTA" label="One genome" class="float-right" style="width:260px;margin-left:24px" />

- One circular DNA sequence; rotations count as the same genome.
- Every read has the same length and known orientation.
- Starting positions are independent and equally likely.
- Initially, the sequencer never makes a mistake.

**We will change these assumptions one at a time.**

<!--
Real sequencing has coverage bias, indels, paired-end information,
mixtures and linear genomes. We do not model these here. Genome length
may or may not be supplied to the assembler.
-->

---

# Why overlaps work

<BioOverlap />

<!--
Ask which letters overlap, then reveal the spelled fragment.
Illustration, not a complete assembly or implementation of Not-So-Greedy.
-->

---

# But repeats hide the order

<BioBridge />

<!--
AA matches either copy. Reveal CAAG. A bridging read extends beyond both
ends of one occurrence. This example is taken from the introduction.
It is not the entire historical condition. Paper §1–2.
-->

---

# A question left open in 2016

Shomorony, Kim, Courtade and Tse studied an assembler called **Not-So-Greedy**.

It can reconstruct a genome under precise coverage and repeat-bridging conditions.

<v-click>

If those conditions hold, is the true genome also the one most likely to produce the observed reads?

</v-click>

<v-click>

That is the question our paper investigates.

</v-click>

<!--
Source: Shomorony et al., Bioinformatics (2016), DOI 10.1093/bioinformatics/btw450,
Discussion. Not-So-Greedy uses a sparse overlap graph with alternative
overlaps, pruning and multiplicities, distinct from the de Bruijn graph
shown later. The historical feasibility certificate and ordinary ML
are different; restricting candidates to the certificate changes the question.
-->

---

# What does “most likely” mean?

Imagine repeating the experiment using a candidate genome.

<BioCircle genome="AAAC" :start="0" :length="2" label="Candidate" class="float-left" style="width:260px;margin-right:28px" />

<BioBases sequence="AA" :size="42" /> — 2 of 4 possible starts

<BioBases sequence="AC" :size="42" /> — 1 of 4

<BioBases sequence="CA" :size="42" /> — 1 of 4

<v-click>

If we observe AA, then AC, their joint probability is **½ × ¼ = ⅛**.

</v-click>

<!--
Likelihood is probability of observations assuming the candidate is true,
not the probability that the candidate is true. Independence gives the
product. For unordered reads the multinomial factor is candidate-independent.
Uniform start positions do not mean uniform read-type probabilities.
-->

---

# Two ways to reconstruct

<table class="decision-table">
  <thead><tr><th>Overlap-based reconstruction</th><th>Maximum likelihood</th></tr></thead>
  <tbody><tr><td>Use overlaps and bridging reads.</td><td>Compare the probability of the observations under each candidate.</td></tr><tr><td>Does the evidence resolve the sequence?</td><td>Which candidate makes this particular sample most probable?</td></tr></tbody>
</table>

<v-click>

These objectives need not agree.

</v-click>

<!--
Likelihood can also use overlaps computationally; its objective is different.
A uniform prior on a finite candidate set and equal error costs give MAP=ML
and optimal prior-averaged probability of being correct, not certainty for
each fixed truth.
-->

---

# Let's put maximum likelihood to the test

Both candidates have eight bases. Every read has length three.

<BioLikelihood />

<!--
Paper §3 same-length oriented historical counterexample. Reveal six reads,
one of each truth type. The final two AAA reads tilt the result. The final
ratio is exactly 2. All truth read types are observed; historical matched-string
coverage and bridging hold. The competitor has an unobserved ACA window.
The exact ratio and historical predicate are kernel-checked.
-->

---

# The wrong genome wins

<section class="bio-hero">2×</section>

The competing genome assigns twice as much probability to these reads.

Even though we know the length, every true read type is present, and the historical reconstruction conditions hold.

<v-click>

**A structural reconstruction guarantee is not a likelihood guarantee.**

</v-click>

<!--
Negative answer to the ordinary unconditional interpretation of the 2016
question. Requiring exact equality of candidate and observed read support
would exclude this decoy; that is an additional restriction.
-->

---

# What if we sequence much more?

<BioFrequencies />

<!--
Lines: exact probabilities. Bars: simulated empirical frequencies.
Population likelihood means expected log likelihood, not an infinite
product. The truth always maximizes the population objective, with
equality precisely for identical read distributions. Paper §3.
-->

---

# Infinite evidence can still be ambiguous

<BioSpectra />

These are different circles, but every possible two-base read has the same probability.

<!--
AACAG and AAGAC are not rotations. Both have AA, AC, CA, AG, GA once each.
No estimator using only these iid reads can distinguish the two laws,
even with unlimited evidence. Paper §4.
-->

---

# The real criterion: one possible spelling

With the exact read frequencies and known genome length, we know how many times each read occurs in the genome.

<v-click>

Sometimes there is exactly one circular sequence with those counts.

</v-click>

<v-click>

Sometimes several different sequences share the counts.

</v-click>

<section class="bio-callout">Known length: reliable recovery is possible exactly when the complete read spectrum has one circular spelling.</section>

<!--
Paper §3 known-length criterion and §4 fibre count. For a singleton
spectrum, wrong ties or wins under ML have exponentially small probability
as n grows. Bridging is sufficient under the stated historical conditions,
but not necessary. This is not a guarantee for every finite sample.
-->

---

# What if we do not know the genome length?

<BioSpectra mode="powers" />

A circle repeated twice makes exactly the same predictions.

<!--
Every integer power has the same read law as the original. Ordinary
unrestricted ML cannot identify the exact length uniquely. Paper §4–5.
-->

---

# A longer genome can do even better

<BioOverfit />

<!--
Illustrative finite example: AAAC, observed AA six times, AC and CA once.
The doubled power ties. AAAAAAAC has 6 AA, 1 AC, 1 CA and fits empirical
frequencies exactly. Likelihood ratio (3/2)^6 (1/2)^2 = 729/256.
This example is computed by the visualization. Strings represent circles.
-->

---

# More reads can make unrestricted ML worse

For a fixed truth whose complete read-support graph branches, the probability that some incorrect genome is strictly more likely approaches **100%** as the number of reads grows.

<v-click>

The observed frequencies become more accurate, but unrestricted candidates can adapt to the remaining fluctuations.

</v-click>

<v-click>

For nonbranching support, strict failure instead vanishes — but repeated copies still tie.

</v-click>

<!--
Paper §5 branching dichotomy. Branching means an overlap window can
continue in different ways. Event: existence of a strictly better candidate,
not necessarily attainment of the supremum. The paper proves that the
supremum need not be attained. Error-free model only.
-->

---

# How length information rescues us

<section class="regimes">
  <section><strong>Exact length</strong><span>Only the correct length is considered.</span></section>
  <section><strong>Upper limit</strong><span>At least the true length, but less than twice it.</span></section>
  <section><strong>Length prior</strong><span>Prefer shorter circles through a geometric prior.</span></section>
</section>

For a genome that is not itself a repetition of a shorter genome, all three have the **same criterion for eventual unique recovery**: one circular spelling of the complete spectrum.

<!--
Paper §4 primitive recovery corollary and §6 geometric MAP. Prior on
rotation classes with weight proportional to beta^length, 0<beta<1/4.
Different finite-sample behavior. Periodic truths can be recovered at known
length but not uniquely by the ceiling or this prior.
-->

---

# Now the sequencer makes mistakes

<BioSequencing noisy />

<!--
Select 20% and sample repeatedly. Known symmetric substitution rate;
independent errors across bases and reads, other three bases equally
likely on error. This is not an indel, variable-quality or platform-specific
model. Paper §7, following Lam et al. (2014).
-->

---

# Does noise destroy identifiability?

<BioSpectra mode="noise" />

Try increasing the error rate. At 75%, all four reported bases are equally likely.

<!--
AACC and ACAC have identical base composition but different adjacent-pair
laws. Bars show exact noisy probabilities for AA, AC, CA, CC and total
mass of the other 12 words; comparison uses all 16. At 75% all information
is erased. At 100% a base is never reported correctly, still informative
under this known channel. Mathematical example, not a realistic platform.
-->

---

# Noise changes difficulty, not possibility

For this known substitution model, two genomes have identical noisy read distributions exactly when they had identical clean distributions — except at 75% error.

<section class="bio-callout">The same structural criterion survives. So does exponential recovery with more reads.</section>

<v-click>

The length ceiling and geometric-prior results also survive informative noise.

</v-click>

<!--
Paper §7. All rates except 3/4 informative. Does not extend to arbitrary
error mechanisms, prove noisy Not-So-Greedy bridging, or carry over
the unrestricted-length strict overfitting theorem.
-->

---

# Are longer noisy reads worse?

<section class="bio-split">
  <section><h3>Short read</h3><BioBases sequence="AC" :size="47"/><p>Evidence about adjacent bases.</p></section>
  <section><h3>Long read</h3><BioBases sequence="ACGT" :size="47"/><p>The same prefix, plus extra information.</p></section>
</section>

<v-click>

At fixed read count and error rate, longer reads retain all shorter-read information.

</v-click>

<v-click>

What matters is which positions distinguish the competing genomes, not necessarily the entire read.

</v-click>

<!--
Paper §7.3. Exact asymptotic strict-ML failure exponent cannot decrease
with L at fixed G, channel and read count as sampling unit. Not fixed total
sequenced bases or finite-sample ML success monotonicity. A distinguishing
d-position contrast is attenuated by |1-4e/3|^d near 75%. Conservative
full-read bound can become looser as actual information increases.
-->

---

# Why not just compute the most likely genome?

<section class="bio-hero">4<sup>G</sup></section>

There are exponentially many written DNA sequences of length G.

Exact maximum likelihood is computationally hard in the worst case — even with perfect reads and known genome length.

<v-click>

Can we obtain similar statistical guarantees without solving that optimization problem?

</v-click>

<!--
Paper §8: NP-hard with variable read length and known genome length, also
at fixed rational noise rates 0<e<3/4. Counting candidates is motivation,
not a proof. The result does not cover every instance or all Bayes objectives.
Reductions and runtime arguments have partial formal coverage.
-->

---

# Recover counts instead of searching genomes

<BioFrequencies mode="round" />

The known length converts frequencies into estimates of integer start counts.

<!--
Paper §8: round G times observed frequency. Check balance, connectedness
and total multiplicity before spelling. Truth counts shown for illustration
only. A real algorithm does not know them. No guarantee for earliest sample.
-->

---

# Then spell the circle

<BioSpelling />

<!--
AA twice, AC and CA once. Each edge connects its prefix to its suffix.
Traverse each edge exactly once, spelling AAAC up to rotation. This is the
de Bruijn graph of the direct algorithm, not Not-So-Greedy's sparse graph.
-->

---

# Statistical guarantees without exact optimization

<section class="regimes two">
  <section><strong>Exact ML</strong><span>Worst-case hard to compute.</span></section>
  <section><strong>Count and spell</strong><span>Linear in total input bases plus output length.</span></section>
</section>

With error-free reads and known length, both achieve the same optimal worst-case order of sequencing requirements for identifiable genomes.

With informative noise, a randomized input-linear algorithm also guarantees recovery, but its optimal sample requirements remain open.

<!--
Paper §8: clean minimax order G^2 log(1/delta) for G>=4L, L>=2,
delta<=1/8, absolute constants independent of L. Not a typical coverage
prescription or identical finite-sample risk. Noisy algorithm uses stochastic
inverse-channel estimation; sufficient sample bound can grow exponentially
in L. Complexity results have partial formal coverage.
-->

---

# What this means for a sequencing lab

- More reads cannot resolve every ambiguity.
- Genome length can be valuable information, not just an output.
- Under a controlled error model, statistical difficulty and impossibility are different.
- An efficient reconstruction method need not exactly maximize likelihood to be statistically reliable.

These are principles from an idealized model, not clinical assembly guarantees.

<!--
Discuss real workflows: coverage bias, unknown orientation, paired-end
evidence, indels, mixtures, linear genomes, contamination. The paper does
not prove analogous results for those settings.
-->

---
layout: end
---

# Thank you

**[Read the paper and explore the proofs](https://ottojung.github.io/assemblyp1/)**

What assumptions would you change first for your sequencing experiments?

<HomeLink label="Choose another audience" />
