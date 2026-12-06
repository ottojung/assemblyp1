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
15–25 minutes, depending on interaction. Audience: biologists and genomicists.
Let the audience make predictions. The single circular genome, oriented,
uniform-start, known-length model is deliberate, not the complete HIV sequencing pipeline.
-->

---

# What exactly did we observe?

We sequence fragments. The genome itself is hidden.

<BioSequencing />

<!--
Watch the eight-base genome being sampled. The observed pile is updated
only when a complete read arrives. Show wraparound reads and repetitions.
Every draw is uniform with replacement. Starting positions are not observed. Paper §1–2.
-->

---

# Our controlled experiment

<BioModelIntro />

<!--
Real sequencing has coverage bias, indels, paired-end information,
mixtures and linear genomes. We do not model these here. Throughout this
talk, genome length is supplied as part of the model.
-->

---

# What overlaps tell us

<BioOverlap />

<!--
The cloud is a sample of actual three-base reads of the eight-base
source introduced earlier. Three selected reads move out of the cloud
and align by matching two-base ends. The result is a possible fragment,
not a claim that the complete genome is determined.
-->

---

# But repeats hide the order

<BioBridge />

<!--
The same read cloud contains AAC, TAC, two copies of ACG, CGT and CGA.
Both local pairings match those six reads exactly. Do not claim both
extend to one complete circular genome. A read that spans the whole ACG
repeat and its two flanks can distinguish the local pairings.
-->

---

# When can overlaps guarantee reconstruction?

<section class="bio-split">
  <section>
    <BioCircle genome="ACGTTGCA" label="One genome" :length="2" />
  </section>
  <section>
    <h3>A simple sufficient condition</h3>
    <p>Every read start is represented.</p>
    <p>Every two-base overlap occurs only once in the genome.</p>
    <p><strong>Then the three-base reads determine the circle exactly.</strong></p>
  </section>
</section>

Even with repeats, coverage and sufficient bridging of critical repeat copies give an efficient overlap-based method a reconstruction guarantee.

<!--
The example has eight distinct circular two-base windows. With complete
three-base support and distinct two-base overlaps, every overlap has a
unique continuation and the circular spelling is forced. The more general
historical result (Shomorony et al., 2016) requires coverage of adjacent
bases, every triple-repeat copy bridged, and at least one repeat bridged
in every interleaved pair. A bridging read extends beyond both flanks.
These conditions are sufficient; not every genome with repeats is ambiguous.
-->

---

# What does “most likely” mean?

Suppose this is our candidate genome. How probable are the reads we observe?

<BioSequencing likelihood />

<!--
Illustrative draws from the known candidate ACGTACGA. ACG has two
possible starts; CGT and AAC each have one. After each read arrives, highlight all matching read spans, then record its
probability factor. The likelihood of the ordered observations is the product of their probabilities under this candidate,
not the probability that the candidate itself is true. For an unordered
sample the multinomial factor is candidate-independent.
-->

---

# Do structural guarantees also guarantee maximum likelihood success?

<table class="decision-table">
  <thead><tr><th>Overlap-based reconstruction</th><th>Maximum likelihood</th></tr></thead>
  <tbody><tr><td>Can the overlaps and bridging reads resolve the sequence?</td><td>Which candidate makes these observations most probable?</td></tr>
  <tr><td>Structural conditions can guarantee exact reconstruction.</td><td>Does the correct genome necessarily have the highest likelihood?</td></tr></tbody>
</table>

<!--
Historical context to mention aloud if useful: the question was raised
by Shomorony, Kim, Courtade and Tse in their 2016 Bioinformatics paper,
DOI 10.1093/bioinformatics/btw450, Discussion.
-->

---

# Let's put maximum likelihood to the test

Both candidates have eight bases. Every read has length three.

<BioLikelihood />

<!--
Paper §3 same-length oriented historical counterexample. Draw six reads into the center,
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

**A structural reconstruction guarantee is not a likelihood guarantee.**

<!--
Negative answer to the ordinary unconditional interpretation of the 2016
question. Requiring exact equality of candidate and observed read support
would exclude this decoy; that is an additional restriction.
-->

---

# What if we sequence much more?

<BioFrequencies />

<!--
Continue the very same eight-read counterexample; subsequent reads are
independent uniform draws from genome A. Eight illustrative chips from each
new batch fly into their categories; the counts use the entire batch.
The blue sample frequencies fluctuate and converge to the gold true
frequencies, not necessarily monotonically. The relative likelihood of
A versus B is exactly 2 to the power count(ACC)+count(CCA)-count(AAA).
At the limit the exact probabilities, multiplied by known length eight,
give the integer read multiplicities. Population likelihood means expected
log likelihood, not an infinite product. Paper §3.
-->

---

# Infinite evidence can still be ambiguous

<BioInfiniteAmbiguity />

<!--
AACAG and AAGAC are not rotations. Both have AA, AC, CA, AG, GA once each.
This animation enumerates all five possible starts in each circle rather
than claiming the five reads were independently sampled without replacement.
Their exact distributions are equal, hence the distribution of every
finite or infinite sequence of independent reads is equal. Paper §4.
-->

---

# The real criterion: one possible spelling

<BioInfiniteCriterion />

<!--
Both examples have known length five and two-base reads. AACGT is the
only rotation class with its inventory; AACAG and AAGAC are the only
two rotation classes with theirs (exhaustively checked for these examples).
In general the correct genome is identifiable precisely when its complete
read spectrum has one circular spelling. For a singleton spectrum, wrong
ties or wins under ML have exponentially small probability as n grows.
Bridging is sufficient under the stated conditions, but not necessary.
This is not a guarantee for every finite sample. Paper §3–4.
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

<!--
Paper §7. All rates except 3/4 informative. Does not extend to arbitrary
error mechanisms or assert that the historical bridging conditions
apply directly to noisy observations.
-->

---

# Are longer noisy reads worse?

<section class="bio-split">
  <section><h3>Short read</h3><BioBases sequence="AC" :size="47"/><p>Evidence about adjacent bases.</p></section>
  <section><h3>Long read</h3><BioBases sequence="ACGT" :size="47"/><p>The same prefix, plus extra information.</p></section>
</section>

At fixed read count and error rate, longer reads retain all shorter-read information.

What matters is which positions distinguish the competing genomes, not necessarily the entire read.

<!--
Paper §7.3. Exact asymptotic strict-ML failure exponent cannot decrease
with L at fixed G, channel and read count as sampling unit. Not fixed total
sequenced bases or finite-sample ML success monotonicity. A distinguishing
d-position contrast is attenuated by |1-4e/3|^d near 75%. Conservative
full-read bound can become looser as actual information increases.
-->

---

# What this means for a sequencing lab

- More reads cannot resolve every ambiguity.
- Even with known genome length, finite samples can favor a wrong genome.
- Under a controlled error model, statistical difficulty and impossibility are different.
- Longer reads preserve shorter-read information at a fixed number of reads.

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
