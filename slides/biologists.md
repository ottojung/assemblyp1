---
theme: default
title: "How good can genome assembly be?"
info: |
  From overlap algorithms to the limits of statistical genome reconstruction.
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

# How good can genome assembly be?

### From joining reads to the limits of reconstruction

AssemblyP1 · December 6, 2026

<HomeLink label="Choose another audience" />

<!--
15–25 minutes, depending on interaction. Audience: biologists and genomicists.
Let the audience make predictions. The single circular genome, oriented,
uniform-start, known-length model is deliberate, not the complete HIV sequencing pipeline.
-->

---

# How does sequencing work?

<BioSequencing />

<!--
We sequence fragments. The genome itself is hidden.
Watch the eight-base genome being sampled. The sampled read's circular
bases fly into the observed-data pile when the magnifier exits; they
remain there as the next reads arrive. Show wraparound and repetitions.
Explain aloud that there are eight equally likely start positions, and only
the read strings (not their source locations) are given to the assembler.
Reads form one unordered cloud: placements are random and overlap is fine.
Every draw is uniform with replacement. Starting positions are not observed. Paper §1–2.
-->

---

# Our controlled experiment

<BioModelIntro />

<!--
Real sequencing has coverage bias, indels, paired-end information,
mixtures and linear genomes. We do not model these here. Throughout this
talk, genome length is supplied as part of the model.

Typical genome size is around 10,000 bases, but the genomes in this
presentation are only 8 bases long.
Typical read length is 150 bases, but in this presentation a typical
read is 3 bases long.
-->

---

# How overlap assembly works

<BioOverlap />

<!--
The cloud is a sample of actual three-base reads of the eight-base
source introduced earlier. Three selected reads move out of the cloud
and align by matching two-base ends. The result is a possible fragment,
not a claim that the complete genome is determined.
-->

---

# From overlaps to Not-So-Greedy

<BioNotSoGreedy />

<!--
Shomorony, Kim, Courtade, Tse, Bioinformatics 2016,
"Information-optimal genome assembly via sparse read-overlap graphs,"
DOI 10.1093/bioinformatics/btw450. Not-So-Greedy postpones
aggressive merges, constructs a sparse read-overlap graph and solves
a graph traversal problem under information-feasibility conditions.
It is "information-optimal" under the paper's stated guarantees,
not a universal best assembler for arbitrary reads/noise.
The eight reads shown come from the same ACGTACGA example as the earlier
sequencing slide. The seven distinct three-base read types form a
directed overlap graph with eight two-base suffix/prefix edges and a
branch at repeated ACG. This illustration is not a literal implementation
of Not-So-Greedy's sparse-graph construction; it communicates the move
from greedy joining to graph-based assembly.
-->

---

# But repeats can hide the path

<BioBridge />

<!--
The genome ACGTACGA contains the repeat ACG twice. In the read cloud, six
reads (AAC, TAC, two ACG, CGT, CGA) sit on the repeat. None is long enough
to span a repeat and both flanks, so the reads fit two different pairings
of left and right flanks. The two stackings shown, AACGT and AACGA, share
the left flank AAC and differ in the right flank. AACGT is in the genome;
AACGA is not (the true genome ACGTACGA is the only length-8 circle that
fits all the reads), but overlaps alone cannot tell them apart. A read that spans the whole
ACG repeat and its two flanks would decide between them.
-->

---

# Is the problem the algorithm—or the reads?

<section class="bio-split">
  <section>
    <BioCircle genome="ACGTTGCA" label="One genome" :length="2" />
  </section>
  <section>
    <h3>When the evidence is sufficient…</h3>
    <p>Cover the sequence.</p>
    <p>Connect the overlaps.</p>
    <p>Bridge the repeats that might confuse us.</p>
    <p><strong>Then overlap assembly can reconstruct the genome.</strong></p>
  </section>
</section>

**But if reads cannot resolve a repeat, could *any* method reconstruct the truth?**

<!--
The circle on the left illustrates the simple unique-overlap case:
its circular length-two windows are distinct, and complete length-three
reads force its spelling. Not-So-Greedy's 2016 sufficient guarantee
requires specific coverage and repeat-bridging conditions.
Do not claim every repeated region makes assembly impossible:
some repeats are bridged, while an unresolved repeat can produce
multiple candidate spellings. This question motivates looking beyond
one efficient algorithm to the best statistical decision rule.
-->

---

# The theoretical benchmark: maximum likelihood

Imagine considering **every possible genome** and choosing the one that best explains the reads. This is our theoretical benchmark.

<BioSequencing likelihood />

<!--
This is the statistical benchmark, not a claim that exhaustive search
is a practical lab assembler. With a uniform prior on fixed-length
rotation classes and zero-one reconstruction loss, an ML maximizer
minimizes prior-averaged error at each sample size; other priors lead
to MAP. Here we calculate a likelihood for one candidate.
Illustrative draws from the known candidate ACGTACGA. ACG has two
possible starts; CGT and AAC each have one. The white capsule starts with three empty circles, fills one base at a time as the lens scans, and flies intact into the probability column after the lens exits. Then highlight all matching read spans before recording the probability factor. The likelihood of the ordered observations is the product of their probabilities under this candidate,
not the probability that the candidate itself is true. For an unordered
sample the multinomial factor is candidate-independent.
-->

---

# The best story wins, on average

A theorem says that maximum likelihood is the **best possible algorithm on average**.

No other method, however clever, is right more often.

<!--
If every genome is equally likely before we sequence, the genome that
best fits the reads is the one most likely to be right, so no other
algorithm beats it on average (paper, Bayesian section).
-->

---

# A question from 2016

**If Not-So-Greedy can reconstruct the true genome, must maximum likelihood choose it too?**

<section class="bio-split">
  <section>
    <h3>Overlap assembly</h3>
    <p>The reads meet the conditions for guaranteed reconstruction.</p>
  </section>
  <section>
    <h3>Maximum likelihood</h3>
    <p>We score every candidate genome against those same reads.</p>
  </section>
</section>

<!--
Historical question raised by Shomorony, Kim, Courtade and Tse in
"Information-optimal genome assembly via sparse read-overlap graphs",
Bioinformatics 2016, DOI 10.1093/bioinformatics/btw450, Discussion.
Pause for an audience prediction before showing the counterexample.
Here the finite-sample ML rule and the overlap-based method answer
different questions. The particular same-length counterexample below
satisfies the historical structural bridging premises while a wrong
genome has higher finite-sample likelihood.
-->

---

# Let's test that prediction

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

Yet the reads satisfy the overlap-and-bridging conditions that guarantee reconstruction.

**A structural reconstruction guarantee is not a likelihood guarantee.**

<!--
Negative answer to the ordinary unconditional interpretation of the 2016
question. Requiring exact equality of candidate and observed read support
would exclude this decoy; that is an additional restriction.
-->

---

# Could more sequencing rescue maximum likelihood?

<BioFrequencies />

<!--
The source genome is unchanged from the previous counterexample.
Every read comes from a uniform random circular start. The right-hand
genome is the exact ML winner among all 8,230 rotation classes, including
the true genome; ties are displayed without implying unique recovery.
The default sample is seeded at 760532. The displayed MLE changes at
reads 2 and 24, then becomes uniquely the true genome at read 70. The
display never pretends that the empirical frequencies must already
match the population frequencies at that moment. Sequencing then
continues individually through 192 reads. After read one and read two,
there is a two-second pause each. Starting with read three, the read
flights and between-read pauses gradually accelerate into a montage.
Once all 192 reads have landed and the sample bars are close to the gold
expectations, the sample distribution holds for two more seconds before
changing to the exact limiting distribution. The zero-frequency ACA row
is omitted because it cannot be sampled from the true genome.
-->

---

# But sometimes unlimited reads are not enough

<BioInfiniteAmbiguity />

<!--
AACAG and AAGAC are not rotations. Both have AA, AC, CA, AG, GA once each.
This animation enumerates all five possible starts in each circle rather
than claiming the five reads were independently sampled without replacement.
Their exact distributions are equal, hence the distribution of every
finite or infinite sequence of independent reads is equal. A precise
criterion characterizing when genomes are distinguishable exists, but
we do not need to present it here. Paper §4.
-->

---

# What if the sequencer makes mistakes?

<BioSequencing noisy />

<!--
Use the uniform-random-replacement model. At rate q, each base is left
as it was with probability 1-q, otherwise randomly drawn from all four
letters, including the original. So the actual mismatch rate is 3q/4.
Describe the distinction between the underlying true genome and what
the magnifying glass *perceives*. A misread letter appears inside the lens
with an exclamation mark before entering the white read capsule.
The complete capsule flies into the same single unordered observed-read cloud.
Only observed read strings are available to the assembler; the positions
within the cloud are deliberately random, not sequencing coordinates.
This is the paper's forced-substitution channel with epsilon = 3q/4,
restricted to epsilon in [0,3/4]. Independent errors across bases and
reads; not indels, platform-specific errors, or unknown error rates.
-->

---

# Does maximum likelihood remain reliable with noise?

<BioNoiseSignal />

<!--
The x-axis is reads sequenced. The y-axis is the probability that the
maximum-likelihood reconstruction is uniquely the correct genome,
across repeated independent sequencing experiments.
Begin at 0%: success rises toward 100%, meaning error probability
decays exponentially. Increase the uniform-randomization slider:
at every q<1 the curve still approaches 100% exponentially, but
more slowly, requiring more reads. The default 0–200 read view
makes the chance of success at the same sequencing coverage directly
comparable as noise changes. The “Expanded view” button stretches
the horizontal axis to reveal the exponential rise at high noise,
without changing either underlying probability function.
At q=1 all genomes have identical read laws, so no unique decision is
possible. This is a deliberate schematic, not a fitted exact failure
probability or a measured simulation. For legibility, the sample
positive exponent is 0.025*(1-q)^2 per read; actual exponents depend
on genome structure and read length. A rigorous exponential upper
bound on strict maximum-likelihood failure is established for
identifiable genomes at any fixed q<1; the exact finite-sample success
curve need not be a perfect exponential or monotone at each read count.
The previous noisy sequencing slide provides the model context.
-->

---

# Noise changes difficulty, not possibility

Under independent uniform random replacement, distinguishable genomes remain distinguishable at every randomization rate below 100%.

<section class="bio-callout">More noise makes reconstruction harder. At 100% randomization, all genomic information disappears.</section>

<!--
For a single nucleotide the channel is K_q = (1-q)I + (q/4)J.
Its eigenvalues are 1 (uniform component) and 1-q (three contrast
components). For q<1 it is invertible, as is its tensor power on
whole reads. Thus distinct clean read distributions stay distinct.
At q=1 all input read distributions become uniform. Moreover for
0<=q1<=q2<1, channel q2 is channel q1 followed by additional
uniform replacement with probability (q2-q1)/(1-q1), so information
can only decrease with increasing q (data-processing inequality).
These are the paper's forced-substitution results after the parameter
change epsilon=3q/4. Neither the paper nor this idealized model
covers arbitrary error channels or platform-specific errors.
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
d-position contrast is attenuated by (1-q)^d near 100% randomization. Conservative
full-read bound can become looser as actual information increases.
-->

---

# A good assembly tells a good story

Pretend the assembly is the real genome. **How surprised would you be by the reads we got?**

<section class="bio-split">
  <section><h3>Little surprise</h3><p>The story fits the reads.</p></section>
  <section><h3>Big surprise</h3><p>The story is probably wrong.</p></section>
</section>

Likelihood is exactly this: how well the story fits, as a number.

<section class="bio-callout">The best story anyone could tell from these reads is our yardstick.</section>

<!--
Keep it intuitive. Like grading homework: does the work make sense
given what we were handed?
-->

---

# Grading is easy. Finding the best story is hard.

<section class="bio-split">
  <section><h3>Checking one story</h3><p>Compare it with the reads. Quick.</p></section>
  <section><h3>Finding the best story</h3><p>Try every possible genome. Like trying every arrangement of a huge jigsaw.</p></section>
</section>

So we can grade any assembler against the best story without ever having to find it.

<!--
Checking an answer is easy; searching for the best one is the hard part.
-->

---

# What we are building

We are developing a new assembler.

<section class="bio-split">
  <section><h3>A benchmark</h3><p>We test it against other assemblers, again and again as it develops.</p></section>
  <section><h3>A compass</h3><p>Maximum likelihood is the principled way to score assemblers. It tells us how far each one is from the best possible story, even on real samples with no answer key.</p></section>
</section>

Each improvement should bring it closer to that best story.

<!--
The assembler is in development, so there are no results to show yet. This
is where the benchmark results will go once there are some. Do not name the
assembler in the talk for now.
-->

---

# What did we discover?

- **Overlap algorithms:** powerful when reads connect the genome well enough.
- **Grading:** we can score any assembly against the best possible story, without finding it.
- **Maximum likelihood:** our theoretical benchmark—but finite reads can fool it.
- **Information limits:** more reads help only if the genomes are distinguishable.
- **Sequencing errors:** change how much evidence we need, not always what is possible.

<!--
Close the narrative loop: practical overlaps, an ideal statistical method,
the 2016 counterexample, recovery with more reads, irreducible ambiguity,
and noise. These are guarantees in an idealized known-length circular
uniform-start model, not clinical assembly guarantees. Longer reads can
supply new distinguishing information; paired ends, strand ambiguity,
coverage bias, indels and mixtures are outside this toy demonstration.
-->

---
layout: end
---

# Thank you

**[Read the paper and explore the proofs](https://ottojung.github.io/assemblyp1/)**

What assumptions would you change first for your sequencing experiments?

<HomeLink label="Choose another audience" />
