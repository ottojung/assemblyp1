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

<p class="bio-cover-date">December 6, 2026</p>

<HomeLink label="Choose another audience" />

<!--
SAY:
Hi, I'm Vitalik. I work with [team names] on everything around MiSeq and assembly: MiCall, the proviral pipeline, CFEIntact and the lab's research tools. (One line each: Ukrainian, thanks for the support; pickleball; Go.)
To really learn genome assembly, I read the literature and wrote proofs for open questions I found there.
Today's question is the title: how good can genome assembly be?
This talk is mostly theory, with idealized models, but there is one practical use, and I'll show it at the end.

DETAILS:
15–25 minutes, depending on interaction. Audience: biologists and genomicists.
Let the audience make predictions. The single circular genome, oriented,
uniform-start, known-length model is deliberate, not the complete HIV sequencing pipeline.
-->

---

# How does sequencing work?

<BioSequencing />

<!--
SAY:
Sequencing copies many short fragments, called reads, from random places in the genome.
The key point: we get the reads, but not where they came from. Assembly means putting them back together.

DETAILS:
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
SAY:
A toy model, so we can see everything at once.
One circular genome: rotations are the same genome. All reads have the same length, forward strand only, start positions uniformly random. No sequencing errors until later.
Real genomes are about 10,000 bases and reads about 150. Here: 8 bases and 3.

DETAILS:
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
SAY:
The standard approach: find reads whose ends overlap, assume they sit next to each other, and keep chaining them until we run out of reads.

DETAILS:
The cloud is a sample of actual three-base reads of the eight-base
source introduced earlier. Three selected reads move out of the cloud
and align by matching two-base ends. The result is a possible fragment,
not a claim that the complete genome is determined.
-->

---

# From overlaps to Not-So-Greedy

<BioNotSoGreedy />

<!--
SAY:
Not-So-Greedy (Shomorony et al., 2016) turns this into a graph: reads are nodes, overlaps are arrows. Walk the arrows and spell the genome along the way.
It is "information-optimal": in their model it reconstructs the genome whenever the reads would let any algorithm do so. (Check this one-sentence wording against the paper; otherwise just say "provably optimal under its conditions".)

DETAILS:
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
SAY:
ACG appears twice. No read spans a whole copy plus both sides, so the overlaps fit two stackings: AACGT, which is in the genome, and AACGA, which is not.
Overlaps alone cannot tell them apart. But all the reads together, plus knowing the genome has 8 bases, can: ACGTACGA is the only 8-base circle that fits.
So is there a method that uses all of that evidence?

DETAILS:
The genome ACGTACGA contains the repeat ACG twice. In the read cloud, six
reads (AAC, TAC, two ACG, CGT, CGA) sit on the repeat. None is long enough
to span a repeat and both flanks, so the reads fit two different pairings
of left and right flanks. The two stackings shown, AACGT and AACGA, share
the left flank AAC and differ in the right flank. AACGT is in the genome;
AACGA is not (the true genome ACGTACGA is the only length-8 circle that
fits all the reads), but the selected local overlaps cannot tell them apart.
A read that spans the whole ACG repeat and its two flanks would decide
between these local pairings.

Explain aloud: with sufficient coverage and the required repeat bridging,
Not-So-Greedy has a reconstruction guarantee under its stated conditions.
Not every unbridged repeat makes the entire genome ambiguous: other reads
or the known genome length can sometimes rule out a local alternative,
as in this example. Ask whether a method using all the reads together
can do better when the local overlaps are inconclusive. This motivates
the maximum-likelihood benchmark on the next slide.
-->

---

# The theoretical benchmark: maximum likelihood

<BioSequencing likelihood />

<!--
SAY:
Imagine scoring every possible genome by how well it explains the reads.
For one candidate: a read's probability is the number of places it can start, out of 8. ACG fits two places, so 2/8; CGT fits one, so 1/8.
Multiply across all reads. The genome with the highest product wins. That is maximum likelihood.

DETAILS:
Imagine considering every possible genome and choosing the one that best explains the reads. This is our theoretical benchmark.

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
SAY:
There's a theorem: if every genome is equally likely before we sequence, maximum likelihood is right more often than any other method.
On average, not on every sample. Keep that in mind for the next few slides.

DETAILS:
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
SAY:
The Not-So-Greedy authors asked: whenever Not-So-Greedy is guaranteed to succeed, meaning every repeat is bridged, must maximum likelihood pick the true genome too?
Ask the room: who thinks yes? Hands up. Then show the answer.

DETAILS:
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

<BioLikelihood />

<!--
SAY:
True genome on the left, a competitor on the right. Both 8 bases, reads of length 3. These reads satisfy Not-So-Greedy's conditions.
The true genome leads, until the AAA reads arrive. AAA fits two places in the competitor but only one in the truth, so each AAA doubles the competitor's odds. It ends 2 to 1 for the wrong genome.
So the answer is no. This doesn't contradict "best on average": this particular sample just happened to over-represent AAA.

DETAILS:
Both candidates have eight bases. Every read has length three.

Paper §3 same-length oriented historical counterexample. Draw six reads into the center,
one of each truth type. The final two AAA reads tilt the result. The final
ratio is exactly 2. All truth read types are observed; historical matched-string
coverage and bridging hold. The competitor has an unobserved ACA window.
The exact ratio and historical predicate are kernel-checked.

The wrong genome wins: the competing genome assigns twice as much
probability to these reads (2x), yet the reads satisfy the
overlap-and-bridging conditions that guarantee reconstruction. A structural
reconstruction guarantee is not a likelihood guarantee.
Negative answer to the ordinary unconditional interpretation of the 2016
question. Requiring exact equality of candidate and observed read support
would exclude this decoy; that is an additional restriction.
-->

---

# Could more sequencing rescue maximum likelihood?

<BioFrequencies />

<!--
SAY:
Was it just too few reads? Here we keep sequencing the same genome.
Left: observed read frequencies against the expected ones (gold marks). Right: the current most likely genome.
The first read is AAA, so the best guess is all A's. The wrong genome keeps retaking the lead for a while, then the true genome wins for good.
As the number of reads grows, the chance that maximum likelihood is right goes to 100%, whenever the genome can be told apart from every other one.

DETAILS:
The source genome is unchanged from the previous counterexample.
Every read comes from a uniform random circular start. The right-hand
genome is the exact ML winner among all 8,230 rotation classes, including
the true genome; ties are displayed without implying unique recovery.
The sample is fixed (seed 12513), so the slide plays identically every time; it
draws AAA a little more often than average. The first read is AAA (most likely genome: all A's). The competitor AAAACACC then keeps retaking
the lead, and the true genome becomes the unique winner for good at read 56. The
display never pretends that the empirical frequencies must already
match the population frequencies at that moment. The signed meter is
log2(likelihood of truth / likelihood of strongest nonrotation), not
the score difference between the two top candidates if neither is true.
The display translates the signed logarithm into an ordinary likelihood
ratio, naming the favored genome: 2× as likely means that candidate
assigns twice the probability to the observed reads. The center is a tie.
It updates only when a read lands. The fixed signed scale maps the
log2 likelihood ratio a to a/(4+|a|), approaching ±1 only at infinite
evidence. A 16-fold ratio is halfway from the tie to its favored edge;
the printed likelihood ratio remains uncompressed. In this
fixed sample the advantage is -3 bits after one read, 0 at read 55,
+1 at read 56, and +40 at read 192. These are log-likelihood ratios,
not posterior probabilities. For the unique true read law in this
example, the normalized log-likelihood margin converges almost surely
to a positive minimum KL divergence over the finite competitor family
(here 3/8 bits per read). Thus the cumulative margin diverges to positive
infinity, which the exact-distribution limit labels “Unbounded advantage.”
Sequencing then continues individually through 192 reads. After read one and read two,
there is a two-second pause each. Starting with read three, the read
flights and between-read pauses gradually accelerate into a montage.
Once all 192 reads have landed and the sample bars are close to the gold
expectations, the sample distribution holds for two more seconds before
changing to the exact limiting distribution, which remains visible until
Reset is pressed. The zero-frequency ACA row
is omitted because it cannot be sampled from the true genome.
-->

---

# But sometimes unlimited reads are not enough

<BioInfiniteAmbiguity />

<!--
SAY:
But not always. Here reads are 2 bases long. AACAG and AAGAC are different genomes: the C and the G swap places. Yet they produce exactly the same reads, with the same frequencies.
No number of reads separates them, for any method. The reads only carry local information, and the difference is global.

DETAILS:
Reuse the preceding read-by-read animation, now with
two nonrotational eight-base genomes AAACAACC and AAACCAAC and the same
read length of three. Their circular three-read multiplicities are
identical: AAC and CAA occur twice; AAA, ACA, ACC and CCA occur once.
The exact limiting frequencies are therefore identical for both genomes.
Both maximize population likelihood (by the nonnegativity of KL divergence),
and every finite sample has the same likelihood under these two genomes.
The true genome and its indistinguishable twin always tie, but early
finite samples can favor some other genome even more. The displayed
winner and margin are computed over all 8,230 rotation classes.
The meter can go negative but never positive; it reaches zero in the
exact limit. The same 192 independent draws are generated with seed
12513, but the initial two-second holds are skipped. The final distribution
remains visible until Reset is pressed. More sequencing
cannot distinguish these two genomes. Paper §4.
-->

---

# What if the sequencer makes mistakes?

<BioSequencing noisy />

<!--
SAY:
Now add errors: each base has some chance of being replaced by a random letter.
The magnifier shows what the sequencer perceives. The genome itself never changes. Everything else stays the same.

DETAILS:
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
SAY:
Across: number of reads. Down the side: a guaranteed upper bound on the chance that maximum likelihood picks a wrong genome, averaged over all 8-base genomes. Log scale: each step down is ten times less error.
With no noise the error falls exponentially: each extra read cuts it by about the same factor, which is a straight line on this scale.
Ask: what happens at 20% noise? Still exponential, just slower: about 115 reads to reach 1% instead of 42. At 50%, about 670. At 90%, hundreds of thousands.
So noise changes how many reads you need, not whether you eventually succeed, until 100%, where every read is pure noise and no amount of data helps.

DETAILS:
The x-axis is reads sequenced. The vertical axis is the logarithmic
upper bound on reconstruction error, averaged over all length-eight
genomes. The error event is a distinguishable candidate tying or beating
the true genome; genomes with the same clean read law are valid ties.
Every downward grid step means a tenfold reduction in the error bound.
A straight descending line on this scale is exponential decay. The
finite-family average is a mixture of rates and is not exactly a single
exponential; the eventual tail is governed by the hardest alternatives.
Start with 20% randomization to compare it with the clean curve.
The bound reaches 1% at 42 reads without noise, 115 at 20%, 670 at 50%,
and about 670,000 at 90%. Exponential convergence does not imply a
large exponent; very high noise can make the convergence extremely slow.
The plotted values are bounds, not observed error rates.

For q<1, independent uniform randomization preserves the distinctness of
clean read laws. For each truth law p, sum rho(p_q,d_q)^n over the other
distinct clean read laws d, using their noisy Hellinger affinities rho.
The union bound gives success >= max(0,1-sum). This is the finite-family
Hellinger likelihood bound applied to one representative per read law.
The curves average over all 4^8 length-eight genome strings (read length 3),
weighting rotation classes by orbit size. The 8,230 rotation classes
have 7,756 distinct read laws. The guarantee tends to 100% for every
q<1, with a slower convergence at higher randomization.
At q=1 every noisy law is identical: all clean-law classes tie, so
the strict correct-class guarantee is zero. This is not a claim that
random guessing has zero probability of success.
The fixed view compares equal coverage over 238 reads, the clean
curve’s first tabulated 0.01% error threshold; expanded view extends the
axis exactly to the first tabulated count with an error bound at or
below 0.01% for the selected noise level. At 100% randomization no
such count exists, so the expanded axis uses a fallback range.
Curves stop at the visible floor; this is
not a plateau. The table is theoretical numerical evaluation, not
simulation; plotted lines connect tabulated upper bounds as a visual
guide, and do not assert interpolated guarantees. See scripts/gen-noise-bound-table.mjs.
-->

---

# Three obstacles to genome assembly

<section class="assembly-obstacles">
  <section class="obstacle-head"><span>Obstacle</span><span>What is the problem?</span><span>What can help?</span></section>
  <section class="obstacle-row">
    <strong>Information limits</strong>
    <span>Different genomes produce identical read distributions.</span>
    <span>Longer reads or new information.</span>
  </section>
  <section class="obstacle-row">
    <strong>Statistical uncertainty</strong>
    <span>Too few reads, or too much noise.</span>
    <span>More reads or less noise.</span>
  </section>
  <section class="obstacle-row computational">
    <strong>Computational difficulty</strong>
    <span>Finding the best reconstruction can be too expensive.</span>
    <span>Better algorithms.</span>
  </section>
</section>

<section class="obstacle-question">Can we reconstruct reliably without finding the most likely genome?</section>

<!--
SAY:
So far we've met two obstacles, and there's a third.
Information limits: different genomes give identical reads, so more of the same reads won't help. You need longer reads or other information.
Statistical uncertainty: too few reads or too much noise. More reads fix it.
Computational difficulty: even with enough information, finding the best genome can be too expensive.
Which raises the question at the bottom: can we use likelihood without finding the best genome?

DETAILS:
The first two obstacles were the subject of the preceding experiments.
For identical read distributions, no amount of the same kind of data
can distinguish the genomes; longer reads or independent information
may change that. For distinguishable candidates, collecting more
independent reads reduces statistical uncertainty. Even if
the data contain enough information, optimizing likelihood exactly
can be computationally difficult. This third obstacle motivates the
next part of the talk; do not confuse statistical reliability with
exact finite-sample optimization.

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

# What can we use maximum likelihood for?

<section class="ml-cost-grid">
  <section class="ml-cost-panel ml-hard">
    <span class="ml-use-status">NP-hard</span>
    <h3>Reconstructing the genome</h3>
    <p>Finding the genome with the highest likelihood.</p>
    <span class="ml-use-detail">No efficient general solution unless P = NP.</span>
  </section>
  <section class="ml-cost-panel ml-easy">
    <span class="ml-use-status">Efficient</span>
    <h3>Grading an assembly</h3>
    <p>Calculating the likelihood of a given genome.</p>
    <span class="ml-use-detail">Only one candidate to evaluate.</span>
  </section>
</section>

<section class="ml-grade-complexity">We can compare assemblies even when the true genome is unknown.</section>

<!--
SAY:
Finding the genome with the highest likelihood is NP-hard: no efficient method always does it, unless P = NP.
But computing the likelihood of one given genome is easy.
So we can't easily find the best answer, but we can grade any answer, even when the true genome is unknown.

DETAILS:
Distinguish exact maximum-likelihood optimization from evaluation of
the likelihood objective. The algorithmic-hardness theorem establishes
worst-case NP-hardness in the known-length circular model with
equal-length reads and variable read length, even without sequencing
errors. Unless P=NP there is no polynomial-time algorithm that always
returns an exact maximizer. Heuristic likelihood-based assemblers and
efficient solutions on restricted instances remain possible.
The reduction is a paper proof with partially kernel-checked components.

For a given genome, count possible circular start positions of each
observed read, divide by genome length and multiply the probabilities.
With substitution noise, sum conditional probabilities over possible
starts instead. This takes polynomial time under our model and needs
neither the true genome nor the maximizing genome. In practice one can
work in log-likelihoods. Compare candidates using the same data and
sampling/error model. Higher likelihood is a better fit under that
model, not a guarantee of correctness or a distance from the optimum.
The earlier uniform-prior Bayes-optimality theorem motivates using
this objective as a grade.
-->

---

# What we are building

We are developing a new assembler.

<section class="bio-split">
  <section><h3>A benchmark</h3><p>We test it against other assemblers, again and again as it develops.</p></section>
  <section><h3>A compass</h3><p>Likelihood gives us a principled way to compare candidate assemblies, even on real samples with no answer key.</p></section>
</section>

A higher likelihood is useful evidence, not proof of a correct assembly.

<!--
SAY:
This is where it meets our lab work. We're developing a new assembler, and to benchmark it we need to grade assemblies without an answer key.
We run several assemblers on the same reads, compute the likelihood of each result under the same model, and compare.
A higher likelihood is good evidence, not proof of a correct assembly.
If asked: the model has to capture real effects (sequencing errors, coverage bias), every candidate must be scored under the same model, and assemblies of different lengths need care, because likelihood can favour a wrong length (see the paper's length-window results).

DETAILS:
The assembler is in development, so there are no results to show yet. This
is where the benchmark results will go once there are some. Do not name the
assembler in the talk for now.
-->

---

# What did we discover?

- **Overlap algorithms:** powerful when reads connect the genome well enough.
- **Likelihood:** grades any assembly without finding the optimum. Its maximum is the ideal benchmark, but finite reads can fool it.
- **Information limits:** more reads generally help, but some genomes can never be told apart.
- **Sequencing errors:** don't change the asymptotics, but they make sequencing harder.

<!--
SAY:
Back to the title question, how good can assembly be:
overlap methods work when reads connect the genome; likelihood grades any assembly, and its maximum is the ideal benchmark, though a finite sample can fool it; more reads help, but some genomes can never be told apart; and noise makes assembly slower, not impossible.

DETAILS:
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

<!--
SAY:
Thank you. The paper and the proofs are at the link. I'm happy to take questions.
If the room is quiet, use the question on the slide: which assumption would you change first for your own sequencing experiments?
-->
