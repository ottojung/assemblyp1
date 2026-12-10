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
Hi everyone. My name is Vitalik, and today I'd like to share something I've been studying for a while.

First, a few words about me. I'm a software developer, and I work with Dawn, Richard, Scotty, David and Matt. My specialty is everything around MiSeq data and genome assembly: I develop MiCall, the proviral pipeline, CFEIntact, and a number of our research tools.

I'm Ukrainian, and I'm very grateful that so many of you support my country during the war. Outside of work, I play pickleball, and I love board games. My favorite is Go.

So, what is this talk about? I wanted to really understand genome assembly, not just use it. So I read a lot of the literature, and along the way I found some open questions, and I wrote proofs for several of them.

The question I want to explore today is the one in the title: how good can genome assembly be? What can we learn from reads, and what can we never learn, no matter how clever the algorithm is?

I'll warn you up front: this talk is mostly theory. We'll work with small, idealized models that don't exist in the real world. But there is one very practical application, for the assembler we're building here, and I'll get to it at the end.

**Background (don't read aloud)**

15–25 minutes, depending on interaction. Audience: biologists and genomicists.
Let the audience make predictions. The single circular genome, oriented,
uniform-start, known-length model is deliberate, not the complete HIV sequencing pipeline.
-->

---

# How does sequencing work?

<BioSequencing />

<!--
Let's start with sequencing.

On the left is a genome. It's hidden: we never get to look at it directly.

What the sequencer does is copy short pieces from random places in the genome. You can see the magnifying glass picking a spot and reading three bases. These short pieces are called reads.

Each read flies over to the right and joins the pile of data. *[Let a few reads land.]*

Notice two things. First, the reads land in a random jumble. We know what each read says, but we have no idea where in the genome it came from. Second, the same piece can be read many times, and a read can even wrap around from the end of the circle back to the start.

So all we have is this pile of reads. Assembly is the problem of putting the genome back together from it.

**Background (don't read aloud)**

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
To think clearly about this, I'll use a simple, controlled model for the rest of the talk.

One: there's a single circular genome. A circle has no natural starting point, so if we rotate it, it's still the same genome. And we know how long the genome is.

Two: every read has the same length, and we always read the same strand. So, no reverse complements.

Three: every read starts at a random position, all positions are equally likely, and each read is independent of the others.

Four: for now, the sequencer makes no mistakes. We'll add errors later in the talk.

And to keep things small enough to fit on a slide: a real genome, like HIV, is around ten thousand bases, and our reads are about a hundred and fifty. Here, the genomes will be eight bases long, and the reads three bases long.

**Background (don't read aloud)**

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
So how do we usually put reads back together? With overlaps.

We start with our reads, in no particular order. We pick a few of them and bring them together. Then we slide them until their ends match. Here, the C-G at the end of one read matches the C-G at the start of the next one, and G-T matches G-T.

When two reads overlap like this, we assume they sat next to each other in the genome. So these three reads join into one longer fragment.

If we keep doing that, chaining reads together by their overlaps, we eventually rebuild the genome. That's the basic idea behind most assemblers.

**Background (don't read aloud)**

The cloud is a sample of actual three-base reads of the eight-base
source introduced earlier. Three selected reads move out of the cloud
and align by matching two-base ends. The result is a possible fragment,
not a claim that the complete genome is determined.
-->

---

# From overlaps to Not-So-Greedy

<BioNotSoGreedy />

<!--
There's a well-known algorithm that does this very carefully. It's called Not-So-Greedy, and it comes from a 2016 paper by Shomorony and colleagues.

The idea is to turn assembly into a graph problem. Each kind of read becomes a node, and we draw an arrow from one read to another whenever the end of the first matches the start of the second.

Then, to reconstruct the genome, we just walk along the arrows and write down the bases as we go.

And the nice thing is that it comes with a proof. For a given genome, Not-So-Greedy needs essentially no more reads, and no longer reads, than any algorithm would need. That's why the authors call it information-optimal.

**Background (don't read aloud)**

Check the one-sentence "information-optimal" wording against Shomorony et al. 2016 before presenting.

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
But every overlap method runs into the same problem, and that problem is repeats.

Here's our genome. Let's look for a stretch that appears twice. Here it is: A-C-G appears twice, in different surroundings.

Now we sequence it, and we get our cloud of reads.

These six reads are the ones that sit on the repeat. And here's the problem: none of them is long enough to reach all the way across it.

So when we stack them by their overlaps, we can build two different stories. One spells A-A-C-G-T, which really is in the genome. The other spells A-A-C-G-A, which is not. The local overlaps fit both equally well. Overlaps alone simply cannot tell them apart.

Now, here's something interesting. If we use all the reads together, and we remember that the genome has exactly eight bases, then only one circle fits everything, and it's the right one. So the information is there. The question is: is there a method that uses all of it?

**Background (don't read aloud)**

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
There is. It's called maximum likelihood.

The idea is simple. Imagine we could consider every possible genome. For each candidate, we ask: if this were the real genome, how likely would it be to produce exactly the reads we got? Then we pick the candidate that explains the reads best.

Let me show you how to score one candidate.

Here's a candidate genome, and the magnifier draws reads from it. For each read, we count how many places in the genome it could have started. Look at A-C-G: it appears in two places, so its probability is two out of eight. C-G-T appears only once, so its probability is one out of eight. Half as likely.

Since the reads are independent, we multiply these probabilities together. That product is the likelihood of the candidate.

The candidate with the highest likelihood wins. That's maximum likelihood, and in this talk it's our theoretical benchmark.

**Background (don't read aloud)**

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
And there's a good reason to treat it as the benchmark.

There's a theorem that says: if, before we sequence, every genome is equally likely, then maximum likelihood is the best possible method on average. No other algorithm, however clever, gets the right answer more often.

But notice the words "on average." Best on average doesn't mean right every single time. Keep that in mind, because it'll matter in a minute.

**Background (don't read aloud)**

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
So now we have two good methods. Not-So-Greedy, with its guarantee. And maximum likelihood, which is the best on average.

In that same 2016 paper, the authors asked a natural question. Suppose the reads satisfy Not-So-Greedy's conditions: every repeat is bridged, and Not-So-Greedy is guaranteed to reconstruct the true genome. Does maximum likelihood also pick the true genome?

It sounds like it should. Maximum likelihood is the stronger method, after all.

Let me ask you. Who thinks the answer is yes? Raise your hand. *[Pause.]* And who thinks no? *[Pause.]*

This is one of the questions I set out to answer. Let's find out.

**Background (don't read aloud)**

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
Here's the true genome on the left, and a competitor on the right. Both are eight bases long, and the reads are three bases long. The reads we're about to draw satisfy all of Not-So-Greedy's conditions, so Not-So-Greedy reconstructs the true genome correctly.

We draw reads from the true genome, one at a time. For each read, we count how many places it matches in each genome. The bars at the bottom show which genome the reads favor so far.

For the first reads, the true genome is ahead.

But watch the read A-A-A. In the true genome, A-A-A fits in only one place. In the competitor, it fits in two places. So every time we see A-A-A, the competitor becomes twice as likely, compared to the truth.

*[Toward the end.]* After the seventh read, it's a tie. And after the last A-A-A, the competitor is twice as likely as the true genome. The wrong genome wins.

So the answer to the 2016 question is no. Not-So-Greedy gets this genome right, and maximum likelihood gets it wrong.

Does this contradict "best on average"? No. This particular sample just happened to contain a lot of A-A-A. On average, maximum likelihood still wins. Just not on this sample.

**Background (don't read aloud)**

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
So was the problem just that we had too few reads? Let's keep sequencing the same true genome and see.

On the left is the true genome, and the bars show how often we've seen each kind of read. The blue bars are what we've observed so far. The gold marks are the frequencies we'd expect with unlimited reads. On the right is the genome that maximum likelihood currently picks, and the meter underneath shows how strongly the evidence favors the truth or its best competitor.

The first read is A-A-A. With only that read, the most likely genome is all A's. That makes sense: if all you've seen is A-A-A, a genome made only of A's explains it best.

As more reads arrive, the pick changes. The wrong genome from the previous slide keeps grabbing the lead for a while. But around read fifty-six, the true genome takes over, and it never gives the lead back. *[Let the montage run.]*

As we collect more and more reads, the blue bars line up with the gold marks, and the true genome's advantage keeps growing without limit.

And this is true in general. For a genome like this one, as we collect more reads, the chance that maximum likelihood picks the right genome goes to a hundred percent. So the counterexample really was about not having enough data.

**Background (don't read aloud)**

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
But that's not the whole story. For some genomes, no amount of sequencing is enough.

Here are two different genomes, again eight bases long, read in pieces of three. If you write out every read each of them can produce, you get exactly the same collection, with exactly the same counts.

Let's sequence one of them, just like before. Watch the meter. Early on it can lean toward some other genome, but it never moves to the truth's side. At best, it reaches a tie.

Even with unlimited reads, the true genome and its twin stay exactly tied. And this isn't a weakness of maximum likelihood. Their reads look identical, so no method can separate them.

The reason is that reads only carry local information, a few bases at a time, while the difference between these two genomes is in how the pieces are arranged around the whole circle.

**Background (don't read aloud)**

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
So far the sequencer has been perfect. Real sequencers make mistakes, so let's add errors.

In our model, every base the sequencer reads has some chance of being replaced by a random letter. The slider at the bottom sets that chance. We call it the randomization rate.

Look at the magnifying glass. Outside the glass is the real genome, and it never changes. Inside the glass is what the sequencer perceives. When the sequencer misreads a base, you see the wrong letter inside the glass, with a little warning sign, and that wrong letter goes into the read.

Everything else stays the same. We still get a pile of reads, and we still don't know where they came from.

**Background (don't read aloud)**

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
So how reliable is maximum likelihood once we add noise?

This plot answers that. Across the bottom is the number of reads. Going down is the chance that maximum likelihood picks a wrong genome. More precisely, it's a proven upper bound on that chance, averaged over all genomes of length eight. The scale is logarithmic: each step down means the error is ten times smaller.

The dashed line is the case with no noise. It goes down almost in a straight line, and on this kind of scale, a straight line means exponential decay. Every extra read cuts the chance of error by roughly the same factor. That's a very fast improvement.

Now, what do you think happens when we add noise? Say, twenty percent. *[Set 20%.]*

The curve still heads down in a straight line, just less steeply. Without noise, the bound drops below one percent after about forty reads. With twenty percent noise, it takes about a hundred and fifteen. *[Try 50%, then 90%.]* At fifty percent, around six hundred and seventy. At ninety percent, you need hundreds of thousands of reads. But it still goes down.

So noise changes how many reads you need. It doesn't change whether you eventually get the right answer. The only exception is a hundred percent, *[set 100%]* where every base is pure random noise. Then the reads carry no information at all, and no amount of data helps.

**Background (don't read aloud)**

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
Let's step back and collect what we've seen. There are three obstacles to genome assembly.

The first is information limits. Sometimes different genomes produce exactly the same reads, like our twins. More of the same reads won't help there. We need something new: longer reads, or other kinds of information.

The second is statistical uncertainty. We may have too few reads, or too much noise. That's what fooled maximum likelihood in the 2016 example. Here, more reads, or cleaner reads, do help.

The third obstacle, which we haven't talked about yet, is computational difficulty. Even if the reads contain enough information, actually finding the best reconstruction might take far too long.

That brings us to the question at the bottom: can we get something useful out of likelihood without ever finding the most likely genome?

**Background (don't read aloud)**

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
Here's the situation. On the left: finding the genome with the highest likelihood is NP-hard. That means there's no efficient method that always finds it, unless P equals NP, which almost nobody believes. So we can't simply run maximum likelihood as our assembler.

But on the right: if someone hands us one genome, computing its likelihood is easy. It's exactly what we did a few slides ago. Count where each read fits, and multiply.

So finding the best answer is hard, but grading an answer is easy. And that means we can compare assemblies even when we don't know the true genome.

**Background (don't read aloud)**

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
And this is where it comes back to our work in the lab. We're developing a new assembler.

When you develop an assembler, you need to benchmark it, again and again, as it changes. The hard part is that for real samples, we don't have an answer key. We don't know the true genome. The best we can do is assemble it, and then our confidence is only as good as the assembler we used.

Likelihood gives us a way out. We run several assemblers on the same reads, compute the likelihood of each result under the same model, and compare. The assembly that explains the reads best gets the best grade.

I want to be careful here: a higher likelihood is good evidence, not proof that an assembly is correct. But it's a principled way to compare assemblers when there's no answer key, and that's exactly what we need.

**Background (don't read aloud)**

If asked: the model has to capture real effects such as sequencing errors and coverage bias; every candidate must be scored under the same model; and assemblies of different lengths need care, because likelihood can favour a wrong length (see the paper's length-window results).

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
So, back to the question in the title: how good can genome assembly be?

Overlap methods are powerful, as long as the reads connect the genome well enough.

Likelihood lets us grade any assembly without finding the best one. Its maximum is the ideal benchmark, but a small sample can still fool it.

More reads generally help, but some genomes can never be told apart from their reads alone.

And sequencing errors make assembly harder, in the sense that we need more reads, but they don't make it impossible.

So my answer is: assembly can be as good as the information in the reads allows, and likelihood gives us a principled way to judge any assembly against that information.

**Background (don't read aloud)**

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
Thank you for listening. The paper and all the proofs are at the link on the slide, and I'm happy to take any questions.

*[If the room is quiet:]* Here's a question for you. If you could change one assumption from today's model to match your own sequencing experiments, which one would you change first?
-->
