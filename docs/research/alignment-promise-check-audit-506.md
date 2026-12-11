# Independent audit of the $B=L$ alignment promise-check note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-alvaudit-20261211`. The auditor wrote neither the audited
note nor its verifier. The audited object is
`docs/research/alignment-promise-check-506.md` together with
`docs/research/verify_506_alignment_check.py` at commit `bd203f9` of
`origin/research/506-s49-alverify-20261211`. The audited branch was not
edited. This is an audit of a research note: it settles no milestone, makes
no Lean claim, supplies no estimator, and proves no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506, milestone 2; exactly
$\varepsilon=1/20$ symmetric substitution; primitive circular singleton
own-length $L$-spectrum fibre truths of unknown length $h\ge L\ge2$;
branching allowed; $n$ iid uniform-start oriented reads of common length
$L$; the estimator gets neither $h$ nor $B$; target
$N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$ and
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$ including
preprocessing and output). This audit stays on the $B=L$ branch except
where the Definition-P quantifiers force the longer-truth case.

Context notes read and used on `origin/optimal-noisy` (tip `66928c1`):
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) (R1,
(H), the alignment decoder, the $9$-mer front end, the work guard);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P with
Definition V, $X10'$);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
with [alignability-split-audit-506.md](alignability-split-audit-506.md);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md);
and [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P).

Companion finite verifier:
[verify_506_alignment_check_audit.py](verify_506_alignment_check_audit.py)
(standard library only; exact `Fraction`/integer arithmetic, independent of
the audited verifier and of every other shipped verifier). Recorded output
is in §7.

Labels: **proof** (written argument, re-derived here), **imported** (proved
in an accepted audited note), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point, evidence only),
**conjecture** (no proof).

## 0. Summary of verdicts

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | $V$ runs in $O(nL)$ at $n_2=\lceil14000L(u+1+\ln L)\rceil$, including output, and $8C_B\le14000$ | **PASS** |
| 2 | (P-complete) on $H_V=((H)\cap\mathrm{R1}\cap\{L\ge100\})\cup\{L\le9\}$ with $c_V\le2\cdot10^{12}$ | **PASS with stated repairs** (§3: use the Eulerian branch; the alignment route needs the sum hypothesis for the guard; $H_V$ is understated and should be intersected with $C_{506}$) |
| 3 | (P-sound) on the full $B=L$ class with $C_0=2\cdot10^{12}$, for every length-$L$ truth and every candidate $g$, even read-dependent | **PASS with stated repairs** for the stated $B=L$ slice (§4: the read-dependence argument is correct); **not established** for truths longer than $L$, hence not the full Definition-P clause |
| 4a | $L=200$ witness: an (H) word with two $9$-mer realization classes, so $V$ abstains | **PASS** (independently reproduced; both classes are in (H) and neither is R1) |
| 4b | Block pair refutes spectrum-only acceptance | **PASS** (same $9$-mer spectrum, primitive, non-rotations; neither R1; $\max W=18.428\ldots>3$ at $k_a=4$) |
| 4c | Flat-profile $A^{L-1}C$ refutation of cross-batch stability | **PASS with a wording repair** (§5.3: (H) flatness is proved/imported; the same-wrong-consensus occurrence is a seeded demonstration and is labelled evidence only) |
| 5 | Discharge of a piece of $X10'$, combined with the other audited $B=L$ notes | **PASS as a partial discharge**: it certifies the R1 slice of (P-complete) and the $\lvert S\rvert=L$ slice of (P-sound); $X10'$ remains **OPEN** (§6) |

Headline: the verifier $V$ and its two error claims are correct on the slice
they actually treat, and the $B=L$ soundness argument is genuinely
read-dependent-candidate-proof. The two substantive limitations are that
(P-complete) is proved through an alignment step whose work guard is not
controlled by (H) alone (though $H_V\subseteq\mathrm{R1}$, so the Eulerian
branch suffices), and that (P-sound) covers only $\lvert S\rvert=L$: truths
longer than $L$ are required by Definition P when $B>L$ and are not
covered. The finite witnesses all reproduce. No milestone is completed and
$X10'$ is not discharged.

## 1. Method

- Read the audited note and verifier at `bd203f9`, the context notes and
  their audits on `origin/optimal-noisy` at `66928c1`, and the scope lock.
- Re-derived every mathematical claim by hand: the work bound and Bernstein
  arithmetic, R1 rigidity, the (P-complete) argument, the (P-sound)
  containment and its read-dependence, the finite witnesses, and the
  $X10'$ interface.
- Wrote [verify_506_alignment_check_audit.py](verify_506_alignment_check_audit.py)
  from the definitions, importing nothing. It uses a different Eulerian
  enumerator (Hierholzer reachability pruning) from the audited one, a
  brute-force spectrum grouping for the R1 implication, and its own
  alignment decoder for the stability demonstration.
- Ran the audited verifier read-only; its recorded §8 output is reproduced
  exactly.

## 2. Claim 1: work bound, output and the Bernstein constant

**Statement.** $V$ runs in worst-case $O(nL)$ at
$n_2=\lceil14000L(u+1+\ln L)\rceil$, including output, and the front end's
Bernstein constant satisfies $8C_B\le14000$.

**Verdict: PASS.**

Re-derived. On one read the length-$k_s$ window slides in $O(L)$
($O(1)$ per window from the previous code), and the counters are at most
$nL$. The separable inversion is $k_s$ tensor passes over $4^{k_s}$ entries,
$O(k_s4^{k_s})=O(1)$ since $k_s\le9$; rounding is $O(4^{k_s})$. Comparing
$D(g)$ with $\widehat D$ costs $O(L)$ dictionary operations, the R1 scan is
$O(L)$, and writing the output (the word $g$ of length $L$ and, if a
certificate is returned, at most $L$ nonzero spectrum entries) is $O(L)$,
which is $O(nL)$ for $n\ge1$. For $n<n_2$ the verifier abstains after the
length check, in $O(L)$.

The arithmetic is exact:
$V_9=81\alpha^{18}$, $B_1=\alpha^9$,
$C_B=8V_9+\frac83B_1$, so
$$
8C_B=5184\alpha^{18}+\frac{64}{3}\alpha^9
=\frac{18283461915912414355314396727815547}{1375073038641477528782616133632}
=13296.3569\ldots\le14000 .
$$
My verifier recomputes this as an exact `Fraction` inequality, independently
of the audited script. The read count is at the competitive scale:
$14000/10^{-8}=1.4\cdot10^{12}$, and because $u+1+\ln L\le\frac54(u+\ln L)$
for $u\ge5$, $L\ge2$ (equivalent to $u+\ln L\ge4$),
$14000\cdot\frac54\cdot10^8=1.75\cdot10^{12}\le2\cdot10^{12}$.

The exact-spectrum event is the audited (C) at $t'=u+1$:
$n_2\ge14000L(t'+\ln L)$ gives all order-$\le9$ one-hot counts exact with
probability $\ge1-2^{-(u+1)}$; the contiguous $9$-mer counts are a subset of
those queries.

One display convention: the note sets $u=t+2$ with real $t$, while
Definition P uses an integer $u$. Every inequality above holds for real
$u\ge5$, so this is bookkeeping, not a gap; at integer $u$ the same
statements hold.

## 3. Claim 2: (P-complete) on $H_V$ with $c_V\le2\cdot10^{12}$

**Statement.**
$H_V=((H)\cap\mathrm{R1}\cap\{L\ge100\})\cup\{L\le9\}$,
$N_V=\lceil14000L(u+1+\ln L)\rceil\le2\cdot10^{12}N^*(L,L,2^{-u})$, and for
$S\in H_V$ the branch returns a verified rotation with probability
$\ge1-2^{-u}$.

**Verdict: PASS with stated repairs.**

The core lemma is correct: on the exact-spectrum event
$\{\widehat D=D(S)\}$, if $S$ is R1 then $V$ accepts exactly the $g\in[S]$
among candidates with $D(g)=D(S)$, because R1 implies rigidity (Theorem A of
the dispatch note, audited with a proof repair), and R1 is decided from
$\widehat D$ in $O(L)$. The scale comparison is correct:
$N_V\le1.75\cdot10^{12}N^*$ by the arithmetic of §2, and monotonicity of
$N^*$ in $B$ gives $N^*(L,L,2^{-u})\le N^*(B,L,2^{-u})$ for every $B\ge L$.

Repairs:

1. **The alignment route needs the work guard hypothesis.** The proof of
   Theorem 3.2 runs $A_{\rm al}$ on $S\in(H)\cap\mathrm{R1}$ and imports its
   correctness. Theorem A of `alignability-split-full-read-506.md` is
   proved "without the work guard, or with a guard that never fires"; with
   the guard, Corollary A′ needs the sum hypothesis
   $\sum_{d\ne0}W_d\le L/10$ to bound the abort probability (its §2.3 and the
   dispatch audit §4.2). (H) alone does **not** imply the sum hypothesis
   (the sum can be as large as $(L-1)L/10$). So the (P-complete) proof as
   written has a guard gap.
2. **The repair is that $H_V\subseteq\mathrm{R1}$.** Every primitive truth
   with $L\le9$ is R1 ($k_s=L$ and $G_L$ is a simple cycle), so
   $H_V\subseteq\mathrm{R1}$. On R1 the Eulerian branch already returns
   $[S]$ on the exact-spectrum event in $O(nL)$ with no work guard, and $V$
   then accepts it. The claim is therefore true; the proof should use the
   Eulerian branch instead of $A_{\rm al}$ (or add the sum hypothesis to
   $H_V$).
3. **$H_V$ is understated.** Since $A^{L-1}C$ is R1 and fails (H) for every
   $L\ge10$, it is outside $H_V$, yet the Eulerian branch decodes it and $V$
   accepts it. The natural home class of $V$ is $\mathrm{R1}$ (intersected
   with $C_{506}$), not just the listed set. This strengthens the claim.
4. **Primitivity.** $H_V$ should be intersected with $C_{506}$: the second
   set $\{L\le9\}$ is described as "all primitive truths", but written as all
   words.

None of these repairs changes the conclusion; 1 and 2 concern the proof
route, 3–4 the statement's precision.

## 4. Claim 3: (P-sound) with $C_0=2\cdot10^{12}$

**Statement.** For every $B=L$ class truth $S$ and every candidate $g\notin[S]$,
even read-dependent,
$\Pr[V(g,\text{reads})=\text{ACCEPT}]\le2^{-u}$ at
$n\ge C_0N^*(L,L,2^{-u})$.

**Verdict: PASS with stated repairs for the stated slice; the full
Definition-P clause is not established.**

Re-derived for $\lvert S\rvert=L$: $V$ accepts only if
$D(g)=\widehat D$ and $\mathrm{R1}(\widehat D)$. On the exact-spectrum event
$\{\widehat D=D(S)\}$, acceptance gives $D(g)=D(S)$ with $D(S)$ R1, hence $g$
is a realization of $D(S)$; by rigidity $g\in[S]$, contrary to the
hypothesis. Therefore
$\{\text{accept a wrong }g\}\subseteq\{\widehat D\ne D(S)\}$, whose
probability is at most $2^{-(u+1)}$ at $n_2$ and hence at
$n\ge C_0N^*$: since $C_0N^*\ge2\cdot10^{12}\cdot10^{-8}L(u+\ln L)
=20000L(u+\ln L)\ge14000L(u+1+\ln L)=n_2$ (using $u+\ln L\ge7/3$, true
for $u\ge5$), and the Bernstein tails decrease in $n$.

The read-dependence argument is correct. The containment is a pointwise
statement on read outcomes: whatever function produced $g$ (the reads, the
branch's coins, or both), acceptance on the exact event forces
$g\in[S]$. No independence between $g$ and the reads, and no fixedness of
$g$, is used. This is exactly the form Definition P quantifies over. My
verifier re-checks the rigidity step and the constant bookkeeping.

**Truths longer than $L$ are not covered.** Definition P's (P-sound) clause
(composition3 §3.2, quoted in the audited note's §1.3) quantifies over
*every* $B\ge L$ and *every* $S\in C_{506}$ with $\lvert S\rvert\le B$. At
$B=L$ this forces $\lvert S\rvert=L$, which is what the note proves. For
$B>L$ there are truths with $L<\lvert S\rvert\le B$. They are needed here
because the estimator does not know $B$: the schedule runs `FULLREAD`
whenever $n\ge G_=L(t_i+b)$, a gate that does not involve $B$ or $h$, and
Theorem 3.1'' applies each scheduled branch's (P-sound) at the true
$(S,B)$. The audited front end is explicitly $h=L$: `linear-time-full-read-decoder-506.md`
§1.1 uses "because the read length equals the truth length, every read is a
full noisy rotation of $S$; this is the only structural fact used below and
it is special to the $B=L$ branch", and §2.1 circularizes each read on that
basis. For $h>L$ the circularized-read estimator has total mass $L$ while
$D(S)$ has mass $h$, so it is not the $h$-edge spectrum $D(S)$; the
exact-spectrum event used in the proof is not even the right target. `full-read-blocks-506.md` states the same
boundary explicitly: "Full (P-sound) over $C_{506}$ (including
$\lvert S\rvert>L$) is open and is not claimed".

So Theorem 4.1 is a correct and complete proof of the $B=L$ slice, and it
covers length-$L$ truths even when the ceiling $B$ is larger (the threshold
$C_0N^*(B,L,2^{-u})$ is only larger). It is not the Definition-P (P-sound)
clause in full. I found no proof of the longer-truth case in the note or in
the other audited $B=L$ notes; I also found no counterexample to it: a
finite search over primitive $S$ with $\lvert S\rvert>L$ ($L=2,3$,
$\lvert S\rvert\le6$, $10620$ words) found no case where the circularized
clean-read spectrum equals an integer spectrum of a non-rotation candidate
(verifier [H]). That is evidence, not a proof of impossibility.

## 5. Claim 4: the finite witnesses

### 5.1 The $L=200$ witness

**Verdict: PASS** (independently reproduced).

My own enumerator (a different DFS with Hierholzer pruning) finds exactly
two rotation classes for the $9$-mer spectrum of the printed word, with the
search completed under the cap; the word itself is one of them. It is
primitive, and at $k_a=\lceil\ln200\rceil=6$ its exact profile has maximum
$1490197704446196904/288764149252633209=5.1606\ldots<20=L/10$, so it
satisfies (H). It is not R1, so $V$ abstains even on the correct output.
Stronger than the note states: the other realization class also satisfies
(H) (its maximum is $1180520659189323176/288764149252633209=4.0881\ldots$)
and neither class is R1. Thus the $9$-mer spectrum alone does not determine
even which (H) word is the truth, and the R1 step is exactly what makes $V$
abstain. The note claims only the exhibited instance; that is correct.

### 5.2 The block pair

**Verdict: PASS.**

For $S=A^9BA^9CA^9D$ and $S'=A^9BA^9DA^9C$ ($L=30$), I recomputed:
both primitive, $S'$ not a rotation of $S$, and the cyclic $9$-mer
multisets are identical (this is Theorem B of the audited bldecode3 note,
re-derived here). At $k_a=4$ both have maximum $W=4994/271=18.428\ldots>3=L/10$,
and neither is R1. Hence the rule "accept $g$ iff $D(g)=\widehat D$" would
accept the wrong class $[S']$ on exact reads from $S$, while $V$'s R1 step
prevents it. The $20$-class count also reproduces exactly.

### 5.3 $A^{L-1}C$ and cross-batch stability

**Verdict: PASS with a wording repair.**

For $S=A^{L-1}C$, Proposition B3 of `alignability-split-full-read-506.md`
(audited PASS) gives $W_d(S)\ge L-2k$ for every $d\ne0$, while
$W_d\le L$; for $L\ge4k$ the profile is flat within a factor $2$. My
verifier reproduces this at $L=40,60,100,200$ (at $L=200$:
$\min W=188.428\ldots$, $\max W=193.078\ldots$), together with R1 and
$\neg$(H).

Wording repair: "flat to within a factor 2, *i.e.* the decoder carries no
offset signal" overstates the imported statement. Flat within a factor $2$
means the expected weights of all shifts are comparable; it does not prove
the absence of a signal, only that no shift is separated by more than a
factor $2$. The proved statement is the factor-$2$ flatness.

The seeded demonstration **is labelled as evidence only**: §6.2 says
"Epistemic label: flatness is proved; the same-wrong-consensus occurrence
is a seeded finite demonstration, evidence only", §0 and §8 label it
likewise, and the ledger's epistemic class separates the two. I confirm the
labelling is adequate and I reproduce the phenomenon independently: with my
own decoder on $A^{59}C$ at $L=60$, $n=500$, $k=5$, $10$ of $20$ seeds
return the wrong consensus $A^{60}$. Two caveats the note does not stress:
$n=500$ is below the alignment theorem's scale $500(t+\ln L)$ at
$\delta=1/8$, and $A^{L-1}C$ fails (H); so the demonstration illustrates
systematic agreement-on-wrong, not a failure inside the promised regime.
That is enough for its stated purpose (stability detects variance, not
bias).

## 6. Claim 5: $X10'$ and the other audited $B=L$ notes

$X10'$ asks for a promise-certified branch with home class
$H_{10}=\{S\in C_{506}:\lvert S\rvert=L\}$: (P-complete) on $H_{10}$ at
$N_{10}\le c_{10}N^*$, (P-sound) over all $S\in C_{506}$ with
$\lvert S\rvert\le B$, and $O(nL)$ work with a fixed $O(nL)$ verifier.

What the audited note discharges, combined with the other audited $B=L$
notes:

- (P-complete) for the **R1 slice**: the Eulerian decoder outputs $[S]$ on
  the exact-spectrum event, and $V$ is an explicit $O(nL)$ verifier that
  accepts it. This is the first verified form for R1; the dispatch note had
  the decoder but no verifier.
- (P-sound) for $V$ on the **$\lvert S\rvert=L$ slice** with
  $C_0=2\cdot10^{12}$.
- Nothing else. (P-complete) on $(H)\setminus\mathrm{R1}$ is open: $V$
  abstains there, and the alignment branch has no verifier. The non-R1,
  non-(H) remainder is open. (P-sound) for $h>L$ is open, as §4 records.

The other audited notes do not close these: `full-read-dispatch-506.md`
gives promise-correctness on $\mathrm{R1}\cup\{L\ge100,(H)\}$ but no
verifier for the alignment output; `full-read-blocks-506.md` gives
(P-complete) on the balanced four-block class and (P-sound) only for
$\lvert S\rvert=L$, and says explicitly that $X10'$ is not discharged;
`near-periodic-final-506.md` fails (P-complete) as a Definition-P statement
(its audit: it holds only for $s\le16L-3$) and leaves (P-sound) outside the
home class open; `linear-time-full-read-decoder-506.md` gives the rigid
subclass decoder at the sharp scale; `full-read-nstar-sharp-506.md` gives
the sharp scale itself. The audited note's own sentence, "V discharges the
R1 slice of the alignment branch and leaves (H)$\setminus$R1 open", is
accurate, with the precision that the R1 slice needs no alignment. Its
$X10'$ status is correctly "not discharged"; no milestone is completed.

## 7. Finite verifier

`python3 docs/research/verify_506_alignment_check_audit.py` (standard
library only; exact arithmetic). It checks: [A] the channel constants, the
Bernstein constant $8C_B=5184\alpha^{18}+64\alpha^9/3\le14000$ as an exact
`Fraction`, the ratio $1.4\cdot10^{12}$ and $1.75\cdot10^{12}\le2\cdot10^{12}$;
[B] R1 $\Rightarrow$ one realization class by brute-force spectrum grouping
on binary $L\le9$, ternary $L\le5$ and DNA $L\le4$, plus agreement of the
audit's independent Eulerian enumerator with brute force on $244$ binary
spectra; [C] every primitive DNA word with $L\le6$ is R1 at $k=L$;
[D] the block pair has one $9$-mer spectrum, two rotation classes, fails
(H) at $k_a$, and is not R1; [E] $A^{L-1}C$ is R1, fails (H), has
$W_d\ge L-2k$ for $d\ne0$ and a profile flat within a factor $2$;
[F] the $L=200$ witness is primitive, satisfies (H), is not R1, and has
exactly two Eulerian classes, both in (H); [G] an independent seeded
alignment run on $A^{59}C$ in which $10/20$ seeds return the wrong
consensus $A^{60}$ (evidence only); [H] a finite negative search for a
longer truth $S$ ($L=2,3$, $\lvert S\rvert\le6$) whose circularized
clean-read spectrum is an integer spectrum of a non-rotation candidate
($10620$ words, none found; evidence for the unproved longer-truth case).
Recorded output 2026-12-11:

```
[ok] [A] channel mu=271/300, p0=29/300, p_ne=29/900, beta=29/813, lambda^2=196/225 (exact); 8C_B=18283461915912414355314396727815547/1375073038641477528782616133632 = 13296.3569 <= 14000 (exact); 14000/1e-8=1400000000000; 14000*(5/4)*1e8=1.750e+12 <= 2e12
[ok] [B] R1 => one rotation class by brute-force grouping (512 R1 word-incidences, binary L<=9 k=2,3; ternary L<=5; DNA L<=4); independent enumerator agrees with brute force on 244 binary spectra
[ok] [C] L<=9: every primitive DNA word is R1 at k=L (exhaustive L=2..6, 5352 words; all-L is the simple-cycle proof)
[ok] [D] block pair: primitive=True, non-rotation=True, same 9-mer spectrum=True, neither R1=True, max W at k_a=4 is 18.428 > 3.0, 20 Eulerian classes (exact=True)
[ok] [E] A^(L-1)C: R1, fails (H), W_d >= L-2k for d != 0; at L=200: R1=True, H=False, min W=188.428, max W=193.078, flat within factor 2=True (L>=4k)
[ok] [F] L=200 witness: primitive=True, max_d W_d = 1490197704446196904/288764149252633209 < 20 at k_a=6 (exact), not R1=True, 2 Eulerian 9-mer classes (exact=True), both in (H) and neither R1: V abstains on both correct outputs
[ok] [G] independent seeded run: on A^59C with 500 reads, 10/20 seeds return the wrong consensus A^60 (seeds [3, 4, 5, 6, 12]); A^60 is not a rotation of A^59C: cross-batch stability can agree on the wrong consensus (evidence)
[ok] [H] longer truths: no primitive S with |S| > L (L=2,3; |S|<=6) has a circularized clean-read spectrum equal to an integer spectrum of a non-rotation g (10620 words scanned); this is evidence for the unproved |S| > L case, not a proof
OK: all alignment-check audit verifications passed
```

The audited verifier was also rerun read-only and its recorded output
reproduced exactly. The computations are evidence for the finite instances
only; the all-parameter statements are the arguments above.

## 8. Limitations of this audit

- I did not re-prove the imported spectrum front end, the sharp $N^*$
  bounds, the alignment theorem, or Proposition B3; I re-derived the uses
  made of them and checked their constants.
- The finite checks are evidence, not proof. My independent enumerator is
  cross-checked against brute force only on small spectra.
- The longer-truth gap is identified as a quantifier gap; I neither proved
  nor refuted (P-sound) for $\lvert S\rvert>L$.
- I make no statement about $B>L$ beyond that gap, no lower bound, no Lean
  claim, and no milestone completion.

## 9. Ledger

- **Question.** Is the $B=L$ alignment promise-check note correct in
  (1) its $O(nL)$ verifier at $n_2$ including output and the Bernstein
  constant, (2) its (P-complete) claim on $H_V$ with $c_V\le2\cdot10^{12}$,
  (3) its (P-sound) claim at $C_0=2\cdot10^{12}$ including read-dependent
  candidates and truths longer than $L$, (4) its finite witnesses and the
  flat-profile/stability discussion, and (5) what it discharges of $X10'$
  together with the other audited $B=L$ notes?
- **Result.** (1) PASS: $O(nL)$, output included, $8C_B=13296.3569\ldots\le14000$
  exactly, ratio $1.75\cdot10^{12}\le2\cdot10^{12}$. (2) PASS with repairs:
  $H_V\subseteq\mathrm{R1}$, so the Eulerian branch proves (P-complete)
  without a guard; the alignment route as written needs the sum hypothesis,
  which (H) does not give; $H_V$ is understated and should be intersected
  with $C_{506}$. (3) PASS for $\lvert S\rvert=L$: the containment argument
  is valid for every candidate, including read-dependent ones, and needs no
  independence. Truths longer than $L$ are not covered, and they are
  required by Definition P when $B>L$; the front end is $h=L$-specific, so
  the full (P-sound) clause remains open. (4) All witnesses reproduce: the
  $L=200$ word is primitive, in (H), not R1, with exactly two realization
  classes (both in (H)); the block pair shares its $9$-mer spectrum across
  non-rotation classes; $A^{L-1}C$ has a factor-$2$ flat profile; the
  stability demonstration is correctly labelled evidence only. (5) The note
  discharges the R1 slice of (P-complete) with an explicit verifier and the
  $\lvert S\rvert=L$ slice of (P-sound); $X10'$ remains open.
- **Epistemic class.** Independent audit of an analytical research note:
  proof re-derivation, exact finite arithmetic, and interface/quantifier
  reconciliation. No Lean, no new estimator, no lower bound, no milestone.
- **Assumptions.** The #506 benchmark and scope lock; exactly
  $\varepsilon=1/20$; single-strand oriented reads; $h=B=L$ for the
  positive claims; Definition P with Definition V; the audited sources at
  their corrected statements.
- **Evidence.** The audited note and verifier at `bd203f9`; the context
  notes and audits on `origin/optimal-noisy`; the re-derived arguments in
  §§2–6; and [verify_506_alignment_check_audit.py](verify_506_alignment_check_audit.py)
  in §7.
- **Failed approaches.** In the audited note: proving (P-complete) through
  $A_{\rm al}$ on a class where (H) alone does not bound the guard; calling
  the factor-$2$ profile flatness "no offset signal"; treating the
  $\lvert S\rvert=L$ (P-sound) slice as the whole Definition-P clause. In
  this audit: my first stability check paired seeds at distance $100$ and
  found no agreeing pair; the same wrong consensus is common but not at
  every seed pair, so the check now counts individual seeds over $1..20$.
- **Recommended next packet.** (i) Either prove the longer-truth (P-sound)
  case, or design the `FULLREAD` branch so that its verifier cannot accept
  data inconsistent with $\lvert S\rvert=L$, or record the restriction in
  the composition interface. (ii) Extend the verified class from R1 to
  $(H)\setminus\mathrm{R1}$ (a beyond-spectrum $O(nL)$ acceptance signal),
  which is the $X10'$ (P-complete) gap. (iii) Carry the $L=200$
  non-R1 (H) witness into a read-based class test.
- **Branch and commit.** `research/506-s49-alvaudit-20261211`; this note
  and `verify_506_alignment_check_audit.py` are committed there (signed
  commits; no merge into `main`, no edit of the audited branch).
