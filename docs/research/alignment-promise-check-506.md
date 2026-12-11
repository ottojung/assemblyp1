# A promise-sound check for the B = L alignment branch (#506)

Status: **research note, unaudited**, session 49, 2026-12-11, branch
`research/506-s49-alverify-20261211`, prepared by SubQ Savant 1.4 Free
(managed agent identity, Subquadratic). No Lean, no merge, no manuscript or
slide change. This note does **not** close milestone 2.
Independently audited in `alignment-promise-check-audit-506.md`: the `O(nL)`
verifier and Bernstein constant, and the finite witnesses, PASS; (P-complete)
passes with repairs (prove it through the Eulerian branch on `H_V`, which lies in
R1, intersected with the class); (P-sound) holds for truths of length exactly `L`
at `C_0 = 2e12`, including read-dependent candidates, but truths with
`L < |S| <= B` are **not** covered, so the full Definition-P clause is not
established and `X10'` stays open.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly $\varepsilon=1/20$ symmetric
substitution). Scope lock followed: primitive circular singleton own-length
$L$-spectrum fibre truths of unknown length $h\ge L\ge2$, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, estimator gets
neither $h$ nor $B$. This note is about the $B=L$ branch ($h=L$); no selector
is supplied or claimed.

Accepted notes read and used (all on this branch at `af0df30`):
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) and its audit
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
($10^{-8}L(t+\ln L)\le N^\ast(L,L)\le15000L(t+\ln L)$; exact count recovery
(C) at $n\ge14000L(t+\ln L)$);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
and its audit (Theorems A1/A2: $O(nL)$ $9$-mer front end, rigid-subclass
decoder; Theorem B: fixed-width-spectrum obstruction);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
and its audit [alignability-split-audit-506.md](alignability-split-audit-506.md)
(alignment decoder correct on (H), $O(nL)$ under the sum hypothesis);
[full-read-dispatch-506.md](full-read-dispatch-506.md) and its audit
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md)
(R1 rigidity certificate; alignment branch promise-correct on (H) but not
P-sound with no verifier; block family $A^9BA^9CA^9D$ uncovered);
[composition2-promise-506.md](composition2-promise-506.md) and its audit
[composition2-audit-506.md](composition2-audit-506.md) (Definition P, X10');
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P itself).

Companion bounded verifier:
[`verify_506_alignment_check.py`](verify_506_alignment_check.py) (standard
library only; exact `Fraction`/integer arithmetic except where a line is
labelled numeric). Recorded output is in §8.

## 0. Result

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ for $a\ne b$,
$M=K^{-1}$, $\alpha=59/56$, $t=\log_2(1/\delta)$, $u=t+2$,
$k_s=\min(9,L)$, and $S$ is a primitive circular DNA word of length $h=L$.
(H) is the alignability promise $\max_{1\le d<L}W_d(S)\le L/10$ of the
bldecode4 note (with $k_a=\max(1,\lceil\ln L\rceil)$,
$\beta=29/813$). R1 is the rigidity certificate of the dispatch note (§3
there): every de Bruijn vertex (at width $k_s$) has at most one non-loop
out-edge. $N^\ast(L,L,\delta)$ is the sharp scale of the yardstick note.

- **Theorem 1 (a sound check; proved here, §§2–4).** There is a deterministic
  verifier $V$ taking $(L,\delta,g,Y'_1,\dots,Y'_{n_2})$ with
  $n_2=\lceil14000\,L\,(u+1+\ln L)\rceil$, running in worst-case $O(n_2L)$
  word-RAM time, such that:
  - (accept-correct) if $S$ is $9$-mer-R1 and $g\in[S]$, $V$ accepts with
    probability $\ge1-2^{-u}$;
  - (reject-wrong) for **every** $B=L$ class truth $S$ and every fixed
    $g\notin[S]$, $V$ accepts with probability $\le2^{-u}=\delta/4$.
  In Definition-P terms (§1.3): $V$ wrapped around the alignment decoder is
  (P-complete) on
  $H_V=\big((H)\cap\mathrm{R1}\cap\{L\ge100\}\big)\cup\{L\le9\}$ with
  $N_V\le2\times10^{12}N^\ast$ and (P-sound) on the **full** $B=L$ class
  with $C_0=2\times10^{12}$ (the $L\le9$ part uses the unique spectrum
  realization directly, not the alignment decoder). Thus $V$ discharges the
  R1 slice of the alignment branch and leaves (H)$\setminus$R1 open.
- **Theorem 2 (the check is incomplete on (H); proved finite here, §5).**
  $V$ abstains (rejects without error) on every non-R1 candidate, including
  correct outputs on non-R1 (H) truths. Such truths exist: §5 exhibits a
  primitive $L=200$ word satisfying (H) whose $9$-mer spectrum has exactly
  two rotation-class realizations (exact finite computation, §8). The audit's
  random-word heuristic of
  [alignability-split-full-read-506.md](alignability-split-full-read-506.md)
  §2.4 suggests such words are abundant at larger $L$; only the exhibited
  finite instance is claimed. Hence this packet delivers (a) on
  (H)$\cap$R1, not on all of (H).
- **Theorem 3 (two blind spots are unusable as sound extensions; §6).**
  (i) Accepting on $9$-mer-spectrum agreement alone is unsound: the block
  pair of Theorem B shares its $9$-mer spectrum across distinct rotation
  classes (imported). (ii) Accepting on cross-batch decoder stability
  (recompute-and-agree) is unsound as a P-certificate: on the flat-profile
  truth $A^{L-1}C$ the alignment decoder carries no offset signal (imported
  Proposition B3), and the seeded demonstration in §8 shows two independent
  batches stabilizing on the same wrong consensus $A^L$, which a stability
  rule would accept. So neither route extends $V$ to full (H) soundly.
- **Consequence for X10' (§7).** The block family
  $A^9BA^9CA^9D$ is not R1 and fails (H) at $k_a=4$ (re-derived exactly in
  §8), so $V$ abstains on it exactly as the dispatch reports it uncovered;
  $V$ handles it by certified abstention, not by decoding. What remains for
  X10' is: (P-complete) verification on (H)$\setminus$R1 (needs a
  beyond-spectrum $O(nL)$ signal; §7 records finite per-pair evidence for a
  pinning/support route and why making it uniform and linear-time is open),
  decoding the non-R1 non-(H) remainder, and (P-sound) for the other
  branches. No milestone is completed.

## 1. Setting, imports and Definition P

### 1.1 Read law and the sharp scale (imports)

$S\in\Sigma^L$ primitive circular; a read is $Y_x=S_{x+R}$ for uniform
$R\in\mathbf Z_L$, each coordinate through $K$ independently. We import:

- (C) Exact recovery: at $n\ge14000L(t'+\ln L)$ all order-$\le9$ one-hot
  counts at distinct offsets round exactly w.p. $\ge1-2^{-t'}$ (yardstick
  §4.1, audited; the $9$-mer contiguous queries used below are a subset).
  We use (C) at $t'=u+1$: $n_2=\lceil14000L(u+1+\ln L)\rceil$ gives all-exact
  w.p. $\ge1-2^{-(u+1)}$.
- R1 $\Rightarrow$ rigidity (dispatch Theorem A, audit-repaired): at most
  one non-loop out-edge per vertex implies the $k_s$-mer spectrum has a
  unique rotation-class realization. R1 is decidable from the exact
  spectrum in $O(L)$ (dispatch §3.3, audited). R0 $\subsetneq$ R1;
  $A^{L-1}C$ is R1 for all $L\ge10$ (dispatch §3.3) while failing (H)
  (bldecode4 B3, audit §2.7).
- $10^{-8}L(t+\ln L)\le N^\ast(L,L,\delta)\le15000L(t+\ln L)$ (yardstick,
  audited). With $\delta=2^{-u}$ this is $N^\ast\ge10^{-8}L(u+\ln L)$.
- Theorem B (bldecode3, audited): for $k=9$, $L=30$, the block pair
  $S=A^9BA^9CA^9D$, $S'=A^9BA^9DA^9C$ are primitive, non-rotations, with
  identical cyclic $9$-mer spectra. No spectrum-only rule is uniform.
- Proposition B3 (bldecode4, audited): for $S=A^{L-1}C$,
  $W_d(S)\ge L-2k_a$ for every $d\ne0$; the alignment vote profile is flat
  to within a factor $2$ for $L\ge4k_a$. The alignment branch has no offset
  signal there (and $S$ is R1).

### 1.2 The alignment decoder as the checked object

The checked object is the bldecode4 alignment decoder $A_{\rm al}$: index
$k_a$-windows of one reference read, vote offsets, majority consensus,
Booth canonicalization. Imported (with audit repairs): correct on (H)
($L\ge100$) at $n\ge500(t+\ln L)$ reads; $O(nL)$ time under the sum
hypothesis $\sum_{d\ne0}W_d\le L/10$ with a work guard; promise-correct
only, no verifier, P-soundness open (dispatch audit §4–5). $V$ below takes
$A_{\rm al}$'s output $g$ (or any candidate $g$) and reads, and returns
ACCEPT/ABSTAIN. Abstention is always sound; only acceptance carries an
obligation.

### 1.3 Definition P (as used here)

Per [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
§4.1: $q=(H_q,N_q,\mathrm{out}_q)$ in worst-case $O(nL)$ work is
promise-certified with $C_0\ge1$, $c_q$ if (P-complete) on $H_q$ at
$N_q\le c_qN^\ast$ returns a verified rotation w.p. $\ge1-2^{-u}$, and
(P-sound) at every $n\ge C_0N^\ast(B,L,2^{-u})$ returns a verified wrong
word w.p. $\le2^{-u}$, for all truths $|S|\le B$. Here $u\ge3$ is the
integer exponent; we fix $u=t+2\ge5$.

## 2. The verifier $V$

Input $L\ge2$, $0<\delta\le1/8$, candidate $g$, reads
$Y'_1,\dots,Y'_{n}$ with $n\ge n_2$ (else ABSTAIN immediately). Put
$u=\log_2(1/\delta)+2$, $k_s=\min(9,L)$.

1. **Structure.** If $|g|\ne L$ or $g$ is non-primitive, ABSTAIN. ($O(L)$.)
2. **Spectrum.** Run the bldecode3 front end (§2 there, imported Theorem A1
   at error $2^{-(u+1)}$): slide length-$k_s$ windows over each read
   ($O(L)$ per read), invert the separable channel by $k_s$ tensor passes
   over $4^{k_s}$ entries ($O(k_s4^{k_s})=O(1)$ since $k_s\le9$), round to
   get the estimated exact spectrum $\widehat D$. If $D(g)\ne\widehat D$
   (cyclic $k_s$-mer multisets; $D(g)$ computed directly in $O(L)$),
   ABSTAIN.
3. **Rigidity.** Test R1 on $\widehat D$ ($O(L)$ scan, dispatch §3.3). If R1
   holds, ACCEPT (certificate $(g,\widehat D)$). Else ABSTAIN
   ("uncovered").

No alignment, no guard, no second-moment estimation is performed by $V$.
All steps are deterministic given $(g,\text{reads})$.

**Work.** Step 1: $O(L)$. Step 2: $O(nL)$ counting plus $O(1)$ inversion
plus $O(4^{k_s})=O(1)$ rounding; counters hold values $\le nL$ in
$O(1)$ $\Theta(\log(nL))$-bit words. Step 3: $O(L)$ scan plus $O(L)$
comparison ($D(g)$ has $\le L$ nonzero entries). Total worst-case $O(nL)$
for every $n\ge1$; the bound is input-independent (no guard needed). For
$n<n_2$ the verifier abstains after the length check, still $O(nL+L)$.

**Remark.** $V$ runs identically on the decoder's own batch or a fresh
batch: the proofs below use only the spectrum-error event on the reads $V$
is given, never independence between $g$ and those reads. Using a fresh
batch is recommended in composition (it decouples branch errors), but is
not required for the bounds.

## 3. Accept-correct: (P-complete) on $H_V$

**Lemma 3.1.** On the spectrum-exact event $\{\widehat D=D(S)\}$, $V$
accepts every $g\in[S]$ with $S$ $9$-mer-R1, and accepts nothing else
(for any $g$).

*Proof.* If $\widehat D=D(S)$ and $S$ is R1, the R1 test passes
deterministically. $D(g)=D(S)=\widehat D$ holds for $g\in[S]$, so step 2
passes and step 3 accepts. Conversely any acceptance on this event has
$D(g)=\widehat D$ with $\widehat D$ R1-unique, hence $g$ is a realization
of $D(S)$, hence $g\in[S]$ by rigidity. ∎

**Theorem 3.2 ((P-complete)).** Let
$H_V=\big((H)\cap\mathrm{R1}\cap\{L\ge100\}\big)\cup\{S:L\le9\}$ (for
$L\le9$, $k_s=L$ and every primitive truth is R1, so the second set is all
primitive truths).
With $N_V(B,L,u)=\lceil14000L(u+1+\ln L)\rceil$ (independent of $B$),
$N_V\le2\times10^{12}N^\ast(L,L,2^{-u})$, and for $S\in H_V$ the branch
"run $A_{\rm al}$ (for $L\ge10$) or the unique spectrum realization (for
$L\le9$), then $V$" returns a verified rotation of $S$ with probability
$\ge1-2^{-u}$.

*Proof.* For $L\le9$: the $L$-mer spectrum is the rotation multiset, $G_L$
is a simple cycle, R1 holds, and on the spectrum-exact event the unique
realization is $[S]$ (Lemma 3.1). For $S\in(H)\cap\mathrm{R1}$ with $L\ge100$:
$A_{\rm al}$ at confidence $2^{-(u+1)}$ outputs $g\in[S]$ w.p.
$\ge1-2^{-(u+1)}$ (imported alignment theorem); then Lemma 3.1 gives
acceptance on the spectrum-exact event, of probability
$\ge1-2^{-(u+1)}$. Union bound: $\ge1-2^{-u}$. The scale:
$N_V=14000L(u+1+\ln L)\le14000\cdot\frac54 L(u+\ln L)
\le2\times10^{12}N^\ast$ using
$N^\ast\ge10^{-8}L(u+\ln L)$ and $14000\cdot\frac54\cdot10^8
=1.75\times10^{12}\le2\times10^{12}$. ∎

The decoder plays no role in the bound except as the source of $g$; $V$
certifies *any* candidate, which is why rejection is always safe.

## 4. Reject-wrong: (P-sound) on the full $B=L$ class

**Theorem 4.1 ((P-sound)).** For every $L\ge2$, every primitive length-$L$
$S$, every integer $u\ge3$, every $n\ge C_0N^\ast(L,L,2^{-u})$ with
$C_0=2\times10^{12}$, and every $g$ (possibly a function of the reads and
of the verifier's coins) with $g\notin[S]$:
$\Pr[V(g,\text{reads})=\text{ACCEPT}]\le2^{-u}$.

*Proof.* $V$ accepts only if $D(g)=\widehat D$ and R1$(\widehat D)$ holds.
On the spectrum-exact event $\{\widehat D=D(S)\}$, acceptance implies
$D(g)=D(S)$ with $D(S)$ R1-unique, so $g$ is a realization of $D(S)$,
hence $g\in[S]$ — contrary to hypothesis. Thus
$\{\text{accept wrong}\}\subseteq\{\widehat D\ne D(S)\}$.
At $n\ge C_0N^\ast\ge n_2$ (since $n_2\le2\times10^{12}N^\ast=C_0N^\ast$),
(C) at error $2^{-(u+1)}$ bounds the spectrum-error event by
$2^{-(u+1)}\le2^{-u}$; the Bernstein tails decrease in $n$, so the bound
holds for every larger $n$. The containment does not use that $g$ is
fixed: whatever rule produced $g$, acceptance on the exact event forces
$g\in[S]$. This is exactly the read-dependent form Definition P's
(P-sound) quantifies over. ∎

Together, Theorems 3.2+4.1 say $V$ wrapped around the decoder is a
Definition-P branch with home class $H_V$, constants
$c_V=C_0=2\times10^{12}$, error $2^{-u}$ at $u=t+2$. The acceptance region
is exactly the R1 class; §5 shows this restriction is load-bearing, not an
artefact.

## 5. The restriction is load-bearing: non-R1 (H) truths exist

$V$ abstains on every non-R1 candidate — including correct outputs on
non-R1 (H) truths. This is not a gap in Theorems 1–4; it is the precise
incompleteness of $V$, and the two obvious removals fail (§6). Existence:

**Proposition 5.1.** There are primitive words satisfying (H) whose
$9$-mer spectrum has more than one rotation-class realization. Explicitly,
the $L=200$ word $S_{200}$ printed in §8 (fixed seed) is primitive,
satisfies $\max_dW_d(S_{200})<L/10$ at $k_a=\lceil\ln L\rceil=6$, and its
cyclic $9$-mer spectrum has exactly two rotation-class realizations.

*Proof.* Finite computation in §8 (exact $W_d$ in `Fraction`s; the
Eulerian enumeration completes with two classes under the cap, so the
count is exact). The audit's random-word heuristic (alignability-split
§2.4: random words satisfy (H) once $L\gtrsim10^4$) suggests such words are
abundant at larger $L$; only the exhibited instance is claimed. ∎

On $S_{200}$, $V$ abstains even when handed the correct output: the spectrum
matches but R1 fails. Abstention is sound (no wrong certificate) but
incomplete on (H). Any sound extension accepting there must use a
beyond-spectrum signal.

## 6. Two routes that do not extend $V$ soundly

**Proposition 6.1 (spectrum agreement alone is unsound).** The block pair
$S=A^9BA^9CA^9D$, $S'=A^9BA^9DA^9C$ ($L=30$) are primitive, in distinct
rotation classes, with identical cyclic $9$-mer spectra (imported
Theorem B). A rule "accept $g$ iff $D(g)=\widehat D$" accepts the wrong
$g\in[S']$ on reads from $S$ with probability $\ge1-2^{-u}$ (whenever the
spectrum is exact). Hence spectrum agreement without a rigidity check is
not P-sound. (This is why step 3 of $V$ exists.)

**Proposition 6.2 (cross-batch stability alone is unsound as a
P-certificate).** Let $A_{\rm al}$ run on two independent batches,
outputting $g_1,g_2$, and consider "accept $g_1$ iff $g_2$ is a rotation of
$g_1$". On $S=A^{L-1}C$ the vote profile is flat to within a factor 2
(imported B3), i.e. the decoder carries no offset signal; the seeded
demonstration in §8 shows both batches stabilizing on the same wrong
consensus $A^L\notin[S]$, which the stability rule accepts. Stability
detects variance, not bias; agreement-on-wrong is probable exactly where
the decoder is systematically wrong. Hence stability is not a P-sound
certificate for the alignment branch. (Epistemic label: flatness is
proved; the same-wrong-consensus occurrence is a seeded finite
demonstration, evidence only.)

## 7. Block family, and what remains for X10'

**Block family.** $A^9BA^9CA^9D$ ($L=30$): not R1 at $k_s=9$, fails (H) at
$k_a=4$ with exact maximum $W=18.428\ldots>3$, and its $9$-mer spectrum has
exactly $20$ Eulerian rotation classes (§8, exact enumeration). $V$
therefore abstains on every block candidate, correct or not, and
contributes no wrong certificate. So $V$ *handles* the block family as the
dispatch does: certified abstention ("uncovered"), not decoding. Decoding
the block family at $O(nL)$ and the sharp sample scale remains open (it
needs arranged-block order information the $9$-mer spectrum forgets; cf.
Proposition B4 of the alignability note).

**Finite per-pair evidence (not a branch).** For a fixed pair
$(S,g\notin[S])$ a separating signal always exists at order $\le9$ in the
checked range: §8 verifies on every binary pair with primitive $S$ and
$L\le7$ that (i) a pinning set of at most $9$ columns determines $[S]$
against $g$ (worst size $6$), and (ii) some offset-tuple of size $\le9$ has
a pattern with $D(g)>0=D(S)$. These are existence statements per pair:
evidence for a future route, not a uniform $O(nL)$ test. Finding the tuple
costs $\Omega(L^8)$ search in the worst case, and estimating all tuples
costs $\Omega(L^8\cdot nL)$. Turning per-pair separation into a uniform
linear-time verifier is open.

**What remains for X10'.** (i) (P-complete) verification of alignment
outputs on (H)$\setminus$R1 (the Proposition 5.1 words): needs a
beyond-spectrum $O(nL)$ acceptance signal with a soundness proof; §6 rules
out the two obvious candidates. (ii) Decoding (hence verifying) the non-R1
non-(H) remainder including the block family. (iii) (P-sound) for the
$B>L$ branches. $V$ changes none of these except by discharging the R1
slice of X10' with explicit constants.

## 8. Finite verifier

`python3 docs/research/verify_506_alignment_check.py` (standard library
only). It checks: the exact channel constants; the Bernstein constant
$8C_B=5184\alpha^{18}+64\alpha^9/3\le14000$ as an exact `Fraction`
inequality; the competitive ratio $14000/10^{-8}=1.4\times10^{12}$;
R1 $\Rightarrow$ unique Eulerian class on all binary words ($L\le8$,
$k=2,3$, independent enumerator); $A^{L-1}C$ is R1 for $L=10..40$ with
max out-degree $L-8$ (non-loop out-degree $1$) and fails (H) at $k_a$
(hence $V$ ACCEPTs its outputs: the dispatch counterexample is verified,
not merely routed); the block word is not R1, fails (H) at $k_a=4$ with
exactly $20$ Eulerian classes (hence $V$ ABSTAINs); the $L=200$ non-R1 (H)
witness (primitivity, exact max-$W<L/10$, exactly two enumerated classes —
hence $V$ ABSTAINs on a correct (H) output, proving incompleteness on (H));
$L\le9$ primitives are R1 (checked exhaustively for $L\le6$; the all-$L$
statement is the simple-cycle proof); binary pinning-set/zero-pattern
existence ($L\le7$, per-pair evidence for §7); and a seeded stability-bias
demo on $A^{59}C$ (two batches, same wrong consensus $A^{60}$). The witness
word is:
`AGATACCTGTGACAGTCTCGCTAGGTTTAATTCCTTCAGTAGTCAAAACGATTTGGGCATAGGCCTGGGGAGAGGCGAGCTAGCTACCTGTGCCTCGAATCGTATTCCACCGCCGGCTACGGGCCTGCGTTCAAAACGACAACTATCCCGGACGGAAAAACGGGACTGAAGCGATCTTTTCCGGCCGTACACTGTGTAGT`.
Recorded output 2026-12-11:

```
[ok] channel constants: mu=271/300, p0=29/300, p_ne=29/900, beta=29/813, lambda^2=196/225 (exact)
[ok] Bernstein: 8*C_B = 18283461915912414355314396727815547/1375073038641477528782616133632 = 5184*alpha^18 + 64/3*alpha^9 <= 14000 (exact Fraction)
[ok] competitive ratio: 14000/1e-8 = 1400000000000 (exact)
[ok] R1 => one rotation class: all binary primitive R1 words, L<=8, k=2,3 (independent enumeration)
[ok] A^(L-1)C is R1 (L=10..40, max out-degree L-8) and fails (H) at k_a (exact): V ACCEPTs; L=10: R1=True, out=2, H=False; L=40: R1=True, out=32, H=False
[ok] block A^9 B A^9 C A^9 D: not R1=True, max W at k_a=4 is 18.428 > 3.0, 20 Eulerian 9-mer classes (exact=True): V ABSTAINs
[ok] L=200 witness: primitive=True, max_d W_d = 1490197704446196904/288764149252633209 < 20 at k_a=6 (exact), 2 Eulerian 9-mer classes (exact=True): V ABSTAINs on correct output
[ok] L<=9: every primitive DNA word is R1 (checked L<=6, 5352 words; k_s=L simple cycle): H_V is all truths there
[ok] binary L<=7: every non-rotation pair has a pinning set of size<=9 (19366 pairs, worst 6) (per-pair evidence)
[ok] binary L<=7, primitive S: every non-rotation (S,g) has a zero-pattern of size<=9 (19366 pairs) (per-pair evidence)
[ok] stability-bias demo: S=A^59C, two seeded batches both give AAAAAAAAAAAA...AAAAAAAAAAAA... (= A^60? True), not a rotation of S: stability-acceptance unsound (evidence)
OK: all alignment-check verifications passed
```

The computations are evidence for the finite instances only, except where a
capped enumeration exceeded the cap (then the count is exact); the
all-parameter statements are the proofs in §§2–6.

## 9. Ledger

- **Question.** At $B=L$, $\varepsilon=1/20$: is there an $O(nL)$ check on
  $n=O(L(t+\ln L))$ reads accepting the alignment decoder's output w.p.
  $\ge1-\delta$ on (H) and accepting wrong outputs w.p. $\le\delta$ for
  every $B=L$ truth (or the Definition-P form)?
- **Result.** Partial (a) with an explicit boundary: $V$ (§2) is $O(nL)$ at
  $n_2=\lceil14000L(u+1+\ln L)\rceil$, (P-complete) on
  $H_V=\big((H)\cap\mathrm{R1}\cap\{L\ge100\}\big)\cup\{L\le9\}$
  ($c_V\le2\times10^{12}$)
  and (P-sound) on the full $B=L$ class ($C_0=2\times10^{12}$). Full-(H)
  completeness is not achieved and is not achieved by the two natural
  extensions (spectrum-only: refuted by the block pair; stability:
  flat-profile bias demo). The block family is handled by certified
  abstention.
- **Epistemic class.** Analytical research note with exact finite
  verification. Theorems 3.2/4.1 and Propositions 5.1/6.1 are proved by
  hand from audited imports; Proposition 6.2 combines a proved flatness
  fact with a seeded demonstration (evidence); §7 per-pair signals are
  finite evidence for a future route, not a branch.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$; common read length $L$; $n$ iid
  uniform-start oriented single-strand reads; word-RAM with
  $\Theta(\log(nL))$-bit words; integer exponent $u=t+2\ge5$.
- **Evidence.** Proofs in §§2–6; the verifier output in §8 (exact channel
  and Bernstein arithmetic, independent Eulerian enumeration, exact
  profile bounds, routing table, pinning/zero-pattern census, seeded bias
  demo).
- **Failed approaches.** Spectrum-agreement acceptance (block pair refutes
  soundness); cross-batch stability acceptance (flat-profile systematic
  agreement-on-wrong; detects variance, not bias); alignment-majority
  acceptance outside R1 (off-promise decoder bias uncontrolled — exactly
  the open P-soundness of branch A).
- **Recommended next packet.** Either (i) find a beyond-spectrum $O(nL)$
  acceptance signal sound on (H)$\setminus$R1 (pinning/support search made
  uniform and linear-time), or (ii) prove that no $O(nL)$ sound check can be
  complete on full (H) under an explicit computational model (e.g. a
  restricted-sketch lower bound in the style of the block-histogram note),
  or (iii) audit this note and compose $V$ as the R1 slice of X10'.
- **Branch and commit.** `research/506-s49-alverify-20261211`; this note and
  `verify_506_alignment_check.py` at the commit shown by `git log -1` on
  the branch.
