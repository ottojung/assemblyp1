# Independent audit of the $B=L$ dispatch note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-bdspaudit-20261211`. The audited packet is
`docs/research/full-read-dispatch-506.md` together with
`docs/research/verify_506_full_read_dispatch.py` at commit `6ff8e42` of
`origin/research/506-s49-bldisp-20261211`. The audited branch was not edited.
This is an audit of a research note: it settles no milestone, makes no Lean
claim, and changes no goal.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506, milestone 2; exactly $\varepsilon=1/20$
symmetric substitution; primitive circular singleton own-length $L$-spectrum
fibre truths of unknown length $h\ge L\ge2$; branching allowed; $n$ iid
uniform-start oriented reads of common length $L$; the estimator gets neither
$h$ nor $B$; target $N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$ and
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$). This audit stays
on the $B=L$ branch ($h=L$), the branch the audited note treats.

Context notes read and used (not all are on this branch, so they are named in
code font): on `origin/optimal-noisy`, `linear-time-full-read-decoder-506.md`
and `linear-time-full-read-decoder-audit-506.md`,
`alignability-split-full-read-506.md` and
`alignability-split-audit-506.md`, `full-read-nstar-sharp-506.md` and
`full-read-nstar-sharp-audit-506.md`, `middle-band-certified-audit-506.md`
(Definition P), `near-periodic-full-read-506.md` and
`near-periodic-full-read-audit-506.md`; and
`composition2-promise-506.md` on
`origin/research/506-s49-compose2-20261211` at `de7dcec`. On `main` I read
the accepted `#506` notes, in particular
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md),
[separated-alignment-506.md](separated-alignment-506.md) and
[sparse-dense-audit-506.md](sparse-dense-audit-506.md), together with the
scope lock above.

Companion bounded verifier:
[verify_506_full_read_dispatch_audit.py](verify_506_full_read_dispatch_audit.py)
(standard library only; exact `Fraction`/integer arithmetic). It was written
from the definitions and does not import the audited verifier. Recorded
output is in §8.

Labels used below: **proof** (written argument, re-derived here), **imported**
(a fact proved in another accepted note), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point), **conjecture** (no
proof).

## 0. Summary of verdicts

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | Theorem A: R1 $\Rightarrow$ $k$-mer rigidity | **PASS with a stated proof repair** (§2.1: the non-loop edges are a permutation by balance; loops at a vertex are grouped cyclically) |
| 2 | R1 strictly contains out-degree 1 (R0) | **PASS** |
| 3 | $A^{L-1}C$ is R1 (and not R0) for $L\ge10$ | **PASS** (proof; verified finite here for $L=10..2000$) |
| 4 | $A^{L-2}C^2$ is R1 for $L=12..40$ | **PASS** as a finite claim (extended here to $L=10..2000$; not proved for all $L$ in the note) |
| 5 | R1 is not necessary for rigidity ($AAAAACAC$ at $k=3$) | **PASS** |
| 6 | R1 is decidable from the exact spectrum in $O(L)$, hence from the reads with error $2^{-u}$ | **PASS** |
| 7 | Theorem C: two-sided Hoeffding test and the exponent $n\lambda^4/(32k^2)\ge222u$ | **PASS** (the two sides are one-sided Hoeffding, so no factor 2; exact arithmetic rechecked) |
| 8 | Read count $n=14000L(t+2+\ln L)$ is at the competitive scale | **PASS with a stated repair**: the competitive constant ($\approx2.3\cdot10^{12}$ against $N^*\ge10^{-8}L(t+\ln L)$) is not stated |
| 9 | Worst-case $O(nL)$ work including the capped enumeration | **PASS** (the work guard enforces it; the enumeration's $O(KL^3)$ is right, but its justification "at most $O(KL)$ surviving prefixes" is wrong: it is $O(KL^2)$) |
| 10 | Routing on R1 is correct | **PASS** |
| 11 | Routing on (H) for $L\ge100$ is correct | **PASS with stated repairs** (§4.2: only if step 5 is reached; the work guard can abort; the note's "routes to A" should be "routes to E or A") |
| 12 | All primitive truths are decoded for $L\le9$ | **PASS** |
| 13 | The covered class is exactly $C_{\rm cov}=\{\mathrm{R1}\}\cup\{L\ge100,\mathrm{(H)}\}$ | **PASS with a stated repair** (§4.4: intersect with the guard-success event; for $10\le L<100$ the complement also contains non-R1 truths that satisfy (H), verified example at $L=51$) |
| 14 | $C_{\rm un}$ is nonempty and contains the block truth $A^9BA^9CA^9D$ | **PASS** for membership; **FAIL** for "18 of its 20 spectral realizations satisfy (H)" (§4.5: at the defined $k_a=4$ it is $0$ of $20$; $18$ of $20$ holds only at $k=9$) |
| 15 | The run word $A^9CA^9GA^9T$ has 20 classes, 18 in (H) | **FAIL** for the same width reason ($0$ of $20$ at $k_a$) |
| 16 | Routing table entries for the block and run words go to A | **FAIL** when the enumeration cap is $\ge20$: with the defined (H) they route to U (certified not H); they route to A only for cap $<20$ |
| 17 | $A^{10}CA^{10}C$ at $L=22$: not R1, 3 classes all failing (H), routed to U | **PASS** |
| 18 | The alignment branch is promise-correct on (H) | **PASS** (imported from the audited bldecode4 note, with its audit repairs) |
| 19 | The alignment branch is not P-sound | **PASS with a wording repair**: P-soundness is *not established* (open), not refuted; strictly the branch also returns no verified certificate, so it is not a Definition-P branch at all |
| 20 | Branch E is promise-certified | **PASS with a stated repair**: the constants $c_E$ and $C_0$ are not stated; $C_0\ge1.4\cdot10^{12}$ is needed so that $C_0N^*$ pays for the spectrum front end |
| 21 | Composition consequence (alignment branch in the promise composition) | **PASS**: consistent with `composition2-promise-506.md`, whose $X10'$ has (P-complete) proved only on subclasses and (P-sound) open |
| 22 | §7 near-periodic summary | **FAIL as a description of proved content** (the near-periodic note is now audited: selection lemma fails as stated, defect extraction fails as stated, $O(nL)$ accounting fails as written); harmless to the theorems because it is labelled unverified and unused |
| 23 | The finite verifier and its recorded output | **PASS** as shipped (I reran it: output reproduced); its routing model uses $k_s$ instead of $k_a$ inside (H) for the block/run entries, which is the source of verdicts 14–16 |

The main mathematical content survives: Theorem A is correct (one small
proof repair), Theorem C and its constants are correct, and the coverage
statement is correct modulo the guard caveat and the $L<100$ qualification.
The real failures are confined to the finite-instance straddle/routing claims
(where the note's verifier evaluates (H) at the wrong window width) and to
the near-periodic status summary.

## 1. Method

- Read the audited note and verifier at `6ff8e42`, the context notes and
  their audits on `origin/optimal-noisy`, `composition2-promise-506.md` at
  `de7dcec`, and the scope lock.
- Re-derived every mathematical claim by hand: Theorem A, the strict
  containment and the two named words, Theorem C and its exponent, the
  dispatch and coverage argument, the Definition-P discussion, and the
  composition interface.
- Wrote [verify_506_full_read_dispatch_audit.py](verify_506_full_read_dispatch_audit.py)
  independently of the audited script (a different Eulerian enumerator,
  pruned by weak connectivity instead of directed reachability), covering
  the exact constants, the exhaustive small-word R1 implication, the two
  named words, the block/run width issue, routing, $L\le9$, the Jensen
  bound, the Hoeffding exponent and the brute-force cross-check.
- Ran the audited verifier read-only; its recorded §8 output is reproduced
  exactly.

## 2. The R1 certificate (question 1)

### 2.1 Theorem A: R1 implies rigidity

**Statement.** Let $S$ be a circular word, $2\le k\le L$, and suppose every
vertex of $G(S)$ has at most one non-loop out-edge (R1, counted with
multiplicity). Then every word with the same cyclic $k$-mer multiset is a
rotation of $S$.

**Verdict: PASS with a stated proof repair.** The theorem is true; two
sentences of the written proof need repair.

Re-derived argument. $G(S)$ is Eulerian (the cyclic word $S$ is a closed walk
using every edge once), so it is strongly connected and every vertex has
equal in- and out-degree. Under R1 every vertex has at most one non-loop
out-edge, and it has at least one: if all out-edges at $v$ were loops, no edge
would leave $v$, contradicting strong connectivity (the graph has more than
one vertex because a primitive $S$ is not constant).

The audited proof then says "hence the non-loop edges form a permutation of
the vertices" without justification. The missing step: at each vertex the
loop edges contribute equally to in-degree and out-degree, and total in =
total out; hence the non-loop in-degree equals the non-loop out-degree,
which is $1$. So the non-loop edges are a permutation. Its cycles are
connected only by loops, and a loop stays at one vertex, so strong
connectivity forces one cycle through all vertices.

The second repair is in the final paragraph. The audited proof says "at the
visit of $v$ it must traverse all loop edges at $v$ before the non-loop exit
(after the exit the cycle never returns to $v$)". The non-loop cycle does
return to the starting vertex at the end of the circuit. Read the circuit
cyclically: each vertex is visited once (as tail of its non-loop edge), and
the loop edges at $v$ form one cyclic block around that visit, split between
the two ends of a linear representation only when $v$ is the start. By
Lemma 3.1 the loop label at $v=a^{k-1}$ is $a^k$, and the non-loop label is
determined by the next vertex on the forced cycle. Hence every Eulerian
circuit gives the same cyclic word. ∎

The verifier checks the conclusion exhaustively on 1140 binary primitive R1
words in the audited ranges; my independent enumerator reproduces that count
exactly and extends the check to 2188 binary/ternary words with the same
conclusion.

### 2.2 Strict containment and the two named words

- **R1 strictly contains R0.** R0 (every vertex out-degree 1) clearly implies
  R1. For $S=A^{L-1}C$ and $k_s=9$, $L\ge10$, the vertex $A^8$ has the
  $L-9$ loops $A^9$ and the one non-loop edge $A^8C$, so its out-degree is
  $L-8\ge2$: R0 fails, R1 holds. **PASS.**
- **$A^{L-1}C$ is R1 for every $L\ge10$.** The argument above covers every
  $L\ge10$ (all other vertices have out-degree 1). The note also verifies
  $L=10..40$; I verified $L=10..2000$. **PASS.**
- **$A^{L-2}C^2$ is R1 for $L=12..40$.** This is exactly what the note claims
  (finite verifier), and I confirm it; I also found it true for $L=10..2000$.
  It is **not** proved for all $L$ in the note, and the phrase "the same holds
  for $A^{L-2}C^2$" should carry that finite range. **PASS as a finite claim.**
- **R1 is not necessary.** $AAAAACAC$ at $k=3$ has a vertex with two
  non-loop out-edges (R1 fails) but its spectrum has one realization class
  (verified independently). **PASS.**

### 2.3 Decidability from the reads

From the exact $k_s$-mer spectrum, scanning its at most $L$ nonzero entries,
forming each prefix and counting non-loop edges per vertex is $O(L)$.
**PASS.** From the reads, the spectrum is exact with probability
$\ge1-2^{-u}$ at $n\ge14000L(u+\ln L)$ (imported audited front end), so the
R1 decision has error at most $2^{-u}$. **PASS with that explicit error.**
The note itself labels R1 as a promise decided from the spectrum, not read
directly; that label is accurate.

## 3. The certified non-alignability test (question 2)

### 3.1 Theorem C

Re-derived. For one read $Y$ and $g\ne0$, the two coordinates $Y_x,Y_{x+g}$
are independent noisy copies of $S_x,S_{x+g}$, so
$\Pr[Y_x\ne Y_{x+g}]=p_0+\lambda^2\mathbf 1[S_x\ne S_{x+g}]$ and
$\mathbf E h_g=p_0L+\lambda^2D_g$. Each $h_g(Y)\in[0,L]$; for
$\theta=p_0L+\lambda^2L/(8k)$ and $\varepsilon=\lambda^2L/(8k)$, one-sided
Hoeffding gives
$\Pr[\bar h_g-\mathbf E\bar h_g\le-\varepsilon]\le e^{-2n\varepsilon^2/L^2}
=e^{-n\lambda^4/(32k^2)}$ and the same for the upper side. If
$D_g\ge L/(4k)$ the mean is at least $\theta+\varepsilon$, giving the first
bound; if $D_g\le L/(8k)$ it is at most $\theta$, giving the second. This is
correct, and the one-sided forms carry **no factor 2** (the note's display is
right; a two-sided Hoeffding would have introduced one, which the error
budget cannot afford).

The Jensen step is also correct: $\beta^h$ is convex, so
$W_g=\sum_x\beta^{H_k(x,g)}\ge L\beta^{kD_g/L}$, and $D_g\le L/(4k)$ gives
$W_g\ge L\beta^{1/4}>L/10$ because $29\cdot10^4>813$. Thus
$D_g\le L/(4k)$ implies $\neg$(H). **PASS.**

### 3.2 The exponent

With $n\ge14000Lu$ and $k=k_a\le\ln L+1$,
$$
\frac{n\lambda^4}{32k^2}
\ge\frac{14000\,u\,\lambda^4}{32}\cdot\frac{L}{(\ln L+1)^2}
\ge\frac{14000\,u\,(196/225)^2}{32}\cdot\frac e4>222u,
$$
using $\min_{L\ge2}L/(\ln L+1)^2=e/4>0.67$ (the function decreases on
$(1,e)$ and increases on $(e,\infty)$). Exact rational check:
$14000(196/225)^2(67/100)/32=222.433\ldots\ge222$. **PASS.** Note that the
finite check of the minimum over integer $L$ gives $0.6812$ (at $L=3$), not
$e/4$; the real-parameter claim $e/4>0.67$ is the one used and it is a proof.

### 3.3 Read count and work

- **Read count.** $n=\lceil14000L(t+2+\ln L)\rceil$ with $u=t+2$. Since
  $t\ge3$, $t+2+\ln L\le\frac53(t+\ln L)$, so
  $n\le c\,N^*(L,L,\delta)$ with $c\approx2.34\cdot10^{12}$ using
  $N^*\ge10^{-8}L(t+\ln L)$. The note asserts the comparison but does not
  state the constant; the statement is correct. **PASS with that repair.**
- **Work.** The spectrum step, the per-read Hamming counts for the test, and
  the alignment step are each $O(nL)$; Booth is $O(L)$. The bounded
  enumeration is run under an $O(nL)$ work guard, so the worst case is
  $O(nL)$ for every $n\ge1$. **PASS.**
- One bookkeeping correction inside the enumeration. The audited note says
  $O(KL^3)$ with "at most $O(KL)$ surviving prefixes". The $O(KL^3)$ is
  right, but the surviving-prefix count is $O(KL^2)$, not $O(KL)$: the DFS
  fixes one starting edge label, and a primitive rotation class can present
  that label $m_0$ times ($m_0\le L$), so a class can contribute $Lm_0$
  prefixes. Each prefix has an $O(L)$ reachability check. The guard makes
  this moot for the time theorem, but the printed justification should be
  fixed.

## 4. Routing and the covered class (question 3)

### 4.1 The R1 branch

On the exact-spectrum event, R1 implies a unique realization class by
Theorem A, and that class is $[S]$. So R1 truths are correctly decoded by the
Euler branch with total error at most $2^{-u}$ (spectrum only). **PASS.**

### 4.2 The (H) branch, $L\ge100$

Re-derived. Suppose $S$ satisfies (H), $L\ge100$, and the spectrum is exact.

- Step 2 either routes to E (correct) or R1 fails.
- Step 3: the truth is a realization satisfying (H), so the enumeration cannot
  complete with all classes failing (H). If it completes with one class, that
  class is $[S]$ and the output is correct. So no false $\neg$(H) certificate.
- Step 4: under (H), the Jensen argument gives $D_1>L/(4k_a)$, so on the
  test's good event it does not declare $D_1\le L/(4k_a)$.
- Step 5: the audited alignment theorem applies at $n\ge500(u+\ln L)$, which
  the dispatch's $n$ dominates, and returns $[S]$ with error at most
  $2^{-u}$.

The error budget is spectrum $2^{-u}$ + test $2^{-u}$ + alignment $2^{-u}$ +
guard $2^{-u}=4\cdot2^{-u}=2^{-t}=\delta$. **PASS with repairs:**

1. The phrase "D routes S to the alignment branch" is only true when it has
   not already routed to E or output from the enumeration; the correct
   statement is "D routes S to E or A, or outputs correctly".
2. The guard caveat is real. Under (H) alone the expected matching work is
   $\mu n\sum_dW_d$, and $\sum_dW_d$ can be as large as $(L-1)L/10$, so for
   large $L$ the $1000nL$ guard can abort with high probability. The
   $O(nL)$-with-bounded-abort guarantee needs the sum hypothesis
   $\sum_{d\ne0}W_d\le L/10$ (as in the audited bldecode4 Corollary A′); the
   note says this in the bullet but not in the set $C_{\rm cov}$.
3. The note's $4\cdot2^{-u}$ already includes the guard, so it is
   $\delta$ exactly; without the guard bound it is $3\cdot2^{-u}$.

### 4.3 All truths for $L\le9$

For a primitive circular word, all $(L-1)$-mers are distinct. (If an
$(L-1)$-mer repeated at shift $d\ne0$, the word would be $d$-periodic except
possibly at one position; following the shift backwards around the residue
class forces the whole class equal, hence a period $\gcd(d,L)<L$, contrary to
primitivity.) So $G_L(S)$ is a simple cycle, R0 and R1 hold, and the exact
$L$-mer spectrum has the unique realization $[S]$ by the singleton-fibre
lemma. **PASS.** The all-$L$ argument is a proof; I also checked every
primitive DNA word for $L=2..6$ exactly.

### 4.4 The covered class

$C_{\rm cov}(L)=\{\mathrm{R1}\}\cup\{L\ge100,\mathrm{(H)}\}$ is the right union
*of the two branch guarantees*, and the note's identification of the covered
set is correct in that sense. Two qualifications:

- With the guard, the (H) part is guaranteed only on the event that the
  alignment work guard does not abort (bounded only under the sum
  hypothesis). Either intersect $C_{\rm cov}$ with that event or state the
  sum hypothesis.
- The "uncovered remainder" is not exactly $\{\text{not R1}\}\cap\{\neg
  \mathrm{(H)}\}$ as a set over all $L$. Since the alignment theorem needs
  $L\ge100$, a non-R1 truth that satisfies (H) with $10\le L<100$ is also
  uncovered. Such words exist: at $L=51$,
  $S=$`CGGACTTCATCGGTGAACGGTTACACCATACAGTGATACAGTGCCATACAA` is primitive,
  not R1 at $k_s=9$, and satisfies (H) at $k_a=4$ (verified finite). The exact
  complement is $\{\text{not R1}\}\cap(\{L<100\}\cup\{\neg\mathrm{(H)}\})$
  (modulo guard aborts). **PASS with this repair.**

### 4.5 The uncovered examples and the block truth

The block truth $A^9BA^9CA^9D$ ($L=30$) is primitive, is not R1 at $k_s=9$,
and fails (H) at $k_a=4$ (its maximum $W$ is $18.428\ldots>3$). So it is a
member of $C_{\rm un}$: **PASS**.

The supporting parenthetical is **FAIL**. The note says "18 of its 20
spectral realizations satisfy (H)". That count is at $k=9$, the spectrum
width $k_s$; at the defined alignment width $k_a=\lceil\ln30\rceil=4$ the
count is $0$ of $20$ (all $20$ realizations have maximum $W$ at least
$18.4$). The same is true of the run word $A^9CA^9GA^9T$: $20$ classes,
$18$ in (H) at $k=9$, $0$ at $k_a=4$. Consequently:

- the sentence "so the spectrum alone cannot certify $\neg$(H)" is not
  supported by these examples; at $k_a$ the spectrum *does* certify
  $\neg$(H) for them;
- with an enumeration cap $K\ge20$, the block and run words are routed to
  **U (certified not H)**, not to A. They are routed to A only for $K<20$
  (or if the guard stops the enumeration first).
- the straddle phenomenon the note describes (one spectrum consistent with
  an alignable and a non-alignable truth) may well occur elsewhere, but it is
  not exhibited by these words at the defined width.

The source of the error is the audited verifier's `is_H(S, k, beta)` calls in
its block/run and routing blocks, which pass $k=k_s=9$ (and $k=2$ for the run
words) instead of $k_a$. Incorrectly, those blocks test a different
hypothesis than the one in the note. The recorded output itself is
reproducible; the model it checks is not the dispatch.

The $A^{10}CA^{10}C$ example ($L=22$) is correct at both widths: 3 classes,
all failing (H), routed to U. **PASS.**

## 5. Promise-correct versus P-sound, and the composition (question 4)

Definition P, as repaired in `middle-band-certified-audit-506.md` §4.1, asks a
branch to be

- **(P-complete)** on its home class $H_q$, at $N_q\le c_qN^*$, returning a
  verified certificate for a rotation of $S$ with probability
  $\ge1-2^{-u}$; and
- **(P-sound)** for every $S\in C_{506}$ with $|S|\le B$ at
  $n\ge C_0N^*$, returning a verified wrong $(g,C)$ with probability
  $\le2^{-u}$.

The audited note's own §1.3 is substantially right, with one important
precision.

- **Alignment branch A.** It is promise-correct: on (H) with $L\ge100$ the
  audited alignment theorem gives $[S]$ at $n=O(t+\ln L)$ reads, hence at
  $N_A=500(u+\ln L)\le c_AN^*$ with $c_A\approx5\cdot10^8$ (using
  $N^*\ge10^{-8}L(t+\ln L)$ and $L\ge100$). **PASS** (imported, with the
  bldecode4 audit repairs).
- **P-soundness of A.** It is **not established**. Outside (H) there is no
  error bound for the consensus, and the consensus carries no verifier that
  could reject a wrong answer. The correct status word is *open*, not
  *refuted*. Strictly, because no certificate is produced, A is not a
  Definition-P branch at all: it is only promise-correct. **PASS with the
  wording repair.**
- **Branch E.** It is promise-certified on $H_E=\{\mathrm R1\}$ in the
  Definition-P sense: (P-complete) by Theorem A plus the spectrum front end,
  and (P-sound) because a wrong output needs a wrong spectrum estimate. The
  constants are missing from the note: $c_E\approx2.4\cdot10^{12}$ and
  $C_0\ge1.4\cdot10^{12}$ (so that $C_0N^*$ pays for $n=14000L(u+\ln L)$).
  **PASS with this repair.**

What this means for the composition. In `composition2-promise-506.md`
(Theorem 3.1′), $X10'$ is the full-read branch with home class
$H_{10}=\{S\in C_{506}:|S|=L\}$. It requires both clauses. The dispatch
supplies (P-complete) only on the subclass $\mathrm{R1}\cup\mathrm{(H)}$
(plus whatever the capped enumeration certifies at runtime), and (P-sound)
only for the E sub-branch. It therefore does **not** discharge $X10'$.
Moreover the selector $X3'$ accepts the first *verified* certificate from a
family of promise-certified branches; an uncertified A cannot be included
safely, and without a verifier it contributes no certificate at all. This is
exactly the "precise remaining interface gap" the note names, and it agrees
with the composition note's status table: $X10'$ (P-complete) proved on
subclasses, (P-sound) open.

## 6. The near-periodic summary (§7)

The audited note summarizes `near-periodic-full-read-506.md` as proving,
for $L\ge2000$, $p\mid L$, $p\le\sqrt{L/\ln L}$ and $r\le L/(4p)$ defects,
"a folding decoder ... returning the period word up to rotation and the
defect residues and letters". That note has since been independently audited:
the exact-word period inequalities and the residual identity pass with
repairs, but the minimal-period selection lemma **fails as stated** (explicit
in-range counterexample), defect extraction **fails as stated**, and the
$O(nL)$ cost accounting **fails as written** (repairable but not proved).
The correct summary is: the folding core is sound with repairs; selection,
defect extraction and the work bound are not established. The $r=1$ claim
"determines $[S]$" is a structural invariant, not yet an algorithmic
theorem.

This overstatement is harmless to the note's theorems: the near-periodic
branch is explicitly labelled unverified and is not counted in
$C_{\rm cov}$, and I agree with that exclusion. It should not be described as
proving the decoder until the audit's repairs are carried out.

## 7. What this audit establishes

| Claim | Status |
|---|---|
| R1 $\Rightarrow$ rigidity (Theorem A) | **proof** here (with the two repairs) |
| $R0\subsetneq R1$; $A^{L-1}C$ is R1 for $L\ge10$ | **proof**; finite check here to $L=2000$ |
| $A^{L-2}C^2$ is R1 | **verified finite** $L=10..2000$ (note: $12..40$) |
| R1 decidable in $O(L)$; error $2^{-u}$ from reads | **proof** |
| Theorem C, exponent $\ge222u$ | **proof**; exact arithmetic verified |
| Coverage of $\mathrm{R1}\cup\mathrm{(H)}$ at $O(nL)$ | **proof** with guard caveat and $L<100$ qualification |
| All truths $L\le9$ | **proof**; finite check $L\le6$ |
| Alignment branch promise-correct on (H) | **imported** audited |
| Alignment branch P-sound | **open**, not established (note says "not P-sound") |
| Dispatch discharges $X10'$ of the composition | **no** |
| Block/run straddle counts at $k_a$ | **refuted finite** (0/20, not 18/20) |
| Near-periodic branch | **unverified/partly refuted draft**, not counted |

No lower bound, no milestone completion, and no $B>L$ statement is claimed
or established here.

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_dispatch_audit.py` (standard
library only, independent of the audited script). Recorded output
2026-12-11:

```
[ok] channel constants: mu=271/300 p0=29/300 p_ne=29/900 beta=29/813 lambda^2=196/225 (exact)
[ok] Lemma 3.1: a k-mer is a loop iff it is a^k (binary k=2..5)
[ok] R1 => one rotation class on 2188 exhaustive small words (binary k=2..4, ternary k=2..3)
[ok] the audited census 1140 binary primitive R1 words is reproduced
[ok] A^(L-1)C and A^(L-2)C^2 are R1 for L=10..2000 (audit note: 12..40); A^(L-1)C is not R0 with max out-degree L-8; both fail (H)
[ok] AAAAACAC is rigid but not R1 (R1 is sufficient, not necessary)
[ok] block A^9 B A^9 C A^9 D: not R1, not (H) at k_a=4; 20 classes; 18/20 in (H) only at k=9, 0/20 at k_a
[ok] run A^9 C A^9 G A^9 T: not R1, not (H) at k_a=4; 20 classes; 18/20 in (H) only at k=9, 0/20 at k_a
[ok] block/run route to U (certified not H) for cap>=20, to A only for cap<20; the audited table prints A using k=9 in (H)
[ok] A^10 C A^10 C (L=22): not R1, not (H), 3 classes all failing (H)
[ok] L<=9: every primitive truth is R0 (all 5352 DNA words L=2..6; the all-L argument is a proof)
[ok] L=51 example: primitive, not R1, satisfies (H), so it is uncovered but is not in the note's C_un={not R1 and not (H)}
[ok] Jensen: W_g >= L beta^(k D_g/L) on the named words, all shifts
[ok] Hoeffding exponent 14000 (196/225)^2 (67/100)/32 = 222.433 >= 222; min L/(ln L+1)^2 = 0.6812 > 0.67; 8 C_B = 13296.3569 <= 14000
[ok] independent Eulerian enumeration agrees with brute force on 1434 small spectra (the audited count)
OK: all full-read dispatch audit checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs in §§2–5.

## 9. Limitations of this audit

- I did not re-prove the imported spectrum front end, the sharp $N^*$ bounds,
  or the alignment theorem; I re-derived the uses made of them and checked
  their constants.
- The finite checks are evidence, not proof; no simulation of the full noisy
  dispatch is offered beyond the audited note's own seeded run.
- I make no statement about $B>L$, a length selector, the double-strand read
  model, or milestone completion.
- The block/run width finding refutes a narrative claim and a routing-table
  entry, not the coverage theorem: those words remain in $C_{\rm un}$.
- P-soundness of the alignment branch is judged not established, not false; I
  found no counterexample to it.

## 10. Ledger

- **Question.** Is the $B=L$ dispatch note correct in (1) the R1 rigidity
  certificate and its containment/instances/decidability, (2) the Hoeffding
  non-alignability test, its exponent, read count and $O(nL)$ work, (3) the
  routing on R1 and (H), the $L\le9$ coverage and the uncovered class
  including the block truth, and (4) the promise-correct versus P-sound
  status of the alignment branch and its composition consequence?
- **Result.** Mostly yes with repairs. Theorem A is true (balance/permutation
  and cyclic loop grouping repairs); R1 strictly contains R0 and holds for
  $A^{L-1}C$ for all $L\ge10$ and for $A^{L-2}C^2$ on the claimed finite
  range (extended here); Theorem C and the exponent $\ge222u$ are correct
  with one-sided Hoeffding; the dispatch covers R1 and (H) at $O(nL)$ modulo
  the guard caveat and the $L<100$ qualification. The block/run straddle
  counts (18/20) are at $k_s=9$, not at the defined $k_a$; at $k_a$ all 20
  realizations fail (H), so those words route to U for cap $\ge20$, not A.
  The alignment branch is promise-correct on (H) but its P-soundness is
  open and it has no verifier, so the dispatch does not discharge $X10'$ of
  the promise composition. The near-periodic summary overstates an audited
  draft.
- **Epistemic class.** Analytical audit of a research note (re-derivation),
  with exact bounded computations as supplementary evidence; no Lean, no
  formalization.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$; common read length $L$; $n$ iid
  uniform-start oriented single-strand reads; word-RAM with
  $\Omega(\log n)$-bit words; (H) or the sum hypothesis where stated.
- **Evidence.** Re-derived proofs in §§2–5; the independent verifier's exact
  checks in §8; the audited note's verifier rerun read-only and reproduced.
- **Failed approaches.** In the audited note: the "18/20 realizations satisfy
  (H)" straddle, which evaluates (H) at the spectrum width instead of the
  alignment width; the claim that the block/run words are routed to A; the
  unqualified exact complement; and the summary of the near-periodic draft.
  In this audit: my first independent Eulerian enumerator had a vertex/edge
  bookkeeping bug (it passed the edge label where the current vertex was
  expected) which briefly suggested R1 failed on $AAC$; the corrected
  enumerator agrees with the audited one on the 1140 census and the 1434
  brute-force spectra.
- **Recommended next packet.** (i) Give the alignment branch a verifier and
  prove P-soundness, or prove a separation bound outside (H) at the
  competitive sample size; this is the $X10'$ (P-sound) gap. (ii) Decide the
  block/run family with a read-based class test, since the spectrum at $k_a$
  already certifies non-alignability for those examples. (iii) Find an
  $O(L)$-time rigidity decision beyond R1 and the capped enumeration.
  (iv) If the near-periodic route is to be used, first carry out the
  near-periodic audit's repairs.
- **Branch and commit.** `research/506-s49-bdspaudit-20261211`; this note and
  `verify_506_full_read_dispatch_audit.py` at the commit shown by
  `git log -1` on the branch.
