# Independent audit of the near-periodic band-2 note (#506 milestone 2, $B=L$ slice)

Status: **independent audit, PASS with minor observations and two
repairable proof omissions; no FAIL of a claimed result.** Audited:
`docs/research/near-periodic-band2-506.md` and
`docs/research/verify_506_near_periodic_band2.py` on
`origin/research/506-s49-npband2-20261212` at `72ba529` (commits
`90c1169` and `72ba529` on `021ff06`). The base note
`docs/research/near-periodic-band-506.md` at `021ff06` and its audit
`docs/research/near-periodic-band-audit-506.md` at `9a30a31` were read
as the direct context; the other accepted near-periodic notes were read
at their audited statements. Audit branch
`research/506-s49-npb2audit-20261212`, based on the newest
`origin/optimal-noisy` at `208f4e8`. The auditor did not write the
audited note. No Lean, no manuscript change, no edit of the audited
branch. Exactly $\varepsilon=1/20$.

Companion exact verifier:
[`verify_506_near_periodic_band2_audit.py`](verify_506_near_periodic_band2_audit.py)
(standard library only; integers and `Fraction`; no floats, no Monte
Carlo; it does not import the audited verifier).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$,
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$ including
preprocessing and output).

Delta audited: relative to `021ff06` the branch adds exactly the note
and its verifier (577 + 425 lines); relative to the merge base
`bb8baed` it also carries `021ff06`'s base note and verifier. At the
fetched tip `208f4e8` the base band note is *not* present, so the
packet's premise that `021ff06` is already on `optimal-noisy` does not
hold at this tip; this affects no verdict, and the merge into `208f4e8`
is clean (section 5).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Audit repairs R1-R3 (\S2.0, \S3.2) | **PASS** (R1 and R3 correct; R2 states the boundary fix correctly but is a restatement, not a redo of the H2(b) split; independent checks support the conclusion) |
| 2 | Theorem H2-close at $h^*=2$: shape split $M\ge9$ and exhaustion $M\le8$ | **PASS with two repairable proof omissions** in SC2/SC3 (conclusions verified independently; no counterexample) |
| 3 | Theorem BN for every $h^*\in H_{\rm div}$: geometry, Lemma P, Lemma PEN, Case A/B, entry correctness, band hypothesis, gates | **PASS** |
| 4 | Scope: mixture centre only; noisy transfer not claimed; nothing open called proved | **PASS** |
| 5 | Verifier exactness and merge safety | **PASS** (minor: one recorded output line differs; runtime about 79 s, not "~70 s") |

The independent verifier passes: `python3
docs/research/verify_506_near_periodic_band2_audit.py` ends with
`OK: all independent near-periodic band2 audit checks passed` (12 `[ok]`
lines, about a minute). The audited verifier also runs clean (exit 0,
about 79 seconds).

## 1. Audit repairs R1-R3 (\S2.0): PASS

The earlier audit at `9a30a31` reported exactly three items: the false
equality $D=2M-s_V$ in Theorem H2(a), the half-to-even threshold
$\ge1/2$ in H2(b), and the missing step "$V$ is a rotation of $V^*$".
The repairs match those items.

**R1 (H2(a)).** The replacement of the equality by
$D=2M-A-B\le2M-s_V=\sum_{i\ne V}s_i$ is correct, and the completed
argument is correct: if some $s_i\ge2$, $i\ne V$, then
$X_i+Y_i\ge2$ (for $s_i=2$ exactly $2$; for $s_i=3$ at least $2$ by
Lemma P; for $s_i\ge4$ at least $s_i-1\ge3$), so $R\ge2$; hence all
$s_i\le1$, $D\ge2$ forces two indices with $s_i=1$, one of them has
$X_i+Y_i=0$, and $x_i+y_i=1$ then forces $x_i=y_i=1/2$ and $p=1/2$,
where $R=2\sum_{i\ne V}X_i$ is even. The audit's cell
($M=10$, $a=(10,0,0,0)$, $b=(0,9,1,0)$, $p=1/2$) is reproduced in [H]:
$D=1<10=2M-s_V$. I checked the auxiliary claim
$\mathrm{round}(x)+\mathrm{round}(2-x)=2$ on a grid; it also follows
from $2-x=2-\mathrm{round}(x)$ at non-ties and the half-to-even rule at
ties.

**R2 (H2(b)).** The observation is correct: with half-to-even
$\mathrm{round}(1/2)=0$, so the threshold must be $>1/2$; at equality
the remaining off-max entries still give $R\ge2$. The boundary cell
$M=3$, $a=(2,1,0,0)$, $b=(0,0,2,1)$, $p=3/4$ is reproduced in [H]:
$y_\alpha=1/2$ rounds to $0$, $V_0=0\ne2=V_1$, $D=2$, and
$R=X_j+Y_k=\mathrm{round}(3/4)+\mathrm{round}(3/4)=2$. R2 does not
redo the H2(b) case split; the conclusion $D=2$ impossible is
supported by the earlier audit's all-real-$p$ check at $M=40$ and by
my independent all-real-$p$ checks at $M=9,\dots,12$ [E] (no $R=1$ at
$D=2$), plus the $M\le8$ exhaustion [C].

**R3 ($V$ rotation of $V^*$).** The step is supplied by Theorem
BN(iii) at $D=1$: in Case B, $\bar n\ge(M-1)/h^*\ge7-1/h^*>3/2$ gives
$R\ge2$; in Case A the $P_\kappa\ge M-2$ bound gives
$1-p_0\le3h^*/(2(7h^*-2))\le3/10$, so the true entry rounds to $1$ and
is the unique rounded-$1$ entry, and $V=\mathrm{shift}_{\kappa_0}(W)$.
The use is not circular: Theorem BN's proof does not use H2. In the
$h^*=2$ branch $M=L/2\ge1000\ge14=7h^*$, so the hypothesis $M\ge7h^*$
holds.

## 2. Theorem H2-close at $h^*=2$: PASS with two repairable proof omissions

**The reduction.** $\S2$ writes $x=p a+(1-p)b$, $y=p b+(1-p)a$,
$D=2M-A-B$, and assumes $p\ge1/2$ by the symmetry
$(a,b,p)\mapsto(b,a,1-p)$; at $p=1/2$, $x=y$ and H2(a) applies. For
$D\in\{3,4\}$ it distinguishes $V_0=V_1$ (H2(a) gives $D=1$, a
contradiction) and $V_0\ne V_1$. $D=2$ is excluded by H2(a),(b),
$D\ge5$ by Lemma RB ($D\le4$), $D=0$ by primitivity. This is correct.

**Shape split $M\ge9$ (\S2.2).** The $\alpha=\beta$ case is correct:
$x_\alpha\ge M-4>4\ge x_i$ for $i\ne\alpha$ when $M\ge9$. The
$\alpha\ne\beta$ case correctly restricts $V_0,V_1\in\{0,1\}$ for
$M\ge7$, excludes $(0,0),(1,1)$, and excludes the crossed option
$(1,0)$ since $x_0>3/2$ rounds to at least $2$ while letter $0$ is
off-max.

Two omissions in the remaining $(V_0,V_1)=(0,1)$ subcases are
repairable in one line each:

* **SC2** ($a_1\ge1$, $b_0=0$): the text argues $a_2=0$ and $b_2=0$
  but silently drops $a_3,b_3$. If $a_3\ge1$ then $X_1,X_3\ge1$; if
  $b_3\ge1$ then $X_1,Y_3\ge1$. Hence $a_2=a_3=b_2=b_3=0$, $t_2=0$,
  and the displayed $x_1=t_1+(1-p)(M-t_1)\ge D\ge3$ follows.
* **SC3** ($a_1=0$, $b_0\ge1$): the stated symmetry "swap
  $a\leftrightarrow b$, $p\leftrightarrow1-p$" maps $(0,1)$ to the
  already excluded crossed case $(1,0)$, so it does not by itself give
  the claimed $t_1=0$. Directly: if $a_2$ or $a_3\ge1$ then $X_2$ or
  $X_3\ge1$ and $Y_0\ge p b_0>1/2$ gives $Y_0\ge1$; if $b_2$ or
  $b_3\ge1$ then $Y_2$ or $Y_3\ge1$ and $Y_0\ge1$. Hence
  $a_2=a_3=b_2=b_3=0$, $t_1=0$, $t_2=b_0=D$, and
  $y_0=t_2+(1-p)(M-t_2)\ge D\ge3$.

These are proof gaps only: my independent all-real-$p$ sweep at
$M=9,10$ over all pairs with $D\in\{3,4\}$ [D] finds no $R=1$ with
$V_0\ne V_1$ (140592 exact tests), and the audited verifier's
exhaustion at $M\le8$ is reproduced below.

**Exhaustion $M\le8$ (\S2.3).** I rewrote the enumeration from scratch
(different code: generic half-integer crossings of
$x_i(p)=p a_i+(1-p)b_i$, pairwise argmax ties, interval midpoints,
Python's built-in half-to-even `round` on `Fraction`). It gives exactly
**224488** tested values, with **0** cases of $R=1$ [C]. The
completeness argument is sound: $y_i(p)=a_i+b_i-x_i(p)$, so $y_i$ is a
half-integer exactly when $x_i$ is (the note's "reflected breakpoints"
parenthetical is correct), and $R$ does not change when an argmax tie
swaps $V_c$, because the tied entries round to the same integer.
Hence the breakpoints plus one midpoint per interval cover every real
$p$. The count matches the audited verifier's `224488`.

With the shape split and the exhaustion, H2-close is proved modulo the
repaired H2(a),(b) and Lemma RB, as the note states. The word
"settled" in \S2.3 is qualified as "as a mixture-centre statement" and
the repairs are the note's restatement, not an independent audit; \S7
says so explicitly.

## 3. Theorem BN: PASS

**Geometry $M\ge7h^*$ (\S1).** $e<14/5$ by the exact series bound
(partial plus tail $=8877691/3265920$), $(14/5)^7<2000\le L$, hence
$\ln L>7$; for $h^*\le H_{\max}=\sqrt{L/\ln L}$ this gives
$7(h^*)^2\le7L/\ln L\le L=Mh^*$. The arithmetic is exact [A].

**Lemma P.** The proof is correct: $\mathrm{round}(t)\ge t-1/2$ with
equality only at a half-integer rounding down; equality $s-1$ needs
both floors even, summing to $s-1$, so $s$ odd; hence even $s$ gives
$\ge s$. The verifier checks the inequality on $x=k/60$, $s\le8$ [B].

**Lemma PEN.** The identity
$\bar D=D+\sum_\kappa p_\kappa P_\kappa$ is correct:
$\sum_c\max_a n_{c,a}(\kappa)=h^*M-D$ is class-independent by Lemma S,
and $\sum_c\bar n_{c,V_c}=h^*M-\bar D$. I reproduce it on 40 exact
cells [F].

**Case A/B entry bounds.** The Case A bound $P_\kappa\ge M-2D$ is
correct: $V_{i+\kappa}=W_{i-s}$, $W$ is primitive so some
$W_{i-s}\ne W_i$, and for that $i$ the term is at least
$(M-r_i)-r_i\ge M-2D$. In Case B, $\bar n\ge p_0(M-D)/h^*$ and
$M-D\ge5.5h^*-1>1.5h^*$ give a rounded value $\ge2$. The $p_0\le1/2$
subcase uses $\bar D\ge2+\frac12(M-2D)\ge2h^*+1>1+1.5h^*$; the
$p_0>1/2$ subcase counts defect pairs, and the one-defect case splits
at $D\ge3$, $D=2$ with $p_0>3/4$ (entry $\ge2p_0>1.5$) and $p_0\le3/4$
($\bar D\ge2+\frac14(M-4)>1+1.5h^*$ since $M>6h^*$). All are
consistent with Lemma RB [A].

**Forcing $D=1$, the true entry, and the rotation.** The entry
correctness at $D=1$ is correct: Case B is impossible, and in Case A
$1-p_0\le3/10$ so the true defect entry is the unique rounded-$1$
entry; the defect residue shifts from $c'$ to $c'+\kappa_0$, so Lemma
3.5 applied to $V$ gives $[S]$. This also proves (iii)
$V=\mathrm{shift}_{\kappa_0}(W)$.

**Band hypothesis and gates.** The proof uses only $M\ge7h^*$,
$R=1$, primitivity of $V$ (hence of $W$ in Case A), Lemma S, Lemma
RB and Lemma PEN; it does not use $D<h^*M(3/14+\varepsilon)$. The cap
gate is automatic at $R=1$ (per-bin caps are nonnegative integers
summing to $1\le M/4$), and the top gate can only decline. The claim
"the band hypothesis is not needed for this step" is therefore
correct at the mixture centre.

My independent sanity sweep at $h^*=3$, $M=21$, all primitive $W$,
$p$ on a denominator-$12$ grid with $p_0\ge1/3$ [G] finds 540
$R=1$, primitive-$V$ hits with one defect, all with $D=1$ and $V$ a
rotation of $V^*$, and no $R=1$ primitive-$V$ hit with two defects
(218700 exact cells). This is finite evidence only; the proof is the
argument above.

## 4. Scope: PASS

The note works at the mixture centre
$X=\mathrm{round}(\bar n)$, $V=\arg\max\bar n$, and says so. \S5
"Transfer caveat (exact)" explicitly leaves open: the passage to the
scaled noisy `out_q` rounding under ambiguous alignment (the Theorem B
good events are not reproved), full (P-sound) over $\mathcal C_{506}$,
every (P-complete) clause, and $X10'$. The headline calls the results
mixture-centre statements and the ledger says "Proved at the mixture
centre". Nothing open is called proved. The composition, interface
and constants are unchanged; no milestone completion and no general
lower bound are claimed. The scope lock is respected ($B=L$,
$\varepsilon=1/20$, $L\ge2000$, $u\ge3$).

## 5. Verifier exactness and merge safety: PASS

**Exactness.** The audited verifier uses integers and `Fraction`
only (plus a deterministic LCG and `math.factorial`), exits $0$ in
about 79 s, and its output matches the recorded block in \S6 except
one header line: the note records
`[E] penalty identity Dbar = D + sum p_k P_k`, the script prints
`[E] penalty identity Dbar = D + sum_kappa p_kappa P_kappa`. This is
cosmetic. The two repair cells [H] and the key numerals were
recomputed independently [A,H]: $8877691/3265920<14/5$,
$14^7<2000\cdot5^7$, the BN thresholds at $M=7h^*$, and
$3h^*/(2(7h^*-2))\le3/10$.

**Merge safety.** `git log --merges 208f4e8..72ba529` is empty.
`git merge-tree --write-tree 208f4e8 72ba529` exits $0$ with clean
tree `2247ca07b65d61867db2f491285dc4312c5bd38d`. The two commits are
signed (`%G?` $=$ `U`, good signature, unknown trust) with author and
committer Otto Jung <otto.jung@vauplace.com>. The merge base of the
audited branch and `208f4e8` is `bb8baed`, not `021ff06`; the merge is
still clean because the branch and the newer tip touch disjoint files.

## 6. Minor observations (none changes a claimed result)

1. SC2 and SC3 of \S2.2 omit the $a_3$/$b_3$ alternatives (SC2) and
   use an incomplete symmetry (SC3); both are one-line repairs
   (section 2 above).
2. The recorded \S6 output differs in the `[E]` header line; the
   runtime is about 79 s rather than "~70 s".
3. The `[C]` exhaustion starts at $M=2$; $M=1$ is excluded by
   primitivity ($D=0$) and, in any case, $R=0$ there, so "for every
   $M$" is not affected.
4. The verifier [A] checks the weaker inequality $M-2D>3h^*-2$; the
   proof uses the exact $M-2D\ge4h^*-2\ge2$, which holds with equality
   at $M=7h^*$ and is checked in my verifier [A].
5. The packet's premise that `021ff06` is on `optimal-noisy` does not
   hold at `208f4e8`; I read the base note and its audit from their
   own branches.

## 7. Ledger

* **Question.** Independent audit of `near-periodic-band2-506.md` at
  `72ba529`: the R1-R3 repairs, Theorem H2-close at $h^*=2$ (shape
  split and all-real-$p$ exhaustion), Theorem BN for general $h^*$
  (geometry, Lemma P, Lemma PEN, Case A/B, entry correctness,
  rotation, band hypothesis, gates), scope, verifier exactness and
  merge safety into the newest `optimal-noisy`.
* **Result.** **PASS with minor observations and two repairable proof
  omissions; no FAIL of a claimed result.** R1 and R3 are correct;
  R2 correctly identifies the half-to-even boundary although it does
  not redo the H2(b) split. H2-close's shape split has two omitted
  one-line cases (SC2/SC3), repaired here, and its exhaustion is
  independently reproduced (224488 exact cases, 0 with $R=1$). The
  Theorem BN proof is correct: $M\ge7h^*$, Lemma PEN, the Case A/B
  bounds, $D=1$, the true entry and $V$ a rotation of $V^*$, without
  the band hypothesis; the cap gate is automatic and the top gate
  only declines. Scope is honestly mixture-centre; the noisy transfer
  and the open clauses are not claimed. The verifier is exact and the
  merge into `208f4e8` is clean with no merge commits.
* **Epistemic class.** Independent audit of an analytical research
  note with exact finite verification. The audit verifier is finite
  evidence for the displayed cells and arithmetic; the general
  statements were checked as written arguments against the imported
  statements.
* **Assumptions.** Exactly $\varepsilon=1/20$; the #506 benchmark and
  scope lock; the $B=L$ slice with $L\ge2000$; $u\ge3$; realised
  $h^*\in H_{\rm div}$; Definition P/V; Lemma S, Theorem G,
  Proposition O (narrow), Lemma 3.5, $H_{\rm div}$, `out_q` (final),
  and Lemma RB/H2 as audited at `9a30a31` (with the R1/R2 repairs).
* **Evidence.**
  `verify_506_near_periodic_band2_audit.py` (12 `[ok]` lines, about
  a minute): independent count 224488, shape split at $M=9,10$, $D=2$ at
  $M=9..12$, Lemma PEN cells, the $h^*=3$ BN sanity sweep, the R1/R2
  cells; plus the audited verifier run (exit 0, output diff one
  header line) and `git merge-tree` tree `2247ca07` with an empty
  `--merges` log.
* **Failed approaches.** Trying to find an $R=1$ cell with
  $V_0\ne V_1$ and $D\in\{3,4\}$ at $M=9,10$ over all real $p$: none.
  Trying to find $R=1$ at $D=2$ for $M=9..12$: none. Trying to find a
  Theorem BN counterexample with two defects at $h^*=3$ over a full
  $p$ grid: none (but also no hits, so this is weak evidence). Trying
  to fault the breakpoint coverage of the audited `[C]`: it is
  complete, because $x_i$ and $y_i$ cross half-integers
  simultaneously and argmax ties do not change $R$.
* **Recommended next packet.** (i) Noisy-count transfer: exact
  budgets showing the scaled `out_q` rounding reproduces the
  $\mathrm{round}(\bar n)$ decisions under ambiguous alignment, or a
  certified noisy wrong-output cell. (ii) (P-complete) on
  R2-tie-amb-narrow$''\cup$R2-amb-narrow$''$ and $X10'$, unchanged.
  (iii) Apply the SC2/SC3 one-line repairs to the note (editorial).
* **Branch and commit.** `research/506-s49-npb2audit-20261212`, based
  on `origin/optimal-noisy` at `208f4e8`; this note and
  `verify_506_near_periodic_band2_audit.py` are committed on it (see
  `git log` on the branch). Not merged.
