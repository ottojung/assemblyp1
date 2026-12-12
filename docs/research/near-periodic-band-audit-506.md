# Independent audit of the near-periodic residual band note (#506 milestone 2, B = L slice)

Status: **independent audit, PASS with minor observations and two repairable
proof errata; no FAIL of a claimed result.** Audited: `docs/research/near-periodic-band-506.md`
and `docs/research/verify_506_near_periodic_band.py` on
`origin/research/506-s49-npband-20261212` at `021ff06` (the diff against
`origin/optimal-noisy` is exactly those two added files, 762 lines).
Audit branch `research/506-s49-npbaudit-20261212`, based on the newest
`origin/optimal-noisy` at `208f4e8`. The auditor did not write the audited
note. No Lean, no manuscript change, no edit of the audited branch. Exactly
$\varepsilon=1/20$.

Companion exact verifier:
[`verify_506_near_periodic_band_audit.py`](verify_506_near_periodic_band_audit.py)
(standard library only; integers and `Fraction`; no floats, no Monte Carlo;
it does not import the audited verifier).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of unknown
length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start oriented reads
of common length $L$; the estimator gets neither $h$ nor $B$; target
$N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$, $0<\delta\le1/8$;
worst-case word-RAM $O(nL)$ for $n\ge1$ including preprocessing and output).

Sources read at their audited statements on the newest `origin/optimal-noisy`:
[near-periodic-narrow-506.md](near-periodic-narrow-506.md) with
[near-periodic-narrow-audit-506.md](near-periodic-narrow-audit-506.md)
(Lemma S, Theorem G, Proposition O);
[near-periodic-remainder-506.md](near-periodic-remainder-506.md) with
[near-periodic-remainder-audit-506.md](near-periodic-remainder-audit-506.md)
(Theorem D$'''$, the exact residual classes, Lemma CI, Lemma 4.1$''$);
[near-periodic-corner-506.md](near-periodic-corner-506.md) with
[near-periodic-corner-audit-506.md](near-periodic-corner-audit-506.md)
(Theorem E, Lemmas M and N);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md) with
[near-periodic-marginal-fix-audit-506.md](near-periodic-marginal-fix-audit-506.md)
($(\mathrm{P}\text{-}\Delta^*)$, $u^*$, (P-M1), Lemma R$'$, Lemma 4.1$'$);
[near-periodic-final-506.md](near-periodic-final-506.md) (`out_q` specification
of \S4.1, Lemma 3.5, $H_{\rm div}$, $M\ge\sqrt{L\ln L}$);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) (tag-6
structural certificate); [composition3-promise-506.md](composition3-promise-506.md)
(Definitions P/V, $X10'$); [shared-verify-composition-506.md](shared-verify-composition-506.md)
(the shared `VERIFY_u`, tag 6, $H_V$, Corollary 4.5);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^*(L,L,\delta)$).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma MC: letter totals, $\bar D\ge D$, equality condition | **PASS** |
| 2 | Lemma RB: chain, constant $3h^*/2$, $V$ definition, no margin | **PASS** (clarification: $V=\arg\max\bar n$, not $\arg\max X$) |
| 3 | Theorem H2: $V_0=V_1$, $D=2$ impossible, $E\ge0$, remaining case | **PASS with two repairable proof errata** |
| 4 | All-real-$p$ exhaustion at $h^*=2$, $M\le7$; $h^*=3,4,5$ finite evidence | **PASS** |
| 5 | Labels, imports, verifier exactness and recorded output, merge safety | **PASS** (interface observations) |

The independent verifier passes: `python3
docs/research/verify_506_near_periodic_band_audit.py` ends with
`OK: all independent near-periodic band audit checks passed` (36 `[ok]`
lines in 44 output lines, about 13 seconds).

## 1. Lemma MC: PASS

The proof is correct. By Lemma S,
$n_{c,a}(\kappa)=n_{c-\kappa,a}(0)$, so summing over $c$ gives
$\sum_c\bar n_{c,a}=\sum_c n_{c,a}(0)$ for every letter: the letter totals do
not depend on the class. For the defect total,
$$
\sum_c\max_a\bar n_{c,a}
=\sum_c\max_a\sum_\kappa p_\kappa n_{c,a}(\kappa)
\le\sum_\kappa p_\kappa\sum_c\max_a n_{c,a}(\kappa)
=\sum_c\max_a n_{c,a}(0),
$$
which is exactly $\bar D\ge D$ after subtracting from $h^*M$.

The equality statement is also exact as written in \S2: equality holds iff
for every bin there is a letter maximising $n_{c,\cdot}(\kappa)$ for every
$\kappa$ with $p_\kappa>0$. The note's proof only sketches the converse; it
is one line: if $a_c$ attains the maximum of the convex combination and
equality holds, then
$\sum_{\kappa:p_\kappa>0}p_\kappa(\max_a n_{c,a}(\kappa)-n_{c,a_c}(\kappa))=0$
is a sum of nonnegative terms, so each term vanishes. The audit verifier
checks the equivalence exhaustively at $h=2$, $M=2,3$ over all profile pairs
and $p\in\{0,1/4,1/2,3/4,1\}$ (2500 cells), with no mismatch.

Minor wording only: the headline says "the maximising letter is the same in
every selected class", which is ambiguous when a class has several maximisers;
the formal statement in \S2 is the correct common-maximiser condition.

## 2. Lemma RB: PASS, with a clarification on $V$

The chain is correct as stated in the note:
$$
D\ \le\ \bar D\ =\ h^*M-\sum_c\bar n_{c,V_c}
\ \le\ R+\frac32h^*,
$$
because $\bar n_{c,V_c}=\max_a\bar n_{c,a}$ and, in each bin, the at most
three letters $a\ne V_c$ satisfy
$\bar n_{c,a}\le X_{c,a}+\frac12$ (half-to-even error is at most $1/2$).
The constant $\frac32h^*$ is right: three non-maximising letters times
$1/2$ per bin, and it is attained in the worst case when all three round
down from half-integers. Ties and rounding direction do not matter: at a tie
the error is exactly $\pm1/2$, and any nearest-integer rule has error
$\le1/2$. The identity $R=h^*M+E-\sum_cX_{c,V_c}$ and integrality of $E$
also hold ($\sum X$ and $h^*M$ are integers).

**The chain needs $V_c=\arg\max_a\bar n_{c,a}$, which is what the note
defines.** The packet's paraphrase "$V_c=\arg\max X$" would invalidate the
middle inequality: the audit verifier exhibits
$M=2$, $a=(0,0,0,2)$, $b=(0,0,1,1)$, $p=(1/3,2/3)$, where
$\arg\max\bar n=(T,T)$ but $\arg\max X=(G,T)$; then
$\bar D=1$ while $h^*M-\sum_c\bar n_{c,V_c^{X}}=5/3$. So the note's choice is
the correct one, and the paraphrase should not be used.

The lemma uses only Lemma S/Lemma MC, the definition of $R$, and rounding.
It uses no score margin, no $(\mathrm{P}\text{-}M1)$, no class-invariance
hypothesis and no bound on $\Delta^*$; it is uniform over every selection
distribution. (Lemma S is a proved symmetry of the fold, not an invariance
assumption on the selection.)

One interface observation: `out_q` takes $V_c=\arg\max_a C[c][a]$ from the
noisy counts ([near-periodic-final-506.md](near-periodic-final-506.md)
\S3.1 step 4, \S4.1), and its rounded total is built from the `rhat`
estimates, not from $X=\mathrm{round}(\bar n)$. The note's "exactly as in
`out_q`" is therefore an idealisation at the mixture centre; \S8 correctly
says the passage to actual noisy counts is not redone here.

## 3. Theorem H2 at $h^*=2$: PASS with two repairable proof errata

### 3.1 $V_0=V_1$ implies $R=1\Rightarrow D=1$

The theorem is true, but the displayed line "$D=2M-s_V=\sum_{i\ne V}s_i$"
is not an identity. Take $M=10$, $a=(10,0,0,0)$, $b=(0,9,1,0)$,
$p=1/2$: then $V=(A,A)$, $s_V=10$, but $D=2M-\max a-\max b=1$ while
$2M-s_V=10$. Only $D\le2M-s_V$ holds, because
$A\ge a_V$ and $B\ge b_V$.

The proof is repaired by replacing the equality with that inequality:
$D\ge2$ implies $\sum_{i\ne V}s_i\ge2$, and after the first step every
$s_i\le1$, so at least two indices have $s_i=1$. Since $R=1$, at most one of
them has $X_i+Y_i=1$; for the other, $X_i+Y_i=0$ with $x_i+y_i=1$ forces
$x_i=y_i=1/2$, hence $p=1/2$ (as $a_i$ is an integer), and then $x=y$ and
$R=2\sum X_i$ is even, contradicting $R=1$. So $D\le1$, and $D\ge1$ by
primitivity. This is harmless in the branch, where
$h^*=2$ gives $M=L/2\ge1000$.

### 3.2 $V_0\ne V_1$: $D=2$ is impossible

$D=2$ forces $A=B=M-1$, and the four-case split over $(j,k)$ is correct for
$M$ large (the dominance comparisons need $M\ge3$; $M=2$ is only
finite-checked). There is one boundary slip: with half-to-even rounding
$\mathrm{round}(1/2)=0$, so the claim "$Y_\alpha\ge1$ when
$(1-p)(M-1)\ge1/2$" fails at equality. The audit verifier exhibits
$M=3$, $a=(2,1,0,0)$, $b=(0,0,2,1)$, $p=3/4$: $y_\alpha=1/2$ rounds to $0$,
$V_0\ne V_1$, $D=2$, and $R=2$ still holds through
$X_k=\mathrm{round}(p)=1$. The fix is to split at $>1/2$ and use $X_k$ at
equality; the conclusion $R\ge2$ is unaffected. The same strictness caveat
applies in the last case $(j\ne\beta,\ k\ne\alpha)$.

Independently, the verifier checks the $D=2$ split over **all real** $p$
(breakpoints and interval midpoints), $M=40$, every $A\ne B$ and $(j,k)$:
24144 exact cases, all with $R\ge2$ whenever $V_0\ne V_1$.

### 3.3 $E\ge0$ implies $R=1\Rightarrow D=1$

Correct. From $R-D=A+B+E-X_V-Y_W$,
$A+B\ge x_V+y_W$, $X_V\le x_V+1/2$ and $Y_W\le y_W+1/2$, one gets
$R-D\ge E-1$, so $R=1$ gives $D\le2-E\le2$. With $D=2$ excluded and
$D\ge1$ by primitivity, $D=1$.

### 3.4 The remaining case

The reduction is exact: the remaining case to rule out is $V_0\ne V_1$,
$E\le-1$ and $D\ge2$, hence $D\in\{3,4\}$ (Lemma RB gives $D\le4$; $D=2$ is
excluded; $D=1$ is the desired conclusion). Minor precision: the reduction
does not need $E\in\{-1,-2\}$; for $E\le-3$ Lemma RB still caps $D\le4$.
The note calls this case **open**, and the $h^*=2$ no-undercount conjecture is
labelled a conjecture throughout; nothing open is called proved.

## 4. All-real-$p$ exhaustion and the finite sweeps: PASS

**Coverage.** At $h^*=2$, $D$ does not depend on $p$, and $R(p)$ can change
only when some $x_i$ or $y_i$ crosses a half-integer (rounding changes) or
two $x_i$'s (or two $y_i$'s) cross (the argmax $V_0$ or $V_1$ changes). The
audited script enumerates exactly these rational breakpoints, tests every
breakpoint and one midpoint of every interval, so every real $p$ is covered.
The half-to-even tie points are themselves breakpoints and are tested.

**Count.** My independent enumeration, written from the generic linear
functions rather than the audited case formulas, gives exactly
$445071$ tested values for $M=2,\dots,7$ (per $M$:
$720,3656,14559,44640,115032,266464$).

**Part of the exhaustion redone.** With the same independent breakpoints and
Python's built-in half-to-even `round` on `Fraction` (not the audited `rnd`),
I reran the whole $M\le7$ exhaustion: 445071 exact cases, 0 cases of $R=1$
with $D\ge2$. The committed audit verifier reruns $M\le5$ (63575 cases) and a
brute-force dense grid for $M\le3$ that does not use the breakpoint code at
all (50900 cases), both with 0 bad cases.

The comparison with the earlier census ($488167$) is not just a
"multiplicity convention": the narrow census also restricted to $D\ge2$
profiles and to $p=k/20$, $k=1,\dots,19$. The all-real-$p$ check does
logically contain the grid check (each grid point is a breakpoint or lies in
an interval whose midpoint has the same $R$), so the wording is harmless
but imprecise.

**$h^*=3,4,5$ sweeps.** The 900-profile sweep is finite evidence only: it is
labelled `verified finite` in the summary, and \S4 says explicitly that the
finite checks are evidence for the displayed instances. It is not used as a
proof anywhere. Proposition O is imported from the audited narrow note and is
reproduced exactly (audit verifier at $M=5$ and $M=7$: $D=2$, rounded total
$1$, $V=A^3$, minimal period $1\ne3$, caps $6/5,2/5,2/5\le M/4$).

## 5. Verifier, imports, labels, merge safety: PASS

**Verifier exactness.** `python3 verify_506_near_periodic_band.py` exits $0$
in about 20 seconds and its 42-line output is byte-identical to the recorded
output in \S7 (checked by `diff`). It uses integers and `Fraction`
throughout, with no floats and no Monte Carlo. The key numerals were
recomputed independently: $\varepsilon_{\max}^2=67725/1254400000$, its three
upper bounds, $3/14+\varepsilon_{\max}\le22165/100000$, and
$2(3/14+1/28)=1/2$.

**Imports.** Every cited source is an accepted, audited note at its audited
statement: Lemma S, Theorem G and Proposition O (narrow audit PASS); Theorem
D$'''$, the two residual classes, Lemma CI and Lemma 4.1$''$ (remainder audit
PASS); Theorem E, Lemmas M and N (corner audit PASS); $(\mathrm{P}\text{-}\Delta^*)$,
$u^*$, (P-M1), Lemma R$'$ and Lemma 4.1$'$ (marginal-fix audit PASS); the
`out_q` gates, Lemma 3.5, $H_{\rm div}$ and $M\ge\sqrt{L\ln L}$ (final note);
the tag-6 structural certificate (open-pieces \S1); Definitions P/V and
$X10'$ (composition3); `VERIFY_u`, tag 6, $H_V$ (shared-verify); and the
$B=L$ lower bound (full-read-nstar-sharp). The note uses the $B=L$ slice
$h=B=L$, primitive $S$, $h^*\in H_{\rm div}$, $L\ge2000$, $u\ge3$, exactly
$\varepsilon=1/20$.

**Labels.** Lemma MC, Lemma RB and the settled H2 cases are proved; the
exhaustion and sweeps are `verified finite`; the general no-undercount
statement is an explicit **conjecture**; the remaining H2 case and the
residual soundness are **open**; $X10'$ and (P-complete) are unchanged and
open. No milestone completion or general lower bound is claimed.

**Merge safety.** Merge base of `origin/optimal-noisy` and `021ff06` is
`bb8baed` (the audited branch's base). Against the newest tip `208f4e8`,
`git merge-tree --write-tree origin/optimal-noisy 021ff06` exits $0$ with
clean tree `30a1bc79c330fb7ebd878805a0a5fceb0d13a911`; the two sides are
file-disjoint (the branch only adds the note and its verifier).
`git log --merges origin/optimal-noisy..021ff06` is empty: the range is the
single signed commit `021ff06` with author and committer Otto Jung. Its
message carries `Co-authored-by` trailers for SubQ Savant and Antonina Agent
(reported as facts only).

## 6. Minor observations (none affects a claimed result)

1. Theorem H2(a)'s line $D=2M-s_V=\sum_{i\ne V}s_i$ should be
   $D\le2M-s_V$; the proof afterwards only needs the inequality.
2. Theorem H2(b)'s case split uses $\ge1/2$ where half-to-even gives
   $\mathrm{round}(1/2)=0$; use $>1/2$, with $X_k=\mathrm{round}(p)=1$ at
   equality.
3. The H2(b) proof is complete for $M\ge3$; $M=2$ is covered only by the
   finite check. In this branch $h^*=2$ means $M\ge1000$, so this is moot.
4. \S5's "then $D=1$, so $S$ is $V$ off one position" also needs that
   $V$ is a rotation of the true folded majority $V^*$. The audit verifier
   checks this for every $R=1$, $D=1$, $V_0\ne V_1$ case at $M\le5$ (no
   counterexample), and it is elementary for large $M$, but the note does
   not state the step.
5. "Exactly as in `out_q`" for $V$: `out_q` uses $\arg\max C$, not
   $\arg\max\bar n$, and its rounded total uses `rhat`, not
   $X=\mathrm{round}(\bar n)$.
6. The remaining-case parenthetical mentions $E=-1,-2$; the reduction does
   not need that restriction, and for $E\le-3$ Lemma RB still caps $D\le4$.
7. The headline equality wording in Lemma MC is tie-ambiguous; \S2 is exact.
8. The note says the narrow note and its audit are "not on this base". They
   were absent at `bb8baed` but are present on the newest tip `208f4e8`;
   citing by path is still valid.

## 7. Ledger

* **Question.** Independent audit of the near-periodic residual band note at
  `021ff06`: Lemma MC, Lemma RB and its constant, Theorem H2 at $h^*=2$, the
  all-real-$p$ breakpoint exhaustion, the finite sweeps, labels, imports,
  verifier exactness and merge safety into the newest `origin/optimal-noisy`.
* **Result.** **PASS with minor observations and two repairable proof
  errata; no FAIL of a claimed result.** Lemma MC is correct, including the
  equality characterisation. Lemma RB's chain and $3h^*/2$ constant are
  correct with $V=\arg\max\bar n$ (the correct definition; $\arg\max X$ would
  break the middle inequality). Theorem H2's settled cases are true; the
  $V_0=V_1$ proof has a false equality $D=2M-s_V$ and the $V_0\ne V_1$
  proof has a half-to-even boundary, both repaired without changing the
  conclusions. The remaining case $V_0\ne V_1$, $E\le-1$, $D\in\{3,4\}$ is
  correctly stated and open. The $445071$-case exhaustion is complete over
  all real $p$; I reproduced the count and reran $M\le7$ independently with
  0 bad cases. The $h^*=3,4,5$ sweeps are labelled finite evidence. The
  verifier is exact and its output matches \S7. Merge into `208f4e8` is
  clean and there are no merge commits.
* **Epistemic class.** Independent audit of an analytical research note with
  exact finite verification. The audit verifier is finite evidence for the
  displayed cells and arithmetic; the general statements are checked as
  written arguments against the audited imports.
* **Assumptions.** Exactly $\varepsilon=1/20$; the #506 benchmark and scope
  lock; the $B=L$ slice with $L\ge2000$; $u\ge3$; realised
  $h^*\in H_{\rm div}$; Definition P/V; the imported statements listed above
  at their audited versions.
* **Evidence.** `verify_506_near_periodic_band_audit.py` (36 `[ok]` lines),
  the exact output diff of the audited verifier, the independent
  breakpoint count $445071$, the independent $M\le7$ rerun with 0 bad
  cases, and `git merge-tree` tree `30a1bc79` with an empty `--merges` log.
* **Failed approaches.** Trying to break Lemma MC's equality condition with
  ties: the common-maximiser formulation is exactly right. Trying to use
  $V=\arg\max X$ in Lemma RB: the middle bound fails (explicit counterexample
  above). Trying to fault the breakpoint enumeration: the generic line-based
  count agrees exactly at $445071$. Trying to find an H2 counterexample over
  all real $p$ for $M\le7$: none.
* **Recommended next packet.** (i) Close the $h^*=2$ remaining case
  $V_0\ne V_1$, $E\le-1$, $D\in\{3,4\}$ by the $A+B=2M-3$ case split
  (the note's own suggestion). (ii) The general-$h^*$ residual: a
  mixture-rounding proof tracking the $V$-period gate and the caps, or a
  certified wrong-output cell. (iii) State and prove the missing
  "$V$ is a rotation of $V^*$" step in \S5.
* **Branch and commit.** `research/506-s49-npbaudit-20261212`, based on
  `origin/optimal-noisy` at `208f4e8`; this note and
  `verify_506_near_periodic_band_audit.py` are committed on it (see
  `git log` on the branch). Not merged.
