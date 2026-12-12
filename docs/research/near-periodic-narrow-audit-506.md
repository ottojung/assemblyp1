# Independent audit of the near-periodic narrow residual note (#506 milestone 2)

Status: **independent audit, PASS with minor observations; no FAIL of a
claimed result.** Audited: `docs/research/near-periodic-narrow-506.md` and
`docs/research/verify_506_near_periodic_narrow.py` on
`origin/research/506-s49-npnarrow-20261212` at `1db48926`. Audit branch
`research/506-s49-npnaudit-20261212`, based on the newest
`origin/optimal-noisy` at `bb8baed`. The auditor did not write the audited
note. No Lean, no manuscript change, no edit of the audited branch. Exactly
$\varepsilon=1/20$.

Companion exact verifier:
[`verify_506_near_periodic_narrow_audit.py`](verify_506_near_periodic_narrow_audit.py)
(standard library only; integers and `Fraction`; no floats, no Monte Carlo;
it redoes the one binary-float comparison of the audited verifier exactly).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Sources read at their audited statements (newest `origin/optimal-noisy`):
[near-periodic-remainder-506.md](near-periodic-remainder-506.md) with
[near-periodic-remainder-audit-506.md](near-periodic-remainder-audit-506.md)
(Theorem D$'''$, Lemma CI, Lemma 4.1$''$, the exact
R2-tie-amb-narrow$''\cup$R2-amb-narrow$''$ residual);
[near-periodic-corner-506.md](near-periodic-corner-506.md) with
[near-periodic-corner-audit-506.md](near-periodic-corner-audit-506.md)
(Theorem E, Lemmas M and N, Theorem D$''$);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md) with
[near-periodic-marginal-fix-audit-506.md](near-periodic-marginal-fix-audit-506.md)
($(\mathrm{P}\text{-}\Delta^*)$, $u^*$, (P-M1), Lemma R$'$,
Lemma 4.1$'$);
[composition3-promise-506.md](composition3-promise-506.md)
(Definitions P/V, $X10'$, \S6.4);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(tag 6, $H_V$, Theorems 4.4/4.6, Corollary 4.5);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^*$).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma S: bin shift, top multiset, $D$, cap vector, majority word | **PASS** |
| 2 | Theorem G: constants, exponent, $\varepsilon_{\max}$, $N/N^*$, no score margin | **PASS** (minor: reversed parenthetical) |
| 3 | Tie corollaries, $k$-way table, exact residual | **PASS** (minor: $k>4$ entries vacuous) |
| 4 | Proposition O, census, conjecture label, unchanged composition | **PASS** |
| 5 | Verifier exact; merge safety; merge commits; trailer | **PASS** (minor: one float; trailer reported) |

The independent verifier passes: `python3
docs/research/verify_506_near_periodic_narrow_audit.py` ends with
`OK: all independent near-periodic narrow audit checks passed` (62 `[ok]`
lines in 70 output lines, about 2 seconds).

## 1. Lemma S: PASS

The definition is $n_{c,a}(\kappa)=\#\{j:S_{c-\kappa+jh^*}=a\}$ with
$c\in\mathbb Z_{h^*}$, $j\in[0,M)$, $M=L/h^*$. Substituting
$c'=c-\kappa$ gives $n_{c,a}(\kappa)=n_{c-\kappa,a}(0)$ directly; the
indices are well defined because $h^*\mid L$.

The four consequences are correct by reindexing $c\mapsto c-\kappa$:

1. the sorted multiset of bin tops $\max_a n_{c,a}(\kappa)$ is
   $\kappa$-independent;
2. $D_\kappa=\sum_c(M-\max_a n_{c,a}(\kappa))=D_0$;
3. the majority word satisfies $V_c(\kappa)=V_{c-\kappa}(0)$ because the
   A-first letter order is shift-independent, so
   $V(\kappa)$ is the rotation $V(0)$ by $-\kappa$;
4. the cap vector satisfies $r_c(\kappa)=r_{c-\kappa}(0)$.

Consequently the minimal period of $V$ (used by the $V$-period gate) is
also class-independent. The audited verifier checks the top multiset and
$D$ on four $L=2000$ cells. The audit verifier additionally checks the
cap vector, the majority word, and the $V$ period on independent
small cells (LCG words at $L=12,24$, several $h^*$, and a $D=1$ cell).
The proof is general; the cells are finite evidence only.

One wording point: item 3's rotation direction is $V(\kappa)=$ rotate by
$-\kappa$, not $+\kappa$. The note writes the component identity
$V_c(\kappa)=V_{c-\kappa}(0)$, which is correct; the audit verifier uses
that direction.

## 2. Theorem G: PASS

Fix a realised $(h^*,T)$ and the selection distribution
$p_\kappa=\Pr[u_i=\kappa]$ of one consensus read. Conditional on the
selection block (leave-block-out is imported), the $N$ consensus reads are
iid, so with $\bar n_{c,a}=\sum_\kappa p_\kappa n_{c,a}(\kappa)$,
$$
\mathbf E\,C[c][a]=N\Bigl(\frac{M}{60}+\frac{14}{15}\bar n_{c,a}\Bigr)
$$
and $C[c][a]$ is a sum of $N$ independent $[0,M]$ variables. Step by step:

* $T_0:=\sum_c\max_a n_{c,a}(0)=h^*M-D$; by Lemma S the same holds for
  every class.
* $\sum_c\max_a\bar n_{c,a}\le\sum_\kappa p_\kappa\sum_c\max_a n_{c,a}(\kappa)=T_0$
  (max of a convex combination $\le$ convex combination of maxima).
* $D\ge h^*M(3/14+\varepsilon)$ gives $T_0\le h^*M(11/14-\varepsilon)$,
  hence some bin $c^*$ has
  $\max_a\bar n_{c^*,a}\le M(11/14-\varepsilon)$.
* For every $a$,
  $\mathbf E\,C[c^*][a]\le N(M/60+(14/15)M(11/14-\varepsilon))
  =N(3M/4-(14/15)\varepsilon M)$ because
  $1/60+11/15=3/4$.
* Hoeffding at $t=N(14/15)\varepsilon M$ gives
  $\Pr[C[c^*][a]\ge3MN/4]\le\exp(-2N(14/15)^2\varepsilon^2)$.

The exponent identity is exact: with
$\varepsilon^2=225(28+(7/10)u)/(6272Ls)$ and $N\ge16Ls$,
$$
2N(14/15)^2\varepsilon^2\ge 2\cdot16\cdot\frac{196}{225}\cdot
\frac{225}{6272}\Bigl(28+\frac{7u}{10}\Bigr)=28+\frac{7u}{10}.
$$
The log budget is correct:
$28+7u/10\ge26+14/10+7u/10\ge\ln C_0+\ln4+u\ln2\ge\ln(4C_0/\delta)$,
using $\ln C_0\le26$, $\ln4\le14/10$, $u\ge t$ and $\ln2\le7/10$.
The union over four letters gives $\delta/C_0$, so the top gate fails
with probability $\ge1-\delta/C_0$.

The envelope is exact:
$(28+7u/10)/(u+7)\le301/100$ for $u\ge3$ (equality at $u=3$, decreasing
after), $s\ge u+7$, $L\ge2000$, hence
$\varepsilon_{\max}^2=225\cdot301/(100\cdot6272\cdot2000)
=387/7168000$, and
$\varepsilon_{\max}\le1/28$ (also $\le1/126$ and $\le736/100000$).
The sample envelope holds with the ceiling:
$N=\lceil16Ls\rceil\le16Ls+1$, $s\le(11/10)(t+\ln L)$,
$N^*\ge10^{-8}L(t+\ln L)$, so
$N/N^*\le1.76\cdot10^9+1/(10^{-8}\cdot2000\cdot10)=1{,}760{,}005{,}000
\le3\cdot10^9$. The audited verifier checks the main term $1.76\cdot10^9$;
the $+1$ is absorbed with large margin.

No score margin is used: the proof uses only $D$, Lemma S, the imported
mean identity and Hoeffding. It does not use $(\mathrm{P}\text{-}\Delta^*)$,
(P-M1), class invariance, or any property of the selection distribution
beyond its being a distribution. This claim is confirmed.

Minor: the parenthetical "using $2^{-u}\ge\delta$ (as $u\ge t$)" has the
direction reversed; $u\ge t$ gives $2^{-u}\le\delta$, and the chain uses
$u\ln2\ge\ln(1/\delta)$, which is what is needed. The displayed inequality
chain is correct.

## 3. Tie corollaries: PASS

A tied bin at $u^*$ has two letters at the maximum, so
$\max_a n_{c_0,a}(u^*)\le M/2$, and
$D\ge M-\max_a n_{c_0,a}(u^*)\ge M/2$. At $h^*=2$,
$h^*M(3/14+\varepsilon)=M(3/7+2\varepsilon)<M/2$ because
$\varepsilon<1/28$ (strict, as $\varepsilon_{\max}^2<1/784$). Hence every
member of R2-tie-amb-narrow$''$ at $h^*=2$ is soundly declined by
Theorem G: **this settles that class at $h^*=2$**.

The $k$-way table: if $\max_a n_{c_0,a}\le M/k$ then
$D\ge M(1-1/k)$, and Theorem G applies when
$1-1/k\ge h^*(3/14+\varepsilon)$. Exact arithmetic with
$\varepsilon\le\varepsilon_{\max}\le1/126$ confirms
$(2,\ge2),(3,\ge3),(4,\ge9)$, and no $k$ for $h^*\ge5$ since
$1-1/k<1<5\cdot3/14$.

Minor: a four-letter bin always has $\max_a n_{c,a}\ge M/4$, so
$\max\le M/k$ is impossible for $k>4$. Thus the non-vacuous part of the
table is $(2,k=2,3,4)$, $(3,k=3,4)$, and $(4,k=9)$ is empty. The entries
are true but the $(4,\ge9)$ row cannot occur; the table is better read with
$k\le4$.

The residual statement is correct in its stated sense: within
R2-tie-amb-narrow$''\cup$R2-amb-narrow$''$ the other decline theorems
(i),(iii),(iv),(v),(vi) are excluded by the class definitions, so Theorem G
is the only proved decline left, and every pair with
$D\ge h^*M(3/14+\varepsilon)$ is declined while the part not settled by a
proved decline theorem lies in $D<h^*M(3/14+\varepsilon)$. The word
"exactly" refers to that proved-decline set, not to the actual behaviour of
`out_q` on every pair (the $V$-period and cap gates can still decline some
pairs below the threshold).

## 4. Proposition O, census, labels, composition: PASS

**Proposition O.** For $h^*=3$, $M\ge5$, class $0$ word
$A^3C^2A^{M-5}$ and the other classes $A^M$: $S$ is primitive (a period
must map the two $C$'s to $C$'s, so $p\equiv0\pmod3$; then $p/3$ is a
period of $A^3C^2A^{M-5}$, whose two adjacent $C$'s force
$p/3\equiv0\pmod M$). Lemma S puts the two $C$'s in bin $\kappa$ at class
$\kappa$, so with $p=(3/5,1/5,1/5)$ the mixture is
$\bar n_{c,A}=M-2p_c$, $\bar n_{c,C}=2p_c$. Hence $V=A^3$, the rounded
total is $\mathrm{round}(6/5)+0+0=1$ at $D=2$, and the caps are
$(1,0,0)\le M/4$. The $V$-period gate declines because $V$ has period
$1\ne3$. The audit verifier recomputes this independently for
$M=5,7,11$; the conclusion is correct: mixture-centre rounding on $D$
alone cannot prove soundness.

Minor: \S4.2 writes $V=A^{15}C$ "(the $C$ in bin 7)", which is
inconsistent; the verifier correctly builds $V=A^7CA^8$ (the $C$ at
position 7). The note's displayed word should be corrected to
$A^7CA^8$.

**Census.** The $h^*=2$ enumeration is exhaustive over pairs of
compositions of $M$ into four letters and $p=k/20$, $M\le7$. An
independent re-enumeration gives the same $488167$ cases and $0$ cases of
rounded total $1$ with $D\ge2$, and confirms
$\mathrm{round}(x)+\mathrm{round}(2-x)=2$ for $x=k/20$. The general
statement "rounded total $1$ implies $D=1$" is explicitly labelled a
**conjecture** and is finite evidence only. It is not called proved.

**Nothing open is called proved.** The note keeps (P-complete) open
($\S0$ table, \S5), says that no $X10'$ truth class is discharged, keeps
the residual's analysis open, and labels the conjecture. The only
"settled" claim is the $h^*=2$ tie class, which is proved above.

**Composition and constant unchanged.** \S5 cites
$U_{\rm aud}=R4\cup W_{R1}\cup H_{\gamma3}$ with $C=2\times10^{15}$
(shared-verify-composition Theorem 4.4) and $H_V\cup H_{ACAG}^{\rm bal}$ at
$B=L$ with $C_{BL}=3\times10^{14}$ (Corollary 4.5). Both statements match the
context note exactly. Theorem G is decline-only and adds no algorithm.

## 5. Verifier exactness and merge safety: PASS

**Exactness.** The audited verifier runs to `OK: all near-periodic narrow
checks passed`, and its 52-line output is byte-for-byte the recorded
output in \S6 (checked by diff). It uses integers and `Fraction`
throughout, with one exception: the tie-table gap at line 127 is
`lhs - 3 * h / 14`, a binary float (the later comparison is therefore
float). The verdicts are correct and robust; the audit verifier redoes
them with exact `Fraction` arithmetic. This is a minor exactness defect in
an otherwise exact script, not an error in a mathematical claim.

**Merge safety.** Merge base
`070d02edf9363c81066bfa196b6e223d49684b43`; newest `origin/optimal-noisy`
is `bb8baed`. `git merge-tree --write-tree origin/optimal-noisy
origin/research/506-s49-npnarrow-20261212` exits $0$ and prints the clean
tree `d139b94b76185267c23ab131eb1334c5ad5fa920`. The two sides are
file-disjoint: the audited branch adds only the note and its verifier,
while `optimal-noisy` since the merge base changes `AssemblyP1.lean`, two
Lean modules and five `docs/research` files. Hence the audited branch
merges cleanly into the newest tip.

**No merge commits.** `git log --merges --oneline
origin/optimal-noisy..origin/research/506-s49-npnarrow-20261212` is empty;
the range has exactly two commits, `7146e6c` (the note) and `1db4892`
(the Proposition O/N envelope tightening), both GPG-signed (status `U`)
with author and committer Otto Jung.

**Co-author trailer (reported only).** Both commits carry
`Co-authored-by: SubQ Savant <subq@vauplace.com>`, naming a different
assistant identity. This is recorded as a fact; it is not a judgement on
attribution.

## 6. Minor observations (none affects a claimed result)

1. Theorem G's parenthetical "$2^{-u}\ge\delta$" has the inequality
   reversed ($u\ge t$ gives $2^{-u}\le\delta$); the chain itself is
   correct.
2. The notation $\varepsilon$ is used both for the noise rate $1/20$ and
   for the Theorem G slack (and $s$ both for $u+\ln L$ and for a shift
   index in $\Delta^*$). Local redefinitions are explicit, but a distinct
   symbol for the slack would avoid confusion.
3. The $N/N^*$ check verifies the main term; the ceiling $+1$ is absorbed
   with margin ($1{,}760{,}005{,}000\le3\cdot10^9$).
4. The $k$-way table's $(4,\ge9)$ entry is vacuous ($k>4$ is impossible).
5. \S4.2's "$V=A^{15}C$" should be $A^7CA^8$; the verifier already uses
   the correct word.
6. The audited verifier's tie-table comparison uses one binary float.

## 7. Ledger

* **Question.** Independent audit of
  `near-periodic-narrow-506.md` at `1db48926`: Lemma S, Theorem G and its
  constants, the tie corollaries and residual, Proposition O and the
  census, labels, verifier exactness, and merge safety into the newest
  `origin/optimal-noisy`.
* **Result.** **PASS with minor observations; no FAIL of a claimed
  result.** Lemma S and its four consequences are correct. Theorem G's
  constants, exponent identity, $\varepsilon_{\max}$ and $N/N^*$ envelope
  check, and it uses no score margin. The tie corollaries are correct;
  R2-tie-amb-narrow$''$ at $h^*=2$ is settled. Proposition O is correct
  and the census reproduces exactly ($488167$ cases, $0$ bad); the general
  no-undercount claim remains a labelled conjecture. The verifier output
  matches the record; the merge into `bb8baed` is clean and there are no
  merge commits. The audited commits carry a co-author trailer naming a
  different assistant (reported only).
* **Epistemic class.** Independent audit of an analytical note with exact
  finite verification. The audit verifier is finite evidence for the
  displayed cells and arithmetic; the general statements are checked as
  written arguments against the audited imports.
* **Assumptions.** Exactly $\varepsilon=1/20$; the \#506 benchmark and
  scope lock; $B=L$ slice; $L\ge2000$; $u\ge3$; realised
  $h^*\in H_{\rm div}$; the imported statements listed above at their
  audited versions.
* **Evidence.** `verify_506_near_periodic_narrow_audit.py` (62 `[ok]`
  lines), the exact output diff of the audited verifier, the independent
  census $488167/0$, `git merge-tree` tree `d139b94`, the empty
  `--merges` log, and the commit metadata.
* **Failed approaches.** Trying to break Lemma S by a nontrivial shift
  action: the fold indices are a pure translation, and all four
  consequences follow. Trying to find a margin in Theorem G: none is
  used. Trying to make the $(4,\ge9)$ table entry non-vacuous: impossible
  with four letters. Trying to fault the census: the independent
  enumeration agrees exactly.
* **Recommended next packet.** The remaining residual
  $D<h^*M(3/14+\varepsilon)$: a mixture rounding proof that tracks
  $V$-period and the per-bin caps (Proposition O says $D$ alone is not
  enough), or a certified wrong-output cell; and a proof or
  counterexample for the $h^*=2$ no-undercount conjecture.
* **Branch and commit.** `research/506-s49-npnaudit-20261212`, based on
  `origin/optimal-noisy` at `bb8baed`; this note and
  `verify_506_near_periodic_narrow_audit.py` are committed on it. Not
  merged.
