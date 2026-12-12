# Independent audit of the near-periodic marginal note (#506, milestone 2, B = L slice, h = L)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-npmaudit-20261212`, based on `origin/optimal-noisy` at
`4bd54f3`. The auditor wrote neither the audited note nor its verifier. The
audited packet is `docs/research/near-periodic-marginal-506.md` together with
`docs/research/verify_506_near_periodic_marginal.py` at commit `f42723a` of
`origin/research/506-s49-npmarg-20261211`; the audited branch was not
edited. This audit settles no milestone, makes no Lean claim, supplies no
estimator and proves no general lower bound. Exactly
$\varepsilon=1/20$; no manuscript change.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$ and
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$, including
preprocessing and output). This audit stays on the $B=L$ branch ($h=L$)
at exactly $\varepsilon=1/20$, which is the slice the audited note treats.

Sources read on `origin/optimal-noisy` before starting:
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md)
(Theorem 3.1 under (H-GAP), $C_0=331\times10^8$, the open marginal band /
total $\ge2$ / R2 / R4 list);
[near-periodic-align-506.md](near-periodic-align-506.md) with
[near-periodic-align-audit-506.md](near-periodic-align-audit-506.md)
(Theorems 3.1, 4.1, Proposition 5.1, steps R1-R4, the read ceiling, the
failed $V_c=V_c^*$ conditioning repair);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) with
[near-periodic-open-pieces-audit-506.md](near-periodic-open-pieces-audit-506.md)
(Lemma 3.1 expectation, repaired Lemma 3.2, exponent $49/450$);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(the `out_q` specification of section 4.1 and Lemma 3.5);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md)
(the $h=L$ full-rotation read law);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^*(L,L,\delta)\le15000L(t+\ln L)$);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md)
(Definitions P and V, $X10'$, Remark 3.3'').

Companion bounded verifier:
[`verify_506_near_periodic_marginal_audit.py`](verify_506_near_periodic_marginal_audit.py)
(standard library only; exact integer and `Fraction` arithmetic throughout,
no Monte Carlo). It was written from the definitions and the audited note's
displayed formulas; it imports neither the audited verifier nor any other
shipped verifier. Recorded output is in section 9.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **imported** (proved in an accepted note),
**open**, **conjecture**.

## 0. Summary of verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem A: whole marginal band at realised $h^*=1$, zero selection tilt, unconditional | **PASS** (one one-line repair in Lemma R(iii): the $V_c$ slot rounds to $0$) |
| 2 | Theorem C: marginal folds at $h^*\ge2$ under (P-$\Delta$)+(P-M1); exact instance $M_1$ | **FAIL as printed**: (P-$\Delta$) is unsatisfiable for every $h^*\ge2$; the verifier checks a different margin. **PASS with repair** on $M_1$ for the realised-class margin $1600$ |
| 3 | Lemma R (two-sided rounding) and Lemma 4.1 (selection concentration) | Lemma R **FAIL as printed for $h^*\ge2$** (the $G$ exponent $N/M$ is not proved from (P-mean); the correct elementary bound is $N/M^2$); **PASS at $h^*=1$ and repairable under concentration**. Lemma 4.1: constants **PASS**, hypothesis and mean identity **FAIL as printed** |
| 4 | Theorem D (decline-or-correct without (H-GAP)) and the remainder list | **PASS with repairs**: the implication is valid, but the split has a tie hole ((H-GAP) is a max over all shift classes), case (iii) is vacuous as printed, and R2 is larger than stated; "Theorem C proved" is overclaimed |
| 5 | Imports at audited scope ($L\ge2000$, $u\ge3$, $h^*\in H_{\rm div}$) | **PASS with minor repairs** ($M\ge123$ unproved but unnecessary; read ceiling is $331Ls+2\sqrt L+s+2$; (P-$\Delta$) is not P-sound-compatible as printed) |
| 6 | Verifier: runs, exact where claimed, Monte Carlo labelled | **PASS with repairs** (all exact blocks are exact; [E]'s "$\Delta$-tilde premise" is not the printed definition; MC1 is automatic at $h=2$; the [C] $M\ge123$ check proves nothing) |
| 7 | Merge safety into the current `origin/optimal-noisy` tip; no merge commits | **PASS** (single signed commit; clean merge at `4bd54f3`; zero merge commits) |

## 1. What is audited

The audited note works at $h=B=L$, $\varepsilon=1/20$,
$K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$), with
$t=\log_2(1/\delta)$, $u=\lceil\max(3,t)\rceil$, $s=u+\ln L$,
$H_{\max}=\sqrt{L/\ln L}$,
$H_{\rm div}=\{h:h\mid L,\ h<L,\ h\le H_{\max}\}$,
$M_h=L/h$ and the $h=L$ full-rotation read law. A consensus read is
$Y_x=S_{x-R}$ for a uniform latent $R$, then coordinatewise noise. Aligning
to a reference $T\in\Sigma^{h^*}$ by shift $s$ gives class $u=r+s$ (with
$r$ the latent rotation), and for shift class $\kappa$ the folded counts
$n_{c,a}(\kappa)=\#\{j:S_{c-\kappa+jh^*}=a\}$.

The note states three groups of results: an unconditional closure at
$h^*=1$ (Theorem A), a two-sided rounding argument under an explicit
score margin (Lemma R, Lemma 4.1, Theorem C), and a conditional
decline-or-correct theorem without (H-GAP) (Theorem D) with the remainder
list. I re-derived each group below. I did not re-prove the imported base
branch, the `out_q` gates, the sharp lower bound or the composition
interface; I checked their uses and constants.

## 2. Item 1: Theorem A (closure at $h^*=1$)

**Statement.** At realised $h^*=1$, for every primitive $S$ and every
realised $T$, `out_q` declines if $D\ge2$ and returns a rotation of $S$
if $D=1$, with probability $\ge1-\delta/C_0$, in the inherited $O(nL)$
work.

**Re-derivation.** At $h^*=1$ there is a single shift $s=0$, so every
selection rule selects it: the consensus shifts are fixed, the per-read
tilt is identically zero, and (P-mean) holds with $0\le N/100$. If the
single bin is tied ($f^*\le1/2$), it satisfies (H-GAP-$1/4$) and imported
Theorem 3.1 of [near-periodic-decline-506.md](near-periodic-decline-506.md)
(audited PASS with repairs) gives decline with probability
$\ge1-\delta/C_0$. Otherwise $f^*>1/2$ forces a unique majority, hence
(P-M1), and Lemma R applies. On its good event $V=V^*$ and
$\hat r_{c,a}=n_{c,a}$ for $a\ne V_c$. If $D\ge2$ the rounded total is
$D\ne1$ and the total gate declines. If $D=1$, the top gate has room
($M=L\ge2000>403/60$), the caps hold ($1\le M/4$), the $V$-period gate is
automatic, the total is $1$, and Lemma 3.5 of
[near-periodic-final-506.md](near-periodic-final-506.md) (audited PASS with
repairs) identifies $[S]$. $D=0$ is impossible for primitive $S$. The
Hoeffding budget $(128/25)(u+7)\ge(7/10)u+26+3$ is exact at $u=3$ and
slope-dominated in $u$ (verifier [C] of the audited note; my $[D]$ checks
the same grid).

**Finding 1.1 (minor).** Lemma R(ii) excludes $a=V_c$, and (iii) "sums
(ii)" silently needs $\hat r_{c,V_c}=0$. This is true and one line:
on $G$, with $V_c=V^*_c$,
$X_{c,V^*}\le N[-(14/15)r_c+1/100+2/5]\le41N/100<7N/15$, so
$\max(0,X_{c,V^*})/((14/15)N)$ rounds to $0$. The audit's verifier checks
the inequality $41/100<7/15$ ([C]).

**Verdict: PASS** (Theorem A is unconditional at $h^*=1$; the proof repair
above is textual). No hidden selection hypothesis is used: at $h^*=1$ the
selection set is a singleton.

## 3. Item 2: Theorem C and the exact instance $M_1$

### 3.1 The printed (P-$\Delta$) is unsatisfiable

The note defines
$$
\tilde\Delta(S,T,h^*):=\min_{\kappa\in\mathbb Z_{h^*}}\min_{s\ne0}
\bigl(M_T(\kappa)-M_T(\kappa+s)\bigr),
\qquad M_T(\kappa)=\#\{y:S_y=T_{y+\kappa}\},
$$
and (P-$\Delta$): $\tilde\Delta\ge(5/2)\sqrt{L\ln L}$.

**Proposition (proved).** For every $h^*\ge2$, every $S$ and every $T$,
$\tilde\Delta(S,T,h^*)\le0$.

*Proof.* Fix $s\ne0$. The map $\kappa\mapsto\kappa+s$ is a permutation of
$\mathbb Z_{h^*}$, so
$\sum_\kappa\bigl(M_T(\kappa)-M_T(\kappa+s)\bigr)=0$; hence
$\min_\kappa(\cdots)\le0$, and the minimum over $s$ is $\le0$. $\square$

Consequently (P-$\Delta$) can never hold for $h^*\ge2$, and Lemma 4.1 and
Theorem C have an empty hypothesis for $h^*\ge2$. The phrase "separates
every rotation class from every shifted competitor" is exactly the
impossible uniform reading. My verifier checks the permutation identity
exhaustively on all integer arrays of length $2\le h\le5$ with entries in
$\{-2,\dots,2\}$ ([A]).

### 3.2 The exact instance $M_1$ under the printed definition

$M_1$: $L=2000$, $h^*=2$, $S=(AC)^{1000}$ with $G$ at the $400$ even
positions $0,2,\dots,798$, $T=AC$. Exact recomputation (my verifier [B]):
the fold is $\mathrm{bin}_0=[600,0,400,0]$,
$\mathrm{bin}_1=[0,1000,0,0]$, $f^*=3/5$, exact total $400$, $V^*=AC$ of
minimal period $2$, and
$M_T(0)=1600$, $M_T(1)=0$. Hence
$$
\tilde\Delta=\min(1600-0,\;0-1600)=-1600<0,
$$
so **$M_1$ does not satisfy the printed (P-$\Delta$)**. The audited
verifier's check labelled "[E] M1 Delta-tilde premise" only compares
$1600$ with $(5/2)\sqrt{L\ln L}$ (as $25\cdot L\cdot8/4\le1600^2$), i.e.
the $M_T(0)-M_T(1)$ direction; it does not compute the printed minimum.
The packet's phrase "score margin $1600$" matches that repaired quantity,
not the printed definition.

### 3.3 Lemma 4.1: constants pass, the mean identity is at the wrong class

Lemma 4.1 says: for each consensus read, with $\kappa$ its true class and
$\mathrm{sel}$ its selected shift,
$\Pr[\mathrm{sel}\ne\kappa]\le(h^*-1)e^{-E}$ and the per-pair tilt is
$\le N/100$. The Bernstein core is correct: with
$t_{\min}=(14/15)\Delta^*=(7/3)\sqrt{L\ln L}$ (using the repaired margin),
$$
E=\frac{t_{\min}^2}{2(L+t_{\min}/3)}
\ge\frac{6615}{2556}\ln L,
$$
using $r=\sqrt{\ln L/L}\le1/15$ (from $225\ln L\le L$). The derived chain
$e^E\ge100L$ from $(6615/2556-1)\cdot7\ge24/5$ is exact
($4059\cdot35\ge24\cdot2556$); my [D] checks these.

But the proof's mean identity is not the one for the stated comparison.
In $r$-aligned coordinates $\tilde Y_y=Y_{y+r}$ the clean word is $S$, so
$$
\mathbf E[\mathrm{score}(s)-\mathrm{score}(0)]
=\tfrac{14}{15}\bigl(M_T(s)-M_T(0)\bigr),
$$
independent of $r$; the text writes
$(14/15)(M_T(\kappa)-M_T(\kappa+s))$ with "true class $\kappa=-r$", which
does not match the class convention of section 1 and is false as an
identity for the selected-shift comparison. The statement also cannot be
read literally with the printed (P-$\Delta$): the hypothesis is empty
(\S3.1).

### 3.4 What survives, exactly

The intended content is recoverable at the *realised alignment class*
$$
u^*:=\arg\max_{\kappa} M_T(\kappa)
$$
(unique under the repaired margin; in $M_1$, $u^*=0$). Two facts:

* For every read, $\mathbf E[\mathrm{score}(s)]=g_K(r+s)=L/60+(14/15)M_T(r+s)$,
  independent of $r$. If $u_i=r_i+s_i$ is the selected class, then
  $\Pr[u_i\ne u^*]\le(h^*-1)e^{-E}$ with $E$ as above and
  $$
  \Delta^*(S,T,h^*):=\min_{s\ne0}\bigl(M_T(u^*)-M_T(u^*+s)\bigr)
  $$
  in place of $\tilde\Delta$. In $M_1$, $\Delta^*=1600$, and
  $25\cdot L\cdot8/4\le1600^2$ gives
  $(5/2)\sqrt{L\ln L}\le1600$ (with $\ln2000\le8$, imported).
* The fold's fixed-shift mean is $F_{c,a}=N\mu(u^*)$ with
  $\mu(u)=M_{h^*}K(V^*,a)+(14/15)n_{c,a}(u)$ for $a\ne V^*_c$; the tilt is
  $N|\mathbf E\mu(u_i)-\mu(u^*)|\le N M_{h^*}(h^*-1)e^{-E}\le N/100$.

**Verdict: FAIL as printed** ((P-$\Delta$) unsatisfiable; Lemma 4.1's
identity). **PASS with the repair** (margin at $u^*$, $M_1$ with $1600$),
which is what the audited verifier actually checks.

## 4. Item 3: Lemma R and Lemma 4.1 constants

### 4.1 Lemma R: the displayed algebra is correct

Re-derived with $N=\lceil16Ls\rceil$, $M=M_{h^*}$, $N/M=16sh^*$:

* Hoeffding per pair, union over $4h^*$ pairs:
  $\Pr[G^c]\le8h^*\exp(-2(2N/5)^2/(NM))$.
  The coefficient is $(8/25)N/M=(128/25)sh^*$: correct *given* that $C[c][a]$
  is a sum of $NM$ independent width-$1$ summands.
* (i) $F_{V^*}-F_a=(14/15)N(n_{V^*}-n_a)=(14/15)Nm_c$; the empirical gap
  is $\ge N(14/15-4/5-1/50)=17N/150>0$: correct.
* (ii) $|X-(14/15)Nn|\le N(1/100+2/5)=41N/100$ and
  $(41/100)/(14/15)=123/280<1/2$: correct.

### 4.2 The $G$ probability is not proved from (P-mean)

The claim "each $C[c][a]$ is a sum of $NM_{h^*}$ independent width-1
summands" is not true under data-selected shifts. Write
$C[c][a]=\sum_{i=1}^N g(Y_i)$, where $g(Y_i)$ is the bin-$c$ count of $a$
after read $i$'s selected shift. The $Y_i$ are independent, but within a
read the summands are coupled by the selected shift (and by the latent
rotation). Hoeffding for $N$ independent $[0,M]$-valued terms gives only
$$
\Pr[|C-\mathbf E C|\ge t]\le2e^{-2t^2/(NM^2)},
\qquad t=2N/5:\quad \tfrac{8}{25}\frac{N}{M^2},
$$
a factor $M$ weaker than the claimed $(8/25)N/M$. My [C] records the
arithmetic.

* At $h^*=1$ the shift is unique, so $g$ is the full-read count of $a$ and
  $\mathrm{Var}(g)\le M/4$ (the mean given $r$ is constant in $r$);
  Bernstein gives the claimed exponent. Theorem A is unaffected.
* For $h^*\ge2$, let $u_i$ be the selected class. Given $u_i$ (and the shift),
  the $M$ indicators are independent, and
  $\mathbf E[g\mid u_i]=\mu(u_i)$. Hence
  $\mathrm{Var}(g)\le M/4+\mathrm{Var}(\mu(u_i))
  \le M/4+M^2\Pr[u_i\ne u^*]$.
  With the repaired concentration $\Pr[u_i\ne u^*]\le(h^*-1)e^{-E}$ and
  $e^E\ge100L$, one gets $M^2(h^*-1)e^{-E}\le M/100$, so
  $\mathrm{Var}(g)\le(1/4+1/100)M$ and the claimed $N/M$ exponent is
  recovered (with slightly adjusted constants; my [C] checks the
  inequality $M^2(h^*-1)/(100L)\le M/100$).

So Lemma R's conclusion is true at $h^*=1$ and repairable under
concentration, but **not** from (P-mean) alone: (P-mean) constrains only the
mean of $\mu(u_i)$, not its variance. A symmetric spread of $\mu$ around the
realised class satisfies (P-mean) with a large $\mathrm{Var}(\mu)$. This is
exactly the R2 item that the note says is bypassed.

### 4.3 Lemma 4.1 constants

$E/\ln L=6615/2556$ and the tilt chain are exact ([D]); $1/15$ is a valid
bound on $\sqrt{\ln L/L}$ for $L\ge2000$. The constant is not the issue;
the class at which the margin is taken is (\S3).

**Verdict: Lemma R's displayed constants PASS; its $G$ probability FAIL as
printed for $h^*\ge2$, PASS at $h^*=1$, repairable under concentration.
Lemma 4.1: constants PASS, statement/proof FAIL as printed.**

## 5. Item 4: Theorem D and the remainder list

**Case split.** Suppose $h^*\in H_{\rm div}$ and $D\ge1$. (H-GAP-$\gamma$)
is the condition on the maximum over **all** shift classes $\kappa$ of the
fold, not only the realised one. If it holds with $\gamma$ in the proved
budget range, case (i) applies. If it fails, the split is not exhaustive:
a bin tied at the *realised* class violates (P-M1), and it can coexist with
(H-GAP) failing because another class $\kappa$ is unanimous (then no case
applies). If no bin is tied at the realised class, every bin has a unique
maximum (margin $\ge1$), i.e. (P-M1); then $h^*=1$ is case (ii), and
$h^*\ge2$ with (P-$\Delta$) is case (iii). The remaining cases are the
ambiguous-selection corner plus the realised-tie / other-class-uniform
corner.

**The tie claim.** The note's summary says (i) "covers all tied bins". That
does not follow from the imported definition: a tied realised bin satisfies
$\max_a n_{c,a}(0)=M/2$, but (H-GAP) needs
$\max_{\kappa,a}n_{c,a}(\kappa)\le(3/4-\gamma)M$, and another class can be
unanimous. Count shape: $h^*=2$ with
$n_{0,\cdot}(0)=(M/2,M/2,0,0)$ and $n_{0,\cdot}(1)=(M,0,0,0)$; it is
realisable by a primitive $S$ (even positions a primitive balanced
$A/C$ word, odd positions all $A$). The decline audit's phrase "tied bin
satisfies (H-GAP-$1/4$)" uses the realised class only and is not the
definition. This R3 remnant is not named in the remainder list.

**Notational clash on $f^*$.** The note's $f^*=3/5$ for $M_1$ is the top
frequency of the realised fold. The decline note's $f^*$ (and the imported
marginal-band definition) is the maximum over shift classes; for $M_1$ it
is $1$ (bin $0$ at $\kappa=1$ is all $C$). So $M_1$ is outside (H-GAP)
because of the shifted class, not because $3/5$ defeats a uniform gap; the
label "marginal" refers to the realised fold only. The exact $M_1$
computations are unaffected.

**What is overclaimed.** With the printed (P-$\Delta$), case (iii) is
vacuous for every $h^*\ge2$ (\S3.1), so Theorem D as printed reduces to
(i) plus the non-tied part of (ii), and the headline "(iii) Theorem C;
marginal and high-frequency folds with separated reference" and the
summary line "Theorem C closes marginal folds at any $h^*\ge2$" are not
established. With the repaired margin (\S3.4) case (iii) is nonvacuous on
$M_1$.

**Is the remainder list exact?** In outline it is close, with two
additions. R2 must contain not only the ambiguous-selection mean tilt but
also (a) the repair of (P-$\Delta$) to the realised class and (b) the
variance step needed for Lemma R's $G$ event (\S4.2). R3 (realised ties
whose other classes are not uniformly gapped) must be named, or reduced to
(i) by a new argument. The $V$-event bias flagged in
[near-periodic-align-audit-506.md](near-periodic-align-audit-506.md) §5.2
also lives in R2; under (P-M1) Lemma R handles it in the covered cases.
R4/(GUARD) (coupled-guard line), $X10'$ (subclasses only) and (P-sound)
are unchanged and correctly stated. $M_1$'s "verified finite" status is
evidence for the repaired premise only.

**Verdict: PASS with repairs** for the remainder list; **FAIL** for the
"proved" label of Theorem C and the claim that (iii) already covers
separated marginal folds.

## 6. Item 5: imports at audited scope

The note states $L\ge2000$, $u\ge3$ and realised $h^*\in H_{\rm div}$, and
the imports are used with those ranges: decline Theorem 3.1 (audited PASS
with repairs; it needs (H-GAP) and $L\ge2000$), $C_0=331\times10^8$, the
read ceiling, `out_q` of
[near-periodic-final-506.md](near-periodic-final-506.md) §4.1 and Lemma
3.5 (audited), the $h=L$ read law, the open-pieces Lemma 3.1 expectation
$g_K(u)=L/60+(14/15)M(u)$ (audited PASS), composition Definitions P/V,
$X10'$ and Remark 3.3'' (audited status OPEN).

Three bookkeeping repairs, all inherited or cosmetic:

1. **Read ceiling.** Selection is $D'\lceil7000s\rceil\le314Ls+2\sqrt L$
   ($D'\le2\sqrt L$, $14000\sqrt L\le314L$ for $L\ge2000$), seeds
   $\lceil s\rceil\le s+1$, consensus $\lceil16Ls\rceil\le16Ls+1$, so the
   total is at most $331Ls+2\sqrt L+s+2$, not $331Ls+2\sqrt L+2$. The guard
   range $n\ge350Ls$ covers it
   ($331\cdot2000\cdot10+90+10+2\le350\cdot2000\cdot10$; my [E]).
2. **$M\ge123$.** Theorem C says $M\ge123>403/60$. Only
   $M\ge\sqrt{L\ln L}$, $h^*\le H_{\max}$ and $\ln L\ge7$ give
   $M\ge\sqrt{14000}>118$, which already suffices ($118\cdot60>403$; my
   [E]). The $123$ is unproved but unnecessary.
3. **(P-sound)-compatibility.** The note says (P-$\Delta$) and (P-M1)
   "assume no unproved interface and no false identity". (P-$\Delta$) as
   printed is a false identity for $h^*\ge2$ (\S3.1), so this sentence
   needs the repaired definition. Both premises are exact-word properties
   of $(S,T)$, checkable in the analysis in $O(h^*L)\subseteq O(L^{3/2})$
   time from the exact truth, not by the estimator from the reads; the note
   says "checkable from $(S,T)$ alone", which is accurate only in that
   sense.

**Verdict: PASS with minor repairs.**

## 7. Item 6: the verifier

`python3 docs/research/verify_506_near_periodic_marginal.py` runs in under a
second and prints `OK` (replayed in `/tmp`; the audited branch was not
edited). Blocks [A]-[E] use integers and `Fraction`s only; the two lines
labelled `[MC]` use `random` and floating point and are explicitly
corroboration only, never used in a proof. Specific points:

* **[E] "M1 Delta-tilde premise"** checks $25\cdot L\cdot8/4\le1600^2$,
  i.e. the margin $M_T(0)-M_T(1)=1600$. It does not check the printed
  $\tilde\Delta=\min_\kappa(\cdots)$, which is $-1600$ ([B] of my verifier).
* **[C] "caps M>=4: M>=123 in range"** is a comparison with $4$, not a
  proof that $M\ge123$; as noted, $M\ge118$ is what the imports give and
  it suffices.
* **[MC] misalign on $M_1$** tests `score_best(Y,T,h) != r % h`. At $h=2$
  the score maximiser is $s=-r\equiv r\pmod2$, so the condition is
  automatically false for every read and the test carries no information;
  the folding class is $u=r+s=0$ (it is not tested); $s\ne r$ is
  automatic because $s=-r\equiv r\pmod2$ ([E] of my verifier).
* **[MC] end-to-end decline** runs at $L=200$, below the audited branch
  ($L\ge2000$); it is labelled corroboration only.
* The exact primitivity, fold, total, period and $M_T$ checks are
  meaningful finite evidence for $M_1$.

**Verdict: PASS with repairs** (fix the [E] premise check, the [C] label,
and the MC1 event; the MC lines are correctly labelled as corroboration).

## 8. Item 7: merge safety

`f42723a` is a single commit with parent `dd03972`;
`git log --oneline origin/optimal-noisy..f42723a` at the current tip
`4bd54f3` lists exactly `f42723a`, and
`git log --merges --oneline origin/optimal-noisy..f42723a` is empty.
`git merge-tree --write-tree origin/optimal-noisy f42723a` exits $0$ with no
conflicts, and the merged tree passes `python3 scripts/check-research-docs.py`
and the audited verifier. The commit is signed (`%G?` is `U`, key
`1BEDDF96D7B1BA2B`, matching `user.signingkey`; the key's trust is not
certified locally). Only the two docs/research files are added.

**Verdict: PASS.**

## 9. Finite verifier

`python3 docs/research/verify_506_near_periodic_marginal_audit.py`
(standard library only; exact `Fraction`/integer arithmetic, no Monte
Carlo). Recorded output:

```
[ok] [A] permutation identity: min_kappa(M(kappa)-M(kappa+s)) <= 0 on all integer arrays h=2..5, entries -2..2: sum_kappa(M(kappa)-M(kappa+s)) = 0 for every s != 0
[ok] [A] hence (P-Delta) as printed can never hold for h* >= 2: (5/2)sqrt(L lnL) > 0
[ok] [B] M1 primitive: brute force over proper divisors
[ok] [B] M1 fold 600/400: bin0=[600, 0, 400, 0] bin1=[0, 1000, 0, 0]
[ok] [B] M1 f*=3/5 marginal and exact total 400: 1/2<3/5<3/4, total=400>=2
[ok] [B] M1 M_T=(1600,0), V*=AC of minimal period 2: M_T=[1600, 0]
[ok] [B] printed tilde-Delta = min over kappa = -1600: (P-Delta) FAILS on M1: min(1600-0, 0-1600)=-1600
[ok] [B] repaired margin at the realised class is 1600 >= (5/2)sqrt(L lnL): 25*2000*8/4=100000 <= 2560000 (ln2000<=8)
[ok] [C] claimed coefficient (8/25)*(N/M) = (8/25)*16sh* = (128/25)sh*: 8/25 times 16 = 128/25
[ok] [C] block-Hoeffding coefficient is 8/25 on N/M^2, not N/M: 2t^2/(NM^2), t=2N/5
[ok] [C] the two coefficients differ by the factor M >= 118: so the printed proof is short by a factor M at every h*>=2
[ok] [C] V-slot rounds to 0: 41/100 < 7/15 and 14/15-41/50 = 17/150: 140-123=17>0
[ok] [C] variance repair at h*=2: M^2(h*-1)/(100L) <= M/100: 1/2 <= 1000
[ok] [C] variance repair at h*=4: M^2(h*-1)/(100L) <= M/100: 3/4 <= 500
[ok] [C] variance repair at h*=16: M^2(h*-1)/(100L) <= M/100: 15/16 <= 125
[ok] [C] variance repair at h*=123: M^2(h*-1)/(100L) <= M/100: 122/123 <= 2000/123
[ok] [D] Bernstein exponent E/lnL = (49/9)*(135/284) = 6615/2556: r <= 1/15
[ok] [D] r-bound: 225*lnL <= 225*8 <= 2000: ln2000<=8
[ok] [D] tilt chain: (6615/2556-1)*7 >= ln100 needs 4059*35 >= 24*2556: 142065 >= 61344
[ok] [D] Theorem C small-h grid u=3..8, h=2..16 has positive slack: worst slack 713/10 at u=3, h=2
[ok] [D] Theorem C u-slope: (128/25)h >= 7/10 for h >= 2: 10.24 >= 0.7
[ok] [D] Theorem C large-h base u=3,h=17,ln h=3: (128/25)*17*11 >= 33.1: 23936/25
[ok] [E] M >= 118 suffices for the top gate: 118*60 > 403: the note's 123 is unproved but unnecessary
[ok] [E] read ceiling is 331Ls+2sqrtL+s+2, not +2: selection 314Ls+2sqrtL, seeds s+1, consensus 16Ls+1
[ok] [E] guard range covers the ceiling: 331Ls+2sqrtL+s+2 <= 350Ls: 6620102 <= 7000000
[ok] [E] at h=2, s = -r = r (mod 2): the audited MC1 condition is automatic: no information in MC1
[ok] [F] M1: decline-convention f* = 1, realised-class f* = 3/5: max over kappa of n_{0,a}(kappa) is bin 0 at kappa=1
[ok] [F] tie shape primitive: even A^500C^500, odd A
[ok] [F] bin 0 tied at realised class 0 and unanimous at kappa=1: n(0)[0]=[500, 500, 0, 0] n(1)[0]=[1000, 0, 0, 0]
OK: all near-periodic marginal audit checks passed
```

The exact blocks are finite evidence for the displayed identities; the
all-parameter statements are the arguments in sections 2-5.

## 10. Limitations

* I did not re-prove the imported base branch, `out_q` gates, read law,
  sharp lower bound or composition interface; I checked their uses and
  constants only.
* The variance objection of \S4.2 shows that Lemma R's proof does not
  establish its $G$ bound from (P-mean); I do not exhibit an explicit
  in-branch configuration where $G$ actually fails, and the note's
  concentration route (once repaired) plausibly closes it.
* The (P-$\Delta$) finding is a statement about the printed definition;
  the natural realised-class repair is mine, not the note's.
* No statement is made about $B>L$, a length selector, Lean or milestone
  completion.

## 11. Ledger

* **Question.** Adversarially audit the near-periodic marginal note (#506
  milestone 2, $B=L$ slice, $h=L$, near-periodic branch): Theorem A at
  $h^*=1$; Theorem C under (P-$\Delta$)+(P-M1) and the exact instance
  $M_1$; Lemma R and Lemma 4.1 constants and Hoeffding slopes; Theorem D's
  case split and remainder list; imports at audited scope; the verifier;
  merge safety.
* **Result.** Item 1 PASS. Items 2-3 FAIL as printed: (P-$\Delta$) is
  unsatisfiable for $h^*\ge2$ (the minimum over $\kappa$ of permutation
  differences is $\le0$), the verifier checks only the $M_1$
  realised-class margin $1600$, Lemma 4.1's mean identity is at the wrong
  class, and Lemma R's $G$ exponent $N/M$ is not available from
  (P-mean) alone (the honest elementary bound is $N/M^2$; under
  concentration it is recovered). Item 4 PASS with repairs: the
  implication is valid, but the split leaves the realised-tie case
  unnamed, (iii) is vacuous as printed, and R2 is larger than stated.
  Item 5 PASS with minor repairs. Item 6 PASS with repairs.
  Item 7 PASS.
* **Epistemic class.** Independent audit of an analytical research note:
  re-derived proofs, exact finite arithmetic, quantifier and constant
  reconciliation. No Lean, no estimator, no lower bound, no milestone.
* **Assumptions.** The #506 benchmark and scope lock; exactly
  $\varepsilon=1/20$; primitive circular truth; $h=B=L$ for the audited
  claims; $L\ge2000$; $u\ge3$; realised $h^*\in H_{\rm div}$; Definition P
  with Definition V; the audited sources at their corrected statements,
  including the sharp $B=L$ lower bound.
* **Evidence.** The audited note and verifier at `f42723a`; the context
  notes and audits listed in the header; the re-derivations in sections
  2-6; the independent verifier output in section 9.
* **Failed approaches.** Reading (P-$\Delta$) as a condition at the
  realised class (it is not what is printed); treating the $NM$ indicators
  as independent (they are coupled by the per-read shift); checking
  $M_1$'s margin without evaluating the second direction of the minimum
  (which is negative); treating the MC1 condition $s\ne r$ as a test of
  the folding class (at $h=2$ it is automatic).
* **Recommended next packet.** (i) Repair (P-$\Delta$) to the realised
  class $u^*$ and re-prove Lemma R's $G$ event under that concentration
  (the variance bound in \S4.2 is the missing step), or find an explicit
  ambiguous-selection cell. (ii) Complete the exact mixed-selection search
  to a certified refutation cell, with realisability and a Cantelli lower
  bound. (iii) `(GUARD)` (R4) stays with the coupled-guard line; $X10'$
  stays open.
* **Branch and commit.** `research/506-s49-npmaudit-20261212`, based on
  `origin/optimal-noisy` at `4bd54f3`; this note and
  `verify_506_near_periodic_marginal_audit.py` are committed on it (see
  `git log -1`). Not merged.
