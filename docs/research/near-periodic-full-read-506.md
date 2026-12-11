# Near-periodic full-read decoding at 5%: period selection, folding at the sharp count, and the residual-correlation boundary (#506)

Status: **research note, independently audited** in
`near-periodic-full-read-audit-506.md`: the period-candidate inequalities pass
with hypothesis repairs; **the minimal-period selection lemma fails as stated**
(in-range counterexample `L = 2000`, `p = 2`, `r = 249`, `h = 8`); the folding
core passes with repairs; **defect extraction fails as stated** (the sign rule
has constant false positives and multi-defect bins lose letters); the `O(nL)`
work accounting fails as written but looks repairable; the residual identity
passes and the `r = 2` spike passes with a repair; the quotient-step labels
(`O(nL log L)` proved, `O(nL)` open, obstruction a conjecture) are correct.
Earlier status: **research note, not independently audited**, session 49, 2026-12-11,
branch `research/506-s49-bldecode5-20261211`, prepared by SubQ Savant 1.4 Free
(managed agent identity, Subquadratic). No Lean, no merge, no manuscript or
slide change. This note does **not** solve milestone 2 and does **not** give an
$O(nL)$ decoder for every near-periodic truth. It proves a period-selection
criterion, a folding stage at the sharp read count for one range of periods,
and an exact identity that isolates the remaining quotient data as a sparse
cyclic correlation; the last step is reduced to the known convolution
barrier, not solved.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly $\varepsilon=1/20$ symmetric
substitution). Scope lock followed: primitive circular singleton own-length
$L$-spectrum fibre truths of unknown length $h\ge L\ge2$, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, estimator gets
neither $h$ nor $B$. This note is about the $B=L$ branch ($h=L$, hence the
singleton fibre is automatic by Lemma 1.1 of
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)); no length
selector is supplied or claimed.

Accepted notes read and used:
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) and its audit
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
(the sharp scale $N^*(L,L)=\Theta(L(t+\ln L))$);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
and its audit [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md)
(the $O(nL)$ 9-mer front end, the fixed-width-spectrum obstruction, the
pair front end);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
and its audit [alignability-split-audit-506.md](alignability-split-audit-506.md)
(alignment under (H), folding given $d$ for $r=1$, the uncovered near-periodic
set);
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md),
[sparse-dense-audit-506.md](sparse-dense-audit-506.md),
[block-histogram-barrier-506.md](block-histogram-barrier-506.md) and
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(restricted-model barriers and sparse-defect reconstruction).

Companion bounded verifier:
[`verify_506_s49_bldecode5.py`](verify_506_s49_bldecode5.py) (standard
library only; exact `Fraction`/integer arithmetic except where a line is
labelled numeric). Recorded output is in §7.

## 0. Result

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ for $a\ne b$,
$M_{ch}=K^{-1}$ with $M_{ch}(a,a)=59/56$, $M_{ch}(a,b)=-1/56$,
$\alpha=59/56$, $t=\log_2(1/\delta)$, and $S$ is a primitive circular DNA word
of length $h=L$. Indices are in $\mathbf Z_L$. Write
$D_g=\#\{x:S_x\ne S_{x+g}\}$ for the cyclic Hamming distance at shift $g$,
and $Q_g(a,b)=\#\{x:S_x=a,\ S_{x+g}=b\}$ for the labelled pair counts.

**Near-periodic class here.** There are $p\mid L$ with $2p\le L$, a word
$W\in\Sigma^p$ of minimal period $p$ with $p$ minimal (absorbing any
smaller period of $W$ into $p$ does not change $E$), and a defect set
$E\subseteq\mathbf Z_L$ with $r=|E|\le L/(4p)$, such that
$S_x=W_{x\bmod p}$ for every $x\notin E$. (Defect positions carry an
arbitrary letter different from $W_{x\bmod p}$.) This is the packet's
near-periodic class with the explicit constant $r\le L/(4p)$.

- **Theorem A (period candidates; proved here, §2).** Put $M=L/p$.
  (i) $D_p\le2r$. (ii) If $h\mid L$ and $h\nmid p$, then
  $D_h\ge M\,d_W(h\bmod p)-2r\ge2M-2r$, where
  $d_W(s)=\#\{c:W_c\ne W_{c+s}\}\ge2$ for $s\not\equiv0\ (p)$.
  (iii) If $r\le M/4$ then $3D_p\le D_h$ for every divisor $h<p$ of $L$
  (strict when $r<M/4$). Hence $p$ satisfies the necessary condition
  $D_p\le L/(2p)$ and the factor-three drop
  $D_p\le\frac13\min_{h\mid L,\,h<p}D_h$; the divisors satisfying both
  conditions number at most $\log_3(L/2)+1=O(\log L)$ (each drops the
  running minimum by a factor of three, and all $D_h\ge2$ for primitive
  $S$). The criterion is evaluated exactly from the pair counts $Q_g$
  (front end of §4, already paid for in the $O(nL\log L)$ total). Among
  the candidates, §3 folding validation selects $p$ (§2, Lemma 2.5).
- **Theorem B (folding given a selected period; proved here, §3).** Let
  $L\ge2000$, $0<\delta\le1/8$, $p\mid L$, $p\le\sqrt{L/\ln L}$,
  $M=L/p$, and suppose $S$ is $p$-periodic off $r\le M/4$ positions. Then a
  deterministic estimator given only $L,\delta$ and
  $n=\lceil C_f L(t+\ln L)\rceil$ reads runs in worst-case $O(nL)$ word-RAM
  time and returns $W$ up to rotation together with the multiset of defect
  residues and letters with probability $\ge1-\delta$, for an absolute
  constant $C_f$.
- **Proposition C (pair residual; proved here, §4).** For every $g$ and
  letters $a,b$,
  $$
  P_g(a,b):=Q_g(a,b)-B_{g\bmod p}(a,b)
  =\sum_{\substack{y,y'\in E\\y-y'=g}}\alpha_{y'}(a)\alpha_y(b),
  $$
  where $B_\delta$ is the $w\otimes w$, $w\otimes\alpha$ and $\alpha\otimes w$
  part (depending only on $\delta=g\bmod p$, hence computable from $W$ and
  the defect-type counts of §3) and
  $\alpha_y(a)=\mathbf 1[a=S_y]-\mathbf 1[a=W_{y\bmod p}]$. Hence $P$ is
  supported on $E-E$, a set of at most $r^2$ residues. For $r=2$ with defects
  at $e_1,e_2$, $g_{12}=e_2-e_1$, the residual is a single spike:
  $P_{g_{12}}(a_1,a_2)\in\{1,2\}$, $P_{-g_{12}}(a_2,a_1)\in\{1,2\}$, and
  $P_g=0$ off $\{0,\pm g_{12}\}$.
- **Corollary D (the quotient step is cyclic correlation; §4).** Estimating
  $R_g$ for all $g$ requires all $L$ cyclic correlations of the read's letter
  indicators. The exact-integer-convolution route costs
  $O(nL\log L)$ word-RAM (the same barrier recorded in
  [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  §5.2 and [sparse-dense-audit-506.md](sparse-dense-audit-506.md) §2.4), and
  no $O(nL)$ algorithm is known. Under the standard word-RAM convolution
  conjecture the all-lag route is not $O(nL)$; this is a labelled
  **conjecture**, not a proved lower bound. The two-defect family
  $S_d=A^{L-2}C^2$ is the $r=2$ instance, so any $O(nL)$ solution of the
  near-periodic class would settle the open two-defect case.

What remains: the quotient step of §4 for $r\ge2$, and periods
$p>\sqrt{L/\ln L}$ (equivalently $M<\sqrt{L\ln L}$). No impossibility is
proved for either.

## 1. Setting and notation

The read law: $Y_x=S_{x+R}$ for a uniform latent $R\in\mathbf Z_L$, then each
coordinate independently passes through $K$; $q_S(y)=\frac1L\sum_r\prod_iK(S_{i+r},y_i)$.
At $h=L$ every read is a full noisy rotation of the whole circular truth.
This is the structural fact used throughout.

For a word $V$ of length $L$ and shift $g$,
$D_g(V)=\#\{x:V_x\ne V_{x+g}\}$; this is rotation invariant, so a read gives
a read of $D_g(S)$ through the noisy channel. Exact per-coordinate constants
(verified exactly in §7 and in the earlier notes):
$$
\mu=\sum_yK(u,y)^2=\frac{271}{300},\quad
p_0=1-\mu=\frac{29}{300},\quad
p_\ne=\sum_yK(u,y)K(v,y)=\frac{29}{900}\ (u\ne v),
$$
so for two independent noisy copies of clean letters $u,v$,
$\Pr[Y=Y']=\mu$ if $u=v$ and $p_\ne$ if $u\ne v$; hence
$$
\mathbf E\big[\mathbf 1[Y_x\ne Y'_{x+g}]\big]
=p_0+\frac{196}{225}\,\mathbf 1[S_x\ne S_{x+g}],
\qquad \frac{196}{225}=\lambda^2=(1-p_\ne)-p_0 .
$$

A word is *primitive* if it is not a power of a shorter word. All truths are
primitive circular words; the output is a rotation class.

## 2. Period selection

**Lemma 2.1 (upper bound at the true period).** If $S_x=W_{x\bmod p}$ off a
defect set $E$ with $|E|=r$, then $D_p\le2r$.

*Proof.* If $S_x\ne S_{x+p}$, then $x\in E$ or $x+p\in E$, since off $E$ both
terms equal $W_x$. There are at most $2r$ such $x$. ∎

**Lemma 2.2 (lower bound away from multiples of $p$).** Let $h\mid L$,
$h\nmid p$, and let $s=h\bmod p$. Then
$$
D_h\ \ge\ M\,d_W(s)-2r,\qquad M=L/p,\quad
d_W(s)=\#\{c\in\mathbf Z_p: W_c\ne W_{c+s}\}.
$$
Since $p$ is the minimal period of $W$ and $s\not\equiv0\ (p)$,
$d_W(s)\ge2$ (Lemma 2.3), so $D_h\ge2M-2r$ whenever $h\nmid p$.

*Proof.* For $x\notin E\cup(E-h)$, we have $S_x=W_x$ and
$S_{x+h}=W_{x+h}=W_{x+s}$, so $S_x\ne S_{x+h}$ exactly when $W_x\ne W_{x+s}$.
The number of $x$ with $x\notin E\cup(E-h)$ in each residue class mod $p$ is
at least $M-2r$ (counting the pair $(x,x+h)$: each $x$ in the excluded set is
charged to a defect, each defect to at most two such $x$'s, since $h\ne0$).
Summing $d_W(s)$ over the $M$ positions per class gives the bound. The last
sentence is the minimality of $q$ as period of $W$. ∎

**Lemma 2.3 (factor-three separation).** If $r\le M/4$, then for every divisor
$h$ of $L$ with $h<p$,
$$
D_h\ \ge\ 2M-2r\ \ge\ 6r\ \ge\ 3D_p .
$$
The middle and last inequalities are strict when $r<M/4$.

*Proof.* $d_W(s)\ge2$ for $s\not\equiv0\ (p)$: follow the cycle
$c,c+s,c+2s,\dots$ in $\mathbf Z_p$. If there were exactly one mismatch,
say at $c$, then $W_{c+js}=W_{c+(j+1)s}$ for every other $j$, so all
letters on the cycle are equal, including $W_c=W_{c+s}$, contradicting the
mismatch. Hence $D_h\ge2M-2r$, and $2M-2r\ge6r$ is $r\le M/4$; finally
$D_p\le2r$. ∎

**Corollary 2.4 (candidate generation).** Call a divisor $h$ of $L$ a
*candidate* if $D_h\le L/(2h)$ and (with $h_1=1$ allowed as first) $D_h$ is
at most one third of the minimum of $D_{h'}$ over divisors $h'<h$. Then:
(a) $p$ is a candidate provided $r\le M/4$; (b) there are at most
$\log_3(L/2)+1$ candidates.

*Proof.* (a) $D_p\le2r\le M/2=L/(2p)$, and by Lemma 2.3 every divisor
$h<p$ (all non-multiples of $p$) has $D_h\ge2M-2r\ge3M/2\ge3D_p$.
(b) In increasing order each candidate after the first has $D$ at most one
third of the previous minimum, hence at most one third of the previous
candidate. All $D_h\ge2$: $D_h=0$ would make $S$ invariant under shift $h$,
hence imprimitive, and $D_h=1$ is excluded by the cycle argument of
Lemma 2.3 applied to $S$ itself. Starting from $D\le L$ gives the bound. ∎

**Lemma 2.5 (selection among candidates).** Fold each candidate $h$ in the
range of Theorem B by §3 and validate: (V1) the recovered word
$\widehat W_h$ has minimal period exactly $h$; (V2) every bin's top letter
frequency is at least $3/5$; (V3) the rounded defect count
$\widehat r_h$ satisfies $\widehat r_c\le (L/h)/4$ in every residue class.
Among validated candidates choose one of minimal $\widehat r_h$ (ties:
smallest $h$). Then the chosen candidate is $p$, provided the §3 folding
guarantees hold for candidates whose per-class majority frequency is at
least $3/5$ (the same proof with $3/4$ replaced by $3/5$; alignment gaps
scale by the margin).

*Proof.* $p$ validates: $r_c\le r\le M/4$, clean majority frequency
$\ge3/4$, $\widehat W_p=W$ has minimal period $p$, $\widehat r_p=r$.
A multiple $mp$ ($m>1$) has $\widehat W_{mp}=W$ repeated $m$ times, of
minimal period $p<mp$, so it fails (V1) (or is outside the §3 range and is
skipped). A divisor $h\nmid p$ has exact folding defect count at least
$M-r$: some step-$s$ cycle of $W$ ($s=h\bmod p$, $s\ne0$) is nonconstant,
and the positions of its minority residues contribute at least $M$
positions to $h$-folding defects, at most $r$ of which the true defects can
convert to the majority letter (finite-checked in §7, item (iv)). Since
$r\le M/4$, this exceeds $r$ (strictly, also when $r=0$). ∎

**From reads.** The $D_h$ are exact integers on the good event of the pair
front end (exact $Q_g$ at the sharp count, §4), so Corollary 2.4 and
Lemma 2.5 apply verbatim with no extra samples; their cost is the
$O(nL\log L)$ front end already charged in §4. The exact-word inequalities
of Lemmas 2.1–2.3 and Lemma 2.5(iv) are checked exhaustively for small
cases in §7.

## 3. Folding at the sharp read count

Fix $p\mid L$ with $M=L/p$, and suppose $S$ is $p$-periodic off a defect set
$E$, $|E|=r\le M/4$. We do not need $p$ to be minimal: any accepted period
works. The algorithm:

1. Fold each read mod $p$: $F_j[c][a]=\#\{x\equiv c\ (p):Y_j(x)=a\}$,
   $c\in\mathbf Z_p$. One pass per read, $O(L)$.
2. Partition the reads into groups of $G_1=\Theta(\ln L)$ reads. In each
   group, take the folded majority of the first read as a template $T$
   (exact in all bins with probability $\ge1-pe^{-M/8}\ge0.999$ for
   $L\ge2000$, by Lemma 3.1), align the group reads to $T$ by maximizing
   $\mathrm{score}_j(s)=\sum_c F_j[c][T_{c+s}]$ over $s\in\mathbf Z_p$ (all
   shifts at once by exact cyclic convolution of the four histograms with
   the four indicator sequences of $T$, $O(p\log p)$ per read), and take
   the per-bin majority over the aligned group reads as the group template.
   Align the $\Theta(t+\ln L)$ group templates to their medoid (the template
   maximizing total best-shift matches; exact templates win by the margin
   argument in Proposition 3.4) and take the per-bin majority as $T$.
3. Align all reads to $T$ as in step 2, aggregate the aligned histograms.
4. Output $T$ up to rotation and, for each bin $c$ and letter $a\ne T_c$,
   the sign of the accumulated log-likelihood ratio of Lemma 3.3; positive
   entries are defect residues with letters.

**Lemma 3.1 (bin majority).** In one folded read, bin $c$ holds $M$ letters:
$M-r_c$ copies of $W_c$ ($r_c$ defects there), $r_c$ defect letters, and
independent 5% noise. The difference $Z$ between the count of $W_c$ and the
count of any fixed other letter has mean at least $\frac{14}{15}(M-2r_c)$
and variance at most $M/2$, so it is positive except with probability at
most $e^{-M/8}$ (Bernstein). With $G=\lceil c\ln L\rceil$ reads per
alignment group the majority letter of the bin is $W_c$ except with
probability at most $e^{-cM\ln L/8}=L^{-cM/8}$, and over all $p$ bins at
most $pL^{-cM/8}$, which is at most $\delta$ in the range
$M\ge\sqrt{L\ln L}$.

*Proof.* Per position of the bin, the increment of $Z$ is
$\mathbf 1[Y=W_c]-\mathbf 1[Y=a]$. At a clean $W_c$ position its mean is
$19/20-1/60=14/15$ and its variance is $43/450$; at a defect of letter $a$
the mean is the negative of that; at any other position the mean is $0$.
Since $r_c\le r\le M/4$, the mean is at least
$\frac{14}{15}(M-2r_c)\ge\frac{7}{15}M$. Bernstein with range $1$ and
variance at most $M/2$ gives failure at most
$\exp\big(-\frac{(7M/15)^2}{2(M/2+(7M/15)/3)}\big)\le e^{-M/8}$. Aggregating
$G$ independent reads multiplies the exponent by $G$. ∎

**Lemma 3.2 (alignment to an exact template).** Suppose $T=W$ exactly (in
some rotation). For a read $j$ and a shift $s\ne0$,
$$
\mathbf E[\mathrm{score}_j(0)-\mathrm{score}_j(s)]
\ \ge\ \tfrac{14}{15}M\,d_W(s)-2r ,
$$
uniformly in the latent rotation. The score difference is a sum of
independent bounded terms supported on the $M\,d_W(s)$ positions in disagreeing
bins, with variance at most $M\,d_W(s)$. Hence the correct shift beats $s$
except with probability at most $e^{-cMd_W(s)}\le e^{-2cM}$, and beats every
shift except with probability at most $p\,e^{-2cM}$.

*Proof.* For a position $x$ whose true letter is $u$ and whose template entry
is $v$, the observed letter contributes $1$ if $Y_x=v$: probability $19/20$
if $u=v$, $1/60$ if $u\ne v$. In a bin where $W_{c+s}\ne W_c$, a clean
position contributes $+14/15$ in expectation to the difference
($19/20$ for the correct entry minus $1/60$ for the wrong one); a defective
position contributes at worst $-14/15$. At most $r_c\le r$ positions per bin
are defective. In a bin where $W_{c+s}=W_c$ the two template entries are
equal, so the difference is identically $0$ — this is where "exact template"
is used. Summing over the $d_W(s)$ disagreeing bins gives the mean. The
variance is at most the number of contributing positions,
$M\,d_W(s)$, since each term lies in $[-1,1]$. Bernstein with mean
$\ge\frac{14}{15}Md_W(s)-2r$ and $r\le M/4$ gives exponent $\Theta(Md_W(s))$,
and $d_W(s)\ge2$ for $s\ne0$ by the cycle argument of Lemma 2.3. ∎

**Lemma 3.3 (defect residues and letters).** Given the aligned reads, for
each bin $c$ and letters $a\ne a'$ both different from $W_c$, let
$\Lambda_{c,a}-\Lambda_{c,a'}$ be the difference of the accumulated
log-likelihood ratios over the $Mn$ bin observations. If residue $c$
contains $r_{c,a}\ge1$ defects of letter $a$ and none of letter $a'$, its
mean is at least $3.7\,n$; if it contains no defect of letter $a$ its mean
is at most $0$ up to the contribution of $a'$-defects. Non-defect positions
contribute mean exactly $0$. Hence every defect residue/letter is detected
with failure $\le\delta/3$ at the sharp count.

*Proof.* Per observation the difference is
$\log K(a,Y)-\log K(a',Y)$, equal to $+\log57$ at $Y=a$, $-\log57$ at
$Y=a'$, and $0$ otherwise (the $W_c$ terms cancel). Under a non-defect
observation ($Y\sim K(W_c)$) both $a$ and $a'$ occur with probability
$1/60$, so the mean is $0$. Under a defect with letter $a$ the mean is
$(19/20-1/60)\log57=\frac{14}{15}\log57\approx3.77$; under a defect of any
other letter $\ne a,a'$ it is $0$; under a defect of letter $a'$ it is
$-3.77$. Each read contributes $r_{c,a}$ defect observations of the first
kind, giving mean $\ge3.77\,n\,r_{c,a}\ge3.7n$. Per-observation variance is
at most $(\log57)^2$, the range is $2\log57$; Bernstein over the $Mn$
observations gives exponent $\Theta(n/M)\ge\Theta(p(t+\ln L))$ at the sharp
count, and the union over at most $9p$ bin/letter tests is absorbed by
taking $C_f$ large. Misaligned reads (fraction $p e^{-cM}$ by Lemma 3.2)
bias each bin frequency by at most that fraction, negligible against the
signal $r_{c,a}/M\ge1/M$. ∎

**Proposition 3.4 (Theorem B).** Under $L\ge2000$, $p\mid L$,
$p\le\sqrt{L/\ln L}$, $r\le M/4$ and $n\ge C_fL(t+\ln L)$, the algorithm
above is $O(nL)$ time and succeeds with probability $\ge1-\delta$ for an
absolute constant $C_f$.

*Proof.* Folding is $O(nL)$; the per-read convolutions are $O(p\log p)\le
O(L)$ in the stated range ($p\le\sqrt{L/\ln L}$); group-template alignment
costs $O(p^2)$ per group template, at most $O(nL/\ln L)$ in total; the
consensus passes are $O(nL)$. Total $O(nL)$.

Failure budget $\delta/3+\delta/3+\delta/3$. (i) *Group templates.*
Per group, the first read's folded majority is exact in all bins except with
probability at most $pe^{-M/8}\le3\cdot10^{-6}$ for $L\ge2000$ (Lemma 3.1;
$p\le\sqrt{L/\ln L}$ and $M\ge\sqrt{L\ln L}$ make $pe^{-M/8}$ decreasing in
$L$, checked numerically in §7). Conditional on that, group reads align by
Lemma 3.2 and the per-bin majority over $G_1=\Theta(\ln L)$ votes is wrong
in some bin with probability at most $pe^{-cG_1}$; each group template is
therefore exact (some rotation of $W$) with probability at least $0.99$.
(ii) *Final template.* There are $G_2=\Theta(t+\ln L)$ independent group
templates. An exact template scores at least $pG_2-G_2/10$ in total
best-shift matches (it matches every exact template in all $p$ bins), while
a template with a wrong bin scores at most $pG_2-9G_2/10$ (it misses at
least one bin against each exact template); hence the medoid is exact
whenever at least $90\%$ of group templates are exact, which holds except
with probability $e^{-\Theta(G_2)}\le\delta/3$ by Chernoff. Aligned exact
templates agree binwise, so the majority template $T=W$ up to rotation.
(iii) *Final consensus and defects.* By Lemma 3.2 all but a
$p e^{-cM}$ fraction of reads align correctly to the exact $T$; the
aggregated per-bin majority is then $W$ except with probability
$e^{-\Theta(nM)}$, and Lemma 3.3 detects all defect residues/letters except
with probability $\delta/3$ for $C_f$ large. The output is a rotation class,
so any rotation of $W$ is acceptable. ∎

The algorithm never needs to know $q$ or $r$; it needs only $p$. It runs on
all inputs: the convolution lengths and the fold tables are $O(L)$, and the
fallback output on a failed template is a fixed word.

## 4. The quotient residual

Assume now $p$ and $W$ (up to rotation) are known, as in §3, but not the
defect quotients. Write $w_a(x)=\mathbf 1[W_{x\bmod p}=a]$ and for each defect
$y\in E$ let $\alpha_y(a)=\mathbf 1[a=S_y]-\mathbf 1[a=W_{y\bmod p}]$; this is
nonzero only at $a=S_y$ (positive) and $a=W_{y\bmod p}$ (negative). The clean
letter at $x$ has indicator $\iota_x(a)=w_a(x)+\sum_{y\in E,\ y=x}\alpha_y(a)$.

**Proposition 4.1 (residual identity).** For all $g$,
$$
P_g(a,b):=Q_g(a,b)-B_{g\bmod p}(a,b)
=\sum_{\substack{y,y'\in E\\y-y'=g}}\alpha_{y'}(a)\alpha_y(b),
$$
where $B_\delta$ is the sum of the $w\otimes w$, $w\otimes\alpha$ and
$\alpha\otimes w$ parts at lag $g$ with $\delta=g\bmod p$. In particular
$P_g=0$ unless $g\in E-E$, so at most $r^2$ residues carry a nonzero entry.
Consequently $R_g:=Q_g-Q_{g+p}=P_g-P_{g+p}$ is supported on
$(E-E)\cup((E-E)-p)$.

*Proof.* $Q_g(a,b)=\sum_x\iota_x(a)\iota_{x+g}(b)$ with
$\iota_x=w_x+\alpha_x$ ($\alpha_x$ supported on $E$). Expand:
$Q_g$ is the sum of $w\otimes w$, $w\otimes\alpha$, $\alpha\otimes w$ and
$\alpha\otimes\alpha$ terms. The first three depend only on $g\bmod p$:
$w\otimes w$ by $p$-periodicity of $w$; $w\otimes\alpha$ equals
$\sum_{y\in E}w_a(y-g)\alpha_y(b)$ after substituting $y=x+g$, and
$w_a(y-g)$ depends only on $g\bmod p$; $\alpha\otimes w$ equals
$\sum_{x\in E}\alpha_a(x)w_b(x+g)$, likewise. Their sum is $B_{g\bmod p}$,
computable from $W$ and the per-residue defect-type counts (which §3
recovers). The $\alpha\otimes\alpha$ term is
$\sum_{x\in E,\,x+g\in E}\alpha_a(x)\alpha_b(x+g)$; writing $y'=x$,
$y=x+g$ gives the display. ∎

**Corollary 4.2 ($r=2$ spike).** Let $E=\{e_1,e_2\}$, $g_{12}=e_2-e_1$, and
let $a_i=S_{e_i}$. Then $P_{g_{12}}(a_1,a_2)\in\{1,2\}$,
$P_{-g_{12}}(a_2,a_1)\in\{1,2\}$, and $P_g=0$ for
$g\notin\{0,\pm g_{12}\}$. (The value is $2$ exactly when $g_{12}=-g_{12}$
and $a_1=a_2$; otherwise $1$. In particular the ordered defect lag is read
off from the support of $P$.)

The finite verifier checks Proposition 4.1 on $1\,317\,440$ exact equations
and Corollary 4.2 on $9\,094$ words (§7).

**Corollary 4.3 (reduction to cyclic correlation).** Suppose the reads give
$Q_g$ for all $g$ exactly (or up to the rounding of the pair front end). Then
the support of $P$ is $E-E$ (unordered differences determine
$E$ up to translation and reflection when $E$ is turnpike-unique). Computing
$Q_g$ for all $g$ from one read is the cyclic correlation of the read's four
letter-indicator sequences with themselves; all $L$ lags are obtained from a
constant number of length-$L$ exact integer convolutions in $O(L\log L)$ word
operations per read, $O(nL\log L)$ total. The known $O(nL)$-time per-read
alternative (e.g. a length-$L$ convolution in linear time) is the standard
open convolution problem; under the standard word-RAM convolution conjecture
this route cannot be $O(nL)$. This is a **conditional obstruction**, not a
proved lower bound.

**Sparse long-range statistic.** If one wants only the sparse support of
$P$, one may evaluate individual Fourier coefficients
$\widehat P(k)=\sum_gP_g\omega^{kg}$: each costs $O(L)$ per read because
$\widehat Q(k)$ is a product of single-frequency DFTs of the read, and the
support has at most $r^2$ elements, so $O(r^2\log L)$ coefficients would
determine it by sparse recovery in the noiseless case. That costs
$O(nLr^2\log L)$, worse than the convolution route for $r\ge2$, and no
sparse-recovery guarantee at noise level is proved here. No $O(nL)$ method
is known for the quotient step.

## 5. Turnpike ambiguity (finite evidence)

Even with exact $(E-E)$, recovering $E$ up to translation is the turnpike
problem and can fail: homometric (non-congruent) point sets with equal
difference multisets exist. The finite verifier records, at $L=24$ with $r=6$
defects on the all-$A$ background, a mirror pair
$E_1=\{0,2,4,8,10,18\}$, $E_2=\{0,2,4,10,18,20\}$ whose pair counts **and**
triple counts agree (so pair-and-triple moments cannot separate them) but
whose rotation classes differ; quadruple counts at offsets $(0,2,4,8)$
separate them. Hence a decoder that lists candidates from pair data must
verify them against the reads (or use order $\ge4$); it may not assume
turnpike uniqueness. This is a finite computation, not an all-$L$ statement.

## 6. What is proved and what is not

| Claim | Epistemic status |
|---|---|
| Lemma 2.1 $D_p\le2r$; Lemma 2.2 $D_h\ge Md_W-2r$; Lemma 2.3 $3D_p\le D_h$ | **proved** here (exact-word inequalities) |
| Corollary 2.4 candidate generation; Lemma 2.5 selection by folding/minimal defect count, exact word | **proved** here (folding step conditional on the §3 margin hypotheses) |
| Read version of period selection | exact from the pair front end on its good event (§4); no separate noise argument needed |
| Lemmas 3.1–3.3 and Proposition 3.4 (folding, $p\le\sqrt{L/\ln L}$) | **proved** here up to named Bernstein/Chernoff and crude constants |
| Proposition 4.1 residual identity; Corollary 4.2 $r=2$ spike | **proved** here; exhaustively finite-checked |
| $O(nL\log L)$ pair route via exact convolution | **proved** conditional on the convolution subroutine, as in the accepted sparse-dense note |
| $O(nL)$ for the quotient step | **open**; no claim |
| $O(nL)$ for all near-periodic truths | **open**; no claim |
| Convolution-conjecture obstruction | labelled **conjecture** |
| L=24 mirror pair: pair+triple collide, quadruple separates | **finite computation** only |

## 7. Finite verifier

`python3 docs/research/verify_506_s49_bldecode5.py` (standard library only).
It checks: exact channel constants ($\alpha^9\le1.61$, $81\alpha^{18}\le208$,
$8(81\alpha^{18}+\frac23\alpha^9)\le1700$, $\mu=271/300$,
$\beta=29/813$); the period-selection inequalities (i)–(iv) exhaustively for
binary period words with $L\le12$ ($1\,222$ cases) and on random DNA words
with $L\le120$ ($67$ cases); the pair-residual expansion on $1\,317\,440$
exact $(g,a,b)$ equations (exhaustive small words plus random cases); the
$r=2$ spike on $9\,094$ cases; the $L=7$ homometric mirror pair (pair counts
equal, triple separates) and the $L=24$ pair-and-triple collision separated
by a quadruple; and numeric (float) margins for the folding inequalities at
$L=2000,\dots,10^6$ ($q\le\sqrt{L/\ln L}$). It also runs a small seeded
end-to-end simulation at $L=18$ (pair data $\to D_g$ argmin $\to$ residual
spike at the true lag). Recorded output 2026-12-11:

```
[ok] channel constants: alpha^9=1.5995<=1.61, V9=81*alpha^18=207.22<=208, Bernstein denom 8*(V9+2*B1/6)=1662.0<=1700 (exact Fraction)
[ok] mu=271/300, beta=29/813 (exact)
[ok] period-selection ingredients (i)-(iv): exhaustive binary L<=12, r<=(L/q)/4 cases checked: 1222
[ok] period-selection ingredients random DNA trials L<=120: 67
[ok] pair residual expansion Q=baseline+quadratic: 1317440 (g,a,b) equations, exhaustive small + random cases
[ok] r=2 residual spike: entry (letter1,letter2) in {1,2} at true lag, zero off +-lag: 9094 cases
[ok] L=7 homometric mirror pair: pair counts equal, classes differ, triple separates at ((0, 1, 3), 'AAA')
[ok] L=24 mirror pair (r=6<=L/4): pair+triple counts equal, classes differ, quadruple separates at ((0, 2, 4, 8), 'CCCC', 1, 0)
[ok] numeric folding margins L=2000: q~16 M~125 bin-err~2.68e-14 align-union~7.69e-06 period-margin~6.7
[ok] numeric folding margins L=5000: q~20 M~250 bin-err~7.19e-28 align-union~9.40e-11 period-margin~9.0
[ok] numeric folding margins L=20000: q~40 M~500 bin-err~5.17e-55 align-union~2.69e-12 period-margin~9.7
[ok] numeric folding margins L=100000: q~80 M~1250 bin-err~1.92e-136 align-union~5.79e-18 period-margin~11.7
[ok] numeric folding margins L=1000000: q~250 M~4000 bin-err~0.00e+00 align-union~7.55e-22 period-margin~13.0
[ok] numeric monotonicity: L/ln L increasing on grid L>=2000 (analytic: derivative (ln L - 1)/ln^2 L > 0)
[ok] seeded simulation L=18 p=2 r=2 n=500: D_g argmin=2, (G,T) residual spikes at [7] (true lag 7), S=ACAGACACACTCACACAC
[ok] seeded simulation: noiseless folded majority per residue = W
OK: all bldecode5 checks passed
```

The computations are evidence for the finite instances only; the all-parameter
statements are the arguments above.

## 8. Limitations

- No $O(nL)$ decoder for the whole near-periodic class. The quotient step is
  reduced to the convolution barrier, not solved; periods $p>\sqrt{L/\ln L}$
  are not covered by the folding stage.
- Proposition 3.4's constants are crude and its proof uses Bernstein/Chernoff
  by name; the small-$L$ range $L<2000$ is not covered by the displayed
  margins (for each fixed $L$ the sharp note's unrestricted decoder is still
  $O(nL)$ with an astronomical constant).
- The period-selection read version is a sketch: the exact-word inequalities
  are proved, the noise estimate is stated with Bernstein by name.
- No lower bound on time is claimed. The convolution obstruction is a
  labelled conjecture. A failed construction is not an impossibility proof.
- No length selector, no $B>L$ statement, no milestone completion, no Lean.

## 9. Ledger

- **Question.** For the $B=L$ branch of #506 at exactly 5% noise, give an
  estimator for the near-periodic class with $O(L(t+\ln L))$ reads and
  $O(nL)$ worst-case word-RAM work, uniformly in $L\ge2$ and
  $0<\delta\le1/8$; or prove an obstruction and give the fastest method.
- **Result.** Partial. Proved: the period-selection inequalities and rule
  (§2), a folding decoder at the sharp count for $p\le\sqrt{L/\ln L}$
  recovering the period word and defect residues (§3), and the exact
  residual identity isolating the quotient data as a sparse cyclic
  correlation (§4). The quotient step is $O(nL\log L)$ by exact convolution
  and open at $O(nL$); the two-defect family is its $r=2$ instance. Periods
  $p>\sqrt{L/\ln L}$ remain open.
- **Epistemic class.** Analytical research note with exact finite
  verification. §2 exact-word inequalities and §4 identities are proved;
  §3 is proved with named standard tail bounds and crude constants; the
  convolution obstruction is
  a conjecture; the L=24 collision is finite evidence.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=L$; common read length $L$; $n$ iid
  uniform-start oriented reads; word-RAM with $\Omega(\log n)$-bit words;
  near-periodic with $r\le L/(4p)$; $L\ge2000$ and $p\le\sqrt{L/\ln L}$ in
  Theorem B.
- **Evidence.** Proofs in §§2–5; `verify_506_s49_bldecode5.py` output in §7
  (exact inequalities, exhaustive small cases, exact residual equations,
  finite collision examples, numeric margins, seeded simulation).
- **Failed approaches.** Spectrum-only inversion: fixed-width spectra do not
  determine all primitive truths (bldecode3 Theorem B) and near-periodic run
  words have exponentially many Eulerian realizations (bldecode4
  Proposition B4). Plain alignment: the vote profile is flat on $A^{L-1}C$
  and has a period plateau for near-periodic words (bldecode4 Proposition
  B3; failed (H)). Single-read template alignment without grouping: the noise
  $\sqrt L$ is not beaten by the gap $M$ when $M$ is only $\Theta(\sqrt L)$;
  grouping $G=\Theta(\ln L)$ reads fixes it. All-lag pair data by direct
  enumeration: $O(nL^2)$; by FFT: $O(nL\log L)$.
- **Recommended next packet.** Either (i) settle the quotient step in
  $O(nL)$ for the two-defect family (the $r=2$ instance) under an explicit
  model, or prove a word-RAM lower bound for all-lag cyclic correlation of
  near-periodic reads; or (ii) handle $p>\sqrt{L/\ln L}$ by a defect-anchored
  alignment whose per-read work is $O(L)$; or (iii) extend the folding stage
  to $q$ by deriving $D_g$ for all $g$ from a sublinear-in-$L$ number of
  reads with an $O(L)$ per-read method.
- **Branch and commit.** `research/506-s49-bldecode5-20261211`; the commit
  containing this note and the verifier is shown by `git log -1` on the
  branch.
