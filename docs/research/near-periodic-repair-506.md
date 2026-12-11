# Near-periodic full-read repair at 5%: canonical period selection, a provable reference step, and the residual quotient (#506)

Status: **research note, independently audited** in
`near-periodic-repair-audit-506.md`: the subgroup period selection passes
(exact-word, with a wording repair); the folding statistics pass with stated
repairs given the period (metric medoid proof, alignment-fraction argument in
Lemma 3.4, disjoint seeds, explicit normalisation); the `[S]` case and the
`L = 2000` family pass conditional on obtaining `h*`. **Failures:** the
end-to-end `O(nL)` claim of Theorem B fails as stated (read-based selection is
`O(nL log L)` known, `O(nL)` open, and its correctness at the sharp count is
unproved); the defect anchoring of Sec. 4.2 fails as stated; no stage is
promise-certified under Definition P (completeness range and the self-check
outside the home class are missing). Earlier status: **research note, not
independently audited**, session 49, 2026-12-11,
branch `research/506-s49-bldecode6-20261211`, prepared by SubQ Savant 1.4 Free
(managed agent identity, Subquadratic). No Lean, no merge, no manuscript or
slide change. This note repairs the near-periodic $B=L$ note (the bldecode5
note `near-periodic-full-read-506.md` at `65c9840`) in the light of its audit
[near-periodic-full-read-audit-506.md](near-periodic-full-read-audit-506.md).
It does **not** solve milestone 2 and does **not** give an $O(nL)$ decoder for
every near-periodic truth. It proves: a corrected period-selection rule that
handles the audited counterexample family, a thresholded per-letter defect
test that recovers defect multiplicities exactly, a correct medoid over seed
templates replacing the inconsistent group-template medoid, and an $O(nL)$
folding stage at the sharp count for $p\le\sqrt{L/\ln L}$. The quotient step and the range
$p>\sqrt{L/\ln L}$ are the remainder.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly $\varepsilon=1/20$ symmetric
substitution). Scope lock followed: primitive circular singleton own-length
$L$-spectrum fibre truths of unknown length $h\ge L\ge2$, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, estimator receives
neither $h$ nor $B$. This is the $B=L$ branch ($h=L$); no length selector is
supplied or claimed.

Companion bounded verifier:
[`verify_506_near_periodic_repair.py`](verify_506_near_periodic_repair.py)
(standard library only; exact integer/`Fraction` arithmetic except where a
line is labelled numeric). Recorded output is in §6.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point, evidence only),
**imported** (proved in an accepted note), **open** (no proof).

## 0. Result

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ for $a\ne b$,
$M_{ch}=K^{-1}$ with $M_{ch}(a,a)=59/56$, $M_{ch}(a,b)=-1/56$,
$\alpha=59/56$, $t=\log_2(1/\delta)$, and $S$ is a primitive circular DNA word
of length $h=L$. Indices are in $\mathbf Z_L$;
$D_g=\#\{x:S_x\ne S_{x+g}\}$; $Q_g(a,b)=\#\{x:S_x=a,\ S_{x+g}=b\}$.

**Near-periodic class.** There are $p\mid L$ with $2p\le L$, a word
$W\in\Sigma^p$ of minimal period $p$, and a defect set $E\subseteq\mathbf Z_L$
with $r=|E|\le L/(4p)=M/4$, $M=L/p$, such that $S_x=W_{x\bmod p}$ for every
$x\notin E$; defect positions carry an arbitrary letter different from
$W_{x\bmod p}$. Since $S$ is primitive and $p<L$, necessarily $r\ge1$.

- **Theorem A (period selection, proved, §2).**
  (i) $\{g\in\mathbf Z_L:D_g\le2r\}=p\mathbf Z_L$ and
  $p=\min\{g>0:D_g\le2r\}$ (Lemma 2.1). This is exact and needs no
  $\sqrt{L/\ln L}$ restriction.
  (ii) The representation is **not unique**: the counterexample family of the
  audit is a theorem (Theorem 2.2). At $L=2000$, $p=2$, $W=AC$,
  $r=249=M/4$, the same $S$ has $r_2=249$, $r_4=249$ and
  $r_8=r_{16}=r_{40}=r_{200}=1$; $h=8$ is inside the old range. Hence no rule
  can return "the" $p$ from $S$ alone.
  (iii) The candidate count is $\log_3(L/2)+1$ for divisors $h<L$ (Lemma 2.3;
  the note's $+2$ was the always-present $h=L$).
  (iv) Selecting the admissible candidate (one with $r_h\le M_h/4$) of
  minimal folded defect count $r_h$ returns an $h$ that is a **multiple of
  $p$** with $r_h\le r$ and $r_h\le M_h/4$ (Lemma 2.4). This is the correct
  replacement for the failed Lemma 2.5: it does not return $W$, it returns a
  valid representation with at most $r$ defects.
- **Theorem B (folding at the sharp count, proved, §3).** Let $L\ge2000$,
  $p\mid L$, $p\le\sqrt{L/\ln L}$ (so $M\ge\sqrt{L\ln L}$), $r\le M/4$,
  $t+\ln L\le16L/c_1^2$, and $n=\lceil16\,L(t+\ln L)\rceil$. The algorithm of
  §3 ($K=\Theta(t+\ln L)$ seed templates, their medoid as reference, alignment
  of all reads to it, per-bin majority, per-letter excess test) runs in $O(nL)$
  word-RAM time and, with probability $\ge1-\delta$, returns $W$ up to rotation
  and the exact multiset $\{(c,a,r_{c,a}):r_{c,a}\ge1\}$ of defect
  residue/letter multiplicities. The medoid is over $K$ seed templates, not over
  $n/G_1$ group templates.
- **Theorem C ($[S]$ output, proved, §3.4).** If the selected representation
  has total defect count $1$, the rotation class $[S]$ is determined and the
  algorithm outputs it (Lemma 3.5, verified finite in §6). This covers the
  counterexample family ($h=8$, $r_8=1$) exactly. For total defect count
  $\ge2$ the residual quotient step is still needed.
- **§4.** For $p>\sqrt{L/\ln L}$ the step that fails is identified precisely:
  a single folded read no longer has an exact majority, so there is no seed
  reference; defect-anchored alignment is analysed and gives $O(nr^2)$,
  clean only for $r=2$. The quotient step is independent of $p$.

What remains: the quotient step for total defect count $\ge2$ (all-lag
correlation; $O(nL\log L)$ upper bound, $O(nL)$ open), the range
$p>\sqrt{L/\ln L}$, an $O(nL)$ period-selection front end, and $p\nmid L$.

## 1. Setting, notation, and promise-soundness

The read law: $Y_x=S_{x+R}$ for a uniform latent $R\in\mathbf Z_L$, then each
coordinate independently passes through $K$;
$q_S(y)=\frac1L\sum_r\prod_iK(S_{i+r},y_i)$. At $h=L$ every read is a full
noisy rotation of the whole circular truth.

For two independent noisy copies of clean letters $u,v$,
$\Pr[Y=Y']=\mu=271/300$ if $u=v$ and $p_\ne=29/900$ otherwise, so
$$
\mathbf E\big[\mathbf 1[Y_x\ne Y'_{x+g}]\big]
=p_0+\frac{196}{225}\,\mathbf 1[S_x\ne S_{x+g}],\qquad
p_0=\frac{29}{300},\ \frac{196}{225}=\lambda^2 .
$$
A word is *primitive* if it is not a power of a shorter word; all truths are
primitive circular words and the output is a rotation class.

A **folded read** modulo $h\mid L$ is the histogram
$F[c][a]=\#\{x\equiv c\ (h):Y_x=a\}$, $c\in\mathbf Z_h$. Folding a rotation of
$S$ cyclically shifts the bins: if $Y_x=S_{x+R}$ then bin $c$ of the read holds
the truth residues $c+R$ modulo $h$. Thus the folded histograms of the reads are
noisy shifted copies of one common profile, and recovering $W$ requires
undoing the shift. This is why the alignment step is needed and why the claim
"folding alone recovers $W$" is false. The alignment we use is to a medoid of
$K=\Theta(t+\ln L)$ seed templates (§3.2), not to $n/G_1$ group templates.

**Definition P (promise-certified branch, restated).** A branch
$q=(H_q,N_q,\mathrm{out}_q)$ with $\mathrm{out}_q$ in worst-case $O(nL)$
word-RAM work is promise-certified with constants $C_0\ge1$, $c_q$ if
**(P-complete)** for every $S\in H_q$, $B\ge|S|$, integer $u\ge3$ and
$n\ge N_q(B,L,u)\le c_qN^*(B,L,2^{-u})$, $\mathrm{out}_q$ returns a verified
certificate for a rotation of $S$ with probability $\ge1-2^{-u}$; and
**(P-sound)** for every $L\ge2$, $B\ge L$, $S\in C_{506}$ with $|S|\le B$,
integer $u\ge3$ and $n\ge C_0N^*(B,L,2^{-u})$,
$\Pr[\mathrm{out}_q$ returns a verified $(g,C)$ with $g$ not a rotation of
$S]\le2^{-u}$.

The branch of Theorem C has $H_q$ = near-periodic truths whose selected
representation has total defect count $1$ (this contains every $r\le1$
truth), $N_q=16\,L(u+\ln L)$ (with $u=t$), and $\mathrm{out}_q$ as in §3; it
declines (outputs a fixed word, no certificate) when the estimated total is
$\ge2$. Its soundness error is the Bernstein failure of Lemma 3.4, at most
$2^{-u}$; completeness is Theorem C. This is restated in §5.

## 2. Period selection

### 2.1 The exact subgroup identity

**Lemma 2.1 (proved).** In the class, for every $g\in\mathbf Z_L$,
$$
D_g\le2r\iff p\mid g .
$$
Hence $H:=\{g:D_g\le2r\}=p\mathbf Z_L$ and $p=\min(H\setminus\{0\})$.
Moreover $D_g\le2r$ for $p\mid g$, and $D_g\ge3M/2$ for $p\nmid g$.

*Proof.* If $p\mid g$, then off $E$, $S_x=W_{x\bmod p}=W_{(x+g)\bmod p}=S_{x+g}$;
only $x\in E$ or $x+g\in E$ can disagree, so $D_g\le2r$. If $p\nmid g$, put
$s=g\bmod p\ne0$. The corrected counting lemma (audit, §2.1; proof
re-derived there) gives $D_g\ge M\,d_W(s)-2r$, where
$d_W(s)=\#\{c:W_c\ne W_{c+s}\}$. Since $W$ has minimal period $p$ and
$s\not\equiv0$, $d_W(s)\ge2$: if $d_W(s)=1$, the unique mismatch lies on one
cycle of $c\mapsto c+s$, and a cyclic sequence changes value an even number of
times. Thus $D_g\ge2M-2r\ge2M-M/2=3M/2>2r$, because $r\le M/4$. ∎

The verifier checks this exhaustively on 1 204 exact words (binary $L\le12$,
ternary $L\le7$).

**Consequence.** The set of "small" shifts is exactly the subgroup of
multiples of $p$, and the gap between the two regimes is a factor at least $3$
($\le2r\le M/2$ versus $\ge3M/2$). This is the invariant a selection rule must
use; it is cleaner than the note's factor-three lemma, which only compared
divisors below $p$.

### 2.2 The representation is not unique (the counterexample family)

**Theorem 2.2 (proved; finite instance).** Let $L=2000$, $p=2$, $W=AC$,
$E=\{1,9,\dots,1985\}$ (249 positions), and change each position of $E$ from
$C$ to $A$. Then $S$ is in the class with $r=249=M/4$, and the folded defect
counts are
$$
r_2=249,\quad r_4=249,\quad r_8=r_{16}=r_{40}=r_{200}=1 ,
$$
with folded words $AC$, $ACAC$, $AAACACAC$ and its repetitions. Also
$D_2=498$, $D_8=2$, and $8\le\sqrt{2000/\ln2000}$. Hence $(2,AC,E)$ and
$(8,AAACACAC,\{y\})$ are both valid representations of the same $S$, and the
minimal-defect representation has a strictly larger period.

*Proof.* Direct exact computation, reproduced by the verifier. The residue
class $1\bmod8$ has 250 positions, of which 249 are defects ($A$) and one is
clean ($C$); its majority is $A$, so the folded word is $AAACACAC$ and the one
clean $C$ is the single mismatch. For $h=4$ the residue class $1\bmod4$ has
500 positions with 249 defects, so the majority is still $C$ and all 249
defects are mismatches. ∎

This is the exact failure of the note's Lemma 2.5 ("the chosen candidate is
$p$"). It is not a bug to be patched by a cleverer tie-break: the map
$S\mapsto(p,W,E)$ is genuinely many-to-one. What a decoder can do is output
$[S]$; §3.4 shows the $h=8$, $r_8=1$ representation already determines $[S]$.

### 2.3 Candidate generation, repaired

**Lemma 2.3 (proved; repairs audit A2–A4).** Let $h\mid L$. Correct Lemma 2.2
uses the hypothesis $h\bmod p\ne0$, not $h\nmid p$: for every shift $g$ with
$g\bmod p\ne0$, $D_g\ge M\,d_W(g\bmod p)-2r$. Call $h<L$ a *candidate* if
$$
D_h\le\frac{L}{2h}
\quad\text{and}\quad
D_h\le\frac13\min_{h'\mid L,\ h'<h}D_{h'} .
$$
Then $p$ is a candidate, and there are at most $\log_3(L/2)+1$ candidates.

*Proof.* $D_p\le2r\le M/2=L/(2p)$, and every divisor $h<p$ has
$h\bmod p=h\ne0$, so $D_h\ge2M-2r\ge6r\ge3D_p$ (using $r\le M/4$). Thus $p$
passes both tests. For the count: in increasing order each candidate after the
first has $D$ at most one third of the running minimum. For $h<L$, $D_h\ge2$:
$D_h=0$ would make $S$ $h$-periodic, contradicting primitivity, and $D_h=1$ is
excluded by the cycle argument. Starting from $D\le L$ gives at most
$\log_3(L/2)+1$ values. The note's $h=L$ is always a candidate ($D_L=0$), which
is why it obtained $+2$; restricting to $h<L$ loses nothing because $p\le L/2$.
∎

### 2.4 The selection rule

**Lemma 2.4 (proved; replaces the failed Lemma 2.5).** Let $h^*$ minimise
$r_h$ over the divisors $h<L$ that are candidates of Lemma 2.3 and satisfy
$$
r_h\le\frac{L}{4h}=\frac{M_h}{4},\qquad M_h=L/h,
$$
(ties: smallest $h$), where $r_h$ is the number of positions at which $S$
differs from the folded majority word of length $h$. Then
$$
p\mid h^*,\qquad r_{h^*}\le r,\qquad r_{h^*}\le\frac{M_{h^*}}4 .
$$

*Proof.* $p$ is a candidate and $r_p=r\le M/4$, so the admissible set is
nonempty and $r_{h^*}\le r$. Suppose $p\nmid h^*$. Since $h^*\mid L$ and
$p\nmid h^*$, the corrected folding lemma (audit §2.3, re-derived) gives
$r_{h^*}\ge M-r$. But $r\le M/4$, so $M-r\ge3M/4>M/4\ge r\ge r_{h^*}$, a
contradiction. The last inequality is the admissibility condition. ∎

The verifier confirms $p\mid h^*$ and $r_{h^*}\le r$ on 2 844 exact words
(binary $L\le14$) without even imposing the admissibility filter (the
conclusion is then stronger). Note that $h^*$ may be a proper multiple of $p$
(Theorem 2.2), and that $r_h\ge1$ for every $h<L$ because $S$ is primitive.

**Restricting to the folding range.** For Theorem B we also require
$h^*\le H_{\max}:=\sqrt{L/\ln L}$, which holds for $p$ by hypothesis. The
minimisation is taken over candidates with $h\le H_{\max}$; the proof is
unchanged because $p$ is admissible, and then
$M_{h^*}=L/h^*\ge\sqrt{L\ln L}$.

**What the rule does and does not select.** It does not identify $p$ (Theorem
2.2 shows no rule can, from $S$ alone). It returns a valid representation
$(h^*,V,\{r_{h^*}\text{ defects}\})$ with $h^*\in p\mathbf Z_L$,
$h^*\le H_{\max}$, at most $r$ defects, and $r_{h^*}\le M_{h^*}/4$. That is exactly what
the folding stage needs. It "handles the counterexample family" in the sense
that it accepts $h=8$ with one defect rather than rejecting it for not being
$p$, and §3.4 then reconstructs $[S]$.

## 3. Folding and alignment at the sharp read count

Fix $h\mid L$ with $h\le\sqrt{L/\ln L}$, so $M_h=L/h\ge\sqrt{L\ln L}\ge2$ and
$h\log h\le L$. Suppose $S$ is $h$-periodic off a defect set with
$r_h\le M_h/4$. Write $V\in\Sigma^h$ for the folded majority word and
$r_{c,a}$ for the number of defect positions in residue $c$ carrying letter
$a\ne V_c$.

**Normalisation.** If the reference $T_1$ has minimal period $q<h$, replace
$h$ by $q$ and re-fold. Since $q\mid h$ and $S$ agrees with $T_1$ off $r_h$
positions, $S$ agrees with the $q$-periodic word $T_1$ off at most $r_h$
positions, so $r_q\le r_h\le M_h/4\le M_q/4$ and every bound below improves.
We may therefore assume the reference has minimal period exactly $h$.

### 3.1 Algorithm

1. **Seed templates.** Take $K=\lceil c_1(t+\ln L)\rceil$ reads, $c_1$ an
   absolute constant. Fold them ($O(KL)$) and let $T^{(k)}$ be the per-bin
   majority of read $k$, $k=1,\dots,K$.
2. **Reference (medoid over the seed templates).** For each pair $k,k'$
   compute the best-shift match
   $\mathrm{mm}(T^{(k)},T^{(k')})=\max_s\#\{c:T^{(k)}_c=T^{(k')}_{c+s}\}$ by
   cyclic convolution of the four indicator sequences, $O(h\log h)$ per pair.
   Let $T_1$ be the medoid, i.e. the $T^{(k)}$ maximising
   $\sum_{k'}\mathrm{mm}(T^{(k)},T^{(k')})$.
3. **All reads.** Align every read to $T_1$ by maximising
   $\mathrm{score}_j(s)=\sum_cF_j[c][T_{1,c+s}]$ over $s\in\mathbf Z_h$
   (cyclic convolution, $O(h\log h)$ per read), and aggregate
   $C[c][a]=\sum_jF_j[c][a]$ over aligned reads.
4. **Output.** $V_c=\arg\max_aC[c][a]$ (ties by smallest letter), then for each
   $c$ and $a\ne V_c$ round
   $\widehat r_{c,a}=\mathrm{round}(\max(0,X_{c,a})/(\tfrac{14}{15}n))$ with
   $X_{c,a}=C[c][a]-nM_hK(V_c,a)$. If $\sum\widehat r_{c,a}=1$, reconstruct
   $[S]$ by Lemma 3.5; otherwise output only the representation.

Total work: $O(KL+K^2h\log h+nh\log h)$. Since $h\log h\le L$, this is
$O(nL)$ as long as $K^2\le n$, i.e. $c_1^2(t+\ln L)^2\le16L(t+\ln L)$, or
$t+\ln L\le16L/c_1^2$. This is the explicit range of Theorem B.

### 3.2 The reference is exact

**Lemma 3.1 (single-read majority; repairs audit B1).** For one folded read and
a bin $c$, with $r_c\le M_h/4$, the majority letter is the corresponding entry
of $V$ (up to the read's rotation) except with probability at most
$e^{-M_h/8}$; over all $h$ bins, at most $h e^{-M_h/8}$.

*Proof.* Rotation only relabels bins, so fix one. For a fixed letter
$a\ne V_c$ let $Z=\#V_c-\#a$ in one read. Per position the increment is $+1$
at a clean $V_c$, $-1$ at a defect of letter $a$, $0$ otherwise; mean $14/15$
at a clean position, $-14/15$ at an $a$-defect, $0$ elsewhere; variance
$43/450$ in the nonzero cases. Hence
$\mathbf E Z\ge\frac{14}{15}(M_h-2r_c)\ge\frac7{15}M_h$ and
$\operatorname{Var}Z\le\frac{43}{450}M_h<M_h/2$. Bernstein with range $1$
gives failure at most
$\exp(-\frac{(7M_h/15)^2}{2(M_h/2+7M_h/45)})=\exp(-\frac{49}{295}M_h)$ and
$\frac{49}{295}>\frac18$. ∎

In the folding range $M_h\ge\sqrt{L\ln L}$, so
$h e^{-M_h/8}\le\sqrt{L/\ln L}\,e^{-\sqrt{L\ln L}/8}$, which at $L=2000$ is
$16e^{-15.4}\approx3\cdot10^{-6}$ and decreases in $L$ (numeric). Hence each
$T^{(k)}$ is exact (a rotation of $V$) with probability at least
$1-\eta$, $\eta\le10^{-5}$.

**Lemma 3.2 (alignment to an exact template; imported, audit B2).** Suppose
$T=V$ exactly (some rotation). For a read and shift $s\ne0$,
$$
\mathbf E[\mathrm{score}(0)-\mathrm{score}(s)]
\ \ge\ \tfrac{14}{15}M_h\,d_V(s)-2r_h .
$$
The score difference has variance at most $M_h\,d_V(s)$; with
$d_V(s)\ge2$ and $r_h\le M_h/4$ the worst case $d=2$ has mean gap
$\ge\frac{41}{30}M_h$ and Bernstein exponent $1681/4420>0$. Hence the correct
shift beats every other shift except with probability at most
$h\,e^{-\Theta(M_h)}$.

The proof is the audited one: at a clean position in a disagreeing bin the mean
contribution is $19/20-1/60=14/15$, a defect costs at most $14/15$; sum over
$M_hd_V(s)$ positions.

**Lemma 3.3 (reference is exact; repairs audit B4/B5).** Let
$K=\lceil c_1(t+\ln L)\rceil$, let $T^{(k)}$ be the seed templates of §3.1,
each exact with probability at least $1-\eta$, $\eta\le10^{-5}$, and let $T_1$
be their medoid. Then $T_1$ is a rotation of $V$ with probability at least
$1-\delta/3$, for $c_1$ a sufficiently large absolute constant.

*Proof.* Let $q$ be the fraction of exact seed templates. Exact templates are
rotations of $V$; for a bad template $B$, $\mathrm{mm}(E,B)$ is independent of
the exact $E$ (best-shift match is rotation invariant) and is at most $h-1$,
because matching all $h$ bins at some shift would make $B$ a rotation of $V$.
Thus for an exact $E$,
$\mathrm{score}(E)=qK h+(1-q)K m$ with $m\le h-1$, while for a bad $B$,
$\mathrm{score}(B)\le qK m+(1-q)K h$; the difference is
$(2q-1)K(h-m)>0$. So the medoid is exact whenever $q>1/2$. By Chernoff and
$\eta\le10^{-5}$, $\Pr[q\le1/2]\le e^{-\Theta(K)}\le\delta/3$ for
$K=c_1(t+\ln L)$ with $c_1$ large. ∎

The $O(K^2h\log h)$ medoid cost is charged in §3.1; it is $O(nL)$ in the
range of Theorem B. This replaces the note's medoid over $n/G_1$ group
templates, whose count was inconsistent, by a medoid over $K=\Theta(t+\ln L)$
seed templates, for which the comparison argument is correct.

### 3.3 Majority and defect multiplicities

**Lemma 3.4 (thresholded per-letter test; repairs audit B3).** Suppose the
reference is exact and $r_h\le M_h/4$. With $n=\lceil16\,L(t+\ln L)\rceil$, the
following hold simultaneously with probability at least $1-2\delta/3$:
(a) if $h=p$, $V=W$ up to rotation; (b) for all $c$ and $a\ne V_c$,
$\widehat r_{c,a}=r_{c,a}$.

*Proof.* After correct alignment, bin $c$ contains $M_h-r_c$ clean $V_c$,
$r_c$ defect letters, and 5% noise, independently per read. (a) is Lemma 3.1
over $n$ reads: the exponent is $\frac{49}{295}nM_h$ with
$nM_h=16\,L(t+\ln L)M_h\ge16\,L(t+\ln L)$ (because $M_h\ge1$); the union over
$h$ bins is at most $\delta/3$.
(b) Each observation contributes $1[Y=a]-K(V_c,a)$ to $X_{c,a}$. At a clean
position the mean is $0$; at a defect of letter $a$ it is
$19/20-1/60=14/15$; at a defect of any other letter $b\ne a,V_c$ it is
$1/60-1/60=0$. Hence $\mathbf E X_{c,a}=\frac{14}{15}n\,r_{c,a}$, with
summands in $[-1,1]$ and variance at most $nM_h$. Bernstein at
$s=\frac7{15}n$ gives
$$
\Pr\Big[|X_{c,a}-\mathbf E X_{c,a}|\ge\frac7{15}n\Big]
\le2\exp\!\Big(-\frac{(7n/15)^2}{2(nM_h+7n/45)}\Big)
=2\exp\!\Big(-\frac{49}{225}\frac{n}{2M_h+14/45}\Big),
$$
and for $M_h\ge2$ the exponent is at least $\frac{49}{485}n/M_h$. Since
$n/M_h=16\,h(t+\ln L)$ and $t\ge3$, the exponent exceeds
$t\ln2+\ln(3h^2)+\ln2$; the union over the at most $3h^2$ pairs is at most
$\delta/3$. On the complement the deviation is below half the one-defect
signal, so rounding returns $r_{c,a}$ exactly. ∎

This fixes both audit objections: a threshold (half the one-defect signal)
removes the constant false-positive rate, and the test is **per letter**, so a
bin with two defect letters of equal multiplicity reports both. The
multiplicity version (rounding) is stronger than the audit's requested
thresholded test.

### 3.4 When the total defect count is one: outputting $[S]$

**Lemma 3.5 (proved; verified finite).** Suppose $S_x=V_{x\bmod h}$ for all $x$
except one position $y$, where $S_y=a\ne V_{y\bmod h}$. Then the rotation
class $[S]$ is determined by $(V,c_0,a)$, $c_0=y\bmod h$. Explicitly, for any
$y'$ with $y'\equiv c_0\ (h)$, the word $V_{x\bmod h}$ with position $y'$
changed to $a$ is a rotation of $S$.

*Proof.* $y'-y$ is a multiple of $h$, and $V_{x\bmod h}$ is invariant under
shift by $h$; rotating $S$ by $y'-y$ moves the defect from $y$ to $y'$ and
leaves the periodic part fixed. ∎

Consequently, if Lemma 3.4 returns total $\widehat r=1$ at residue $c_0$ and
letter $a$, the algorithm outputs the class of Lemma 3.5. On the good event it
is a rotation of the true $S$. The verifier checks the invariance over all
$y'$ in the class on 589 008 exact small cases. For total $\widehat r\ge2$ the
individual defect positions modulo $L$ are not determined: this is the
quotient step (§5).

### 3.5 Theorem B

**Theorem B (proved).** Under $L\ge2000$, $p\mid L$,
$p\le\sqrt{L/\ln L}$, $r\le M/4$,
$t+\ln L\le16L/c_1^2$ (an explicit range; with $c_1=1$ it covers
$\delta\ge2^{-32000}$ at $L=2000$), and $n=\lceil16\,L(t+\ln L)\rceil$, the
algorithm of §3.1 with $h=p$ is $O(nL)$ and returns $W$ up to rotation
together with the exact defect residue/letter multiplicities with probability
$\ge1-\delta$.

*Proof.* Lemmas 3.3 and 3.4 with the union bound $\delta/3+2\delta/3$. The work
is $O(KL+K^2h\log h+nh\log h)=O(nL)$ because $K=\lceil c_1(t+\ln L)\rceil$,
$K^2\le n$ is exactly the stated range, and $h\log h\le L$. ∎

### 3.6 The reference step replaces the medoid

The note's group-template/medoid step was inconsistent and superlinear (audit
B4, B5): with $G_1=\Theta(\ln L)$ there are $n/G_1$ templates, not
$\Theta(t+\ln L)$, and a pairwise medoid over them is not $O(nL)$. The repair
is to take $K=\Theta(t+\ln L)$ **seed templates**, one per read, and the
medoid over those $K$ (Lemma 3.3); the medoid comparison is then the audit's
corrected one, and its cost $O(K^2p\log p)$ is $O(nL)$ in the range
$t+\ln L\le16L/c_1^2$. Every read is afterwards aligned to $T_1$ by
convolution, $O(np\log p)\le O(nL)$ for $p\le\sqrt{L/\ln L}$.

## 4. Periods above $\sqrt{L/\ln L}$

### 4.1 What fails

The restriction $p\le\sqrt{L/\ln L}$ is $M\ge\sqrt{L\ln L}$. It is used twice:
in Lemma 3.1 (a single folded read has an exact majority) and in Lemma 3.2 (the
alignment margin $M$). For $p>\sqrt{L/\ln L}$ we have $M<\sqrt{L\ln L}$, and
$p e^{-M/8}$ is no longer small (at $L=2000$, $p=500$, $M=4$: $500e^{-0.5}>300$).
Then a seed template $T^{(k)}$ may be wrong in many bins, the medoid can be a
wrong template, alignment to it fails, and the majority can converge to a wrong
word. The class is nonempty only for $M\ge4$ (since $r\ge1$ requires
$M/4\ge1$), so $p\le L/4$.

### 4.2 Defect-anchored alignment: what works and what fails

After folding, suppose the defect profile modulo $h$ is known. To determine the
latent rotation modulo the kernel of folding, a defect anchor compares the
read's defect markers with the truth's. With $r$ defects, pairs of markers give
$O(r^2)$ candidate offsets; verifying one candidate against a read costs
$O(r)$ letter comparisons, so a read costs $O(r^2)$ with precomputed pair
tables. Total $O(nL+nr^2)$.

- **What works.** For $r=2$ (the two-defect family) a single ordered pair gives
  the offset: $O(1)$ per read after folding, so $O(nL)$ on the sub-class where
  the two defect residues are detected with distinct letters and the pair is
  unambiguous. This is exactly the $r=2$ instance the audited note isolated.
- **What fails for general $r$.** $nr^2$ is $O(nL)$ only when $r=O(\sqrt L)$.
  In the class with $p>\sqrt{L/\ln L}$ we have $r\le M/4<\sqrt{L\ln L}/4$, so
  $r^2$ can exceed $L$ by a factor $\ln L/16$ (it is at most $L$ only for
  $L\le e^{16}$). Moreover the multiset of pairwise differences does not
  determine the defect set (homometric sets; the note's §5 example is a
  pair-and-triple collision), so candidates must be verified against the reads,
  and noise creates spurious marker pairs. No proof of $O(nL)$ in the full
  range is given.

So defect anchoring extends the $O(nL)$ quotient from $r=2$ to $r=O(\sqrt L)$
with stated promises, and no further. The all-lag correlation route remains
$O(nL\log L)$ with $O(nL)$ open, independently of $p$.

## 5. Exact class covered, promise-soundness, and the remainder

### 5.1 Covered

| Stage | Class | Work | Output |
|---|---|---|---|
| selection (Lemma 2.4) | $p\mid L$, $2p\le L$, $r\le M/4$, $p\le\sqrt{L/\ln L}$ | $O(nL\log L)$ front end | $h^*\in p\mathbf Z_L$, $h^*\le\sqrt{L/\ln L}$, $r_{h^*}\le\min(r,M_{h^*}/4)$ |
| folding (Theorem B) | same and $t+\ln L\le16L/c_1^2$ | $O(nL)$ given $h^*$ | $W$ up to rotation, exact $(c,a,r_{c,a})$ |
| $[S]$ (Theorem C) | same and $\sum r_{c,a}=1$ | $O(nL)$ | $[S]$ |
| quotient (§4) | $r=O(\sqrt L)$ with promises | $O(nL+nr^2)$ | partial |

**Divisibilities needed:** $p\mid L$ (equal-size folding classes), $h\mid L$
for the selected period, and $2p\le L$ (so $M\ge2$); the folding theorem adds
$p\le\sqrt{L/\ln L}$.

**Promise-soundness (Definition P).** For the branch of Theorem C,
$H_q=\{$near-periodic $S$ whose selected representation has total defect
count $1\}$, $N_q=16\,L(u+\ln L)$, and $\mathrm{out}_q$ outputs $[S]$ only
when the rounded total is $1$, else a fixed word. (P-complete) is Theorem C
with probability $1-2^{-u}$. (P-sound): on the complement of the Bernstein
failure event of Lemma 3.4 (probability $\le2^{-u}$), a rounded total of $1$
means the exact folded profile has one defect, so Lemma 3.5's output is a
rotation of the true $S$; hence a wrong certificate is returned only on that
event, with probability $\le2^{-u}$. The branch is sound for all
$S\in C_{506}$; it is complete on $H_q$ for
$u\le16L/c_1^2-\ln L$ (every practical $\delta$), and the extreme range is
the remainder.

### 5.2 Remainder

1. **Quotient step for total defect count $\ge2$** (the main gap): defect
   positions modulo $L$. $O(nL\log L)$ by exact convolution; $O(nL)$ is
   **open**. The two-defect family is the $r=2$ instance.
2. **$p>\sqrt{L/\ln L}$**: no exact seed reference; defect anchoring only for
   small $r$ (§4).
3. **Period-selection front end**: exact $D_h$ at $O(\log L)$ divisors costs
   $O(nL\log L)$ (all-lag convolution) or $O(nL\tau(L))$ directly; $O(nL)$ is
   **open**.
4. **$p\nmid L$**: folding classes modulo $p$ are not equal-sized; not covered.
5. **$r>M/4$**: outside the folding hypothesis.
6. **$L<2000$**: constants not checked; $L\le9$ is closed elsewhere.
7. **Convolution-conjecture obstruction**: labelled **conjecture**, one-way
   (audit C3), not a lower bound.

## 6. Finite verifier

`python3 docs/research/verify_506_near_periodic_repair.py` (standard library
only; exact arithmetic except lines labelled numeric). It checks: the exact
channel constants; the subgroup identity on 1 204 exact words (binary
$L\le12$, ternary $L\le7$); the corrected folding lemma on 376 instances; the
minimal-$r$ selection $p\mid h^*$, $r_{h^*}\le r$ on 2 844 exact words (binary
$L\le14$); the $L=2000$ counterexample family and its $r=1$ reconstruction;
the $r=1$ rotation-class invariance on 589 008 exact cases; the exact Bernstein
exponents ($49/295>1/8$, $49/485$, $1681/4420$) and the $C_f=16$ union bounds on
the divisor grid $L\ge2000$ (numeric); the failure of the seed bound for
$p>\sqrt{L/\ln L}$; and the reference-alignment cost. Recorded output
2026-12-11:

```
[ok] channel constants exact: mu=271/300 p0=29/300 p_ne=29/900 alpha=59/56 beta=-1/56
[ok] subgroup identity: {g: D_g<=2r} = pZ_L on 1204 exact words (binary L<=12, ternary L<=7)
[ok] corrected folding lemma: r_h >= M-r whenever p does not divide h (376 instances)
[ok] minimal-r selection: selected h is a multiple of p and r_h<=r (2844 exact words, binary L<=14)
[ok] counterexample family L=2000 p=2 r=249: r_2=249, r_4=249, r_8=1, D_2=498, D_8=2; h=8<=sqrt(L/lnL) and [S] is reconstructed from the h=8, r=1 representation
[ok] r=1 reconstruction: all positions in the defect residue give the same rotation class (589008 exact cases)
[ok] Bernstein exponents exact: bin 49/295>1/8; per-letter >=49/485 n/M; with C=16 and t>=3 the two union bounds hold on the grid L>=2000 (numeric margins)
[ok] p above sqrt(L/lnL): at L=2000 p=500 (M=4) the seed bound h e^(-M/8) exceeds 300, so the exact-reference bootstrap fails; p<=sqrt(L/lnL) has h e^(-M/8)<=2.6e-06
[ok] reference alignment cost p log p <= L on the stated range p<=sqrt(L/lnL) and numerically up to p<=L/lnL
[ok] alignment Bernstein exponent worst case d_W=2: 1681/4420 > 0
[ok] medoid comparison: mm(E,B) is independent of the exact E and <=h-1; q>1/2 gives an exact medoid (303 exact cases)
OK: all near-periodic repair checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the arguments above.

## 7. Limitations

- No $O(nL)$ decoder for the whole near-periodic class: the quotient step for
  total defect count $\ge2$ is untouched in its core, and the selection front
  end is $O(nL\log L)$.
- $[S]$ is output only in the total-defect-one case; for larger totals the
  representation is output but not $S$.
- $p>\sqrt{L/\ln L}$ is not covered by the folding theorem; only the
  defect-anchored $r=2$ case is cleanly $O(nL)$.
- The constants are explicit but crude ($C_f=16$, $c_1$ absolute); small
  $L<2000$ is not covered by the displayed margins.
- The counterexample family is a finite instance, not a classification of all
  representation collisions.
- No lower bound on time is claimed; the convolution obstruction is a
  labelled conjecture. No length selector, no $B>L$ statement, no milestone
  completion, no Lean.

## 8. Ledger

- **Question.** Repair the near-periodic $B=L$ decoder at 5%: a correct
  minimal-period selection rule handling the audited counterexample family;
  a thresholded per-letter defect test and correct medoid/reference step
  giving $\Pr\ge1-\delta$ at $O(nL)$ on the stated class; and either an
  extension to $p>\sqrt{L/\ln L}$ or a precise account of what fails.
- **Result.** Proved: the exact subgroup identity $H=p\mathbf Z_L$
  (Lemma 2.1); the representation non-uniqueness with the $L=2000$ family
  (Theorem 2.2); the repaired candidate count (Lemma 2.3); the selection rule
  returning a multiple of $p$ with $r_h\le\min(r,M_h/4)$ (Lemma 2.4); an
  $O(nL)$ folding stage at the sharp count with an exact seed-template medoid
  and exact per-letter defect multiplicities (Theorem B, Lemmas 3.1–3.5); and
  $[S]$ reconstruction when the total defect count is one (Theorem C). The
  quotient step for total $\ge2$ remains $O(nL\log L)$ with $O(nL)$ open;
  $p>\sqrt{L/\ln L}$ fails at the seed reference and is only partially
  handled by defect anchoring.
- **Epistemic class.** Analytical research note with exact finite
  verification. Lemmas 2.1, 2.3, 2.4, 3.1, 3.3–3.5 and Theorems B, C are proved
  here with named Bernstein/Chernoff and crude constants; Lemma 3.2 is
  imported from the audit. Theorem 2.2 is a finite instance. The convolution
  obstruction is a conjecture; finite checks are evidence.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$; common read length $L$; $n$ iid
  uniform-start oriented reads; word-RAM with $\Omega(\log n)$-bit words;
  near-periodic with $p\mid L$, $2p\le L$, $r\le M/4$; $L\ge2000$;
  $p\le\sqrt{L/\ln L}$ for Theorem B; $n$ at the sharp scale with $C_f=16$.
- **Evidence.** Proofs in §§2–5; verifier output in §6 (exact subgroup
  identity, corrected folding, selection, the $L=2000$ family and its
  reconstruction, $r=1$ invariance, exact Bernstein exponents, numeric union
  margins, seed-bound failure above $\sqrt{L/\ln L}$).
- **Failed approaches.** The note's Lemma 2.5 (selection by minimal $r_h$
  returns $p$) fails; its "$h\nmid p$" case split is the wrong hypothesis; the
  sign-only LLR defect test has constant false positives and loses letters in
  multi-defect bins; the group-template count and medoid score are
  inconsistent and the pairwise medoid is superlinear. Also: folding without
  alignment mixes rotations across bins (each bin sees every truth residue
  uniformly), so alignment is necessary; trying to find a canonical $p$ from
  $S$ alone fails by Theorem 2.2.
- **Recommended next packet.** (i) The quotient step in $O(nL)$ for $r=2$ (the
  two-defect family) under an explicit word-RAM model, or a lower bound for
  all-lag correlation; (ii) an $O(nL)$ period-selection front end; (iii)
  $p\nmid L$ and $r>M/4$; (iv) a classification of representation collisions
  (turnpike) for the $[S]$ output.
- **Branch and commit.** `research/506-s49-bldecode6-20261211`; the commit
  containing this note and the verifier is shown by `git log -1` on the
  branch.
