# Independent audit of the near-periodic repair note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-bd6audit-20261211`. The audited packet is
`docs/research/near-periodic-repair-506.md` together with
`docs/research/verify_506_near_periodic_repair.py` at commit `83e2e52` of
`origin/research/506-s49-bldecode6-20261211`. The audited branch was not
edited. This is an audit of a research note: it settles no milestone, makes
no Lean claim, and changes no goal.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; exactly $\varepsilon=1/20$ symmetric
substitution). Scope lock: primitive circular singleton own-length
$L$-spectrum fibre truths of unknown length $h\ge L\ge2$, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, estimator
receiving neither $h$ nor $B$; target $N_A\le C N^*(B,L,\delta)$ uniformly
in $B\ge L$, $0<\delta\le1/8$; worst-case word-RAM $O(nL)$ including
preprocessing and output. This audit stays on the $B=L$ branch ($h=L$),
which is the branch the note treats.

Context notes read and used:
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) and its audit
[near-periodic-full-read-audit-506.md](near-periodic-full-read-audit-506.md)
(selection counterexample $L=2000$, $p=2$, $r=249$, $h=8$; sign-only defect
test false positives; medoid and template-count inconsistency);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) and its audit
($N^*(L,L,\delta)=\Theta(L(t+\ln L))$, $10^{-8}L(t+\ln L)\le N^*\le
15000L(t+\ln L)$);
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P, §4.1 there).

Companion bounded verifier:
[verify_506_near_periodic_repair_audit.py](verify_506_near_periodic_repair_audit.py)
(standard library only; exact `Fraction`/integer arithmetic except lines
labelled numeric). It was written from the definitions and does not import
the audited verifier. Recorded output is in §7.

Labels: **proved** (re-derived here), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point), **imported**
(proved in an accepted note), **open**, **conjecture**.

## 0. Summary of verdicts

| # | Claim | Verdict |
|---|---|---|
| 1a | Lemma 2.1: $\{g:D_g\le2r\}=p\mathbf Z_L$, $p=\min\{g>0:D_g\le2r\}$, gap $\le2r$ vs $\ge3M/2$ | **PASS** |
| 1b | Theorem 2.2: representation non-uniqueness at $L=2000$ ($r_2=249$, $r_8=1$) | **PASS** (finite instance); the §0 gloss "no rule can return $p$" needs the repair in §2.2 |
| 1c | Lemma 2.3: candidate count $\log_3(L/2)+1$ for $h<L$ | **PASS** (proof even gives $\log_3(L/4)+1$) |
| 1d | Lemma 2.4: minimal-$r_h$ admissible candidate has $p\mid h^*$, $r_{h^*}\le\min(r,M_{h^*}/4)$ | **PASS** as an exact-word statement (and under $p\le\sqrt{L/\ln L}$ for the restricted range); the read version is **not proved** (§2.4) |
| 2a | Lemma 3.1: single-read bin majority, exponent $49/295>1/8$ | **PASS with stated repairs**: factor 3 for the three competing letters, range qualifier $M\ge27$ for the $e^{-M/8}$ form, monotonicity of the $\eta$ bound |
| 2b | Lemma 3.2: alignment to an exact template | **PASS** (imported from the bd5 audit; constants re-derived) |
| 2c | Lemma 3.3: seed medoid is exact | **PASS with stated repairs**: the printed common-$m$ comparison is unjustified; a metric (triangle-inequality) proof repairs it; $c_1=1$ already suffices; seed/consensus read reuse must be made disjoint |
| 2d | Lemma 3.4(a): per-bin majority over $n$ reads | **PASS with stated repairs**: the alignment event is omitted from the proof and budget; needs an alignment-fraction argument, not a union over reads |
| 2e | Lemma 3.4(b): per-letter excess test recovers every $r_{c,a}$ | **PASS with stated repairs**: union constant is $\ln18h^2$, not $\ln3h^2+\ln2$ (margin absorbs it); same alignment and conditioning repairs as 2d |
| 2f | Theorem B as a conditional folding stage (given $h$, resp. $h=p$ for the $W$ conclusion) in $O(nL)$ in the stated range | **PASS with stated repairs** (normalisation step made explicit; $\lceil\,\rceil$ constant in $K^2\le n$; convolution subroutine imported) |
| 2g | Theorem B / pipeline as an end-to-end $O(nL)$ decoder from reads alone | **FAIL as stated**: the $O(nL)$ claim silently needs the selection front end, whose known cost is $O(nL\log L)$ (admitted in the note's §5.2 item 3 and §7, but not in Theorem B, §0, or the §5.1 table's $[S]$ row), and whose read-based correctness at $n=16L(t+\ln L)$ is nowhere proved |
| 3a | Lemma 3.5 / Theorem C: total defect count 1 determines $[S]$ | **PASS** |
| 3b | Coverage of the counterexample family ($h^*=8$, $r_8=1$) | **PASS** at the exact-word and given-$h^*$ level; end-to-end coverage inherits the 2g gap |
| 4a | §4.1: what fails for $p>\sqrt{L/\ln L}$; class nonempty only for $M\ge4$ | **PASS with stated repairs**: the note shows the seed *bound* fails, which is weaker than showing seed majorities fail; at $p=500$, $M=4$ both hold, but the implication needs a per-bin lower bound |
| 4b | §4.2: defect-anchored alignment, $O(nL+nr^2)$, clean for $r=2$ | **FAIL as stated**: $O(r^2)$ candidates each verified in $O(r)$ is $O(r^3)$ per read, not $O(r^2)$; the defect profile is assumed known; single-read defect markers are not observable at 5% noise as assumed. Heuristic only |
| 4c | §5.2 remainder list | **PASS with stated repairs**: omissions listed in §5.3 (extreme-$u$ range, read-selection statistics, alignment event, $\tau(L)$ vs $\log L$ divisors) |
| 5a | Restatement of Definition P (§1 of the note) | **PASS** (matches the middle-band audit, with the competitive bound made a function inequality) |
| 5b | Theorem C branch, (P-complete) | **FAIL as stated**: completeness is proved only for $L\ge2000$, $u\le16L/c_1^2-\ln L$, given $h^*$, and with the unproved read selection; Definition P requires all $u\ge3$ and competitive $N_q\le c_qN^*$ (the constant $c_q$ is repairable from the sharp lower bound but is never stated) |
| 5c | Theorem C branch, (P-sound) | **FAIL as stated**: the argument uses Lemma 3.4, proved only inside the near-periodic class with an exact reference and correct alignment; Definition P quantifies over all $S\in C_{506}$ (including $|S|>L$ and non-near-periodic truths), where $\mathrm{out}_q$ is not even fully specified (no read-based selection, no self-checks), and $C_0$ is never given. Neither proved nor refuted by a concrete counterexample here; unproved |
| 5d | Folding-only and quotient/defect-anchor stages as Definition P branches | **FAIL**: neither outputs a certificate for $[S]$ (except total 1), so neither is a promise-certified branch as defined |

Bottom line: the exact-word period-selection repair (Lemma 2.1, Theorem 2.2,
Lemma 2.3, Lemma 2.4) is correct. The folding stage's statistics are correct
after the repairs below, as a stage *given* the period. Two load-bearing
gaps remain and both propagate: (i) no proved read-based selection front end
at $n=16L(t+\ln L)$ in $O(nL)$ (known $O(nL\log L)$, statistical correctness
unstated); (ii) the Definition P claims for the Theorem C branch are not
established — completeness fails outside the stated $L,u$ range and without
the front end, and soundness is proved only in-class. The note does not solve
milestone 2 and, in its §5.2/§7, does not claim to; but its Theorem B, §0,
§5.1 table and §1/§5 promise paragraphs overstate what is proved.

## 1. Method

- Read the audited note and verifier at `83e2e52`; ran the shipped verifier
  read-only (passes, prints the output recorded in the note's §6).
- Read the bd5 note and audit, the sharp note, and Definition P in the
  middle-band certified audit.
- Re-derived from the definitions: the subgroup identity and $d_W(s)\ge2$;
  the candidate chain; the corrected folding lemma; Lemmas 3.1–3.4 constants
  (bin variance $43/450$, exponents $49/295$, $1681/4420$, $49/485$); the
  medoid comparison; the work range $K^2\le n$; Lemma 3.5; the $p>\sqrt{L/\ln L}$
  counting; and the Definition P quantifiers.
- Wrote [verify_506_near_periodic_repair_audit.py](verify_506_near_periodic_repair_audit.py),
  not importing the shipped verifier: exact channel constants; subgroup
  identity on 1270 exact words (binary $L\le12$ all defect letters, ternary
  $L\le7$); $d_W(s)\ge2$ on 98 312 words; candidate count and Lemma 2.4 with
  the admissibility filter on 2844 exact words; corrected folding lemma on
  376 instances; the $L=2000$ family; the $r=1$ invariance on 589 008 cases;
  exact Bernstein exponents and numeric union grids; the per-seed $\eta$
  bound with factor 3; the min-shift Hamming triangle inequality on random
  triples; the $p=500$, $M=4$ nonemptiness witness.

## 2. Period selection

Throughout, $S$ is primitive of length $L$, $p\mid L$, $2p\le L$, $M=L/p$,
$W\in\Sigma^p$ has minimal period $p$, $S_x=W_{x\bmod p}$ off $E$, $|E|=r\le
M/4$, defect letters differ from the background. Primitivity and $p<L$ force
$r\ge1$ (else $S$ is a nontrivial power).

### 2.1 Lemma 2.1 — PASS

If $p\mid g$, $x\notin E\cup(E-g)$ gives $S_x=S_{x+g}=W_{x\bmod p}$, so
$D_g\le2r$. If $p\nmid g$, put $s=g\bmod p\ne0$. For a residue class
$c\bmod p$ let $e_c$ be the number of its $M$ positions in $E\cup(E-g)$;
$\sum_c e_c\le2r$ since each defect excludes at most two positions. Hence
$D_g\ge\sum_c(M-e_c)\mathbf1[W_c\ne W_{c+s}]\ge Md_W(s)-2r$.
$d_W(s)\ge2$: $d_W(s)=0$ would give $\gcd(s,p)$ as a period of $W$;
$d_W(s)=1$ is impossible because the unique mismatch lies on one cycle of
$c\mapsto c+s$, and a cyclic sequence changes value an even number of times
on each cycle. Thus $D_g\ge2M-2r\ge3M/2>2r$ (using $r\le M/4$; at $r=M/4$,
$3M/2>M/2$ strictly). So $\{g:D_g\le2r\}=p\mathbf Z_L$ exactly, $p$ is its
least positive element ($D_p\le2r$ and no $0<g<p$ qualifies), and the gap is
at least a factor 3. No $\sqrt{L/\ln L}$ hypothesis is used. **PASS.**
Minor note: the audited verifier's ternary block tests only one defect-letter
choice per defect set, so its "exhaustive" in §2.1 of the note overstates the
ternary part; my verifier tests all defect letters for $r\le2$ and seeded
choices beyond.

### 2.2 Theorem 2.2 — PASS, with a wording repair

At $L=2000$, $p=2$, $W=AC$, $E=\{1,9,\dots,1985\}$ (249 positions changed
$C\to A$): residue $1\bmod8$ has 250 positions, 249 defects ($A$) and the one
clean $C$ at 1993, so the folded majority is $A$ there and
$r_8=1$; residue $1\bmod4$ has 500 positions with 249 defects, majority still
$C$, so $r_4=249=r_2$. Also $D_2=498$, $D_8=2$, $8\le\sqrt{2000/\ln2000}
\approx16.22$. Hence $(2,AC,E)$ and $(8,AAACACAC,\text{one defect})$ are both
valid representations of the same $S$ in the class. **PASS** (finite instance,
reproduced exactly).

Repair to the gloss: §0 and §2.2 say no rule can return "the" $p$ from $S$
alone. What is proved is that the representation is not unique and that
minimal-defect selection need not return the generating $p$. A deterministic
rule could still return a canonical choice (e.g. smallest admissible period);
the correct statement is: *there is no distinguished $p$ determined by $S$
and the class axioms; any decoder must either choose a convention or, as
Lemma 2.4 does, work with whatever valid representation it selects.*

### 2.3 Lemma 2.3 — PASS

The corrected hypothesis is $g\bmod p\ne0$ (not $g\nmid p$), as the note
states. $D_p\le2r\le M/2=L/(2p)$, and every divisor $h<p$ has $h\bmod p=h\ne0$,
so $D_h\ge2M-2r\ge6r\ge3D_p$: $p$ is a candidate. For $h<L$, $D_h\ge2$:
$D_h=0$ makes $S$ $h$-periodic (imprimitive), and $D_h=1$ is excluded by the
cycle-parity argument on $\mathbf Z_L$. Candidates in increasing order satisfy
$D_{next}\le\tfrac13(\text{running minimum})\le\tfrac13 D_{prev}$, starting
from $D\le L/2$; hence $2\le(L/2)3^{-(k-1)}$, i.e.
$k\le1+\log_3(L/4)\le\log_3(L/2)+1$. Restricting to $h<L$ is lossless since
$p\le L/2$; the old note's $+2$ came from the always-candidate $h=L$
($D_L=0$). **PASS.**

### 2.4 Lemma 2.4 — PASS as exact-word; read version unproved

$p$ is a candidate with $r_p=r$ (each residue class mod $p$ has at most
$r\le M/4<M/2$ defects, so its majority is $W_c$) and $r_p\le M/4$; hence the
admissible minimiser $h^*$ has $r_{h^*}\le r$. If $p\nmid h^*$, the corrected
folding lemma gives $r_{h^*}\ge M-r\ge3M/4>M/4\ge r\ge r_{h^*}$, a
contradiction. The corrected folding lemma ($p\nmid h$, $h\mid L$ $\Rightarrow$
folded distance $\ge M-r$) is the bd5 audit's, re-derived there via
$g=\gcd(p,h)$ and $\sum_v m_v\le p-1$; I verified it exhaustively on 376
instances. The restricted version ($h^*\le H_{\max}=\sqrt{L/\ln L}$) is valid
under the added hypothesis $p\le H_{\max}$, which the note states. **PASS**
as an exact-word selection rule returning a multiple of $p$ with
$r_{h^*}\le\min(r,M_{h^*}/4)$ — and correctly *not* returning $W$.

**The gap.** Lemma 2.4 selects from $S$. The decoder sees only noisy reads.
The note never proves a read-based version: estimating $D_h$ for all $h\mid L$
(needed to form the candidate list) and estimating $r_h$ for each candidate
(folding each candidate) at $n=16L(t+\ln L)$ with total failure $\le\delta$
and in $O(nL)$ is not proved anywhere in the note. §5.1 charges selection
"$O(nL\log L)$ front end" and §5.2 item 3 lists an $O(nL)$ front end as open,
but (a) the statistical correctness of the front end at the stated $n$ is
not addressed (the sharp note's exact pair front end uses a constant of
order $14000$, not $16$; no constant-16 all-lag estimate is proved), and
(b) folding-per-candidate validation cost ($O(\log L)$ candidates $\times$
$O(nL)$, with a union-bound budget) is not accounted. This gap propagates to
Theorem B read end-to-end, to Theorem C completeness, and to (P-complete);
see §§3.5 and 6.

## 3. Folding and alignment

Fix $h\mid L$, $h\le\sqrt{L/\ln L}$, so $M_h=L/h\ge\sqrt{L\ln L}$ and
$h\log h\le L$ (indeed $h\ln h\le\sqrt{L/\ln L}\cdot\tfrac12\ln L
=\tfrac12\sqrt{L\ln L}\le L$ since $\ln L\le4L$). $S$ is $h$-periodic off
$r_h\le M_h/4$ positions; $V$ is the folded majority word; $r_c\le r_h$ is
the defect count in residue $c$.

### 3.1 Lemma 3.1 (seed majority) — PASS with repairs

Per position in a bin, $Z$'s increment has mean $14/15$ at a clean $V_c$,
$-14/15$ at an $a$-defect, $0$ elsewhere; variance $43/450$ in the nonzero
cases (and $1/30$ in the mean-zero case), so $\operatorname{Var}Z\le
\frac{43}{450}M_h<M_h/2$ and
$\mathbf E Z\ge\frac{14}{15}(M_h-2r_c)\ge\frac7{15}M_h$. Bernstein (range 1,
using the loose variance $M_h/2$) gives, for a *fixed* competing letter $a$,
failure $\le\exp(-\frac{49}{295}M_h)$, and $49/295>1/8$ exactly
($49\cdot8=392>295$). Repairs:

1. The majority failure is a union over the three letters $a\ne V_c$:
   $\le3e^{-\frac{49}{295}M_h}$, which is $\le e^{-M_h/8}$ only once
   $M_h\ge27$ (since $49/295-1/8=97/2360$ and $\ln3/(97/2360)\approx26.7$;
   checked numerically). In the theorem's range $M_h\ge\sqrt{L\ln L}\ge123$
   at $L=2000$, so the stated $e^{-M_h/8}$ and $\eta\le10^{-5}$ survive:
   $3he^{-\frac{49}{295}M_h}\le4.7\times10^{-8}$ on the divisor grid
   $L\ge2000$ (numeric, worst at $(2000,16)$). The lemma as printed lacks the
   range/factor qualifier.
2. "$h e^{-M_h/8}$ decreases in $L$" is asserted numerically. Along the
   boundary $h=\sqrt{L/\ln L}$, $\frac{d}{dL}\ln(\sqrt{L/\ln L}\,
   e^{-\sqrt{L\ln L}/8})<0$ for $L\ge2000$ because the exponential dominates;
   the note should state this one-line check rather than only a grid. The
   conclusion $\eta\le10^{-5}$ is correct in range.

### 3.2 Lemma 3.2 (alignment) — PASS (imported, re-derived)

For $T=V$ exactly and shift $s$ with $d_V(s)=d$, agreeing bins contribute 0;
in disagreeing bins a clean position contributes mean $14/15$ and a defect at
worst $-14/15$, with at most $r_h$ defects in those bins, so
$\mathbf E[\mathrm{score}(0)-\mathrm{score}(s)]\ge\frac{14}{15}Md-2r_h$
(the middle inequality $\frac{14}{15}(Md-2r_h)$ is stronger; the printed
$-2r_h$ is weaker and valid). Variance $\le Md$. Worst case $d=2$,
$r_h\le M/4$: gap $\ge\frac{41}{30}M$, Bernstein exponent
$\frac{(41/30)^2}{2(2+41/90)}=\frac{1681}{4420}\approx0.380$ (exact), and the
exponent grows with $d$. Union over $h-1$ shifts: $he^{-\Theta(M_h)}$.
**PASS.** Caveat the note should carry: this needs $d_V(s)\ge2$ for all
$s\ne0$, i.e. $V$ of minimal period exactly $h$; see the normalisation repair
in §3.5.

### 3.3 Lemma 3.3 (medoid) — PASS with repairs; printed proof flawed

The printed comparison writes $\mathrm{score}(E)=qKh+(1-q)Km$ and
$\mathrm{score}(B)\le qKm+(1-q)Kh$ with a *common* $m=\mathrm{mm}(E,B)$.
But $m$ depends on which bad template $B$ is meant; a single bad template
matching exact templates in $h-1$ bins while all other bad templates match
in $0$ bins is not excluded by the printed argument, and with $q$ barely
above $1/2$ the printed difference $(2q-1)K(h-m)$ need not be positive for
that $B$ if the "bad–bad" terms are bounded independently. The statement is
nevertheless true, by the standard metric repair:

> Let $d(X,Y)=h-\mathrm{mm}(X,Y)$ be the minimum Hamming distance over
> shifts (a metric on rotation classes; the audited verifier's finite check
> with a common $m$ at $q=3/5$ does not prove this). Exact templates are the
> zero class; a bad template $B_j$ has $d_j=d(B_j,V)\in[1,h]$. Minimising
> total $\mathrm{mm}$ is minimising total distance. For an exact template
> the total distance is $\sum_{\text{bad }i}d_i$. For $B_j$ it is
> $qKd_j+\sum_{\text{bad }i}d(B_i,B_j)
> \ge qKd_j+\sum_i(d_i-d_j)=\sum_i d_i+(2q-1)Kd_j>\sum_i d_i$
> when $q>1/2$, using $d(B_i,B_j)\ge d_i-d_j$ (triangle inequality through
> the exact class). Hence every medoid maximiser is exact.

So **Lemma 3.3's statement PASSes** (with this proof), and the audited
verifier's block 10, which tests only the common-$m$ formulas at $q=3/5$,
should be read as evidence for $\mathrm{mm}(E,B)\le h-1$ and rotation
invariance only, not for the comparison.

Chernoff: each seed is exact with probability $\ge1-\eta$, $\eta\le10^{-5}$
(§3.1). $\Pr[q\le1/2]\le\exp(-KD(\tfrac12\|\eta))$ with
$D(\tfrac12\|\eta)=\tfrac12\ln\frac1{4\eta(1-\eta)}\approx5.06$ nats at
$\eta=10^{-5}$. With $K=\lceil c_1(t+\ln L)\rceil$ and $c_1=1$,
$5.06(t+\ln L)\ge t\ln2+\ln3$ for all $t\ge3$, $L\ge2000$; so $c_1=1$
suffices and "sufficiently large" can be replaced by the explicit $c_1=1$
(weakening the range condition in Theorem B accordingly). Also, the first
$K$ reads serve both as seeds and (in step 3) as consensus reads; conditioned
on seed exactness their noise is biased. Repair: reserve disjoint reads for
seeds and consensus (costs $K=o(n)$ reads; $n-K\ge15L(t+\ln L)$ at the stated
parameters), or carry the bounded-contribution argument ($K$ reads move any
$X_{c,a}$ by at most $KM_h=nM_h/(16h)$-scale terms, below the $\frac7{15}n$
threshold). The note does neither.

### 3.4 Lemma 3.4 (majority + per-letter test) — PASS with repairs

(a) Majority: per bin over $n$ aligned reads the exponent is
$\frac{49}{295}nM_h$; with $nM_h\ge16L(t+\ln L)$ the union over $h$ bins is
$\ll\delta/3$ for $t\ge3$ (the exponent exceeds $10^4$ at $L=2000$ already).
(b) Per-letter: $X_{c,a}$ has mean $0$ at clean positions, $14/15$ at
$a$-defects, $0$ at other-letter defects, so
$\mathbf E X_{c,a}=\frac{14}{15}nr_{c,a}$; summands in $[-1,1]$ (indeed
$[-\tfrac1{60},\tfrac{59}{60}]$), variance $\le nM_h/4\le nM_h$. Bernstein at
$s=\frac7{15}n$ gives exponent
$\frac{49}{225}\cdot\frac{n}{2M_h+14/45}\ge\frac{49}{485}\frac{n}{M_h}$ for
$M_h\ge2$ (equivalent to $35M_h\ge70$; exact). Since $n/M_h=16h(t+\ln L)$,
the exponent is $\ge1.616\,h(t+\ln L)$, which exceeds
$t\ln2+\ln(18h^2)$ (the correct union constant for $3h$ pairs with the
factor 2: $3h\cdot2e^{-E}\le2^{-t}/3$) already at $h=1$ by a wide margin —
the note's $\ln3h^2+\ln2$ understates the needed constant by $\ln3$, but the
margin absorbs it, and its "$3h^2$ pairs" overcounts the $3h$ pairs.
On the complement, $|X-\mathbf EX|<\frac7{15}n$ is below half the
one-defect signal $\frac{14}{15}n$, so rounding recovers $r_{c,a}$ exactly,
including bins with two defect letters of equal multiplicity (the bd5
audit's objection is genuinely fixed). The exact Bernstein arithmetic in
both the note and my verifier checks out.

Repairs needed (same for (a) and (b)):

1. **Alignment is missing.** Step 3 aligns every read; Lemma 3.4's proof
   begins "After correct alignment". A read misaligns with probability
   $\le he^{-0.38M_h}$ (Lemma 3.2), but a union bound over $n$ reads is
   *not* available for arbitrary $n$ (it fails once $n\gtrsim e^{0.38M_h}$,
   which the range $t+\ln L\le16L/c_1^2$ does not by itself exclude for
   fixed $L$ and large $t$... in fact the range caps $t=O(L)$, so
   $n=O(L^2)$ and the union does close *inside Theorem B's range*; but
   Lemma 3.4 is stated without that range, and Definition P needs all
   $n$ above threshold). The correct repair, valid for all large $n$, is
   the fraction argument: the number of misaligned reads is
   $\mathrm{Bin}(n,\rho)$, $\rho\le he^{-0.38M_h}$; with probability
   $\ge1-\delta/4$ at most, say, $2n\rho+n\rho^2$ reads misalign, each
   moving any $X_{c,a}$ by at most $M_h$ and any bin gap by at most
   $2M_h$; since $\rho$ is exponentially small in $M_h\ge\sqrt{L\ln L}$
   while the signal scales are $\frac7{15}n$ and $0.45nM_h$, the bias is
   below threshold. This event must be added to (and re-budgeted in) the
   $\delta/3+2\delta/3$ split; the margins are wide enough that $C=16$
   survives, but as written Lemma 3.4's probability is unconditional while
   its proof is conditional.
2. **Conditioning on $\widehat V$.** $X_{c,a}$ is defined with the estimated
   $V_c$. The proof must condition on the majority event (a) holding, i.e.
   state (b) on the intersection of the two good events. As written the
   order is implicit; harmless once stated.
3. **Seed reuse** (§3.3): same disjointness repair applies to the aggregate
   $C$.

### 3.5 Theorem B and the $O(nL)$ claim — conditional PASS; end-to-end FAIL

Work of §3.1 given $h$: $O(KL)$ folding seeds, $O(K^2h\log h)$ pairwise
medoid convolutions, $O(nh\log h)$ alignments. With $h\log h\le L$ and
$K=\lceil c_1(t+\ln L)\rceil$, $K^2\le n$ is (up to the $\lceil\,\rceil$
constant factor, which $O(\cdot)$ absorbs but the stated exact range
$t+\ln L\le16L/c_1^2$ does not) equivalent to the stated range. The
convolution subroutine (exact cyclic convolution in $O(h\log h)$ word
operations) is imported from the accepted notes; the note should say so at
Theorem B, since word-RAM exact convolution is part of the $O(nL)$ claim.

Two scope repairs are essential:

1. **Normalisation is not in the algorithm.** §3's preamble replaces $h$ by
   the minimal period $q$ of $T_1$ if $q<h$. This is needed: if $V$ has
   period $q<h$, Lemma 3.2's gap vanishes at shifts that are multiples of
   $q$, alignment is ambiguous by those shifts, and per-letter residues mod
   $h$ get permuted. (The preamble's "every bound improves" is also wrong
   for the per-letter exponent, which scales as $n/M_q<n/M_h$; it still
   closes because $n/M_q=16q(t+\ln L)$.) Steps 1–4 must include the explicit
   re-folding step, and Lemma 3.4(b) must be read at the normalised period.
2. **Given $h$ vs selected $h^*$.** Theorem B (§3.5) is stated "with $h=p$"
   and returns $W$. The pipeline the note proposes selects $h^*$ (Lemma 2.4),
   which may be a proper multiple of $p$ with folded word $V\ne W$ up to
   rotation (Theorem 2.2: $V_8=AAACACAC$ is not a rotation of $AC$). Folding
   at $h^*$ returns $V$ and its defect profile, not $W$. So:
   - Theorem B **given $h=p$**: PASS with the repairs above.
   - Theorem B **given $h^*$** (the pipeline's actual input): returns the
     $h^*$-representation $(V,r_{c,a})$; the "$W$ up to rotation" conclusion
     is false in general (counterexample family). §5.1's folding row repeats
     the $W$ output under "given $h^*$" — incorrect as printed.
   - **End-to-end $O(nL)$ from reads**: FAIL. Computing $h^*$ from reads
     needs $D_h$ at all divisors (all-lag pair front end, $O(nL\log L)$ by
     convolution, or $O(nL\tau(L))$ direct) plus per-candidate folding
     validation — the note itself says so in §5.2 item 3 and §7 ("the
     selection front end is $O(nL\log L)$", "$O(nL)$ open"), but Theorem B's
     statement and proof charge only §3.1 work, §0 presents Theorem B
     without the "given $h$" qualifier in its hypothesis list (it lists
     $p\le\sqrt{L/\ln L}$ as a property of the truth, not as an algorithm
     input), and §5.1's $[S]$ row claims $O(nL)$ unqualified. The dependency
     is therefore *disclosed in the limitations but silent in the theorem*.
     Corrected statement: "Given the period $h$ (resp. $h=p$), the folding
     stage is $O(nL)$ in the stated range. End-to-end from reads, including
     selection, the proved work is $O(nL\log L)$; $O(nL)$ is open, and the
     statistical correctness of read-based selection at $n=16L(t+\ln L)$ is
     not proved in this note."

Also note Theorem B's range with $c_1=1$ "covers $\delta\ge2^{-32000}$ at
$L=2000$": $t\le16\cdot2000-\ln2000\approx31992$, so $\delta\ge2^{-31992}$;
the printed $32000$ is a rounding, harmless.

## 4. The $[S]$ case and the counterexample family

Lemma 3.5: if $S$ is $V_{x\bmod h}$ ($h\mid L$) off one position $y$ with
letter $a$, then for any $y'\equiv y\ (h)$ the word $V$ with $y'$ changed to
$a$ is the rotation of $S$ by $y'-y$, since $V$ is $h$-periodic and $h\mid L$.
Correct for every $V$ (no minimality needed). **PASS**, and my exhaustive
check (589 008 cases) agrees with the note's.

Coverage: the $L=2000$ family has $r_8=1$, $h^*=8$ under Lemma 2.4 (candidates
$\{2,8\}$; admissible minima $(249,2)$, $(1,8)$; restricted range includes 8),
so Theorem C's hypothesis holds for this $S$ at the exact-word level, and
folding at $h^*=8$ reconstructs $[S]$ (verified: every $y\equiv c_0\ (8)$
gives a rotation of $S$). More generally $H_q$ (selected total $=1$) contains
every truth with generating $r\le1$: then $1\le r_{h^*}\le r\le1$ (the lower
bound by primitivity, since $r_h=0$ for $h<L$ would make $S$ imprimitive).
**PASS**, conditional on the pipeline actually obtaining $h^*$ and the
folding good event — i.e. subject to the §2.4/§3.5 gaps. The note's §3.4
sentence "On the good event it is a rotation of the true $S$" is correct;
what is not established is that the good event includes a correct
*read-based* selection at the stated $n$.

For total $\widehat r\ge2$ the note correctly declines to output $[S]$; the
quotient step is the remainder (§5.2 item 1), and the residual identity for a
general representation $(h^*,V)$ (same proof with $p:=h^*$) is imported from
the bd5 note, where it passed with the support repair ($P$ supported *in*
$E-E$, equality only for $r=2$). The repair note does not mention this
generalisation; it should, since the pipeline feeds $h^*$, not $p$, into the
quotient step.

## 5. Periods above $\sqrt{L/\ln L}$ and the remainder list

### 5.1 §4.1 — PASS with repairs

$M\ge4$ is necessary for the class to be nonempty ($r\ge1$ and $r\le M/4$),
so $p\le L/4$; the class at $p=500$, $L=2000$, $M=4$ is populated (e.g.
$W=A^{499}C$ with one defect; verified). At $(2000,500,4)$,
$pe^{-M/8}=500e^{-0.5}>300$: the *bound* $he^{-M_h/8}$ is vacuous, and the
per-bin seed failure $3e^{-\frac{49}{295}M}$ at $M=4$ is $\approx1.5$ —
also vacuous as an upper bound. The note's conclusion "a seed template may
be wrong in many bins" is true for worst-case $r_c=M/4$ (a direct per-bin
computation gives constant per-bin failure probability, hence many wrong
bins w.h.p.), but the note proves only that the *upper bound* fails. Repaired
statement: "the exact-seed bootstrap is not available: the union bound is
vacuous, and for $r_c\) comparable to $M/4$ a single folded read has
constant-order per-bin failure probability." The alignment margin also
degrades ($M$ small), as stated. **PASS with this repair.**

### 5.2 §4.2 defect anchoring — FAIL as stated

Three problems. (i) Arithmetic: "$O(r^2)$ candidate offsets; verifying one
candidate costs $O(r)$; so a read costs $O(r^2)$" — $O(r^2)\times O(r)=O(r^3)$
per read by the note's own numbers; $O(nL+nr^2)$ does not follow. Either the
verification must be $O(1)$ amortised via an explicit table argument (not
given: pair tables give candidate *generation*, not $O(1)$ verification
against noisy letters), or the total is $O(nL+nr^3)$, which is $O(nL)$ only
for $r=O(L^{1/3})$. (ii) The section opens "suppose the defect profile modulo
$h$ is known" — for $p>\sqrt{L/\ln L}$ obtaining that profile is precisely
the unproved step (§5.1 above); the analysis is conditional on it.
(iii) For $r=2$, "the two defect residues are detected with distinct letters
and the pair is unambiguous" is listed as a promise of the sub-class, but a
single read at 5% noise has $\approx L/20$ spurious non-background letters;
detecting the two true defect markers in one read is not possible as
assumed, and no detection procedure at the sharp count is given. The final
sentence ("extends the $O(nL)$ quotient from $r=2$ to $r=O(\sqrt L)$ with
stated promises") is therefore unsupported. What survives: the counting
$r\le M/4<\sqrt{L\ln L}/4$, so $r^2$ exceeds $L$ by a factor up to
$\ln L/16$ (exactly when $L>e^{16}$), and homometric collisions (imported,
bd5 §5) block pair-only determination. §4.2 should be relabelled heuristic /
conditional, with the $O(r^3)$ correction. The honest headline — no $O(nL)$
proof in the range $p>\sqrt{L/\ln L}$ — is correct.

### 5.3 §5.2 remainder list — PASS with repairs

Items 1 (quotient $\ge2$), 2 ($p>\sqrt{L/\ln L}$), 4 ($p\nmid L$), 5
($r>M/4$), 6 ($L<2000$; $L\le9$ imported from the rigid decoder), 7
(convolution obstruction as one-way **conjecture**) are correct as labelled.
Repairs/omissions:

- Item 3 (front end): candidates are a subset of *all* divisors; forming the
  list needs $D_h$ at all $\tau(L)$ divisors, not "at $O(\log L)$ divisors"
  ($\tau(L)$ is $L^{o(1)}$, not $O(\log L)$ in general — e.g. $\tau(10^6)=49$
  while $\log_3(5\times10^5)\approx12$). The all-lag route gives all $D_g$ at
  once in $O(nL\log L)$ regardless. Also missing: per-candidate folding
  validation cost and the statistical correctness of read-based $D_h$/$r_h$
  estimation at $n=16L(t+\ln L)$ (§2.4) — this belongs in the remainder list
  as its own item, distinct from the $O(nL)$-vs-$O(nL\log L)$ cost question.
- Missing item: the extreme-confidence range $t+\ln L>16L/c_1^2$ (Theorem B
  does not apply; Definition P requires all $u$). §5.1 mentions the range in
  the folding row and §5's promise paragraph, but §5.2 does not list it.
- Missing item: alignment-fraction and seed-disjointness repairs (§§3.3–3.4)
  — these are proof gaps in the stated range, closable with the repairs
  given, but they are gaps in the note as written.
- §5.1 table, selection row: work "$O(nL\log L)$ front end" should read
  "cost known, read-based correctness at the stated $n$ unproved".

## 6. Promise-soundness (Definition P)

Definition P (middle-band audit §4.1): branch $q=(H_q,N_q,\mathrm{out}_q)$,
$\mathrm{out}_q$ in worst-case $O(nL)$, constants $C_0\ge1$, $c_q$;
**(P-complete)** for every $S\in H_q$, $B\ge|S|$, $u\ge3$,
$n\ge N_q(B,L,u)\le c_qN^*(B,L,2^{-u})$, $\mathrm{out}_q$ returns a verified
certificate for a rotation of $S$ with probability $\ge1-2^{-u}$;
**(P-sound)** for every $L\ge2$, $B\ge L$, $S\in C_{506}$ with $|S|\le B$,
$u\ge3$, $n\ge C_0N^*(B,L,2^{-u})$,
$\Pr[\mathrm{out}_q\text{ returns verified }(g,C), g\text{ not a rotation of }S]
\le2^{-u}$. The note's §1 restatement matches. **PASS (5a).**

### 6.1 (P-complete) for the Theorem C branch — FAIL as stated

1. **Range.** Theorem C/B require $L\ge2000$ and $t+\ln L\le16L/c_1^2$.
   (P-complete) quantifies over all $S\in H_q$ (all $L$) and all $u\ge3$.
   The note's §5 concedes completeness only for
   $u\le16L/c_1^2-\ln L$ ("the extreme range is the remainder") — an honest
   sentence that contradicts the §1 claim "completeness is Theorem C" for a
   Definition P branch. As stated, the branch is not promise-certified.
2. **Selection.** $H_q$ is defined via "the selected representation", but no
   read-based selection procedure with a correctness proof at
   $N_q=16L(u+\ln L)$ is given (§2.4). $\mathrm{out}_q$ "as in §3" takes $h$
   as input. Completeness for $S\in H_q$ from reads alone is therefore not
   proved even inside the $L,u$ range.
3. **Competitive constant.** $N_q=16L(u+\ln L)\le c_qN^*(B,L,2^{-u})$ needs
   $N^*(B,L)\ge c_q^{-1}16L(u+\ln L)$. At $B=L$ the sharp lower bound
   $N^*\ge10^{-8}L(u+\ln L)$ (imported) gives $c_q=1.6\times10^9$; monotonicity
   in $B$ extends it to $B>L$. Repairable, but the note never states $c_q$
   or cites the lower bound. (This repair works; it is listed for
   completeness, not as a failure of the inequality.)

Corrected (P-complete) statement that *is* proved (after §§3.3–3.5 repairs):
for $S$ near-periodic with $p\mid L$, $2p\le L$, $r\le M/4$, $p\le\sqrt{L/\ln L}$,
$L\ge2000$, $u\ge3$ with $u+\ln L\le16L$ ($c_1=1$), *given* $h^*$ from exact
selection, $\mathrm{out}$ returns $[S]$ with probability $\ge1-2^{-u}$ at
$n=\lceil16L(u+\ln L)\rceil$ whenever $r_{h^*}=1$. That is a conditional
subroutine guarantee, not (P-complete).

### 6.2 (P-sound) for the Theorem C branch — FAIL as stated (unproved)

Definition P (P-sound) quantifies over **all** $S\in C_{506}$ with $|S|\le B$:
lengths $|S|>L$ (reads are then length-$L$ windows, not full rotations),
length-$L$ truths outside the near-periodic class, near-periodic truths with
$p>\sqrt{L/\ln L}$ or $r>M/4$, and every $n\ge C_0N^*(B,L,2^{-u})$ (with $C_0$
a branch constant the note never specifies; note $C_0$ must satisfy
$n\ge C_0N^*$ $\Rightarrow$ the algorithm's hypotheses, e.g. via the sharp
bounds $C_0\approx1.6\times10^9$ would be needed to force
$n\ge16L(u+\ln L)$ from below — and at such $n$ the all-reads alignment union
bound fails, so the fraction repair of §3.4 is also needed here).

The note's argument — "on the complement of the Bernstein failure event of
Lemma 3.4, a rounded total of 1 means the exact folded profile has one
defect" — is valid only where Lemma 3.4 is proved: $S$ in the near-periodic
class at $h=L$, $r_h\le M_h/4$, exact reference, correct alignment. Outside
that regime: the reference need not be exact, alignment need not correspond
to true residues, $V_c$ is an argmax of scrambled bins, and the per-letter
rounding estimates folded counts of the *aligned* histograms, which need not
correspond to a one-defect representation of $S$. In particular the repaired
algorithm drops the old note's validation checks (minimal period of
$\widehat V$, per-bin top-frequency and per-class defect caps) that any
soundness proof would need, and $\mathrm{out}_q$ is not specified on inputs
with no candidate, no admissible $h^*$, or $L<2000$. I did not construct a
concrete $S\in C_{506}$ and $n\ge C_0N^*$ where the natural completion of
$\mathrm{out}_q$ returns a wrong certificate with probability $>2^{-u}$ —
the obvious $h=1$ folded-count example does *not* work, since the per-letter
excess estimates true folded letter counts ($\widehat r_{1,a}\to\#\{a\text{ in }S\}$)
and totals $>1$ decline — so (P-sound) for a suitably completed $\mathrm{out}_q$
may well be true. But as written it is **not proved**, and the note's
sentence "The branch is sound for all $S\in C_{506}$" is unsupported. Repair
requires: a complete specification of $\mathrm{out}_q$ on all inputs
(read-based selection with decline conditions and self-checks), a soundness
proof quantifying over all $S\in C_{506}$ (in particular $|S|>L$), an explicit
$C_0$, and the alignment-fraction repair at large $n$.

### 6.3 Other stages as branches

Folding-only (Theorem B) outputs $(V,r_{c,a})$, not a certificate for $[S]$,
and needs $h$ as input: not a Definition P branch. The quotient/defect-anchor
stage (§4.2) is conditional and outputs partial data: not a branch. The
selection stage (Lemma 2.4) is an exact-word rule, not a read algorithm.
Hence the note establishes **no** promise-certified branch in the sense of
Definition P; it establishes a promising conditional folding subroutine plus
an exact-word selection rule, with the front end and soundness as the open
work. This matches the note's own §7 limitations, but not its §1/§5 promise
paragraphs, which should be downgraded to the corrected statements above.

## 7. Finite verifier

`python3 docs/research/verify_506_near_periodic_repair_audit.py` (standard
library only). Recorded output 2026-12-11:

```
[ok] channel constants exact: mu=271/300, p0=29/300, p_ne=29/900, lambda^2=196/225, alpha=59/56, beta=-1/56
[ok] subgroup identity {g: D_g<=2r} = p Z_L, p = min positive, and D_g >= 3M/2 off p Z_L: 1270 exact words (binary L<=12 all defect letters, ternary L<=7)
[ok] d_W(s) >= 2 for s != 0 (mod p) on 98312 minimal-period words
[ok] candidate count <= log_3(L/2)+1 (observed max 2) and selection with the admissibility filter returns h a multiple of p with r_h <= min(r, M_h/4): 2844 exact words (binary L<=14)
[ok] L=2000 family: r_2=249, r_4=249, r_8=r_16=r_40=r_200=1, D_2=498, D_8=2; the rule selects (r,h)=(1,8); V_8=AAACACAC is not a rotation of W=AC; [S] is recovered from (V_8,c0,a) for every y = c0 mod 8
[ok] total-defect-one reconstruction: every y in the defect residue gives the same rotation class (589008 exact cases)
[ok] constants: 49/295>1/8, 1681/4420>0, per-letter 49/485 for M>=2; medoid Chernoff exponent ~5.06 per seed; union bounds hold on the L>=2000 divisor grid (numeric)
[ok] corrected folding lemma r_h >= M-r whenever p does not divide h (376 exact instances, binary L<=14)
[ok] per-seed eta <= 3h exp(-(49/295)M) <= 4.61e-08 <= 1e-5 on the divisor grid, and 3exp(-(49/295)M)<=exp(-M/8) for M>=27; min-shift Hamming triangle inequality on 540 random triples
[ok] p>sqrt(L/lnL): L=2000,p=500,M=4 is populated (W=A^499 C, one defect) and p e^(-M/8)>300, so the seed bound fails; in range the max is 2.62e-06
    L=2000: tau(L)=20 candidate evaluations needed by the exact selection
    L=5000: tau(L)=20 candidate evaluations needed by the exact selection
    L=20000: tau(L)=30 candidate evaluations needed by the exact selection
    L=100000: tau(L)=36 candidate evaluations needed by the exact selection
    L=1000000: tau(L)=49 candidate evaluations needed by the exact selection
[ok] work range K^2<=n and h log h<=L hold; selection needs one folding/convolutions per divisor, i.e. O(nL tau(L)) or O(nL log L) by all-lag convolution, not O(nL)
OK: all near-periodic repair audit checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the arguments above. The shipped audited
verifier was also run read-only and passes; where its finite checks test a
stronger/weaker statement than the note claims (ternary defect letters,
common-$m$ medoid formulas), this audit says so in §§2.1 and 3.3.

## 8. Limitations of this audit

- I did not re-prove the imported sharp-note bounds, the bd5 residual
  identity, or the exact-convolution subroutine; I checked the uses and
  constants.
- The medoid metric repair, alignment-fraction repair, and disjoint-seed
  repair are given as proof sketches with the constants checked; a full
  rewrite of Theorem B with the corrected budget ($C=16$ plausibly survives
  — margins are wide — but is not re-proved here line by line) is future work.
- (P-sound) is judged *unproved*, not false: no explicit violating
  $(S,B,n,u)$ for a completed $\mathrm{out}_q$ is exhibited here. The
  $h=1$ candidate counterexample was tested and fails (per-letter excess
  estimates true folded counts), which is recorded in §6.2.
- No statement is made about $B>L$ decoding, a length selector, Lean, or
  milestone completion.

## 9. Ledger

- **Question.** Is the near-periodic repair note correct in (1) the subgroup
  identity, representation non-uniqueness, candidate count and
  minimal-defect selection; (2) the folding theorem at $n=16L(t+\ln L)$ for
  $p\le\sqrt{L/\ln L}$, $r\le M/4$, $L\ge2000$, including every
  Bernstein/Chernoff constant and whether the $O(nL)$ claim depends on the
  open selection front end; (3) the $[S]$ case at total defect count 1 and
  coverage of the counterexample family; (4) the account of
  $p>\sqrt{L/\ln L}$ and the remainder list; (5) promise-soundness of each
  branch under Definition P?
- **Result.** (1) PASS (exact-word), with a wording repair on "no rule can
  return $p$". (2) The folding statistics PASS with stated repairs (factor-3
  and range in Lemma 3.1; metric proof for the medoid; alignment-fraction
  event and re-budgeting in Lemma 3.4; explicit normalisation step; disjoint
  seeds) as a stage given $h$ resp. $h=p$; the end-to-end $O(nL)$ decoder
  claim FAILs as stated — selection from reads is $O(nL\log L)$ known /
  $O(nL)$ open and its statistical correctness at the stated $n$ is unproved.
  (3) PASS, conditional on obtaining $h^*$; covers the $L=2000$ family
  exactly. (4) §4.1 PASS with repairs (bound failure vs failure);
  §4.2 FAIL as stated ($O(r^3)$ correction, profile-known assumption);
  remainder list PASS with the omissions in §5.3. (5) Definition P restated
  correctly, but no stage is a promise-certified branch as written:
  (P-complete) FAILs on range and on the missing front end ((P-sound) FAILs
  as proved — in-class only, $\mathrm{out}_q$ unspecified outside $H_q$,
  $C_0$ missing).
- **Epistemic class.** Analytical independent audit (re-derivation) with
  exact bounded computations; no Lean, no milestone claim.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$ for the audited claims; Definition P as
  in the middle-band certified audit; imported sharp-note bounds and
  exact-convolution subroutine as labelled.
- **Evidence.** Re-derived proofs in §§2–6; independent verifier output in
  §7; shipped verifier run read-only (passes).
- **Failed approaches.** In the audited note: common-$m$ medoid comparison;
  unconditional Lemma 3.4 without an alignment event; Theorem B stated
  without the "given $h$" qualifier while §5/§7 concede the front end;
  §4.2 candidate-verification arithmetic; Definition P claimed from an
  in-class conditional guarantee. In this audit: an $h=1$ soundness
  counterexample was constructed and refuted (per-letter excess estimates
  true folded counts, so totals $>1$ decline) — recorded so the next packet
  does not repeat it.
- **Recommended next packet.** (i) Rewrite Theorem B with the repairs here
  (metric medoid proof, alignment-fraction lemma, disjoint seeds, explicit
  normalisation, re-budgeted $\delta$) and a stated $c_1=1$; (ii) prove a
  read-based selection front end at the sharp count (correctness first, then
  $O(nL)$ vs $O(nL\log L)$), including per-candidate validation; (iii) complete
  $\mathrm{out}_q$ with decline/self-check conditions and prove (P-sound) over
  all $C_{506}$ with an explicit $C_0$, or restrict the branch honestly;
  (iv) the quotient step for total $\ge2$; (v) $p>\sqrt{L/\ln L}$ by a
  non-seed reference method.
- **Branch and commit.** `research/506-s49-bd6audit-20261211`; this note and
  `verify_506_near_periodic_repair_audit.py` at the commit shown by
  `git log -1` on the branch.
