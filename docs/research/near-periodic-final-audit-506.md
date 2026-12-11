# Independent audit of the near-periodic final note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-bd7audit-20261211`. The audited packet is
`docs/research/near-periodic-final-506.md` together with
`docs/research/verify_506_near_periodic_final.py` at commit `b8543da` of
`origin/research/506-s49-bldecode7-20261211` (the audited branch was not
edited; those two files are named in code font because they are not on this
branch). This is an audit of a research note: it settles no milestone, makes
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

Context notes read and used, on `origin/optimal-noisy` at `e5df7d2e`:
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) with its
audit [near-periodic-full-read-audit-506.md](near-periodic-full-read-audit-506.md);
[near-periodic-repair-506.md](near-periodic-repair-506.md) with its audit
[near-periodic-repair-audit-506.md](near-periodic-repair-audit-506.md);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with its audit
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with its audit
[composition3-audit-506.md](composition3-audit-506.md) (Definition P with
Definition V, the full-home-class condition, Remark 3.3'');
[noisy5-full-length-lower-506.md](noisy5-full-length-lower-506.md) and
[noisy5-statistical-fano-506.md](noisy5-statistical-fano-506.md) (the sharp
$B=L$ lower bound $N^*(L,L,\delta)\ge10^{-8}L(t+\ln L)$, kernel-checked
there).

Companion bounded verifier:
[verify_506_near_periodic_final_audit.py](verify_506_near_periodic_final_audit.py)
(standard library only; exact `Fraction`/integer arithmetic except lines
labelled numeric). It was written from the definitions and does not import
the audited verifier. Recorded output is in §7.

Labels: **proved** (re-derived here), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point), **imported**
(proved in an accepted note), **open**, **conjecture**.

## 0. Summary of verdicts

| # | Claim | Verdict |
|---|---|---|
| 1a | Theorem F conclusion: with $C_0=7000$, $C=350$, $L\ge2000$, $\arg\min_h\hat D_h$ is a multiple of $p$ with $D_{h^*}\le2r$, probability $\ge1-\delta/3$, worst-case $O(nL)$ | **PASS with stated repairs** (§2: the proved tolerance is $M/4$, not $s_0$; the $\lceil\,\rceil$ in $n_{\rm sel}$ and the decline-path enumeration cost need the stated fixes; the union exponent itself closes) |
| 1b | The uniform tolerance claim "$|\hat D_h-D_h|<s_0=\sqrt{L\ln L}/4\le M/4$ … (which follows from the $M/4$ bound)" | **FAIL as stated**: $s_0\le M/4$, so the $M/4$ bound does not imply the $s_0$ bound. The argmin conclusion survives at tolerance $M/4$ (§2.2) |
| 2a | Limitation L1 finite instance ($L=200$, $p=1$, $r=24$, $D_5=2$, $r_5=16>10$) | **PASS** (recomputed exactly) |
| 2b | Scope of L1 against the $L\ge2000$ theorems | **PASS with stated repair**: $L=200$ is below the proved range; a scaled in-range analogue is supplied in §3 ($L=2000$, $D_5=2$, $r_5=200>100$) |
| 2c | "$O(nL\log L)$ is the fastest rigorous admissible route" | **PASS as best-known wording**: the note states known cost $O(nL\log L)$ with $O(nL)$ **open** and no lower bound claimed; it is not stated as a proved lower bound. Repair: statistical correctness of that route at $C=350$ is unstated (§3) |
| 3a | Lemma 3.1 (factor 3, range $M\ge27$, monotonicity) | **PASS** |
| 3b | Lemma 3.2 alignment (imported) | **PASS** |
| 3c | Lemma 3.3 medoid (metric proof, $c_1=1$, disjoint seeds) | **PASS** |
| 3d | Alignment-fraction event and bias bound, $K_*=7hs$ | **FAIL as written**: $7/16<(7/15)/2$ is false; the remaining per-letter threshold is $(7/240)N$ and the exponent shrinks by $1/256$. Repaired with $K_*=\lceil hs\rceil$ the argument closes (§4.4) |
| 3e | Explicit normalisation step | **PASS with stated repair**: "minimal period" must be read cyclically (then $q\mid h$) |
| 3f | Lemma 3.4 majority + per-letter test (given the repaired alignment event) | **PASS with stated repairs** |
| 3g | Theorem B given $h^*$ (statement, $2\delta/3$ budget, scope $h=p$ vs $h=h^*$) | **PASS with stated repairs** (3d, 3e); the statement itself survives the repair |
| 3h | Theorem C / Lemma 3.5 and the $L=2000$ family | **PASS with stated repairs**: $H_q$ must be defined existentially (a total-1 representation exists); the completeness link from the $D$-argmin then goes through the minimal total-1 period (§5.2) |
| 4a | Branch $\mathrm{out}_q$ specification and decline gates | **PASS with stated repairs** (minimal-period gate read post-normalisation; top-frequency gate needs an explicit budget, which closes with wide margin) |
| 4b | (P-complete) on $H_q$ with $c_q=3.5\times10^{10}$ | **FAIL as a Definition-P statement** (all $u\ge3$): proved only for $s\le16L-3$. **PASS with stated repairs** as the restricted-range statement, with $c_q$ correct |
| 4c | (P-sound) outside $H_q$ | **PASS** (honesty claim): correctly left unproved, no $C_0$ claimed, no counterexample claimed; consistent with [composition3-promise-506.md](composition3-promise-506.md) Remark 3.3'' |
| 5a | End-to-end $O(nL)$ on exactly the stated class | **PASS with stated repairs** (§6: decline-path enumeration is $O(\sqrt L)$, not $O(1)$, but still $O(nL)$; $s\le16L$ vs $s\le16L-3$ harmonised) |
| 5b | Exact class and remainder list (§5 of the note) | **PASS with stated additions** (§6) |

Bottom line: the note's three headline statements are, after the repairs
below, correct as *restricted* statements: an $O(nL)$ multiple-finder
(Theorem F), a folding theorem given the period (Theorem B), and a
complete-on-$H_q$ self-check branch with soundness open (Theorem C). The
load-bearing defects in the text as written are (i) the reversed tolerance
in Theorem F, (ii) the false bias inequality $7/16<(7/15)/2$ in the
alignment-fraction event, which collapses the per-letter exponent as
printed, and (iii) the $H_q$ definition by "the selected representation",
which does not by itself connect the read-based $D$-argmin to completeness.
All three are repairable without changing any constant except the
alignment allowance $K_*$; the repairs are given in §§2, 4.4 and 5.2. The
note does not establish a promise-certified branch in the sense of
Definition P (its (P-complete) is range-restricted and its (P-sound) is
open), and it says so; milestone 2 is not settled and is not claimed.

## 1. Method

- Read the audited note and verifier at `b8543da`; ran the shipped verifier
  read-only (it passes and prints the output recorded in the note's §6).
- Read the context notes and audits listed in the header.
- Re-derived from the definitions: the single-lag statistic's expectation,
  range and second moment; the 3-colouring concentration and its union
  bound at $C_0=7000$; the $D$-only counterexample; every repair-audit item
  (B1–B5) as applied in the rewritten Theorem B; the alignment-fraction
  bias arithmetic; Lemma 3.5; the decline gates; and the Definition-P
  quantifiers with the sharp lower bound.
- Wrote [verify_506_near_periodic_final_audit.py](verify_506_near_periodic_final_audit.py),
  not importing the shipped verifier: exact $f$-table and unbiasedness by
  full enumeration; colouring properness/disjointness/balance; the
  Theorem-F union exponent and read-count fits on a grid (numeric); the
  $L=200$ counterexample and an in-range $L=2000$ analogue; the exact bias
  fractions and the repaired per-letter exponent; $\eta$ and alignment-tail
  bounds on a grid (numeric); the min-shift Hamming triangle inequality
  exhaustively (binary $h\le4$) and the medoid conclusion on random
  multisets; cyclic-period divisibility (binary $h\le8$); the $L=2000$
  family; and the work/constants checks.

## 2. Theorem F: the read-based front end

Throughout, $S$ is near-periodic with $p\mid L$, $2p\le L$, $r\le M/4$,
$M=L/p$, $L\ge2000$, $p\le H_{\max}=\sqrt{L/\ln L}$ (so
$M\ge\sqrt{L\ln L}$), $s=t+\ln L$, $t=\log_2(1/\delta)\ge3$.

### 2.1 The statistic — PASS (crude bounds valid, exact bounds stronger)

For one read $Y$ and lag $h$,
$Z_h(Y)=\sum_x f_x$ with
$f_x=\sum_{a\ne b}M_{ch}(a,Y_x)M_{ch}(b,Y_{x+h})$, $M_{ch}(a,a)=59/56$,
$M_{ch}(a,b)=-1/56$ ($a\ne b$). Conditional on the rotation $R$ the two
coordinates are independent, $\mathbf E[M_{ch}(a,Y_x)\mid R]=\mathbf1[S_{x+R}=a]$,
so $\mathbf E[Z_h\mid R]=D_h$ for every $R$ and $\mathbf E Z_h=D_h$
unconditionally: rotation contributes no bias. This part of the note is
correct.

The note bounds each of the 12 summands in $[\alpha\beta,\alpha^2]$ giving
$f_x\in[-0.226,13.322]$, range $w\le13.55$, second moment $\le178$. That
bound is valid but very loose. Exactly (recomputed): since
$\sum_a M_{ch}(a,u)=1$ for every $u$,
$f_x=1-\sum_a M_{ch}(a,Y_x)M_{ch}(a,Y_{x+h})$ takes only two values,

$$
f_x=\begin{cases}-87/784,&Y_x=Y_{x+h},\\ 813/784,&Y_x\ne Y_{x+h},\end{cases}
$$

so the true range width is $900/784\approx1.15$ and
$\mathbf E[f_x\mid R]=\mathbf1[S_{x+R}\ne S_{x+R+h}]$ exactly (my verifier
checks the $f$-table and the unbiasedness over all clean pairs, and
$\mathbf E Z_h=D_h$ by full enumeration at $L=3$). The note's Bernstein
constants therefore have enormous slack; nothing below depends on the
tight values, and I audit the note's own constants.

### 2.2 Concentration and the argmin — conclusion PASS, tolerance statement FAIL

The conflict graph $x\sim x\pm h$ is $h$ cycles of length $M_h=L/h$.
Greedy colouring is proper; within a colour class the pairs
$\{x,x+h\}$ are disjoint, hence the $f_x$ there are independent bounded
variables (also across the $m$ disjoint reads). Two remarks on the note's
account:

1. *Class sizes.* The note says each class holds at most $mL/2$ terms
   because "greedy 3-colouring balances each $h$-cycle". All $h$ cycles
   have the same length $M_h$. If $M_h$ is odd, sequential greedy uses
   three colours with sizes $\le\lceil M_h/3\rceil$ per cycle; if $M_h$ is
   even it alternates two colours with sizes $M_h/2$ per cycle. Either way
   the per-read class size is $\le L/2$, so the $mL/2$ bound is correct,
   but the justification is the equal-cycle-length observation, not
   "balancing" (my verifier checks properness, disjointness and the bound
   finitely). **PASS with this repair to the justification.**
2. *Bernstein exponent.* Splitting the deviation $mM/4$ over the three
   classes (threshold $mM/12$ per class), variance $\le178$ per term and
   range $\le13.55$ give, per divisor,
   $\Pr[|\hat D_h-D_h|\ge M/4]\le6\exp(-mM^2/(288(89L+0.4M)))$ up to the
   printed rounding (denominator $25632L+115M$ vs the recomputed
   $25632L+108M$; the printed form is the weaker, hence valid, one).
   The ratio $M^2/(89L+0.4M)$ is increasing in $M$
   (derivative numerator $178LM+0.4M^2>0$), so with $M\ge\sqrt{L\ln L}$,
   $m=\lceil C_0s\rceil$, $C_0=7000$, a union over $D'\le2\sqrt L$ divisors
   requires the exponent to exceed $t\ln2+\ln(36\sqrt L)$. On the grid
   $L\in\{2000,\dots,10^6\}$, $t\in\{3,10,100,1000,30000\}$ this closes
   with smallest margin $12.5$ nats (numeric, §7). The concentration
   claim **PASSes** at the stated constants.

The failure is in the tolerance paragraph. The algorithm does not know
$M$, and the note introduces the "uniform tolerance"
$s_0=\sqrt{L\ln L}/4\le M/4$, claiming every estimate is within $s_0$ of
the truth and that this "follows from the $M/4$ bound". The implication is
backwards: $s_0\le M/4$ makes the $s_0$ bound *stronger*, and the proved
Bernstein bound is at deviation $M/4$. What is proved is
$|\hat D_h-D_h|<M/4$ simultaneously (with probability $\ge1-\delta/3$).
That suffices for the conclusion: multiples of $p$ have $D_h\le M/2$ and
estimates $<3M/4$; non-multiples have $D_h\ge3M/2$ and estimates $>5M/4$;
hence $\arg\min_h\hat D_h$ is a multiple of $p$, and $D_{h^*}\le2r$ by
Lemma 2.1. No knowledge of $p,r,M$ is used by the algorithm (the tolerance
is a proof device). **Corrected statement:** replace every occurrence of
"within $s_0$" by "within $M/4$ ($M=L/p$ the generating period's quotient,
in the proof only)"; Theorem F's conclusion is unchanged. The $s_0$
formulation as printed is **FAIL**; with the correction the theorem is
**PASS with stated repairs**. (With the exact $f$-range of §2.1 an $s_0$
bound is in fact provable with room to spare, but the note does not prove
it and its constant $C_0$ is calibrated to the loose bound.)

Read accounting: $n_{\rm sel}=D'm\le2\sqrt L\lceil C_0s\rceil\le314Ls$
for $L\ge2000$ holds including the $\lceil\,\rceil$ (checked on a grid,
§7); the note's displayed equivalence drops the $\lceil\,\rceil$, a
harmless but real gap at the boundary $L=2000$ (margin there is
$\approx2\times10^3$ reads against a $\lceil\,\rceil$ cost of
$2\sqrt L\approx89$). Disjoint blocks per divisor are sufficient (the
union bound needs no cross-$h$ independence).

Work: divisor enumeration $O(\sqrt L)$, colourings $O(D'L)\le O(L^{3/2})$,
estimates $O(n_{\rm sel}L)$, argmin $O(D')$. On the non-decline path
$n\ge CLs$ each term is $O(nL)$ with an absolute constant. On the decline
path the note claims $O(1)$ work, but deciding "$H_{\rm div}$ empty" costs
the $O(\sqrt L)$ enumeration; since $\sqrt L\le nL$ for $n\ge1$ (and
$\le L$ at $n=0$), the worst-case $O(nL)$ claim for every $n\ge1$ survives.
**PASS with this repair.**

Corrected Theorem F: as stated in the note, with "within $M/4$" replacing
"within $s_0$", the $\lceil\,\rceil$-inclusive read bound, and the
decline-path cost $O(\sqrt L)\le O(nL)$.

## 3. Limitation L1 and the status of "$O(nL\log L)$ fastest"

Recomputed exactly: $L=200$, $p=1$, $W=0$, defects
$E=\{0,5,\dots,115\}$, $r=24\le50=M/4$, $S$ primitive. Divisors
$\le H_{\max}(200)\approx6.14$ are $\{1,2,4,5\}$ with
$D_1=D_2=D_4=48$, $D_5=2$ the unique minimum. Folding mod $5$: residue
$0$ has 24 defects in 40 positions, majority flips to the defect letter,
$r_5=16>10=M_5/4$. **PASS** (finite instance).

Scope repair: $L=200$ is below the $L\ge2000$ hypothesis of Theorems F/B,
so as printed L1 refutes a universal $D$-only rule but not, by itself, a
rule restricted to $L\ge2000$. The gap is closable by scaling, which I
supply and verify: $L=2000$, $p=1$, $W=0$, defects $\{0,5,\dots,995\}$
($r=200\le500=M/4$, $S$ primitive). Over divisors
$\{1,2,4,5,8,10,16\}\le H_{\max}(2000)$, $D_5=2$ is again the unique
minimum ($D_{10}=4$ next), while residue $0\bmod5$ has 200 defects and
200 clean positions (majority either way leaves 200 mismatches), so
$r_5=200>100=M_5/4$: the $D$-argmin is inadmissible in range. **PASS with
this repair** (the limitation holds in the theorems' range, with this
instance).

On "fastest": the note's §0 and §2.5 say the known rigorous completion
(all-lag convolution plus per-candidate folding validation) costs
$O(nL\log L)$ (or $O(nL\tau(L))$ direct), that $O(nL)$ for admissible
selection is **open**, and that no general lower bound is claimed; the
ledger phrase "fastest rigorous admissible route $O(nL\log L)$ known" is
in the same best-known sense. As written this is a best-known statement,
not a proved lower bound. **PASS.** One repair of precision: the
$O(nL\log L)$ figure is a *work* bound given exact pair counts; the
statistical correctness of the all-lag route at $n=350Ls$ (uniform
concentration over all lags and per-candidate validation, with its own
union budget) is nowhere proved in the note — the sharp note's exact pair
front end uses a constant of order $14000$ (see the repair audit §2.4).
The sentence should read "known work $O(nL\log L)$ given exact pair
counts; read-based correctness at the stated $n$ unproved for that route".

## 4. Theorem B rewritten given $h^*$

I check each repair required by
[near-periodic-repair-audit-506.md](near-periodic-repair-audit-506.md)
(B1–B5 and the scope correction) as applied in §3 of the audited note.
Fix $h\mid L$, $h\le H_{\max}$, $r_h\le M_h/4$, $s\le16L-3$.

### 4.1 Lemma 3.1 — PASS

Factor 3 for the three competing letters and the range qualifier
$M_h\ge27$ for the $e^{-M_h/8}$ form are now stated
($49/295>1/8$ exactly; $\ln3/(49/295-1/8)\approx26.7\le27$), and the
monotonicity of $he^{-(49/295)M_h}$ along $h=\sqrt{L/\ln L}$ is asserted
with the one-line derivative. In range $M_h\ge\sqrt{L\ln L}\ge123$, and
$3he^{-(49/295)M_h}\le10^{-5}$ on the grid (numeric, §7).

### 4.2 Lemma 3.2 — PASS (imported)

Unchanged from the bd5/bd6 audits: worst case $d_V(s)=2$ gives exponent
$1681/4420>0$ exactly. The note correctly flags the dependence on the
normalisation (§4.5 below).

### 4.3 Lemma 3.3 medoid — PASS

The common-$m$ comparison is replaced by the metric proof: with
$d(X,Y)=h-\mathrm{mm}(X,Y)$ a metric on rotation classes, an exact
template's total distance is $\sum_{\rm bad}d_i$ while a bad $B_j$ has
total $\ge\sum_i d_i+(2q-1)Kd_j$, so every maximiser is exact when the
exact fraction $q>1/2$. Re-derived; the triangle inequality is checked
exhaustively on binary triples ($h\le4$) and the medoid conclusion on 300
random multisets (§7). Chernoff at $\eta\le10^{-5}$ gives
$D(\tfrac12\|\eta)\ge5.06$ nats/seed; with $K=\lceil s\rceil$ ($c_1=1$),
$5.06s\ge t\ln2+\ln6$ for $t\ge3$, $L\ge2000$, so $c_1=1$ suffices as
claimed. Seed and consensus blocks are disjoint in §3.1/§4.1. **PASS.**

### 4.4 Alignment-fraction event — FAIL as written; repaired here

This is the one genuinely broken proof step. The note allows
$K_*=7hs$ misaligned reads and claims the bias $K_*M_h$ is "below half the
one-defect signal $(7/15)N$ because $K_*M_h/N=7hsM_h/(16Ls)\le7/16<
(7/15)\times(1/2)$ up to the explicit halves below". The last inequality
is false: $7/16=0.4375$ and $(7/15)/2=7/30\approx0.2333$. With $K_*=7hs$
the bias consumes $7/16$ of $N$ against a per-letter deviation threshold
of $(7/15)N$, leaving only $(7/15-7/16)N=(7/240)N$ for the Bernstein
deviation — a factor $16$ smaller than the $(7/15)N$ used in Lemma 3.4(b),
shrinking the exponent by $1/256$ (from $\approx1.616hs$ to
$\approx0.0063hs$), which does not exceed $t\ln2+\ln(36h)$ for large $t$
at small $h$. (The majority part (a) is unaffected: its bias $2K_*M_h$ is
smaller than its signal $0.45NM_h$ by a factor $\ge14/(0.45\cdot16M_h)$.)
The tail bound itself, $(eN\rho/K_*)^{K_*}\le(10^{-16})^{K_*}\le\delta/6$
with $\rho\le h\exp(-(1681/4420)M_h)$, is correct (the base
$L\exp(-0.38M_h)\le10^{-17}$ in range is verified on a grid in §7).

*Repair (closes with the note's constants).* Take $K_*=\lceil hs\rceil$
(any coefficient $\le2$ works; $1$ is cleanest). The tail bound is
unchanged in form: $eN\rho/K_*\le e\cdot16L\exp(-0.38M_h)\cdot(1+o(1))
\le10^{-15}$ in range, so $(eN\rho/K_*)^{hs}\le\delta/6$ since
$hs\cdot15\ln10\ge35s>t\ln2+\ln6$. The bias is now
$K_*M_h/N=1/16<(7/15)/2$, leaving deviation threshold
$aN$ with $a=7/15-1/16=97/240$ for Lemma 3.4(b). Its Bernstein exponent
$a^2N/(2(M_h+a/3))$ with $N/M_h=16hs$ is $\ge1.15\,hs$ (coefficient
$a^2\cdot16/(2(1+a/(3M_h)))$, $M_h\ge2$), exceeding $t\ln2+\ln(36h)$ on
the grid including extreme $t$ (numeric, §7). With this correction the
four-budget split (reference, alignment, majority, per-letter, each
$\delta/6$) is consistent and Theorem B's statement survives unchanged.

### 4.5 Normalisation — PASS with stated repair

The re-folding step is now explicit in the algorithm, and Lemma 3.2's
$d_V(s)\ge2$ clause is correctly tied to it. One precision: "minimal
period" of the reference must mean the minimal *cyclic* shift fixing
$T_1$ in $\mathbf Z_h$; then $q\mid h$ (the stabiliser is a subgroup of
$\mathbf Z_h$; verified exhaustively, binary $h\le8$, §7) and
$r_q\le r_h\le M_h/4\le M_q/4$ as claimed. (For linear periods $q\mid h$
can fail; the cyclic reading is the one the argument uses.) The
per-letter exponent at the normalised period is smaller ($16qs$) but
still closes, as the note says. **PASS with this repair.**

### 4.6 Lemma 3.4 and Theorem B — PASS with stated repairs

Part (a) (majority) and part (b) (per-letter, thresholded, per-letter
letters separated — the bd5 objections genuinely fixed) are correct given
§4.4's repair. The conditioning order (b) on the majority event is now
explicit. The union constant $18h^2$ (vs the repair note's understated
constant) is absorbed by the margin; formally, $6h\,e^{-E}\le2^{-t}/6$
needs $E\ge t\ln2+\ln(36h)$, which the exponent $\ge1.15hs$ (repaired) or
$1.616hs$ (unbiased ideal) exceeds — the printed "$\ln(18h^2)$" criterion
alone gives only $\delta/3$, so the $\delta/6$ budget uses the margin,
not the displayed inequality. Work: $K^2\le N_{\rm fold}$ is exactly
$s\le16L-3$ ($(s+1)^2\le16Ls$ iff $s+2+1/s\le16L$), $h\log h\le L$ in
range, convolution subroutine imported and now labelled as such. The
scope correction is applied: at $h=p$ the output is $W$; at $h=h^*$ it is
the $h^*$-representation $(V,r_{c,a})$.

Corrected Theorem B: as stated, with $K_*=\lceil hs\rceil$ in the
alignment-fraction event, "cyclic minimal period" in the normalisation,
and the per-letter budget read off the margin. Probability
$\ge1-2\delta/3$ given $h$, four $\delta/6$ budgets. **PASS with stated
repairs** (the event as printed is FAIL; the theorem is not).

## 5. The branch $\mathrm{out}_q$, Theorem C, and Definition P

### 5.1 Specification and decline gates — PASS with stated repairs

$\mathrm{out}_q$ (§4.1 of the note) is now fully specified on all inputs:
decline if $L<2000$ or $n<\lceil CLs\rceil$; take Theorem F's block, then
disjoint seed and consensus blocks for Theorem B at $h^*$; decline unless
$h^*$ is defined, $V$ has minimal period exactly $h^*$, every bin top
frequency $\ge3/4$, every class defect cap $\le M_{h^*}/4$, and the rounded
total is $1$. Two repairs:

1. The minimal-period gate must be read at the *post-normalisation*
   period. If the read-selected $h^*$ is a proper multiple of the folded
   word's minimal period (e.g. $h^*=16$ vs $8$ in the $L=2000$ family,
   where $D_8=D_{16}=2$ tie), normalisation reduces $h^*$ and folding
   succeeds with total $1$; reading the gate at the pre-normalisation
   $h^*$ would decline on the home class. The note's §4.3 wording
   ("$V$ has minimal period $h^*$ by normalisation") shows the intended
   reading; §4.1 should say so.
2. The top-frequency gate needs an explicit budget on the home class.
   At $r_c\le1$, $M_h\ge123$, the expected top frequency is
   $19/20-(14/15)r_c/M_h\ge0.942$ (exact fraction $>3/4$), so a Hoeffding
   bound per bin (gap $\ge0.19$ over $N=16Ls$ reads) puts the gate inside
   the majority $\delta/6$ budget with wide margin, uniformly in the
   range $s\le16L$. The note asserts the concentration without budgeting
   it. (Outside the home class the gate only makes $\mathrm{out}_q$
   decline more often, which is the safe direction for soundness.)

Lemma 3.5 (total 1 determines $[S]$) is correct as in the earlier audits.
**Theorem C: PASS** as a statement about the representation.
The §4.2 defect-anchoring withdrawal in the audited note (heuristic only,
$O(r^3)$ correction) matches the bd6 audit's verdict. **PASS.**

### 5.2 The home class $H_q$ and the completeness link — PASS with stated repair

As defined ("whose selected representation has total defect count 1"),
$H_q$ is ambiguous: selected by the exact-word minimal-$r_h$ rule
(Lemma 2.4 of the repair note) or by the read-based $D$-argmin
(Theorem F)? The two differ, and the note's completeness argument uses
the inequality $1\le r_{h^*}\le r\le1$ (valid for minimal-$r_h$
selection) where $h^*$ is now the $D$-argmin. Repaired definition and
argument, which close the gap:

> **$H_q$ (corrected).** $S$ admits a representation $S_x=V_{x\bmod q}$
> off exactly one position, with $V$ of minimal (cyclic) period $q$,
> $q\mid L$, $2q\le L$, $q\le H_{\max}$, $L\ge2000$.
> (Equivalently: the minimal total-1 period $q$ exists. Every generating
> $r\le1$ truth is in $H_q$: primitivity forces $r_{h^*}=1$ at every
> multiple, since each bin then contains at most one defect in
> $M_h\ge123$ positions.)

Given $S\in H_q$ with minimal total-1 period $q$ and $r_q=1$, Lemma 2.1
applied at $(q,1)$ gives $D_g\le2$ for $q\mid g$ and $D_g\ge3M_q/2$ off
$q\mathbf Z_L$. Theorem F's $M_q/4$ tolerance (§2.2, repaired) therefore
forces the read-selected $h^*$ to be a multiple of $q$; folding at any
multiple of $q$ has total exactly $1$ (the single defect sits in one bin
of size $M_{h^*}\ge\sqrt{L\ln L}>4$, majority is the background), is
admissible ($1\le M_{h^*}/4$), and normalises back to $q$. On the joint
good event (selection $\delta/3$ + folding $2\delta/3$) all decline gates
pass (§5.1 repairs) and $\mathrm{out}_q$ returns $[S]$. In particular the
$L=2000$ family ($q=8$, $r_8=1$) is covered end-to-end, including the
$D_8=D_{16}$ tie. **PASS with this repair**; as printed, the link from
the $D$-argmin to total 1 is asserted, not proved.

### 5.3 (P-complete) with $c_q=3.5\times10^{10}$ — FAIL as stated (range), PASS restricted

Definition P ([composition3-promise-506.md](composition3-promise-506.md)
§3.2) requires (P-complete) for *every* integer $u\ge3$. The note proves
it only for $s=u+\ln L\le16L-3$ (Theorem B's range, where $K^2\le
N_{\rm fold}$); §4.3 of the note concedes this ("within the stated $L,u$
range", "extreme range excepted"). As a Definition-P clause the claim is
therefore **FAIL as stated**; as the restricted-range statement it is
**PASS with the §5.2 repairs**, and the competitive constant is correct:
$N_q=CL(u+\ln L)\le c_qN^*(B,L,2^{-u})$ with $C=350$ follows from
$N^*(B,L,\cdot)\ge N^*(L,L,\cdot)\ge10^{-8}L(u+\ln L)$ (monotonicity in
$B$ plus the sharp lower bound, kernel-checked in
[noisy5-full-length-lower-506.md](noisy5-full-length-lower-506.md) /
[noisy5-statistical-fano-506.md](noisy5-statistical-fano-506.md)), giving
$c_q=350/10^{-8}=3.5\times10^{10}$ exactly. The note should state
(P-complete) only in the restricted form; it already does in §4.3 but
not in §0's Theorem C bullet, which should carry the range.

Certification interface remark: Definition P/V require a fixed $O(nL)$
verifier $\mathrm{VERIFY}_u$ accepting a certificate $C$. The note's
$\mathrm{out}_q$ carries internal checks but specifies no
$\mathrm{VERIFY}_u$; since the note claims no promise-certified branch,
this is an interface gap for any future composition use, not a false
claim. Recorded here so the next packet does not assume it.

### 5.4 (P-sound) — PASS (honestly open)

The note states (P-sound) over all $C_{506}$ is **not proved**, gives no
$C_0$, exhibits no counterexample, and records that the obvious $h=1$
candidate fails (per-letter excess estimates true folded counts, totals
$>1$ decline — the same test as in the bd6 audit §6.2). This matches the
composition theorem's full-home-class condition and Remark 3.3'' in
[composition3-promise-506.md](composition3-promise-506.md): with
(P-sound) open the branch composes nowhere today, and the note says so.
**PASS** (the honesty claim is correct; soundness itself remains open,
neither proved nor refuted).

## 6. End-to-end $O(nL)$: exact class and remainder

With §§2–5 repairs, end-to-end worst-case $O(nL)$ from reads (including
preprocessing colourings, divisor enumeration, and output writing) holds
exactly on

$$
H_q^{\rm range}=\{S\in H_q\ (\S5.2): L\ge2000,\ p\mid L,\ 2p\le L,\
r\le M/4,\ p\le\sqrt{L/\ln L},\ s\le16L-3\},
$$

at $n=\lceil350Ls\rceil$ (selection $\le314Ls$ + seeds + consensus fit
inside, §2; folding $O(nL)$ given $h^*$ in range), returning $[S]$ with
probability $\ge1-\delta$ ($\delta/3+2\delta/3$). Decline paths cost
$O(\sqrt L)$ (enumeration) $\le O(nL)$ for $n\ge1$ (§2.2 repair). The
note's §4.3 "$s\le16L$" should be harmonised to $16L-3$ (at
$s\in(16L-3,16L]$ the exact $K^2\le N_{\rm fold}$ fails by the
$\lceil\,\rceil$ term, absorbed by $O(\cdot)$ but not by the stated
range). Confidence decoding of $t=\log_2(1/\delta)$ is assumed at the
usual $O(\min(t,n))$ cost, as in the accepted notes; the note does not
address it and should say so.

Remainder list (§5 of the note): **PASS with stated additions.** Items
1–6 (quotient $\ge2$; admissible selection for general $r$; $p>H_{\max}$;
$p\nmid L$, $r>M/4$, $L<2000$, extreme $s$; convolution conjecture one-way;
(P-sound) open) are correctly labelled. Additions from this audit:
(7) the $\mathrm{VERIFY}_u$ interface for $\mathrm{out}_q$ (§5.3);
(8) the $H_q$ definitional repair (§5.2) as a precondition for quoting
Theorem C; (9) the statistical correctness of the $O(nL\log L)$
admissible-selection route at $C=350$ (§3). The $L=200$/$L=2000$
$D$-only counterexamples show the front end can leave the folding row for
general $r$; the total-1 gate keeps Theorem C inside it (§5.2).

## 7. Finite verifier

`python3 docs/research/verify_506_near_periodic_final_audit.py` (standard
library only). Recorded output 2026-12-11:

```
[ok] single-lag statistic: exact f values -87/784 (equal) and 813/784 (unequal); note's crude range/second-moment bounds valid; E[f]=1[clean letters differ] exactly
[ok] E[Z_h]=D_h exactly (full enumeration, L=3 DNA, all rotations)
[ok] greedy colouring of h-cycles is proper, each class <=L/2+h per read (even cycles 2-colour to L/2), same-colour lag pairs disjoint (finite)
[ok] Theorem F union exponent closes with C0=7000 on grid (numeric; smallest margin 12.54 nats at L=2000, t=3)
[ok] selection reads D'*ceil(C0 s) <= 314 L s and all blocks fit in ceil(350 L s), ceil included (numeric grid)
[ok] D-only counterexample recomputed: L=200 (note) D_5=2 unique min, r_5=16>10; scaled L=2000 analogue (audit) D_5=2 unique min, r_5=200>100
[ok] alignment bias arithmetic exact: note's 7/16 is NOT < (7/15)/2 (remaining threshold 7/240 N, exponent shrink 1/256); repaired K_*=hs gives bias 1/16 N < half-threshold
[ok] repaired per-letter exponent (K_*=hs, a=97/240) closes on grid incl. extreme t (numeric)
[ok] eta<=1e-5 and L*exp(-0.38*Mmin)<=1e-17 on grid, decreasing (numeric)
[ok] min-shift Hamming triangle inequality exhaustive (binary h<=4); medoid exact whenever exact fraction >1/2 (300 random multisets)
[ok] cyclic minimal period divides h (binary h<=8 exhaustive)
[ok] L=2000 family recomputed: r_2=r_4=249, r_8=1, D_2=498, D_8=2, 8<=Hmax
[ok] c_q=3.5e10 exact; Hmax<=L/6, h log h<=L, K^2<=Nfold in range (numeric); top-freq mean >3/4 at r_c=1, Mh>=123 (exact)
OK: all near-periodic final audit checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the arguments above. The shipped audited
verifier was also run read-only and passes; where its checks test a
weaker statement than the note claims (the tolerance, the bias
inequality), this audit says so in §§2.2 and 4.4 — its grid checks do not
test either inequality.

## 8. Limitations of this audit

- I did not re-prove the imported sharp-note bounds, Lemma 3.2, or the
  exact-convolution subroutine; I checked the uses and constants.
- The alignment repair ($K_*=\lceil hs\rceil$), the $H_q$ existential
  definition with its completeness argument, and the top-frequency budget
  are given here with constants checked on grids (numeric where labelled);
  a full rewrite of the audited note incorporating them is future work,
  as in the bd6 audit.
- (P-sound) is judged honestly open, not false: no violating
  $(S,B,n,u)$ for a completed $\mathrm{out}_q$ is exhibited here or in
  the note.
- No statement is made about $B>L$ decoding, a length selector, Lean, or
  milestone completion.

## 9. Ledger

- **Question.** Is the near-periodic final note correct in (1) Theorem F
  (single-lag inverse-channel selection in $O(nL)$ at $C_0=7000$, $C=350$,
  including concentration and the multiple-of-$p$ claim); (2) the
  $D$-only limitation and the status of "$O(nL\log L)$ fastest"; (3)
  Theorem B rewritten with every repair-audit fix, Theorem C and the
  $L=2000$ family; (4) the branch $\mathrm{out}_q$, (P-complete) with
  $c_q=3.5\times10^{10}$, and (P-sound); (5) the end-to-end $O(nL)$ claim
  on exactly the stated class?
- **Result.** (1) Conclusion PASS with stated repairs; the $s_0$ tolerance
  sentence FAIL as stated (reversed implication; proved tolerance is
  $M/4$, which suffices). (2) Counterexample PASS (recomputed; in-range
  $L=2000$ analogue supplied); "fastest" PASS as best-known wording, with
  the statistical-correctness repair. (3) Theorem B given $h^*$ PASS with
  stated repairs — the alignment-fraction bias inequality as printed is
  FAIL ($7/16\not<(7/15)/2$), repaired by $K_*=\lceil hs\rceil$ with all
  constants closing; medoid, $c_1=1$, disjoint seeds, normalisation,
  scope correction all PASS. Theorem C PASS with the existential $H_q$
  repair. (4) $\mathrm{out}_q$ PASS with stated repairs; (P-complete)
  FAIL as a Definition-P statement (range $s\le16L-3$), PASS restricted
  with $c_q=3.5\times10^{10}$ correct; (P-sound) correctly left open.
  (5) End-to-end $O(nL)$ PASS with stated repairs on exactly
  $H_q^{\rm range}$ (§6); remainder PASS with additions.
- **Epistemic class.** Analytical independent audit (re-derivation) with
  exact bounded computations; no Lean, no milestone claim.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$ for the audited claims; Definition P/V
  as in [composition3-promise-506.md](composition3-promise-506.md);
  imported sharp lower bound and exact-convolution subroutine as labelled.
- **Evidence.** Re-derived proofs in §§2–6; independent verifier output in
  §7; shipped verifier run read-only (passes).
- **Failed approaches.** In the audited note: the $s_0$ tolerance
  implication; the $7hs$ alignment allowance arithmetic; $H_q$ defined by
  an ambiguous "selected representation". In this audit: my first
  colouring bound ($L/3+h$) was wrong for even cycles (2-colouring gives
  $L/2$); corrected to the note's $mL/2$, which holds because all cycles
  have equal length — recorded here.
- **Recommended next packet.** (i) Rewrite the audited note with the
  repairs here ($M/4$ tolerance, $K_*=\lceil hs\rceil$, existential $H_q$
  + minimal-period completeness link, post-normalisation gate reading,
  top-frequency budget, $s\le16L-3$ harmonisation); (ii) quotient step
  for selected total $\ge2$ in $O(nL)$ or a word-RAM lower bound;
  (iii) admissible-multiple selection in $O(nL)$ for general $r$, or a
  proof the $L=2000$ $D$-only obstruction scales to a work lower bound;
  (iv) (P-sound) for a completed $\mathrm{out}_q$ with $\mathrm{VERIFY}_u$
  and explicit $C_0$, or a soundness counterexample; (v) the extreme
  range $s>16L-3$ for (P-complete).
- **Branch and commit.** `research/506-s49-bd7audit-20261211`; this note
  and `verify_506_near_periodic_final_audit.py` at the commit shown by
  `git log -1` on the branch.
