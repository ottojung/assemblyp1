# Independent audit of the near-periodic literal-selection note (#506 milestone 2, $\varepsilon=1/20$, $L\ge2000$ near-periodic branch)

Status: **independent audit, PASS with repairs; no FAIL of a claimed result.**
Audited: `docs/research/near-periodic-literal-506.md` and
`docs/research/verify_506_near_periodic_literal.py` on
`research/506-s49-npnext-20261212` at `534ffc2e` (verifier `e9dde9c5`), based
on `origin/optimal-noisy` at `6bbc3546`. Audit branch
`research/506-s49-npxaudit-20261212`, based on newest `origin/optimal-noisy`
at `e3a58c03`; the 13 intervening commits since `6bbc3546` touch only the
`full-read-bl-guard` files, so every imported near-periodic statement below
is unchanged on this base (checked by file list). The auditor did not write
the audited note and did not edit it. Exactly $\varepsilon=1/20$; no Lean,
no manuscript change, no milestone claim.

Companion exact verifier:
[`verify_506_near_periodic_literal_audit.py`](verify_506_near_periodic_literal_audit.py)
(standard library only; integers and `Fraction`; no floats, no Monte Carlo;
imports nothing from the audited verifier; ~0.7 s).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly $\varepsilon=1/20$ symmetric substitution; primitive
circular singleton own-length $L$-spectrum fibre truths of unknown length
$h\ge L\ge2$, branching allowed; $n$ iid uniform-start oriented reads of
common length $L$; estimator gets neither $h$ nor $B$; target
$N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$ and $0<\delta\le1/8$;
worst-case word-RAM $O(nL)$ for $n\ge1$ including preprocessing and output).

Objects read at their audited statements: the audited note and verifier
above; [near-periodic-noisy-506.md](near-periodic-noisy-506.md) with
[near-periodic-noisy-audit-506.md](near-periodic-noisy-audit-506.md)
(Premise P1, Theorem T, PEN/BN imports, Lemma CONC);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md) §8
with its audit (tilt cell);
[near-periodic-remainder-506.md](near-periodic-remainder-506.md)
(Theorem D$'''$, R2-amb-narrow$''$/R2-tie-amb-narrow$''$);
[near-periodic-final-506.md](near-periodic-final-506.md) with its audit
(`out_q` §4.1, Theorems F/B/C, Lemmas 3.1/3.3/3.4/3.5, $H_{\rm div}$, $H_q$
existential repair, $K_*=\lceil hs\rceil$ repair);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) with
its audit (tag-6 structural certificate §1, amplification Theorem 2.1 with
$u_0=\min(u,15L-2)$ and $m$ repairs);
[composition3-promise-506.md](composition3-promise-506.md) (Definitions
P/V, $X10'$, Theorem 3.1$''$);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(shared `VERIFY_u`, tag 6 NP, §4.2 schedule);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with its
audit (Theorem 2 $N^*$ bounds, Lemma 4.1 doubled family);
[x9-word-soundness-506.md](x9-word-soundness-506.md) ($U_{\rm aud}'''$,
$C=2^{4149}$, $k=5$ schedule) with its audit.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Literal selection: P1 false literally; Theorem T($1/48$) from (TILT)+(CONC); §2.4 family in gates and declining; (LIT) precise; nothing open called proved | **PASS with repairs** R1–R3 (§1): tilt naming (fixed-centre vs mixture), §2.4 condition-(i) both bins + range $m\le200$, (LIT)(b) margins. OPEN verdict correct |
| 2 | Tag 6 refuted for every finite $C_0$ at $h=L+1$ and $h=2L$; both witnesses in $\mathcal C_{506}$; wrong emission prob $\to1$ | **PASS with repairs** R4–R5 (§2): witness-A counting needs the $A$-count too; $n$ choice needs the header term. $h=2L$ membership independently structurally rechecked here |
| 3 | (P-complete) on $H_q$ without exact reproduction, modulo Theorems F/B; $N_q=2448L(u+\ln L)$, $c_q=2.448\times10^{11}$, $O(nL)$ | **PASS with repair** R6 (§3): alignment-tail monotonicity wording at $64Ls$. Constants and imports exact; "modulo imported" label honest |
| 4 | $U_{\rm aud}'''$ and $C=2^{4149}$ unchanged; tag 6 unscheduled; $X10'$ open | **PASS** (§4) |
| 5 | Shipped verifier; independent verifier; merge safety | **PASS** (§4.2): shipped verifier passes; merge-tree clean into `e3a58c03`; 0 merge commits in audited range |

## 1. Item 1: literal selection — OPEN (PASS with repairs R1–R3)

### 1.1 P1 is false literally; the tilt number is a fixed-centre tilt (R1)

Premise P1 (noisy note §1, audited) is the conditional law
$\mathbf E[g\mid\kappa]=M/60+(14/15)n_{c,a}(\kappa)$ with conditional
independence. The imported marginal-fix §8 cell ($L=2000$, $h^*=2$, $T=AC$,
$\Delta^*=0$) proves, for every tie-break,
$|\mathbf E g_{\rm sel}-\mu_\kappa|\ge439/1350$ in $g$ units about **each
fixed class** $\mu_0,\mu_1$: class term $\ge(67/720)(280/3)=469/54$ against
noise bound $43/15+172/75+3/2+3/2+1/5=209/25$, and
$469/54-209/25=439/1350$ (recomputed, verifier [B]). In $z$ units
$439/1350\cdot15/14=439/1260>1/48$, so no $1/48$-slack **conditional-law**
version of P1 holds for literal argmax selection in general. On this the
audited note is correct.

**Repair R1 (terminology, load-bearing for reading §2.2).** The audited
note §2.1 defines the tilt $\tau_{c,a}=\zeta_{c,a}-\bar n_{c,a}$ against the
**mixture** centre $\bar n=\sum p_\kappa n(\kappa)$, and (TILT) bounds that
mixture tilt. The imported $439/1350$ is a tilt against each **fixed-class**
centre $\mu_\kappa$. The mixture tilt in $g$ units is exactly the noise sum
$N_0+N_1$, for which the imported proof gives only the upper bound
$|N_0+N_1|\le209/25$ — no lower bound. So the §8 cell refutes conditional P1
(and any proof route through it), but does **not** by itself exhibit mixture
tilt $>1/48$, and §2.2's "$\tau_z\ge439/1260$" should be read as fixed-centre
tilt, not the §2.1 $\tau$. This does not affect the OPEN verdict: the cell
is outside the residual gates in any case (next paragraph), and (TILT)
under the gates is exactly what (LIT) leaves open.

**Outside the residual gates (verified).** Bin 0 is tied $[500,500,0,0]$, so
(P-M1) fails (not R2-amb-narrow$''$); and $f^*=1/2$ on bin 0 gives
$M(3/4-f^*-1/60)=700/3>(3/2)\sqrt{M\ln8/2}$ (using $\ln8\le3$,
$\sqrt{1500}<39$), so decline condition (i) of Theorem D$'''$ fires (not
R2-tie-amb-narrow$''$ either, which also requires $\neg$(i)). The branch
declines there by the top gate (imported §8.4). The audited note states
both facts correctly.

### 1.2 Theorem T($1/48$) follows from (TILT)+(CONC) — adaptation checked

I re-derived each step against the noisy note's Theorem T proof (audited
PASS under P1), with $B=\bar n$ shifted by $\tau=1/48$ and deviations
centred at $\zeta$:

*Step 1* ($\hat W=\bar V$): top gate $z_{c,\hat W_c}\ge11M/14$; on
E1$_\zeta$, $\zeta_{c,\hat W_c}\ge81M/112$, centre top $\ge81M/112-\tau$,
other centre entries $\le31M/112+\tau$ (bin sums to $M$), their
$\zeta\le31M/112+2\tau$, $z\le31M/112+2\tau+M/16<11M/14$ since
$50M/112>2\tau$ at $M\ge118$ (verifier [D]). Centre top is the unique
$\bar V$ entry. Correct.

*Step 2* ($\bar D$ bound): on output, non-$E^*$ off entries have
$z\le1/2$, hence $\zeta\le2/3$ by the $4/3$ split under E2$_\zeta$
($\zeta\ge4/3$ would force $7\zeta/8\le1/2$, i.e. $\zeta\le4/7$,
contradiction); $E^*$ has $\zeta\le12/7$ by the same split. Thus
$\bar n\le2/3+\tau=11/16$ off $E^*$, $\bar n_{E^*}\le12/7+\tau=25/14$, and
$\bar D\le12/7+\tau+(3h^*-1)(2/3+\tau)=2h^*+22/21+3h^*\tau$ (identity
recomputed). Correct. Note $D\le\bar D$ (imported Lemma MC) is used
silently in Step 3 — it is in the audited imports, fine.

*Step 3* (Case B, imported BN bound $(M-D)/h^*$): with $D\le D_{\rm bar}$ and
$M\ge7h^*$, $(M-D_{\rm bar})/h^*\ge7-2-1/16-22/(21h^*)\ge3.89$;
$\zeta\ge\bar n-\tau>12/7$, $z\ge7\zeta/8>3/2$ on E2$_\zeta$, contradicting
$\hat R=1$ at an off-$\hat W$ entry. Correct (the entry rounds to $\ge3$
since $\zeta\ge3.87$ in fact).

*Step 4* (Case A, imported PEN $\bar D\ge D+(1-p_0)(M-2D)$): (i) $p_0\le1/2$
gives $\bar D\ge M/2>D_{\rm bar}$; (ii) single pair $D\ge3$: pair entry
$\bar n\ge3p_0>3/2>11/16$ is $E^*$, $p_0\le25/42$, $\bar D\ge(17M+24)/42$,
difference $\ge37h^*/48-10/21>0$; (iii) $\ge2$ pairs: $p_0\le11/16$,
$\bar D\ge(5M)/16+3/4$ (exact difference $h^*/8-25/84$, stronger than the
note's $h^*/8-13/28$; both $>0$ for $h^*\ge4$, and $M\ge118$ covers
$h^*\le3$); (iv) single pair $D=2$: $p_0\le25/28$, cycle-cuts spill
(imported noisy §3(iv)) gives $1-p_0\le(h^*-1)(11/16)/(M-2)<3/28$
($308h^*-308<336h^*-96$ for $h^*\ge17$; $4620<5568$ for $h^*\le16$);
(v) $D=1$: $1-p_0\le(33h^*/16+1/21)/(M-2)<5/16$, so the true entry
$\bar n\ge p_0>11/16$ is $E^*$ and Lemma 3.5 (imported) gives $[S]$.
$h^*=1$ is vacuous/consistent throughout ($p_0=1$; $D\ge2$ already violates
the Step-2 trichotomy). All eight inequalities recomputed on the grid
$h^*=1..5000$ at $M_0=\max(7h^*,118)$ (verifier [D], bad=[]); each is
monotone in $M$, so the $M_0$ grid plus the displayed linear reductions for
$h^*\ge17$ cover all $h^*$. The adaptation is faithful.

The audited note is honest that (CONC) is a strong premise (Lemma VAR used
P1's conditional independence; range-only Hoeffding cannot give $1/6$
accuracy) and that neither (TILT) nor (CONC) is proved under the residual
gates. Theorem T($1/48$) is therefore correctly labelled conditional.

### 1.3 The §2.4 family: in the gates at $L=2000$, declines — with repair R2

Family ($M=10m$, $L=2M$, $h^*=2$, $T=AC$), $a=(0.8,0.2,0,0)M$,
$b=(0.7,0.1,0.2,0)M$. Recomputed at $L=2000$ (verifier [C]):
$S$ primitive; $M_T(0)=M_T(1)=900$, $\Delta^*=0$ ($\neg$(P-$\Delta^*$),
$\neg$QM since $E=0$); (P-M1) at both classes (margins $600,500$ — the
$M_T$ tie is harmless since both folds have unique $A$ majorities); exact
$D=500$; fold not class-invariant. Realisability of $(2,AC)$: clean-tuple
$D_h$ disagreements $\{1{:}599,2{:}5,4{:}10,5{:}599,8{:}20,10{:}25,16{:}40\}$
have strict minimum at $h=2$, and clean $Z_h$ is affine increasing in $D_h$
(per-position step $(\alpha-\beta)^2=225/196>0$, recomputed from the
definition), so the imported §8.1 clean-tuple argument applies.

**Repair R2 (condition (i) is per-bin; the family range must be restricted).**
The note asserts "$f^*=0.8$ in both bins, and $3/4-0.8-1/60<0$, so
$\neg$(i)", and the shipped verifier [C] checks only
$f^*=\max(a_0,b_0)/M=4/5$. In fact bin 1 has $f^*=0.7$, first term
$M(3/4-7/10-1/60)=M/30>0$. Condition (i) requires $g_c>0$ for **some** bin,
$g_c=M(3/4-f^*_c-1/60)-\tfrac32\sqrt{M\ln(4h^*)/2}$. With the certified
bracket $\ln8\ge2$ (verifier [A]: $e\le1631/600$, $e^2\le8$), bin 1 gives
$g_1\le0$ iff $M/30\le\tfrac32\sqrt M$, i.e. $M\le2025$. So $\neg$(i) holds
at $L=2000$ ($M=1000$) and for $m\le200$, but **fails for $m\ge211$**
(true threshold $M>45^2(\ln8)/2\approx2102$): the claim that *every* member
($m\ge100$ arbitrary) lies in R2-amb-narrow$''$ is false as stated. Repair:
restrict the family to $100\le m\le200$ (or $M\le2025$); nonemptiness of the
residual gates and the decline conclusion at $L=2000$ are unaffected.
Condition (v) is fine for all $M$ (indeed
$\max_\kappa\mu_\kappa=229M/300>3M/4$ already, verifier [C] — stronger than
the note's $\sqrt{\cdot}$ argument).

*Population decline (verified).* For any selection distribution $p$,
$\bar n_{0,C}\ge0.1M$ and
$|\zeta_{0,C}-\bar n_{0,C}|\le(15/14)\sqrt{M/4}(\sqrt{p_0}+\sqrt{p_1})
\le15\sqrt L/28$ by Cauchy–Schwarz per fixed class ($\mathrm{Var}\le M/4$
for a fixed class needs no P1). At $m=100$:
$0.1M-15\sqrt L/28=100-675/28>3/2$; grid-checked increasing margin for
$m=100..200$ (verifier [C]). Hence $(0,C)$ is off-max with
$\hat r_{0,C}\ge2$ with probability $\to1$ along the family (Hoeffding,
exponent $\propto N$): rounded total $\ne1$ (also $\hat V(\zeta)=(A,A)$ has
period $1\ne2$). The family declines; it does not refute soundness. The
note says exactly this.

### 1.4 §2.5 lemma and (LIT) — PASS with repair R3

The §2.5 lemma ($T$ a rotation of the exact fold majority $W$ at $u^*$,
$D\le M/4\Rightarrow\Delta^*\ge2M-2D\ge3M/2$) is correct: $M_T(u^*)\ge L-D$,
$M_T(u^*+s)\le L-Md_W(s)+D$, and $d_W(s)\ge2$ for $s\ne0$ by the cycle-parity
argument (a nonconstant $+s$-cycle has $\ge2$ changes; all-constant cycles
would make $W$ $s$-invariant, contradicting minimal period $h^*$). The
consequences ($D=o(M)$ forces QM for large $L$ since $M(h^*-1)\le L$ and
$E\approx392M^2/(225L)\ge1.74\ln L$; borderline window
$h^*\approx H_{\max}$, $D\approx M/4$ with $E\approx0.98\ln L$ where QM
fails; crude tilt sum $O(h^*\sqrt L)\gg M/4$ too weak) are all correctly
computed.

**Repair R3 ((LIT)(b) margins).** (LIT) is stated as the exact missing
step and Q1 is labelled OPEN with "nothing open is called proved" — that
discipline is correct and I found no contrary instance. One precision
repair: in (LIT)(b) only the third disjunct carries an explicit $\eta>0$
distance from rounding thresholds; the first two disjuncts (top frequency
$<3/4$; $\hat V(\zeta)$ non-primitive) also need uniform $\eta$ margins
(e.g. top $<3/4-\eta$, argmax gaps $\ge\eta$) for "Hoeffding gives decline
with probability $\to1$" to follow, and the limiting regime should be
named ($N\to\infty$; this yields asymptotic decline, whereas slice
(P-sound) at fixed $u$ needs the exponential rate, which (LIT)(a) via
Theorem T($1/48$) does supply). With $\eta$-uniform (b), (LIT) is precise.

## 2. Item 2: tag 6 refuted for every finite $C_0$ — PASS with repairs R4–R5

### 2.1 Witness A ($h=L+1$): membership needs both counts (R4)

$S=A^LC$ is primitive (single $C$). The note's counting argument as written
uses only the $C$-count sum $L\cdot1$: a rival $T$ of length $h=L+1$ with
the same window multiset has $c_T=1$, but that alone allows $G/T$ letters.
**Repair R4:** add the $A$-count: $\sum_w|A(w)|=L\cdot L$ (each of the $L$
$A$-positions lies in exactly $L$ windows), so $a_T=L$; with $c_T=1$ and
$|T|=L+1$, $T$ has no $G/T$ and $T=A^LC$ up to rotation. Singleton
own-length fibre follows. Finite checks recomputed at $L=400$ and $L=2000$:
$L+1$ distinct windows, $\sum A=L^2$, $\sum C=L$ (verifier [E]). The stated
membership is true; the proof is one line short.

*Mixtures recomputed exactly.* Seed: each seed read folded mod any
$h^*\in H_{\rm div}$ has $\le1$ clean $C$ per bin ($\le M/4$ defects from
the all-$A$ majority, $M\ge\sqrt{L\ln L}\ge123$), so imported Lemma 3.1
(final note, audited) bounds each bin-majority failure by $e^{-M/8}$; union
$Kh^*e^{-M/8}\le L^{3/2}e^{-2\ln L}=L^{-1/2}\to0$ using $K\le L$,
$h^*\le\sqrt L$, $M\ge16\ln L$ (from $L\ge256\ln L$: bracket at $L=2000$,
$L/\ln L$ increasing for $L>e$). Medoid $A^{h^*}$ w.h.p., normalisation to
$h=1$. Consensus at $h=1$ (single class, no tilt): clean $C$ per read is
Bernoulli($\rho$) with $\rho=L/(L+1)$, so $\zeta_C=\rho$, $\zeta_G=\zeta_T=0$
exactly; $\mathbf E g_A/L\to19/20$. Bernstein: $\mathrm{Var}(z_i)\le
(225/196)(L/60+3)\le L/20$ ($L\ge2000$), range $15L/14$, deviation $1/4$ at
$N\ge16Ls$ gives exponent $140s/39\ge2s$ (verifier [E]; the shipped
$30s/13$ uses the cruder range $<2L$ and is also correct). Top/argmax
Hoeffding exponent $\ge(8/25)s$. Hence with probability $\to1$ ($u=3$):
$\hat W=A$, top $\ge3/4$, $\hat r_C=1\le L/4$, $\hat r_G=\hat r_T=0$, total
$1$ — wrong verified emission of $A^{L-1}C$ (tag-6 payload $(1,A,0,C)$,
accepted by `VERIFY_u` tag 6, whose structural check is imported). The
quantifier step is correct modulo R5.

**Repair R5 ($n$ choice).** §3 sets $n=\max(\lceil C_0N^*\rceil,\text{block
total})$; the header guard ($n<\lceil350Ls\rceil$ declines, final §4.1)
should be included: $n=\max(\lceil C_0N^*\rceil,\text{block total},
\lceil350Ls\rceil)$. For fixed $C_0>0$ and large $L$, $C_0N^*$ already
exceeds the header term; in all cases the emission probability at fixed
$(L,u)$ is unchanged (extra reads ignored, imported §4.1), and
$N^*(L+1,L,1/8)\le36L^5$ (imported length-guard Theorem 2, audited) keeps
$n$ finite. So for every finite $C_0$, choosing $L$ large gives
$\Pr[\text{wrong verified}]>1/8=2^{-3}$ at $n\ge C_0N^*$: full (P-sound)
fails. Correct after R4–R5.

### 2.2 Witness B ($h=2L$): membership independently rechecked

$S=A^{2L-10}CA^8C$ ($b=8$, $a=2L-2-b$; $8\le b<(L-2)/2$ for $L\ge2000$).
Rather than only trusting imported Lemma 4.1, verifier [E] performs the
structural de Bruijn check at $L=100,1000,2000$: in the order-$(L-1)$
de Bruijn multigraph of the $2L$ length-$L$ windows, $v_0=A^{L-1}$ has loop
multiplicity $a-L+1=L-9$ and a single exit edge; every other vertex has
exactly one outgoing edge of multiplicity 1; deleting the loops, following
the forced next-pointers from $v_0$'s exit visits all $L+9$ vertices exactly
once and returns to $v_0$ (simple directed cycle). Hence every Euler
circuit of the loop-deleted graph spells the same cyclic word, and loops at
$v_0$ insert consecutively at its unique visit: singleton fibre. Primitivity
checked directly (and $C$-set $\{0,b+1\}$ argument: shift by $b+1=9$ would
need $18\equiv0$ or $9\pmod{2L}$, false). Membership confirmed independently.

Mixtures: expected clean $C$ per window $=2L/(2L)=1$ exactly
($\sum_w C(w)=2L$ recomputed); seed bins have $\le2$ clean $C$'s, so §2.1's
seed/normalisation argument is verbatim; consensus $\zeta_C=1$ (margins
$1/2$ to both rounding thresholds), $\zeta_G=\zeta_T=0$, top $\to19/20$;
same Bernstein conclusion. With $N^*(2L,L,1/8)\le160L^5$ (imported),
full (P-sound) fails at $h=2L$ for every finite $C_0$. Scope §3.3 (exactly
the full (P-sound) clause for $|S|>L$; $B=L$ slice under P1, (P-complete),
$O(nL)$ work untouched; no repair gate claimed) is honest.

## 3. Item 3: (P-complete) modulo Theorems F/B — PASS with repair R6

Home class $H_q$ is the existential form (final audit §5.2 repair), stated
correctly. The route (selection multiple-of-$q$ with $D_{h^*}\le2$;
exact seed + normalisation to $q$; alignment fraction with audit-repaired
$K_*=\lceil hs\rceil$; per-letter Bernstein returning the exact fold) indeed
never reproduces the centre decision $\mathrm{round}(\bar n)$: Theorem B's
audited conclusion is equality with the **exact** defect profile. The noisy
note's §4 reproduction cell uses an arbitrary non-literal $p$ and is not a
counterexample to this route (parenthetical in the audited note is correct
and not load-bearing; under literal exact-template alignment on $H_q$,
$p$ concentrates on the true class by Lemma 3.2).

*Imported statements match the audited originals exactly:* Theorem F
($C_0=7000$, $1-\delta/3$, $n_{\rm sel}\le314Ls$ — recomputed:
$2\sqrt L\cdot7001\le314L$ iff $\sqrt L\ge14002/314$, true at $L=2000$ since
$(14002/314)^2\le2000$); Theorem B ($s\le16L-3$, $K=\lceil s\rceil$ disjoint
seeds, $\delta/6$ budgets, Lemma 3.5 output); $u_0=\min(u,15L-2)$ and the
$m=1$ if $u\le u_0$ convention are precisely the open-pieces **audit
repairs** (the audited note imports the repaired versions, not the slipped
originals); $N^*(B,L,\delta)\ge10^{-8}L(t+\ln L)$ with $B$-monotonicity.

*Constants re-derived (verifier [F]).* Base reads
$314Ls+\lceil s\rceil+\lceil64Ls\rceil\le384Ls$ ($L\ge2000$, $s\ge3$; ceil
excess $s+2\le6Ls$), i.e. $384L(u_0+\ln L)\le3.84\times10^{10}N^*$
($4.224\times10^{10}$ general-$\delta$ via $t+\ln L\ge10$, using
$\ln2000\ge7$ from $e^7\le2000$). Amplification: $m=3\lceil u/u_0\rceil$,
$\ln L\le u_0/16$ (from $L\ge256\ln L$), reads
$\le1152L\cdot\tfrac{17}8u\le2448L(u+\ln L)$ since $3\cdot384\cdot17/8=2448$;
error $\le\exp(-mD(\tfrac12\|2^{-u_0}))\le2^{-(u+1)}$ since
$mD\ge\tfrac m2(u_0-2)\ln2$ and $u>u_0\ge29998$ gives
$\tfrac m2(u_0-2)\ge u+1$ (via $(\tfrac12-3/u_0)\ge1/4$). Hence
$N_q=2448L(u+\ln L)$, $c_q=2448/10^{-8}=2.448\times10^{11}$. Work $O(nL)$:
$m$ base runs $O(nL)$ total, $O(mL)$ canonicalisation, $O(1)$ decline after
header guard, divisor enumeration $O(\sqrt L)=O(nL)$ on the run path
(imported accounting, correct).

**Repair R6 (alignment monotonicity wording).** §4 says increasing $N$
$16Ls\to64Ls$ "only improves every budget". For the alignment-fraction
**tail** $(eN\rho/K_*)^{K_*}$ larger $N$ is worse by a factor $4^{K_*}$;
the bias ratio does improve ($K_*M_h/N$: $1/16\to1/64$; ceil-safe ratio
$\le15/(112s)<1/2$ vs half-signal, verifier [F]). Recomputed at $64Ls$ with
imported $M_h\rho\le10^{-17}$: $eN\rho/K_*\le65eM_h\rho<10^{-14}\le2^{-47}$,
so the tail is $\le2^{-47hs}\le\delta/8\le\delta/6$ with wide margin. The
conclusion (Theorem B budgets close at $64Ls$) stands; only the
monotonicity slogan needs the one-line qualification. The label
"PROVED modulo imported Theorems F/B/C at their audited statements" is
honest: Theorem B is not re-proved, and §7 of the audited note repeats the
qualification.

## 4. Item 4 and checks

### 4.1 Composition (PASS)

$U_{\rm aud}'''=\{L<400\}\cup R4\cup W_{R1}\cup H_{\gamma3}\cup W_{\rm band}
\cup H_7^2$ with $C=2^{4149}$ matches x9-word Theorem 6.1 verbatim. Tag 6
(NP) is not scheduled there (shared-verify §4.2 unconditional family is
$G^*,B_{R1}^*,B_{\gamma3}$; the x9 schedule has $k=5$ with `out_7` replaced
by `out_7^{(2)}`; NP absent in both). The three effects are argued
correctly: §3 forecloses ungated scheduling (full (P-sound) refuted at the
actual truth for every finite $C_0$, voiding the X3$'$ union bound); §2
forecloses $B=L$-gated scheduling (literal slice (P-sound) still needs
(LIT)(a); only P1-conditional Theorem T is available); §4 alone adds no
coverage (composition3 Theorem 3.1$''$ needs (P-complete) **and**
(P-sound) on the full home class). The hypothetical arithmetic
($125c_q<2^{45}\ll2^{4148}$, $125C_{0,\rm slice}<2^{43}$, $k:5\to6$,
$k+1\le7\le16$; verifier [G]) is correct and explicitly labelled not
claimed. $X10'$ remains open; no milestone claimed. PASS.

### 4.2 Verifiers and merge safety (PASS)

* Shipped verifier: `python3 verify_506_near_periodic_literal.py` passes
  (all blocks [A]–[G] ok, ~0.7 s, rerun by the auditor). Its [C] $f^*$
  check is the insufficient max-bin check of R2 — the only place where the
  shipped finite evidence is weaker than claimed; the $L=2000$ instance
  itself satisfies $\neg$(i) (verifier [C] here, both bins).
* Independent verifier (this packet): imports nothing from the audited
  verifier; all 73 checks pass (output in §5).
* Merge safety: `git merge-tree --write-tree origin/optimal-noisy
  research/506-s49-npnext-20261212` succeeds cleanly (exit 0, tree
  `27900b34`) against newest `e3a58c03`. Merge commits in the audited range
  `6bbc3546..534ffc2e`: **0**. The audited branch adds exactly the two new
  files; the 13 intervening commits on `origin/optimal-noisy` add only
  `full-read-bl-guard` files, disjoint from the audited files and from all
  imported near-periodic sources.

## 5. Finite verifier

`python3 docs/research/verify_506_near_periodic_literal_audit.py` (standard
library only; exact; ~0.7 s). Recorded output:

```
[A] toolbox (independent brackets)
[ok] [A] e partial sum = 163/60 = 163/60 >= 27/10
[ok] [A] e <= 65/24 + 1/100 = 1631/600 (geometric tail)
[ok] [A] e^2 <= 8 (1631^2 <= 8*600^2), hence ln8 >= 2
[ok] [A] (27/10)^3 >= 8, hence ln8 <= 3
[ok] [A] ln2 <= 7/10: 27^7 >= 2^10*10^7
[ok] [A] ln2000 <= 125/16 via (27/10)^7*(1097/512) >= 2000
[ok] [A] 2000 >= 256 ln2000 at L=2000 (bracket; L/lnL increasing for L>e in text)
[ok] [A] e^7 <= 2000 (1631^7 <= 2000*600^7), hence ln2000 >= 7
[ok] [A] L^{-1/2} <= 1/44 for L>=2000
[B] Q1: tilt cell arithmetic; fixed-centre vs mixture tilt
[ok] [B] 469/54 - 209/25 = 439/1350 (g-units, fixed centre)
[ok] [B] z-units 439/1260 > 1/48: conditional P1 slack fails in general
[ok] [B] mu(0)-mu(1) = 280/3 (n=500 vs 400)
[ok] [B] class term >= (67/720)*(280/3) = 469/54 (Paley-Zygmund imported)
[ok] [B] noise bound 43/15+172/75+3/2+3/2+1/5 = 209/25 (mixture tilt = N0+N1: upper bound only, no lower bound)
[ok] [B] tilt cell outside residual: (P-M1) fails (tie) and (i) fires on bin0 (700/3 > (3/2)*39 >= (3/2)sqrt(M ln8/2))
[C] Q1: Sec.2.4 family gates (both bins for (i)) and decline, L=2000 + m grid
[ok] [C] S primitive at L=2000 (m=100)
[ok] [C] folds a=[800, 200, 0, 0], b=[700, 100, 200, 0]
[ok] [C] M_T(0)=M_T(1)=900, Delta*=0: not(P-Delta*), not QM (E=0)
[ok] [C] (P-M1) both classes, margins 600/500
[ok] [C] exact folded total D=500
[ok] [C] fold not class-invariant (a != b)
[ok] [C] bin0: f*=4/5, first term of (i) negative
[ok] [C] bin1: f*=7/10 (NOT 4/5), first term of (i) = M/30
[ok] [C] bin1: (i) fails at M=1000 since M/30 <= (3/2)sqrt(M) iff M<=2025 (ln8>=2)
[ok] [C] visible family range: (i) fails for m=100..200 (M<=2000<=2025); FAILS for m>=211 in general
[ok] [C] (v) fails for all M: max mu = 229M/300 > 3M/4 already (sqrt term unnecessary)
[ok] [C] (v) at L=2000: max mu = 2290/3, +sqrt(500)>22 exceeds 750
[ok] [C] tilt bound <= 15 sqrt(L)/28 <= 675/28 (45^2>=2000)
[ok] [C] zeta_{0,C} > 0.1M - 675/28 > 3/2 (decline, any p)
[ok] [C] decline margin (m-3/2)^2 >= (225/196)*5m on grid m=100..200 (bad=[])
[ok] [C] S primitive at m=101 (L=2020)
[ok] [C] S primitive at m=150 (L=3000)
[ok] [C] S primitive at m=200 (L=4000)
[ok] [C] clean Z_h per-position step = (alpha-beta)^2 = 225/196 > 0 (affine in D_h)
[ok] [C] D_h disagreements {1: 599, 2: 5, 4: 10, 5: 599, 8: 20, 10: 25, 16: 40}: strict min at 2
[ok] [C] clean Z_h strict min at h*=2 (realisable pair (2,AC))
[D] Q1: Theorem T(1/48) inequalities (independent grid h=1..5000)
[ok] [D] all 8 Theorem T(1/48) inequalities on grid h=1..5000 at M0=max(7h,118) (bad=[])
[ok] [D] Step1 gap 50M/112 > 2tau at M=118
[ok] [D] pair identifications: 3p0>3/2>11/16, 2p0>1>11/16 for p0>1/2 (11/16=2/3+1/48)
[ok] [D] case (iv) small-h: 15*11/(16*116) < 3/28 (4620<5568)
[ok] [D] case (v) small-h bound < 5/16
[ok] [D] case (ii) linear difference at h=1: 37/48-10/21>0
[ok] [D] case (iii) exact difference h/8-25/84 > 0 at h=4
[E] Q2: witnesses A^LC and doubled family
[ok] [E] A^400C: primitive, 401 distinct windows, sumA=160000=L^2, sumC=400=L (rival: a_T=L, c_T=1 => singleton)
[ok] [E] A^2000C: primitive, 2001 distinct windows, sumA=4000000=L^2, sumC=2000=L (rival: a_T=L, c_T=1 => singleton)
[ok] [E] rho=L/(L+1)>=3/4 (L>=3)
[ok] [E] L>=256 lnL bracket at 2000 (M>=16 lnL follows; monotonicity in text)
[ok] [E] Var(z_i) <= L/20 for L>=2000 (225/11760<1/20, constant absorbed)
[ok] [E] consensus Bernstein exponent = 140s/39 >= 2s at N>=16Ls, dev 1/4 (range 15L/14)
[ok] [E] top/argmax Hoeffding exponent >= (8/25)s -> infinity in s
[ok] [E] doubled h=2L membership structural check at L=100: vertices=109 loops=91 (G' simple cycle + loops at v0 => singleton fibre)
[ok] [E] doubled h=2L membership structural check at L=1000: vertices=1009 loops=991 (G' simple cycle + loops at v0 => singleton fibre)
[ok] [E] doubled h=2L membership structural check at L=2000: vertices=2009 loops=1991 (G' simple cycle + loops at v0 => singleton fibre)
[F] Q3: completeness constants (N=2448L(u+lnL), c_q=2.448e11)
[ok] [F] selection 314Ls: 2*7001 <= 314 sqrt(L) at L=2000 ((14002/314)^2<=2000)
[ok] [F] base total: ceil excess s+2 <= 6Ls for s>=3, L>=2000 (314+64+6=384)
[ok] [F] N_base=384L(u0+lnL), c_base=3.84e10 at delta=2^-u0
[ok] [F] general-delta 4.224e10 (t+lnL>=10: t>=3, lnL>=7)
[ok] [F] amplification reads 3*384*(17/8)=2448
[ok] [F] u0=15L-2>=29998; (1/2-3/u0)>=1/4 so mD>=(u+1)ln2 for u>u0 (algebra)
[ok] [F] alignment bias ratio at 64Ls <= 15/(112s) < 1/2 (ceil-safe; shipped 15/224 without ceil)
[ok] [F] alignment tail at 64Ls: base <2^-47, (2^-47)^(hs)<=2^-(u+7)<=delta/8 (margin absorbs x4)
[ok] [F] c_q = 2448/10^-8 = 2.448e11
[G] composition constants
[ok] [G] 125*c_q = 3.06e13 < 2^45
[ok] [G] 125*C0,slice = 4.8e12 < 2^43
[ok] [G] hypothetical k=6: k+1<=7<=16 (union-bound slack intact)
OK: all near-periodic literal audit checks passed
```

The finite checks are evidence for the displayed instances and
inequalities; the all-parameter statements are the arguments above.

## 6. Repairs requested (summary)

* **R1 (§2.2):** rename the §2.2 tilt as fixed-centre (conditional P1)
  tilt; the mixture tilt $\zeta-\bar n$ in that cell is $N_0+N_1$, upper
  bounded only. No verdict change.
* **R2 (§2.4 + shipped [C]):** condition (i) must be checked per bin;
  bin 1 has $f^*=7/10$. Restrict the family to $m\le200$ ($M\le2025$
  suffices via $\ln8\ge2$); the "every $m\ge100$" claim fails for
  $m\ge211$. $L=2000$ instance, nonemptiness, and decline stand.
* **R3 ((LIT)(b)):** give all three disjuncts uniform $\eta$ margins and
  name the $N\to\infty$ regime vs the $2^{-u}$ rate needed for slice
  (P-sound) (supplied by (LIT)(a) via Theorem T($1/48$)).
* **R4 (§3.1):** add the $A$-count $\sum A=L^2\Rightarrow a_T=L$ to the
  witness-A singleton proof (C-count alone is insufficient).
* **R5 (§3):** include the header threshold $\lceil350Ls\rceil$ in the
  $n$ maximum. Emission probability unchanged.
* **R6 (§4):** qualify "increasing $N$ only improves every budget":
  the alignment tail worsens by $4^{K_*}$ at $64Ls$ but stays
  $\le2^{-47hs}$ by the imported margin.

None of R1–R6 changes any audited verdict (Q1 OPEN, Q2 REFUTED for every
finite $C_0$, Q3 PROVED modulo imported, Q4 unchanged). The audited note
should be applied with these repairs stated.

## 7. Ledger

* **Question.** Independent adversarial audit of the near-periodic
  literal-selection note (#506 milestone 2, $\varepsilon=1/20$,
  $L\ge2000$): (1) P1 false literally, Theorem T($1/48$) from
  (TILT)+(CONC), §2.4 family in gates and declining, (LIT) precise,
  nothing open called proved; (2) tag-6 refuted for every finite $C_0$
  with both witnesses in $\mathcal C_{506}$ (including independent
  $h=2L$ membership check); (3) (P-complete) modulo Theorems F/B with
  $N_q,c_q,O(nL)$ re-derived; (4) $U_{\rm aud}'''$, $C=2^{4149}$, tag 6
  unscheduled, $X10'$ open; shipped + independent verifiers and merge
  safety.
* **Result.** Item 1 **PASS with repairs R1–R3** (OPEN verdict correct:
  conditional P1 refuted in general by fixed-centre tilt
  $439/1260>1/48$ $z$-units in a cell outside the gates; Theorem
  T($1/48$) adaptation verified; §2.4 family in gates and declining at
  $L=2000$ and for $m\le200$). Item 2 **PASS with repairs R4–R5**
  (REFUTED for every finite $C_0$ stands; $h=2L$ membership independently
  structurally verified). Item 3 **PASS with repair R6**
  ($N_q=2448L(u+\ln L)$, $c_q=2.448\times10^{11}$ re-derived; imports
  exact at audited statements; label honest). Item 4 **PASS**
  (composition unchanged). Item 5 **PASS** (shipped verifier passes;
  merge-tree clean; 0 merge commits). No audited verdict overturned.
* **Epistemic class.** Independent analytical audit with exact finite
  verification (73 checks, companion script). Repairs R1–R6 are
  proof-text/verifier-precision repairs; the underlying claims they
  touch are either repaired here (R2 both-bins check, R4 $A$-count) or
  explicitly left open (R3/(LIT)). Source facts, imported audited
  theorems, finite computations, and new audit arguments are kept
  distinct throughout.
* **Assumptions.** Exactly $\varepsilon=1/20$; scope lock of
  joint-input-linear-goal-506.md; $L\ge2000$ near-periodic branch;
  Definitions P/V; imported `out_q` spec; audited statements of
  Theorems F/B/C, Lemma 3.1, PEN/BN/MC, tilt cell, $N^*$ bounds.
* **Evidence.** §§1–4 re-derivations; shipped verifier rerun (pass);
  [`verify_506_near_periodic_literal_audit.py`](verify_506_near_periodic_literal_audit.py)
  output §5; `git merge-tree` clean (tree `27900b34`) into `e3a58c03`.
* **Failed approaches.** (Auditor's.) Exponential Euler-circuit
  enumeration for the doubled family (killed by resource limits) —
  replaced by the linear structural loop/cycle check, which is the
  argument Lemma 4.1 actually uses. A first own bracket
  $e\le1637/600$ was an arithmetic slip ($1631/600$ correct); fixed
  before recording.
* **Recommended next packet.** (i) Apply R1–R6 to the audited note
  (textual repairs + shipped-verifier [C] both-bins fix). (ii) Resolve
  (LIT) in the §2.5 borderline window ($h^*\approx H_{\max}$,
  $D\approx M/4$): prove $\eta$-uniform (LIT)(a) or (b), or construct a
  wrong-output cell there. (iii) Any gated tag-6 scheduling at $B>L$
  still needs a (GUARD)-type length guard; Q2 (audited PASS) shows the
  present fold-only form cannot supply it.
* **Branch and commit.** `research/506-s49-npxaudit-20261212`, based on
  `origin/optimal-noisy` at `e3a58c03`; verifier committed at `d55ade0a`,
  this note committed on the branch (see `git log`). Not merged.
