# Independent audit of the full-read $N^*(L,L)$ sharp-rate note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-blaudit-20261211`. The audited packet is
`docs/research/full-read-nstar-sharp-506.md` together with its verifier
`docs/research/verify_506_s49_blnstar.py` at commit `793e29c` of
`origin/research/506-s49-blnstar-20261211`. The audited branch was not
edited. This is an audit of a research note: it settles no milestone,
makes no Lean claim, and changes no goal.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; exactly 5% symmetric substitution). The scope
lock is the one stated there: primitive circular truths of unknown length
$h\ge L\ge2$ with singleton own-length $L$-spectrum fibre, branching
allowed, $n$ iid uniform-start oriented reads of common length $L$, the
estimator receiving neither $h$ nor $B$.

Companion bounded verifier:
[`verify_506_s49_blaudit.py`](verify_506_s49_blaudit.py) (standard library
only; exact `Fraction`/integer arithmetic except where a line is labelled
numeric). Recorded output is in §6.

## 0. Summary

The note claims, at exactly 5% symmetric substitution, uniformly in
$L\ge2$ and $0<\delta\le1/8$, with $t=\log_2(1/\delta)$:

$$
10^{-8}L\,(t+\ln L)\ \le\ N^*(L,L,\delta)\ \le\ 15000L\,(t+\ln L).
$$

The exact form of $t$ matters in the lower bound: the note uses
$\ln(1/(4\delta))=(t-2)\ln2$ and $t\ge3$. That is the correct conversion
of the packet's $t=\log_2(1/\delta)$.

| # | Claim | Verdict |
|---|---|---|
| 1 | Lemma 1.1: at $h=L$ the singleton own-length fibre is automatic | **PASS** |
| 2 | Binary testing lemma: two errors $\le\delta$ force $n\,KL\ge\ln(1/(4\delta))$ | **PASS** |
| 3 | $t$ term: one-defect pair, $K_1=29792/5$ | **PASS** |
| 4 | $\ln L$ term: two-defect spacings, Fano, $K_2=4135405568/225$ | **PASS** |
| 5 | Combined lower constant $10^{-8}$ | **PASS** |
| 6 | Order-$\le9$ moment estimation at $n=14000L(t+\ln L)$ | **PASS with a stated repair** |
| 7 | Lemmas 4.1–4.2: counts $\Rightarrow$ scalar moments $\Rightarrow$ Fourier products | **PASS** |
| 8 | Theorem 4.3: order-$\le9$ data determine the word up to rotation | **PASS** (proof re-derived; bounded finite support) |
| 9 | Assembly and upper constant $15000$ | **PASS** |
| 10 | Main sandwich (the displayed claim) | **PASS** for the read law declared in the note |

One scope finding is recorded separately in §2.3: the note's read law is
single-strand oriented, matching the scope lock's "oriented reads". If the
audit packet's phrase "both orientations" is instead meant physically
(each read may come from either strand), then the target "rotation class
of $S$" is not identifiable at all and claim 10 **FAILS as stated**; the
correct target would be the rotation/reversal class. The note proves
nothing about that model.

## 1. Method

- Read the audited note and verifier at `793e29c`, and the audited
  verifier was run only afterwards as a consistency check. The pinned
  commit is not the current tip of the audited branch: a later commit
  `58d2f8f` applies repairs to the same note. I audited only the pinned
  commit as instructed and did not verify the later repairs.
- Read the accepted #506 notes on `main` relevant to full reads: the
  clean minimax record, the short-sketch information note, the
  moment-deck reconciliation, and the sparse/dense audit.
- Spot-checked the note's source-status table: the full-read audit on
  `origin/optimal-noisy` does record PASS at $h=L$ and FAIL for the
  $h>L$ clause and the deterministic length test, and the cited commits
  are the tips of the corresponding session branches. I did not re-audit
  those sources; the note imports none of their rejected claims into
  §3–§4, and I checked that the proofs here do not use them.
- Re-derived every step by hand from the definitions: channel algebra,
  the two lower-bound families, the Fano step, the moment estimators,
  the Fourier identities, the uniqueness argument and the constant
  chains.
- Wrote fresh finite checks (not importing the shipped verifier) for the
  exact algebra, the small-parameter identities, the hard-family
  membership, the reversal behaviour of the moment data, and a bounded
  collision search for the order-$\le9$ signature.
- Labels: **proof** (written argument re-derived here), **verified
  finite** (exact bounded computation, evidence only), **numeric**
  (floating point), **open** (no proof).

## 2. Model, class, and orientation

### 2.1 The class at $B=L$

**Lemma 1.1 is correct.** The own-length $L$-spectrum of a length-$L$
circular word is the multiset of its $L$ rotations. If $W$ has the same
multiset, then the rotation by $0$ of $W$ itself occurs in it, so $W$ is a
rotation of $S$; the fibre is one class. Hence at $h=L$ the promised
class is exactly the primitive circular words of length $L$ (primitivity
is the remaining promise). Verified exhaustively for DNA words $L\le4$
in the companion script; the argument is one line and holds for all $L$.

### 2.2 The read law

The note declares
$q_S(y)=\frac1L\sum_{r\in\mathbf Z_L}\prod_i K(S_{i+r},y_i)$: uniform
start over the $L$ rotations, one strand, independent 5% substitutions.
This matches the scope lock's "oriented iid uniform-start reads" and the
clean milestone's `circularReadPMF` (uniform start, oriented single-strand
window, no reverse-complement collapse). The lower-bound divergences are
computed for exactly this $q_S$: the likelihood ratio is
$q_S/P_0=\frac1L\sum_i\prod_j R^{S_{i+j}}(y_j)$ with
$R^a=K_a/K_A$, which is what §3.2–§3.3 use. The upper-bound statistic has
conditional mean $D_{t,c}(S)/L$ under the same law.

### 2.3 Orientation scope (read model, not a defect of the declared model)

A physical double-stranded read is either a noisy window of $S$ or of its
reverse complement $\overline S=\mathrm{revcomp}(S)$; the one-read law is
then $\bar q_S=(q_S+q_{\overline S})/2$. Since $\overline{\overline S}=S$,
$\bar q_S=\bar q_{\overline S}$ exactly. If $\overline S$ is not a
rotation of $S$, no estimator can tell the two truths apart while the
target is the rotation class $[S]$; the minimax threshold is infinite and
the only sensible target is the rotation/reversal class. The companion
script checks that $S=$ `AAAC` has $\overline S=$ `GTTT`, not a rotation,
that their single-strand read laws differ, and that the double-strand
mixtures coincide exactly (exhaustively for all $S$ at $L=3,4$).

Consequences if "both orientations" is intended:

- the note's target $[S]$ is **not identifiable** (claim 10 false);
- the upper-bound decoder's statistic has expectation
  $(D_{t,c}(S)+D_{t,c}(\overline S))/(2L)$, so Theorem 4.3 does not apply;
- the lower-bound $KL(q_{S^C}\|q_{S^G})$ is not the divergence of the
  true mixture laws and would have to be re-derived.

Under the scope lock's single-strand oriented model none of this arises,
and the rest of this audit is about that model.

## 3. Lower bound

### 3.1 Binary testing lemma

Re-derived. For one-read laws $P,Q$ with affinity
$\rho=\sum_y\sqrt{P(y)Q(y)}$, Jensen gives
$\rho=\mathbf E_P\sqrt{Q/P}\ge\exp(-\tfrac12 KL(P\|Q))$, and for $n$
reads $\rho_n=\rho^n$. The Bayes error of the $n$-fold pair is
$p^*=\tfrac12\sum\min(p,q)$, which is no larger than the average error of
any test, in particular $\le\delta$. Cauchy–Schwarz gives
$\rho_n=\sum\sqrt{\min\max}\le\sqrt{2p^*\cdot2(1-p^*)}\le2\sqrt{p^*}$.
Hence $\delta\ge p^*\ge\rho_n^2/4\ge\exp(-nKL)/4$, i.e.
$n\,KL\ge\ln(1/(4\delta))$. Randomized tests are covered by adjoining the
test's own randomness to the observation; the affinity is unchanged.
**PASS** (correct as stated).

### 3.2 The $t$ term

The pair $S^C=A^{L-1}C$ and $S^G=A^{L-1}G$ is primitive (one non-$A$
letter, so a repetition factor divides $1$) and the two are distinct
rotation classes; at $h=L$ the fibre is automatic, so the family lies in
the #506 class. The estimator need not know $B$ for a lower bound: $N^*$
is defined for a comparator that may know $B$, so a bound valid for that
stronger comparator is valid a fortiori.

The densities are $q_{S^C}/P_0=1+\frac1L\sum_iZ^C_i$ and likewise for
$G$. Independence and centring give
$\mathbf E_{P_0}[(q_{S^C}/P_0-q_{S^G}/P_0)^2]=w/L$ with
$w=\mathbf E_{K_A}[(Z^C-Z^G)^2]$. Since $q_{S^G}/P_0\ge\min_yR^G(y)=1/57$,
$\chi^2(q_{S^C},q_{S^G})\le57w/L=K_1/L$, and
$KL\le\chi^2$ is the standard $\log x\le x-1$ bound. Then
$n\ge L\ln(1/(4\delta))/K_1$. With $t=\log_2(1/\delta)$,
$\ln(1/(4\delta))=(t-2)\ln2\ge\frac t3\ln2$ for $t\ge3$, so
$n\ge aLt$ with $a=\ln2/(3K_1)$. **PASS.**

Exact values, independently recomputed:
$v=\mathbf E_{K_A}[(Z^C)^2]=45472/855$,
$w=1568/15$, $K_1=57w=29792/5=5958.4$.

### 3.3 The $\ln L$ term

For $L\ge5$ and $1\le d\le M=\lfloor(L-1)/2\rfloor$, the two-defect words
$S_d$ (C at $0,d$) are primitive: a repetition factor divides the
$C$-count $2$, and factor $2$ would force the two $C$'s antipodal,
$d=L/2$, excluded. They are distinct rotation classes because
$\min(d,L-d)=d$ is rotation invariant. Again $h=L$ gives the fibre.

The density is
$q_d/P_0=1+\frac2L\sum_iZ_i+\frac1L\sum_iZ_iZ_{i+d}$; the linear terms
cancel in $q_d-q_e$. For $d\ne e$ the unordered pair sets
$\mathcal E_d=\{\{i,i+d\}\}$ are disjoint (an unordered pair has a unique
cyclic distance), and distinct pairs have zero fourth moment under $P_0$
by centring. Each pair contributes $v^2$, hence
$\mathbf E[(q_d-q_e)^2]=2v^2/L$. Since $q_e/P_0\ge(1/57)^2$,
$KL(q_d\|q_e)\le K_2/L$ with $K_2=57^2\cdot2v^2=4135405568/225$.

For $D$ uniform on the $M$ spacings, the mutual information is at most
$nK_2/L$ by convexity of $KL$ in its second argument. Fano in natural
logs with average error $P_e\le\delta\le1/8$ gives
$\frac78\ln M-h(1/8)\le nK_2/L$. Since $M\ge L/4$ for $L\ge4$,
$n\ge L(b\ln L-e)$ with $b=7/(8K_2)$ and
$e=(\frac78\ln4+h(1/8))/K_2$. **PASS** (all steps re-derived; exact
identities checked by enumeration at $L=5,6$).

### 3.3'. Constants (claim 5)

$b/4=7/(32K_2)>10^{-8}$ because $K_2<21875000$; $a>3.8\cdot10^{-5}$;
$a/2.4>10^{-8}$ and $a/2>10^{-8}$. The three-case combination
($L\le64$; $L>64,t\ge\ln L$; $L>64,t<\ln L$) is exhaustive and each case
gives $n\ge10^{-8}L(t+\ln L)$. The entropy inequality
$h(1/8)\le\frac7{16}\ln4$ reduces to $8^8\le14^7$, i.e.
$16777216<105413504$. **PASS**, with exact values
$a=3.878\cdot10^{-5}$ and $b/4=1.190\cdot10^{-8}$.

## 4. Upper bound

### 4.1 Moment estimation (claim 6)

For distinct offsets $t_1=0,\dots,t_r$ and a pattern $c$, the statistic
$T_{t,c}(Y)=\frac1L\sum_x\prod_iM(c_i,Y_{x+t_i})$ has conditional mean
$D_{t,c}(S)/L$: conditioned on the latent rotation the queried clean
positions are distinct, the noises independent, and
$\mathbf E[M(c,Y)\mid\text{clean }u]=\mathbf 1[u=c]$ (since $M=K^{-1}$).
It is bounded by $\alpha^r\le\alpha^9$, and its conditional variance is
$\le r^2\alpha^{2r}/L$: only offset differences $t_i-t_j$ make two
summands correlated, and each covariance is at most $\alpha^{2r}$.
Bernstein at deviation $1/(2L)$ gives per-query failure
$2e^{-n/(C_BL)}$ with $C_B=8\cdot81\alpha^{18}+\frac83\alpha^9$, so a
union bound over $Q\le9\cdot4^9L^8$ queries succeeds at
$n\ge C_BL(\ln(2Q)+t\ln2)$. Exact rational arithmetic gives
$8C_B=13296.36\ldots\le14000$. **PASS**, with one constant repair:

- **Repair.** The note writes $\ln(2Q)+t\ln2\le8(t+\ln L)$ and supports
  the middle bound with $\ln18+9\ln4<15.4$ "using $\ln2<0.7$,
  $\ln3<1.1$". Those two bounds give only $<15.5$, not $<15.4$ (the true
  value is $15.3670$). The chain still closes with $15.5$, since
  $0.7t+15.5+8\ln L\le8(t+\ln L)$ for $t\ge3$
  ($7.3\cdot3=21.9\ge15.5$). So the final inequality is correct; only
  the intermediate constant needs the sharper true value (or $15.5$).

The query count and the rounding step ($14000X+1\le15000X$ for
$X\ge6$) are correct.

### 4.2 Counts to Fourier products (claim 7)

Lemma 4.1: grouping equal offsets, a scalar moment with multiplicities
$m_j$ is $\sum_a\prod g(a_j)^{m_j}D_{(u,a)}$, a finite combination of the
queried one-hot counts. Lemma 4.2: expanding $\prod_\ell F(a_\ell)$ and
substituting $t_\ell=x_\ell-x_1$ leaves no dependence on $x_1$ exactly
because $\sum a_\ell=0$. The $r=2$ case $(a,-a)$ gives $|F(a)|^2$,
hence magnitudes and support. **PASS.**

### 4.3 Uniqueness (claim 8)

I re-derived the argument step by step:

- $F(a)\in\mathbf Z[\zeta]$ and $\sigma_u(F(a))=F(ua)$ for
  $u\in(\mathbf Z/L)^\times$, so the support is a union of full order
  classes $A_d$ plus $0$.
- Every $\xi\in\mathbf Z_d$ is a sum of at most three units (checked
  exhaustively for $d\le200$ by the shipped verifier, $d\le60$ here).
  Transported to $H_d=\{jL/d\}$, this gives a representation
  $R_d(x)$ of each $x\in H_d$ as at most three elements of $A_d$.
- The cocycle $C_d(x,y)=w_d(x)w_d(y)/w_d(x+y)$ is the phase of a
  zero-sum Fourier product of length $\le9$, hence determined by the
  scalar moments (Lemma 4.2).
- Choosing any $d$-th root $\tilde\zeta$ of $w_d(e_d)^d$ reconstructs
  $\tilde w_d$ with $\tilde w_d(je_d)=w_d(je_d)\eta_d^j$,
  $\eta_d^d=1$, and $\tilde w_d(a)=z_a e^{2\pi it_da/L}$ on $A_d$.
- Alignment: at $x_0=L/\gcd(d,e)$, the ratio of the reconstructed and the
  true phases is $e^{2\pi i(t_d-t_e)/r}$, so $k_{de}=t_d-t_e\bmod r$ is
  common data. Generalized CRT chooses $s_d$ with
  $s_d-s_e\equiv k_{de}$, and $T_d=t_d-s_d$ is pairwise compatible, so a
  global $T$ exists.
- Correcting by $e^{-2\pi is_da/L}$ shows $F'(a)=F(a)e^{2\pi iRa/L}$ on
  the support, hence $S'$ is a rotation of $S$.

No step depends on a numerical phase extraction; only existence is used.
The all-$L$ statement is proved by this argument, not by the finite
checks. Bounded support for it (verified finite, not proof): no collision
of the actual order-$\le9$ one-hot signature among canonical rotation
classes for binary $L\le12$, ternary $L\le8$, DNA $L\le7$; plus binary
$L=13$ and DNA $L=8$ in an extended run. **PASS.**

On the packet's reversal warning: reversal is not an equivalence of the
oriented read law, and the uniqueness theorem is about rotations only.
The scalar moment tensor does transform as $D_{\mathrm{rev}(S)}(t)
=D_S(-t)$, which is checked exactly for `AACG`; it is not pointwise
invariant, so a reversal pair does not satisfy the theorem's hypothesis
unless the truth's own moment tensor is reflection-symmetric. The
collision searches above found no non-rotation pair with equal signature.
Truths with $\mathrm{revcomp}(S)$ a rotation of $S$ are ordinary truths of
the single-strand model; the theorem still returns $[S]$, which is the
correct class.

### 4.4 Assembly (claim 9)

On the event of (C), the truth matches the rounded counts, so the search
is nonempty; by Theorem 4.3 every match is a rotation of the truth.
Error $\le\delta$ at $n\ge14000L(t+\ln L)$, hence
$N^*\le\lceil14000L(t+\ln L)\rceil\le15000L(t+\ln L)$. The $4^L$
enumeration is a runtime matter only, and $N^*$ is computationally
unrestricted; the estimator knows $B=L$, which the $B=L$ comparator is
allowed to know. **PASS.**

### 4.5 The packet's candidate-count and separation checklist

The audit packet asks about a union bound over at most $4^L$ candidates and
about per-read separation between distinct rotation/reversal classes.
The note deliberately does **not** use that route, and its §5 records why
the obvious affinity bound is vacuous: with one-coordinate affinity
$\rho_1=2\sqrt{19/1200}+1/30\approx0.285$, the rotation-mixture bound
$L\rho_1^{d_{\rm cyc}}$ already exceeds $1$ at $d_{\rm cyc}=1$ for
$L\ge4$. A per-read divergence bound $\ge c\,d_{\rm cyc}/L$ for all pairs
is not proved in the note, and I did not prove one either. Instead the
$4^L$ count enters only the (unrestricted) runtime of the decoder, while
the statistical error is controlled by exact moment estimation plus the
uniqueness theorem. Feasibility is for every word: neither the estimator
nor Theorem 4.3 uses primitivity or a subfamily promise. Reversal-
equivalent truths and self-reverse-complementary truths are discussed in
§4.3: under the single-strand law they are ordinary truths and the
rotation target is correct; under a double-strand law the target itself
would have to change (§2.3).

## 5. Constants

| Quantity | Exact value | Where |
|---|---|---|
| $v=\mathbf E_{K_A}[(Z^C)^2]$ | $45472/855\approx53.185$ | lower |
| $w=\mathbf E_{K_A}[(Z^C-Z^G)^2]$ | $1568/15\approx104.533$ | lower |
| $K_1=57w$ | $29792/5=5958.4$ | lower |
| $K_2=57^2\cdot2v^2$ | $4135405568/225\approx1.837958\cdot10^7$ | lower |
| $a=\ln2/(3K_1)$ | $3.878\cdot10^{-5}$ | lower |
| $b/4=7/(32K_2)$ | $1.190\cdot10^{-8}$ | lower |
| $8C_B=8(648\alpha^{18}+\frac83\alpha^9)$, $\alpha=59/56$ | $13296.36\ldots\le14000$ | upper |

All inequalities in the displayed sandwich follow with the stated margin.

## 6. Finite verifier

`python3 docs/research/verify_506_s49_blaudit.py` (standard library only).
It checks: the exact channel constants and both chi-square identities by
enumeration; the lower-bound constant case split; the Bernstein constant
and query chain; the exact mean/variance of the moment statistic on a
small case; the reversal relation for scalar moments; bounded
order-$\le9$ signature collision searches; the unit-sum lemma; the
singleton fibre at $h=L$; and primitivity of both hard families.
Recorded output:

```
[ok] channel: v=45472/855, w=1568/15, K1=29792/5, K2=4135405568/225 (exact)
[ok] one-defect chi-square identity E[(q_C-q_G)^2]=w/L, L=2..5 (exact)
[ok] two-defect chi-square identity E[(q_d-q_e)^2]=2v^2/L, L=5,6 (exact)
[ok] lower constants: a=3.878e-05, b=4.761e-08, b/4=1.190e-08; h(1/8)<=7ln4/16; 2e/b=3.6338<=3ln4=4.1589
[ok] case split L<=64 / (L>64, t>=lnL) / (L>64, t<lnL) covers L>=2, t>=3
[ok] upper constants: 8*C_B=13296.36 <= 14000 (exact); ln18+9ln4=15.3670 < 15.4; final 8(t+lnL) chain holds
[ok] rounding: 14000X+1 <= 15000X for X>=6 and X=L(t+lnL)>=6
[ok] moment statistic: E[T]=D/L and Var<=r^2 alpha^(2r)/L, DNA L=3, r<=2 (exact)
[ok] reversal: D_rev(S)(t)=D_S(-t) and is not pointwise equal for S=AACG (so the uniqueness hypothesis is orientation sensitive)
[ok] no order<=9 one-hot signature collision on q-ary lengths: binary<=12, ternary<=8, DNA<=7 (24 cases, keyed by the actual (U,pattern) data)
[ok] unit-sum lemma: every residue mod d is a sum of <=3 units, d<=60 (exhaustive)
[ok] singleton own-length fibre at h=L for all DNA words L<=4 (exhaustive)
[ok] hard families are primitive (L rotations distinct) for L<=80
[ok] orientation scope: for S=AAAC, revcomp(S)=GTTT is not a rotation and the single-strand laws differ, while the double-strand laws (q_S+q_revcomp(S))/2 coincide exactly (L=3,4 exhaustive)
OK: all blaudit checks passed
```

The collision searches are evidence, not proof: an all-$L$ uniqueness
statement is proved in the note, not by enumeration.

## 7. What this audit does not establish

- No independent proof of anything beyond what is written: the audit
  confirms the note's proofs by re-derivation, it does not formalize them.
- No $O(nL)$ algorithm: the note's decoder searches $4^L$ words, which is
  permitted for $N^*$ only.
- Nothing for $B>L$ or $h>L$, no length selector, no length-blindness.
- Nothing for the double-strand ("both orientations") read model.
- No milestone completion and no manuscript or Lean claim.

## 8. Ledger

- **Question.** Is the claimed two-sided bound
  $10^{-8}L(t+\ln L)\le N^*(L,L,\delta)\le15000L(t+\ln L)$,
  $t=\log_2(1/\delta)$, correct at exactly 5% symmetric substitution,
  uniformly in $L\ge2$ and $0<\delta\le1/8$, for primitive length-$L$
  circular truths, and are the lower- and upper-bound derivations valid?
- **Result.** Yes for the single-strand oriented read law declared in the
  note: lower bound PASS ($K_1=29792/5$, $K_2=4135405568/225$, constant
  $10^{-8}$), upper bound PASS with a minor constant repair
  ($8C_B=13296.36\le14000$; the intermediate $15.4$ should be read as
  $15.5$ or with sharper log bounds), uniqueness PASS by re-derived proof
  with bounded finite support. Main sandwich PASS under that model.
  If reads are double-stranded, the stated rotation-class target is not
  identifiable and the sandwich FAILS as stated; the target must be the
  rotation/reversal class.
- **Epistemic class.** Analytical audit of a research note (proof
  re-derivation), with exact bounded computations as supplementary
  evidence; no Lean, no formalization.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  $h=B=L$; primitive circular truth; $n$ iid uniform-start oriented
  single-strand reads; the $B=L$ comparator may know $B$ and is
  computationally unrestricted; standard Bernstein/Fano/CRT named.
- **Evidence.** The note's proofs re-derived in §3–§4; exact values in
  §5; the companion verifier's exact checks and bounded collision
  searches in §6.
- **Failed approaches.** None in the audited note that is reused: the note
  correctly rejects the naive ML affinity shell bound and does not reuse
  the audited-away $h>L$ pair theorem or deterministic length test. My own
  first reversal objection was wrong: scalar moments are not pointwise
  reversal-invariant, so it does not refute the uniqueness proof; the
  exact check for `AACG` records the correct relation.
- **Recommended next packet.** (i) If the physical model is
  double-stranded, restate the target as the rotation/reversal class and
  re-derive both bounds for the mixture law. (ii) Otherwise, a fast
  decoder at $h=L$ using the order-$\le9$ statistics without $4^L$
  search, and then the length-blind selector, as the note recommends.
- **Branch and commit.** `research/506-s49-blaudit-20261211`; this note
  and `verify_506_s49_blaudit.py` at the commit shown by
  `git log -1` on that branch.
