# Independent audit of the near-periodic $B=L$ open-pieces note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-npaudit-20261211`, based on `origin/main` at `5a90a45d`.
The auditor wrote neither the audited note nor its verifier. The audited
packet is `docs/research/near-periodic-open-pieces-506.md` together with
`docs/research/verify_506_near_periodic_open_pieces.py` at commit `5216e5df`
of `origin/research/506-s49-npopen-20261211`; the audited branch was not
edited. Context was read on `origin/optimal-noisy` at its newest tip
`6f9405f3`: `near-periodic-full-read-506.md`,
`near-periodic-repair-506.md`, `near-periodic-final-506.md` and their audits,
`alignment-promise-check-506.md` and its audit,
`composition3-promise-506.md` and its audit (Definition P, Definition V,
$X10'$), and the sharp $B=L$ lower bound
$\Theta(L(t+\ln L))$. This is an audit of a research note: it settles no
milestone, makes no Lean claim, supplies no estimator and proves no general
lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506, milestone 2; exactly
$\varepsilon=1/20$ symmetric substitution; primitive circular singleton
own-length $L$-spectrum fibre truths of unknown length $h\ge L\ge2$;
branching allowed; $n$ iid uniform-start oriented reads of common length
$L$; the estimator gets neither $h$ nor $B$; target
$N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$, $0<\delta\le1/8$;
worst-case word-RAM $O(nL)$ for $n\ge1$, including preprocessing and
output). This audit stays on the $B=L$ branch ($h=L$), which is the branch
the audited note treats.

Companion bounded verifier:
[verify_506_near_periodic_open_pieces_audit.py](verify_506_near_periodic_open_pieces_audit.py)
(standard library only; exact integer and `Fraction` arithmetic except lines
labelled numeric). It was written from the definitions and imports neither
the audited verifier nor any other shipped verifier. Recorded output is in
section 7.

Labels: **proved** (re-derived here), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point, evidence only),
**imported** (proved in an accepted note), **open**, **conjecture**.

## 0. Summary of verdicts

| # | Claim of the audited note | Verdict |
|---|---|---|
| 0 | $H_q$ is the existential home class of the final audit §5.2 | **PASS** |
| 1 | Theorem 2.1: (P-complete) on $H_q$ for every integer $u\ge3$ by amplification, $N_q=3150\,L(u+\ln L)$, $c_q=3.15\times10^{11}$, $O(nL)$ work, $L\ge2000$ | **PASS with stated repairs** (§2: $u_0$ is outside the base range by $\ln L$; the $m$ convention is inconsistent; Lemma 2.2 is valid only in the amplification branch) |
| 2a | Lemma 3.1 (alignment expectation) | **PASS** |
| 2b | Lemma 3.2 (fixed shifts, "every $S,c,a$") | **FAIL as stated; PASS with repairs** (only $a\ne V_c$; $V_c$ must be conditioned or taken from $S$) |
| 2c | Proposition 3.2 (oracle shifts) | **PASS with stated repairs** (exponent is $49/450$, i.e. $1.7422\,hs$, not $0.11=1.76$; the majority event is unbudgeted) |
| 2d | (ALIGN) as a statement | **exact; OPEN** |
| 2e | (NOBIAS) as a statement | **FAIL as an exact statement**: it is an informal interface, not a quantified event; **OPEN** |
| 2f | Reduction (ALIGN)+(NOBIAS) $\Rightarrow$ (P-sound) on $|S|=L$ | **PASS only in outline with stated repairs** (union over $h^*$, $V$ event, explicit $C_0$ are missing) |
| 2g | Proposition 3.3: flat-score family defeats (ALIGN) | **FAIL as a failure of (ALIGN)**; the subclaims membership in $\mathcal C_{506}$, length $L\ge2000$ and the flatness computation **PASS** (§3.6: $T=A^h$ has minimal period $1$, not $h$) |
| 2h | (P-sound) outside $H_q$ remains open | **PASS** (honestly open) |
| 3a | Proposition 4.1 (profile indistinguishability) | **PASS** |
| 3b | Proposition 4.3 (lag-query obstruction) | **PASS** (for the stated restricted model) |
| 3c | (i) remains open; no refutation of linear time | **PASS with a clarification** (the "information-theoretic" language is only for profile-only / lag-query decoders) |
| 4 | Proposition 5.1: long-period family defeats the folding front end | **PASS** (the seed-template sentence is heuristic; the folded-total argument is proved) |
| 5 | Discharge of $X10'$ | **PASS as an honest partial**: (P-complete) on $H_q$ only; (P-sound) only conditional on unproved interfaces; $X10'$ remains **OPEN** |

## 1. What is audited, and the home class

The audited note works at $h=B=L$, $\varepsilon=1/20$,
$K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$), with
$t=\log_2(1/\delta)$, $u=\lceil\max(3,t)\rceil$ the Definition-P exponent,
$s=u+\ln L$, $H_{\max}=\sqrt{L/\ln L}$, $M_h=L/h$ for $h\mid L$, and
$H_q$ the existential class of the final audit §5.2:

> $S$ admits a representation $S_x=V_{x\bmod q}$ off exactly one position,
> with $V$ of minimal cyclic period $q$, $q\mid L$, $2q\le L$,
> $q\le H_{\max}$, $L\ge2000$.

This matches the audited definition. Definition P is the promise interface of
`composition3-promise-506.md` §3.2 with Definition V: a branch
$q=(H_q,N_q,\mathrm{out}_q)$ must satisfy (P-complete) on its home class and
(P-sound) on all of $\mathcal C_{506}$ (every $S$ with $|S|\le B$, every
$B\ge L$), with $N_q\le c_qN^*$ and $C_0N^*$ read counts respectively.
$\mathrm{VERIFY}_u$ is a fixed $O(nL)$ predicate and **no soundness is assumed
of it**; soundness is exactly the branch's (P-sound) clause.

The note's structural verifier (§1) accepts a word $g$ with
$g_x=V_{x\bmod h^*}$ for all $x$ except $x=c_0$, where $g_{c_0}=a\ne V_{c_0}$.
It runs in $O(L)$, and acceptance implies nothing about the truth. That is the
correct role of a verifier in Definition V.

## 2. (P-complete) by amplification

### 2.1 The base range and the choice of $u_0$: a real slip, repairable

The base branch is the near-periodic branch of `near-periodic-final-506.md`
Theorem C at $N_{\rm base}(u)=350\,L(u+\ln L)$, with
$c_{\rm base}=3.5\times10^{10}$, valid for $L\ge2000$,
$u\ge3$ and

$$
s=u+\ln L\le16L-3
$$

(the range of Theorem B, recorded in the final audit §5.3). The amplification
of §2.2 takes

$$
u_0=\min(u,\,16L-3),\qquad m=3\left\lceil u/u_0\right\rceil .
$$

For $u>16L-3$ this gives $u_0=16L-3$ and hence

$$
u_0+\ln L=(16L-3)+\ln L>16L-3 .
$$

So the base run on each block is invoked **outside the imported theorem's
range** by $\ln L$. The gap is not covered by the final note or its audit.
At $L=2000$ the excess is $\ln 2000\approx7.60$.

**Repair (proved).** Take instead

$$
u_0=\min(u,\,15L-2).
$$

Since $\ln L\le L-1$ for $L\ge1$ (elementary), $u_0+\ln L\le16L-3$; and
$u_0\ge15L-2\ge317$ for $L\ge2000$. (Equivalently one may take any integer
$u_0\le16L-3-\ln L$; $15L-2$ is the safe explicit choice that needs no
logarithm bracket.)

### 2.2 The $m$ convention: one of the two statements must change

§2.2 defines $m=3\lceil u/u_0\rceil$, but the proof of Lemma 2.1 says "If
$u\le u_0$ then $m=1$". At $u=u_0=3$ the formula gives $m=3$, not $1$. With
$m=3$ at $u=u_0=3$, Lemma 2.2's chain is false: it uses $u_0\ge317$.
**Repair:** define $m=1$ for $u\le u_0$ and $m=3\lceil u/u_0\rceil$ for
$u>u_0$; the $u\le u_0$ case needs no majority (the base run already has
error $2^{-u_0}=2^{-u}$).

### 2.3 Lemma 2.1 (read bound) with the repaired $u_0$

For $u>u_0$, $m\le3(u/u_0+1)$ and $u_0+\ln L\le16L-3$, so

$$
mN_{\rm base}(u_0)
\le1050\,L\,\frac{u+u_0}{u_0}\,(16L-3).
$$

For $u\ge u_0=15L-2$,

$$
(u+u_0)(16L-3)\le3uu_0,
$$

because $3u_0-(16L-3)=29L-3>0$ and
$u\ge u_0\ge u_0(16L-3)/(29L-3)$. Hence
$mN_{\rm base}(u_0)\le3150\,Lu\le3150\,L(u+\ln L)$.

The printed chain contains the step "$\ln L\le L\le u_0/16$". The second
inequality is false ($L=2000$, $u_0=31997$ gives $u_0/16=1999.8125<2000$).
The inequality that is actually needed, $\ln L\le u_0/16$, follows from the
elementary $\ln L\le L/2$ ($L\ge2$) and $L/2\le u_0/16$ (i.e. $u_0\ge8L$,
true). So Lemma 2.1 is correct after this line is repaired; the read bound
and $N_q$ are unchanged.

### 2.4 Lemma 2.2 (Chernoff)

In the amplification branch $u>u_0\ge317$:

$$
D(1/2\|\varepsilon)\ge\tfrac12\ln\frac1{4\varepsilon}
=\tfrac12(u_0-2)\ln2,\qquad \varepsilon=2^{-u_0},
$$

and $m\ge3u/u_0$ gives

$$
mD(1/2\|\varepsilon)\ge\tfrac{3u}{2}\left(1-\frac2{u_0}\right)
\ge1.49u\ge u+1
$$

for $u\ge3$. The proof as printed uses $u_0\ge16L-3\ge317$, which is false
when $u_0=\min(u,16L-3)$ is small. The conclusion is correct in the branch
where it is used.

### 2.5 Work and constants

Correct. The $m$ base runs cost $O(mN_{\rm base}(u_0)L)=O(nL)$ for
$n\ge mN_{\rm base}(u_0)$; canonicalisation is $mO(L)=O(nL)$ because
$N_{\rm base}\ge L$. The competitive constant is exact:
$c_q=3150/10^{-8}=3.15\times10^{11}$, using
$N^*(B,L,\delta)\ge N^*(L,L,\delta)\ge10^{-8}L(u+\ln L)$ (monotonicity in
$B$ plus the audited sharp $B=L$ lower bound).

### 2.6 Certificate bookkeeping

The amplified branch returns a **majority rotation class**, while
Definition V requires a pair $(g,C)$. To meet the interface it should
canonicalise both the word and $c_0$ (the defect residue moves by the
rotation offset, with the sign fixed by the rotation convention) and return
the certificate of one successful run in the majority class. The note does
not say this; it is a specification gap, not a mathematical one.

### 2.7 Verdict

**Theorem 2.1: PASS with the repairs of §§2.1-2.3** (and the
bookkeeping of §2.6). The amplification step, the constants, the $O(nL)$
work and the restriction $L\ge2000$ are correct after the repairs. The
$L<2000$ case is not covered and is not claimed.

## 3. (P-sound) on $|S|=L$

### 3.1 Lemma 3.1: PASS

For a read $Y_x=S_{x-r}$ with alignment shift $s$, and $u=r+s$,

$$
\mathbf E[\mathrm{score}(s)]
=\sum_x K(S_{x-r},T_{x+s})
=\sum_y K(S_y,T_{y+u})=g_K(u),
$$

and $g_K(u+h)=g_K(u)$ because $T$ has period $h$. The set of expected
maximisers is therefore a union of residues mod $h$. The derivation is
correct.

### 3.2 Lemma 3.2: FAIL as stated, PASS with repairs

The lemma says: if the shifts are fixed in advance, then for every $S,c,a$

$$
\mathbf E X_{c,a}=(14/15)N\cdot\frac1N\sum_i n_{c,a}(u_i),
\qquad X_{c,a}=C[c][a]-NM_hK(V_c,a).
$$

Two defects.

1. At $a=V_c$ the displayed identity is impossible. The proof's per-position
   step $K(S_y,a)=K(V_c,a)+(14/15)\mathbf 1[S_y=a]$ is false when
   $S_y=a=V_c$: it would give $19/20=19/20+14/15$. The step is valid only
   for $a\ne V_c$ (which is the only case the algorithm uses).
2. Even for $a\ne V_c$, the proof treats $V_c$ as fixed, but $V_c$ is the
   empirical majority of the same aligned letters. Conditioning on
   $V_c$ changes the law of those letters, so
   $\mathbf E C[c][a]$ is not $NM_hK(V_c,a)+(14/15)Nn_{c,a}$ with the
   random $V_c$. An exact small counterexample: $L=2$, $h=1$, $N=1$,
   $S=AC$, $a=C$, $V_c$ the majority of the read. Enumerating all noisy
   reads gives $\mathbf E X=11389/13500$, whereas the fixed-shift target is
   $14/15$.

**Repair.** State Lemma 3.2 for $a\ne V_c$ with $V_c=V^*_c$ the true folded
majority of $S$ (or condition the whole argument on the event
$V_c=V^*_c$, which the majority concentration bounds). Then the proof is
correct.

### 3.3 Proposition 3.2: PASS with repairs

With the repaired Lemma 3.2 the rounding argument is valid: if
$|X_{c,a}-(14/15)Nn_{c,a}|<(14/15)N/2$ for every $c$ and $a\ne V_c$, then the
rounded estimates recover all $n_{c,a}$, and the total is
$\#\{x:S_x\ne V_{x\bmod h}\}$.

The Bernstein exponent is, exactly,

$$
\frac{\tau^2}{2(V+\tau/3)}
\ge\frac{(14/15)^2N}{8(M_h+1/3)}
=\frac{49}{450}\frac{N}{M_h}
=\frac{392}{225}\,hs=1.7422\ldots hs,
\qquad \tau=\tfrac{14}{15}\tfrac N2,
$$

using $N=16Ls$. Since $M_h\ge\sqrt{L\ln L}\ge123$, this is at least
$1.73\,hs$. The note prints $0.11\,N/M_h=1.76\,hs$; $0.11>49/450$, so the
printed constant is not proved. The needed comparison
$1.73\,hs\ge u\ln2+\ln(12h)$ still holds on the $L\ge2000$ grid (numeric,
verifier [C]), by a wide margin. The majority event $V_c=V^*_c$ is an
additional event and is not budgeted in the note.

### 3.4 (ALIGN) and (NOBIAS): one exact, one not

**(ALIGN)** is a precise event: for every $L\ge2000$, primitive
$S\in\Sigma^L$, $h\mid L$, $h\le H_{\max}$, reference $T$ of minimal period
$h$, and $N=16Ls$ consensus reads, with probability $\ge1-2^{-u}$ all
empirical maximisers $u_i=r_i+s_i$ are congruent mod $h$. It is **open**;
the near-periodic-final Theorem B alignment-fraction event proves a version
for near-periodic $S$.

**(NOBIAS)** is not a mathematical statement as written:

> "The selection of $s_i$ by $\arg\max$ does not tilt the conditional letter
> law by more than the $2^{-u}$ error budget, i.e. the conditional
> expectation of $X_{c,a}$ given the selected shifts is within the Bernstein
> threshold of the fixed-shift value of Lemma 3.2."

It has no quantifiers over $S,h,c,a$, no probability event, no conditioning
on (ALIGN), and no statement about $V_c$. It cannot be proved or refuted in
this form. A precise version would have to say, on (ALIGN) and with
probability $\ge1-2^{-u}$,

$$
\bigl|\mathbf E[X_{c,a}\mid u_1,\dots,u_N]-(14/15)Nn_{c,a}(u^*)\bigr|
<(14/15)N/4
$$

for every $c$ and $a\ne V^*_c$, plus $V_c=V^*_c$.

### 3.5 Is the reduction valid?

Only in outline. (ALIGN) plus a precise (NOBIAS) plus the majority event
would give the total identity and hence (P-sound) for $|S|=L$; the note's
Lemma 3.5 step (total $1$ determines $[S]$) is correct. What is missing for
a genuine reduction:

1. a union over the divisor $h^*$ actually selected (there are
   $D'\le2\sqrt L$ candidates; the exponent $s=u+\ln L$ has room for a
   $\log L$ union, but the note does not do it);
2. the reference $T$ is random (a medoid of seed reads), not arbitrary;
   (ALIGN) quantifies over all $T$, so this is covered only if (ALIGN) is
   true as stated;
3. conditioning on $V_c=V^*_c$ and a budget for it;
4. an explicit $C_0$: the read budget is at most
   $314Ls+s+16Ls\le331Ls$, so $C_0=331/10^{-8}=3.31\times10^{10}$
   would suffice, with the union constants;
5. a justification that $X-\mathbf E[X\mid\text{shifts}]$ concentrates
   despite the shifts depending on all letters (the note uses independence
   only in the fixed-shift case).

The note proves none of 1-5. It proves the fixed-shift skeleton (Proposition
3.2) and leaves (P-sound) open. That is the honest status.

### 3.6 Proposition 3.3: the flat-score family is not an (ALIGN) instance

The proposition says: let $h\mid L$, $h\ge4$, $M_h\ge8$,
$S=A^{L-2}CG$ with $C,G$ in distinct residues mod $h$, and $T=A^h$. "Then
$T$ has minimal period $h$, and $g_K(u)$ is independent of $u$."

The flatness computation is correct:

$$
g_K(u)=\sum_yK(S_y,A)=(L-2)\frac{19}{20}+\frac{2}{60},
$$

independent of $u$ (the audited verifier checks a different statistic, the
clean-match score $L-2$, at $L=32$, $h=4$; both are constant).

Membership and length are also fine: $S=A^{L-2}CG$ is primitive (a proper
period would have to map the unique $C$ to the unique $G$, forcing
$q\equiv1\pmod L$), so at $h=L$ it is in $\mathcal C_{506}$ (for
$h=L$ the multiset of length-$L$ windows is exactly the rotation multiset).
For $L=2000$, $h=4$, place $C$ at $1998$ and $G$ at $1999$: distinct mod $4$,
$M_h=500\ge8$.

But $T=A^h$ has **minimal cyclic period $1$, not $h$**. (ALIGN) requires a
reference $T$ of minimal period exactly $h$, and the algorithm's
normalisation (§3.1 of the base note) enforces exactly that. So the family
is not an instance of (ALIGN): it shows a flat expected score for a
degenerate reference that the algorithm never uses. It does not show that
(ALIGN) has no margin. Moreover, a flat expectation does not prove that the
empirical maximisers are non-congruent; the note's sentence "if the
tie-breaking spreads the shifts uniformly" is an assumption, not a proof.

**Verdict: FAIL as a failure of (ALIGN); PASS for membership, length and
the flatness computation.** The flatness formula is a correct finite
identity for $T=A^h$, but the reference hypothesis is violated.

### 3.7 (P-sound) status

No wrong verified output of $\mathrm{out}_q$ is exhibited, and no proof is
given. (P-sound) remains **open**, neither proved nor refuted. The note's
claim that it is left open is correct.

## 4. (i) The quotient ambiguity and lag queries

### 4.1 Proposition 4.1: PASS

For $p\mid L$, $h^*=kp\mid L$, $k\ge2$, let $S$ be $p$-periodic off a defect
set $E$ and let $S'$ move one defect $y$ to $y+h^*$. Since $y\equiv y+h^*$
mod $h^*$, every residue class of the fold at $h^*$ has the same multiset of
letters, so $(V,r_{c,a})$ is identical. With $|E|\ge2$ a rotation mapping $S$
to $S'$ would preserve the circular difference multiset of the defect set,
which changes when one point moves.

The explicit family $L=2000$, $p=1$, $W=A$, $E=\{0,500\}$ with $C$ at $0$
and $G$ at $500$, $h^*=2$, is verified exactly in my [E]: both words are
primitive, both folds at $2$ are $(AA;\ C:1,G:1)$, the rotation classes
differ, and the difference multisets are $\{500,1500\}$ and $\{498,1502\}$.
Both have $r=2\le M/4=500$. This is a correct obstruction for any decoder
that sees only the folded profile. (A randomized profile-only decoder errs
on at least one of the two with probability at least $1/2$.)

### 4.2 Proposition 4.3: PASS for the stated model

The model is a decoder with $q$ adaptive **exact lag queries**
$Q_g(a,b)=\#\{x:S_x=a,S_{x+g}=b\}$ to the unknown truth $S$. For the family
with $h^*=2$, defects $\{0,d\}$, $d$ even, the pair-count vector at lag $g$
separates exactly $d\in\{g,L-g\}$ (and nothing at $g=0$); my [F] checks this
exactly at $L=12$. Each query can therefore distinguish at most the two
values in $\{g,L-g\}$, so after $q$ queries at most $2q$ of the $L/2-1$
values can be identified, and the uniform failure probability is at least
$1-2q/(L/2-1)$. The argument is correct for adaptive deterministic decoders
(and gives the usual average bound for randomized ones).

### 4.3 Does this leave (i) open rather than refute linear time?

Yes. The model covers profile-only decoders (4.1) and exact-lag-query
decoders (4.2). An $O(nL)$ algorithm is not restricted to either: it can use
approximate correlations, combinatorial statistics, or other read-based
computations. The note says this explicitly ("this rules out the lag-query
route, not every conceivable $O(nL)$ algorithm") and its exact open
statement (Q) says $O(nL)$ is open while $O(nL\log L)$ is known by exact
convolution. No linear-time lower bound is claimed or proved. The phrase
"information-theoretic obstruction" should be read as restricted to those
models, which the note's later text does.

**Verdict: PASS with that clarification.** (i) remains open.

## 5. (ii) Long periods

Proposition 5.1 is re-derived exactly.

* **Membership.** $L=2000$, $p=500\mid L$, $2p=1000\le L$,
  $W=A^{499}C$ has minimal period $500$, $S=W^4$ with position $0$ changed
  to $G$, so $r=1\le M_p/4=1$. $S$ is primitive: a period $q$ would map the
  four $C$'s to each other, forcing $500\mid q$; then $S_0=G$ would equal
  $S_{500}=A$, contradiction (or reduce to the period $500$ by taking
  $\gcd(q,2000)$). Since $|S|=L$, it is in $\mathcal C_{506}$.
* **Period range.** $p=500>H_{\max}$ exactly: $p^2>L/\ln L$ iff
  $\ln2000>2000/500^2=0.008$, which is elementary ($e^{0.008}<2<2000$).
  Numerically $H_{\max}=16.221$.
* **Failure mechanism.** The divisors $h\mid2000$ with $h<L$, $h\le H_{\max}$
  are $H_{\rm div}=\{1,2,4,5,8,10,16\}$. At each, the five exceptional
  positions (four $C$'s and one $G$) are spread over bins of size
  $M_h=2000/h\ge125$, so the fold is $V=A^h$ with total $5$ (my [G] checks all
  seven). Hence the total-$1$ gate declines at every candidate $h$, and no
  $h$ in the selection range is a multiple of $p$.

The sentence about the seed-template bound ($M_p=4$, per-bin error
$1-1/\gcd(p,h)$ constant order rather than $e^{-cM_p}$) is a heuristic about
a non-seed method, not a proved lower bound; it is correctly not used as one.
The exact open statement (P) is a fair statement of what remains.

**Verdict: PASS for the proposition.**

## 6. What this discharges of $X10'$ and what remains

$X10'$ is the promise obligation with home class
$H_{10}=\{S\in\mathcal C_{506}:|S|=L\}$: (P-complete) on $H_{10}$,
(P-sound) for every $S\in\mathcal C_{506}$ with $|S|\le B$, $B\ge L$, a
fixed $O(nL)$ verifier, and $N_{10}\le c_{10}N^*$.

**Discharged by this note (after the repairs of §2).**

* (P-complete) on $H_q\subset H_{10}$ for every integer $u\ge3$,
  $L\ge2000$, every $B\ge L$, with $N_q=3150\,L(u+\ln L)$ and
  $c_q=3.15\times10^{11}$, using the structural $\mathrm{VERIFY}_u$ of §1.
  This is a genuine Definition-P clause on a subclass, and it removes the
  $s\le16L-3$ range restriction.
* A **conditional** route to (P-sound) for $|S|=L$: the fixed-shift part is
  proved, the residual is (ALIGN) plus an informal (NOBIAS).

**Not discharged.**

* (P-complete) on $H_{10}\setminus H_q$: non-near-periodic truths,
  $p>H_{\max}$ (the family of §5), $r>M/4$, selected total $\ge2$ (the
  quotient of §4), and $L<2000$.
* (P-sound) for $\mathrm{out}_q$ on any class: (ALIGN) is unproved and
  (NOBIAS) is not yet a statement. Proposition 3.3 does not supply a
  counterexample.
* (P-sound) for truths with $|S|>L$ when $B>L$. Definition P quantifies over
  every $B\ge L$; the $|S|=L$ slice is not the whole clause. The audit of
  `alignment-promise-check-506.md` records the same quantifier gap for a
  different $B=L$ verifier.
* The quotient step (i) and the long-period step (ii).

The note's own status line says it does not discharge $X10'$. That is
correct.

## 7. Finite verifier

`python3 docs/research/verify_506_near_periodic_open_pieces_audit.py`
(standard library only; exact arithmetic except lines labelled numeric). It
checks: [A] the base-range violation of the text's $u_0$, the exact read
criterion and Chernoff inequality for the repair $u_0=\min(u,15L-2)$, the $m$
inconsistency, the false chain step, and $c_q$; [B] the two failures of
Lemma 3.2 (at $a=V_c$ and for empirical $V$, by exact enumeration); [C] the
exact Bernstein coefficient $49/450<0.11$ and $392/225<44/25$, and the clean
bound $1.73\,hs\ge u\ln2+\ln(12h)$; [D] that $T=A^h$ has minimal period $1$,
the exact flatness of $g_K$, the primitivity of $S=A^{L-2}CG$, and that the
shipped verifier checks a different (clean-match) statistic; [E] the quotient
family (identical fold, distinct rotation classes, distinct difference
multisets); [F] the lag-query partition; [G] the long-period family
($p>H_{\max}$, primitivity, $H_{\rm div}$, folded total $5$, $r=1$).

Recorded output 2026-12-11:

```
[ok] [A] text's u0 = min(u,16L-3) violates base range u0+lnL <= 16L-3: u0=31997, u0+lnL=32004.601, limit=31997
[ok] [A] repaired u0=min(u,15L-2): exact read criterion (u+u0)(16L-3) <= 3u u0 holds on grid: worst exact ratio 0.7111
[ok] [A] repaired u0: m(u0-2) >= 2(u+1) and u0 >= 317 on grid
[ok] [A] text's m=3ceil(u/u0) is 3 at u=u0, while Lemma 2.1 assumes m=1
[ok] [A] Lemma 2.2 chain fails at u=u0=3 (u0 >= 317 is false)
[ok] [A] chain step L <= u0/16 is false (L=2000, u0=16L-3): u0/16 = 31997/16
[ok] [A] ln L <= L-1 makes u0=15L-2 satisfy u0+lnL <= 16L-3
[ok] [A] c_q = 3150/10^-8 = 3.15e11 exact: 315000000000
[ok] [B] Lemma 3.2 identity fails at a=V_c (K(S,a)=19/20 but K(V,a)+14/15 > 1)
[ok] [B] Lemma 3.2 fails exactly for empirical V (L=2,h=1,N=1,a=C, a != V event possible): E X = 11389/13500, fixed-shift target = 14/15
[ok] [C] exact Bernstein coefficient is 49/450, not 0.11: 49/450
[ok] [C] 16*49/450 = 392/225 = 1.7422... < 1.76
[ok] [C] 1.73 h s >= u ln2 + ln(12h) on grid (numeric)
[ok] [D] T=A^h has minimal cyclic period 1, not h: period(T)=1, h=4
[ok] [D] g_K(u) is constant = (L-2)*19/20 + 2/60 exactly: 28472/15
[ok] [D] S=A^(L-2)CG is primitive (hence in C_506 at h=L)
[ok] [D] C and G lie in distinct residues mod h
[ok] [D] clean-match score is L-2 for every u (a different statistic)
[ok] [E] quotient family: L=2000, S and S' primitive
[ok] [E] quotient family: identical fold at h*=2 (V=AA, C=1, G=1)
[ok] [E] quotient family: [S] != [S']
[ok] [E] quotient family: r=2 <= M/4=500 at p=1
[ok] [E] quotient family: circular difference multisets differ ({500,1500} vs {498,1502})
[ok] [F] lag query at g partitions d exactly as {g,L-g} vs the rest (L=12, g != 0), nothing at g=0
[ok] [G] p=500 > H_max=sqrt(L/ln L) (exact via ln L > L/p^2): H_max=16.221 (numeric)
[ok] [G] long-period S is primitive
[ok] [G] H_div = {1,2,4,5,8,10,16}: [1, 2, 4, 5, 8, 10, 16]
[ok] [G] fold at every h in H_div has V=A^h and total 5: [5, 5, 5, 5, 5, 5, 5]
[ok] [G] r=1 <= M_p/4=1
[ok] [G] M_p=4; per-bin seed error 1-1/gcd(p,h) is constant order whenever gcd(p,h) >= 2 (h=1 is trivially 0): [Fraction(0, 1), Fraction(1, 2), Fraction(3, 4), Fraction(4, 5), Fraction(3, 4), Fraction(9, 10), Fraction(3, 4)]
OK: all near-periodic open-pieces audit checks passed
```

The shipped verifier `verify_506_near_periodic_open_pieces.py` also passes
read-only. Three of its checks test a weaker or different statement than the
note claims: the amplification grid uses $u_0^{\max}=16L-3$ without checking
the base range $u_0+\ln L\le16L-3$; the flat-score block checks clean matches
at $L=32$, not $g_K$ at $L\ge2000$; and the soundness block uses the
unproved coefficient $1.76$ instead of $392/225$. Its rounding block checks
the true-majority fold, not the algorithm's empirical $V$. These are
evidence gaps in the verifier, not false finite claims.

## 8. Limitations of this audit

- I did not re-prove the imported base Theorem C, the sharp lower bound
  $N^*(L,L,\delta)\ge10^{-8}L(t+\ln L)$, or the convolution subroutine; I
  checked the uses and the constants.
- The read-bound and Bernstein-exponent comparisons are exact where stated
  and numeric on a grid where a logarithm is involved; the all-parameter
  arguments are the algebraic ones in §§2-3.
- I did not attempt to prove or refute (ALIGN) or to make (NOBIAS) precise;
  both remain open.
- No statement is made about $B>L$ decoding, a length selector, Lean, or
  milestone completion.

## 9. Ledger

- **Question.** Is the near-periodic open-pieces note correct in
  (1) (P-complete) on $H_q$ for every $u\ge3$ by amplification with
  $N_q=3150L(u+\ln L)$, $c_q=3.15\times10^{11}$ and $O(nL)$ work;
  (2) the reduction of (P-sound) on $|S|=L$ to (ALIGN) and (NOBIAS),
  including the fixed-shift proof and the flat-score family;
  (3) the quotient indistinguishability and lag-query obstruction, and
  whether they leave (i) open; (4) the long-period family of (ii); and
  (5) what it discharges of $X10'$?
- **Result.** (1) PASS with repairs: the text's $u_0=\min(u,16L-3)$ is
  outside the base range by $\ln L$; $u_0=\min(u,15L-2)$ repairs it with the
  same $N_q$ and $c_q$; the $m$ convention and the $u_0\ge317$ step are
  corrected in the amplification branch. (2) Lemma 3.1 PASS; Lemma 3.2 FAIL
  as stated (only $a\ne V_c$; empirical $V$ must be conditioned) and PASS
  repaired; Proposition 3.2 PASS with exponent $49/450=1.7422\,hs$, not
  $1.76$; (ALIGN) is exact but open, (NOBIAS) is not a precise statement;
  the reduction needs a divisor union, a $V$ event and an explicit $C_0$;
  Proposition 3.3 FAIL as a failure of (ALIGN), since $T=A^h$ has minimal
  period $1$. (3) PASS with the clarification that Propositions 4.1/4.3
  cover profile-only and exact-lag-query decoders; (i) remains open and no
  linear-time lower bound is claimed. (4) PASS: the family is in the class,
  $p=500>H_{\max}$, and every $h\in H_{\rm div}$ folds to total $5$, so the
  front end declines; the seed sentence is heuristic. (5) It discharges
  (P-complete) only on $H_q$, and gives only a conditional (P-sound) route
  for $|S|=L$; $X10'$ remains open, as the note says.
- **Epistemic class.** Independent audit of an analytical research note:
  proof re-derivation, exact finite arithmetic, and interface/quantifier
  reconciliation. No Lean, no new estimator, no lower bound, no milestone.
- **Assumptions.** The #506 benchmark and scope lock; exactly
  $\varepsilon=1/20$; primitive circular truth; $h=B=L$ for the audited
  claims; Definition P with Definition V; the audited sources at their
  corrected statements, including the sharp $B=L$ lower bound.
- **Evidence.** `near-periodic-open-pieces-506.md` and its verifier at
  `5216e5df`; the context notes and audits listed in the header; the
  re-derived arguments in §§1-6; the independent verifier output in §7.
- **Failed approaches.** In the audited note: taking $u_0=16L-3$ as a base
  exponent; treating $m=3\lceil u/u_0\rceil$ and $m=1$ as the same
  convention; Lemma 3.2 with the empirical $V$ as if it were fixed; the
  $1.76$ Bernstein coefficient; the flat-score family with $T=A^h$ as an
  (ALIGN) instance. In this audit: my first amplification check used the
  tight $u_0$ with a floating $\ln L$ and no range test; it was replaced by
  the exact $u_0=15L-2$ criterion. My first long-period seed check wrongly
  demanded a positive error at $h=1$; it now checks $\gcd(p,h)\ge2$.
- **Recommended next packet.** (i) Prove or refute (ALIGN) for the actual
  normalised reference of $\mathrm{out}_q$, or exhibit a wrong verified
  output at a scaled-down $L$; (ii) make (NOBIAS) a precise statement and
  prove it by a leave-one-out/martingale argument, or refute it; (iii) an
  $O(nL)$ quotient step or a word-RAM lower bound for all-lag correlation;
  (iv) a non-seed reference method for $p>H_{\max}$; (v) extend (P-sound)
  to $|S|>L$ for $B>L$.
- **Branch and commit.** `research/506-s49-npaudit-20261211`; this note and
  `verify_506_near_periodic_open_pieces_audit.py` are committed on it (see
  `git log -1` on the branch).
