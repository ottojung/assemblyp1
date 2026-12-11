# Independent audit of the linear-time $B=L$ decoder note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-bd3audit-20261211`. The audited packet is
`docs/research/linear-time-full-read-decoder-506.md` together with
`docs/research/verify_506_s49_bldecode3.py` at commit `6a2418e` of
`origin/research/506-s49-bldecode3-20261211`. The audited branch was not
edited. This is an audit of a research note: it settles no milestone, makes
no Lean claim, and changes no goal.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; exactly 5% symmetric substitution). The scope
lock is the one stated there: primitive circular truths of unknown length
$h\ge L\ge2$ with singleton own-length spectrum fibre, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, the estimator
receiving neither $h$ nor $B$. This audit stays on the $B=L$ branch
($h=L$), which is the branch the note treats.

Companion bounded verifier:
[`verify_506_s49_bd3audit.py`](verify_506_s49_bd3audit.py) (standard
library only; exact `Fraction`/integer arithmetic except where a line is
labelled numeric). Recorded output is in §7.

## 0. Summary of verdicts

| # | Claim | Verdict |
|---|---|---|
| A1 | Cyclic $k$-mer counts from noisy reads in $O(L)$ per read, $O(nL)$ total, treating each read as circular at $h=L$ | **PASS** |
| A2 | Separable inverse channel; rounded counts exact on the good event | **PASS** |
| A3 | Bernstein constant $8C_B=13296.36\ldots\le14000$ and $n=14000L(t+\ln L)$ | **PASS** |
| A4 | Worst-case $O(nL)$ word-RAM time and $O(L)$ words of space | **PASS** |
| A5 | Every primitive truth with $L\le9$ decoded in $O(nL)$ time | **PASS** |
| B1 | Block family: primitive, distinct rotation classes, equal cyclic $k$-mer spectra; $k=9$, $L=30$ instance | **PASS** |
| B2 | No fixed-width $k$-mer spectrum is uniform on the $B=L$ class | **PASS** (obstruction to a method, not a general lower bound) |
| C1 | Fixed-placement pair counts in $O(nL)$ time at $O(L^2(t+\log L))$ reads | **PASS with stated repairs** ($d=0$; union bound) |
| C2 | At the sharp count the pair estimate cannot meet the $1/2$ tolerance | **PASS with a stated repair** ($2.001$ is an upper bound, not the exact value) |
| C3 | Sharp pair front end costs $O(nL\log L)$ | **PASS** as an upper bound |
| C4 | $O(nL)$ impossibility under the convolution conjecture | **Labelled conjecture**; the stated implication is not proved (repair) |
| D1 | §5.3 inversion-cost accounting | **PASS with stated repairs** ($\Omega(L^9)$; integral-phase wording) |
| E1 | Conjectures marked; failed constructions not presented as obstructions | **PASS with the C4 repair** |

The central $k$-mer decoder claims (A), the block obstruction (B) and the
fixed-placement pair front end (C1) are correct after the listed minor
repairs. Nothing in this note proves an $O(nL)$ decoder for every primitive
truth, and this audit does not either.

## 1. Method

- Read the audited note and its verifier at `6a2418e`, and the accepted
  context notes: [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
  with its audit [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md),
  [pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md),
  [pair-class-decoder-506.md](pair-class-decoder-506.md) and
  [session49-decoder-pinning-audit-506.md](session49-decoder-pinning-audit-506.md)
  (§6 corrected statements).
- Re-derived every claim by hand from the definitions: the circular-read
  $k$-mer law, the tensor inverse channel, the Bernstein count, the
  de Bruijn/Euler reconstruction, the block family, the fixed-placement
  pair moment and its variance, the union bound, and the cost claims.
- Wrote a fresh finite verifier (not importing the audited one) for the
  exact algebra and the finite instances: constants, sliding-window
  recurrence, inverse channel, singleton fibre, noisy round trip, block
  family through $k=12$, Eulerian rigidity, pair moments including the
  $d=0$ case, the union bound, the sharp-count standard error, and the FFT
  correlation identity.
- Labels: **proof** (written argument re-derived here), **verified finite**
  (exact bounded computation, evidence only), **numeric** (floating
  point), **conjecture** (no proof).

## 2. Claim A: the $O(nL)$ $k$-mer decoder

### 2.1 Forming $k$-mer counts from noisy reads

At $h=L$ a read is $Y=S_{x+R}$ with $R$ uniform, then independent noise on
each coordinate. As a circular word, $Y$ has $L$ length-$k$ windows, and
window $x$ is a noisy copy of the cyclic $k$-mer $S_{R+x}\cdots S_{R+x+k-1}$.
Therefore, for one read,

$$
\mathbf E\sum_{x\in\mathbf Z_L}\mathbf 1[Y_x\cdots Y_{x+k-1}=y]
=\sum_c D_c(S)\prod_{i=1}^kK(c_i,y_i),
$$

with $D_c$ the cyclic $k$-mer multiplicity of $S$. This is the only use of
$h=L$: the read is the whole circle, so all $L$ windows are available and
the circular scan is legitimate. I checked the sliding-window recurrence
${\rm code}_{x+1}=4({\rm code}_x-d_x4^{k-1})+d_{x+k}$ against direct
base-4 encoding for $L=2,\dots,40$ and $k\le\min(9,L)$ (verified finite).
The per-read cost is $O(L)$; total $O(nL)$.

### 2.2 Inverse channel and exactness

Since $K$ is a tensor product, $P^{-1}=M^{\otimes k}$ with
$M=K^{-1}$. With $\widetilde M=56M$ the integer matrix (59 on the diagonal,
$-1$ off it),

$$
\widehat D_c=\frac1n\sum_yN_y\prod_i\widetilde M(c_i,y_i)\Big/56^k,
\qquad
\mathbf E\widehat D_c=D_c .
$$

The tensor passes cost $O(k4^{k+1})$ integer operations. The intermediate
bound $nL\,59^k4^k$ is valid (the actual per-pass growth factor is
$59+3=62\le59\cdot4$), and it has $O(\log n)$ bits because $nL\le n^2$ and
$k\le9$; hence $O(1)$ words. I checked $MT^{\otimes k}K^{\otimes k}=56^kI$
exactly on every basis pattern for $k=1,\dots,4$ (verified finite).

The exactness imports (C) of the yardstick note: all order-$\le9$ one-hot
counts at distinct offsets are exact with probability $\ge1-\delta$ at
$n\ge14000L(t+\ln L)$. The $k$-mer queries have offsets $(0,\dots,k-1)$,
which are distinct because $k\le L$, and only $4^k\le4^9$ patterns, a
subset of (C)'s query set. On that event each $\widehat D_c$ is within
$1/2$ of the integer $D_c$, so rounding is exact. **PASS.**

### 2.3 The Bernstein constant

The yardstick chain is
$\operatorname{Var}(T)\le V_9/L$, $|T|\le B_1$, $V_9=81\alpha^{18}$,
$B_1=\alpha^9$, $C_B=8V_9+\tfrac83B_1$, and
$\ln(2Q)+t\ln2\le15.5+0.7t+8\ln L\le8(t+\ln L)$ for $t\ge3$. I recomputed
exactly

$$
8C_B=5184\alpha^{18}+\frac{64}{3}\alpha^9
=13296.356922\ldots\le14000,
\qquad\alpha=\frac{59}{56}.
$$

The chain closes with margin $703.64$. **PASS** (this is the audited
yardstick constant, re-derived).

### 2.4 Word-RAM cost

Reading $n$ words of length $L$ is $O(nL)$; the front end is $O(nL)$; the
inverse channel and rounding are $O(k4^{k+1})=O(1)$; the reconstruction is
$O(L+4^9)$. Space is $O(L)$ for the read plus $O(4^k)=O(1)$ counters. The
time is worst case over reads and includes preprocessing. **PASS.**

### 2.5 Reconstruction and the $L\le9$ claim

For $L\le9$ we have $k=L$, and $D_c$ is exactly $1$ on the $L$ rotations of
a primitive $S$ and $0$ elsewhere; any $c$ with $D_c>0$ is a
representative. For $L>9$, $k=9$, Hierholzer on the de Bruijn multigraph
produces a word with the same cyclic $9$-mer spectrum, and $9$-mer
rigidity identifies its class. The rigidity promise is not tested at
runtime, as the note says.

The $L\le9$ statement is complete: $k=L$, so the $L$-mer spectrum is the
rotation multiset, and Lemma 1.1 of the yardstick note (singleton
own-length fibre) makes the class unique. I verified Lemma 1.1
exhaustively for all DNA words with $L\le8$ (verified finite; the one-line
proof covers every $L$), and ran the full noisy round trip at
$n=14000L(t+\ln L)$ for $L=2,\dots,5$ with fixed seeds (verified finite,
evidence only). **PASS.**

## 3. Claim B: the block family

Fix $k\ge1$, $L=3k+3$, and over four distinct letters

$$
S=A^kBA^kCA^kD,\qquad S'=A^kBA^kDA^kC .
$$

- **Primitivity.** $B,C,D$ occur once each. A repetition factor $q$
  (i.e. $S=W^{L/q}$) divides every letter count, hence divides $1$, so
  $q=L$. Same for $S'$.
- **Distinct rotation classes.** A rotation preserves the cyclic order of
  the three distinct letters: $B\to C\to D$ in $S$, $B\to D\to C$ in $S'$.
- **Spectrum equality.** Consecutive block letters are $k+1$ apart, so a
  length-$k$ window contains at most one of $B,C,D$. The $k$-mers are
  $A^k$ (multiplicity $L-3k=3$) and $A^jXA^{k-1-j}$ for
  $X\in\{B,C,D\}$, $0\le j<k$, each once per occurrence of $X$. This
  multiset depends only on the set $\{B,C,D\}$.
- **Class membership.** At $h=L$ the singleton own-length $L$-spectrum
  fibre is automatic (Lemma 1.1), so both words lie in the #506 class.

I checked all of this independently for $k=1,\dots,12$, including
$k=9$, $L=30$ (verified finite). The conclusion is an obstruction to
estimators that see only a fixed-width $k$-mer spectrum: $S$ and $S'$ have
the same spectrum law, so such an estimator cannot be correct on both.
It is **not** a lower bound for pair-based or full-read methods, and the
note says so. **PASS.**

## 4. Claim C: pair data and the failure points of linear time

### 4.1 Fixed-placement pair statistic: $d=0$ is a real defect

For $d\ne0$ the derivation is correct. Given clean letters $u,v$ at the
two distinct positions, $Y_0,Y_d$ are independent, and with
$q_{cu}=\sum_yK(u,y)M(c,y)^2$,

$$
\mathbf EX_{d,a,b}=\frac{Q_d(a,b)}L,
\qquad
\operatorname{Var}X_{d,a,b}=q_{au}q_{bv}-\mathbf 1[u=a]\mathbf 1[v=b],
$$

and every case is strictly positive. I checked both identities exactly by
enumerating the read law for the all-$A$ truth at $L=5$, $d=1$, all
$(a,b)$ (verified finite).

**Repair 1 ($d=0$).** For $d=0$ the two queried positions coincide, so
$Y_0=Y_d$ and the independence used above fails. The statistic is
**biased** for $Q_0$: at the all-$A$ truth,

$$
\mathbf E[M(A,Y_0)M(C,Y_0)]=-\frac{57}{3136}
\quad\text{while}\quad
\frac{Q_0(A,C)}L=0 .
$$

The literal "all $16L$ labelled pair counts" is therefore false as
printed. The repair is immediate: $Q_0(a,b)=\mathbf 1[a=b]\,n_a$ is the
letter count, estimable without bias by $M(a,Y_0)$ (or by the naive
count), at the same $O(nL)$ time and the same sample scale. All $d\ne0$
claims stand.

### 4.2 The union bound

The text says each of the $16L$ queries is run at failure
$2^{-(t+5)}$; the union over $16L$ queries then does not give
$2^{-t}$. The displayed sample count nevertheless suffices: with
$n=8\alpha^4L^2(t+\log_2(32L))$ the Hoeffding exponent is
$X=t+5+\log_2L$, so

$$
16L\cdot2e^{-X}
=32L^{1-1/\ln2}e^{-t-5}
\le 32\cdot2^{1-1/\ln2}e^{-t-5}
\le 2^{-t}
$$

for $t\ge3$ (numeric check; the bound is about $0.008$ at $t=3$). So
**Repair 2** is to state the per-query failure as
$2e^{-(t+5+\log_2L)}$ (or to prove the total bound directly) rather than
$2^{-(t+5)}$. The sample count $O(L^2(t+\log L))$, the time $O(nL)$ and
the exact rounding all survive. **PASS with repairs 1–2.**

### 4.3 The sharp-count standard error

At $n=14000L(t+\ln L)$, for the all-$A$ truth and the $(A,A)$ statistic,
$\operatorname{Var}=1101753/9834496\approx0.1120$ and

$$
\text{stderr}^2(Q_d)=\frac{L^2\operatorname{Var}}{n}
=\frac{L\operatorname{Var}}{14000(t+\ln L)} .
$$

The verifier's $2.001$ is computed with $n=14000L\cdot4$, a lower bound on
$n$; it is an **upper** bound on the true $\text{stderr}^2$, not "its
square" at the sharp count. At $L=10^6$ with $\ln L<14$ (as $e^{14}>10^6$),
the exact rational bound gives

$$
0.471\ldots\le\text{stderr}^2\le2.001\ldots,
\qquad\text{actual}\approx0.476 .
$$

So the conclusion "cannot meet the $1/2$ tolerance" is correct at
$L=10^6$ and for large $L$, but the displayed $2.001$ needs the repair
that it is a conservative upper bound. **PASS with repair 3.**

### 4.4 The sharp pair front end

The upper bound is correct: all $16$ cyclic cross-correlations of the four
letter indicator sequences, for all lags, are computed by FFT in
$O(L\log L)$ per read, $O(nL\log L)$ total (I checked the correlation
identity numerically at $L=8$). This is the audited pair step of the
pair-class note. As an upper bound, **PASS**.

The conditional statement is the weak point:

- An $O(L)$-time general convolution algorithm would give an $O(L)$
  all-lag correlation algorithm. The converse reduction is not given.
- Hence the standard convolution conjecture does **not** formally imply
  that the all-lag pair step cannot run in $O(nL)$: the pair step is a
  restricted correlation of four indicator sequences, not general
  convolution.

**Repair 4.** The note already labels this a conjecture in most places;
the sentence "the all-lag pair step cannot run in $O(nL)$ time" should be
restated as "no $O(L)$ algorithm is known; under the convolution
conjecture the FFT route cannot be improved to $O(L)$, which does not rule
out a special-purpose algorithm". The note's own limitation ("this is a
conjecture, not a proved lower bound") is accurate; the §5.2 wording is
stronger than the argument.

## 5. Conjectures, failed constructions and cost accounting

The note is careful in most places: the convolution statement is labelled
a conjecture, Theorem B is explicitly an obstruction to the spectrum
route, and §5.3 ends with "No $O(nL)$ inversion is proved". Three wording
repairs are needed so that method costs are not read as lower bounds:

1. **§5.3, $\Omega(L^9)$.** The number of cocycle products is
   $\sum_{d\ \text{supported}} d$, not $\Omega(L)$: unsupported divisor
   steps contribute nothing. The sum can be as small as $\max d$; for
   instance if only orders $3$ and $4$ are supported at $L=12$ it is $7$.
   The naive extraction cost is $\sum_{\text{products}}L^{\ell-1}$ with
   product length $\ell\le9$, hence at most
   $L^8\sum_{d\ \text{supported}}d\le L^8\sigma(L)$; an $\Omega(L^9)$
   bound needs the supported orders to sum to $\Omega(L)$ and the
   products to have length of order $9$, which is not proved.
2. **§5.3, integral-phase lister.** The proved
   $2^{\tau(L)}L^{\tau(L)/2}$ is a bound on the candidate/class count,
   not on the backtracking node count $V$; the lister's per-candidate cost
   $O(L^2\phi(L)^2)$ should be kept separate.
3. **§5.3, "sequential reconstruction $O(nL)$ per decision".** This is a
   cost of one natural method (one fresh moment query over all reads per
   letter), not a lower bound; the text says "natural inversion costs",
   which is the right label, and the summary table's "open" is accurate.

With these repairs, no failed construction is presented as an obstruction
proof. **PASS with repairs.**

## 6. What the note proves and what it does not

The note's §6 table is accurate after the repairs: the $k$-mer front end,
the $L\le9$ decoder, the rigid-subclass decoder, the fixed-width
obstruction and the fixed-placement pair front end are proved; the sharp
pair step is $O(nL\log L)$; the $O(nL)$ lower bound is a conjecture; an
$O(nL)$ decoder for every primitive truth is open. The note does not
claim milestone completion, a selector, $B>L$, or a general lower bound.

## 7. Finite verifier

`python3 docs/research/verify_506_s49_bd3audit.py` (standard library
only). It checks: the exact Bernstein constant and query chain; the
sliding-window recurrence for $L\le40$, $k\le9$; the tensor inverse
channel on all basis patterns for $k\le4$; the singleton own-length fibre
exhaustively for all DNA words $L\le8$; the noisy round trip at
$n=14000L(t+\ln L)$ for $L=2,\dots,5$; the block family for
$k=1,\dots,12$ (including $k=9$, $L=30$); Eulerian rigidity examples;
the fixed-placement pair mean/variance for $d\ne0$ and the $d=0$ bias; the
pair union bound; the sharp-count standard-error interval at $L=10^6$;
and the FFT correlation identity. Recorded output 2026-12-11:

```
[ok] Bernstein constant: 8*C_B=13296.36 <= 14000 exact; query/rounding chains exact
[ok] sliding-window recurrence reproduces every cyclic k-mer code, L=2..40, k<=9
[ok] separable inverse channel MT^tensor K^tensor = 56^k I on all basis patterns, k=1..4
[ok] singleton own-length fibre: grouping all DNA words by L-mer multiset gives exactly the rotation class, L<=8
[ok] noisy end-to-end: rounded inverse-channel L-mer counts recover [S] at n=14000L(t+lnL), L=2..5 (fixed seeds)
[ok] block family k=1..12: primitive, distinct rotation classes, equal cyclic k-mer spectra (k=9,L=30 pair data differ)
[ok] Eulerian enumeration: k=9 examples L=10 and A^(L-1)C, L=10..12, are rigid
[ok] fixed-placement pair statistic: unbiased and exact variance for d!=0; d=0 is biased (E=-57/3136 vs Q_0/L=0)
[ok] pair union bound: n=8 alpha^4 L^2 (t+log2(32L)) makes all 16L queries exact with failure <= 2^-t (numeric)
[ok] sharp-count Q stderr^2 at L=10^6 lies in [0.471,2.001] > 1/4 (the shipped 2.001 is the upper end from n>=4*14000L, not the exact value)
[ok] pair front end: inverse DFT of conj(F_a)F_b equals the 16 cyclic indicator correlations (numeric, L=8)
OK: all bd3audit checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs.

## 8. Limitations of this audit

- I did not re-prove the imported yardstick (C), the audited pair step, or
  the standard Bernstein/Fano/CRT ingredients; I re-derived the uses made
  of them and checked the constants.
- The finite checks are evidence, not proof; no Lean formalization was
  attempted.
- No statement is made about $B>L$, about a length selector, about the
  double-strand read model, or about milestone completion.

## 9. Ledger

- **Question.** Is the linear-time $B=L$ decoder note correct: (A) the
  $O(nL)$ $k$-mer decoder for $k$-mer-rigid truths at
  $n=\lceil14000L(t+\ln L)\rceil$ including the Bernstein constant, the
  word-RAM cost and the $L\le9$ coverage; (B) the block family as a
  fixed-width spectrum obstruction; (C) fixed-placement pair counts in
  $O(nL)$ time at $O(L^2(t+\log L))$ reads and the sharp pair front end?
- **Result.** Yes for (A), (B), and (C) after four stated repairs:
  the $d=0$ pair statistic is biased (handle it separately), the pair
  union-bound failure budget needs $2^{-(t+5+\log_2L)}$ (the displayed
  sample count already suffices), the $2.001$ standard-error figure is an
  upper bound rather than the exact sharp-count value (the rigorous
  enclosure at $L=10^6$ is $[0.471,2.001]$, actual $\approx0.476$, all
  above $1/4$), and the convolution-conjecture obstruction is one-way (no
  reduction from convolution to the indicator correlation problem). Two
  §5.3 cost statements also need the repairs of §5.
- **Epistemic class.** Analytical audit of a research note (proof
  re-derivation) with exact bounded computations as supplementary
  evidence; no Lean, no formalization.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  $h=B=L$; primitive circular truth; $n$ iid uniform-start oriented
  single-strand reads; word-RAM with $\Omega(\log n)$-bit words; standard
  Bernstein/Fano/CRT named.
- **Evidence.** Re-derived proofs in §§2–5; exact constants; the
  companion verifier's exact checks and bounded searches in §7.
- **Failed approaches.** The audited note's $d=0$ pair claim fails as
  printed (repaired above); no other claimed proof failed. The audit's
  own first reading of the $d=0$ statistic accepted the printed variance
  formula; the exact read-law enumeration refuted it. The $2.001$ figure
  was first read as exact; the verifier's $n=4\cdot14000L$ stand-in shows
  it is an upper bound.
- **Recommended next packet.** Either (i) an $O(L)$-time all-lag
  correlation algorithm for four-letter indicator sequences (or a proof
  that the restricted problem is as hard as convolution), or (ii) a
  polynomial-size candidate list from pair data with $O(1)$ separating
  tests, or (iii) an extension of rigidity by combining the $9$-mer
  spectrum with $O(1)$ gapped moments. Formalizing the $L\le9$ decoder in
  Lean would also test the constant-size regime end to end.
- **Branch and commit.**
  `research/506-s49-bd3audit-20261211`; this note and
  `verify_506_s49_bd3audit.py` at the commit shown by `git log -1` on the
  branch.
