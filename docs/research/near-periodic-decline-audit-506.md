# Independent audit of the near-periodic decline note (#506, milestone 2, B = L slice, h = L)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-npsaudit-20261211`, based on `origin/optimal-noisy` at
`914a27e`. The auditor wrote neither the audited note nor its verifier. The
audited packet is `near-periodic-decline-506.md` together with
`verify_506_near_periodic_decline.py` at commit `c7294279` of
`origin/research/506-s49-npsteps-20261211`; the audited branch was not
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
[near-periodic-align-506.md](near-periodic-align-506.md) with
[near-periodic-align-audit-506.md](near-periodic-align-audit-506.md)
(Theorems 3.1, 4.1, Proposition 5.1, steps R1-R4, the read ceiling
$331Ls+2\sqrt L+2$, the failed printed telescoping chain and the rigorous
repair $11611/45672$);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) with
[near-periodic-open-pieces-audit-506.md](near-periodic-open-pieces-audit-506.md);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(the `out_q` specification of section 4.1, Lemma 3.5, the home class
$H_q$);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) with
[near-periodic-full-read-audit-506.md](near-periodic-full-read-audit-506.md)
(the $h=L$ full-rotation read law);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P and
V, $X10'$, Remark 3.3'').

Companion bounded verifier:
[verify_506_near_periodic_decline_audit.py](verify_506_near_periodic_decline_audit.py)
(standard library only; exact integer and `Fraction` arithmetic except the
two lines labelled numeric). It was written from the read law and the
audited note's displayed formulas; it imports neither the audited verifier
nor any other shipped verifier. Recorded output is in section 9.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point, evidence only),
**imported** (proved in an accepted note), **open**, **conjecture**.

## 0. Summary of verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Constant `5017/11880`: corrected $\{\Delta\ge0\}$ expansion, Fourier $p_0\ge c_0$, $p_1$ recursion, combined threshold | **PASS with repairs** (the displayed bound is valid; the text's "dropping $j=-1$" sentence contradicts the displayed $6784$; the constant is certified) |
| 2 | Decline theorem under (H-GAP) by leave-block-out; read ceiling; probability; $O(nL)$; no hidden ALIGN/NOBIAS/selection/V | **PASS with repairs** (proof correct; the toolbox range wording, the general-$\gamma$ target phrasing and the inherited read-ceiling case split need repairs; none changes the theorem) |
| 3 | Which truths satisfy (H-GAP); "R3 closed", "R1 far-field closed"; the flat instance declines at every $h\in H_{\rm div}$ | **PASS** (with the note's own qualification that the marginal band stays open) |
| 4 | (H-GAP) compatible with (P-sound) for every truth; honest open list | **PASS** (the theorem is home-class free; (H-GAP) is compatible but not universal, and the note does not claim otherwise) |
| 5 | The verifier: runs, checks meaningful, exact blocks exact, Monte Carlo corroboration only | **PASS with repairs** ([F] uses floating point while labelled exact; no block tests the expansion identity; MC correctly labelled and unused) |
| 6 | Merge safety into the current `origin/optimal-noisy` tip; no `Merge pull request` commits | **PASS** (single commit on the tip; clean `--no-ff` merge; only two docs files) |

## 1. What is audited

The audited note works at $h=B=L$, $\varepsilon=1/20$,
$K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$), with
$t=\log_2(1/\delta)$, $u=\lceil\max(3,t)\rceil$, $s=u+\ln L$,
$H_{\max}=\sqrt{L/\ln L}$, $H_{\rm div}=\{h:h\mid L,\ h<L,\ h\le H_{\max}\}$,
$D'=|H_{\rm div}|\le2\sqrt L$, $M_h=L/h$, and the $h=L$ full-rotation read
law. It states three groups of results: a re-certification of the
`5017/11880` constant of the align note's Theorem 4.1 (audited section 2), a
realised-parameter decline theorem for `out_q` under an explicit
uniform-gap hypothesis (audited section 3), and the flat-instance corollary
(audited section 3.2). I re-derived each group below. I did not re-prove the
imported base branch, the sharp $B=L$ lower bound
$N^*(L,L,\delta)\ge10^{-8}L(t+\ln L)$, the `out_q` gates or the
composition interface; I checked their uses and constants.

## 2. Item 1: certification of the constant `5017/11880`

### 2.1 The corrected expansion

From the read law, the joint law of $(B_k,Z_k)$ for one $A$-clean and one
$C$-clean even position is
$$(0,0):\tfrac1{900},\quad(0,1):\tfrac{29}{900},\quad(0,2):\tfrac{19}{1200},
\quad(1,-1):\tfrac{29}{900},\quad(1,0):\tfrac{65}{72},\quad
(2,-2):\tfrac{19}{1200},$$
so $E B_k=29/30$, $P(Z=0)=1627/1800$, $P(Z=\pm1)=29/900$,
$P(Z=\pm2)=19/1200$, $E Z^2=43/225$, and
$$\mathrm{Cov}(B_k,{\bf1}[Z_k\ge z])=0,-\tfrac{589}{36000},
-\tfrac{1883}{108000},-\tfrac{5017}{108000},-\tfrac{551}{36000}$$
for $z=-2,-1,0,1,2$. All five values were recomputed by me (verifier [A]).

With $W_k$ independent of $(B_k,Z_k)$, the identity
$$\mathrm{Cov}(B_k,{\bf1}[\Delta\ge0])
=\sum_{j=-2}^{2}\mathrm{Cov}(B_k,{\bf1}[Z_k\ge j])\,\Pr[W_k=-j]$$
is exact: $E[{\bf1}[\Delta\ge0]\mid Z_k=z]=g(z)$ with
$g(z)=\sum_m{\bf1}[z\ge-m]p_{W_k}(m)$, and covariance is linear in $g$. I
checked it exactly for analogues with $2,3,4,5$ pairs by full enumeration
of the law of $W$ (verifier [B]), not by trusting the audited script.

Every retained covariance is $\le0$ and every $\Pr[W=-j]\ge0$. Keeping
$j=-2$ (zero), $j=-1$, $j=0$, $j=1$ and dropping only $j=+2$ gives
$$\mathrm{Cov}\le-\frac{1883\,p_0(W_k)+6784\,p_1(W_k)}{108000},\qquad
6784=5017+3\cdot589,$$
which is the displayed inequality (symmetry gives
$\Pr[W=\pm1]=p_1$). The text says it "drops the non-positive $j=-1$ term";
with that term dropped the numerator would be $5017$, not $6784$. The
displayed (stronger) form is the valid one, so this is a textual repair,
not an error in the chain. The weaker $5017$ variant is also valid.

### 2.2 The Fourier bounds

$\varphi_{W_k}=\varphi_Z^k\ge(1-ct^2)^k\ge(1-ct^2)^{999}$ on $|t|\le a=1/10$
with $c=43/450$, and the alternating binomial bound holds because
$T_{j+1}/T_j=(999-j)x/(j+1)\le996x/4=3569/15000<1$ for $x=ct^2\le43/45000$.
Fourier inversion restricted to a nonnegative characteristic function gives
$$p_0(W_k)\ge\frac1{2\pi}\int_{-a}^{a}(T_0-T_1+T_2-T_3)\,dt
=\frac{I}{2\pi}\ge\frac{10I}{63},$$
with $I=8740928053223/59062500000000=0.1479945\ldots$ and
$c_0=10I/63=8740928053223/372093750000000=0.0234912\ldots$; I recomputed
both rationals exactly (verifier [C]) and they agree with the note's
displayed values.

The recursion $p_1(W_n)\ge p_0(W_{n-1})q_1+p_1(W_{n-1})q_0$ is valid
(all omitted terms are nonnegative), and unrolling with
$q_1/(1-q_0)=58/173$ gives
$p_1(W_{999})\ge c_0(58/173)(1-q_0^{999})$. The bound
$q_0^{999}\le2^{-100}$ is exact ($q_0=1627/1800$, checked as
$1627^{999}2^{100}\le1800^{999}$; verifier [C]).

### 2.3 The threshold

$$1883c_0+6784c_0\tfrac{58}{173}(1-2^{-100})=97.6624\ldots
\ge\tfrac{5017}{55}=91.2182\ldots$$
exactly (verifier [C]). Hence the per-read conditional bias has magnitude
at least
$500\cdot\tfrac{5017}{55}\cdot\tfrac1{108000}=\tfrac{5017}{11880}
=0.4223\ldots>7/30$, which is the original constant. The printed
telescoping chain of the align note remains invalid (it is the
$\{\Delta>0\}$ expansion), and the audited note says so; the constant now
has a correct proof. **Verdict: PASS with repairs** (repair the "dropping
$j=-1$" sentence).

## 3. Item 2: the decline theorem under (H-GAP)

### 3.1 Statement and proof

The statement is: under (H-GAP-$\gamma$) at realised $h^*$, with
$g=M(3/4-f^*-1/60)-\tfrac32\sqrt{M\ln(4h^*)/2}>0$,
$$\Pr[\text{`out\_q` passes the top gate}\mid h^*,T]\le e^{-2N(g/M)^2}.$$
I re-derived the proof. Given the disjoint selection and seed blocks, the
consensus reads are iid, $T$ is fixed, and each read's bin-$c$ top-letter
count $C_i\in[0,M]$ is a function of that read only. For any shift $s_i$,
$E[\text{count}_a]=M/60+\tfrac{14}{15}n_{c,a}(\kappa)\le M/60+f^*M$; the
maximum over the $4h^*$ pairs $(a,s)$ costs
$\tfrac32\sqrt{M\ln(4h^*)/2}$ by Hoeffding plus the union bound. Then
$\Pr[\sum_iC_i\ge\tfrac34MN]\le e^{-2N(g/M)^2}$ by Hoeffding for
$[0,M]$-valued independent summands. Passing the top gate implies
$\sum_iC_i\ge\max_a\sum_iC[i][a]\ge\tfrac34MN$ for the distinguished bin,
so the event is contained.

For a tied bin $f^*\le1/2$: $g/M\ge\tfrac14-\tfrac1{60}-\tfrac15=\tfrac1{30}$,
and the uniform bracket $\ln(4h^*)/(2M)\le423/23800$ gives
$\mathrm{tilt}\le M/5$. Then
$e^{-N/450}\le2^{-u}/C_0\le\delta/C_0$ from
$N\ge16L(u+\ln L)$, $u\ge3$, $L\ge2000$, $C_0=331\times10^8$.

### 3.2 No hidden ALIGN/NOBIAS/selection/V assumption

I checked each: no (ALIGN) (no class congruence is used); no (NOBIAS) (no
conditional-mean identity is used); no selection assumption (the max over
$4h^*$ shifts covers every per-read rule, and only the selection/seed
blocks are conditioned on, which are disjoint from consensus); no $V$
conditioning (the empirical top count is bounded directly, without the
event $V_c=V_c^*$). The proof also does not use $S\in H_q$; it is uniform
over all truths. This agrees with the note's claim.

### 3.3 Repairs

1. The toolbox in section 1 states the finite-max lemma for sums of
   $M$ independent centred "$[-1,1]$-range" variables with constant
   $3/2$ and $\sqrt{M\ln K/2}$. The constant matches range *width* $1$
   (i.e. $[0,1]$ variables), not $[-1,1]$ (width $2$, which gives
   $\tfrac32\sqrt{2M\ln K}$). In the application the summands are centred
   indicators of width $1$, so the theorem is unaffected; the toolbox
   wording is what needs repair.
2. The Target (DECLINE) in section 1.3 says "for every wrong realised $q$
   satisfying (H-GAP-$\gamma$) with $\gamma$ in the proved range,
   $\Pr[\text{declines}]\ge1-\delta/C_0$". Theorem 3.1 proves the explicit
   exponent for general $\gamma$, but the $1-\delta/C_0$ consequence is
   stated only for tied bins and separately checked for the flat
   instance's $h=16$ ($754$ nats). For $\gamma$ barely above the
   positivity threshold the exponent can be below $u\ln2+\ln C_0$.
   The note's table says "uniform-gap ... proved (Theorem 3.1)", which is
   accurate for the exponent; the Target phrasing is the loose part.
3. The read ceiling $331Ls+2\sqrt L+2$ is inherited (align audit section
   5.1) and arithmetically correct: selection $D'\lceil7000s\rceil$ is at
   most $314Ls+2\sqrt L$ for $L\ge2000$, seeds and consensus add at most
   $s+1$ and $16Ls+1$, and $314+16+1=331$. But $N^*\ge10^{-8}Ls$ gives only
   $C_0N^*\ge331Ls$ at the promise, while the blocks need $2\sqrt L+2$
   more; the case split "`out_q` declines below $\lceil350Ls\rceil$, or
   the blocks fit because $331Ls+2\sqrt L+2\le350Ls$" from the align audit
   is still needed. The new note says "inside the corrected ceiling" but
   does not restate the split. This is an inherited bookkeeping repair,
   not a new error.

**Verdict: PASS with repairs.**

## 4. Item 3: which truths satisfy (H-GAP); R3, R1, the flat instance

(H-GAP-$\gamma$) is exactly the exact-word condition
$\max_{\kappa\in\mathbb Z_{h^*}}\max_a n_{c,a}(\kappa)
\le(3/4-\gamma)M_{h^*}$ for a distinguished bin $c$ of the truth's fold at
the realised $h^*$. It is a property of $(S,h^*)$, not a fixed truth class:
any tied bin satisfies it with $\gamma=1/4$ (as $f^*\le1/2$), and it can
hold at one realised $h^*$ and fail at another.

**R3 (ties).** The align note's R3 concern was that "a tie bin forces true
total $\ge M_h/2$, so decline is expected, but rounding under an empirical
tied $V$ is not analysed". The new theorem analyses no $V$ at all: for a
tied bin the expected top count is at most
$M(1/2+1/60)+M/5=43M/60<3M/4$ (gap $M/30$), so the top gate fails with
the stated probability and `out_q` declines. I therefore
agree that R3 is closed in the **decline** direction. It is not a statement
that $V$ is correct when the gate passes; that residual belongs to the
still-open cases.

**R1 (far field).** R1 asked for alignment or decline at the realised
parameters. The theorem gives decline whenever (H-GAP) holds, which is the
"far field" of max frequencies. The marginal band (max frequency close to
$3/4$ from below, where the per-read tilt can bridge the threshold) is not
covered, and the note says so. "R1 far-field closed" is accurate as
qualified.

**The flat instance.** I recomputed the folds of
$S=(AC)^{500}(CA)^{500}$ at every divisor $h\le H_{\max}$ (exact,
verifier [E]): $H_{\rm div}=\{1,2,4,5,8,10,16\}$, the maximum bin letter
counts are $1000,500,250,200,125,100,63$ over $M=2000,1000,500,400,250,200,125$,
i.e. $f^*=1/2$ for $h\le10$ and $f^*=63/125$ at $h=16$. The exact folded
totals are $1000$ for $h\le10$ and $992$ at $h=16$, all $\ge2$, so every
realised $q$ is wrong in the note's sense. The budgets are exact:
$h=16$ has gap $103/3000$ and exponent $169744/225>754$ nats at
$N=320000$; $h=1$ has gap at least $400$ and exponent at least $25600$.
Since (H-GAP) depends only on $h^*$ and $S$, the conclusion holds for every
realised $T$. **Verdict: PASS.**

## 5. Item 4: (H-GAP) versus (P-sound), and the open list

Theorem 3.1 quantifies over every word $S$, not only $S\in H_q$: nothing in
the proof uses the home class. In that sense the (H-GAP) route is
compatible with (P-sound), and it assumes no unproved interface and no
false identity. It is **not universal**, though: for $S=A^{L-1}C$ at
$h^*=1$ the fold has $f^*=(L-1)/L>3/4$, so (H-GAP-$\gamma$) fails for every
$\gamma\ge0$. Hence (H-GAP) cannot be assumed for every truth, and
(P-sound) for every truth is not proved. The note does not claim otherwise:
it keeps the marginal band, high-frequency total $\ge2$, R2 and R4 open.

The open list (marginal band, high-frequency total $\ge2$, R2, R4,
$X10'$) is honest and, as far as I can check for this slice, complete. Two
finer points: the case "the gate passes and the rounded total is $1$ but the
empirical $V$ is not the true majority" is not separately excluded; it is
part of R2 and is also irrelevant under (H-GAP) because the top gate fails
first. And the note's definition of a "wrong" $q$ uses "total $1$
determines $[S]$ by Lemma 3.5"; the precise argument is the contrapositive
via minimality of the majority (if a one-defect word off any $V$ were a
rotation of $S$, the majority fold would have total $\le1$), which is
correct but slightly stronger than Lemma 3.5 alone. **Verdict: PASS.**

## 6. Item 5: the verifier

`python3 docs/research/verify_506_near_periodic_decline.py` runs in under a
second and prints `OK`. I audited its blocks against what they name:

* **[A]** re-derives the pair law from the read law and checks the exact
  covariances: meaningful.
* **[B]** checks the alternating-term ratio and computes $I$ exactly:
  meaningful for the Fourier bound.
* **[C]** checks the $Z$ total, the $e$-brackets, the exact threshold
  $1883c_0+6784b_1\ge5017/55$: meaningful arithmetic. It does **not**
  check the expansion identity of Lemma 2.1 nor the coefficient
  $6784=5017+3\cdot589$, so it could not have detected the
  $\{\Delta>0\}$/$\{\Delta\ge0\}$ error that the previous audit found. That
  gap is real; my verifier's [B] fills it.
* **[D]** checks the pieces of the budget (tilt, gap, base, slope,
  $\ln C_0$), not the final implication, but the pieces suffice.
* **[E]** is exact and meaningful for the flat instance and its budgets.
* **[F]** is labelled `[ok]` (exact) but uses floating-point `** 0.5` in
  `h <= (L/7)**0.5` and `2*L**0.5`; the divisor bound itself is
  elementary, but the block is not exact arithmetic as labelled.
* The `[numeric]` and `[MC]` lines are correctly labelled. The Monte Carlo
  uses a scaled-down analogue ($L=200$), only two shifts and one bin, and
  is never used in a proof.

**Verdict: PASS with repairs** ([F] exactness label; add an exact
expansion check to [C]).

## 7. Item 6: merge safety

`c7294279` is a single commit whose parent is `origin/optimal-noisy` at
`914a27e`:
`git log origin/optimal-noisy..c7294279` has one commit and
`git log origin/optimal-noisy..c7294279 | grep -c 'Merge pull request'`
is $0$. A `--no-ff` merge of the branch into a scratch worktree at the tip
reports "Automatic merge went well", adds only
`docs/research/near-periodic-decline-506.md` and its verifier, and
`scripts/check-research-docs.py` plus the audited verifier pass on the
merged tree. The tip moved to `3eadd9f` while this audit was being written
(`914a27e` is its ancestor); I repeated the `--no-ff` merge there with the
same clean result, and the `Merge pull request` count over
`3eadd9f..c7294279` is still $0$. The commit is signed (`%G?` is `U`, a
good signature whose key validity is not certified locally). No main
merge. **Verdict: PASS.**

## 8. Limitations

* I did not re-prove imported facts: the base branch (Theorem C of the
  final note), the sharp $B=L$ lower bound, the `out_q` gates and the
  composition interface; I checked their uses and constants only.
* The exact $p_0(W_{999})$, $p_1(W_{999})$ are quoted only numerically
  (float DP: $0.028919$, $0.028842$); the rigorous route is the Fourier
  bound, which I recomputed exactly.
* The (H-GAP) decline theorem is proved only where $g>0$; the marginal-band
  and high-frequency-total-$\ge2$ cases remain open as the note says.
* No statement is made about $B>L$, a length selector, Lean or milestone
  completion.

## 9. Finite verifier

`python3 docs/research/verify_506_near_periodic_decline_audit.py`
(standard library only; exact `Fraction`/integer arithmetic except the two
lines labelled numeric). Recorded output:

```
[ok] [A] pair law exact from the read law: E[B]=29/30, P(Z=1)=29/900, P(Z=2)=19/1200, E[Z^2]=43/225; Cov_1=-5017/108000, Cov_2=-551/36000, Cov_0=-1883/108000, Cov_-1=-589/36000, Cov_-2=0 (all <= 0); B=0 on {Z>=1}
[ok] [B] corrected {Delta>=0} expansion exact for n=2..5 (exact DP): Cov(B,1[Delta>=0]) = sum_j Cov_j P(W=-j); keeping j=-1 gives the displayed 6784=5017+3*589 and the bound is valid; the text's 'dropping j=-1' would give the weaker 5017 bound (both hold)
[ok] [C] Fourier p0 >= c0 = 8740928053223/372093750000000 = 0.0234912 (I = 8740928053223/59062500000000 = 0.1479945, alternating terms decreasing); p1 >= 0.0078757 by the exact recursion with q0^999 <= 2^-100; 1883c0+6784b1 = 97.6624 >= 5017/55 = 91.2182 exact: per-read bias >= 5017/11880
[ok] [D] decline budget exact: tilt<=M/5, gap>=M/30, exp(-N/450) <= 2^-u/C0 (base 6400/9 >= 27.1, u-slope 640/9 >= 0.7)
[ok] [E] flat instance exact: f*=1/2 for h<=10 and h=1, f*=63/125 at h=16; folded totals 1000 (h<=10) and 992 (h=16), all >= 2 (every q wrong); h=16 gap 103/3000 exponent >=754 nats; h=1 gap >=400 exponent >=25600 nats
[ok] [F] read ceiling exact: 14000 sqrt(L) <= 314L at L=2000; 331Ls + 2sqrt(L) + 2 <= 350Ls at L=2000, s=10 (guard range)
    [numeric] worst h ln(4h)/(2L) = 0.016636 at (2000, 16) (bracket 423/23800 = 0.017773; evidence only)
    [numeric] float DP: p0(W_999) = 0.028919 >= c0 = 0.023491; p1(W_999) = 0.028842 >= b1 = 0.007876 (corroboration only)
OK: all independent near-periodic decline audit checks passed
```

The exact blocks are finite evidence for the displayed identities; the
all-parameter statements are the arguments in sections 2-5. The numeric
lines are corroboration only.

## 10. Ledger

* **Question.** Is the near-periodic decline note correct in (1) the
  certification of `5017/11880` by the corrected $\{\Delta\ge0\}$
  expansion and the Fourier $p_0/p_1$ bounds; (2) the realised decline
  theorem under (H-GAP) by leave-block-out, at the read ceiling
  $331Ls+2\sqrt L+2$, without hidden ALIGN/NOBIAS/selection/V hypotheses;
  (3) its claims about which truths satisfy (H-GAP), about R3/R1 and
  about the flat instance; (4) its (P-sound)-compatibility and open list;
  (5) its verifier; (6) merge safety?
* **Result.** (1) The expansion identity is exact, the displayed
  $6784$ bound is valid (the text's "dropping $j=-1$" is a textual
  repair), $c_0=10I/63=0.0234912\ldots$, $p_1\ge0.0078757\ldots$, and
  $1883c_0+6784b_1=97.6624\ldots\ge5017/55$ exactly: the constant
  `5017/11880` is certified. (2) The theorem is correct: exponent
  $e^{-2N(g/M)^2}$, tied bins give $e^{-N/450}\le\delta/C_0$, with only
  the (H-GAP) exact-word hypothesis, block-disjointness and the imported
  gates; the toolbox range wording, the general-$\gamma$ Target phrasing
  and the inherited read-ceiling case split need repairs. (3) (H-GAP) is
  the exact-word max-frequency condition at the realised $h^*$; ties are
  covered with $\gamma=1/4$; R3 is closed in the decline direction and R1
  in the far field only; the flat instance's folds are exactly
  $1/2$ (for $h\le10$) and $63/125$ ($h=16$) with folded totals $1000$ and
  $992$. (4) The theorem is home-class free; (H-GAP) is compatible with
  (P-sound) but not universal (e.g. $A^{L-1}C$ at $h^*=1$), and the open
  list is honest. (5) The verifier runs and its exact blocks are
  meaningful, with two repairs: [F] is not exact as labelled, and no
  block tests the expansion identity. (6) The branch is one signed commit
  based on `914a27e`, with zero `Merge pull request` commits and a clean
  merge both at `914a27e` and at the later tip `3eadd9f`.
* **Epistemic class.** Independent audit of an analytical research note:
  re-derived proofs, exact finite arithmetic, interface/quantifier
  reconciliation. No Lean, no estimator, no lower bound, no milestone.
* **Assumptions.** The #506 benchmark and scope lock; exactly
  $\varepsilon=1/20$; primitive circular truth; $h=B=L$ for the audited
  claims; Definition P with Definition V; the audited sources at their
  corrected statements, including the sharp $B=L$ lower bound and the
  read ceiling; the standard toolbox inequalities of the audited note.
* **Evidence.** The audited note and verifier at `c7294279`; the context
  notes and audits listed in the header; the re-derivations in sections
  2-5; the independent verifier output in section 9.
* **Failed approaches.** Re-deriving the expansion by assuming the text's
  "dropped $j=-1$" sentence and checking the resulting $5017$ bound (it
  holds but is not the displayed one; the displayed $6784$ is
  $5017+3\cdot589$). Attempting an exact $p_W$ DP for all $999$ pairs
  (infeasible exactly; replaced by the exact Taylor integral plus a float
  DP corroboration). Treating the Target's general-$\gamma$ line as
  already implying $1-\delta/C_0$ (it does not without checking the
  exponent).
* **Recommended next packet.** (i) R2: per-read concentration/bias under
  selection for the marginal band (leave-one-out or martingale), which
  Lemma 3.1 now isolates. (ii) The high-frequency total $\ge2$ rounding
  case under selection. (iii) An exact or sharper bound on $p_z(W)$ to
  improve the certified constant beyond `5017/11880`. (iv) `(GUARD)` (R4)
  stays with the coupled-guard line; $X10'$ stays open.
* **Branch and commit.** `research/506-s49-npsaudit-20261211`, based on
  `origin/optimal-noisy` at `914a27e`; this note and
  `verify_506_near_periodic_decline_audit.py` are committed on it (the
  verifier at `52671fc`; see `git log -1` for this note). Not merged.
