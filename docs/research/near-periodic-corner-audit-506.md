# Independent audit of the near-periodic corner note (#506 milestone 2, B = L slice, h = L)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-npcaudit-20261212`, based on `origin/optimal-noisy` at
`aae3480`. The auditor wrote neither the audited note nor its verifier.
The audited packet is
`docs/research/near-periodic-corner-506.md` together with
`docs/research/verify_506_near_periodic_corner.py` at commit `3369bd7`
on `origin/research/506-s49-npcorner-20261212`; the audited branch was
read only and not edited. This audit settles no milestone, makes no Lean
claim, supplies no estimator and proves no general lower bound. Exactly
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
at exactly $\varepsilon=1/20$.

Sources read on `origin/optimal-noisy` before starting:
[near-periodic-marginal-506.md](near-periodic-marginal-506.md) with
[near-periodic-marginal-audit-506.md](near-periodic-marginal-audit-506.md);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
with
[near-periodic-marginal-fix-audit-506.md](near-periodic-marginal-fix-audit-506.md)
($(\mathrm{P}\text{-}\Delta^*)$, $u^*$, Lemma 4.1$'$, Theorem C$'$,
Theorem D$'$, the tie hole, the §8 (P-mean) cell);
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md)
(Theorem 3.1 under (H-GAP), $C_0=331\times10^8$);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md)
(Lemma 3.1, $\mu=M/60+(14/15)n$);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(the `out_q` gates of §4.1, Lemma 3.5, the inverse-channel front end);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) ($h=L$
read law);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V,
$X10'$, §6.4);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
($H_V$, Corollary 4.5);
[full-read-blocks-506.md](full-read-blocks-506.md) (four-block and
excursion shapes);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($N^*(L,L,\delta)\ge10^{-8}L(t+\ln L)$).

The audited note is not on `origin/optimal-noisy`, so it is cited here by
path and commit rather than as a local link. Companion bounded verifier:
[`verify_506_near_periodic_corner_audit.py`](verify_506_near_periodic_corner_audit.py)
(standard library only; exact integer and `Fraction` arithmetic; no Monte
Carlo). It was written from the definitions and the audited note's
displayed formulas; it imports neither the audited verifier nor any other
shipped verifier. Recorded output is in §7.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **recomputed** (independent exact
computation by this auditor), **imported** (proved in an accepted note),
**open**, **conjecture** (labelled, one-way).

## 0. Summary of verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma N; Theorem E (decline at tied $u^*$ under $(\mathrm{P}\text{-}\Delta^*)$, impossibility of correctness); the fix note's tie cell | **PASS on the statements, with one proof repair**: Lemma N is correct, Theorem E's statement is correct, but the displayed step invoking Lemma N uses the wrong upper bound; the tie cell recomputes |
| 2 | §7 interface obstruction | **PASS** (correctly scoped to the current interface, not a general impossibility; the $H_V$/four-block/excursion exclusions check out) |
| 3 | Realisability of sym, tamb, rem | **PASS** (primitive by distinct rotations; folds, $M_T$, $\Delta^*$, (P-M1), $f^*$, $D$, $n_{\rm dis}$ and the front-end formula all recomputed) |
| 4 | Lemma M; decline of sym and tamb at $N\le3\cdot10^9N^*$; [E][F][G] | **PASS with one strictness repair**: the worst mean equals the gate at the note's $\gamma=65/6$; any $\gamma\le10$ is strict and still closes the budget |
| 5 | Theorem D$''$ case split and exact remainder; no (P-complete) discharge | **PASS** (the complement is exactly the two narrow classes; the no-discharge claim is correct) |
| 6 | Verifier exact; merge safety; commit trailers | **PASS** (the verifier runs and passes; the recorded output is stale by one line; clean merge into `aae3480`; one non-merge commit with the AGENTS.md attribution) |

Overall: **PASS with minor repairs; no FAIL of a claimed result.** The
claim-bearing statements checked here are correct. The three findings
are (a) one invalid proof step in Theorem E that is repaired by applying
Lemma N's own argument to $\mathbf E\mu_{\rm sel}$ instead of to
$\max_\kappa\mu_\kappa$, (b) one non-strict use of Lemma M's margin, and
(c) a recorded verifier output that omits one printed line.

## 1. Item 1: Lemma N, Theorem E, and the tie cell

### 1.1 Lemma N: **PASS**

The statement is
$\mathbf E\,C[c][a]/N\le\max_\kappa\mu_\kappa(c,a)+\sqrt{h^*M/4}$ for
every tie-breaking rule, with no selection premise. The proof is correct:
$\mathbf E g_{\rm sel}\le\max_\kappa\mu_\kappa+\sqrt{\mathbf E(g_{\rm sel}-\mu_{\rm sel})^2}$
is the Cauchy-Schwarz/Jensen step,
$(g_{\rm sel}-\mu_{\rm sel})^2=\sum_\kappa(g_\kappa-\mu_\kappa)^2
\mathbf 1_{\{{\rm sel}=\kappa\}}$, and under fixed $\kappa$ the count
$g_\kappa$ is a sum of $M$ independent Bernoulli indicators, so
${\rm Var}(g_\kappa)\le M/4$ and the sum over the $h^*$ classes is
$\le h^*M/4$.

### 1.2 Theorem E: statement **PASS**, one proof step **FAIL (repairable)**

The statement is: realised $(h^*,T)$, $h^*\ge2$, $(\mathrm{P}\text{-}\Delta^*)$,
some bin $c_0$ tied at $u^*$; then `out_q` declines with probability
$\ge1-\delta/C_0$ at $N=\lceil16Ls\rceil$, for every tie-break, and correct
output is impossible.

*Correctness impossibility:* **PASS.** A tied bin has
$n_{c_0,a}(u^*)\le M/2$ for every $a$ (a top count above $M/2$ is unique),
so $D_{u^*}\ge M-\max_a n_{c_0,a}\ge M/2\ge59$ at $M\ge118$ (imported
fix note §1.3). With the imported meaning of a wrong pair
(fix note §1.4, Lemma 3.5), any total-$1$ output is then not a rotation
of $S$.

*Decline probability:* the final bound is true, but the displayed chain
has one invalid step. The note writes
$\mathbf E\mu_{\rm sel}\le\mu_{u^*}+M/100$ and then "With Lemma N,
$\mathbf E C[c_0][a]/N\le29M/60+M/100+\sqrt{h^*M/4}$". Lemma N, however,
bounds by $\max_\kappa\mu_\kappa(c_0,a)$, not by
$\mathbf E\mu_{\rm sel}$ or by $\mu_{u^*}$. On the tie cell itself,
$u^*=1$, bin $1$ is tied $A/C$, but under class $0$ bin $1$ is unanimous
$A$: $\max_\kappa\mu_\kappa({\rm bin}\,1,A)=950$ while
$29M/60+M/100=1480/3\approx493.3$ (recomputed, verifier [F2]). So the
intermediate inequality does not follow as written.

*Repair (one line).* Apply the first line of Lemma N's own proof to
$\mu_{\rm sel}$ instead of $\max_\kappa\mu_\kappa$:
$$
\mathbf E g_{\rm sel}=\mathbf E\mu_{\rm sel}
+\mathbf E[g_{\rm sel}-\mu_{\rm sel}]
\le\mu_{u^*}+M/100+\sqrt{h^*M/4}.
$$
This is exactly the bound the rest of the proof uses, so Theorem E's
statement is unaffected. The remaining arithmetic is correct:
$\sqrt{h^*M}/(2M)=\tfrac12\sqrt{h^{*2}/L}\le\tfrac1{2\sqrt{\ln L}}
<\tfrac{189}{1000}$,
$\gamma/M\ge\tfrac34-\tfrac{29}{60}-\tfrac1{100}-\tfrac{189}{1000}
=\tfrac{203}{3000}$, and the Hoeffding budget
$2\cdot16L(u+7)(203/3000)^2\ge t\ln2+\ln C_0+\ln4$ closes (verifier [F];
base $659344/225\ge59/2$, slope $329672/1125\ge7/10$).

### 1.3 The fix note's tie cell: **PASS (recomputed)**

$L=2000$, $h^*=2$, $T=AC$, evens $A^{500}C^{500}$, odds all $A$:
$M_T=(500,1500)$, $u^*=1$, $\Delta^*=1000$ and
$1000^2\ge25\cdot2000\cdot8/4=10^5$ (so $(\mathrm{P}\text{-}\Delta^*)$
holds), bin $1$ tied $A/C$, global $f^*=1$ (so case (i) fails),
$D_{u^*}=500\ge2$. The cell is a genuine remainder member of Theorem D$'$
and is covered by Theorem E, as the note says.

## 2. Item 2: the §7 interface obstruction

**PASS.** The note states the claim as
"unsatisfiable in the current interface (rigorous obstruction, not a
lower bound)" and explicitly disclaims a general impossibility. That is
the right scope. The supporting exclusions check out against the imported
definitions:

* $H_V=((H)\cap R1\cap\{L\ge100\})\cup\{S:L\le9\}$ (shared-verify §3.0).
  At $B=L$ one has $|S|=h=L$, while $R1$ needs $L<|S|<6L/5$; so $R1$ is
  empty at $B=L$ and $H_V$ reduces to $\{L\le9\}$. The exhibits have
  $L=2000$.
* A four-block word is $A^sC^{m_2}A^tG^{m_4}$ and has at most $4$ cyclic
  runs; the exhibits have $400$–$1001$ runs (recomputed).
* The balanced excursion family is $A^{a_1}CA^{a_2}GA^{a_3}T$ (or the
  reversed marker order) and contains a $T$; the exhibits use only
  $A,C,G$.

Corollary 4.5 of shared-verify covers exactly $H_V\cup H_{ACAG}^{\rm bal}$
at $B=L$, and composition3 §6.4 records every other $X10'$ subclass as
verified form OPEN. Hence no proved-complete home class covers the exhibit
truths today, and the note claims none. The only citation nit is that the
excursion shapes are in §3.1 of
[full-read-blocks-506.md](full-read-blocks-506.md), not §4 (which is the
four-block decoder); this is cosmetic.

## 3. Item 3: realisability of sym, tamb and rem

**PASS (recomputed).** All four words are primitive: their $2000$ cyclic
rotations are distinct (checked independently of the audited verifier's
divisor brute force), so at $h=L$ they have the singleton own-length
$L$-spectrum fibre (imported fix audit §4.1) and lie in $\mathcal C_{506}$.
With $T=AC$ the exact folds give:

| cell | even/odd fold at $u^*$ | $M_T$ | $u^*$ | $\Delta^*$ | (P-M1) | global $f^*$ | $D_{u^*}$ |
|---|---|---|---|---|---|---|---|
| sym | $[750,250,0,0]$ both bins | $(1000,1000)$ | any | $0$ | holds | $3/4$ | $500$ |
| tamb | bin $0$ tied $A/G$ | $(750,750)$ | any | $0$ | fails | $3/4$ | $750$ |
| rem | $[900,100,0,0]$ both bins | $(1000,1000)$ | any | $0$ | holds | $9/10$ | $200$ |
| tie | bin $1$ tied $A/C$ | $(500,1500)$ | $1$ | $1000$ | fails | $1$ | $500$ |

The gap expressions are negative for all four ($M(3/4-f^*-1/60)$ equals
$-50/3$, $-50/3$, $-500/3$, $-800/3$), so case (i) fails. The
$n_{\rm dis}$ values on $H_{\rm div}=\{1,2,4,5,8,10,16\}$ are
sym $(1000,4,8,996,16,20,32)$,
tamb $(1001,4,8,1003,16,20,32)$,
rem $(400,4,8,396,16,20,32)$,
tie $(1000,2,4,1000,8,10,16)$;
each is strictly minimal at $h=2$ (recomputed).

The front-end formula is also correct. With $M_{\rm ch}=K^{-1}$
(diagonal $59/56$, off-diagonal $-1/56$) the per-position inverse-channel
value is $-87/784$ when the two compared letters agree and $813/784$ when
they differ (recomputed), hence on a clean read
$Z_h(S)=(900\,n_{\rm dis}(h)-87L)/784$. It is strictly increasing in
$n_{\rm dis}(h)$, so $\arg\min_{h\in H_{\rm div}}Z_h$ is $h=2$ on the
all-clean-selection tuple. Seed reads $(AC)^{1000}$ fold at $h=2$ to
$(A,C)$ of minimal period $2$. Both blocks have positive probability, so
$\Pr[h^*=2\wedge T=AC]>0$ for each cell. This is a qualitative
realisability claim, and the note claims no constant.

## 4. Item 4: Lemma M and the sym/tamb decline

### 4.1 Lemma M: **PASS**

The statement follows from Lemma N plus Hoeffding over the $N$ iid
$[0,M]$ read counts per letter, union over four letters. The exponent
$-2N\gamma^2/M^2$ and the budget
$4e^{-2N\gamma^2/M^2}\le\delta/C_0$ are correct.

### 4.2 The sym/tamb application: **PASS with a strictness repair**

At $h^*=2$, $M=1000$, $\sqrt{h^*M/4}=\sqrt{500}<45/2$. For sym and tamb
the worst slot is bin $0$, letter $A$, with
$\max_\kappa\mu_\kappa=2150/3$ ($n=750$), so
$\max_\kappa\mu_\kappa+\sqrt{h^*M/4}=4435/6=750-65/6$. The note sets
$\gamma=65/6$, but Lemma M needs
$\max_\kappa\mu_\kappa+\sqrt{h^*M/4}<3M/4-\gamma$, i.e.
$\gamma<65/6$; at $\gamma=65/6$ the inequality is an equality. A strict
choice repairs it: with $\gamma=10<65/6$ the budget is
base $64\ge59/2$ and slope $32/5\ge7/10$ (recomputed, verifier [D]), so
the application stands. The note's displayed [E] budget at $\gamma=65/6$
(base $676/9$, slope $338/45$) is numerically correct; only the strictness
of the chosen $\gamma$ is off.

The sample-scale envelope is **PASS** (verifier [G]):
$N=\lceil16Ls\rceil\le16Ls+1$, $s=u+\ln L\le t+1+\ln L$ (as
$\delta\le1/8$ gives $t\ge3$ and $u=\lceil t\rceil\le t+1$), and
$N^*(L,L,\delta)\ge10^{-8}L(t+\ln L)$ (imported
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)), so
$N/N^*\le16\cdot10^8(11/10)+5000=1\,760\,005\,000<3\cdot10^9$.

## 5. Item 5: Theorem D$''$ and the exact remainder

**PASS.** For $h^*\ge2$ the complement of
(i)$\cup$(ii)$\cup$(iii$'$)$\cup$(iv)$\cup$(v) is derived as follows.
If $(\mathrm{P}\text{-}\Delta^*)$ held, then $\neg$(iii$'$) would force
$\neg$(P-M1), i.e. a tie at $u^*$, while $\neg$(iv) would force no tie at
$u^*$; hence the complement has $\neg(\mathrm{P}\text{-}\Delta^*)$. Then
(iii$'$) and (iv) are automatically false, and the complement is exactly
$\neg$(i)$\wedge\neg$(v)$ split by tie at $u^*$ (R2-tie-amb-narrow) or
unique majorities at $u^*$ (R2-amb-narrow). That is exhaustive and matches
the note. The rem cell is a realisable member of R2-amb-narrow
($\Delta^*=0$, (P-M1) holds, Lemma M fails, case (i) fails).

The no-discharge claim is **correct**: every new result here is
decline-side (it assumes $D_{u^*}\ge2$ on the exhibits), and (P-complete)
is a per-truth statement about returning a verified rotation. The
$D_{u^*}=1$ correct-output side is imported, not extended. No truth class
of $X10'$ at $B=L$ is discharged.

One wording check: case (v) is stated with
$\max_{\kappa,a}\mu_\kappa(c,a)$, which is stronger than the per-letter
condition of Lemma M and therefore sufficient; the $D_{u^*}\ge2$
consequence ($n<11M/14$ per letter, hence $>3M/14\ge25$ defects) is
correct.

## 6. Item 6: verifier, merge safety, attribution

### 6.1 The verifier: **PASS, with a stale recorded output**

Running `python3 verify_506_near_periodic_corner.py` exits $0$ and prints
$41$ `[ok]` lines plus the final `OK:` line. All the displayed instances
reproduce. The recorded output in the audited note's §8 has $40$ `[ok]`
lines (41 lines including the final `OK:`): it omits

```
[ok] [B] tamb f*=3/4, M(3/4-f*-1/60)=-50/3<0: case (i) fails
```

so the note's recorded block is not an exact transcript of the current
verifier. This is a documentation defect, not a mathematical one. (Minor:
the verifier's $f^*$ check reads only class-$0$ folds; for these $h^*=2$
cells class $1$ swaps the bins, so the maximum is the same and the
conclusion is unaffected.)

### 6.2 Merge safety: **PASS**

The audited branch's merge base with `origin/optimal-noisy` is `e18cebb`;
the current tip is `aae3480`. `git merge-tree --write-tree aae3480 3369bd7`
exits $0$ (clean). The audited commit touches only the two new
`docs/research` files. `git log origin/optimal-noisy..3369bd7` is exactly
one commit, with no merges.

### 6.3 Attribution: **PASS**

`3369bd7` has author and committer `Otto Jung <otto.jung@vauplace.com>`,
an EdDSA GPG signature, and the trailer
`Co-authored-by: SubQ Savant <subq@vauplace.com>`.
`verify-otto-commit --repo … 3369bd7` returns
`OK: SubQ Savant <subq@vauplace.com>` (production signing fingerprint), so
the commit follows the AGENTS.md attribution rule.

## 7. Finite verifier

`python3 docs/research/verify_506_near_periodic_corner_audit.py`
(standard library only; exact integer/`Fraction` arithmetic; no Monte
Carlo). Recorded output:

```
[ok] [A] ln2<=7/10, ln2000<=8, ln331<=6, ln10<=12/5, lnC0<=26, 1/(2sqrt7)<189/1000
[ok] [B] sym: primitive (all 2000 rotations distinct)
[ok] [B] tamb: primitive (all 2000 rotations distinct)
[ok] [B] tie: primitive (all 2000 rotations distinct)
[ok] [B] rem: primitive (all 2000 rotations distinct)
[ok] [B] sym: M_T=(1000, 1000), u*=0, Delta*=0, global f*=3/4, D(u*)=500
[ok] [B] tamb: M_T=(750, 750), u*=0, Delta*=0, global f*=3/4, D(u*)=750
[ok] [B] tie: M_T=(500, 1500), u*=1, Delta*=1000, global f*=1, D(u*)=500
[ok] [B] rem: M_T=(1000, 1000), u*=0, Delta*=0, global f*=9/10, D(u*)=200
[ok] [B] sym M_T=(1000,1000), Delta*=0, unique A-majorities: R2-amb cell
[ok] [B] tamb M_T=(750,750), Delta*=0, bin0 tied A/G: R2-tie-amb cell
[ok] [B] tie M_T=(500,1500), u*=1, Delta*=1000 (premise holds), bin1 tied: R2-tie-conc cell
[ok] [B] rem M_T=(1000,1000), Delta*=0, unique A-majorities 900/100: R2-amb remainder cell
[ok] [C] inverse-channel per position: agree -87/784, disagree 813/784
[ok] [C] sym: n_dis={1: 1000, 2: 4, 4: 8, 5: 996, 8: 16, 10: 20, 16: 32}, strict min at 2; Z_2(S)=(900 n_dis-87L)/784
[ok] [C] tamb: n_dis={1: 1001, 2: 4, 4: 8, 5: 1003, 8: 16, 10: 20, 16: 32}, strict min at 2; Z_2(S)=(900 n_dis-87L)/784
[ok] [C] tie: n_dis={1: 1000, 2: 2, 4: 4, 5: 1000, 8: 8, 10: 10, 16: 16}, strict min at 2; Z_2(S)=(900 n_dis-87L)/784
[ok] [C] rem: n_dis={1: 400, 2: 4, 4: 8, 5: 396, 8: 16, 10: 20, 16: 32}, strict min at 2; Z_2(S)=(900 n_dis-87L)/784
[ok] [D] Lemma M worst mean+eta=4435/6, gamma_max=65/6 (note uses gamma=65/6, equality not strict)
[ok] [D] strict gamma=10: base 64>=59/2, slope 32/5>=7/10
[ok] [E] audited Lemma-M budget at gamma=65/6: base 676/9>=59/2, slope 338/45>=7/10
[ok] [F] Theorem E: gamma/M=203/3000, base 659344/225>=59/2, slope 329672/1125>=7/10
[ok] [F2] max_kappa mu(bin1,A)=950 > 29M/60+M/100=1480/3; mu(u*)+M/100=1480/3
[ok] [G] N/N* <= 1760005000 <= 3000000000 at B=L
[ok] [H] exhibit truths outside H_V; outside four-block (runs>4) and excursion (no T)
OK: all near-periodic corner audit checks passed
```

The exact blocks are finite evidence for the displayed instances and
inequalities; the all-parameter statements are the arguments in the
audited note's §§2–6, as checked above.

## 8. Limitations

* This audit reads the audited note and verifier as text and recomputes
  the finite instances independently; it does not re-prove the imported
  notes (Lemma 4.1$'$, Theorem C$'$, decline Theorem 3.1, Lemma 3.5, the
  read law, $N^*$ lower bound). Those are used at their audited
  statements.
* The Theorem E finding is about the proof as displayed. The statement is
  true with the one-line repair given in §1.2; the repair is not part of
  the audited branch.
* The Lemma M finding is a strictness slip; the repaired choice
  $\gamma=10$ is this auditor's, and the note's own numeric budget at
  $65/6$ is otherwise correct.
* The $B>L$ range, length selection and the open $X10'$ completeness side
  are outside this packet.

## 9. Ledger

* **Question.** Independently audit the near-periodic corner note at
  `3369bd7`: Lemma N and Theorem E (tied $u^*$ under
  $(\mathrm{P}\text{-}\Delta^*)$, correctness impossible, the fix note's
  tie cell), the §7 interface obstruction, the sym/tamb/rem realisability
  arguments, Lemma M and the sym/tamb decline with the [E][F][G]
  envelopes, Theorem D$''$ and its exact remainder, the verifier, merge
  safety and attribution.
* **Result.** All claim-bearing statements checked are correct. Three
  minor findings: Theorem E's displayed invocation of Lemma N uses
  $\max_\kappa\mu_\kappa$ where it needs $\mathbf E\mu_{\rm sel}$ (one-line
  repair, statement unaffected); Lemma M's $\gamma=65/6$ is an equality,
  not a strict margin (any $\gamma\le10$ repairs it); the recorded verifier
  output omits one printed line. The §7 obstruction is correctly scoped,
  the four cells recompute, the case split is exhaustive, no
  (P-complete) class is discharged, the merge is clean, and the commit
  follows AGENTS.md.
* **Epistemic class.** Independent audit: exact finite recomputation plus
  proof checking against imported audited statements. No new theorem, no
  estimator, no lower bound, no milestone completion.
* **Assumptions.** Exactly $\varepsilon=1/20$; $B=L$ ($h=L$); $L\ge2000$;
  $u\ge3$; realised $h^*\in H_{\rm div}$; the scope lock's read model and
  Definition P/V; the imported notes at their audited statements.
* **Evidence.** §§1–6 above; the exact verifier output in §7; the
  merge-tree and `verify-otto-commit` runs of §6.
* **Failed approaches.** Deriving the needed Theorem E bound from
  Lemma N's stated max form (fails on the tie cell, as shown); keeping
  $\gamma=65/6$ under Lemma M's strict hypothesis (fails by equality);
  looking for a defect in the front-end realisability formula (none: the
  inverse-channel contributions $-87/784$, $813/784$ reproduce exactly).
* **Recommended next packet.** (i) Apply the two one-line repairs to the
  corner note (Theorem E proof step; strict $\gamma$) and regenerate the
  recorded verifier output, then integrate. (ii) Independently attack the
  flat-selection high-fold remainder (rem cell): a mixture-aware
  rounding/gate proof that declines it, or a certified wrong-output exhibit.
  (iii) $D=1$ R2-amb existence and correct-output analysis.
* **Branch and commit.** `research/506-s49-npcaudit-20261212`, based on
  `origin/optimal-noisy` at `aae3480`; this note and its verifier are
  committed on it (the tip commit is recorded in the final response and in
  `git log -1` on the branch). Not merged.
