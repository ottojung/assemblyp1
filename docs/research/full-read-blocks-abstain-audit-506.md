# Independent audit of the blocks-branch abstention note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-baaudit-20261211`, base `origin/optimal-noisy` at
`b0f7976` (pulled first). The auditor did not write the audited note.
The audited object is `docs/research/full-read-blocks-abstain-506.md`
together with `docs/research/verify_506_full_read_blocks_abstain.py`
on `origin/research/506-s49-blabst-20261211` at `fc06f40` (content
commit `9f99593`). The audited branch was not edited. This audit
settles no milestone, makes no Lean claim, and changes no goal.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506, milestone 2; exactly
$\varepsilon=1/20$ symmetric substitution; primitive circular
singleton own-length $L$-spectrum fibre truths of unknown length
$h\ge L\ge2$; branching allowed; $n$ iid uniform-start oriented
reads of common length $L$; the estimator gets neither $h$ nor $B$;
target $N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$ and
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$ including
preprocessing and output). Nothing outside that lock is considered:
no other noise rate, no general lower bound, no milestone claim.

Context notes read and used, at their audited statements:
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (the
ACAG branch §4–§5, Theorem A1 front end, Lemmas 4.1–4.4, slice
(P-sound) at $C_0=2.4\times10^{12}$, home-class (P-complete));
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with its audit (Theorem A1: the front end treats each read as
circular — windows indexed by $\mathbf Z_L$ within the read);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(Lemma 1.1 concentration; Theorem 2 polynomial $N^*$ bounds and its
remark); [full-read-coupled-guard-506.md](full-read-coupled-guard-506.md)
with [full-read-coupled-guard-audit-506.md](full-read-coupled-guard-audit-506.md)
((GUARD) open, nearest-window adaptation refuted — background only);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, obligation $X10'$, $X5$ items 1–4).

Companion bounded verifier:
[`verify_506_full_read_blocks_abstain_audit.py`](verify_506_full_read_blocks_abstain_audit.py)
(standard library only; exact integers and `Fraction`s). It was written
from the definitions and imports neither the audited verifier nor any
branch verifier. Recorded output is in §7.

Labels: **proof** (re-derived here), **imported** (audited note),
**verified finite** (exact bounded computation, evidence only),
**open**.

## 0. Summary of verdicts

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | $S_a=A^aC^{975}A^{423-a}G^{203}$, $200\le a\le223$, at $L=1600$, $h=B=1601$ is primitive circular with singleton own-length $L$-spectrum fibre, so $S_a\in C_{506}(1600)$ | **PASS with stated repair** (§1: the longest-run wording needs the split-piece case; a disagreement-count proof is supplied) |
| 2 | The branch parses the population estimate to $(m_2,m_4,S_A)=(974,203,423)$, uniquely matches $g_a=A^aC^{974}A^{423-a}G^{203}$ at $s=a$, and $g_a$ passes every branch check | **PASS with stated repairs** (§2: the spectrum population must be the cyclic-estimator mean, not $\lambda c_w$ — recomputed, same rounded parse and margins $>1/10$; the $x=0$ grid lag must be included — match and margins survive) |
| 3 | For every $C_0\ge1$, $u\ge3$, at some $n\ge C_0N^*(1601,1600,2^{-u})$ the branch outputs $g_a$ with probability $\ge1-2^{-u}$, refuting full (P-sound) at every $C_0$; $n$ is in the benchmark range | **PASS with stated repairs** (§3: the imported $\varepsilon=1/(4L)$ lemma as stated is insufficient and its population mean is the wrong one for the cyclic estimator; the $h=L$ pair-Bernstein conditioning does not literally apply for $h>L$. Both are repaired at fixed $L$; $n=\max\{\dots\}$ is finite and $\ge C_0N^*$ by construction) |
| 4 | The audited $|S|=L$ slice soundness at $C_0=2.4\times10^{12}$ and home-class (P-complete) are unaffected; $A^LC$, the doubled family, and the blocks witness do not refute the branch | **PASS with stated repairs** (§4: slice/home are imported and logically untouched; the named-family statements are population/good-event statements — correct in the cyclic model too — not universal all-$n$ non-refutation proofs; the scaled witness must be tested on its own lags) |
| 5 | In §2.1–§8: parsing on a longer truth is possible only for $h<64L/61$, and the identity is satisfiable **for every** four-block ACAG truth with $|S|<64L/61$ | **FAIL** as stated (§5: necessity is proved in the note's $\lambda$ model only; sufficiency is false — $A^{211}C^{589}A^{212}G^{589}$ at $h=1601$ does not parse in either model. Theorem A is unaffected) |
| 6 | The companion verifier's checks test the claims they name | **PASS with stated repairs** (§6: exact finite arithmetic core passes and was reproduced; two sub-checks fail as labelled — the scaled-witness lag set, and the $\lambda$-model population parse presented as the branch's population — plus smaller labelling gaps) |

**Theorem A itself (full (P-sound) refuted for ACAG at every $C_0$):
PASS with the repairs of §2–§3.** The conclusion is correct; the
spectrum-population derivation in the note's §2.1 and the imported
concentration quotes in its §1.3/§3.4 need the corrections below.
Claim 5 is the one genuinely false statement found, and it is not
load-bearing for Theorem A.

## 1. Claim 1: membership in $C_{506}(1600)$

Lengths and blocks are immediate: $|S_a|=a+975+(423-a)+203=1601$,
$a,423-a\in[200,223]$, all blocks $\ge9$.

**Primitivity: PASS.** The $C$-positions are one proper cyclic
interval of length $975$; a period shift preserves it, hence is $0$.

**Singleton fibre: PASS with repair.** Here $h=L+1$, so an
$(L-1)$-mer vertex omits two consecutive positions and an $L$-window
(edge) omits one. The note argues via the unique longest run. As
written ("the $C$-run still has length at least $973$") this glosses
the split case: in a *linear* vertex the $C$-run can appear as a
prefix piece and a suffix piece when the omitted pair lies inside
the $C$-run. The repair is easy: total $C$-count $\ge973$ in at most
two pieces, so the larger piece is $\ge487>223\ge$ every $A$-run and
$>203$ the $G$-run, and the two pieces cannot both reach $487$
($2\cdot487>973$); hence the longest run is unique and is $C$.
A cleaner distinctness proof, which I use: if two vertices at shift
$d\ne0$ were equal as linear words, the disagreement set
$\{y:S_y\ne S_{y+d}\}$ would be contained in the two omitted
positions. But for every $d\ne0$ the disagreement set has size
$\ge4$: if $\mathrm{dist}(d)\ge2$, the $C$-interval ($975$, complement
$626$) contributes $\min(\mathrm{dist}(d),975,626)\ge2$ exits and the
disjoint $G$-interval ($203$, complement $1398$) contributes $\ge2$
more; if $\mathrm{dist}(d)=1$ the disagreements are exactly the four
run boundaries. Hence all $1601$ vertices are distinct, each has
out-degree (and in-degree) exactly $1$ in the order-$(L-1)$ graph,
the components are cycles, and the closed trail of $S_a$ — connected
and using every edge — is the single cycle. Any word with the same
$L$-spectrum multiset is an Euler circuit of that cycle, unique up
to rotation. **PASS.** Finite check: my verifier [A] confirms
primitivity, vertex/edge distinctness and the single successor cycle
for **all 24** members (the audited verifier checks three).

## 2. Claim 2: parse, unique match, and the branch checks

### 2.1 Spectrum population: the estimator is cyclic in the read

This is the main repair. The audited branch's Step 1 is the imported
Theorem A1 front end (blocks note §4.4, §1.2): windows are summed
over $x\in\mathbf Z_L$ **cyclic within each read**. The abstain
note's §2.1 derives $\mathbf E\hat f_w=c_w(S)/h$ by treating every
placement as a uniform-start $S$-window. That is true for the
$L-8$ unwrapped offsets $x=0,\dots,L-9$, but false for the eight
wrapped offsets $x=L-j$ ($1\le j\le8$) when $h>L$: those windows are
suffix+prefix of the latent length-$L$ arc, separated in $S$ by the
$h-L$ omitted positions. (If instead the note's $\hat f$ were meant
as a non-wrapping placement average, its §1.2 restatement would not
be the audited branch.)

Corrected population (proof: sum over latent starts $R\in\mathbf Z_h$;
unwrapped offsets contribute $(L-8)c_w(S)$, wrapped offsets counted
directly):
$$
\mathbf E\hat D_w=\frac{(L-8)c_w(S)+\sum_{j=1}^{8}
\#\{R:\text{wrapped window }(R,j)=w\}}{h}.
$$
For the family ($h=1601$, $e=1$) this gives, independently of $a$:
no support outside ACAG; boundary means **exactly $1$**;
constant means
$$
\mathbf E\hat D_{A^9}=\tfrac{651184}{1601}=406.736\ldots,\quad
\mathbf E\hat D_{C^9}=\tfrac{1547192}{1601}=966.391\ldots,\quad
\mathbf E\hat D_{G^9}=\tfrac{311992}{1601}=194.873\ldots
$$
(the note's $\lambda c_w$ values $406.746,966.396,194.878$ differ in
the third decimal). Rounded: $(407,966,195)$, parse
$(m_2,m_4,S_A)=(974,203,423)$, sum $L$. Margins to half-integers:
minimum over all patterns is $349/3202=0.1090\ldots>1/10$ (at $C^9$;
boundary margin $1/2$). So the note's §3.2 conclusion survives with
corrected values; its exact error identity (2.1) is $\lambda$-model
only (see §5). Verified finite: my verifier [B] (λ-model arithmetic)
and [B2] (cyclic population, all 24 members).

### 2.2 Pair population

Formula (2.3) I re-derived from the definition (uniform start,
$x<L-d$ forward distance $d$, $x\ge L-d$ backward distance $L-d$ in
the read cycle) and checked against brute force on small words
(my verifier [C]). The step to (2.4): $L-d\equiv-(d+e)\pmod h$ for
$h=L+e$, and reindexing $z=y+L-d$ gives
$Q_{L-d}(C,G)=Q_{d+e}(G,C)$ — **PASS**. The representative $a=221$
exact list and its rounding
$(82,182,203,\dots,195,95,0,0)$ reproduce exactly by direct counting
on the unrotated word (my verifier [C]; the audited script's `q_gc`
uses a rotated coordinate origin, correct by rotation invariance
but unstated — see §6).

### 2.3 Lag set: the $x=0$ coordinate

The audited Lemma 4.4 proof uses $x^*-W$ as a grid lag where
$x^*>0$ may equal $W$, i.e. the grid $x_j=jW$, $x_j<L-m_4$, includes
$x=0$. The abstain note lists only $j=1,\dots,13$. Repair check:
including $x=0$ ($d=203$), every family population value still rounds
to the candidate overlap at $s=a$ (e.g. $a=200$: $5003/1601\to3$,
candidate overlap $3$; $a\ge204$: $0$), the $x=0$ margin is
$\ge1195/3202>1/4$ family-wide, and uniqueness persists (extra
coordinate). Verified finite for all 24 members (my verifier [C]).
**PASS with this repair** — Theorem A holds for either reading of
the grid.

### 2.4 Checks (i)–(v) on $g_a$

On the good events of §3: (i) spectrum parse yields
$(974,203,423)$ (cyclic margins above); (ii) $g_a$'s exact spectrum
is $(407,966,195)$ with unit boundary windows — equal to the rounded
estimate (direct dictionary equality, my verifier [C]);
(iii) balance: $a\in[200,223]=[\lceil L/8\rceil,S_A-\lceil L/8\rceil]$
including both endpoints, $m_2=974$, $m_4=203\ge200$;
(iv) candidate pair vector = rounded population vector iff $s=a$
(exhaustive over the 24 splits, all family members; Lemma 4.3
imported PASS); (v) uniqueness by the same exhaustion. `VERIFY_u`
recomputes from the reads (blocks §5.1, imported), so on the good
events it accepts deterministically. $|g_a|=1600\ne1601$, not a
rotation. **PASS.**

## 3. Claim 3: concentration and the $n$ range

The note's §1.3 imports Lemma 1.1 of the length-guard note at
$\varepsilon=1/(4L)$. As stated that is **insufficient** twice over:
rounding needs error $<\text{margin}/L$ with margin $349/3202<1/4$
in the cyclic model, and Lemma 1.1's population mean $c_w(S)/h$ is
the non-wrapping placement mean, not the cyclic estimator's mean
for $h>L$ (§2.1 above). The pair Bernstein quoted ($2e^{-n/(33L)}$
at $\varepsilon=1/2$) is the audited $h=L$ bound; its proof
conditions on the latent rotation $R$ with $\mathbf E[T\mid R]$
constant, which fails for $h>L$ ($\mathbf E[T\mid R]$ is the
arc pair count $F(R)$, non-constant).

Both gaps are repairable at fixed $L=1600$, which is all Theorem A
needs:

- *Spectrum.* Colour cyclic placements by offset mod $9$ within a
  read; same-colour windows are disjoint in read coordinates also
  on the read cycle. The colouring+Bernstein argument therefore
  gives exponent proportional to $\varepsilon^2 nL$ around the
  **cyclic** population mean; at $\varepsilon=\Theta(1/L)$ this is
  $\Omega(n/L)$. Even the crude Hoeffding bound on the iid per-read
  sums (each bounded by $L\alpha^9$) gives $\Omega(n/L^2)$ — either
  way some finite threshold $N_s(u)$ makes the failure
  $\le2^{-(u+1)}$ after the union over $4^9$ patterns.
- *Pairs.* Per-read $T_i$ are iid and bounded ($|T_i|\le L\alpha^2$
  crudely); Hoeffding at deviation $\varepsilon_q>1/4$ (family
  minimum $0.3607$ on $j\ge1$ lags, $0.3732$ at $x=0$) gives failure
  $\le2^{-(u+1)}$ at some finite $N_q(u)$ after the union over lags.
  (For this family $\mathrm{Var}_R(F)$ is in fact $\le0.12$ at sampled
  lags, so the sharper $O(n/L)$ Bernstein rate also holds; not
  needed.)

Now take $n\ge\max\{C_0N^*(1601,1600,2^{-u}),N_s(u),N_q(u),
24000L(u+\ln L)\}$ (the last term is the branch's own stated
operating count; harmless to add). Finiteness of $N^*$ at fixed
$(1601,1600,2^{-u})$ is imported: ML over the finite class
$\{|S|\le B\}$ with the audited pairwise separation
(length-guard Theorem 2 and its remark $N^*=O(B^4(B+u))$, audit
PASS). (P-sound) requires the bound for **every**
$n\ge C_0N^*$; one $n$ in that range with wrong-verified probability
$\ge1-2^{-u}>2^{-u}$ refutes the clause at that $C_0$ — for every
$C_0\ge1$ and $u\ge3$. **PASS with repairs.** Remark 3.5's
polynomial-$n$ phrasing is loose (the point is existence of the
maximum, not that $C_0N^*$ itself exceeds the concentration
threshold — it need not for small $C_0$); no upper bound on $N^*$ is
load-bearing.

## 4. Claim 4: slice, home class, named families

**Slice and home class unaffected: PASS (imported).** The audited
slice statement quantifies over $|S|=L$ truths only, and
(P-complete) over $H_q\subset\{h=L\}$. Theorem A's truths have
$|S|=1601>L$ and the algorithm is unchanged, so neither imported
statement is touched. (The slice audit's wording repair — "unique
passing candidate, if any, is $[S]$" — is inherited.)

**Named families: PASS with scope repair.** All three rows are
population/good-event statements; I recomputed them in the cyclic
model (my verifier [D], [D2]):

- $A^LC$ ($h=L+1$): cyclic means have $C^9,G^9$ mean $0$ and
  non-ACAG windows $A^jCA^{8-j}$ of mean $1600/1601$ rounding to $1$;
  parse fails (support; also $m_2=m_4=8<200$). Margins are
  $\approx1/2$, so the branch abstains with probability $\to1$ at
  large $n$.
- Doubled $A^{2L-10}CA^8C$ ($h=2L$): cyclic constant means
  $(1591,0,0)$; parse fails identically. (In the note's $\lambda$
  model the boundary means are exactly $1/2$, a rounding tie — but
  the parse failure there rests on the absent $C^9/G^9$, and in the
  cyclic model boundary means are $0$ or $1$; either way no
  Theorem-A mechanism.)
- Blocks witness: at $L=1600$, $h=L$, a home-class truth parsing to
  $(400,400,800)$ — not a longer truth. At $L<1600$ the branch
  abstains at its length gate. Scaled witness
  $A^{408}C^{408}A^{408}G^{408}$ ($h=1632$): cyclic constant means
  are exactly $(784,392,392)$, parse $(400,400,800)$; on its **own**
  lags ($x=0,100,\dots,1100<1200$) the population pair vector
  $(6,100,200,300,384,300,200,100,6,0,0,0)$ matches no split
  (margin $19/102>0$), so it abstains on the good event.

Scope repair: "does not refute" is proved here only in the
population/large-$n$ sense (no Theorem-A mechanism). A universal
claim for every $n\ge C_0N^*$ including the smallest such $n$ would
need a deviation bound at that scale (available for large $C_0$ by
the slice argument, not proved in the note, and not needed for
Theorem A). The note's §4 table should be read with that scope.

## 5. Claim 5: the parse identity — FAIL

The §2.1 derivation is correct **within the $\lambda$ model**: with
$e_v=\mathrm{round}(\lambda v)-\lambda v\in(-1/2,1/2]$ the parse
identity is (2.1), the sum exceeds $-3/2$, hence $h<64L/61$ is
**necessary** there. (For the branch's actual cyclic estimator the
identity is instead
$\sum e'_i=\sum_{\text{boundary}}E+\sum_{\text{outside}}E-32$ with
errors against the cyclic means; the exact $64L/61$ threshold for
the actual branch is not established by the note. No Theorem-A step
uses it.)

The converse musing — §8 ledger: "the identity is satisfiable for
every four-block ACAG truth with $|S|<64L/61$", echoed in §4's "(any
four-block ACAG truth with $h$ close enough to $L$)" — is **false**:

> $S=A^{211}C^{589}A^{212}G^{589}$ has $h=1601<64\cdot1600/61$ and
> all blocks $\ge9$. Its $\lambda$-model constant counts are
> $(407,581,581)$, parse $(S_A,m_2,m_4)=(423,589,589)$, sum $1601\ne L$:
> the identity fails. Under the cyclic estimator the rounded
> constants are again $(407,581,581)$ (means
> $651184/1601,929592/1601,929592/1601$): also fails.

So h-close truths can fail the spectrum parse outright; parsing is
possible for some longer truths (the family of Theorem A, the scaled
witness) and impossible for others at the same $h=L+1$. **Corrected
statement:** *the parse identity is an exact fractional-part
condition on the three constant counts; $h<64L/61$ is necessary in
the $\lambda$ model and in general satisfiability must be checked
instance by instance.*

## 6. Claim 6: the audited verifier

I reran the audited verifier read-only at `fc06f40`; its recorded
§6 output reproduces exactly. Item by item:

- **Tests what it names (PASS):** exact spectrum/support/counts of
  the representative; $\lambda$-model rounded parse and margins
  ($333/3202$); the $a=221$ pair list via (2.4); exhaustive split
  uniqueness for all 24 members; candidate spectrum/pair/balance
  equalities; primitivity of the representative; $(L-1)$-mer and
  $L$-window distinctness for $a=200,221,223$; the NUMERIC line
  (labelled float evidence at $u=3$ only — correctly not load-bearing).
- **`q_gc` (repair):** correct, but only via an unstated rotation
  (it places the $C$-block at $[0,p)$; $Q_d$ is rotation-invariant).
  My verifier counts $Q_d$ directly on the unrotated word and agrees.
- **$\lambda$-model population presented as the branch's (FAIL as
  labelled):** `parse()` rounds $\lambda c_w$. For $h>L$ that is
  not the branch's cyclic-estimator population (§2.1). The finite
  conclusions coincide on every instance the script tests (family,
  scaled witness, named families, claim-5 counterexample), as my
  [B2]/[D2]/[E] checks show — but the script does not test the
  branch's actual spectrum population on longer truths.
- **Scaled-witness lags (FAIL as labelled):** the script reuses the
  family's 13 lags ($x\le1300$, $d$ up to $1700>L$) for a witness
  whose parsed $m_4=400$ gives lags $x<1200$ only. A no-match on a
  superset does not formally imply no-match on the branch's set.
  Recomputed on the correct set: still no match (§4), so the
  *conclusion* is PASS, the *check as coded* is not the branch's test.
- **Coverage gaps (repairs):** primitivity is checked only for the
  representative and fibre distinctness only for three members
  (the note's §6 text says this plainly; the `[ok]` messages'
  "(unique Euler circuit, singleton fibre)" overstates the finite
  part — uniqueness is the proof, distinctness the computation).
  The $x=0$ lag is untested there (§2.3). No finite script can test
  concentration, runtime, or `VERIFY_u`-from-reads; the note does
  not claim otherwise.

Overall: the exact-arithmetic core is sound; the two
population-model/lag-set defects above mean the script tests the
note's $\lambda$ model and (for the scaled witness) a lag superset,
not literally the branch on longer truths. **PASS with stated
repairs** for the verifier as evidence; sub-checks flagged FAIL.

## 7. Finite verifier (this audit)

`python3 docs/research/verify_506_full_read_blocks_abstain_audit.py`
(standard library only, exact). It checks: [A] primitivity, vertex/
edge distinctness and single-cycle successor for all 24 members;
[B] the note's $\lambda$-model spectrum, parse, margins
($333/3202$) and error identity; [B2] the branch's cyclic-estimator
population for all 24 (constant means, unit boundary means, parse,
margin $349/3202$); [C] (2.3)=(2.4) at all lags, the $a=221$ exact
pair list, unique match $s=a$ and candidate checks for all 24,
including the $x=0$ lag, plus (2.3) vs brute force on small words;
[D]/[D2] the named families in both population models, the scaled
witness on its own 12 lags with margin $19/102$; [E] the
$\lambda$-model necessity equivalence at the boundary and the
claim-5 counterexample in both models; [F] the exact Bernstein
denominator $\le33$ and the $\varepsilon^2nL$ scaling. Recorded
output 2026-12-11:

```
[ok] A: a = 200: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 201: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 202: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 203: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 204: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 205: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 206: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 207: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 208: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 209: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 210: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 211: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 212: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 213: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 214: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 215: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 216: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 217: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 218: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 219: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 220: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 221: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 222: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] A: a = 223: primitive, single Euler circuit, singleton L-spectrum fibre
[ok] B: lambda = L/h = 1600/1601
[ok] B: a = 200: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 200: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 201: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 201: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 202: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 202: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 203: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 203: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 204: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 204: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 205: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 205: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 206: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 206: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 207: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 207: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 208: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 208: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 209: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 209: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 210: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 210: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 211: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 211: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 212: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 212: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 213: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 213: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 214: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 214: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 215: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 215: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 216: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 216: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 217: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 217: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 218: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 218: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 219: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 219: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 220: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 220: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 221: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 221: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 222: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 222: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: a = 223: ACAG support, boundary count 1, constants (407,967,195)
[ok] B: a = 223: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L
[ok] B: spectrum half-integer margin is the exact minimum 333/3202 > 1/10
[ok] B: exact error identity e_407+e_967+e_195 = -32/1601
[ok] B2: a = 200: cyclic estimator has no support outside ACAG
[ok] B2: a = 200: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 200: every boundary mean is exactly 1
[ok] B2: a = 200: cyclic population parse is (974,203,423)
[ok] B2: a = 201: cyclic estimator has no support outside ACAG
[ok] B2: a = 201: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 201: every boundary mean is exactly 1
[ok] B2: a = 201: cyclic population parse is (974,203,423)
[ok] B2: a = 202: cyclic estimator has no support outside ACAG
[ok] B2: a = 202: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 202: every boundary mean is exactly 1
[ok] B2: a = 202: cyclic population parse is (974,203,423)
[ok] B2: a = 203: cyclic estimator has no support outside ACAG
[ok] B2: a = 203: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 203: every boundary mean is exactly 1
[ok] B2: a = 203: cyclic population parse is (974,203,423)
[ok] B2: a = 204: cyclic estimator has no support outside ACAG
[ok] B2: a = 204: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 204: every boundary mean is exactly 1
[ok] B2: a = 204: cyclic population parse is (974,203,423)
[ok] B2: a = 205: cyclic estimator has no support outside ACAG
[ok] B2: a = 205: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 205: every boundary mean is exactly 1
[ok] B2: a = 205: cyclic population parse is (974,203,423)
[ok] B2: a = 206: cyclic estimator has no support outside ACAG
[ok] B2: a = 206: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 206: every boundary mean is exactly 1
[ok] B2: a = 206: cyclic population parse is (974,203,423)
[ok] B2: a = 207: cyclic estimator has no support outside ACAG
[ok] B2: a = 207: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 207: every boundary mean is exactly 1
[ok] B2: a = 207: cyclic population parse is (974,203,423)
[ok] B2: a = 208: cyclic estimator has no support outside ACAG
[ok] B2: a = 208: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 208: every boundary mean is exactly 1
[ok] B2: a = 208: cyclic population parse is (974,203,423)
[ok] B2: a = 209: cyclic estimator has no support outside ACAG
[ok] B2: a = 209: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 209: every boundary mean is exactly 1
[ok] B2: a = 209: cyclic population parse is (974,203,423)
[ok] B2: a = 210: cyclic estimator has no support outside ACAG
[ok] B2: a = 210: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 210: every boundary mean is exactly 1
[ok] B2: a = 210: cyclic population parse is (974,203,423)
[ok] B2: a = 211: cyclic estimator has no support outside ACAG
[ok] B2: a = 211: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 211: every boundary mean is exactly 1
[ok] B2: a = 211: cyclic population parse is (974,203,423)
[ok] B2: a = 212: cyclic estimator has no support outside ACAG
[ok] B2: a = 212: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 212: every boundary mean is exactly 1
[ok] B2: a = 212: cyclic population parse is (974,203,423)
[ok] B2: a = 213: cyclic estimator has no support outside ACAG
[ok] B2: a = 213: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 213: every boundary mean is exactly 1
[ok] B2: a = 213: cyclic population parse is (974,203,423)
[ok] B2: a = 214: cyclic estimator has no support outside ACAG
[ok] B2: a = 214: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 214: every boundary mean is exactly 1
[ok] B2: a = 214: cyclic population parse is (974,203,423)
[ok] B2: a = 215: cyclic estimator has no support outside ACAG
[ok] B2: a = 215: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 215: every boundary mean is exactly 1
[ok] B2: a = 215: cyclic population parse is (974,203,423)
[ok] B2: a = 216: cyclic estimator has no support outside ACAG
[ok] B2: a = 216: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 216: every boundary mean is exactly 1
[ok] B2: a = 216: cyclic population parse is (974,203,423)
[ok] B2: a = 217: cyclic estimator has no support outside ACAG
[ok] B2: a = 217: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 217: every boundary mean is exactly 1
[ok] B2: a = 217: cyclic population parse is (974,203,423)
[ok] B2: a = 218: cyclic estimator has no support outside ACAG
[ok] B2: a = 218: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 218: every boundary mean is exactly 1
[ok] B2: a = 218: cyclic population parse is (974,203,423)
[ok] B2: a = 219: cyclic estimator has no support outside ACAG
[ok] B2: a = 219: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 219: every boundary mean is exactly 1
[ok] B2: a = 219: cyclic population parse is (974,203,423)
[ok] B2: a = 220: cyclic estimator has no support outside ACAG
[ok] B2: a = 220: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 220: every boundary mean is exactly 1
[ok] B2: a = 220: cyclic population parse is (974,203,423)
[ok] B2: a = 221: cyclic estimator has no support outside ACAG
[ok] B2: a = 221: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 221: every boundary mean is exactly 1
[ok] B2: a = 221: cyclic population parse is (974,203,423)
[ok] B2: a = 222: cyclic estimator has no support outside ACAG
[ok] B2: a = 222: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 222: every boundary mean is exactly 1
[ok] B2: a = 222: cyclic population parse is (974,203,423)
[ok] B2: a = 223: cyclic estimator has no support outside ACAG
[ok] B2: a = 223: cyclic constant means (651184,1547192,311992)/1601
[ok] B2: a = 223: every boundary mean is exactly 1
[ok] B2: a = 223: cyclic population parse is (974,203,423)
[ok] B2: cyclic-estimator spectrum margin is exactly 349/3202 > 1/10
[ok] C: 13 grid lags 100,...,1300 < L-m4 = 1397
[ok] C: a = 200: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 200: unique overlap match s = a in [200,223]
[ok] C: a = 200: candidate g has length L and exact spectrum = estimate
[ok] C: a = 200: candidate g has exactly the rounded pair vector
[ok] C: a = 200: candidate g is balanced
[ok] C: a = 201: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 201: unique overlap match s = a in [200,223]
[ok] C: a = 201: candidate g has length L and exact spectrum = estimate
[ok] C: a = 201: candidate g has exactly the rounded pair vector
[ok] C: a = 201: candidate g is balanced
[ok] C: a = 202: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 202: unique overlap match s = a in [200,223]
[ok] C: a = 202: candidate g has length L and exact spectrum = estimate
[ok] C: a = 202: candidate g has exactly the rounded pair vector
[ok] C: a = 202: candidate g is balanced
[ok] C: a = 203: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 203: unique overlap match s = a in [200,223]
[ok] C: a = 203: candidate g has length L and exact spectrum = estimate
[ok] C: a = 203: candidate g has exactly the rounded pair vector
[ok] C: a = 203: candidate g is balanced
[ok] C: a = 204: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 204: unique overlap match s = a in [200,223]
[ok] C: a = 204: candidate g has length L and exact spectrum = estimate
[ok] C: a = 204: candidate g has exactly the rounded pair vector
[ok] C: a = 204: candidate g is balanced
[ok] C: a = 205: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 205: unique overlap match s = a in [200,223]
[ok] C: a = 205: candidate g has length L and exact spectrum = estimate
[ok] C: a = 205: candidate g has exactly the rounded pair vector
[ok] C: a = 205: candidate g is balanced
[ok] C: a = 206: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 206: unique overlap match s = a in [200,223]
[ok] C: a = 206: candidate g has length L and exact spectrum = estimate
[ok] C: a = 206: candidate g has exactly the rounded pair vector
[ok] C: a = 206: candidate g is balanced
[ok] C: a = 207: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 207: unique overlap match s = a in [200,223]
[ok] C: a = 207: candidate g has length L and exact spectrum = estimate
[ok] C: a = 207: candidate g has exactly the rounded pair vector
[ok] C: a = 207: candidate g is balanced
[ok] C: a = 208: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 208: unique overlap match s = a in [200,223]
[ok] C: a = 208: candidate g has length L and exact spectrum = estimate
[ok] C: a = 208: candidate g has exactly the rounded pair vector
[ok] C: a = 208: candidate g is balanced
[ok] C: a = 209: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 209: unique overlap match s = a in [200,223]
[ok] C: a = 209: candidate g has length L and exact spectrum = estimate
[ok] C: a = 209: candidate g has exactly the rounded pair vector
[ok] C: a = 209: candidate g is balanced
[ok] C: a = 210: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 210: unique overlap match s = a in [200,223]
[ok] C: a = 210: candidate g has length L and exact spectrum = estimate
[ok] C: a = 210: candidate g has exactly the rounded pair vector
[ok] C: a = 210: candidate g is balanced
[ok] C: a = 211: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 211: unique overlap match s = a in [200,223]
[ok] C: a = 211: candidate g has length L and exact spectrum = estimate
[ok] C: a = 211: candidate g has exactly the rounded pair vector
[ok] C: a = 211: candidate g is balanced
[ok] C: a = 212: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 212: unique overlap match s = a in [200,223]
[ok] C: a = 212: candidate g has length L and exact spectrum = estimate
[ok] C: a = 212: candidate g has exactly the rounded pair vector
[ok] C: a = 212: candidate g is balanced
[ok] C: a = 213: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 213: unique overlap match s = a in [200,223]
[ok] C: a = 213: candidate g has length L and exact spectrum = estimate
[ok] C: a = 213: candidate g has exactly the rounded pair vector
[ok] C: a = 213: candidate g is balanced
[ok] C: a = 214: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 214: unique overlap match s = a in [200,223]
[ok] C: a = 214: candidate g has length L and exact spectrum = estimate
[ok] C: a = 214: candidate g has exactly the rounded pair vector
[ok] C: a = 214: candidate g is balanced
[ok] C: a = 215: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 215: unique overlap match s = a in [200,223]
[ok] C: a = 215: candidate g has length L and exact spectrum = estimate
[ok] C: a = 215: candidate g has exactly the rounded pair vector
[ok] C: a = 215: candidate g is balanced
[ok] C: a = 216: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 216: unique overlap match s = a in [200,223]
[ok] C: a = 216: candidate g has length L and exact spectrum = estimate
[ok] C: a = 216: candidate g has exactly the rounded pair vector
[ok] C: a = 216: candidate g is balanced
[ok] C: a = 217: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 217: unique overlap match s = a in [200,223]
[ok] C: a = 217: candidate g has length L and exact spectrum = estimate
[ok] C: a = 217: candidate g has exactly the rounded pair vector
[ok] C: a = 217: candidate g is balanced
[ok] C: a = 218: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 218: unique overlap match s = a in [200,223]
[ok] C: a = 218: candidate g has length L and exact spectrum = estimate
[ok] C: a = 218: candidate g has exactly the rounded pair vector
[ok] C: a = 218: candidate g is balanced
[ok] C: a = 219: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 219: unique overlap match s = a in [200,223]
[ok] C: a = 219: candidate g has length L and exact spectrum = estimate
[ok] C: a = 219: candidate g has exactly the rounded pair vector
[ok] C: a = 219: candidate g is balanced
[ok] C: a = 220: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 220: unique overlap match s = a in [200,223]
[ok] C: a = 220: candidate g has length L and exact spectrum = estimate
[ok] C: a = 220: candidate g has exactly the rounded pair vector
[ok] C: a = 220: candidate g is balanced
[ok] C: a = 221: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 221: unique overlap match s = a in [200,223]
[ok] C: a = 221: candidate g has length L and exact spectrum = estimate
[ok] C: a = 221: candidate g has exactly the rounded pair vector
[ok] C: a = 221: candidate g is balanced
[ok] C: a = 222: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 222: unique overlap match s = a in [200,223]
[ok] C: a = 222: candidate g has length L and exact spectrum = estimate
[ok] C: a = 222: candidate g has exactly the rounded pair vector
[ok] C: a = 222: candidate g is balanced
[ok] C: a = 223: (2.3) equals (2.4) at all 13 lags
[ok] C: a = 223: unique overlap match s = a in [200,223]
[ok] C: a = 223: candidate g has length L and exact spectrum = estimate
[ok] C: a = 223: candidate g has exactly the rounded pair vector
[ok] C: a = 223: candidate g is balanced
[ok] C: every positive pair value is > 1/4 from a half-integer (family min 0.3607)
[ok] C: a = 221 population pair vector equals the note's exact list
[ok] C: a = 221 rounded pair vector equals the note's list
[ok] C: including x=0, every family member still uniquely matches s = a (x=0 margin min 0.3732 > 1/4)
[ok] C: (2.3) equals the definition by brute force on 76 small instances
[ok] D: A^L C (h = L+1): spectrum parse fails
[ok] D: doubled A^(2L-10) C A^8 C (h = 2L): spectrum parse fails
[ok] D: blocks witness at L = 1600 has h = L and parses (400,400,800)
[ok] D: scaled witness A^408 C^408 A^408 G^408 (h = 1632) parses (400,400,800)
[ok] D: scaled witness pair vector matches no split on its own 12 lags (branch abstains)
[ok] D: scaled witness pair values are off half-integers (min margin 19/102), so the good-event rounding is the population rounding
[ok] D: blocks witness at L = 800 abstains at the length gate
[ok] D2: A^L C cyclic population parse fails
[ok] D2: doubled family cyclic population parse fails
[ok] D2: blocks witness cyclic population parse (400,400,800)
[ok] D2: scaled witness cyclic population parse (400,400,800)
[ok] E: in the note's lambda model, -32(h-L)/h > -3/2 iff 61h < 64L (h <= 1678 at L = 1600): the range is NECESSARY there
[ok] E: A^211 C^589 A^212 G^589 (h = 1601 < 64L/61) does NOT parse (lambda model): the identity does not hold for every truth in the range
[ok] E: A^211 C^589 A^212 G^589 also does NOT parse under the branch's cyclic estimator (rounded sum 1601 != L)
[ok] E: the scaled witness shows the identity can hold with h > L
[ok] F: pair Bernstein denominator 32.5311 <= 33 (exact)
[ok] F: at eps = 1/(10L) the exponent n*eps^2*L equals (1/100)*n/L
OK: all independent abstention-audit checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs above.

## 8. Corrected statements collected

1. **Spectrum population (branch, $h>L$):** use the cyclic mean of
   §2.1; for the family use
   $(651184,1547192,311992)/1601$, boundary exactly $1$, margin
   $349/3202$. The $\lambda$ values in the note's §3.2 are the
   non-wrapping placement model.
2. **Grid lags:** include $x=0$ ($x_j=jW$, $j\ge0$, $x_j<L-m_4$) per
   the audited Lemma 4.4; Theorem A survives (verified).
3. **Concentration:** replace the quoted $\varepsilon=1/(4L)$ lemma
   and $h=L$ pair conditioning by the repaired fixed-$L$ thresholds
   of §3 (existence is enough; $n$ is the maximum of four finite
   quantities and is $\ge C_0N^*$ by construction).
4. **Parse identity:** necessary-only in the $\lambda$ model;
   universal satisfiability for $h<64L/61$ is false
   ($A^{211}C^{589}A^{212}G^{589}$). Delete/qualify the §4
   parenthetical and §8 ledger sentence accordingly.
5. **Named families:** scope "does not refute" to the
   population/good-event mechanism; test the scaled witness on its
   own lags.

## 9. Ledger

- **Question.** Is the blocks-branch abstention note correct: (1)
  membership of $S_a$ in $C_{506}(1600)$; (2) parse to
  $(974,203,423)$ with unique wrong match $g_a$ passing all checks;
  (3) concentration at $n\ge C_0N^*(1601,1600,2^{-u})$ for every
  $C_0$, refuting full (P-sound); (4) slice/home-class immunity and
  the named families; (5) satisfiability of the parse identity for
  every truth with $|S|<64L/61$; (6) whether its verifier tests what
  it names?
- **Result.** Theorem A is correct with repairs: the family is in
  class, parses (in the branch's actual cyclic population) to
  $(974,203,423)$, uniquely matches the wrong verified $g_a$, and
  outputs it with probability $\ge1-2^{-u}$ at some
  $n\ge C_0N^*$ for every $C_0$ — full (P-sound) for ACAG is refuted
  at every $C_0$, while the $|S|=L$ slice and home-class
  (P-complete) stand untouched. Claim 5 as stated is **FAIL**
  (necessary-only; explicit $h=L+1$ counterexample in both
  population models). The audited verifier's exact core reproduces,
  with two mislabelled population/lag checks (§6).
- **Epistemic class.** Independent audit (re-derivation) of a
  research note, with exact bounded computations as supplementary
  evidence. No Lean, no formalization.
- **Assumptions.** Exactly $\varepsilon=1/20$; scope lock as in the
  header; Definitions P/V and $X10'$ as audited; the ACAG branch
  and Theorem A1 front end as audited (cyclic-in-read spectrum);
  imported slice/completeness at their audited statements.
- **Evidence.** Re-derived proofs in §§1–6; my verifier's exact
  checks in §7 (all-24 fibre distinctness, cyclic populations,
  direct pair counts, correct lag sets, counterexample); audited
  verifier rerun read-only, §6 output reproduced exactly.
- **Failed approaches.** In the audited note: the $\lambda$-model
  spectrum derivation for $h>L$ (wrapped placements), the universal
  parse-identity satisfiability, and the scaled-witness lag set in
  its verifier. In this audit: my first draft verifier enumerated
  four-block parameters by building words (infeasible); replaced by
  the exact rational equivalence plus the explicit counterexample.
- **Recommended next packet.** (i) Independent audit of this audit,
  especially the cyclic-population correction. (ii) A
  branch-specific rejection test in the note's §5.3 sense, or proof
  none exists — Theorem A (as repaired) shows the present self-check
  cannot serve. (iii) If the slice branch is kept in composition,
  it must not be scheduled as a (P-sound) branch for $|S|>L$; the
  universal $(GUARD)$ route remains the separate open path.
- **Branch and commit.** `research/506-s49-baaudit-20261211`; this
  note and `verify_506_full_read_blocks_abstain_audit.py` at the
  commits shown by `git log -1` on the branch.
