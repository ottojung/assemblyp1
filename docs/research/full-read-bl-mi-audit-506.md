# Independent audit of the MI note for the `L < h < 2L` length guard (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit, not the author's note. Overall verdict: PASS with repair.**
The repairs are textual/expository (Section 0 and Sections 2-3 below); no audited
statement changes truth value, no counterexample to the MI note was found, and
true-scale MI in `R_res(u)` and `(GUARD)` for `L < h < 2L` remain OPEN exactly as
the MI note states. Session 50, 2026-12-12, branch
`research/506-s49-miaudit-20261212`, based on `origin/optimal-noisy` at
`ec1642b0` (fetched at audit start). Audited packet, read out of the object
store from `origin/research/506-s49-mi-20261212`: note
`docs/research/full-read-bl-mi-506.md` and verifier
`docs/research/verify_506_full_read_bl_mi.py` at head `3a508d92` (verifier
commit `9031070e`, earlier work `e4bc4bc5`). Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript or
slide change, no merge, no GitHub post. This audit does not complete milestone
2, does not discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used at their stated scope:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
`docs/research/full-read-bl-mi-506.md` at `3a508d92` and
`docs/research/verify_506_full_read_bl_mi.py` at `9031070e` on
`origin/research/506-s49-mi-20261212` (audited objects, plain paths because
they are not yet on `origin/optimal-noisy`);
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) (Section 3.2 exact MI
definition and existential reading via Theorem G1c, Section 3.4 small-count
lemma with constant `16`, Proposition 3.3 imported for `L <= 17`);
[full-read-bl-guard3-audit-506.md](full-read-bl-guard3-audit-506.md) and
[full-read-bl-guard3-reaudit-506.md](full-read-bl-guard3-reaudit-506.md)
(factor-`L` finding, MI stated exactly);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) (Theorem S of guard4,
`E*`, Lemma 4.1 `W_block >= 1/h`, Lemma 4.3 lag integrality on `E_9`, letter
route for `18 <= L <= 11856`, `Psi_2` shift to exponent `u+2`);
[composition3-promise-506.md](composition3-promise-506.md) (`C_506`, `N*`,
`X5` items 1-4 in particular `X5(2)` with `c_B = 1/52500`, `X5(5)` and `X10'`
open).

Naming note: the MI note's Section 5 small-count theorem is also called
"Theorem S" there. Below it is called **MI-Theorem S** to distinguish it from
guard4's Theorem S (weak soundness of `Psi_2` off `E*`).

Companion finite verifier:
[verify_506_full_read_bl_mi_audit.py](verify_506_full_read_bl_mi_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision; imports nothing
from the shipped verifier). Recorded output is in Section 4.

Labels: **proved** (argument re-derived here), **imported** (proved in a named
accepted note at its stated scope), **verified finite** (exact bounded
computation, evidence only unless the finite check is the whole parametric
formula), **finding**, **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | MI note Sections 2-5 (structural lemmas, proved MI outside the residual), exact constants, and the two claimed slip-fixes (Section 3 count; `(h/L)^2` factor in Section 6.1) | **PASS.** Lemma D, Lemma P, the `d=2,3` exclusion, Theorem L under (LARGE) with constant `4`, and MI-Theorem S with constant `4` and exponent `c<=1000` all re-derive exactly. Both slips are fixed correctly in the head text: the `(2,1)` count is now `L_1` `C->C` transitions (total `3L_1=L`), and the Section 6.1 threshold equivalence now carries the exact `L^2/h^2` factor (Section 1). |
| 2 | Section 6.3 template family `S_a=Q^aP`: primitivity and `C_506` membership, `Delta=0`, order-1 equal / order-9 differing data, marker recovery, the all-`a>=A1`, all-`u>=3` certified failure at `B=h`, letter gap, and scope of the conclusion | **PASS with repair** (expository only). Every stated property is true and is rechecked independently below: `M0=490`, sites `20,37`, `36` differing patterns with `|delta_w|=1`, `q_w>=2`, `Nred_w=-delta_w`, `W_block=68/h`, `A1=502843320`. Two compressed steps in the note should be spelled out at integration (repairs **R2a/R2b**, Section 2): the lag source/destination reindexing in `S_a`, and exclusion of wrap-around starts in the recovery else-case. The conclusion is scoped correctly: it refutes MI at the `X5(2)`-certified scale `n0` in `R`; it does not refute true-scale MI or `(GUARD)` (Section 2.6). |
| 3 | Section 7, the status line / Sections 0, 6.4, 9 labels, and reproduction of the shipped verifier's recorded output | **PASS with repair** (scope qualifications only). The run family, `R_res(u)` OPEN, `R_bad^cert(u)` certified-only, `(GUARD)` OPEN, `X10'` OPEN, and the conditional `X5(5)` remark are all labelled correctly in substance, and the shipped verifier output reproduced **byte-identically** (Section 3.3). Repairs **R3a-R3c**: cite the run family's lag detection by its direct gap (not guard4 Lemma 4.3, which is on `E_9`); qualify "remaining case"/"outside `R_res(u)`" sentences to the `Delta=0` (`R`) analysis rather than all off-`E_9` pairs; and strengthen or soften the shipped `[G]` exhaustive-search evidence step (its conclusion is true by this audit's proper two-sided enumeration). No label change alters an OPEN/proved status. |

Merge safety (checked separately, Section 3.4): `git merge-tree` of
`origin/research/506-s49-mi-20261212` (`3a508d92`) into the newest
`origin/optimal-noisy` at audit start (`ec1642b0`) exits cleanly with no
conflicts (tree `9eeb4496`); the branch adds exactly the two MI files on merge
base `69d374ad`.

## 1. Item 1: Sections 2-5 and the two slip-fixes — PASS

Setting throughout the MI note: `L>=18`, `eps=1/20`, `lambda=14/15`,
`C_0=2^40`, `Lambda_9=10^4`, `u>=3`, `B>=h>L`, certified scale
`n0=C_0 h^4 u/(52500 L)` from imported `X5(2)`. MI is read in the guard3
existential sense: one differing coordinate (letter for MI-UM, or
`w in supp_9(g)` for MI-9) satisfying its conjunction suffices for
`Psi_9` soundness (guard3 Theorem G1c). This reading is what makes the
Section 6.1 complement `R_res(u)` below correct.

### 1.1 Lemma D (divisibility) and Lemma P (period transfer)

Re-derived exactly. `Delta_{s,a,b}=0` is `C_S/h=C_g/L`, i.e.
`L_1 C_S=h_1 C_g` after cancelling `d=gcd(L,h)`; coprimality gives
`h_1|C_S`, `L_1|C_g`. Summing over the first letter gives
`p_a(g),p_a(S) in (1/d)Z` and `p_a(S)=p_a(g)`. If `d=1` every frequency is an
integer summing to `1`, so `g` (hence `S`) is constant, contradicting
primitivity at `h>=L>=18`; hence `d>=2`. Lemma P: period `p` of `g`
(`1<=p<=8`) gives `R_g(p;b,a)=0` for `b!=a`, hence by `Delta=0`
`R_S(g_0+p;b,a)=0` for `b!=a`, i.e. shift-`t` invariance of `S` for
`t=g_0+p`. Here `0<t<=h-18+8<h`; shift-invariance under `t` implies
invariance under `gcd(h,t)<=t<h` (the invariance group is the subgroup
generated by `t` in `Z_h`), contradicting primitivity. Both lemmas are
correct as stated, with no hidden use of `L<2h` or of order-9 data.

### 1.2 Section 3: `d=2,3` impossible — and the corrected count

Letter counts are `k_a=d p_a(g)`, nonnegative integers summing to `d`.
For lag `1`, `C_g(1;b,a)=L_1 K^{(1)}_{b,a}` with all row and column sums
over the support equal to the corresponding `k_a` (cyclic stationarity)
and `sum K^{(1)}=d`. The cases are:

- `d=2`, `(1,1)`: `K^{(1)}` is a permutation matrix; the successor map is
  the identity (constant `g`, excluded) or the swap (period `2`, killed by
  Lemma P). Correct.
- `d=3`, `(1,1,1)`: the successor permutation's forward orbit of the first
  letter is the whole cyclic word, hence visits all three support letters,
  so it is a `3`-cycle and `g` has period `3` (Lemma P). Correct.
- `d=3`, `(2,1)`: with support `{A,C}`, `k_A=1`, `k_C=2`, and
  `x=K^{(1)}_{A,A}`, row/column sums force
  `K=[[x,1-x],[1-x,1+x]]`. `x=1` gives no `AC/CA` adjacency, impossible
  cyclically. For `x=0`: `K=[[0,1],[1,1]]`, so the transition counts are
  `L_1` of `C->A`, `L_1` of `A->C`, and **`L_1` of `C->C`**, totalling
  `3L_1=L`. The lag-2 `A..A` count equals the number of length-1 `C`-runs,
  lies in `[0,L_1]`, is divisible by `L_1`, and is not `L_1` (that would
  give `C`-count `L_1 != 2L_1`); hence it is `0`, every `C`-run has length
  exactly `2`, `g` has period `3`, and Lemma P applies.

**Slip-fix verdict (Section 3 count): fixed correctly.** The session-49
draft (`e4bc4bc5`) stated `2L_1` `C->C` transitions, contradicting its own
matrix `K_CC=1` (count `=L_1 K_CC=L_1`) and the total `3L_1`. Head
`3a508d92` states `L_1` and the total, which is the count re-derived above
and checked as an exact matrix identity in verifier block [B]. The finite
`[D]` patterns in the shipped verifier and [B] here are evidence only; the
proof above is for all `L_1`, as the note says. Consequently every pair in
`R` has `d>=4`. No other partition of `2` or `3` over four letters exists.

### 1.3 Section 4: Theorem L under (LARGE), constant `4`

For a differing `w in supp_9(g)`, `c=c_9(w;g)>=1`,
`Nred=L_1 c_S-h_1 c != 0`, `gap_w=|Nred|/(d L_1 h_1)`. Direct expansion at
`n0` gives, exactly (verifier [A], 9 tuples):

```
tau_w^2/(gap_w/2)^2
  = 4 Lambda_9 52500 (c+1)(u+B_w) L^2 / (C_0 u d^2 h^2 Nred^2)
  <= 4 Lambda_9 52500 (c+1)(1+B_w/u) / (C_0 d^2).
```

The second line drops `(L/h)^2<1` and `Nred^2>=1`. With `c<=L`,
`B_w<=Bmax(L)=ceil(log2(2L))`, and `1+B_w/u<=1+Bmax(L)/3` for `u>=3`, the
ratio is `<1` exactly under

```
d^2 > 4 Lambda_9 52500 (L+1)(3+Bmax(L)) / (3 C_0).        (LARGE)
```

This is the claimed factor-`4` sharpening of guard3's constant `16`: guard3
used `n>=C_0 L^3 u/52500` and `(gap/2)^2>=d^2/(16L^4)` (the `h<2L` loss),
while the exact gap and the `B>=h` scale `n0` give the identity above. The
audit recomputed the identity and the bound symbolically in `Fraction`
arithmetic; there is no missing factor.

Exponent part: with `Gamma=gap_w>=Gamma_0=d/(Lh)=1/(dL_1h_1)`,
`f_w<=1`, `Gamma<=1`, the Bernstein denominator in MI-9 is at most
`400(1+1/L)+17/30`, so directly (no joint monotonicity in `(f_w,Gamma)`
needed, as the head text now says)

```
E >= n0 Gamma_0^2 / (4*(400(1+1/L)+17/30)) > n0 Gamma_0^2/1700
  >= C_0 u d^2/(52500*1700*L),
```

since `4*(400*19/18+17/30)=76102/45<1700` for `L>=18` and
`n0 Gamma_0^2=C_0 u d^2 h^2/(52500 L^3)>=C_0 u d^2/(52500 L)`.
With `ln2<1` (`e>8/3>2`) and `u/(u+1)>=3/4`, the exponent condition follows
from `(3/4)C_0 d^2>=52500*1700*L`, which (LARGE) implies because
`(L+1)(3+Bmax(L))/L>=9` for `L>=18` (as `Bmax>=6` and `(L+1)/L>1`), whence
`Lambda_9 (L+1)(3+Bmax)>=90000 L>=1700 L` with factor `>50` to spare.
Monotonicity in `n` (threshold decreases, exponent grows linearly) then
lifts the bound from `n0` to every `n>=C_0 N*(B,L,2^-u)`, `B>=h`. The
diagnostic `L=11857`, `Bmax=15`, holds for `d=12` and fails for `d=11`
(exact `Fraction`, verifier [A]) matches the note. Theorem L is correct.

### 1.4 Section 5: MI-Theorem S for small counts, constant `4`

Threshold: the same identity (1) gives ratio `<1` exactly under
`4 Lambda_9 52500 (c+1)(u+B_w) < C_0 u d^2` (dropping `(L/h)^2<1` and
`Nred^2>=1` only strengthens this). Exponent: writing the denominator
bound with `f_w<=F_w+Gamma` as `400(c+1)/L+(400+17/30)Gamma`, the function
`Gamma^2/(A+K Gamma)` is increasing in `Gamma>0`, so evaluation at
`Gamma_0=d/(Lh)=1/(L h_1)<=1/(2L)` (using `h_1>=2`) is valid. The next
round `K/2=(400+17/30)/2=12017/60<201` gives the note's denominator
`400(c+1)+201` (this one-step rounding is implicit in the MI note; it is
exact and is checked in verifier [A]). Hence

```
E >= C_0 u d^2 / (210000*(400(c+1)+201)) >= (u+1) ln 2
```

whenever `c<=1000`, `d>=1`, `u>=3`, because `C_0*3/4 >= 210000*400601`
exactly. Closed-form maxima recomputed independently:
`Bmax(1,2,3)=3138`, `Bmax(1,4,3)=12562`, `Bmax(1,4,5)=20938`, and for
`c=1,d=4,u=3` the condition really is `B_w<=12562`, i.e.
`L<=2^12561` — finite in `L` at fixed `d,u`, exactly as the note warns.
MI-Theorem S is correct, including its stated range.

### 1.5 Section 6.1 residuals and the `(h/L)^2` slip

With Theorems L and MI-Theorem S in hand, the exact complement inside `R`
is correctly

```
R_res(u) = { (S,g) in R : (LARGE) fails, and every differing w in supp_9(g)
                           has c_w>1000 or
                           4 Lambda_9 52500 (c_w+1)(u+B_w) >= C_0 u d^2 }.
```

Outside `R_res(u)` (inside `R`) MI in the guard3 existential sense is
proved: either (LARGE) proves every differing `w`, or some differing `w`
meets MI-Theorem S. Inside `R_res(u)` true-scale MI is correctly left OPEN
(the two theorems are sufficient, not necessary).

**Slip-fix verdict (`(h/L)^2` factor): fixed correctly.** The session-49
draft's threshold-failure condition omitted the length ratio. The head
text states the exact equivalence

```
ratio>1  iff  4 Lambda_9 52500 (c_w+1)(u+B_w) L^2 > C_0 u d^2 h^2 Nred_w^2,
```

which is the identity of Section 1.3 rearranged, and verifier [A] checks
the equivalence on tuples on both sides of `1`. The inclusion
`R_bad^cert(u) subset R_res(u)` also re-derives with the factor present:
ratio `>1` implies
`4 Lambda_9 52500 (c_w+1)(u+B_w) > C_0 u d^2 Nred_w^2 (h/L)^2 >= C_0 u d^2`
(since `Nred_w^2>=1` and `(h/L)^2>1`), so the MI-Theorem S threshold fails
for every differing `w` regardless of `c_w`; and (LARGE) cannot hold, since
Theorem L would then give ratio `<1` at `n0`. For `c_w<=1000` the exponent
at `n0` always holds (MI-Theorem S proof), so certified failure there is
exactly threshold failure. Item 1 is therefore **PASS** with no repair
beyond the naming note above.

## 2. Item 2: Section 6.3 template family — PASS with repair (expository)

Template: `Q` length `M0=490`, sites `q1=20,q2=37`, `Q[q1]=A`, `Q[q2]=C`;
`P` swaps the two site symbols. Family for `a>=2`:
`g_a=Q^{a-1}P` (`L=aM0`), `S_a=Q^aP` (`h=(a+1)M0`), so
`d=M0`, `g_0=M0`, `L_1=a`, `h_1=a+1`, `Delta=0` is claimed at lags
`M0+s` in `S_a` versus `s` in `g_a`, `s=1..8`.

### 2.1 Template facts (verifier [D])

Recomputed from the string, independently of the shipped code:
`q1-8>=0`, `q2+8<M0` (radius-8 neighbourhoods inside the block),
consecutive site distance in `QQQ` is exactly `17` (within-block), and the
cross-boundary distance `M0-17=473>=17`; hence a length-9 window covers at
most one site. For every `s=1..8` the site-1 neighbours are mixed and the
site-2 neighbours are the swapped pair; the per-site lag variations are
`delta_1(s)=e_{(C,C)}-e_{(A,A)}` in both mixed orientations and
`delta_2(s)=e_{(A,A)}-e_{(C,C)}`, summing to zero for every ordered pair.
Equivalently the cyclic lag-`s` counts of `P` and `Q` agree for all
`s=1..8` (checked directly). The marker `K=Q[54:78]` occurs in each of
`QQ`, `QP`, `PQ` exactly at starts `54,544` (i.e. `54 mod 490`), and in
`QPQ` at `54,544,1034`; the shipped verifier checks `QQ` and `QPQ`, from
which `QP` (prefix) and `PQ` (substring at `490`) follow by the same
inference — this audit checks all three pairs directly. Per-block 9-mer
contributions by starting block (using only the common first `8` letters
of the next block) give exactly `36` patterns with `delta_w!=0`,
`|delta_w|=1` on all of them, and `q_w>=2` in fact on all of them (note
claims `>=1`, in fact `>=2`; both true).

### 2.2 Lag attribution — repair R2a (spell out the reindexing)

The note's per-block function is

```
F_s(v) = Common_s + sum_j [ e_{(Q[q_j-s],v_j)} + e_{(v_j,Q[q_j+s])] },
```

with `Common_s` the sum over offsets where neither endpoint is a site.
This is exactly the cyclic lag-`s` count of the block word (`Q` or `P`)
as a standalone word. For `g_a` (lag `s`), a site as second endpoint lies
in the same block (predecessor offset `q_j-s`, no wrap), so grouping by
first block gives `(a-1)F_s(Q)+F_s(P)`. For `S_a` (lag `M0+s`), a site as
first endpoint contributes by first-block type, while a site as second
endpoint lies in the *next* block and contributes by destination-block
type. The note's sentence "summing over all blocks cyclically reindexes
its contribution to that next block" is correct but compressed: the
cyclic successor map on blocks sends `a` `Q`-blocks and one `P`-block to
destinations of the same type counts (`a` `Q`, one `P`), so both roles
total `a F_s(Q)+F_s(P)`. Since `F_s(P)=F_s(Q)` by Section 2.1, the totals
are `a F_s` and `(a+1)F_s`, frequencies agree, and
`Delta_{s,a,b}=0` for all `s,a,b` (all four letters; `G,T` counts are zero
on both sides). Order-1 equality is immediate (`P,Q` have identical
letter counts) and also follows by summing `Delta=0` over `b`.

**Repair R2a (textual):** replace the single reindexing sentence with the
source/destination count just given. No statement changes. Verifier [E]
checks both totals directly at `a=2,3,4`.

### 2.3 9-mer attribution

Windows covering a site start in `[q_j-8,q_j]` and end by offset `45<M0`,
hence lie inside their starting block; windows crossing a boundary cover
only offsets `<=7` of the next block (no site, since `q1=20`), hence use
only the common template prefix. Therefore, with `q_w,delta_w` from
Section 2.1,

```
c_g(w)=a q_w+delta_w,   c_S(w)=(a+1) q_w+delta_w,
Nred_w = a[(a+1)q_w+delta_w]-(a+1)[a q_w+delta_w] = -delta_w.
```

For `a>=2`, `q_w>=1` gives `c_g(w)>=1` on every `delta_w!=0` pattern, so
exactly the `36` patterns differ at order 9 and the pair is not in `E_9`.
Checked by brute force at `a=2,3,4` in verifier [E] (formulas for every
`w`, differing set exactly the template delta set).

### 2.4 Marker / `C_506` recovery — repair R2b (exclude wrap starts)

`K` occurs in `S_a` exactly at aligned starts `54 mod M0` (every length-24
window lies in `QQ`, `QP`, or `PQ`, Section 2.1). Any occurrence of `P` as
a length-`M0` window has `K` at relative offset `54`, hence starts at
`0 mod M0`; aligned blocks equal `P` only for the unique `P` block. So `P`
occurs exactly once, at `aM0`. Consequently site-1 positions (offset `20`)
carry `C` exactly at `p_1=aM0+20` and `A` elsewhere; site-2 positions
(offset `37`) carry `A` exactly at `p_2=aM0+37` and `C` elsewhere.

Distinctness of cyclic `(L-1)`-mers: the first `K` in `W_r` is at offset
`d=(54-r) mod M0`, fully inside the window (`d+24<=513<=aM0-1` for
`a>=2`), and there are no spurious `K` occurrences, so the pattern
determines the phase `r mod M0`. The three recovery cases are
distinguishable from pattern + phase (site-phase offsets are determined by
the phase, and a deviant `C` at phase `20` resp. `A` at phase `37` is
unique if present): containing `p_1` recovers `r=p_1-o_1`; else containing
`p_2` recovers `r=p_2-o_2`; else the complement (length `M0+1`) contains
both `p_1,p_2`.

**Repair R2b (textual):** in the else-case add the exclusion of
wrap-around starts that the interval claim needs. The complement interval
of `M0+1=491` positions starting at `c` contains both sites only if the
forward distances from `c` to `p_1` and to `p_2` are both `<=M0`. For
`a>=2`, `p_1=aM0+20>=1000>491`. If `c in (p_1,p_2]`, the forward distance
to `p_1` is `>=h-17>491`; if `c>p_2`, the forward distance to `p_1` is
`(h-c)+p_1>=p_1+1>491`. Hence no wrap-around start works, and
`c in [p_2-M0,p_1]` as integer representatives, an interval of
`474=M0-16` consecutive residues. On it `r=c-(L-1)` has
`r mod M0=(c+1) mod M0`, injective since the span `473<M0`; equal patterns
have equal phase, hence equal `c`, hence equal `r`. The recovery is
therefore injective for every `a>=2`, as claimed; verifier [E] additionally
implements this decode literally and recovers every `r` at `a=2,3`
(finite evidence for the argument, not a substitute for it).

Distinct `(L-1)`-mers then give primitivity (a nontrivial shift invariance
would repeat an `(L-1)`-mer) and singleton own-length `L`-spectrum fibre
by the imported guard3 criterion (each `(L-1)`-mer occurs once, so each
`L`-window's `(L-1)`-prefix is unique in the spectrum and the successor
cycle is forced). Hence `S_a in C_506(L)` and `(S_a,g_a) in R` for every
`a>=2`. This part of the note is correct modulo R2b's two added sentences.

### 2.5 All-`a` certified failure, uniform in `u`

With `Dmax=1`,

```
A1 = floor(C_0 M0^2/(Lambda_9*52500)) + 3 = 502843320
```

recomputed exactly (floor term `502843317`). For `a>=A1` and a differing
`w`: `c_g(w)=a q_w+delta_w>=a-1>1000`, so MI-Theorem S does not apply.
(LARGE) fails at `A1` in the exact integer form
`M0^2*3C_0 <= 4 Lambda_9 52500 (L+1)(3+Bmax(L))` at `L=A1 M0`, and the
right side is nondecreasing in `L` (`L+1` increases, `Bmax` is a ceiling
log, nondecreasing), so it fails for all `a>=A1`. Hence
`(S_a,g_a) in R_res(u)` for every `u>=3` (the `c_w>1000` branch is
`u`-independent). At `n0` with `B=h`, `d=M0`, `Nred_w^2=1`:

```
ratio_w(u) = 4 Lambda_9 52500 (c_g+1)(u+B_w)L^2/(C_0 u M0^2 h^2)
           >= ratio_lower(a,w) := 4 Lambda_9 52500 (c_g+1)L^2/(C_0 M0^2 h^2),
```

using `(u+B_w)/u>=1` — uniform in `u`, with no dependence on how `B_w`
grows. Both factors of `ratio_lower` increase in `a`: `c_g+1` grows by
`q_w>=1` per step, and `(L/h)^2=(a/(a+1))^2` increases since
`(a+1)^2-a(a+2)=1`. Verifier [F] checks `ratio_lower(A1,w)>1` for all `36`
patterns by exact `Fraction` arithmetic from the template counts (minimum
ratio has numerator/denominator digit lengths `19/18`, matching the shipped
`[L]`), one-step increase `a=A1->A1+1` per pattern, and `ratio(u)>1` for
`u in {3,4,5,10,100}` as a finite illustration of the uniform factor. Hence
the MI-9 threshold fails at `n0` for every differing pattern, for all
`a>=A1`, all `u>=3`, at `B=h`; with zero order-1 gap, MI-UM also fails.
So MI evaluated at the certified scale is false in `R` for arbitrarily
large `L` at fixed `d=490`. Correct.

Letter gap: a length-`M0` window meets each offset class once; relative to
the template count vector, containing `p_1` only deviates by `(-1,+1)`,
`p_2` only by `(+1,-1)`, both or neither by `0`. Exactly `17` starts
contain `p_1` but not `p_2` and `17` contain `p_2` but not `p_1`
(intervals of `M0` starts with overlap `M0-17`), so the mean deviation is
`0` and `W_block(S_a)=(17*2+17*2)/h=68/h` exactly (guard4 Lemma 4.1 form;
checked by prefix sums at `a=2,3,4`). The letter gap
`lambda^2*68/h=13328/(225h)` is `<1/(250 sqrt L)` at `A1` by the squared
integer inequality `(13328*250)^2 L < (225h)^2`, and the ratio of the two
sides is proportional to `sqrt(a)/(a+1)`, whose square `a/(a+1)^2`
decreases for `a>=1` since `a(a+2)^2-(a+1)^3=a^2+a-1>0` (checked at `A1`).
Hence the imported lag route (all gaps zero) and the letter sufficient
condition do not settle the family. Correct, and the note correctly does
not claim the letter component accepts at the true scale.

### 2.6 Scope of the conclusion

Correctly scoped. The family refutes only the statement "MI at the
`X5(2)`-certified scale `n0` holds for all pairs in `R`, all `L`, all
`u>=3`, at `B=h`", i.e. no proof of MI in `R` from `X5(2)` alone. It does
not refute MI at `n>=C_0 N*(h,L,2^-u)` or `(GUARD)`: the conditional
remark re-derives as stated — under a hypothetical fixed
`N*<=K h^4 u/L`, the threshold ratio at `n=C_0 N*` is at least
`ratio_lower/(52500 K)` (from `n0/(C_0 N*)>=1/(52500K)`), which exceeds
`1` for large `a` depending on `K` (and on any enlarged constant in place
of `C_0`), since `ratio_lower` is unbounded in `a`. No such `K` is known
(`X5(5)` open), and the note labels this hypothetical throughout. Item 2
is therefore **PASS with repair R2a/R2b** (no statement changes).

## 3. Item 3: Section 7, status labels, shipped verifier — PASS with repair

### 3.1 Section 7 run family — repair R3a (cite the direct gap)

For `g=A^m C^m`, `S=A^{m+1}C^{m+1}` (`d=2`, order-1 equal), recomputed:
boundary patterns have `c_g=c_S=1`, `Nred=-1`; at `m=2^3200`,
`B_w=3202` and the exact threshold ratio at `n0,u=3` exceeds `1`
(numerator/denominator digit lengths `1927/1927`); and
`R_g(1;A,A)=(m-1)/(2m)`, `R_S(3;A,A)=(m-2)/(2m+2)`, unequal since the
cross-difference is `-4m+2!=0`. Hence the family is not in `R` and
MI-at-certified-scale fails for it at large `m` with `d=2` — correctly
labelled as outside `R`, not a refutation of `(GUARD)`.

**Repair R3a (citation):** the parenthetical "detected by the lag component
at the true scale by guard4's lag bound on `E_9`-type gaps" should cite the
direct gap instead. Guard4 Lemma 4.3 integrality (`>=1/h`) is proved on
`E_9`; the run family is off `E_9`. The conclusion nevertheless holds by
the same Bernstein bounds applied to the direct formula:
`|Delta_1(A,A)|=(4m-2)/(2m(2m+2))>=1/(2L)` for `m>=9` (checked at
`m=2^3200` in verifier [C]), which is the size the guard4 lag proof
consumes. Suggested wording: "detected by the lag component at the true
scale (direct gap `|Delta_1|>=1/(2L)` by the run counts, then guard4's lag
Bernstein bounds)". No conclusion changes.

### 3.2 Status line, Sections 0/6.4/9 labels — repairs R3b/R3c (scope qualifiers)

The load-bearing labels are all correct: proved range is exactly
Theorems L / MI-Theorem S outside `R_res(u)`; true-scale MI inside
`R_res(u)` OPEN; certified failure never called true-scale failure;
`(GUARD)` for `L<h<2L` OPEN (weak form at `L>=11857`, strong form still
needing candidate uniformity), `X10'` OPEN, tags/`U_aud'''`/`C=2^4149`
unchanged (rechecked: `125*2^40<2^4148<2^4149`), and the `X5(5)` remark
labelled hypothetical. Two sentences need scope qualifiers so they cannot
be read as discharging general off-`E_9` pairs:

- **R3b (Section 1.2):** "the off-`E_9` case with `Delta=0` and small
  letter gap is the remaining case. That remaining case is `R` intersected
  with `lambda^2 W_block<1/(250 sqrt L)`." Add: "*within the `Delta=0`
  analysis*; off-`E_9` pairs outside `R` (e.g. tiny nonzero lag gaps) are
  not discharged by Theorems L/MI-S and remain under the general MI
  hypothesis of guard4 Theorem S." The characterization of the
  `Delta=0` subcase itself is exact (summing `Delta=0` over `b` gives
  order-1 equality, hence membership in `R`).
- **R3c (Section 6.4):** "the weak form follows from `Psi_2` outside
  `R_res(u)` together with the imported `L<=11856` letter range." Qualify
  to "for pairs in `R\R_res(u)` the `Psi_9` route (at exponent `u+2`)
  follows; together with the imported `L<=11856` letter range this leaves
  `R_res(u)` (for `L>=11857`) and the general off-`E_9`/off-`R` MI cases
  open." The OPEN verdict for `(GUARD)` is unchanged either way.

The Section 6.3 preamble (single-defect and identical-neighbourhood failed
attempts) is motivational narrative, labelled "for the record", and is not
used in any proof; this audit neither relies on nor certifies it beyond
the template actually constructed. The sentence "Theorems L and S are
exactly the range that the `n0` argument can reach by those sufficient
conditions" is likewise read with its own qualifier ("by those sufficient
conditions"); the theorems are sufficient, not necessary, at either scale.

### 3.3 Shipped verifier reproduction and two evidence-step notes

The shipped verifier at `9031070e` (as in head `3a508d92`) was run as
`python3 docs/research/verify_506_full_read_bl_mi.py` from the audited
branch objects. Its output is **byte-identical** to the recorded block in
MI Section 8 (2868 bytes, exact diff empty), including the `[J]-[L]`
template lines and the `A1=502843320` parametric line. So the recorded
output reproduces.

Two evidence-step qualifications (neither affects any proof, both are
labelled "evidence only" in the MI note):

- Shipped `[G]` stores one representative `g` per AA profile and asserts
  primitivity for matching `S` words plus that representative. Its printed
  conclusion ("every match non-primitive on both sides") is **true** —
  this audit's proper two-sided enumeration (verifier [C]) finds `6`
  matching words on each side at `(16,20)`, all `6+6` non-primitive — but
  the shipped code alone does not prove the "both sides" wording. Repair:
  either adopt the two-sided counting or soften the printed line to the
  `S`-side statement the code proves.
- The `(40,44)` pair's membership in `R\R_res` follows directly once
  (LARGE) is checked at `d=4` (verifier [C]: `Bmax=7`, (LARGE) holds), not
  from MI holding alone. The MI note's sentence is elliptical here; the
  membership claim itself is correct.

### 3.4 Merge safety

`git merge-tree --write-tree --name-only origin/optimal-noisy
origin/research/506-s49-mi-20261212` at audit start
(`ec1642b0` into `3a508d92`) exits `0` with tree `9eeb4496` and no conflict
paths. Merge base is `69d374ad`; the MI branch adds exactly
`docs/research/full-read-bl-mi-506.md` and
`docs/research/verify_506_full_read_bl_mi.py` relative to that base, while
`origin/optimal-noisy` has since advanced by the guard4 integration on
disjoint paths. The MI branch therefore merges cleanly into the newest
`origin/optimal-noisy` checked here. No merge was performed by this audit.

## 4. Independent verifier output

`python3 docs/research/verify_506_full_read_bl_mi_audit.py` (about 3 s):

```
[ok] ln 2 < 1 via e > 8/3 > 2 (exact partial sum)
[ok] MI-9 ratio identity at n0, dropped-factor bound, and the exact (h/L)^2 threshold equivalence (9 tuples)
[ok] exponent denominator <1700; (L+1)(3+Bmax)>=9L and LAM9*(L+1)(3+Bmax)>=1700L on probe range (all-L step in note)
    NUMERIC-INT LARGE at L=11857: Bmax=15, rhs numerator/denominator digits=12/10
[ok] (LARGE) at L=11857 holds for d=12 and fails for d=11 (exact)
    NUMERIC-INT Bmax(c=1,d=2,u=3) = 3138
    NUMERIC-INT Bmax(c=1,d=4,u=3) = 12562
    NUMERIC-INT Bmax(c=1,d=4,u=5) = 20938
[ok] small-count exponent constant, 12017/60<201 rounding, and closed-form Bmax thresholds incl. the finite L<=2^12561 boundary (exact)
[ok] 125*2^40 < 2^4148 < 2^4149 (composition constants unchanged)
[ok] finite d=2 evidence (L1=2..6): lag1-divisible balanced => alternating
[ok] finite d=3 binary evidence (L1=2..4): lag1+lag2 divisible => period 3
[ok] finite d=3 ternary evidence (L1=2,3): lag1-divisible => period 3
[ok] Section 3 (2,1)-case count: K=[[0,1],[1,1]], C->C count is L1, total 3*L1 (the corrected count)
    NUMERIC-INT period-6 pair: differing 9-mers=6
[ok] period-6 pair (18,24): Delta=0, order-1 equal, MI-9 holds at n0,u=3
    NUMERIC-INT (40,44) pair: differing 9-mers=39, (LARGE) holds at d=4 (Bmax=7)
[ok] finite (40,44) pair: Delta=0, distinct 39-mers, MI-9 holds at n0, (LARGE) holds (hence in R \ R_res)
    NUMERIC-INT run family m=2^3200: Bw=3202, ratio digits=1927/1927
[ok] run family: Delta_1(A,A)!=0, |Delta_1|>=1/(2L) direct formula, boundary MI-9 threshold ratio>1 at n0 for m=2^3200 (exact)
    NUMERIC-INT (16,20): matching words g=6 S=6, primitive g=0 S=0
[ok] exhaustive binary-balanced (16,20): 6+6 matching words, all non-primitive on both sides (proper two-sided enumeration)
[ok] template: M=490, sites 20/37 (A->C, C->A in P), radius-8 inside block, consecutive site distance >=17
[ok] template lag variations: site1=e_CC-e_AA, site2=e_AA-e_CC, sum 0 for s=1..8 (mixed/swapped neighbours)
[ok] template: cyclic lag-s counts of P and Q agree for s=1..8
[ok] marker K=Q[54:78] occurs in QQ, QP, PQ exactly at starts 54 mod 490 (and in QPQ at 54,544,1034)
    NUMERIC-INT template: differing patterns=36, Dmax=1, min q_w=2
[ok] template 9-mers: 36 differing patterns, |delta_w|=1, q_w>=2 on all
[ok] family a=2,3,4 brute force: Delta=0, per-block lag and 9-mer formulas, distinct (L-1)-mers, marker/P uniqueness, W_block=68/h
[ok] recovery decode at a=2,3: phase + deviant/else-interval cases recover every start r (finite evidence for the all-a argument)
    NUMERIC-INT parametric: A1=502843320, L(A1) digits=12, min ratio_lower digits=19/18
[ok] parametric a>=A1: cg>1000, ratio_lower>1 at A1 and increasing in a, uniform in u>=3 at B=h; (LARGE) fails; letter gap below threshold
OK: all MI audit checks passed
```

Finite checks are evidence for the finite instances and for the
attribution formulas at `a=2,3,4` (recovery decode at `a=2,3`); the
all-parameter content is the analytic re-derivation in Sections 1-3 plus
the parametric formulas checked at `A1` and `m=2^3200` and proved monotone
in `a`/`u` there. The exhaustive `(16,20)` search is over binary balanced
words only, as in the MI note.

## Ledger

- **Question.** Independent audit of the MI note for the `L<h<2L` length
  guard (#506 milestone 2, exactly `epsilon=1/20`): Sections 2-5 with exact
  constants and the two slip-fixes; Section 6.3 template family in `R`
  (primitivity/`C_506`, `Delta=0`, order-1/order-9 data, marker recovery,
  all-`a>=A1` uniform-in-`u` certified failure, scope); Section 7/status
  labels and shipped-verifier reproduction. Verdict per item, exact
  counterexamples for any FAIL.
- **Result.** **Item 1 PASS; Item 2 PASS with repair; Item 3 PASS with
  repair. No FAIL and no counterexample to any audited MI-note statement.**
  Sections 2-5 re-derive exactly (Lemma D/P, `d>=4` in `R`, Theorem L and
  MI-Theorem S with constant `4`); both slips (Section 3 `C->C` count
  `L_1`, Section 6.1 `(h/L)^2` factor) are fixed correctly in head
  `3a508d92`. The Section 6.3 family is confirmed: for all `a>=2`,
  `(S_a,g_a) in R` with `S_a in C_506`, `Delta=0`, `36` differing 9-mers
  with `|delta_w|=1`, `Nred_w=-delta_w`, `W_block=68/h`; for all
  `a>=502843320`, all `u>=3`, at `B=h`, the MI-9 threshold ratio at the
  `X5(2)`-certified scale exceeds `1` at every differing pattern and
  (LARGE) fails, with letter gap `lambda^2*68/h<1/(250 sqrt L)`. This
  refutes only MI-at-certified-scale in `R`; true-scale MI in `R_res(u)`
  and `(GUARD)` remain OPEN, `X5(5)`/`X10'` open, tags unchanged. Repairs
  R2a/R2b (spell out lag reindexing and recovery wrap exclusion) and
  R3a-R3c (direct lag-gap citation for the run family; scope qualifiers
  for "remaining case"/"outside `R_res(u)`"; `[G]` evidence step) are
  textual only. The MI branch merges cleanly into the newest
  `origin/optimal-noisy` checked (`merge-tree` exit `0`, tree `9eeb4496`).
- **Epistemic class.** Independent audit: analytic re-derivations of the
  structural lemmas and constant-bearing theorems, exact finite
  recomputation (template, family instances `a=2,3,4`, recovery decode
  `a=2,3`, finite pairs, proper `(16,20)` enumeration), parametric exact
  checks (`A1`, `m=2^3200`), and a byte-identical reproduction of the
  shipped verifier output. Imported guard3/guard4/composition statements
  used at their audited scopes. No Lean, no milestone claim.
- **Assumptions.** The #506 scope lock at exactly `eps=1/20`; audited
  `X5(2)` (`c_B=1/52500`); guard3-fixed MI/`Psi_9` and Proposition 3.3;
  guard4 `Psi_2`/`Delta`/`W_block` and its `L<=11856` letter range. No
  `X5(5)` assumption (the conditional remark audited as hypothetical).
- **Evidence.** This note Sections 1-3; companion verifier output in
  Section 4 (all `[ok]`, `OK: all MI audit checks passed`); shipped
  verifier output reproduced byte-identically to MI Section 8;
  `merge-tree` clean (Section 3.4).
- **Failed approaches.** None for the audited claims: no counterexample
  was found to Sections 2-7 statements. The audit's own first template
  transcription dropped 6 characters at position `438` (caught by the
  length/site asserts before any conclusion was drawn; corrected string
  re-verified end-to-end). Reading guard4 Lemma 4.3 (on `E_9`) as covering
  the off-`E_9` run family was rejected and replaced by the direct gap
  (R3a); reading MI holding at `(40,44)` alone as proving
  `R\R_res` membership was rejected and replaced by the direct (LARGE)
  check.
- **Recommended next packet.** (i) Apply textual repairs R2a/R2b/R3a-R3c
  (and the `[G]` two-sided strengthening) to the MI note at integration;
  no mathematical change. (ii) Decide true-scale MI on the Section 6.3
  family: an `X5(5)`-type upper bound at `B=L+M0` would refute it there
  for `a` large depending on the constant, while a stronger adjacent-length
  lower bound on `N*` could rescue the threshold; equivalently analyse
  the `Psi_2` letter component exactly on the family at `n ~ N*`.
  (iii) `E*` emptiness for `L>=11857` (untouched; the family is not in
  `E_9`).
- **Branch and commit.** `research/506-s49-miaudit-20261212`, based on
  `origin/optimal-noisy` at `ec1642b0`; adds only
  `docs/research/full-read-bl-mi-audit-506.md` and
  `docs/research/verify_506_full_read_bl_mi_audit.py`. Signed commits,
  pushed to origin; not merged.
