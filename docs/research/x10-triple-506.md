# Ordered triples at candidate-derived lags cannot close the `(P-sound)` residual on `SING \ H^(16)`: exact mean law, a diagonal obstruction for every bounded pattern rule, and what is still missing (#506 milestone 2, gap-map leaves O4/O5, exactly `eps = 1/20`, slice `B = L`)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; no general lower bound on runtime
or sample size is claimed, no milestone completion is claimed, and it is not
Lean-checked.**
Session 50, 2026-12-15, branch `research/506-s50-x10triple-20261215`, based
on `origin/research/506-s50-x10orient-20261215` at `f85a5fd0` with
`origin/optimal-noisy` merged in (merge commit `ddba50d6`). This packet takes
up the `(P-sound)` residual left open by the orientation-sensitive ordered-pair
verifier of [x10-orient-506.md](x10-orient-506.md) (unaudited; an independent
audit of it is running in parallel, so nothing from it is used below without
re-derivation or an explicit label): wrong non-reversal candidates for truths
in `SING \ H^(16)` at the slice `B = L`.

**Answer: no, not inside the bounded candidate-derived pattern class.** For
every fixed tuple size `k` and every deterministic candidate-only lag rule
that outputs at most a fixed number `M` of offset sets (the class in which a
pattern-frequency verifier can run in worst-case `O(nL)` patternwise), there
are, at some length `L >= 400` depending on the rule, a truth
`S in SING \ H^(16)` and a wrong candidate `g*` in `C_506` at the slice such
that `S` and `g*` have equal letter counts, equal ordered-pair counts at
every lag of `Lambda(g*)`, and equal `k`-tuple pattern counts at every offset
set the rule outputs for `g*` — hence identical exact centres under the
literal read law `q_S`. The ordered-pair-plus-`k`-tuple verifier therefore
accepts `g*` under `S` with probability at least `1 - 2^{-(u+1)}` at
`n = O(L(u+2))`, so no rejection proof resting on those steps can prove
`(P-sound)` on the residual. Ordered triples *do* separate the named finite
pair of the orient note (exact gap computed here), and the natural
`Lambda`-derived triple verifier has an exact mean law, gap and
concentration budget; the failure is universality, not concentration. This is
a method obstruction for bounded pattern-frequency verifiers only: it does
not prove the wrapped `ANCHOR` branch unsound (its estimator may never
propose `g*` under `S`), it does not prove any runtime or sample lower bound,
and it does not rule out statistics outside the bounded pattern class
(Section 6). The full `(P-sound)` clause on the slice `B = L` stays open;
exactly what remains is stated in Section 6.

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. No merged note is edited except the gap-map progress entries of
Section 6. No Lean, no manuscript or slide change.

Companion exact verifier:
[`verify_506_x10_triple.py`](verify_506_x10_triple.py) (standard library and
`fractions.Fraction` only; no randomness except the labelled seeded Monte
Carlo block [G], evidence only; no floating point in any exact block).
Recorded output is in Section 8.

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named note with an
independent audit PASS at that scope), **verified finite** (exact bounded
computation; evidence only for the displayed instances), **open**,
**conjecture** (labelled; none is used).

## 0. Setting, definitions and the class under test

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`alpha = 1/60`, `beta = 14/15` (so `K(u,v) = alpha + beta*1[u=v]`),
`L >= 400` unless stated otherwise, `u >= 3` an integer, and `C_506`, `N*`,
Definition P, Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) §§1, 1.2, 3.2
(imported audited). At the slice `B = L` every truth has `h = L`, so
`C_506(L) = H_10(L)` is the set of primitive length-`L` words ([I-SPEC]),
and a read `y` has law

```
q_S(y) = (1/L) sum_{r in Z_L} prod_{i in Z_L} K(S_{i+r}, y_i).
```

`[S]` is the rotation class. `SING = {S : some letter has multiplicity 1}`;
`H^(16) = {S in H_10 : the L cyclic 16-windows of S are pairwise distinct}`
([I-DEF]); `H_SING16 = SING ∩ H^(16)`.

**Candidate-derived pair lags (redefined here; the definition is taken from
the orient packet, the bound is re-derived).** For a candidate `g` of length
`L`, let `SingPos(g)` be the positions `x` with `m_{g_x}(g) = 1` (at most
four, one per letter), and

```
Lambda(g) = {1}
  u { (y-x) mod L : x, y in SingPos(g), x != y }
  u { d(x,b), -d(x,b) : x in SingPos(g), b present in g, b != g_x },
```

where `d(x,b)` is the smallest `d >= 1` with `g_{x+d} = b` cyclically.
`Lambda(g)` depends only on `[g]`, and `|Lambda(g)| <= 1 + 12 + 24 = 37`:
at most `4*3` ordered singleton-singleton distances and at most
`4*3*2` nearest-letter distances. The orient verifier's steps 2–4 are:
force-`SING` from the letter counts, letter counts at the candidate centres,
and ordered pairs `F_p` at `p in Lambda(g)` within tolerance
`tau_L = 196/(675L)` of `mu_p(g)`. (The orient note's Theorems COMP/REV/
SOUND-PART are predecessor claims, unaudited; they are used in Section 6 only
as accounting for what remains, never as premises of Theorem OBS. The pair
mean needed here is re-derived as the `k=2` case of Lemma 2.2.)

**Pattern frequencies.** An *offset set* is `D = (d_0,...,d_{k-1})` of
pairwise distinct residues mod `L` (translating all offsets does not change
any count below, so we may assume `0 in D`). For a word `w` let
`N_D(w)(tau) = #{a in Z_L : w_{a+D} = tau}` for `tau in Sigma^k`, and for
reads `y^(1..n)` let `F_D(tau)` be the empirical frequency
`(1/(nL)) sum_t sum_i prod_j 1[y^(t)_{i+d_j} = tau_j]`. The pair statistic
`F_p` of the orient note is the case `D = {0,p}`.

**The class under test (bounded candidate-derived pattern rules).** Fix
integers `k >= 2` (tuple size) and `M >= 1` (offset-set budget). A
*rule* `R` assigns to every candidate word `g` of every length `L` a
collection `R(g)` of at most `M` offset sets of size `k`, computed from
`(g, L)` only, deterministically. (Offset sets with a repeated residue are
merged to their support: a degenerate tuple is either identically empty or
equal, as a read statistic, to the supported pattern, whose differences are
a subset of the original ones; so assuming distinct offsets loses nothing.)
The verifier under test is steps 2–4 of the orient verifier plus, for every
`D in R(g)` and every `tau`, `|F_D(tau) - mu_D(g)(tau)| <= gamma/L` for a
fixed `gamma > 0` (`mu_D` is the exact mean of Lemma 2.2), at
`n` of order `L(u+2)`. Evaluating `P` offset-set frequency vectors costs
`Theta(P)` counter updates per read position in the patternwise model, so
worst-case `O(nL)` with a constant independent of `L` and `n` is exactly the
condition `P = O(1)`, i.e. `M` fixed before `L`. This bounded-pattern scope
is part of the theorem statement, not a proved lower bound on anything else.

## 1. Imports

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P, Definition V, `C_506`, `H_10`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) §§1, 1.2, 3.2 + audit | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive words | composition3 §1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 X5(3) | imported audited |
| (I-DEF) | `SING`, `H^(16)`, `H_SING16` definitions | [x10-anchor-506.md](x10-anchor-506.md) §0 + [audit](x10-anchor-audit-506.md) | imported audited |
| (I-ANCHOR-C) | `ANCHOR` `(P-complete)` on `H_SING16`, `L >= 17`, `O(nL)` | [x10-anchor-506.md](x10-anchor-506.md) Theorem A + audit | imported audited; used only in §6 accounting |
| (I-ANCHOR-S) | `ANCHOR` slice `(P-sound)` on `H^(16)` truths, absolute undisplayed `C_0` | [x10-anchor-506.md](x10-anchor-506.md) Theorem A' | imported audited; used only in §6 accounting |

The orient note is **not** imported as an audited premise. Its
`Lambda` definition is restated above; every mean, gap and budget used in
Theorem OBS is derived here from `q_S` (Lemmas 2.2, 4.1) and checked by
literal enumeration (verifier block [B]); its named `L=33` obstruction pair
is recomputed in block [C].

## 2. Exact mean law for ordered `k`-tuples

**Lemma 2.1 (literal law at `h = L`).** *For a truth `S` of length `L`,*
`q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)`. *Proof.* Uniform start,
independent channel coordinates given the start. `[]`

**Lemma 2.2 (general pattern mean; proved here).** *For every offset set
`D` of size `k` with distinct residues mod `L`, every `tau`, and every
truth `S` of length `L`,*

```
E_S[F_D(tau)] = mu_D(S)(tau)
  = (1/L) sum_{J subseteq [k]} alpha^{k-|J|} beta^{|J|} N_{D_J}(S)(tau_J),
```

*where `D_J, tau_J` are the sub-offsets/sub-letters indexed by `J` and the
`J = empty` term contributes `alpha^k L`. In particular the letter mean is
`E[C_b/n] = (14/15) m_b(S) + L/60`, and for `k = 2`, `D = (0,p)`:*

```
mu_p(S)(a,c) = (1/L)[alpha^2 L + alpha beta(m_a+m_c) + beta^2 N_p(S)(a,c)],
```

*the orient pair law, re-derived. For `k = 3`, `D = (0,p,p+q)` (distinct
residues), letters `(a,b,c)`:*

```
mu_{p,q}(S)(a,b,c) = (1/L)[ alpha^3 L
  + alpha^2 beta (m_a+m_b+m_c)
  + alpha beta^2 (N_p(a,b) + N_{p+q}(a,c) + N_q(b,c))
  + beta^3 N_{p,q}(a,b,c) ],
```

*with `N_{p,q}(a,b,c) = #{x : S_x=a, S_{x+p}=b, S_{x+p+q}=c}`.*

*Proof.* Per read, `E[F_D]` averages `(1/L) sum_i E_r prod_j
K(S_{i+d_j+r}, tau_j)` over the uniform start `r`; reindexing `x = i+r`
(each `x` occurs for exactly `L` pairs `(i,r)`) gives
`(1/L) sum_x prod_j K(S_{x+d_j}, tau_j)`. Write
`K(u,v) = alpha + beta*1[u=v]` and expand the product over subsets `J`:
`sum_x prod_{j in J} 1[S_{x+d_j} = tau_j] = N_{D_J}(S)(tau_J)`. The
specialisations are the subsets of sizes 1, 2, 3 listed. `[]`

All `N_{D_J}` are rotation-invariant, so `mu_D` depends only on `[S]` and
the candidate centre `mu_D(g)` is well defined. Two consequences drive
everything below.

*Quantised gaps.* Each coefficient is `alpha^{k-|J|} beta^{|J|}` with
`alpha = 1/60`, `beta = 56/60`, so every centre difference is an integer
multiple of `1/(60^k L)`: a nonzero centre gap is at least `1/(60^k L)`.
For triples whose counts and all three pair counts at lags `p, q, p+q`
agree between `S` and `g`, Lemma 2.2 gives the clean gap
`|mu_{p,q}(S) - mu_{p,q}(g)| = beta^3 |Delta N_{p,q}| / L >= beta^3/L`
whenever the triple counts differ.

*Centre equality from count equality.* If `S` and `g` agree in
`N_{D'}` for every sub-offset set `D' subseteq D` (all letters), then
`mu_D(S) = mu_D(g)`. Theorem OBS produces pairs with this agreement for
every tested `D`, with the *same* centres — the obstruction is exact, not
a tolerance effect.

**Finite recheck of the orient pair (verified finite).** For
`S* = GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA` and
`g* = GAAAAAATAAAAGAAAAGAAAAAGAAAAAAAAA` (`L = 33`, equal counts
`A^28 G^4 T^1`, `Lambda(g*) = [1,5,26,32]`, pair counts equal at every lag
of `Lambda(g*)`), triples at offsets `(0,1,6)` separate the pair: e.g. cell
`(G,A,G)` has triple count `0` in `S*` and `1` in `g*`, pair count
`N_6(G,G)` is `0` vs `1` (lag 6 is *not* in `Lambda(g*)`, so the pair steps
do not see it), and the exact mean gap is
`(alpha*beta^2 + beta^3)/33 = 931/37125 > 0` (verifier block [C]). So the
named finite pair is separated by triples — Theorem OBS says a *universal*
bounded rule cannot exist, by producing other pairs at larger `L` depending
on the rule.

## 3. The natural triple extension: mean, gap and budget

Define the natural extension `Tau_3(g) = {(p,q) : p, q in Lambda(g),
p, q, p+q != 0 mod L}` with offset sets `(0,p,p+q)` (at most `37^2 = 1369`
offset sets; the `(0,p,q)` parametrisation is treated identically in the
obstruction example of §5). By Lemma 2.2 its centres are exact, and by the
quantised-gap remark, a wrong candidate is rejected at such a pattern
whenever the triple count differs and the three pair counts at lags
`p, q, p+q` agree between `S` and `g` (the last agreement is already
supplied by the pair steps when `p+q in Lambda(g)`), with gap
`>= beta^3/L = (2744/3375)/L`. Tolerance `tau3_L = beta^3/(3L) =
2744/(10125 L)` is one third of that guaranteed gap, exactly as `tau_L`
is for pairs under equal counts and equal pair counts. Without the
sub-pair agreement the smallest nonzero triple centre gap can be as
small as `alpha^2 beta/L = 14/(54000 L)` or `alpha beta^2/L =
49/(3375 L)`, both below `tau3_L`; then the triple step need not reject,
and the pair step at `p+q` covers it only when `p+q in Lambda(g)`.
(Audit repair R-T2; this does not affect the budget or Theorem OBS.)

Concentration for patterns is Lemma 4.1 below: at `n = 1000 L (u+2)` the
union over at most `1369` offset sets and `64` letter triples (factor
`2*1369*64 = 175232` with McDiarmid's 2) is at most `2^{-(u+2)}` for
`u = 3..59` by exact arithmetic (`ln 175232 <= 13` from `(27/10)^13 >
175232`, and `ln 2 <= 7/10` from `(27/10)^7 > 1024`, with
`e > 27/10` by the exponential-series partial sum
`1+1+1/2+1/6+1/24 > 27/10`), and the same `n` covers the pair
and letter-count steps with room to spare (verifier block [A]). The yardstick
comparison is `1000 L (u+2) <= 10^11 N*(L,L,2^-u)` for `L >= 400` by
[I-YARD] and `ln L > 2`. Work is `O(nL)`: at most 1369 pattern passes (or one
pass updating all pattern counters per read position), plus `O(L)` candidate
preprocessing. So the natural triple verifier is a legitimate bounded rule
with a proved budget — and §5 shows it still cannot close the residual.
The failure is in the centres (Lemma 2.2 applied to the obstructing pair),
not in the concentration.

## 4. Concentration, Golomb marks, and the isolated-move lemma

**Lemma 4.1 (pattern concentration; proved here).** *For every offset set
`D` of size `k' <= k` with distinct residues, every `tau`, and every truth
`S`, conditionally on the `n` read starts, `F_D(tau)` as a function of the
`nL` independent channel coins has bounded differences `k'/(nL)` and
conditional mean exactly `mu_D(S)(tau)` (independent of the starts, since
the anchor sum is cyclic). Hence, unconditionally,*

```
Pr_S[ |F_D(tau) - mu_D(S)(tau)| > gamma/L ] <= 2 exp(-2 gamma^2 n / (k'^2 L)).
```

*The same argument for letter counts (`k'=1`, deviation `1/4`) gives
`Pr[|C_b/n - ((14/15)m_b + L/60)| > 1/4] <= 2 exp(-n/(8L))`.*

*Proof.* Conditioning on starts makes the coins independent. Changing one
coin changes one read letter, hence at most the `k'` anchors `i - d_j` of
that read, each indicator by at most 1: difference `k'/(nL)` in frequency
units. McDiarmid: `2 exp(-2 t^2 / (nL (k'/(nL))^2))` at `t = gamma/L`.
The conditional mean given starts `r_1..r_n` is
`(1/n) sum_t (1/L) sum_i prod_j K(S_{i+r_t+d_j}, tau_j) = mu_D(S)(tau)`
by the cyclic reindexing of Lemma 2.2, which is start-independent; the
bound is uniform in the starts, so it holds unconditionally. `[]`

**Lemma 4.2 (Golomb marks; proved here).** *For every `J >= 2` there are
marks `0 = x_0 < x_1 < ... < x_J <= J^4` whose positive pairwise differences
are all distinct.*

*Proof.* Greedy: given `t` marks with difference set `D_{t-1}`
(`|D_{t-1}| <= t(t-1)/2`), the next mark `x > x_{t-1}` is bad only if
`x - x_i in D_{t-1}` for some `i`, at most `t^2(t-1)/2` values; take the
smallest good `x <= x_{t-1} + t^2(t-1)/2 + 1`. Summing and using
`sum_{s=1}^J s^3 = (J(J+1)/2)^2 <= J^4` gives `x_J <= J^4/2 + J <= J^4`.
New differences `x - x_i` are distinct (marks distinct) and avoid
`D_{t-1}` by choice. `[]`

**Lemma 4.3 (isolated move; proved here).** *Let `L`, a word `w` on
`Z_L` over `{A,C,G,T}`, a set `Delta` of nonzero residues, a position
`x` with `w_x = G`, and a position `x' != x` with `w_{x'} = A`. Let
`F` be the set of positions `y != x` with `w_y != A` (the fixed
skeleton). Assume:*

- *(i) for every `delta in Delta`, `x + delta` is not in `F` and
  `x' + delta` is not in `F u {x}`;*
- *(ii) `x' - x` and `x - x'` are both outside `Delta`.*

*Let `w'` be `w` with the `G` moved from `x` to `x'` (`w'_x = A`,
`w'_{x'} = G`, else equal). Then for every offset set `D` all of whose
directed differences lie in `Delta`, and every letter tuple `tau`,
`N_D(w')(tau) = N_D(w)(tau)`. In particular all subpattern counts agree.*

*Proof.* `N_D(w)(tau) = sum_a prod_{j} 1[w_{a+d_j} = tau_j]`. Anchors `a`
with `(a+D) ∩ {x,x'} = empty` contribute equally. An anchor meeting
`{x,x'}` in two slots would give a directed difference `±(x'-x) in Delta`
(or `0` for one position in two slots), excluded by (ii) and distinctness
of `D`. So such an anchor meets the changed set in exactly one position
`z in {x,x'}` at exactly one slot `i`; every other slot sits at
`z + (d_j - d_i)` with `d_j - d_i in Delta`, which by (i)–(ii) is neither
a fixed non-`A` position nor a changed position — hence letter `A` in both
words. The contribution of the two anchors `a = x - d_i` and `a = x' - d_i`
is therefore `([w_z = tau_i] summed over z) * prod_{j != i} 1[A = tau_j]`,
and `[w_x = tau_i] + [w_{x'} = tau_i]` is `1` if `tau_i in {A,G}` and `0`
otherwise in `w`, and the same in `w'` (the two indicators swap). Summing
over slots and anchors, totals agree. Subpatterns of `D` have differences
in `Delta`, so the same applies. `[]`

Note the hypotheses only constrain the *fixed* skeleton: in applications
`w` is `A` except for a `T` and a set of `G`'s, and conditions (i)–(ii)
say the moved mark `x` and its destination `x'` are `Delta`-isolated from
the skeleton and from each other.

## 5. Theorem OBS: diagonal obstruction for every bounded rule

**Theorem OBS (bounded-pattern obstruction; proved here).** *Fix `k >= 2`,
`M >= 1` and `gamma > 0`. Let `R` be any deterministic candidate-only rule
outputting at most `M` offset sets of size `k` per candidate (§0). Then
there exist `L >= 400` and primitive length-`L` words `S, g*` at the slice
`B = L` such that:*

1. *`S in SING \ H^(16)`, `[S] != [g*]`, `[g*] != [rev S]`, and `S, g*` have
   equal letter counts;*
2. *pair counts of `S` and `g*` agree at every lag of `Lambda(g*)`;*
3. *for every `D in R(g*)` and every sub-offset set `D' subseteq D`, and
   every letter tuple, `N_{D'}(S) = N_{D'}(g*)`; hence by Lemma 2.2 all
   centres coincide:
   `mu_D(S) = mu_D(g*)` for `D in R(g*)`, all pair centres at
   `Lambda(g*)`, and all letter-count centres;*
4. *there is a constant `C_{k,M,gamma}` such that for every `u >= 3` and
   `n >= C_{k,M,gamma} L (u+2)`, the orient steps 2–4 plus the `R`-pattern
   steps accept `g*` under truth `S` with probability at least
   `1 - 2^{-(u+1)}` — versus the `<= 2^{-u}` that `(P-sound)` would need
   from the verifier steps. The same events accept `g*` under truth `g*`:
   the steps cannot distinguish the two truths at all.*

*Proof.* Let `s0 = 74 + M*k*(k-1)`. For any candidate, the directed
differences of the pair patterns at `Lambda` number at most `2*37 = 74`,
and those of at most `M` size-`k` offset sets at most `M*k*(k-1)`, so the
total difference set `Delta(g*)` built from the pair patterns and `R(g*)`
has `|Delta| <= s0` for every `g*`. Set `J = s0 + 2` (number of `G` marks;
`J >= 2`), take Golomb marks `0 = x_0 < ... < x_J <= N := J^4` from
Lemma 4.2, and choose

```
L >= max(400, 2N+1, N + 35 + (J+3)*s0).
```

Let `g*` be the word with `T` at `0`, `G` at `x_1,...,x_J`, and `A`
elsewhere; let `F0 = {0, x_1, ..., x_J}`. Since `L > 2N`, directed
differences of `F0` mod `L` are distinct: forward differences lie in
`[1,N]` and are distinct by Golomb, backward differences lie in
`[L-N, L)` and are distinct, and the ranges are disjoint.

Compute `Delta = Delta(g*)` (`|Delta| <= s0`). Call a `G` mark `x`
*covered* if `(y - x) mod L in Delta` for some `y in F0`, `y != x`.
Distinctness gives at most one ordered pair `(x,y)` per difference value,
so at most `|Delta| <= s0 < J` marks are covered; pick an uncovered mark
`x`. Pick `x'` in the interval `I = [N+17, L-18]` (length
`L - N - 34 > (J+3)*s0`) avoiding the at most `(J+1)*s0` values with
`x' + delta in F0` for some `delta in Delta` and the at most `2*s0` values
`x ± delta`; possible by the choice of `L`. Let `S` be `g*` with the `G`
at `x` moved to `x'`.

Claims 1–3: counts are equal by construction (`A^{L-J-1} G^J T^1`).
A unique `T` forces primitivity (a proper period would repeat `T`), so
both words lie in `C_506` at the slice by [I-SPEC]; `S in SING` via `T`.
`S notin H^(16)`: positions `x'+1, ..., L-1` are `A` (at least 17 of them,
since `x' <= L-18`), so the cyclic 16-window `A^16` occurs at starts
`x'+1` and `x'+2`. `[S] != [g*]`: `T` is unique in both, so any rotation
taking `S` to `g*` must fix position `0`, where the words differ (at `x`
and `x'`). The same argument gives `[g*] != [rev S]`: `T` is unique and at
`0` in both, so a rotation taking `rev S` to `g*` would fix `0`; but
`rev S` has a `G` at `L - y` for every `y in F0 \ {x}` (at least one, as
`J >= 2`), and `L - y >= L - N > N` while every `G` of `g*` lies in
`[0, N]`, so the `G`-sets differ. (Audit repair R-T1.) Conditions
(i)–(ii) of Lemma 4.3 hold by the choices of `x`
(uncovered) and `x'` (isolated, and `±(x'-x) notin Delta`); the fixed
skeleton is `F0 \ {x}`. Lemma 4.3 with `Delta` covering the pair patterns
and every `D in R(g*)` and their subpatterns gives claims 2–3, and
Lemma 2.2 converts equal subpattern counts into equal centres.

Claim 4: the tested cells number at most `(M + 37) * 4^k` (offset sets
`R(g*)` plus pairs; subpattern sizes `<= k` give at most `4^k` letter
tuples each), each failing with probability at most
`2 exp(-2 gamma_*^2 n/(k^2 L))` by Lemma 4.1, where
`gamma_* = min(gamma, 196/675)` is the smaller of the `R`-pattern tolerance
coefficient and the pair tolerance coefficient (`tau_L = (196/675)/L`;
pairs have `k' = 2 <= k` and the larger tolerance coefficient, so the
displayed bound with `gamma_*` and `k` is weaker and hence valid for
them too). Choose `C = C_{k,M,gamma}` with
`2 gamma_*^2 C / k^2 >= ln 2 + ln(2(M+37)4^k)/5` and `C/8 >= ln 2 + (ln 8)/5`
(finite, since `u + 2 >= 5`); then at `n >= C L (u+2)` the pattern union
and the letter-count union (Lemma 4.1, deviation `1/4`) are each at most
`2^{-(u+2)}`. On the intersection of the two good events (probability
`>= 1 - 2^{-(u+1)}` under `S`): step 2 passes (the `T`-count centre is
met), step 3 passes (count centres equal), step 4 passes (pair centres
equal), and every `R`-pattern passes (centres equal). Hence acceptance of
the wrong candidate `g*` under `S` has probability at least
`1 - 2^{-(u+1)} > 2^{-u}`. The identical argument under truth `g*` (same
centres) shows the steps accept there too. `[]`

**Corollary (no bounded triple verifier closes the residual).** *There is
no fixed `k`, `M`, `gamma` and deterministic candidate-only lag rule `R`
with `|R(g)| <= M` such that the orient steps 2–4 plus the `R`-pattern
steps separate every `S in SING \ H^(16)` from every wrong candidate
accepted by the pair steps, at `n = O(L(u+2))` and `O(nL)` cost. In
particular the natural `Lambda`-derived triple extension of §3 does not
close the `(P-sound)` residual left by the orient verifier.*

**Explicit instance for the natural rule (verified finite).** At
`L = 600` with greedy Golomb marks
`0,1,3,7,12,20,30,44,65,80,96,122,147,181,203,251` (`J = 15` `G`'s, `T`
at 0), `Lambda(g*) = [1,2,251,599]`, the natural triple offset sets
(both `(0,p,p+q)` and `(0,p,q)` parametrisations; 17 offset sets) have
difference set `Delta` of size 20; exactly 4 of the 15 marks are
`Delta`-covered, and moving the smallest uncovered mark `x = 12` to
`x' = 274` gives `S in SING \ H^(16)` (48 distinct 16-windows, `A^16`
occurs 397 times) with equal counts, equal pair matrices at `Lambda(g*)`,
equal triple counts at all 17 offset sets, and identical pair/triple
centres (verifier block [D]). Moreover *every* size-3 and size-4 offset
set whose directed differences lie in this `Delta` has equal counts in
`S` and `g*` (93 and 176 offset sets; block [E]) — the obstruction is not
tied to the `(p,q)` parametrisation. Scope check: the lag `x = 12`
itself is not in `Delta`, and the pair `(T,G)` at lag 12 does separate
(counts 1 vs 0); an all-lag test would catch this pair, at all-lag cost.

## 6. Combined statement on the residual, and what remains on the slice

What Theorem OBS does and does not settle, proposition by proposition.
The orient packet (unaudited) proved, modulo its audited imports,
`(P-complete)` of the wrapped `ANCHOR` branch on `H_SING16`, reversal
rejection under `Gamma(S) >= 1`, and rejection of every candidate under
non-`SING` truths; with the imported slice `(P-sound)` of `ANCHOR` on
`H^(16)` truths [I-ANCHOR-S] it localised the `(P-sound)` gap for that
branch at `B = L` to wrong non-reversal candidates for truths in
`SING \ H^(16)`. This packet proves (Theorem OBS + Corollary):

- **The residual is not closable by any bounded candidate-derived
  `k`-tuple pattern verifier added to the orient steps.** For each such
  rule there is an exact centre-equal pair `(S, g*)` with
  `S in SING \ H^(16)` at some `L >= 400` (rule-dependent), on which the
  pair-plus-pattern steps accept the wrong candidate with probability
  `>= 1 - 2^{-(u+1)}` at `n = O(L(u+2))`. Any future `(P-sound)` proof on
  the residual must therefore *not* rest solely on rejecting candidates
  with bounded pattern-frequency steps at candidate-derived lags.

It does **not** prove:

- that the wrapped `ANCHOR` branch of the orient packet is unsound on the
  residual (the estimator might never output the obstructing `g*` under
  `S`; off-home `ANCHOR` analysis remains logically open);
- any decoder, or `(P-complete)`, on `U ∩ (H^(16))^c`;
- anything at `B > L`, anything about randomized/read-adaptive lag choice,
  or any runtime/sample lower bound.

*What remains of `(P-sound)` on the whole slice `B = L`* (accounting, with
the unaudited orient claims labelled as such): for the wrapped-`ANCHOR`
branch, (i) non-`SING` truths — rejected by the force-`SING` step
(orient SOUND-PART(a), unaudited; the counts argument is the `k'=1` case
of Lemma 4.1 here); (ii) reversal rivals with `Gamma(S) >= 1` — rejected
by ordered pairs (orient Theorem REV, unaudited); (iii) truths in
`H^(16)` — imported [I-ANCHOR-S]; (iv) truths in `SING \ H^(16)` with a
wrong non-reversal candidate — **open for the branch**, and now known to
be unclosable by bounded pattern verifiers alone (this packet). So the
full slice `(P-sound)` clause stays open, with the residual narrowed to
exactly item (iv) *and* to arguments that do not rest on bounded
candidate-derived pattern rejection. `(P-complete)` on `H_SING16` (hence
on `U ∩ H_SING16 ∩ E_16^c`, nonempty at `L = 435, 441` by the audited
big-`E_16` packet the orient note imports) is unaffected. Composition
into a selector, `B > L`, and milestone 2 remain open, as before.

*Gap-map update made by this packet:* progress paragraphs under O4 and O5
in [m2-gap-map-506.md](m2-gap-map-506.md), labelled unaudited; O4/O5
labels unchanged (OPEN).

**What kind of statistic would be needed instead (outside the class of
Theorem OBS; labelled directions, none proved to meet the target).**
The obstruction exploits boundedness: a fixed number of offset sets cannot
probe the separations of an arbitrarily large sparse skeleton. Escapes
from the class, with their costs:

- *Growing pattern count.* Probing all singleton-anchored separations
  (e.g. all lags `p` with pattern `(T, ·)` anchored at the singleton), or
  all marker separations, separates the §5 pairs (the scope check shows
  lag 12 does). But the pattern count then grows with `L` (in the diagonal
  family, `J > s0` markers must be probed): patternwise evaluation costs
  `Omega(#patterns · nL)`, and computing the full all-lag pair profile of
  a read by convolution costs `O(L log L)` per read — `O(nL log L)` total,
  not strict `O(nL)`; all-lag triples are worse. No `O(nL)` all-lag
  verifier is proved (cf. the accepted notes' convolution discussion in
  [near-periodic-full-read-506.md](near-periodic-full-read-506.md) §4,
  Corollary 4.3, cited as context, not as a lower bound).
- *Growing tuple order with soft scoring.* A whole-configuration pattern
  (order growing with `L`) distinguishes the skeleton configurations, but
  as an exact-match frequency its read probability decays exponentially
  in `L` at `eps = 1/20`, so it cannot concentrate at `n = O(L(u+2))`;
  what would be needed is a soft whole-read score (likelihood/alignment),
  whose per-read cost is a separate question.
- *Estimator-side structure.* Off-home analysis of `ANCHOR` (16-mer
  spectra, branching Eulerian fibre), or a decoder meeting
  `U ∩ (H^(16))^c`, is not a universal candidate verifier and is not
  touched by Theorem OBS.
- *Read-adaptive lags.* Choosing lags from the reads rather than the
  candidate only is excluded by the packet hypothesis; it belongs to
  estimator design, not to this verifier class.

## 7. Honesty

**Proved here (from the literal read law `q_S` and the labelled audited
imports):** Lemma 2.2 (general pattern mean, triple specialisation),
Lemma 4.1 (conditional pattern/count concentration), Lemma 4.2 (Golomb
marks), Lemma 4.3 (isolated move), Theorem OBS and its Corollary (no
bounded deterministic candidate-derived pattern rule separates the
`SING \ H^(16)` residual), the `O(nL)` count and budget of §3 for the
natural triple extension, and the explicit `L = 600` instance's centre
equalities modulo the finite checks of block [D]/[E].

**Verified finite (exact, bounded):** literal-`q_S` enumeration equals
the expansion means in 2768 (`k=2,3` binary) + 2304 (`k=4` binary) + 7840
(quaternary) cases; the orient `L=33` pair recheck including the exact
triple gap `931/37125`; the `L=600` Golomb/marks/`Delta`/covered-mark
computations and all pattern-count and centre equalities there; the
93/176 isolated-move stress sets; budget arithmetic for `u = 3..59`.
Evidence for the displayed instances only, except where the finite
instance is the explicit instance of the proved Lemma 4.3.

**Monte Carlo (evidence only):** block [G].

**Open:** `(P-sound)` on the residual `SING \ H^(16)` by any argument not
resting on bounded pattern rejection (in particular off-home `ANCHOR`
analysis); any decoder for `U ∩ (H^(16))^c`; randomized or read-adaptive
lag rules; pattern rules whose offset-set count grows with `L` within an
`O(nL)` budget by some shared-computation method not in the patternwise
model; `B > L`; composition into `X10'`. No general lower bound is
claimed anywhere: Theorem OBS is scoped to deterministic
candidate-derived pattern-frequency verifiers with a fixed offset-set
budget, exactly as stated.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_triple.py` (44 recorded checks,
~6 s) blocks: [A] channel/tolerance arithmetic and concentration budgets
at `n = 1000L(u+2)` (`u = 3..59`), yardstick `10^11`; [B] literal-`q_S`
enumeration equals the subset-expansion mean (`k=2,3` binary `L=2..5`;
`k=4` binary `L=4,5`; quaternary `L=2,3` all truths and six `L=4`);
[C] orient pair recheck (`Lambda(g*) = [1,5,26,32]`, 31 distinct
16-windows, triple gap at `(0,1,6)` for `(G,A,G)`); [D] explicit `L=600`
obstruction (Golomb marks, `Lambda(g*) = [1,2,251,599]`, `|Delta| = 20`,
4 covered / 11 uncovered marks, move `12 -> 274`, equal counts/pairs/
triples/centres, `SING \ H^(16)` with 48 distinct 16-windows, lag-12
scope separation); [E] isolated-move stress (93 size-3 and 176 size-4
offset sets with differences in `Delta`); [F] sum-of-cubes identity
instances and `|Delta| <= 74 + Mk(k-1)` arithmetic; [G] seeded Monte
Carlo on `g*` at `L=33` (evidence only). Recorded terminal line:
`all checks passed (44 recorded checks)`.

## Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, slice
  `B = L`: is there an `O(nL)`, candidate-derived ordered-triple (or
  fixed-`k`) pattern statistic, lags from the candidate only, whose exact
  mean under the literal read law at `n = O(L(u+2))` separates every
  `S in SING \ H^(16)` from every wrong candidate accepted by the
  ordered-pair verifier — with proved gap and budget — closing the
  `(P-sound)` residual of the orient packet? If not, an exact obstruction?
- **Result.** No, inside the bounded pattern class; yes for the named
  finite pair. Proved here: the general subset-expansion mean law
  (triple case displayed), conditional McDiarmid budgets
  (`n = 1000L(u+2)` for the natural `Lambda`-derived triples, yardstick
  `10^11`), and Theorem OBS: for every fixed `k, M, gamma` and every
  deterministic candidate-only rule outputting at most `M` offset sets,
  there are `L >= 400` (rule-dependent) and `S in SING \ H^(16)`,
  `g*` wrong, with equal counts, equal pair counts at `Lambda(g*)`, equal
  `k`-pattern counts at all of `R(g*)`, hence identical centres, and
  acceptance of `g*` under `S` with probability `>= 1 - 2^{-(u+1)}`. The
  orient `L=33` pair is separated by triples at `(0,1,6)` with exact gap
  `931/37125` (finite). On the whole slice, `(P-sound)` remains open
  exactly on item (iv) of §6 (`SING \ H^(16)` wrong non-reversal
  candidates) for arguments beyond bounded pattern rejection; `B > L`
  untouched.
- **Epistemic class.** Analytical research note with exact finite
  verification and a labelled Monte Carlo check: a scoped method
  obstruction (bounded deterministic candidate-derived pattern
  verifiers) proved from the literal read law, plus finite separations;
  not Lean-checked, not independently audited, no milestone completion,
  no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; scope lock; slice `B = L`;
  pattern class of §0 (`k, M, gamma` fixed before `L`; candidate-only
  deterministic lags; patternwise `O(nL)` evaluation); imports of
  Section 1 at their stated scopes. The orient packet's theorems are
  used only as labelled unaudited accounting in §6.
- **Evidence.** Sections 2–6; `verify_506_x10_triple.py` (44 checks).
- **Failed approaches.** The natural `Lambda`-derived triple extension
  (separates the orient pair finitely, obstructed universally in §5);
  both `(0,p,p+q)` and `(0,p,q)` parametrisations (same `Delta`
  obstruction); size-4 patterns with differences in `Delta` (block [E]
  shows they too agree on the explicit pair — the diagonal theorem
  covers every fixed `k` by enlarging the skeleton).
- **Recommended next packet.** Independent audit of this note and of the
  orient packet it builds on; then either (a) off-home `ANCHOR` analysis
  on `SING \ H^(16)` (estimator-side, not verifier-side), or (b) a
  decoder meeting `U ∩ (H^(16))^c` with candidates the orient verifier
  can certify, or (c) a formal treatment of growing-pattern /
  shared-computation statistics outside the patternwise `O(nL)` model.
- **Branch and commit.** `research/506-s50-x10triple-20261215`, based on
  `origin/research/506-s50-x10orient-20261215` with
  `origin/optimal-noisy` merged in; signed commits per `AGENTS.md`,
  pushed to `origin` (ssh URL).
