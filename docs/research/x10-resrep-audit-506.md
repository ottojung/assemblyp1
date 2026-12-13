# Independent audit of the `X10'` repeated-9-mer remainder note `x10-resrep-506.md` (#506 milestone 2, exactly `eps = 1/20`): **PASS with repairs R1–R8**

Status: **independent audit note.** Session 50, 2026-12-13, branch
`research/506-s50-resrepaudit-20261213`, based on
`origin/research/506-s50-resrep-20261213` at `73fe1a7e` (itself based on
`origin/optimal-noisy` at `c2e048e4`). The audited objects are
`docs/research/x10-resrep-506.md` and
`docs/research/verify_506_x10_resrep.py` at that commit. I wrote neither.
This audit adds no new decoder, no new constant, and no milestone claim;
it only adjudicates the note as written and lists exact repairs. Exactly
`eps = 1/20`; no other noise rate is considered. No Lean, no manuscript
change, no GitHub post.

Companion finite verifier:
[`verify_506_x10_resrep_audit.py`](verify_506_x10_resrep_audit.py)
(standard library and `fractions.Fraction` only in every decision; the
seeded searches use `random.Random` with fixed seeds and are labelled
evidence). Recorded output is in Section 8.

## 0. Summary verdicts

| Item | Verdict |
|---|---|
| Theorem V14 (worst-case `O(nL)`) | **PASS with repairs** (R3) |
| Lemma K14 (false `k`-mer bound) | **FAIL as stated; PASS with repair R1** (`<1/2` clause false for `k>=14`; bound itself correct) |
| Corollary K14' | **PASS** |
| Lemma 4.1 (concentration) | **PASS** |
| Lemma 4.2 (`T13` recursion bounds) | **PASS** |
| Theorem A14 (`(P-complete)` on `H_2`) | **PASS with repairs** (R2, R3b, R8) |
| Lemma M14 (propagation) | **FAIL as written; statement PASS with repair R4** (proof gap; no counterexample found; repaired proof in §4) |
| Theorem S14 (unconditional slice `(P-sound)`) | **PASS with repairs** (via R4, R2); uniformity argument itself **PASS** |
| Theorem R14 (decomposition) | **FAIL as stated; repaired identity PASS with repair R5** |
| Lemma 6.1 (non-functional on remainder) | **PASS** |
| Proposition N14 (de Bruijn order 10) | **PASS with minor repairs** (R6; readings already flagged in the note) |
| Constants and `ln` brackets (independent) | **PASS** (audit verifier [A][B]) |
| Slice `(P-sound)` for every length-`L` truth | **PASS with repairs** (R4); correctly scoped as slice, not full Definition-P `(P-sound)` |
| Literal word notation | **PASS** |
| Status lines / overstatement | **PASS** (no overstatement found; R1/R4/R5 are statement/proof defects, not status inflation) |
| Audited note's own verifier | **PASS with repair R7** (one float in a decision) |

**Overall: PASS with repairs R1–R8.** As written, three items need repair
before the note can be quoted at face value: the `<1/2` clause of Lemma K14
(R1), the proof of Lemma M14 (R4), and the literal decomposition identity
of Theorem R14 (R5). Every repair below is exact and local; none changes
any constant, the branch, or any conclusion. After R1–R8 are applied, the
note's claims stand modulo its labelled audited imports (and, for N14, the
class readings it already flags).

## 1. What was read, and import-scope checks

Read in full or at the cited sections: `x10-resrep-506.md` (the audited
note) and its verifier; [`composition3-promise-506.md`](composition3-promise-506.md)
Sections 1, 1.2, 3.2 and X5 (Definition P/V, `C_506`, `H_10`, `N*`);
[`x10-res-506.md`](x10-res-506.md) (repaired audited predecessor) Sections
1–3, 5.1, 6, 7; [`x10-decoder-506.md`](x10-decoder-506.md) Section 2
(`R1mult`, `H_R1`, multiplicity reading); [`linear-time-full-read-decoder-506.md`](linear-time-full-read-decoder-506.md)
Theorem A1 (the (I-FE) front end);
[`full-read-bl-anchor-506.md`](full-read-bl-anchor-506.md) Sections 2, 5.2
(`RES`, `COVER_anchor`, `SUPERLIN`, `A_dag`, range `400 <= L <= 4^9`);
[`near-periodic-final-506.md`](near-periodic-final-506.md) (near-periodic
class: `p | L`, `p <= sqrt(L/lnL)`, total-1 home as imported);
[`full-read-blocks-506.md`](full-read-blocks-506.md) Section 4
(`H_ACAG^bal`: four blocks each `>= ceil(L/8)`);
[`shared-verify-composition-506.md`](shared-verify-composition-506.md)
envelope (saturated headers) for repair R3.

Import-scope findings:

- **(I-YARD) honest.** Composition3 X5(3) states
  `10^-8 L(t+lnL) <= N*(L,L,delta)` and X5(1) monotonicity in `B`
  (composition3-promise-506.md X5 items 1–4). The note's uses match.
- **(I-FE) honest.** Linear-time-full-read Theorem A1: deterministic,
  `O(nL)`, returns every exact cyclic `k_s`-mer count, `k_s=min(9,L)`,
  w.p. `>=1-delta` at `n >= 14000 L(t+lnL)`, `t=log2(1/delta)`. The note's
  use at exponent `u+1` with `n >= 14000 L(u+1+lnL)` matches, and the gate
  `L<10` precedes the front-end call, so `k_s=9` there. PASS.
- **Delta on `optimal-noisy` does not affect imports.** Between
  `c2e048e4` (the note's base) and `60d4e40d` (current `origin/optimal-noisy`)
  the only changed research files are the `r2-sup*` notes (verified by
  `git log --name-only`). No imported statement used by the note changed.
  PASS.
- **(I-ENV) missing from the note's import table.** `check_14` is specified
  to run "after the shared envelope and core checks (saturated headers
  first, reject unless `n>=L`, ...)". That envelope is the audited shared
  pattern of `shared-verify-composition-506.md`, but it is not listed in
  the note's Section 1.1. This matters for Theorem V14: the `n>=L`
  rejection is what absorbs the `O(L^{3/2})` primitivity term for the
  verifier on inputs with `n<L`. Repair R3 includes citing it. (The same
  pattern passed audit in `x10-res-506.md` Theorem V13; this is a citation
  repair, not a mathematical gap.)

## 2. Theorems/lemmas that pass as written

**Lemma 4.1 (concentration) — PASS.** `E[X] >= m(19/20)^k` is correct
(each of the `m` occurrences contributes `(19/20)^k`, others nonnegative);
`Var(X) <= E[X^2] <= L E[X]` from `0<=X<=L` is correct; Bernstein at the
`n/2` threshold with `M<=L` gives exactly the displayed
`exp(-(n/L)g(mu))`; and `g` is increasing on `(1/2,oo)`: with
`x=mu-1/2`, `D=2mu+(2/3)x`, the derivative numerator is
`x(2D-(8/3)x) = (mu-1/2)(8mu+2)/3 > 0` (polynomial identity, audit [B]).

**Lemma 4.2 (`T` bounds) — PASS.** Lower: `b >= log2 L >= (10/7) ln L`
from `ln2<7/10` (audit [A] bracket), `9800b >= 14000 lnL` since
`14000 ln2hi <= 9800` (audit [B], exact). Upper: `b <= lnL/ln2 + 1`,
`1/ln2 <= 3/2` from `ln2lo>2/3` (audit [A][B]), `lnL>=2` for `L>=10` from
`ln10>2` (audit [A]), giving `b<=2 lnL`; then
`14140(u+1)+19880 lnL <= 28000(u+lnL)` reduces to
`14140 <= 13860u + 8120 lnL`, true at `u>=3`, `lnL>=2` (exact integer check).

**Corollary K14' — PASS.** `10`-windows distinct implies `11`-windows
distinct (an `11`-window determines its `10`-prefix); brute-forced at
`q=2`, `L<=12` (audit [D], 7009 checks including the non-distinct cases'
contrapositive direction as stated: `10`-distinct `=>` `11`-distinct).

**Lemma 6.1 — PASS.** Contrapositive of audited `x10-res` Lemma 3.1:
functional `T_S` for primitive `S` forces `9`-mer-singleton; a repeated
`9`-mer therefore forces non-functional `T_S`. Correctly scoped
(`L>=10`, primitive).

**Constants and union bounds — PASS** (with repair R2 for the note's
*presentation* of the proof; see §3). Independently recomputed exactly:
`p_10,p_11>1/2`, `Q_10,Q_11<1/2`, `g(p_10)>=47/10000`, `g(p_11)>=39/10000`,
`28000*10^8<=3*10^12`, and audit [B] proves the four union-bound
inequalities for **all** `u>=3`, `L>=10` analytically (coefficient
comparison), not only on the note's grid.

**Literal notation — PASS.** `A^k` is used as literal concatenation
throughout (Sections 0, 2.1, 3, 6 and the verifier); no set/type reading
occurs. The `A^10` count `(x-9)+(z-9)` in Remark 6.2 is correct and
audit-checked [E].

**Status lines — PASS.** The note labels itself "not yet independently
audited", Goal B (Goal A explicitly not proved), slice `(P-sound)`
(explicitly `B=L`), no milestone claim, no lower bound. The ratio
`T(u,L) <= 3x10^12 N*` and the `C0=3x10^12` slice constant are as proved.
No overstatement found.

## 3. Repair R2: the union bounds need the analytic argument (Theorems A14, S14)

As written, Theorem A14's probability estimates end with
"`(T/L)g((19/20)^k) >= ln2 (u+3) + lnL` (verifier [B] on its grid)".
A finite grid is evidence, not a proof for all `L>=10`, `u>=3`. The
inequalities are true with wide margin; the missing four-line proof is:

`T/L >= 14000(u+1+ell)` (Lemma 4.2) with `ell=lnL>=0`, `u>=0`. For the
true events it suffices that `A:=14000 g(p_k)` satisfy `A>=1` and
`A>=3 ln2`, since then
`A(u+1+ell)-ln2(u+3)-ell = (A-ln2)u+(A-1)ell+(A-3ln2) >= 0`.
For the false events,
`A(u+1+ell)-ln2(u+3)-2k ln2-ell = (A-ln2)u+(A-1)ell+(A-(2k+3)ln2)`,
needing additionally `14000 E_10 >= 23 ln2` and `14000 E_11 >= 25 ln2`.
Audit [B] verifies each of these exactly with the rational `ln2` upper
bracket (`A_true11 = 14000 g(p_11) >= 54`, `14000 E_11 >= 25 ln2hi`, etc.).
**Exact repair R2:** insert this coefficient comparison in place of the
grid citations in Theorems A14 and S14. The verifier grids may remain as
evidence. Theorem S14 additionally uses `n>=30000 L(u+lnL)>=T(u,L)`
(Lemma 4.2 upper + `30000>=28000`) and the front-end hypothesis
`30000(u+ell)>=14000(u+1+ell)` (`16000*3>=14000` at `u>=3`); both audit
checked [B].

## 4. Repair R1 (Lemma K14 statement) and R4 (Lemma M14 proof)

### R1: Lemma K14's "`< 1/2`" is false for `k>=14`

Lemma K14 states `FW_k(S,U) <= 1-(19/20)^k < 1/2` for all `k>=1`. The
bound is proved correctly for all `k`, but
`1-(19/20)^14 = 839393314217115879/1638400000000000000 > 1/2` (audit [B]),
so the trailing clause is false as stated. It holds iff `k<=13`
(`p_13>1/2>p_14`, audit [B]). All uses are `k in {10,11}`
(`1-(19/20)^10, 1-(19/20)^11 < 1/2`), so no downstream argument is
affected — in particular the note does **not** repeat the predecessor's
Lemma 5.1 mistake: K14 is correctly restricted to distinct-window `S`
(the `A^40` counterexample is correctly recorded and audit-rechecked [D]),
and Theorem S14 never invokes false-match means. **Exact repair R1:**
change the conclusion to "`<= 1-(19/20)^k`, which is `<1/2` for `k<=13`".

### R4: Lemma M14's proof as written has two gaps; statement survives

The statement (same `D_9`, `supp(D_10)` and `supp(D_11)` inclusions,
`g` primitive with distinct `10`-windows `=>` `g` is a rotation of `S`)
is **not** disproved: exhaustive analogues `k=1,2,3` (audit [C]:
`q=2,3,4`, `L` up to 12) and a seeded random-Euler-circuit search at the
actual parameters `k=9` (120 spectra x 40 circuits, plus `k=1,2,3`
analogues) found no counterexample, and the two sharpness witnesses
(`AACACC`/`AACCAC`, `AAACAACC`/`AAACCAAC` at `k=2`) re-verify exactly
[audit C]. But the written proof does not work:

1. **Induction step.** `gamma_t` is a *9-mer* type, and the induction
   hypothesis is only equality of 9-mer types at step `t`. The sentence
   "In `g` the `10`-mer type `gamma_t` occurs at most once, so `g` has at
   most one `10`-mer type following `gamma_t`" is incorrect: distinctness
   in `g` bounds occurrences of each *pair* `(gamma_t,delta)`, not the
   number of successors of `gamma_t` (which can be `D(gamma_t)`, many).
   From type equality at `t` alone, `(delta_1,epsilon_1)=(delta_2,epsilon_2)`
   does not follow.
2. **Final step.** "`M_S=M_g` means the successor permutations coincide
   as maps on the `9`-mer occurrences" glosses over copies: `M` equality
   is equality of *type-pair* multisets. A repeated 9-mer type has
   several copies with distinct successors, and the incoming-to-outgoing
   copy matching is not pinned by `M` alone (this is exactly the
   type-level ambiguity behind spectrum-equal word pairs). The
   `11`-mer support equality is needed to pin it.

**Exact repair R4 (replacement proof).** Strengthen the induction
hypothesis to *pair* equality and close via the `11`-mer next-map:

> Suppose `M_S` is not simple; let `(alpha,beta)` be a 10-mer type used
> twice in `S`, at positions `x_1 != x_2` (starts of `alpha`), and `pi`
> the successor map on positions of `S`. Claim: for all `t>=0` the pairs
> of consecutive 9-mer types at `(pi^t x_1, pi^{t+1} x_1)` and
> `(pi^t x_2, pi^{t+1} x_2)` are equal. Base `t=0` is `(alpha,beta)` on
> both sides. Step: given the equal pair `(gamma,delta)` at time `t`,
> the following types `epsilon_i` give 11-mers `(gamma,delta,epsilon_i)`
> in `supp(D_11(S)) subset supp(D_11(g))`; in `g` the 10-mer
> `(gamma,delta)` occurs exactly once, so its following 9-mer is unique
> in `g`, hence `epsilon_1=epsilon_2` and the pair at `t+1` is equal.
> Thus the 9-mer type sequence is invariant under the shift by
> `p` (distance `x_1 -> x_2`), so `S[i]=S[i+p]` for all `i`; by
> primitivity (invariance under `gcd(p,L)`) `L | p`, contradicting
> `x_1 != x_2`. Hence `M_S` is simple, `supp(D_10(S))=supp(D_10(g))` and
> `M_S=M_g`. Moreover `S` now has distinct 11-windows (a repeated
> 11-mer would repeat its 10-prefix), as does `g`, so
> `|supp(D_11(S))|=|supp(D_11(g))|=L` and the inclusion is an equality.
> For `U` in the common `10`-support there is therefore a unique
> `11`-mer in both supports with `10`-prefix `U`, hence a common
> next-10-mer map `U |-> V[1..10]`; both words traverse this map as a
> single `L`-cycle, so `g` is a rotation of `S`. □

With R4, Theorem S14's reduction (`E1 cap E2 cap E3` + verified output
`=>` hypotheses of M14) is correct, and S14's uniformity is genuine: it
uses only the true-window events `E2,E3` (Lemma 4.1's lower mean
`E[X]>=m(19/20)^k>=p_k` is valid for *every* `S`, with no distinctness
hypothesis) and the verifier equalities of check_14 steps 4–5. It
therefore does **not** repeat the predecessor audit's second mistake
(the false outside-`H_T` mean bound in the old R13-S line): no
false-positive event and no `FW_k<1/2` is used. **Verdict S14: PASS with
repairs (R4, R2).** Note the scope is exactly the *slice*: truths
`|S|=L`, `B=L`. Full Definition-P `(P-sound)` (all `B>=L`, `|S|<=B`) is
not claimed and not proved; the note's "unconditional slice" wording is
accurate.

## 5. Repair R5: Theorem R14's identity is false under the literal definitions

Section 0 defines `H^(k)={S in H_10 : L cyclic k-windows distinct}` with
no `RES` restriction and asserts "`H_T = H^(9)`". But `H_T` in
`x10-res-506.md` (audited, repair F10/F15) is
`(RES \ H_R1) cap {9-mer-singleton}`, `L>=400`. These differ, and the
identity as printed,
`RES \ H_R1 = H_T u (H_2 \ H_T) u R_11`,
fails under **both** readings of `H_T`: the middle term
`H_2 \ H_T` is not restricted to `RES \ H_R1`, so words of `H_2` outside
`RES` land on the right but not the left.

*Explicit finite witness* (audit [E]): a deterministic greedy word `w`
of length `400` with `w = A^9` followed by an `A`-free tail, verified
directly to be primitive, `9`-mer-singleton, `10`-window-distinct, with
anchor `A^9` unique and `W(A^9) <= 1/20` exactly. Hence
`w in A_dag(400)`, so `w notin RES` by definition, while
`w in H^(9) subset H_2` and `w notin R_11`. Under the `x10-res` reading
`w` is in the middle term `H_2\H_T`; under the Section-0 reading
`w in H_T=H^(9)`. Either way it is on the right and not on the left of
the printed identity. (The proof's last steps — monotonicity of `H^(k)`,
`k*(S)>=11` iff some `10`-window repeats, disjointness — are correct;
only the `H_T=H^(9)` identification and the unrestrict​ed middle term
are wrong.)

**Exact repair R5:** with `H_T` the `x10-res` class, restate as

```
RES \ H_R1 = H_T  u  ((RES \ H_R1) cap H_2 \ H_T)  u  R_11   (disjoint),
H_T = (RES \ H_R1) cap H^(9),   H_2 = H^(10) (unrestricted),
```

and replace Section 0's "`H_T=H^(9)`" by
"`H_T = (RES\H_R1) cap H^(9) subset H^(9) subset H_2`". The "at `L>4^10`,
`H_2` empty so `R_11 = RES\H_R1`" corollary is unaffected. Theorem A14
still closes the repaired middle term (it closes all of `H_2`).
**Verdict R14: FAIL as stated; repaired identity PASS.**

## 6. Repair R3 (Theorem V14), R6 (Proposition N14), R7 (note's verifier), R8 (statement hygiene)

**R3 — worst-case `O(nL)` (Theorem V14): PASS with repairs.** The proof
counts hash-table steps as `O(1)` and explicitly as "`O(L)` expected for
the hash set" (verifier step 2), while the theorem claims deterministic
worst-case `O(nL)`. Hashing as specified does not establish worst-case
bounds. **Exact repair:** implement the counting deterministically —
direct arrays indexed by the packed base-4 `k`-mer (`4^10` / `4^11`
counter entries, a constant independent of `n,L`; zeroing is absorbed in
the `O(nL)` constant for `n>=1`), and distinctness of the `L` packed
`10`-windows by radix sort (`O(L)` passes for fixed-width keys); add the
(I-ENV) citation of §1 for the saturated envelope (which supplies the
`n>=L` rejection absorbing primitivity). Also make step 6 of `out14`
explicit (**R3b**): define `next(U) := s(U)[1..10]`, check
`next(U) in F_10`, that `next` is a permutation of `F_10`, and that it
is one `L`-cycle (Theorem A14's proof already uses this map correctly).
The branch's prefix-function primitivity test (`O(L)`) vs the proof's
divisor enumeration (`O(L^{3/2})`) should be unified (**R3c**; either is
`O(nL)` at the gate / under the envelope). As with the audited siblings,
the integer exponent `u` is treated as a word-level input; if `u` is
supplied in binary with many words, the `O(1)` gate claim needs that
convention stated (**R3d**, minor).

**R6 — Proposition N14: PASS with minor repairs.** Parts (a)–(d) are
correct: primitivity by the `|W|<L` distinct-10-mers argument; every
`9`-mer 4 times; `S notin H_R1` since at `A^8` the non-loop out-edges
`A^8C,A^8G,A^8T` have total multiplicity `12>1` (audit [F] recomputes
from an independent prefer-max construction, including uniform spectra,
runs `<=10`, letter counts `4^9`, primitivity by prefix function).
Part (e): `H_V` exclusion uses "`R1` fails" — the multiplicity failure
(12) alone refutes only the `R1mult` reading, but `S` has *three
distinct* non-loop out-edges at `A^8`, so it also fails the distinct-edge
reading (audit [F]); say so. The `NP1-home` step (divisors of `4^10`
are powers of 2; `p<=256`; `p+18<4^9`) is audit-checked [F] and matches
the audited predecessor's total-1 reading. Part (f) and the `REFL`
reading are, as the note itself records, interpretations of the imported
class names (repair F11 lineage) — flagged, acceptable, conditional.
Part (g): exclusion from `A_dag` already follows from `L=4^10>4^9`
(pigeonhole emptiness, anchor Proposition E); the exact
`W(a)=4((21/20)^9-1)>1/20` computation (audit-checked for `A^9`; by
uniformity the same for every anchor) is unnecessary — **R6:** delete or
mark it as a remark. Overall N14 **PASS** modulo its flagged readings
and R6.

**R7 — the note's verifier uses one float.** `verify_506_x10_resrep.py`
line 204 decides `3*10**12*10**-8 >= 28000` in binary floating point
(value `30000.0`), contradicting its header and the note's Section 9
claim of no floating point in any decision. The inequality is true.
**Exact repair:** replace with the integer check
`3*10**12 >= 28000*10**8` (or the `Fraction` form in audit [B]).
No other float decision was found in that verifier; sections [A]–[F]
otherwise re-verified independently above.

**R8 — statement hygiene (minor).** Carry "`L>=10`" into Theorem A14's
statement in Section 4 (currently only in the Section 0 preamble), since
`out14` abstains for `L<10` and `(P-complete)` is false without it.

## 7. What was tried and not found (failed approaches of this audit)

- **Counterexample to Lemma M14's statement:** none. Exhaustive small
  analogues (`k=1,2,3`; `q=2,3,4`), the note's two sharpness witnesses
  rechecked hypothesis-by-hypothesis, and seeded random Euler circuits
  at `k=9` (actual parameters) plus `k=1,2,3` analogues — all negative
  (audit [C]). The defect is in the written proof, not the statement;
  R4 repairs it.
- **A gap in the slice uniformity of S14:** none found beyond R4. In
  particular S14 uses no false-match bound and no distinctness on `S`;
  the verifier equalities `F_k = supp(D_k(g))` do the work, as the note's
  Remark 5.1 says. The `L<10` abstention and `n>=T` derivation from
  `n>=3x10^12 N*(L,L,2^-u)` check out (R2).
- **Overstatement:** none. The note does not claim Goal A, full
  `(P-sound)`, a lower bound, or milestone completion; limitations
  (Section 7) including the level-`k>=14` arithmetic ceiling and the
  `k=12` union-bound failure at `T` (audit [B] recomputes
  `p_13>1/2>p_14` and the level-12 failure exactly) are accurate.

## 8. Finite verifier of this audit

`python3 docs/research/verify_506_x10_resrep_audit.py` (standard library
and `fractions` only in decisions; fixed-seed deterministic searches
labelled as evidence). It checks:

- [A] rigorous brackets `69/100 < ln2 < 7/10`, `ln2>2/3`, `ln10>2`,
  `27/10<e<68/25`, `e^2<10`, on a grid including `2^20-1`, `999983`;
  each `ln L` bracket self-tested against `2^e <= L < 2^(e+1)`;
- [B] `p_10,p_11>1/2`, `Q_k<1/2`, `g(p_10)>=47/10000`, `g(p_11)>=39/10000`,
  the `g`-derivative numerator identity, the *analytic* for-all-`u,L`
  union-bound coefficient inequalities (`14000 E_11 >= 25 ln2hi` etc.),
  Lemma 4.2 coefficients, `28000*10^8<=3*10^12` in integers,
  `p_13>1/2>p_14`, the level-12 failure at `T(3,10)`, the `k=14`
  K14-clause witness `1-(19/20)^14>1/2`, grid spot-checks;
- [C] M14 statement exhaustive at `k=1,2,3` (`q=2,3,4`), both sharpness
  witnesses hypothesis-by-hypothesis, seeded `k=9` random-Euler search
  (120x40) and `k=1,2,3` analogues (150x40) — no counterexample;
- [D] `FW_10(A^40, CA^9) > 1-(19/20)^10` exactly; `10`-distinct `=>`
  `11`-distinct brute force;
- [E] the explicit `A_dag` witness at `L=400` (Section 5) and the
  run-swap `A^10` count formula;
- [F] the de Bruijn order-10 instance from an independent prefer-max
  construction: spectra, runs `<=10`, both `R1` readings failing,
  `W(A^9)>1/20` exactly, divisor bound `p<=256`.

Recorded output 2026-12-13:

```
[ok] [A] 31 checks
[ok] [B] 89 checks
[ok] [C] 14 checks
[ok] [D] 7009 checks
[ok] [E] 10 checks
[ok] [F] 13 checks
OK: all x10-resrep audit checks passed (7166 checks)
```

## Ledger

- **Question.** Independent audit of `x10-resrep-506.md` at `73fe1a7e`
  (#506 milestone 2, exactly `eps=1/20`): check every statement/proof
  (V14, A14, S14, R14, K14, K14', 4.1, 4.2, M14, 6.1, N14), constants and
  union bounds with rigorous `ln` brackets, slice `(P-sound)` for every
  length-`L` truth, worst-case `O(nL)`, the decomposition identity,
  literal notation, and status-line honesty; PASS / PASS with repairs /
  FAIL per item with exact repairs.
- **Result.** **PASS with repairs R1–R8 overall.** As written: Lemma K14
  `<1/2` clause false for `k>=14` (R1; uses at `k=10,11` unaffected);
  Lemma M14's proof invalid at the induction step and final step, while
  its statement survives — no counterexample found exhaustively at small
  analogues or by seeded search at `k=9`, and a repaired proof is given
  (R4); Theorem R14's literal identity false under both readings of
  `H_T`, with an explicit `A_dag` witness (R5; repaired identity true).
  Theorems A14/S14, Lemmas 4.1/4.2/6.1, Corollary K14', Proposition N14
  (modulo its flagged readings), the `T(u,L)<=3x10^12 N*` constant, the
  unconditional slice argument (no false-match mean used), literal
  notation, and all status lines are otherwise correct as claimed.
- **Epistemic class.** Independent audit: analytic re-derivation and
  exact finite computation (`Fraction`/integer) plus labelled seeded
  search evidence. Repairs R1–R8 are proof-text/statement repairs
  supplied here; they are not themselves Lean-checked.
- **Assumptions.** The #506 scope lock; exactly `eps=1/20`; the audited
  imports at their audited scopes (Section 1), including the (I-ENV)
  shared envelope to be cited (R3); for N14 the class readings the note
  flags (REFL/SUPERLIN components, NP1 total-1).
- **Evidence.** This note Sections 1–7; verifier
  `verify_506_x10_resrep_audit.py` [A]–[F] (7166 checks, Section 8);
  the note's own verifier re-run (7382 checks) and float located (R7).
- **Failed approaches.** Counterexample search against M14's statement
  (exhaustive small analogues + seeded `k=9` Euler-circuit search): none
  found — the failure is proof-only. Direct attack on S14 uniformity via
  the predecessor's false-mean pattern: not present (S14 uses true-window
  events only). Attack on constants/`ln` brackets: survived exact
  recomputation, including analytic for-all-`u,L` union bounds (R2).
- **Recommended next packet.** Apply R1–R8 to `x10-resrep-506.md` (items
  R4 and R5 are the substantive ones), then a short re-audit of the
  repaired M14/R14 text only; substantive next mathematics remains
  decoding `R_11` (repeated `10`-mers), where both spectra are
  insufficient.
- **Branch and commit.** Branch `research/506-s50-resrepaudit-20261213`,
  based on `origin/research/506-s50-resrep-20261213` at `73fe1a7e`.
  Only `docs/research/x10-resrep-audit-506.md` and
  `docs/research/verify_506_x10_resrep_audit.py` are added by this
  packet (signed commit, no merge into `main`, no GitHub post; the
  commit itself is this note's commit — see `git log`).
