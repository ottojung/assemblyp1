# Independent audit of the X10' `RES \ H_R1` 9-mer-singleton note: R13-C, R13-S, N13, O13, O(nL) (#506 milestone 2, exactly eps = 1/20)

Status: **independent audit, not the author's note. Overall verdict: PASS
with repairs (F1-F15); no fatal gap.** The central theorems (R13-C, R13-S,
N13, O13) survive every finding below, but three proofs and two auxiliary
statements need exact repairs, and the two theorem proofs R13-C and R13-S
each have an invalid line as written (union arithmetic; a concentration
bound outside its home class). The audited note and verifier are at
`origin/research/506-s50-x10res-20261213` = `c18e76d0`
([x10-res-506.md](x10-res-506.md), [verify_506_x10_res.py](verify_506_x10_res.py)),
based on `origin/optimal-noisy` at `4f24b359`. I wrote none of it.

Companion verifier of this audit:
[verify_506_x10_res_audit.py](verify_506_x10_res_audit.py) (standard library
and `fractions` only; exact integer/Fraction arithmetic; no randomness; no
floating point in any decision). Its recorded output is in Section 5.

Labels: **PASS**, **PASS with repair(s)**, **FAIL** are verdicts on the
audited statement or proof. **proved here (audit)** is an argument in this
audit; **verified finite (audit)** is an exact bounded computation, evidence
only; **imported audited** is a statement of a named note at its audited
scope; **open** is unproved. Source facts, proofs, finite computations and
conjectures are kept distinct.

## 0. Verdicts

Per packet item:

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every statement and proof | **PASS with repairs** (F1, F2, F3, F4, F5, F9, F14): two auxiliary statements false as stated (Lemma 5.1 general form; Proposition 6.3), two main proofs with an invalid line, one proof typo |
| 2 | Every constant and tail bound; rigorous brackets for `ln 2` and `e` | **PASS with repairs** (F1, F2, F6, F7): `ln 2` and `e` brackets are valid and sufficient; the `0.099` gap bound is false and the `0.046` ledger constant is unexplained; the union total is arithmetically wrong |
| 3 | Worst-case `O(nL)` including preprocessing and output | **PASS** (F16): branch and `check_13` are `O(nL)`; the `O(L^{3/2})` primitivity step is absorbed only above the gate, which holds; hash-table worst case is the repository-wide word-RAM convention |
| 4 | Slice `(P-sound)` for every length-`L` truth, not just home-class words | **PASS with repairs** (F3): the statement is true for every `S in C_506` with `|S| = L`, but the written `G2` mean bound uses Lemma 5.1 outside `H_T` and is false there; a full repair is given |
| 5 | Home class and remainder exactly as stated (Boolean identity) | **PASS**: `H_T = (RES \ H_R1) cap Sing`, remainder `= (RES \ H_R1) cap not Sing =` words with a repeated 9-mer; `H_T` at `L = 4^9` is exactly the de Bruijn family |
| 6 | Imports at their audited scopes | **PASS with repairs** (F15): (I-YARD), (I-FE), (I-DEF) in scope; one citation error for (I-SPEC); REFL/C2odd/C3neq readings are interpretation (F11) |
| 7 | `A^k` and similar word notation literal | **PASS**: every `A^k` occurrence in the note and verifier is a literal repetition (`A^8`, `A^9`, `A^x`, `(cycle)^m`, `W^t`); no non-literal use found |
| 8 | Status lines overstate? | **PASS with repairs** (F8, F10-F13, F15): "not yet audited" is honest; "closed" is qualified by "slice"; several minor overstatements are listed |

Per result:

| Result | Verdict |
|---|---|
| Lemma 3.1 (transitions of a primitive word) | **PASS** |
| Lemma 3.3 (functional + singleton) | **PASS** |
| Lemma 5.1 (false 10-mer weight) | **FAIL as stated** (counterexample), **PASS with repair** F1 |
| Lemma T13 (i), (ii), (iii) | **PASS** as statements; (iii) **PASS with repair** F4 |
| Theorem V13 (`check_13` is `O(nL)`) | **PASS** |
| Theorem R13-C (`(P-complete)` on `H_T`, `c = 3x10^12`) | **PASS with repair** F2 (statement true; union total wrong as displayed) |
| Theorem R13-S (slice `(P-sound)`, `C0 = 3x10^12`) | **PASS with repair** F3 (statement true; `G2` mean bound invalid for general `S`) |
| Proposition 6.1 (de Bruijn in `H_T`) | **PASS** (minor F11) |
| Theorem N13 (`H_T` nonempty; `= ` de Bruijn at `L = 4^9`) | **PASS** (wording F14) |
| Proposition O13 (spectrum-only obstruction) | **PASS with repair** F9 (proof needs an explicit choice of `n`) |
| Proposition 6.3 (run-swap example) | **FAIL as stated** (counterexample), **PASS with repair** F5 |
| Finite verifier [A]-[H] | **PASS with repairs** F6 (weaker exponent check; missing checks) |

## 1. Target, sources and method

Audited note: [x10-res-506.md](x10-res-506.md) at `c18e76d0`; its companion
[verify_506_x10_res.py](verify_506_x10_res.py). I ran the companion: it
passes (36 checks) and its full output equals the recorded block of Section 9
of the note byte for byte (reproduced by `diff`).

Imports read at their audited scopes (all present in the audit worktree):

- [composition3-promise-506.md](composition3-promise-506.md) Sections 1.1,
  1.2, 3.2 and `X5` (Definition P/V, `C_506`, `N*`, `N*(L,L,delta) >=
  10^{-8} L(t+ln L)`, monotonicity in `B`) with its audit;
- [x10-decoder-506.md](x10-decoder-506.md) Section 2 (`G9(D)`, `R1mult`,
  `H_R1`, `A_dag`, `COVER_anchor`, `SUPERLIN`, `RES`, `NP1-home`, `H_V`,
  `H_ACAG^bal`, `VC`) and [x10-decoder-audit-506.md](x10-decoder-audit-506.md)
  (PASS with repairs R-1..R-4; R-4 is the multiplicity reading of `R1`);
- [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2 and 5.2
  (`W(a)`, `A_dag`, `H_V`, `SUPERLIN`, `RES`, `COVER_anchor`) with its
  re-audit, and [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
  (the `h = L+1` witness);
- [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  Theorem A1 with its audit (PASS A1-A3), and
  [full-read-dispatch-506.md](full-read-dispatch-506.md) Theorem 2.1;
- [full-read-blocks-506.md](full-read-blocks-506.md) Section 4.1
  (`H_ACAG^bal`), [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
  Lemma 1.1 (promise automatic at `h = L`), and
  [shared-verify-composition-506.md](shared-verify-composition-506.md) (the
  shared `(g,c)` core costs `O(|g|L)`);
- the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Context, not imported by the audited note: the whole-read decoder note
`x10-wholeread-decoder-506.md` on `origin/optimal-noisy` (`1cb7e820`). Its
reversal-symmetry obstruction (Theorem A there) is for reversal-invariant
statistics; `out13` counts *oriented* 10-mers, whose multiset is reversed,
not preserved, by reversal, so it does not apply. The note under audit does
not cite it (it postdates the audited note's base), and nothing below rests
on it.

Method: I re-derived every definition-level statement myself, checked each
import against its source, and wrote a new exact verifier (not importing or
copying the audited note's) covering the parametric claims that admit a
finite check: the `ln 2`/`e`/`ln L` brackets, Lemma T13 on a grid, Lemma 5.1
(with a counterexample and the corrected case), the concentration
coefficients and union arithmetic, a de Bruijn order-9 instance built by a
different algorithm (FKM instead of the note's prefer-max greedy), a second
de Bruijn sequence, the run-swap pair, the Boolean home/remainder identity,
and toy reconstruction.

## 2. Findings and exact repairs

### F1. Lemma 5.1 is false as stated (FAIL as stated; PASS with repair)

**Statement audited.** *Let `S` be any word of length `L >= 10` and `U` a
10-mer not a cyclic window of `S`. Then `FW(S,U) := sum_{p in Z_L}
Pr[noisy S[p..p+9] = U] <= 1 - (19/20)^10 < 1/2`.*

**Counterexample (proved here (audit), verified finite (audit)).** Take
`S = A^40` and `U = C A^9`. Every one of the 40 windows is `A^10`, at
Hamming distance 1 from `U`, so
`FW = 40 * (19/20)^9 * (1/60) > 0.42 > 1 - (19/20)^10 = 0.40126...`.
For `S = A^L` the value grows linearly in `L`, so the `< 1/2` part also
fails for large `L`.

**Where the proof breaks.** `N_d` is the number of *positions* `p` at
distance `d`, and the bound `N_d <= C(10,d) 3^d` counts *distinct* 10-mers at
distance `d`. With repeated windows `N_d` can exceed it: in the example
`N_1 = 40 > C(10,1) * 3 = 30`.

**Exact repair.** Add the hypothesis that the cyclic 10-windows of `S` are
pairwise distinct (implied by 9-mer-singleton, which the note assumes at
every actual use, `S in H_T`), or state the lemma only for `S in H_T`. Under
that hypothesis the proof is correct: `N_d <= C(10,d)3^d`, and the binomial
identity `sum_{d>=1} C(10,d)3^d (19/20)^{10-d}(1/60)^d = 1-(19/20)^10` is
exact (verified finite (audit)). The only use of Lemma 5.1 is `G3` in
Theorem R13-C, where `S in H_T`; the repair suffices there. It is *not*
valid for the `G2` line of Theorem R13-S (see F3).

### F2. Theorem R13-C: the union total does not give `2^-u` (PASS with repair)

**Finding.** The proof concludes
`Total failure <= 2^{-(u+1)} + 2^{-(u+1)} + 2^{-(u+1)} <= 2^-u`. The middle
inequality is false: three times `2^{-(u+1)}` is `(3/2) 2^-u > 2^-u`. If the
third term is taken at its actual displayed value `2^{-(u+2)}` (from `G3`),
the sum is `(5/4) 2^-u`, still too large. Verified finite (audit): for
`u = 3,4,7`, `3 * 2^{-(u+1)} > 2^-u`, while
`2^{-(u+1)} + 2 * 2^{-(u+2)} = 2^-u` exactly.

**Exact repair (proved here (audit)).** `G2`'s union bound is far stronger
than `2^{-(u+1)}`: the per-pair exponent is at least
`(47/10000)(n/L)` and `n/L >= 14140(u+1) + 9940 ln L`, so the union over at
most `L` pairs is at most
`L exp(-(47/10000)(14140(u+1) + 9940 ln L))`
`= exp(-66.45(u+1)) L^{-45.7} <= 2^{-(u+2)}` for `u >= 3`, `L >= 2`.
Then `2^{-(u+1)} + 2^{-(u+2)} + 2^{-(u+2)} = 2^-u`. (Alternative: run
(I-FE) at exponent `u+2` and enlarge `T`, which changes the stated `T`.)

### F3. Theorem R13-S: the `G2` mean bound is outside `H_T` (PASS with repair)

**Finding.** R13-S quantifies over every `S in C_506` with `|S| = L`, but its
proof reuses `G2`'s line
`E[X_i] <= m p + (1 - (19/20)^10)`,
which was justified by Lemma 5.1 and hence only for 9-mer-singleton `S`.
For a general `S` it is false. Example (verified finite (audit)):
`S = A^99 C`, `U = A^9 C` (a true window, `m = 1`) has
`E[X_i] = 3957170188553/2560000000000 = 1.5457... > 1 = m p + (1-p)`.

**Exact repair (proved here (audit)).** Bernstein's lower tail needs no
upper bound on the mean. For every true pair, `mu = E[X_i] >= m p >= p >
1/2`, and
`g(mu) = (mu-1/2)^2 / (2 mu + (2/3)(mu-1/2))`
has derivative `(mu-1/2)(8mu+2) / (3 (2mu+(2/3)(mu-1/2))^2) > 0` for
`mu > 1/2`. Hence the per-pair exponent is at least
`(n/L) g(p) >= 0.0077 (n/L)`, and with `n/L >= 9940 ln L` the union over at
most `L` pairs is at most `L^{-75.5} <= 2^{-(u+1)}`. Verified finite (audit):
`g(p) = 0.007717... >= 77/10000`, and `g` is increasing on `[p, p+10]`.
With this replacement the rest of the R13-S proof (the `T_S = T_g` argument
via Lemma 3.1 and primitivity) is correct, and the statement holds for every
length-`L` truth, not just home-class words.

### F4. Lemma T13(iii): the displayed intermediate is wrong (PASS with repair)

**Finding.** The proof writes
`T/L >= 14000(u+1) + 9800 ln L >= 14000(u+1+lnL) by (i)`. The middle term is
*smaller* than the goal (`9800 ln L < 14000 ln L`); verified finite (audit).
The statement itself is true: on a grid of `302` values of `L` (and `u in
{3,4,5,6,10}`) with a rigorous rational bracket for `ln L`, `T >=
14000 L(u+1+lnL)` holds.

**Exact repair.** Use `b`, not `ln L`, in the middle:
`T/L >= 14140(u+1) + 9940 b >= 14000(u+1) + 9800 b >= 14000(u+1) + 14000 ln L`
by (i) (`b >= (10/7) ln L`).

### F5. Proposition 6.3 (and Remark 3.2) need `x != z` (FAIL as stated; PASS with repair)

**Finding.** At `x = z` the two words are rotations: with `x = z = 12`,
`y = 10`, `w = 9`, rotating `A^12 C^10 A^12 G^9` by `x+y = 22` gives
`A^12 G^9 A^12 C^10 = S'` (verified finite (audit), Booth). The statement
"not rotations of each other" is therefore false as stated; the proof's
"different cyclic order of the two A-runs" silently assumes `x != z`.

**Exact repair.** Add `x != z` to Proposition 6.3. Then the rotation claim is
correct (the two `A`-runs have distinct lengths, so the cyclic run sequences
cannot match), and the spectrum/transition equality proofs are correct for
all `x,z >= 10`, `y,w >= 1` (verified finite (audit) on a grid). In
Remark 3.2 replace "for equal run lengths" by "with `x != z` (and `y = w` if
the swapped runs are to have equal lengths)": at `x = z` and `y = w` the pair
is a rotation pair, contradicting the remark's `[S] != [S']`.

### F6. The companion verifier does not check what it claims (PASS with repairs)

**Findings.** (a) `[B]` checks `g >= 1/213 = 0.004695...`, which does not
justify the `0.0047` exponent used in the note; it should check
`g >= 47/10000`. (b) `[B]` does not check Lemma T13(i) or (iii) at all,
nor the `4^10 e^{-14} <= 1` factor of the `G3` union, nor the total-failure
arithmetic. (c) `[G]` checks one run-swap instance only, and the general
Proposition 6.3 is false at `x = z` (F5), so the finite check does not
certify the parametric statement.

**Exact repair.** Add the checks of F1-F4 to the companion verifier (this
audit's verifier does exactly that), or weaken the Section 9 claims.

### F7. The `0.099` gap bound is false (PASS with repair)

`p - 1/2 = 0.098736... < 0.099`; the line "gap at least `m p - 1/2 >=
0.099`" should read `> 0.0987`. No conclusion depends on it (the exponent is
computed from the exact gap).

### F8. The ledger constant `0.046` is unexplained (PASS with repair)

The ledger says "the overlap structure is what makes Lemma 5.1 constant
`0.046`". The Lemma 5.1 bound is `Q = 1-(19/20)^10 = 0.40126...`; `0.046`
matches no displayed quantity in the note (nearest candidates: `Q`, and
`(19/20)^10/57 = 0.0105`). Replace by `Q` or explain the number.

### F9. Proposition O13: "at any sample size" needs an explicit `n` (PASS with repair)

`(P-complete)` is required for every `n >= N_q`, but (I-FE)'s good event
`Dhat = D_S` is guaranteed only for `n >= 14000 L(v+ln L)`. The proof should
take `n = max(N_q, 14000 L(u+1+lnL))`, which is an allowed sample size, so
the good event has positive probability under both truths and the same
spectrum-only output must serve both rotation classes. The conclusion is
correct; the phrase "at any sample size" should be "for no sample-size
function `N_q` (uniformly in `u >= 3`)".

### F10. `H_T` is stated at `L >= 10`, `RES` is audited at `L >= 400` (PASS with repair)

`H_T` is defined for `L >= 10` using `RES \ H_R1`, but `RES` uses `A_dag`,
which the anchor note defines for `400 <= L <= 4^9` (for `L < 400` the
`SHORT` tag covers all of `H_10` and the decomposition is not stated). At
`10 <= L < 400` the definition is outside the audited scope. Repair: state
`H_T` for `L >= 400`, or extend `A_dag(L) = emptyset` explicitly for
`L < 400` (consistent with the `SHORT` coverage).

### F11. `REFL`, `C2odd`, `C3neq` readings are interpretation (PASS with repair)

The audited sources do not spell out the definitions of these `SUPERLIN`
components (the whole-read note records the same for `C3neq`), and the
`REFL` step of 6.1(e) uses Proposition R's no-unique-9-mer property, which is
proved for the three-marker family with gaps `>= 9`, `L >= 30`. The
conclusion is nevertheless right for a decisive reason: a de Bruijn sequence
has every letter count `4^8 = 65536`, so it cannot lie in a family whose
members have a letter of multiplicity 1, 2, or 3. Repair: use the
letter-count argument, or define the three classes precisely before using
them.

### F12. "H_T is a proper subfamily" is not established (PASS with repair)

The Note after 6.3 says the pair shows `H_T` is proper. The pair is *not*
claimed (and not shown) to lie in `RES \ H_R1`, so it does not prove
`(RES \ H_R1) \ H_T` nonempty. The note itself makes no nonemptiness claim
for the remainder. Repair: say "proper subfamily of the primitive
length-`L` words" or drop the sentence; remainder nonemptiness stays open.

### F13. Introduction: "a nonempty part of it" (PASS with repair)

"This note shrinks that first piece to `(RES \ H_R1) \ H_T` and exhibits an
`O(nL)` verified slice decoder on a nonempty part of it, including the de
Bruijn extreme": the decoded part is `H_T`, the complement of the shrunk
remainder. Reword to "on a nonempty part of the first piece, namely `H_T`".

### F14. Minor wording (PASS with repairs)

- Theorem N13: "`H_T` is nonempty" is a statement at `L = 4^9`; say so.
- Theorem R13-C's proof says "`g = S`"; `g` is a rotation of `S` (the branch
  starts its traversal at an arbitrary support element). The theorem is
  stated correctly.
- Proposition 6.3 is labelled "finite" while it is a parametric statement
  checked at one finite instance; the parameter proof is prose.
- "Large subfamily": only nonemptiness and the de Bruijn extreme are shown;
  keep "large in the de Bruijn extreme" qualified.

### F15. Citation and label repairs (PASS with repairs)

- (I-SPEC) cites "composition3 Definition P"; `C_506` is composition3
  Section 1.1 (Definition P is the branch interface, Section 3.2).
- `H_R1` is cited as "x10-decoder-506.md Section 0" in Section 2 of the note;
  its definition is Section 2 there (Section 0 only mentions it).
- Theorem R13-S is headed "(P-sound)", but Definition P's `(P-sound)` clause
  quantifies `B >= L`; the theorem proves the slice `B = L`. Keep "slice
  `(P-sound)`, `B = L`" in the theorem header (the title and Section 8 are
  already honest about this).
- The homomorphism `H_10 \ VC = ...` is quoted for `L >= 400`; the note's
  relation paragraph omits the range.

### F16. `O(nL)` and hash tables (PASS, convention caveat)

The branch is `O(nL)`: front end `O(nL)`; 10-mer counting `O(nL)`; steps 4-7
`O(L+4^10) = O(L)`; primitivity `O(L^{3/2}) <= O(nL)` because the gate gives
`n >= T >= 14000L`; output `O(L)`. `check_13` is `O(nL)`: the envelope caps
`|g| <= n+L+1` so the shared core is `O(|g|L) = O(nL)` for `n >= L`, then
one front-end run, one 10-mer pass and `O(L^{3/2})`. This matches Theorem V13
and the Section 4.1 accounting. The only caveat is the word-RAM hash-table
convention (expected `O(1)` dictionaries, as in the imported front-end and
decoder notes); a strict worst-case reading would need a worst-case
dictionary. This is repository-wide, not specific to this note.

## 3. Checked and found correct (PASS)

- **Lemma 3.1.** `D_S(e) <= D_S(s(e))` around the functional graph; one cycle
  by primitivity (the position orbit cannot leave a cycle); equal count `m`;
  `S` is the `m`-fold repetition of the cycle word; `m = 1`. Correct.
- **Lemma 3.3.** Both directions, using Lemma 3.1 for the converse. Correct.
- **Lemma T13(i), (ii).** `ln L <= (7/10) b`, `b >= ln L`, `b <= 2 ln L`
  (from `ln 2 > 69/100`, `ln L >= 2`), and `14140 <= 13860u + 8120 ln L`.
  Verified finite (audit) on the grid with a rigorous `ln L` bracket.
- **Lemma T13(iii)** as a statement (F4 is only the proof line).
- **The branch `out13` and `check_13`.** Definitions, caps, the recomputation
  of `Dhat` (the front end is a fixed function of the reads, independent of
  the exponent, so running it at `u+1` in the branch and at `u` in the
  verifier is consistent), the `F` threshold, and the certificate structure.
  Theorem V13's work bound.
- **Theorem R13-C's structure.** `G1 cap G2 cap G3` implies `F = supp(T_S)`,
  hence `s` is the successor map and the output is a rotation of `S`; the
  `G3` Bernstein bound (`Q = 0.40126...`, `E = 0.011227...`,
  `14140E = 158.75 >= 158`, `9940E = 111.60 >= 111`, `4^10 e^{-14} =
  0.872 <= 1`); the scale `T <= 28000 L(u+lnL) <= 2.8x10^12 N* <=
  3x10^12 N*`.
- **Theorem R13-S's core.** On `G2`, `supp(T_S) <= F <= supp(T_g)`, `T_S` is
  functional with successor `s_g`, Lemma 3.1 gives `m_S = m_g = 1`,
  `supp(T_S) = supp(T_g)`, `T_S = T_g`, and `S`, `g` are rotations of Euler
  circuits of the same cycle. The `G2` probability is repaired in F3.
- **Proposition 6.1.** For a de Bruijn sequence: `H_10` and primitivity;
  `R1mult` fails at `A^8` (three non-loop out-edges); `H_V` fails (R1);
  `H_ACAG^bal` fails (runs `<= 9 < 32768`); `NP1-home` fails (`p+18 <= 163`
  distinct 9-mers); `SUPERLIN` fails (letter counts 65536; `REFL` see F11);
  `A_dag` fails (`W(a) = (21/20)^9 - 1 > 1/20`). Independently re-checked on
  an FKM de Bruijn sequence (verified finite (audit)): length, uniform
  spectrum, runs, counts, `W`, `R1mult`, primitivity, fold defects for all
  divisors `p <= 145`, functional single transition cycle.
- **Theorem N13 and Proposition O13.** The counting equivalence at
  `L = 4^9` (verified structurally for `q=2, k=3, L=8` and `q=2, k=4,
  L=16` exhaustively) and the spectrum-only obstruction (F9 is the proof
  detail).
- **Home/remainder identity.** `H_T = (RES \ H_R1) cap Sing` and the
  remainder is the repeated-9-mer part; Boolean tautology checked, and
  `Sing iff no repeated 9-mer` checked exhaustively for binary
  `L = 10,11,12`.
- **`A^k` notation.** Literal everywhere (Section 0 of this audit, item 7).
- **Scope.** Exactly `eps = 1/20`; no other noise rate; no general lower
  bound is claimed (O13 is explicitly a method-type statement); no milestone
  completion is claimed.

## 4. Open or unchecked

- Full `(P-sound)` for `B > L` (truths with `h > L`): not claimed and not
  proved; the note says so.
- Nonemptiness of the remainder `RES \ H_R1 \ H_T`: no claim; unchanged.
- A precise definition of `REFL`, `C2odd`, `C3neq` in the audited sources
  (F11).
- The `h`-correctness of the superlinear pair decoders and the folding branch
  are imports at their own scopes, not re-audited here.
- No Lean statement is involved.

## 5. Finite verifier of this audit

`python3 docs/research/verify_506_x10_res_audit.py` (standard library and
`fractions` only; exact arithmetic; no randomness; no floating point in any
decision). Recorded output 2026-12-13:

```
[ok] [A] 69/100 < ln 2 < 7/10 (atanh series + geometric tail)
[ok] [A] 27/10 < e < 68/25 and e^2 < 10 (exponential series + tail)
[ok] [A] ln bracket for L=10 contains the direct atanh evaluation
[ok] [A] ln bracket for L=100 contains the direct atanh evaluation
[ok] [A] ln bracket for L=1024 contains the direct atanh evaluation
[ok] [B] Lemma T13(i) on the grid (302 values of L)
[ok] [B] Lemma T13(ii) T <= 28000 L(u+ln L) on the grid
[ok] [B] Lemma T13(iii) T >= 14000 L(u+1+ln L) on the grid
[ok] [B] the written middle term 14000(u+1)+9800 ln L is BELOW 14000(u+1+ln L) (proof slip)
[ok] [B] the b-based chain works: 9800 b >= 14000 ln L on the grid
[ok] [B] 28000 * 10^8 <= 3 * 10^12 and 3*10^12*10^-8 = 30000 >= 28000
[ok] [C] Q = 1-(19/20)^10 < 1/2 and Q > 2/5
[ok] [C] Lemma 5.1 is FALSE as stated: S=A^40, U=CA^9 gives FW > 1-(19/20)^10
[ok] [C] the counterexample FW is exactly L*(19/20)^9*(1/60)
[ok] [C] for a 9-mer-singleton S every non-window U has FW <= Q (brute force, binary de Bruijn order 4)
[ok] [C] sum_{d>=1} C(10,d)3^d(19/20)^(10-d)(1/60)^d = 1-(19/20)^10
[ok] [C] distance distribution of 10-mers is (1+1z)^10 for q=2
[ok] [C] distance distribution of 10-mers is (1+2z)^10 for q=3
[ok] [D] false-pair exponent E satisfies 14140E >= 158 and 9940E >= 111
[ok] [D] 14140E and 9940E with the exact values
[ok] [D] g(m) >= 47/10000 for 1 <= m <= 2000 (the exponent 0.0047)
[ok] [D] g is nondecreasing on 1..2000
[ok] [D] verifier [B]'s g >= 1/213 is strictly weaker than g >= 0.0047
[ok] [D] u=3: 3*2^-(u+1) > 2^-u (the displayed total is wrong)
[ok] [D] u=3: 2^-(u+1) + 2*2^-(u+2) = 2^-u (repair with G2 at 2^-(u+2))
[ok] [D] u=4: 3*2^-(u+1) > 2^-u (the displayed total is wrong)
[ok] [D] u=4: 2^-(u+1) + 2*2^-(u+2) = 2^-u (repair with G2 at 2^-(u+2))
[ok] [D] u=7: 3*2^-(u+1) > 2^-u (the displayed total is wrong)
[ok] [D] u=7: 2^-(u+1) + 2*2^-(u+2) = 2^-u (repair with G2 at 2^-(u+2))
[ok] [D] 4^10 * e^-14 <= 1 (from e > 27/10)
[ok] [D] 158(u+1)+111 lnL >= (7/10)(u+2)+14+lnL at u=3, lnL=2 and monotone
[ok] [D] repair: g(mu) >= 77/10000 for mu >= p (no upper bound on mu)
[ok] [D] for S = A^99 C and U = A^9 C the true mean is > m p + (1-p) = 1, so the note's mu bound (via Lemma 5.1) is invalid outside H_T
[ok] [D] with repeated windows N_1 can exceed C(10,1)*3 (S=A^40, U=CA^9: N_1 = 40 > 30)
[ok] [E] FKM de Bruijn sequence has length 4^9
[ok] [E] every 9-mer exactly once (support 4^9, all counts 1)
[ok] [E] runs <= 9 and more than four runs
[ok] [E] letter counts 4^8 = 65536 each, none in {1,2,3}
[ok] [E] W(a) = (21/20)^9 - 1 > 1/20 for every 9-mer a
[ok] [E] R1mult (and R1) fail: vertex A^8 has three non-loop out-edges
[ok] [E] S is primitive
[ok] [E] no divisor p <= 145 has fold defect 1 (evidence; the proof is the distinct-9-mer argument)
[ok] [E] transition map functional, single cycle of length L
[ok] [E] runs <= 9 < ceil(4^9/8) = 32768, so not H_ACAG^bal
[ok] [F] second de Bruijn sequence has the same uniform spectrum
[ok] [F] the two de Bruijn sequences are in distinct rotation classes
[ok] [G] run-swap instance (x,z,y,w)=(12,11,10,9): equal 9-mer spectra
[ok] [G] same 10-mer (transition) multisets
[ok] [G] distinct rotation classes and both primitive
[ok] [G] at x = z = 12 the run-swap words ARE rotations, so Proposition 6.3 needs x != z
[ok] [G] at x = z the spectra and transitions still agree
[ok] [G] grid with x,z >= 10, y,w >= 1: equal spectra and transitions
[ok] [G] grid: both words primitive
[ok] [H] binary L=10: D=1 on support iff all L windows distinct
[ok] [H] binary L=11: D=1 on support iff all L windows distinct
[ok] [H] binary L=12: D=1 on support iff all L windows distinct
[ok] [H] H_T and its complement partition RES\H_R1 (Boolean identity)
[ok] [H] q=2, k=3, L=8: k-mer-singleton iff de Bruijn (256/256 words)
[ok] [H] q=2, k=4, L=16: k-mer-singleton iff de Bruijn (65536/65536 words)
[ok] [I] binary de Bruijn order 4: the 10-mer cycle reconstructs [S]
[ok] [I] multiplicity lemma instance: 10-mer row sums are 1 and m = 1
[ok] [I] non-primitive (cycle)^2 has constant multiplicity 2 and is rejected by primitivity
OK: all x10-res audit checks passed (62 checks)
```

## Ledger

- **Question.** Independent audit of [x10-res-506.md](x10-res-506.md) at
  `c18e76d0` (#506 milestone 2, exactly `eps = 1/20`): are R13-C, R13-S,
  N13, O13, the `O(nL)` claims, the home/remainder identity, the imports,
  the word notation and the status lines correct, and is anything overstated?
- **Result.** **PASS with repairs.** The main results stand:
  `H_T` (9-mer-singleton words of `RES \ H_R1`) is `(P-complete)`-closed at
  `c = 3x10^12` and slice-`(P-sound)` at `C0 = 3x10^12`; `H_T` contains all
  de Bruijn sequences of order 9 and equals that family at `L = 4^9`; the
  spectrum-only obstruction is correct as a method-type statement. Repairs
  needed: Lemma 5.1 is false for general `S` (F1); R13-C's union total is
  `(5/4)2^-u`, not `2^-u` (F2); R13-S's `G2` mean bound is invalid outside
  `H_T` (F3, full repair given); the T13(iii) intermediate is a typo (F4);
  Proposition 6.3 and Remark 3.2 need `x != z` (F5); plus verifier and
  wording repairs (F6-F15).
- **Epistemic class.** Independent audit: proofs re-derived (analytical),
  exact finite computations (evidence only), imports at their audited
  scopes. No kernel-checked claim, no Lean.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`;
  single-strand oriented uniform-start common-length reads; Definition P/V;
  the audited imports of Section 1 at their scopes; word-RAM with the
  repository's hash-table convention.
- **Evidence.** This audit's proofs in Section 2; the exact verifier of
  Section 5 (62 checks, standard library and `fractions` only); the audited
  note's verifier reproduced exactly (36 checks); the de Bruijn order-9
  instance built independently by FKM.
- **Failed approaches.** Taking Lemma 5.1 as a general statement (refuted at
  `S = A^40`, `U = C A^9`); reusing the `H_T` mean bound in R13-S (refuted at
  `S = A^99 C`, `U = A^9 C`); deriving `2^-u` from the displayed three equal
  terms; trusting the `0.099` and `0.046` constants; checking Proposition 6.3
  only at the shipped instance (the general statement is false at `x = z`).
- **Recommended next packet.** (i) The author repairs F1-F5 and F9 in
  [x10-res-506.md](x10-res-506.md) (the main theorems need no restatement).
  (ii) Then the open remainder `RES \ H_R1 \ H_T` (repeated 9-mer words) on
  the run-swap equivalence class, where `T` alone is provably insufficient.
  (iii) Full `(P-sound)` for `B > L` remains open and is a different
  question, as the note records.
- **Branch and commit.** Branch `research/506-s50-resaudit-20261213`, based
  on `origin/research/506-s50-x10res-20261213` at `c18e76d0` (which is based
  on `origin/optimal-noisy` at `4f24b359`); this note and
  `verify_506_x10_res_audit.py` are added by the packet. The tip commit is
  reported with the branch on push.
