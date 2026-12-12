# Independent audit of the `B = L` global-guard note: the position-dependent barrier, the negative findings and the finite-rival guard stand, with scope repairs to the table claim, the operation counts and the bracketing step (#506)

Status: **independent audit, session 49, 2026-12-11, branch
`research/506-s49-glaudit-20261211`, based on `origin/optimal-noisy` at
`13c51f1f` (newest tip fetched first; tip later advanced to `b4810fe7`,
merge safety rechecked there).** Audited: the note
`full-read-global-guard-506.md` and its companion
`verify_506_full_read_global_guard.py` on
`research/506-s49-blglob-20261211` at commit `84a0e155` (I did not edit
that branch). This audit writes its own note and its own verifier,
[`verify_506_full_read_global_guard_audit.py`](verify_506_full_read_global_guard_audit.py)
(58 exact checks, no Monte Carlo, independently coded). No Lean, no
manuscript change, no merge into `main`, no GitHub post. Exactly
`epsilon = 1/20`; no other noise rate. Verdict overall: **PASS with
repairs**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Context read on `origin/optimal-noisy` at the audited statements (links
point at the copies on this branch):
[full-read-bl-gap-506.md](full-read-bl-gap-506.md) with
[full-read-bl-gap-audit-506.md](full-read-bl-gap-audit-506.md) (Theorem A
repaired reduction, Theorem B with the four-case wrapping repair,
Theorem C, diagonal remark);
[full-read-pairwise-guard-506.md](full-read-pairwise-guard-506.md) with
[full-read-pairwise-guard-audit-506.md](full-read-pairwise-guard-audit-506.md)
(Theorem 1 pairwise transfer at `B = h`, `(GUARD_BL)`, `(BL-GAP)`);
[full-read-coupled-guard-506.md](full-read-coupled-guard-506.md) with
[full-read-coupled-guard-audit-506.md](full-read-coupled-guard-audit-506.md)
(exact `d_g` gaps, `T` not `WinSep`, `WinSep`-conditional slice with the
`B > L` scope repair);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) with
[full-read-blocks-abstain-audit-506.md](full-read-blocks-abstain-audit-506.md)
(the `S_a` family, spectrum/pair populations, Theorem A PASS with
repairs, Claim 5 FAIL);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(Lemmas 4.1-4.2, Theorem 2 polynomial bounds);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P/V,
`X5` items 1-4, `X10'` template, Theorem 3.1'');
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with its audit
(Lemma 1.1, `X5(3)`); [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
§7 (adjacent pair, `57 L v5/(g^2 h'^2)`); and
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with its
audit (Proposition 4.1 `p_S != p_T`, invertibility of `K`). The audited
note is not on this branch; it is cited by name and commit.

Labels: **proved here** (argument in this audit), **imported (audited)**
(proved in an audited note named), **verified finite** (exact bounded
computation, evidence only), **open**.

## 0. Summary of verdicts

| Item | Verdict |
|---|---|
| 1. Theorem P (position-dependent barrier, per-summand citation, diagonal) | **PASS with repairs** |
| 2. Negative findings (anchor, aligned-C coordinate, two-pass list-miss) | **PASS** |
| 3. Insertion-likelihood ratios (exact gaps, `O(nL^2)` sharing cost, close pairs) | **PASS with repairs** |
| 4. Lemma N and the corrected `(GUARD_BL)` reading | **PASS** |
| 5. Theorem S (finite-rival guard, affinity/`C0` chain, scope vs `X10'`) | **PASS with repairs** |
| 6. Honesty (no lower bound, no milestone claim, remaining routes) | **PASS** |
| 7. Companion verifier (runs, 53 checks, exactness) and merge safety | **PASS with repairs** (verifier labelling); merge safety **PASS** |

No audited claim is mathematically false. The repairs are: the
"every fixed-alignment table" prose around Theorem P must be restricted
to row-mean tables (item 1); the exact operation counts in §5.3 are per
inserted letter (item 3); Theorem S needs `u >= 3` and `|R_j| = O(L)`
stated, and its log-bracketing step needs an explicit lemma (item 5);
and three labelling items in the audited verifier (item 7).

## 1. Theorem P: position-dependent local means

**Verdict: PASS with repairs.** The theorem for the class `F_b^{pos}`
as defined in the audited note's §2.1 is correct, and the per-summand
step correctly imports the bl-gap audit's four-case repair. The repair
needed is to the prose applying it to "every fixed-alignment table".

### 1.1 The per-summand argument, re-derived

Fix `b >= 8`, `L > 2b + 2`, `a = 2L - 2 - b`,
`S = A^a C A^b C` (length `2L`), `T = A^{L-1}C` (length `L`), both in
`C_506(L)` (imported length-guard Lemma 4.1, audit PASS; `T` not
`WinSep`, imported coupled-guard §3, audit PASS, so the candidate is in
route (a)'s non-`WinSep` scope). A statistic in `F_b^{pos}` is
`phi(y) = (1/L) sum_j F_j((y_{(j+o) mod L})_{o in O})` with fixed shape
`O` of span `<= b` and arbitrary `F_j`. For fixed `j` and clean start
`r`, the summand sees `S` (resp. `T`) at offsets
`c_o = (j + o) mod L` from `r`. For two lifted offsets, both wrapped or
both unwrapped, the difference `c_{o_1} - c_{o_2}` equals the original
difference `o_1 - o_2` (absolute value `d`, `1 <= d <= b`); mixed wrap
gives `L - d`. Since `L > 2b + 2`: `d <= b` is neither `b+1` nor
`a+1 = 2L-1-b` (the latter exceeds `L`), and `L - d >= L - b > b + 1`
while `L - d <= L - 1 < a + 1`, so `L - d` is neither `b+1` nor
`a+1` mod `2L` in either sign (note `-(a+1) ≡ b+1 (mod 2L)`, also
excluded). This is exactly the bl-gap audit §2.3 repair, and the audited
note cites it as such ("exactly the repair of the bl-gap audit §2.3,
imported here"). The four cases of length-guard Lemma 4.2 then go
through verbatim with difference-avoidance in place of `span <= b`:

- a specified `G`/`T`: count `0` in both (both words use only `A,C`);
- at least two specified `C`'s: would need a `C`-`C` difference equal to
  a specified difference, excluded; count `0` in both (in `T` also
  impossible, one `C`, distinct offsets);
- exactly one specified `C`: the start is forced by each `C` (`c = 2`
  starts in `S`, distinct since their difference is a `C` spacing, not
  `0`; `c = 1` in `T`); every other specified offset lands on a non-`C`,
  i.e. an `A` in both words by the same avoidance; normalized count
  `c/h = 1/L` in both;
- no specified `C`: bad-start sets of distinct offsets are disjoint
  (a common bad start would exhibit a `C`-`C` spacing equal to a
  specified difference); good count `h - c r`, normalized `1 - r/L`.

Hence the clean lifted-shape laws agree for every `j`, the
coordinatewise channel preserves equality, `E_S[F_j] = E_T[F_j]` for
every `j`, and `gamma = 0` exactly. No computability or `u`-uniformity
is used, so the weak per-`u` `(BL-GAP)` fails a fortiori for the whole
class `F_b^{pos}`, every `c_* > 0`. Finite support: my verifier [P]
rechecks pair-law equality at lags `d` and `L-d` (all letters) at
`(30,8)` and `(19,8)`, difference avoidance for all size-`<=4` shapes
at every `j`, and lifted pattern-law equality (size `<=2`, all patterns
and `j`; size-3 sample, all `j`), plus the sharpness spot
`(C,C)` at lag `b+1` is `1/(2L)` in `S` and `0` in `T`. The jump from
the shared-`F` class of bl-gap Theorem B to position-dependent `F_j`
is genuine and correctly proved.

### 1.2 Diagonal extension

For `s(L)` with `8 <= s(L) < (L-2)/2`, applying Theorem P with
`b = s(L)` (the condition `L > 2b+2` is the same inequality) gives
`gamma = 0` at every large `L` for span-`<=s(L)` means. Hence a
`(BL-GAP)` statistic needs span `>= (L-2)/2` at arbitrarily large `L`:
necessary, not sufficient, as the note's §11 also allows. Completeness
remark (as in the bl-gap audit §2.4): the hypothesis `8 <= s(L)` can be
dropped — for `s(L) < 8` use `b = 8` once `L > 18`. No change to the
conclusion.

### 1.3 Repair: "every fixed-alignment table" overreaches the class

The audited note's §0, §2.1 and §9.1 describe Theorem P as covering
"every fixed-alignment `LxL` mismatch table". As defined in its §1
(C1), a table scalar is *a fixed function of the table*. Theorem P
covers only those table statistics that are *means over rows*,
`phi = (1/L) sum_j F_j(y_j-ish)`. An arbitrary fixed function of the
table — e.g. the AND of row indicators `1{Y = A^L}`, or the maximum row
value — is a joint statistic of the whole read, not a member of
`F_b^{pos}`, and is not refuted by Theorem P (its row marginals agree,
but the joint law need not). The note's own §11 limitations already
scope Theorem P correctly ("defeats `F_b^{pos}` ... not all admissible
statistics"); the repair is to align §0/§2.1/§9.1 with §11: read
"every fixed-alignment table" as "every fixed-alignment table statistic
that is a mean of span-`<=b` row functions". With that repair, route
(a) via (C1) in full generality (arbitrary functions of the table) is
not closed by Theorem P alone; it remains an unexhibited construction,
which is the honest status the note's §9 claims for route (a) overall.
No other statement in items 2-7 depends on the wider reading.

## 2. Negative findings on the suggested statistics

**Verdict: PASS.**

*Anchor consistency (Proposition A).* The statistic (least-Hamming
votes `v1, v2` of the two half-reads against `T`, indicator
`1{(v2-v1) mod L = m}`, span `2m-1 >= (L-2)/2`) has, by exact summation
over all `4^6` resp. `4^7` reads with the `eps = 1/20` kernel
(independently recomputed here with integer weights `57^{matches}`,
verifier [A]/[N]):

| pair | exact gap |
|---|---|
| `(T,S_1)`, `L=6` | `-24367/607500` |
| doubled `(6,1)` | `-54929/810000` |
| doubled `(7,2)` | `-24367/405000` |
| near-periodic `(ACACAT, ACACCACA)`, `L=6` | `-10616598643/17496000000` |

All negative, so `(BL-GAP)`'s sign fails for this statistic on each
pair (one counterexample pair at one `L` breaks the universal
quantifier). The near-periodic pair's class membership is verified
here independently: both words are primitive with all `(L-1)`-mers
distinct, hence outdegree `1` at every de Bruijn vertex and a single
covering cycle, i.e. singleton fibre ([N]; the audited verifier's
Euler-circuit counts `6` and `8` say the same). The mechanism paragraph
(all-`A` windows, fractions `1/(L+1)` and `(L-b-1)/(2L)`) is correct as
explanation; the seeded Monte Carlo at `(30,8)` in the audited block
[H] is labelled corroboration only and load-bearing for nothing.

*Refined aligned-C coordinate (Proposition R).* Exact gaps `+59/1350`
on `(T,S_1)` at `L=6`, exactly `0` on doubled `(6,1)`, exactly
`-706643/12150000` on doubled `(7,2)` — all recomputed here ([A]). One
zero-gap pair breaks uniformity for every `c_*`: `N*(12,6,2^-u)` is
finite for each fixed `u` (finite class `{|W| <= 12}`, pairwise laws
distinct across rotation classes by `p_S != p_T` cross-length
(nstar8 Proposition 4.1, audited) and distinct spectra same-length, so
some estimator, e.g. ML, attains any fixed error; the note's citation
of the length-guard remark is adequate), so `gamma^2 N*/u = 0 < c_*`.
The negative `(7,2)` gap breaks the sign independently. The note does
not claim a scale on close pairs ("open, no TV upper bound available,
and not needed") — correct scoping. The total-mismatch import
(`d_T/L`: negative on `S_1` for `L >= 24`, bound
`(392/225)(59/60)^{L-2}` on the doubled family, coupled-guard
Theorems 2-3) is at its audited scope including the McDiarmid
deconditioning repair; I rechecked the closed forms' algebra
(`e_0 - e_1`, `e_2 - e_1`, cancellation of the `O(1)` terms).

*Two-pass test (§6).* The list-miss is exact: doubled truth has length
`2L`, every trained rival has length `L+1`, so `Rhat` is never the
truth. The further statement — the separator reading collapses to the
single-pass insertion shadow with half the test reads plus training
noise, with no proved normalized gap — is presented as analysis, not
as an impossibility theorem, and concludes only "no proved gap".
That is the correct epistemic label; no repair needed beyond noting
the collapse is explanatory rather than a formal reduction.

## 3. Single-insertion likelihood ratios

**Verdict: PASS with repairs** (operation-count labelling only; the
asymptotics and the finite gaps are correct).

*Exact event gaps.* For `N(g)` the single-insertion rotation classes
and the event `{max_R Q_R > Q_g}`, my independent recomputation
(integer likelihoods, cross-multiplied comparisons, weights over all
reads; verifier [I]) confirms:

| pair (`L=6`) | `beta_T` | `beta_S` |
|---|---|---|
| `(T,S_1)` | `75967733/288000000` | `34358167/96000000` |
| doubled `(6,1)` | `75967733/288000000` | `1866749917/2592000000` |
| near-periodic | `8357972731/69984000000` | `23130968561/23328000000` |

All gaps positive, as claimed; `|N(T)| = 16` at `L=6` also recomputed.
These are finite-instance separations at `L=6`; the note does not
claim a normalized `(BL-GAP)`-scale bound from them, and correctly
labels the close-pair (`S_a`-regime) normalized scale open.

*Sharing cost.* The diagonal-prefix decomposition is mathematically
correct: with `R_j` = insert `c` at `j`, window `x` misses exactly
`p* = (x+L) mod (L+1)`, the remaining positions split at `p = x` into
the two diagonals `d = -x` and `d = L+1-x`, and within each at `p = j`
into the `T`-part (rows `p`), the shifted part (rows `p-1`, diagonal
`d+1`), and the singleton at `p = j`. My independently coded
implementation agrees with naive evaluation on 400 seeded instances
(`L` in `{4,5,6,7,8,10,12}`; verifier [I]).

Repair (labelling): the audited counts `28830` naive / `1861` shared at
`L=30` are *per fixed inserted letter* — `(L+1)^2 L` and `L^2 + (L+1)^2`
respectively — whereas the full neighbourhood ranges over all
`(j,c)` pairs (`4(L+1)` linear insertions, `|N| <= 4(L+1)` rotation
classes). Instrumented counts over all `(c,j,x)` at `L=30` in my
verifier: shared `19500` operations vs naive `115320` letter
comparisons. Both readings are `Theta(L^2)` per read (shared, summed
over the four letters) vs `Theta(L^3)` (naive), so the conclusions
stand: proved `O(nL^2)` total with sharing, route (a)'s `O(nL)` budget
not met, and no `O(L)`-per-read all-neighbour method is exhibited
(the `(O3)`-type openness is stated, not proved as a lower bound).

## 4. Lemma N and the corrected `(GUARD_BL)` reading

**Verdict: PASS.**

The audited `(GUARD_BL)` statement (note §1) matches the pairwise
note's audited form verbatim: (G-complete) at
`n >= C_G L(u + ln L)`; (G-sound, fixed candidate) at
`n >= C0 N*(B,L,2^-u)`, `B >= h`. Lemma N shows the packet phrase
"soundness at `B = L`-scale reads" cannot be the intended reading:

- a test satisfying both clauses at the same `n` on a fixed pair is a
  pair test with both errors `<= 2^-u`, so the pairwise audit §1.1
  necessity chain (valid at general `n`, not only `n0 = N*`:
  `TV_n >= 1 - 2^{1-u}`, Bretagnolle-Huber, `D <= minKL/2`) gives
  `n . minKL >= (u-2) ln 2`;
- on the explicit pair `(A^{L-1}C, A^L C)` the imported X5(2) mechanism
  (bounded-defect §7, audited via composition3 `X5(2)`) bounds the one
  direction `KL(q_T||q_{S_1}) <= 57 L v5/(L^2 (L+1)^2)`,
  `57 v5 = 45472/15` (exact, both verifiers), hence `minKL` is at most
  that;
- at `u = 3`, soundness needs
  `n >= 15 ln2 . L(L+1)^2/45472 > 10 L(L+1)^2/45472` (using
  `ln2 > 2/3`; the atanh series, all terms positive — checked here,
  verifier [T], where the audited verifier states it in a comment),
  which exceeds `C_G L(3 + ln L)` for every fixed `C_G` and large `L`
  (the ratio grows like `L^2/(3+lnL)`; exact spots at `L = 1000, 10^6`
  with the rigorous `ln10 < 12/5` bracket from the positive
  exponential series, and additionally at `C_G = 10^6` in my verifier).

The lemma does not overreach: it excludes only the `B = L`-scale
soundness reading, explicitly leaves `(GUARD_BL)` itself open, and its
§11 limitation ("adds no new lower bound") is accurate. Its use of the
`u = 3` pair alone is legitimate: one pair at one `u` breaks a claim
quantified over all pairs and `u >= 3`.

## 5. Theorem S: the finite-rival one-sided guard

**Verdict: PASS with repairs.** The affinity/`C0` chain is correct and
the scope statements are exact; the repairs are to state `u >= 3` and
`|R_j| = O(L)` in the theorem and to supply the log-bracketing lemma
whose existence the proof asserts.

*Re-derivation.* With `A_j(y) = sum_x 57^{m_{R_j,x}(y)}` one has
`Q_{R_j}(y) = A_j(y)/(h_j 60^L)`, so
`S_j = sum_i log(Q_j/Q_0)(Y_i)` exactly as defined. All laws are
strictly positive (`K > 0`), so ratios and `rho = sum_y sqrt(Q_0 Q_j)`
are well defined, and `D = -log rho > 0` cross-length (`p_S != p_T` by
nstar8 Proposition 4.1 plus invertibility of `K`; equivalently strict
Cauchy-Schwarz for distinct laws).

- Completeness: bracket error `<= 1/8` in total gives
  `P[Shat_j >= log tau - 1/8] <= P[S_j >= log tau - 1/4]
  <= e^{1/4}/tau` by Markov, since `E_g[e^{S_j}] = 1` (each factor
  `E_g[Q_j/Q_0] = sum_y Q_j(y) = 1`; spot-checked exactly at `L=3` in
  both verifiers). Union over `M` rivals with `tau = 2M2^u` needs
  `e^{1/4} <= 2`, i.e. `e <= 16`; any correct `e < 3` bound suffices
  (see item 7 for the audited verifier's sloppy intermediate).
  Holds at every `n >= 1`, no scale needed. Correct.
- Soundness: acceptance forces `S_{j*} < log tau` (bracket margin in
  the right direction: `S <= Shat + 1/8`), hence with
  `X = prod Q_0/Q_{j*}`, `1{X > 1/tau} <= sqrt(tau X)` pointwise, and
  `P[accept] <= sqrt(tau) rho^n = sqrt(tau) e^{-nD}` by independence.
  Needing `<= 2^-u` is the condition
  `nD >= ((3u+1)/2) ln2 + (ln M)/2`. Imported (2.A)
  (`N*(h) D >= ((u-2) ln2)/2`, pairwise Theorem 1 attested at audited
  scope) plus monotonicity `N*(B) >= N*(h)` (`X5(1)`) reduces this to
  `C0 >= (3u+1+log2 M)/(u-2) =: f(u)`. The identity
  `f(u) - f(u+1) = (7 + log2 M)/((u-2)(u-1)) > 0` (verified exactly,
  verifier [F]) shows `f` decreasing on `u >= 3`, so
  `C0 = f(3) = 10 + log2 M` works uniformly. Correct.

*Instantiations.* Doubled pair: `M = 1`, `C0 = 10`, rival supplied per
`(L,b)` (the test construction knows `b`; this is a per-pair guard,
not a `b`-blind candidate-only guard — the note's "per `(L,b)`"
wording makes this clear, and the audit records it explicitly).
`S_a` family: jointly `M = 24`, `C0 = 10 + log2 24 < 15` (`24 < 32`),
and per candidate `g_a` the rival `S_a` is obtained by single-`C`
insertion (string identity verified here for all 24 `a`, verifier [F];
membership imported from blabst Lemma 3.1 at its audited scope, with
the run counts, margins and split uniqueness recomputed exactly in
verifier [G]). The note correctly distinguishes the 24 truths from the
32 boundary spectrum windows. Full insertion neighbourhood:
`M = O(L)` gives `C0 = O(log L)` with `O(nL^2)` work via §5.3 sharing;
correct as stated ("one logarithm from absolute").

*What it does not give* — stated exactly in the note (§8.2 end, §9.3)
and confirmed here: uniformity over all `S` (the list must contain
the truth); absolute `C0` for growing lists; `O(nL)` work; and no
composition into `X10'`/composition3 Theorem 3.1'' (Definition P
requires (P-sound) against every `S <= B` in `O(nL)` work). Theorem S
is a finite-rival pairwise guard, nothing more, and the note claims
nothing more.

*Repairs.* (i) State `u >= 3` in Theorem S (the `C0` chain divides by
`u - 2`; the context `(GUARD_BL)` has it, the theorem statement should
carry it). (ii) State the work bound under `|R_j| = O(L)`: the proof
assumes it ("with `|R_j| = O(L)` the exact part is `O(MnL^2)`"), but
the statement quantifies over arbitrary finite rival lengths. Without
the hypothesis the honest bound is `O(nL . sum_j |R_j| . polylog)`;
all three instantiations satisfy `|R_j| = O(L)` (`2L`, `L+1`, `L+1`),
so no instantiation is affected. (iii) Bracketing: "each log bracketed
to absolute precision `1/(16n)` ... `O(polylog(nL))` per `(j,i)`" is
asserted without a lemma. It is true and standard — write the integer
(`< 2^{6L}`) in binary, reduce `log A = E ln2 + log m`,
`m in [1,2)`, determine `m` from `O(log n)` leading bits and `ln2` from
the atanh series to the needed precision, at `polylog(nL)` word cost —
but the note should carry that lemma, since the exact-integer work
claim `O(MnL^2 polylog)` rests on it. With (i)-(iii) added, Theorem S
stands as proved.

## 6. Honesty

**Verdict: PASS.** The note claims no general `O(nL)` lower bound
(§9.1: "A failed construction is not an impossibility proof"), no
`(GUARD_BL)` refutation, and no milestone-2/`X10'` change (§9.3,
§11, status line); composition3 Theorem 3.1'' stays conditional. The
remaining-routes list (§9.3) is exact against the audited sources:
full `(GUARD_BL)` needs a truly global admissible statistic with the
normalized gap (none exhibited); `(O3)` open (imported,
middle-band-certified audit); cross-length `(US)`, `X5(5)` and the
score entropy term open (imported; the note uses none of them — `X5(5)`
is explicitly not used, and Theorem S's imports are only (2.A),
`X5(1)` monotonicity and the case memberships); close-pair insertion
scale open. The single prose overreach is the fixed-alignment-table
wording of item 1.3, echoed in the §9.1 table; §11 already contains
the correct scope, so after that repair the honesty statements are
fully accurate. Source facts, finite computations, conjectures and
proofs are kept distinct throughout (Monte Carlo labelled, open items
labelled, imports cited at audited scope).

## 7. Companion verifier and merge safety

**Verdict: PASS with repairs** (labelling); merge safety **PASS**.

*Runs.* `python3 docs/research/verify_506_full_read_global_guard.py`
(from the audited commit, run from a copy outside the audited branch)
prints `OK: 53 full-read-global-guard checks passed` in ~27 s, with the
two `[info] MONTECARLO` lines clearly excluded from the count. I read
every block against its label:

- `[P]` exact: letter frequencies, pair-law asserts at `d` and `L-d`
  (carried by in-loop asserts, one printed line), lifted-shape
  avoidance, three lifted pattern-law spots. Meaningful.
- `[A]/[R]/[N]` exact `Fraction` summation over all reads at `L=6,7`
  and on the near-periodic pair; kernel `19/20` / `1/60` correct;
  tie-breaks match the definitions. My integer-weight recomputation
  agrees on every value.
- `[I]` exact event betas and `|N(T)| = 16`; shared-vs-naive on 12
  seeded spots (finite evidence for the analytic decomposition).
  The operation-count check is definitional arithmetic, per inserted
  letter (item 3 repair).
- `[T]/[T2]` exact rational spots; `ln10 < 12/5` genuinely checked via
  the positive `e^{12/5}` partial sum. `ln2 > 2/3` is used in [T2]'s
  derivation but only stated in a comment there — a one-line atanh
  partial-sum check (as in my verifier [T]) closes it.
- `[F]` `C0` spots, normalization, `S_a` insertion at `a=221`,
  window counts: meaningful, except (a) the doubled-pair check
  `check(..., True)` is vacuous (the content is `M=1` by definition),
  and (b) the `e` check verifies only
  `14700/5040 + 1/40000 < 3`: the true partial sum to `7!` is
  `13700/5040`, and the tail after `8!` is `≈2.8e-5 > 1/40000`, so the
  intermediate "tail `< 1/40000`" reading is false — but the final
  bound `e < 14700/5040 + 1/40000 < 3` is true by the `1000/5040`
  slack, and Theorem S needs only `e <= 16`. My verifier [F] gives the
  correct bound (`13700/5040` + tail `<= (9/8)/8! < 3`).
- `[G]` run counts, margins, parse, split uniqueness: exact given the
  imported formula (2.4) (verified against blabst §2.2 here); one dead
  float computation (`pv`) unused beside the exact rounding. My
  brute-force recount agrees on all items and adds `(L-1)`-mer
  distinctness for all 24 truths.
- `[H]` MONTECARLO seeded, correct kernel, labelled, not counted.

The count `53` includes grouped asserts printed once and repeated
spots (e.g. seven `[F]` values of `u`); it is an accurate count of
printed `[ok]` lines. No check supports a false claim.

*Merge safety.* On the current `origin/optimal-noisy` tip `b4810fe7`
(the audited branch adds one commit `84a0e155` on `13c51f1f`, two new
files under `docs/research/`, disjoint from the files added since):

```
$ git merge-tree --write-tree origin/optimal-noisy origin/research/506-s49-blglob-20261211
d828ea62f4c766768b762f7be79cc29091f2ed88          # exit 0, no conflict
$ git log origin/optimal-noisy..origin/research/506-s49-blglob-20261211 | grep -c 'Merge pull request'
0
```

## 8. Corrected statements collected

1. **Theorem P scope.** Replace "covers every fixed-alignment table"
   (§0, §2.1, §9.1) by "covers every fixed-alignment table statistic
   that is a mean of span-`<=b` row functions". Arbitrary fixed
   functions of the table are joint statistics outside `F_b^{pos}`.
2. **Diagonal.** The hypothesis `8 <= s(L)` can be dropped (use
   `b = 8` for `s(L) < 8`, `L > 18`).
3. **§5.3 counts.** `28830`/`1861` at `L=30` are per fixed inserted
   letter; over all `(c,j,x)` the instrumented counts are `115320`
   naive vs `19500` shared. Asymptotics (`O(nL^3)` naive, `O(nL^2)`
   shared) unchanged.
4. **Theorem S hypotheses.** Add `u >= 3` explicitly, and
   `|R_j| = O(L)` for the `O(MnL^2 polylog)` work bound (or state the
   work as `O(nL sum_j |R_j| polylog)`).
5. **Bracketing lemma.** Add the leading-bits/atanh-series lemma
   justifying log bracketing to `1/(16n)` at `polylog` cost.
6. **Audited verifier.** Replace the `e` check by the correct partial
   sum `13700/5040` + tail bound `<= (9/8)/8!`; check `ln2 > 2/3` in
   code (atanh partial sum); drop or substantiate the vacuous
   doubled-pair `True` check.

## 9. Limitations

- The finite checks are evidence for the instances only; the
  all-parameter statements (Lemmas 4.1-4.2, pairwise (2.A),
  `X5(1)-(4)`, K invertibility, the `S_a` membership) are imported at
  their audited scopes and were not re-proved here.
- I audited the note at `84a0e155` only; later commits on that branch
  are outside this audit. The audited verifier was run from a copy;
  the branch itself was not edited.
- No Lean, no manuscript, no other noise rate, and no claim about
  milestone 2 completion or a general lower bound.

## 10. Finite verifier of this audit

`python3 docs/research/verify_506_full_read_global_guard_audit.py`
(standard library only, ~5 s, 58 exact checks, no Monte Carlo).
Recorded output 2026-12-11 (all lines):

```
[ok] P: all pair laws agree at d and L-d (d<=b) at (L,b)=(30,8) (exact)
[ok] P: (C,C) lag b+1 is 1/(2L) in S and 0 in T at L=30 (exact)
[ok] P: lifted shapes (size<=4) avoid C-C spacings at every j, L=30 (exact)
[ok] P: lifted pattern laws agree, size<=2 all patterns/j, L=30 (exact)
[ok] P: lifted pattern laws agree, size-3 sample all j, L=30 (exact)
[ok] P: all pair laws agree at d and L-d (d<=b) at (L,b)=(19,8) (exact)
[ok] P: (C,C) lag b+1 is 1/(2L) in S and 0 in T at L=19 (exact)
[ok] P: lifted shapes (size<=4) avoid C-C spacings at every j, L=19 (exact)
[ok] P: lifted pattern laws agree, size<=2 all patterns/j, L=19 (exact)
[ok] P: lifted pattern laws agree, size-3 sample all j, L=19 (exact)
[ok] A: anchor gap on (T,S_1) L=6 is -24367/607500 (exact)
[ok] A: anchor gap on doubled (6,1) is -54929/810000 (exact)
[ok] A: aligned-C gap on (T,S_1) L=6 is +59/1350 (exact)
[ok] A: aligned-C gap on doubled (6,1) is exactly 0 (exact)
[ok] A: anchor gap on doubled (7,2) is -24367/405000 (exact)
[ok] A: aligned-C gap on doubled (7,2) is -706643/12150000 (exact)
[ok] N: T near-periodic primitive, distinct 5-mers (fibre singleton) (exact)
[ok] N: S phase-slip primitive, distinct 5-mers (fibre singleton) (exact)
[ok] N: letter-C frequency T=1/3 vs S=1/2 (exact)
[ok] N: anchor gap on NP pair is -10616598643/17496000000 (exact)
[ok] I: |N(T6)| = 16 rotation classes (exact)
[ok] I: insertion betas (T,S_1) exact values (exact)
[ok] I: insertion event gap on (T,S_1) positive (exact)
[ok] I: insertion beta on doubled (6,1) exact, gap positive (exact)
[ok] I: insertion betas on NP pair exact (exact)
[ok] I: insertion event gap on NP pair positive (exact)
[ok] I: diagonal-prefix sharing equals naive (400 seeded exact trials)
[ok] I: instrumented shared ops < naive/3 at L=30, all (c,j,x) (exact count)
[info] sharing ops at L=30: shared=19500 naive(all c)=115320; per-c prefix+pair count=1861
[ok] T: ln2 > 2/3 via atanh partial sum (exact)
[ok] T: ln2 < 7/10 via atanh tail bound (exact)
[ok] T: e^{12/5} partial sum k<=5 exceeds 10, so ln10 < 12/5 (exact)
[ok] T: 57*v5 = 45472/15 (exact)
[ok] T: B=L scale L(3+lnL) below KL-necessary reads at L=1000 (exact)
[ok] T: B=L scale L(3+lnL) below KL-necessary reads at L=1000000 (exact)
[ok] T: X5(2) budget ratio < 1 at L=1000 and L=10^6 (exact)
[ok] T: necessary reads beat C_G=10^6 scale at L=10^6 (exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=3 (exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=4 (exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=5 (exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=6 (exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=10 (exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=100 (exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=1000 (exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=1000000000 (exact)
[ok] F: f(u)-f(u+1) = (7+log2M)/((u-2)(u-1)) > 0 identity (exact)
[ok] F: f(3) = 10 + log2 M; M=24 gives 24<32 so C0<15; M=1 gives C0=10 (exact)
[ok] F: e partial sum k<=7 is 13700/5040 (exact)
[ok] F: e < 13700/5040 + tail < 3 < 16, so e^{1/4} <= 2 (exact)
[ok] F: sum_y Q_R(y) = 1 at L=3 (exact)
[ok] F: E_T[Q_R/Q_T] = 1 at L=3 (exact)
[ok] F: Q_T != Q_{S1-like} somewhere at L=3, D>0 mechanism spot (exact)
[ok] F: single-C insertion into g_a is S_a for all 24 a (exact)
[ok] F: S_{30,8} window C-counts {0:21,1:18,2:21}, both primitive (exact)
[ok] G: brute-force c_{A^9}=407, c_{C^9}=967, c_{G^9}=195 for all 24 a (exact)
[ok] G: spectrum margins all > 1/10, min = 333/3202 (exact)
[ok] G: parse (423,974,203) sums to L=1600 (exact)
[ok] G: split search matches uniquely at s=a for all 24 a (exact)
[ok] G: all 1601 distinct 1599-mers for every S_a (fibre mechanism) (exact)
OK: 58 independent global-guard-audit checks passed
```

## Ledger

- **Question.** Independent audit of the `B = L` global-guard note
  (#506 milestone 2, `X10'`, `(GUARD_BL)`): Theorem P's
  position-dependent barrier and per-summand citation, the negative
  findings on anchor/aligned-C/two-pass statistics, the
  insertion-likelihood-ratio gaps and sharing cost, Lemma N and the
  `(GUARD_BL)` reading, Theorem S's affinity/`C0` chain and scope,
  the honesty statements, the companion verifier, and merge safety.
- **Result.** Overall PASS with repairs. Theorem P is correct for
  `F_b^{pos}` (with the bl-gap audit's four-case repair correctly
  imported) and the diagonal extension holds; its prose must restrict
  "every fixed-alignment table" to row-mean tables. Anchor gaps are
  exactly negative on all four pairs; aligned-C is exactly `0` on
  doubled `(6,1)` and negative on `(7,2)`; two-pass list-miss is
  exact and scoped as "no proved gap". Insertion-LR event gaps are
  exactly positive on the hard families; sharing gives proved
  `O(nL^2)` (audited counts are per inserted letter; instrumented
  all-letter counts `19500` vs `115320` at `L=30`); close-pair scale
  open. Lemma N is correct and does not overreach. Theorem S's
  chain gives absolute `C0 = 10 + log2 M` (`10` doubled per pair,
  `<15` on the 24-list `S_a`), finite rivals only, no `X10'`
  composition; state `u >= 3`, `|R_j| = O(L)`, and add the bracketing
  lemma. No `O(nL)` lower bound, no milestone claim. Audited verifier
  runs (53 checks) with minor labelling repairs; merge into current
  tip clean, merge-pull count `0`.
- **Epistemic class.** Independent audit by reading and re-derivation
  plus exact finite computation (58 checks in
  `verify_506_full_read_global_guard_audit.py`, all `Fraction`/integer,
  no Monte Carlo). No Lean, no new lower bound, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; Definition
  P/V with the `N*` comparator knowing `B` not `h`; the context notes
  at their audited statements; standard Markov/Hoeffding/
  Bretagnolle-Huber inequalities as stated.
- **Evidence.** This note's §§1-7; the audited note and verifier at
  `84a0e155` (verifier rerun: 53 `[ok]` lines); my verifier's 58 exact
  checks; the merge-tree run on `b4810fe7`.
- **Failed approaches.** None in the audited note's mathematics. In
  this audit: treating "fixed function of the table" as a row mean
  (the AND counterexample shows the classes differ); taking the
  audited `e` intermediate at face value (partial sum and tail are
  both misstated, conclusion true by slack); taking per-letter
  operation counts as all-neighbour counts.
- **Recommended next packet.** Apply the §8 repairs to the global-guard
  note (scope prose, Theorem S hypotheses, bracketing lemma). Then
  either (i) construct a truly global admissible `phi_g` for route
  (a) (span `>= (L-2)/2` somewhere is necessary; insertion-LR at
  `O(nL)` would do it) or an arbitrary-function table statistic with
  a proved gap; or (ii) resolve `(O3)` for branch-produced
  length-`L` candidates; or (iii) attack `(GUARD_BL)` with a
  joint-read or vector-valued `O(nL)` statistic with its exact
  separation analogue.
- **Branch and commit.** `research/506-s49-glaudit-20261211`, based on
  `origin/optimal-noisy` at `13c51f1f`; this note and
  `verify_506_full_read_global_guard_audit.py` are committed on it
  (see the branch history). The audited branch
  `research/506-s49-blglob-20261211` at `84a0e155` was not edited.
