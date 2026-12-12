# Independent audit of the unequal-length R2 low-distance note (#506 milestone 2, `L >= 400`)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-lowdaudit-20261212`, based on `origin/optimal-noisy` at
`7a83fa47` (the newest tip was pulled). The auditor wrote neither the audited
note nor its verifier. The audited objects are
`docs/research/r2-low-distance-unequal-506.md` and
`docs/research/verify_506_r2_low_distance_unequal.py`, fetched from
`origin/research/506-s49-lowdun-20261212` at
`fdca3222876dbf069d5ec0ac17414206b7d946aa` (two signed commits on top of
`d930849`, an ancestor of the current `optimal-noisy` tip: `eaae049c`
verifier, `fdca3222` note). The audited branch was not edited. Exactly
`epsilon = 1/20` throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion; full `X8'` and milestone 2
remain open.

Context read on `origin/optimal-noisy` at `7a83fa47`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), [r2-low-distance-closure-506.md](r2-low-distance-closure-506.md) with
[r2-low-distance-closure-audit-506.md](r2-low-distance-closure-audit-506.md),
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) with
[r2-low-distance-next-audit-506.md](r2-low-distance-next-audit-506.md),
[r2-low-distance-final-506.md](r2-low-distance-final-506.md) with
[r2-low-distance-final-audit-506.md](r2-low-distance-final-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
and [r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md).

Companion finite verifier:
[`verify_506_r2_low_distance_unequal_audit.py`](verify_506_r2_low_distance_unequal_audit.py)
(standard library only; exact `int`/`Fraction` arithmetic in every check; no
Monte Carlo; it imports neither the audited verifier nor any shipped verifier
and re-derives the counterexample, the fibre property, the window identity,
the variance/chi-square chain and the `F_L` constants from the definitions).
It prints
`r2-low-distance-unequal audit checks passed (242 exact checks)` in under
two seconds on this host.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Counterexample to general `(LOW-D)`: `F_L` and the run-insert `T_L` in `C_506 cap R2`, `gcd = 1`, `C <= 143498438/(L(2L+1)^2)`, hence `C h_T^2 -> 0` | **PASS**: membership, primitivity, singleton fibre, `R2` and the bound all re-derived; the exact variance at `L=400` is `99.2888`, far below the proved bound `3119.53125` |
| 2 | Improved `F_L` mismatch bound `C >= 49/(43200 L h^2)` at `g = 1`, and necessity of the remaining `L` | **PASS on the final bound, with a proof repair**: Theorem 4.4 re-derives; the displayed proof of Lemma 4.3 has an arithmetic error (`3/10` where the exact factor is `3/5`), but the lemma's constant `1/8` is true by the unrestricted optimisation, checked exactly here. The necessity of `L` follows from the two theorems on the same pair |
| 3 | Consequences: enumeration ML via `(LOW-D)` vacuous, ML itself open; `(C1)` route unaffected; `X8'` open; tag-5 tier-B retune recorded only | **PASS**: each status matches the accepted notes; the retune table is quoted, not changed |
| 4 | Nothing open called proved; impossibility only about the `(LOW-D)` property | **PASS**: the ML statement, `R2_open'`, full `X8'` and milestone 2 are all left open; the note explicitly disclaims lower bounds against `O(nL)` algorithms |
| 5 | Verifier runs and is exact; merge safety | **PASS**: `172 exact checks` in ~0.1 s, all `int`/`Fraction`, no float, no Monte Carlo; `git merge-tree` into `7a83fa47` is clean and `git log --merges origin/optimal-noisy..fdca322` is empty |

Headline: **no false theorem or counterexample statement was found in the
audited note.** The counterexample to uniform `(LOW-D)`, the `1/(Lh^2)`
order for `F_L` mismatch rivals, and the consequence statements survive
independent re-derivation and exact computation. The only defect is an
arithmetic step in the proof of Lemma 4.3, whose statement is nevertheless
true (repaired below); the theorem that uses it is true. The open items
(`(LOW-ML'-STAT)` itself, `(LOW-ML'-ALG)`, full `X8'`, milestone 2) stay
open.

## 1. Method

I re-derived every analytic claim of the audited note from the definitions
and the cited audited statements, without using the audited text's
arithmetic as an input. I wrote the independent exact verifier listed above
for the finite computations and endpoint inequalities, including a
brute-force enumeration of the full `L`-spectrum fibre (all words of length
`h`, not only de Bruijn degree counts) at `L = 3, 4`, an exact read-law
enumeration at `L = 3, 4, 5`, and an exact factorised-moment computation of
`Var(Rbar_{F_L})` at `L = 400` over overlapping term pairs only. I also ran
the audited verifier separately: it prints
`r2-low-distance-unequal checks passed (172 exact checks)` in about 0.1 s.
No verdict rests on agreement between agents: each is either a
re-derivation recorded here or an exact computation in the audit verifier.

## 2. Item 1: the counterexample and the separation bound

**The pair.** `S = F_L = A^{L-1}CGT A^{L-3}C` (length `2L`) and
`T = T_L = A^L CGT A^{L-3}C` (length `2L+1`). I confirm the letter counts
`(2L-4,2,1,1)` and `(2L-3,2,1,1)` for `(A,C,G,T)`, the unique `G`, and
`gcd(h_S,h_T) = gcd(2L,2L+1) = 1`.

**Primitivity and the singleton fibre.** A word with a unique `G` is
primitive: a nontrivial period writes it as `U^k`, `k >= 2`, and the
`G`-count would be a multiple of `k`. The fibre argument is the de Bruijn
one: vertices are distinct `(L-1)`-mers, edges are `L`-windows with their
multiplicities, and words with a given spectrum are exactly the Euler
circuits. For `S` all degrees are `1/1`, so the graph is the single cycle
traced by `S`. For `T` the vertex `A^{L-1}` has degrees `2/2` (the loop
`A^L` plus `A^{L-1}C` / `CA^{L-1}`), every other vertex `1/1`, and after
deleting the single loop all degrees are `1`, so the reduced graph is one
cycle and the loop has a unique insertion point up to rotation; the Euler
circuit, hence the circular word, is unique. I checked this independently
in two ways: by brute force over **all** words of length `h` at `L = 3, 4`
(the full fibre is exactly one rotation class, for both `S` and `T`), and by
recomputing all de Bruijn in/out-degrees, the loop count and the degrees
after loop deletion at `L = 400`. No issue found.

**`R2` membership.** I re-derive
`(2L+1)^2 3136^L < L^2 3307^L` at `L = 400` with exact big integers
(`True`), and the induction factor
`(3307/3136)(801/803)^2 = 2121774507/2022121024 > 1`, with
`(2L+1)/(2L+3)` increasing. Hence `2L+1 < L sqrt(V^L) <= K` for every
`L >= 400`, and `2L >= ceil(6L/5)` is immediate. So both words lie in
`C_506 cap R2`. No issue found.

**The window identity.** For every `L = 3..39` I recomputed both window
signature multisets: `Sum_T = Sum_S + 1` (the single extra `A^L` window) and
no `S`-only term, and the explicit formula
`Sum_S = sum_{t=0}^{L-3}(s_t+u_t) + p1+p2+p3+p4` matches exactly. The
identity `q_T/q_S - 1 = (1-Rbar_S)/((2L+1)Rbar_S)` is an algebraic
consequence, re-derived by hand.

**The chi-square bound, re-derived.** `C <= KL(q_T||q_S) <= chi2` by
Jensen and `log x <= x-1`, and
`chi2 = E_{q0}[(1-Rbar_S)^2/((2L+1)^2 Rbar_S)]`. Each window term is a
product of at most three independent factors with `E[r] = 1` and
`E[r^2] = 46327/855 <= 55`, so each term has second moment at most
`55^3 = 166375`. Each position lies in at most 5 terms, so a term overlaps
at most 15 terms and the ordered overlapping-pair count is at most
`30L`; Cauchy-Schwarz gives
`Var(Sum_S) <= 30L·166375` and
`Var(Rbar_S) <= 2495625/(2L)`. Since every `s_t >= 1/57`,
`Rbar_S >= (L-2)/(114L) >= 1/115` for `L >= 400`. Therefore
`chi2 <= 115·2495625/(2L(2L+1)^2) = 143498437.5/(L(2L+1)^2)`, which is the
claimed bound. All steps check.

**Exact corroboration.** At `L = 400` the exact factorised-moment computation
gives `Var(Sum_S) = 696792906320896/10965375 ≈ 6.3545·10^7` and
`Var(Rbar_S) = 680461822579/6853359375 ≈ 99.2888`, against the proved bound
`99825/32 = 3119.53125`; the ordered overlapping pairs are `4802 <= 12000`
and the largest term second moment is `99426587167783/625026375 ≈ 159049
<= 166375`. At `L = 3, 4, 5` I enumerated every read, computed `chi2`
exactly (`2.96737`, `1.53234`, `0.921273`), verified
`chi2 <= 115 Var(Rbar)/(2L+1)^2`, `min Rbar >= (L-2)/(114L)` and
`Var(Rbar) <= 2495625/(2L)`, and corroborated numerically
`C <= KL(q_T||q_S) <= chi2` (`L=3`: `C = 0.04815`, `KL = 0.3039`,
`chi2 = 2.967`; similarly `L=4,5`). The family therefore has
`C(q_S,q_T) h_T^2 <= 143498438/L -> 0`, so no absolute `c_D > 0` can satisfy
`(LOW-D)`. Verdict **PASS**.

## 3. Item 2: the improved `F_L` mismatch bound

**The quantisation and the theorem.** I re-derive
`delta_a = (c_a(S)h - c_a(T)2L)/(2Lh)`, a multiple of
`g/(2Lh) = 1/lcm(2L,h)`; at least two deltas are nonzero and sum to zero, so
`sum |delta_a| >= g/(Lh)` and `d >= g/(4Lh)`. Lemma 4.2's mgf bound
(`V <= 3L + L^2 d`, `Delta = lambda L d`) and Lemma 4.3 then give
`C >= (1/8)Delta^2/(V+LDelta)`. In the theorem's case 1
(`2L^2 d <= 3L`) one has `V + LDelta <= 6L`, hence
`C >= (1/48)lambda^2 L d^2 >= lambda^2 g^2/(768 L h^2) = 49 g^2/(43200 L h^2)`;
in case 2 the bound is larger. The arithmetic
`lambda^2/768 = 49/43200` and the combined display with the closure bound
are exact. No issue with the final statement.

**The defect in Lemma 4.3's displayed proof.** At `t = 1/(2L)` we have
`1 - Lt/3 = 5/6`, so
`V t^2/(2(1-Lt/3)) = (3/5) V t^2`, not `(3/10) V t^2` as the audited proof
states. With the restriction `t <= 1/(2L)` the optimised bound is
`5/48 · Delta^2/V`, which is *below* the claimed
`(1/8)Delta^2/(V+LDelta)` when `LDelta << V`; the audited verifier does not
test this step (it only checks `5/24 >= 1/8` and the final constants).

**The lemma is nevertheless true.** Optimising over the full Bernstein range
`0 < t < 3/L` instead: with `x = Lt/3 in (0,1)`,
`f(t) = Delta t/2 - Vt^2/(2(1-Lt/3))` becomes
`A x - B x^2/(1-x)` with `A = 3Delta/(2L)`, `B = 9V/(2L^2)`. At the stationary
point `A = B(2u+u^2)`, `u = x/(1-x) = s-1`,
`s = sqrt(1+Delta L/(3V))`, and the optimal value is exactly
`f_max = B(s-1)^2 = (9V/(2L^2))(s-1)^2`. With `r = Delta L/V` the claim
`f_max >= (1/8)Delta^2/(V+LDelta)` is equivalent to
`6 sqrt(1+r)(sqrt(1+r/3)-1) >= r`; setting `w = sqrt(1+r/3)` and squaring
(reducing to `11w^2-2w-9 = (11w+9)(w-1) >= 0`, true for `w >= 1`) proves it,
with equality only as `r -> 0`. I checked the polynomial identity and the
final inequality exactly at several rational `w` (hence rational `r`) in the
audit verifier. So the lemma's constant is correct with a corrected proof;
the audited proof needs that repair.

**Necessity of the remaining `L`.** For the same pair, `g = 1` and
`h = 2L+1`, so Theorem 4.4 gives `C >= 49/(43200 L h^2)` while Theorem 3.4
gives `C <= 143498438/(L h^2)`: the two bounds are `Theta(1/(Lh^2))` with
explicit constants `49/43200` and `143498438`. The `L` factor cannot be
removed uniformly. The `G`-frequency quantum is exactly
`|1/(2L)-1/h| = 1/(2Lh) = 1/lcm`, and the letter `L1` difference is
`4/(Lh)` (checked exactly). Verdict **PASS with the Lemma 4.3 proof
repair**.

## 4. Item 3: consequences

* **Enumeration ML via `(LOW-D)`.** `(LOW-D)` is the hypothesis of
  `(LOW-ML'-STAT)` (next note Theorem 5.2, audited), and Theorem 3.4
  refutes it, so that implication discharges nothing unconditionally. The
  note does **not** claim ML is refuted: it says ML itself is open, and the
  heuristic exponent comparison (`Theta(u)` per pair vs `Theta(B)` union
  cost at competitive scale) is presented as a failure of the union-bound
  proof route, not as an ML counterexample. That matches the accepted
  notes. Correct.
* **`(C1)` route.** `(LOW-D-C1)` is the equal-length statement proved by
  closure Theorem 3.3 (`c_D = 98/225`), re-audited PASS. The counterexample
  has lengths `2L != 2L+1`, so it does not touch the equal-length union
  bound; the fixed-length enumeration ML at the `LenCert` length is
  statistically unconditional modulo the audited imports. Correct.
* **`X8'`.** The note repeats the accepted status: `L < 400` by `SHORT`,
  `H'` by tag 5 at its audited scope, and `R2_open'` not discharged; full
  `X8'` and milestone 2 are OPEN. `F_L` and `T_L` are in `R2` (Sec. 2) with
  `dmin <= 2` below every tier threshold, so they are in `R2_open'`.
  Correct.
* **Tag-5 tier-B retune.** The table in Sec. 6 (tiers A/B/C, `L` ranges,
  coefficients `30000`/`10^8`, `m'` multipliers `6000`/`400000`, distance
  tests) is verbatim the merged [r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md).
  The bookkeeping checks `C_0 c_B/10^8 = 40/21 >= 1` and
  `125 c_q < 2^4148`, and the final constant stays `2^4149`. The audited
  note adds no tag and changes no constant. Correct.

Verdict **PASS**.

## 5. Item 4: no promotion of open statements

I checked every verdict and status line. The note is titled a partial result,
says it is not audited (at the time of writing), and states that milestone 2
and full `X8'` remain open. `(LOW-D)` is the only property declared
impossible/refuted, and that refutation is a theorem about separation
bounds. The note explicitly writes "no lower bound against arbitrary `O(nL)`
algorithms is proved or claimed" and leaves `(LOW-ML'-STAT)`, ML, the P3
certificate and `(LOW-ML'-ALG)` open. No open statement is called proved.
The one soft phrase is "the right uniform bound in terms of the lcm alone" in
the first short answer: the counterexample shows the lcm route cannot yield
`c/h_T^2`, but it does not prove optimality of the lcm bound as a function of
the lcm. That is a wording remark, not a claimed theorem (see Sec. 7).
Verdict **PASS**.

## 6. Item 5: verifier and merge safety

**Verifier.** `python3 verify_506_r2_low_distance_unequal.py` ends
`r2-low-distance-unequal checks passed (172 exact checks)` in about 0.1 s.
The script uses only `int`, `Fraction`, `Counter` and `math.factorial`
(exact integers); there is no float comparison and no Monte Carlo. The
count `172` is the number the script reports. The checks are exact; some are
weak (e.g. `1/57 <= 1/57`, and block F's `L/4+4 <= L` rather than the text's
`L/4+16`), but none is false.

**Merge safety** at `origin/optimal-noisy = 7a83fa47`:
`git merge-base origin/optimal-noisy fdca322 = d930849` (the branch base,
an ancestor of the tip);
`git log --merges origin/optimal-noisy..fdca322` is empty (the range is
exactly the two non-merge commits `eaae049c`, `fdca3222`);
`git merge-tree --write-tree origin/optimal-noisy fdca322` exits `0` with
tree `10af7f81b602ce0a7e33d9a9b57163b7dc52ff86` and no conflicts.
Verdict **PASS**.

## 7. Non-blocking remarks

1. Lemma 4.3 proof: replace the `t <= 1/(2L)` / `(3/10)` argument by the
   unrestricted optimisation of Sec. 3 (the statement is already true).
2. Verifier block F: the check `Fraction(1,4)+4 <= 400` does not test the
   text's `V_S <= L/4+16`; block D does test the resulting variance bound,
   so nothing rests on it.
3. Sec. 1 wording "right uniform bound in terms of the lcm alone": the
   note proves the lcm bound and shows it cannot give `c/h_T^2`, not that
   it is optimal in `lcm`.
4. The audited verifier and note agree on `172` checks; the audit verifier
   here has `242` checks and includes the full-fibre brute force and the
   exact `L = 400` variance that the audited verifier only bounds.

## Ledger

* **Question.** Independent adversarial audit of the unequal-length R2
  low-distance note at `fdca322`: (1) the `F_L`/`T_L` counterexample to
  general `(LOW-D)` and its `143498438/(L(2L+1)^2)` bound; (2) the
  `49/(43200 L h^2)` `F_L` mismatch bound and the necessity of the `L`
  factor; (3) the consequence statements for ML, `(C1)`, `X8'` and tag 5;
  (4) honesty about what remains open; (5) verifier exactness and merge
  safety.
* **Result.** Items 1, 3, 4, 5: **PASS** unchanged. Item 2: **PASS on the
  final theorem**; Lemma 4.3's displayed proof has an arithmetic error
  (`3/10` instead of `3/5`), repaired here by the unrestricted optimisation
  giving the same constant `1/8`. The exact variance at `L=400` is
  `99.2888 <= 3119.53125`, and the full fibre is brute-force singleton at
  `L=3,4`. No counterexample, counter-theorem or false status was found.
* **Epistemic class.** Independent audit: analytic re-derivations
  conditional on the audited imports at their scopes, exact finite
  computations in the 242-check audit verifier, and a separate run of the
  audited 172-check verifier. No Lean, no general lower bound, no milestone
  completion.
* **Assumptions.** `#506` scope lock; exactly `epsilon = 1/20`; `C_506` as
  the primitive circular singleton own-length `L`-spectrum fibre class over
  all circular words; `(LOW-D)` as stated in the next note; the audited
  support/TV theorem, `(LOW-D-C1)`, Definition P/V, shared `VERIFY_u`, and
  `H'` from final Theorem 3.4 with the tag-5 retune.
* **Evidence.** The re-derivations in Secs. 2-5;
  [`verify_506_r2_low_distance_unequal_audit.py`](verify_506_r2_low_distance_unequal_audit.py)
  (242 exact checks); the audited verifier run separately (172 checks); the
  git commands of Sec. 6; the notes cited in the header.
* **Failed approaches.** Reading the `(3/10)` step as valid (the exact
  Bernstein factor at `t = 1/(2L)` is `3/5`); using only de Bruijn degree
  counts as evidence for the singleton fibre (replaced by a full-fibre brute
  force at `L=3,4`); trusting the lcm bound to imply `c/h_T^2` (the pair
  refutes that); reading the tag-5 retune as a new change of this packet (it
  is already merged).
* **Recommended next packet.** (i) Worst-case separation order over all
  unequal-length pairs as a function of `(L,h_S,h_T,gcd)`. (ii) Enumeration
  ML for `F_L` exploiting the few near rivals, or an ML counterexample at
  competitive scale. (iii) `(LOW-ML'-ALG)`: a `(P-sound)` certificate for the
  P3 `F_L` decoder, or a hardness result on `R2_open'`. (iv) Apply the two
  display repairs (Lemma 4.3 proof, verifier block F) on the source branch.
* **Branch and commit.** `research/506-s49-lowdaudit-20261212`, based on
  `origin/optimal-noisy` at `7a83fa47`; the verifier and this note are
  committed on the branch (signed commits). Not merged.
