# Independent audit of `x10-triple-506.md`: exact pattern means, concentration budgets, and the bounded-pattern diagonal obstruction on `SING \ H^(16)` (#506 milestone 2, exactly `eps = 1/20`, slice `B = L`)

Status: **independent audit research note, PASS / PASS with repair / FAIL per
item; two small repairs R-T1/R-T2 applied to the audited note; no new theorem,
no lower bound, no milestone completion is claimed here; not Lean-checked.**
Session 50, 2026-12-15, branch `research/506-s50-x10tripleaudit-20261215`,
based on `origin/research/506-s50-x10triple-20261215` at `4fb18893` (itself
based on `origin/research/506-s50-x10orient-20261215` at `f85a5fd0`), with
`origin/optimal-noisy` at `bc56a343` already an ancestor of the base. The
audited note is [x10-triple-506.md](x10-triple-506.md) (branch
`research/506-s50-x10triple-20261215`); I wrote none of it and I did not trust
its claims.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2, exactly `eps = 1/20`, the slice `h = L`, `B = L`). This audit
checks only the `B = L` slice; nothing here says anything about `B > L`.

Companion finite verifier:
[`verify_506_x10_triple_audit.py`](verify_506_x10_triple_audit.py) (standard
library and `fractions.Fraction` only; exact integer/`Fraction` arithmetic
everywhere a decision is made; no randomness except a seeded word sample in
block [G] used only to exercise the `|Lambda| <= 37` bound; 88 recorded
checks). It was written from scratch for this audit and does not import or
copy the author's `verify_506_x10_triple.py`. For comparison I also ran the
author's verifier unchanged: `all checks passed (44 recorded checks)`, which
matches its Section 8 count.

Labels: **proved** (argument from the literal read law and labelled imports),
**imported audited** (from a named note with an independent audit),
**verified finite** (exact bounded computation; evidence only for the
displayed instances), **open**, **conjecture**.

## 0. Verdicts

| Item (packet order) | Verdict | Repair |
|---|---|---|
| general `k`-pattern mean by exact enumeration under the literal read law | **PASS** | none |
| `k = 2` case agrees with the orient note | **PASS** | none |
| `k = 3` displayed specialisation | **PASS** | none |
| McDiarmid constants and budget arithmetic (natural triples, `n = 1000L(u+2)`, yardstick `10^11`) | **PASS** | none |
| triple tolerance `tau3` "one third of the minimum gap" | **PASS with repair** | R-T2 |
| Theorem OBS: pattern class definition (`k,M,gamma` fixed before `L`; candidate-only lags; breadth) | **PASS** | none |
| Theorem OBS: diagonal/skeleton construction and Lemma 4.3 application | **PASS** | none |
| Theorem OBS: `S in SING \ H^(16)` and `g*` wrong | **PASS** | none |
| Theorem OBS: `g*` non-reversal | **PASS with repair** (true, but unstated) | R-T1 |
| Theorem OBS: acceptance probability bound | **PASS** | none |
| explicit `L = 600` Golomb-marker instance | **PASS** | none |
| orient `L = 33` triple separation and exact gap `931/37125` | **PASS** | none |
| Monte Carlo only labelled evidence | **PASS** | none |
| no overclaim (method obstruction, not a lower bound) | **PASS** | none |
| scope lock, gap-map labels unchanged, no milestone completion | **PASS** | none |

No item failed. Both repairs are precision/completeness fixes to the audited
note; neither changes a central claim.

## 1. The exact mean law for ordered `k`-patterns [PASS]

**Convention.** I read the merged convention literally: a read is the whole
length-`L` cyclic word, `q_S(y) = (1/L) sum_{r in Z_L} prod_{i in Z_L}
K(S_{i+r}, y_i)`, indices mod `L`, and the pattern frequency at an offset set
`D = (d_0,...,d_{k-1})` is `F_D(tau) = (1/(nL)) sum_t sum_i prod_j
1[y^t_{i+d_j} = tau_j]`. This is exactly the convention of the audited note
and of [x10-orient-506.md](x10-orient-506.md).

**Independent re-derivation.** I enumerated the literal law without any
reindexing shortcut: for every read `y in Sigma^L`,
`q_S(y) = W(y)/(L 60^L)` with `W(y) = sum_r 57^{matches(y, rot_r S)}`, and
`E[F_D(tau)] = (1/(L^2 60^L)) sum_y W(y) * #{anchors a : y_{a+D} = tau}`. This
is a different implementation from the note's (it sums over full reads and
divides by the exact denominator) and it was checked against a separately
coded subset expansion
`mu_D(tau) = (1/L) sum_{J subseteq [k]} alpha^{k-|J|} beta^{|J|} N_{D_J}(tau_J)`
with `alpha = 1/60`, `beta = 14/15`.

- binary truths `L = 2..5`, all `D` of size 2 and 3: **2768** cases over
  `tau in {A,C}^k` (the note's count) and **19008** cases over all
  `tau in Sigma^k` agree;
- quaternary truths `L = 2,3` (all) and six `L = 4` truths: **7840** cases
  agree (the note's count);
- binary `k = 4`, `L = 4,5`: **2304** cases over `tau in {A,C}^4` (the note's
  count) and **36864** over all tau agree;
- `mu_D` is translation-invariant in the offset set (sampled), and
  `sum_y W(y) = L 60^L` (so `q_S` normalises) for three truths;
- for fixed read start `r`, `(1/L) sum_i prod_j K(S_{i+r+d_j}, tau_j)` equals
  `mu_D(S)(tau)` for every `r` (sampled): the conditional-mean premise of
  Lemma 4.1 is correct.

**`k = 2` versus the orient note [PASS].** For all tested `S,p,a,c`,
`mu_{(0,p)}(a,c)` from my expansion equals
`(1/L)[alpha^2 L + alpha beta(m_a+m_c) + beta^2 N_p(a,c)]`, the orient note's
Lemma 2.2 formula; in particular the orient formula's `N_0(a) = m_a` and
`N_p(c) = m_c` are just the two singleton subsets. The two notes agree.

**`k = 3` [PASS].** For `D = (0,p,p+q)` my expansion equals the note's
displayed formula
`(1/L)[alpha^3 L + alpha^2 beta(m_a+m_b+m_c)
+ alpha beta^2(N_p(a,b) + N_{p+q}(a,c) + N_q(b,c)) + beta^3 N_{p,q}(a,b,c)]`,
with the pair terms re-indexed by the anchors: `N_{0,p}(a,b) = N_p(a,b)`,
`N_{p,p+q}(b,c) = N_q(b,c)`.

No error was found in Section 2 of the audited note.

## 2. McDiarmid constants and budget arithmetic [PASS]

**Exponent [PASS].** Conditioned on the starts, `F_D(tau)` is a function of
`nL` independent channel coins with bounded difference `k'/(nL)` (`k' = |D|`).
McDiarmid's exponent is `2t^2/sum c_i^2` with `t = gamma/L` and
`sum c_i^2 = k'^2/(nL)`, hence exactly `2 gamma^2 n/(k'^2 L)`. I verified this
as an exact rational identity, and `2 exp(-2 gamma^2 n/(k'^2 L))` is the
note's Lemma 4.1. The letter-count case (`k' = 1`, deviation `1/4`, exponent
`n/(8L)`, union 8) is the same computation.

**Natural triple rule [PASS].** `|Lambda| <= 1 + 4*3 + 4*3*2 = 37`, so at most
`37^2 = 1369` offset sets of size 3, and the union factor including
McDiarmid's 2 and `4^3` letter tuples is `2*1369*64 = 175232`. At
`n = 1000 L (u+2)` the per-cell exponent for `gamma = tau3 coefficient =
2744/10125` is `(2744/10125)^2 (2000/9)(u+2)`. Using the elementary rigorous
bounds `e > 27/10` (partial sum), `ln 2 <= 7/10`, `ln 175232 <= 13`, I checked
exactly for every `u = 3..59` that this is at least `(7/10)(u+2) + 13`; that
is far from tight (the coefficient is about `16.32`). The pair union
(`1184`, `ln 1184 <= 8`, coefficient `(196/675)^2*500`, about `42.16`) and
the counts union (`8`, `ln 8 = 3 ln 2 <= 21/10`, exponent `125(u+2)`) also
check for `u = 3..59`. Since all inequalities are linear in `u` with larger
slope on the left, the range check plus monotonicity covers `u >= 3`.

**Yardstick [PASS].** `1000 = 10^11 * 10^-8` and `N* >= 10^-8 L(t + ln L)`
with `t = u` give `1000 L (u+2) <= 10^11 N*(L,L,2^-u)` as soon as
`ln L >= 2`; `(14/5)^2 = 7.84 < 400` and `e < 14/5` give `ln L > 2` for
`L >= 400`. The triple packet's `n` is 5 times the orient packet's
`n = 200 L(u+2)` but still inside the same `10^11` yardstick.

**`tau3` sentence [PASS with repair R-T2].** The note's Section 3 says that
`tau3_L = beta^3/(3L)` "sits at one third of the minimum nonzero gap". That is
true only in the rejection scenario it describes, where the three sub-pair
counts agree. In general a nonzero triple centre difference is a combination
of `alpha^2 beta/L = 14/(54000 L)`, `alpha beta^2/L = 49/(3375 L)` and
`beta^3/L = 2744/(3375 L)` terms, so the smallest nonzero value can be below
`tau3_L`; then the triple step need not reject. This does not affect the
concentration budget or Theorem OBS (which needs equal centres, not a gap),
but the sentence as written was too strong. R-T2 rewrites it conditionally.

## 3. Theorem OBS [PASS, with repair R-T1]

### 3.1 The pattern class

The class is: fixed integers `k >= 2`, `M >= 1`, fixed `gamma > 0`; a
deterministic rule `R` that, from `(g, L)` only, outputs at most `M` offset
sets of size `k`; the verifier under test is the orient steps 2-4 plus
`|F_D(tau) - mu_D(g)(tau)| <= gamma/L` for every `D in R(g)` and every `tau`.

- **`k, M, gamma` are fixed before `L`.** Yes: the theorem quantifies "for
  every fixed `k, M, gamma` and every rule", and the later choice of `L`
  depends only on `k, M` (through `s0`, `J`, `N`), not on the rule. So the
  class is not allowed to grow its pattern count with `L`.
- **Lags are candidate-only.** Yes: `R(g)` is a function of `(g, L)`; the
  reads are not an input. Randomized rules are excluded by the word
  "deterministic"; read-adaptive rules are excluded by "candidate-only".
- **Breadth [PASS].** The orient verifier is the case `k = 2`, `M = 37`
  (pairs at `Lambda(g)`, `|Lambda| <= 37`). The natural triple rule of the
  note's Section 3 is `k = 3`, `M = 1369` (`2738` if both `(0,p,p+q)` and
  `(0,p,q)` parametrisations are counted). Both are fixed. I also note that
  the *proof* works for any collection of offset sets of size at most `k`
  (Lemma 4.3 is stated for any `D` whose directed differences lie in
  `Delta`, and `Delta` is built from all of them), so the class in the
  statement is a restriction of what the argument covers; this makes the
  theorem no weaker in practice.
- **Asymptotic scope.** `L` is rule-dependent and enormous: with the
  theorem's crude `N = J^4`, the pair rule gives `L >= 10^9` and the natural
  triple rule `L >= 9 x 10^15`. The theorem says no fixed rule works for all
  `L`; it does not say a given rule fails at every `L`, and in particular it
  says nothing at `L = 600` (the explicit instance there is a direct finite
  check, not an instance of the theorem's parameter choice).

### 3.2 The diagonal/skeleton construction

I checked each step of the proof:

- `s0 = 74 + M k(k-1)`: at most `2*37 = 74` directed pair differences and at
  most `k(k-1)` per offset set, so `|Delta| <= s0`. Arithmetic checked for
  `(k,M) = (2,37), (3,1369), (4,100)`.
- `J = s0 + 2`, Golomb marks `0 = x_0 < ... < x_J <= N = J^4`: Lemma 4.2's
  greedy bound is `x_J <= J^4/2 + J <= J^4` for `J >= 2`; my own greedy
  implementation reproduces the note's `J = 15` marks.
- `L >= max(400, 2N+1, N+35+(J+3)s0)`: for the sampled parameters I checked
  `L >= 2N+1` and the interval length `L - N - 34 >= (J+3)s0 + 1`.
- `F0` differences distinct mod `L`: forward differences in `[1,N]` (Golomb),
  backward in `[L-N, L)` (also Golomb), disjoint since `L > 2N`.
- Covered marks: at most one ordered pair per difference value, so at most
  `|Delta| <= s0 < J` of the `J` G-marks are covered; at least two are not.
- `x' in [N+17, L-18]` avoiding `(J+1)s0 + 2s0` values: the interval has
  more than `(J+3)s0` points.
- Lemma 4.3 hypotheses (i)-(ii) follow from the choice of `x` (uncovered) and
  `x'` (isolated, `+-(x'-x)` outside `Delta`).

Independently of the branch code I instantiated this construction at
proof-sized parameters (`J = 10`, `N = J^4`, `L > 2N`) with two arbitrary
negation-closed `Delta` sets, checked all the hypotheses explicitly, built
`S` and verified that every offset set of size 2-4 whose differences lie in
`Delta` has equal counts in `S` and `g*`. This exercises the diagonal
mechanism and Lemma 4.3 as a standalone argument, not just at the one
`L = 600` instance.

### 3.3 `S in SING \ H^(16)`, `g*` wrong, non-reversal

- `S` and `g*` have the same letter counts by construction (`A^{L-J-1} G^J
  T^1`).
- A unique `T` forces primitivity of both, so both are in `C_506` at the
  slice by [I-SPEC]; `S in SING` via `T`.
- `S notin H^(16)`: positions `x'+1..L-1` are `A` and at least 17 long, so
  `A^16` occurs at starts `x'+1` and `x'+2`.
- `[S] != [g*]`: unique `T` at `0` in both, and the words differ at `x` and
  `x'`.
- **Non-reversal [PASS with repair R-T1].** The residual is about wrong
  *non-reversal* candidates, and the theorem did not state this property.
  It is true: `T` is unique at `0` in both `rev S` and `g*`, so a rotation
  taking `rev S` to `g*` would fix `0`; but `rev S` has `G` at `L - y` for
  every `y in F0 \ {x}` (nonempty, `J >= 2`) and `L - y >= L - N > N`, while
  all `G` positions of `g*` are `<= N`. So the `G`-sets differ. R-T1 adds
  this to claim 1 and one line to the proof. I verified non-reversal directly
  on the `L = 600` instance and on the synthetic instances.

### 3.4 Acceptance probability bound

The tested cells are at most `(M+37) 4^k` (at most `4^k` tuples per offset
set, `37` pair lags, subpatterns are handled by centres not by tests). With
`gamma_* = min(gamma, 196/675)` the per-cell exponent `2 gamma_*^2
n/(k^2 L)` is at most the true exponent for both the `R` patterns (`k' = k`)
and the pairs (`k' = 2 <= k`). The constant `C` defined by
`2 gamma_*^2 C/k^2 >= ln 2 + ln(2(M+37)4^k)/5` and
`C/8 >= ln 2 + (ln 8)/5` exists (I checked a rational witness for the
natural triple parameters, with `ln(2(M+37)4^k) <= 16`), and `u+2 >= 5`
turns the `/5` into the needed `u+2` factor. Then both unions are at most
`2^{-(u+2)}`, so the good events have probability at least
`1 - 2^{-(u+1)}`, and `1 - 2^{-(u+1)} > 2^{-u}` for every `u >= 1`. On those
events steps 2-4 pass (`T` is a singleton with equal counts, pair centres
equal at `Lambda(g*)`) and every `R`-pattern passes (equal centres). The
argument under truth `g*` is identical because the centres are the same.
This is correct. Note the conclusion is about the *verifier steps*
accepting, not about the branch outputting `g*`; the audited note says so.

No mathematical error was found in Theorem OBS.

## 4. The explicit `L = 600` instance [PASS]

Independently recomputed from scratch (not using the author's functions):
greedy Golomb marks `[0,1,3,7,12,20,30,44,65,80,96,122,147,181,203,251]`
with 120 distinct positive differences and max mark `251 < 300`;
`Lambda(g*) = [1,2,251,599]`; the natural triples in both parametrisations
give 17 distinct offset sets; `Delta` has 20 elements
(`{1,2,3,4,98,249,250,251,252,253,347,348,349,350,351,502,596,597,598,599}`);
exactly 4 of the 15 G-marks are `Delta`-covered and 11 are uncovered;
`x = 12` is the smallest uncovered mark; `x' = 274` is admissible and
`S = g*` with the `G` moved from `12` to `274` satisfies: equal counts
`A^584 G^15 T^1`, both primitive, distinct rotation classes,
`[g*] != [rev S]`, `S in SING \ H^(16)` with 48 distinct 16-windows and
`A^16` occurring 397 times, equal pair counts at every lag of `Lambda(g*)`,
equal triple counts at all 17 natural sets, equal subpattern counts, and
identical exact pair/triple centres. The lag `12` itself is outside `Delta`
and separates `(T,G)` (`1` versus `0`). Every number in the note's Section 5
sentence is reproduced.

Two observations, neither an error: the smallest `x'` admissible in the
proof's interval `[N+17, L-18]` (with `N = 251`) is `268`, not `274`; `274`
is the smallest admissible at least `270`, which is what the verifier says,
and the note only says `x' = 274`. And this instance is not an instance of
Theorem OBS's parameter choice: `J = 15` while `|Delta| = 20`, so the
theorem's crude covering bound would not by itself guarantee an uncovered
mark; the instance is verified directly and is labelled "verified finite" in
the note. That is the correct epistemic label.

## 5. The orient `L = 33` separation and its gap [PASS]

Independently: `S* = GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA`,
`g* = GAAAAAATAAAAGAAAAGAAAAAGAAAAAAAAA`, both length 33, primitive, equal
counts `A^28 G^4 T^1`, distinct classes, `Lambda(g*) = [1,5,26,32]`, pair
counts equal at every lag of `Lambda(g*)`, and `S* in SING \ H^(16)` with 31
distinct 16-windows. At offsets `(0,1,6)` the triple `(G,A,G)` has count 0 in
`S*` and 1 in `g*`; the pair `(G,G)` at lag 6 (not in `Lambda(g*)`) has counts
0 versus 1; the other two pair terms of the gap are equal; hence the exact
centre gap is `(alpha beta^2 + beta^3)/33 = 931/37125`, which I computed
exactly from both mean formulas. Correct.

Prose ambiguity, not an error: the orient note's remark "ordered triples at
lags (1,5) already separate this pair" refers to its verifier's
`triple_counts(w, p, q)` convention, i.e. offsets `(0,p,p+q) = (0,1,6)`. The
literal offset set `(0,1,5)` does **not** separate the pair (checked). Both
notes are consistent under the `(p,q)` reading; the orient prose alone is
ambiguous.

## 6. Monte Carlo, and no overclaim [PASS]

- Block [G] of the author's verifier is seeded, labelled "evidence only" in
  Sections 7-8, and is the last check; no decision depends on it. My audit
  checker uses no Monte Carlo for any verdict. **PASS.**
- The note's claims are scoped to what it proves: "method obstruction", no
  branch-unsoundness claim, no decoder, no `B > L`, no runtime or sample
  lower bound, no milestone completion. Section 6 says explicitly that the
  wrapped `ANCHOR` branch may never propose `g*` under `S`, so the branch is
  not claimed unsound. The Corollary is about bounded candidate-derived
  pattern verifiers. The gap-map entries keep O4/O5 **OPEN**. I found no
  overclaim beyond the `tau3` sentence repaired as R-T2.

## 7. Repairs applied on this branch

- **R-T1** (Theorem OBS claim 1 and proof): state `[g*] != [rev S]` and give
  the `G`-set argument; the residual is about non-reversal candidates, so the
  statement should say it.
- **R-T2** (Section 3): the `tau3` tolerance is one third of the `beta^3/L`
  gap only under the stated sub-pair agreement; note the smaller possible
  gaps `alpha^2 beta/L` and `alpha beta^2/L` otherwise.

Both are documentation-level repairs; the audited note's central results
(mean law, budgets, Theorem OBS, Corollary, finite instances) are unchanged.

## 8. What the obstruction means for the next step

The obstruction rules out one *method*: proving the slice `(P-sound)` residual
(`S in SING \ H^(16)`, wrong candidate accepted by the pair steps) by adding
a fixed bounded family of candidate-derived `k`-tuple frequency tests to the
orient count/pair steps. It does so by producing an exact pair with equal
centres for every such test, accepted with probability `>= 1 - 2^{-(u+1)}`
under the truth. It is not a lower bound on what any verifier or estimator
can do; it does not even prove that no `O(nL)` verifier exists outside the
class.

What remains possible, and what each route would need:

- **Estimator-side (probably the most promising).** Prove the wrapped
  `ANCHOR` branch never outputs the obstructing candidate (or any wrong
  candidate) for `S in SING \ H^(16)`. This needs structure of the
  estimator, not of a frequency test: the 16-mer spectrum and its
  multiplicities, the branching Eulerian fibre, the anchor certificate's tag
  chain. The obstruction pairs are legitimate primitive candidates, so any
  such proof must use something the verifier steps do not see. Off-home
  `ANCHOR` analysis on `SING \ H^(16)` is explicitly left open.
- **Decoder-side.** Find an `O(nL)` decoder for `U cap (H^(16))^c`, or prove
  that `ANCHOR`'s candidate on `SING \ H^(16)` must be a rotation of the
  truth through a certificate-level argument rather than a frequency test.
- **Statistics outside the class.** Growing pattern count (the full all-lag
  pair profile is `O(nL log L)` by convolution, not `O(nL)`; no `O(nL)`
  all-lag verifier is proved), growing tuple order with soft whole-read
  scores (likelihood/alignment rather than exact-match frequencies, whose
  means decay exponentially), read-adaptive or randomized lag choice
  (estimator design, not this verifier class), or a statistic that uses the
  joint law rather than the centred pattern frequencies. Each needs an
  `O(nL)` evaluation and a separation proof that the obstruction does not
  already equalize.
- **What is *not* ruled out by this packet:** anything at `B > L`;
  randomized or read-adaptive rules; any statistic whose pattern count grows
  with `L`; any estimator-side argument; and any `O(nL)` verifier not built
  from a fixed collection of candidate-derived pattern frequencies. A new
  verifier proposal should be checked against the diagonal construction
  first: does its lag/pattern set grow with `L`, depend on the reads, or use
  more than frequencies?

## 9. What this audit did not check

- I did not re-audit the imported audited notes ([composition3-promise-506.md](composition3-promise-506.md),
  [x10-anchor-506.md](x10-anchor-506.md)); I checked the definitions the note uses
  (`H^(16)`, `C_506(L) = H_10(L)` = primitive words at `h = L`, `SING`) at
  their statement level only.
- I did not Lean-check anything; the audited note is not Lean-checked either.
- I did not verify the branch's `ANCHOR` completeness or any decoder claim;
  the obstruction is verifier-side.
- `B > L` and milestone 2 remain untouched.
- My checker is exact but finite: it samples the mean law at small `L`, the
  `Lambda` bound at random words, and the OBS mechanism at two synthetic
  `Delta` sets; the universal statements are checked on paper in Section 3.

## Ledger

- **Question.** Is the #506 milestone-2 partial result of
  [x10-triple-506.md](x10-triple-506.md) - the exact `k`-pattern mean under
  the literal read law, the conditional McDiarmid budget, and Theorem OBS
  (no fixed bounded deterministic candidate-derived pattern rule can close
  the `SING \ H^(16)` `(P-sound)` residual), plus the `L = 600` and `L = 33`
  finite instances - correct and correctly scoped at exactly `eps = 1/20`,
  slice `B = L`?
- **Result.** Yes, PASS on every packet item; two repairs. I re-derived the
  mean law by independent exact enumeration (2768/7840/2304 recorded cases and
  supersets over all tau), checked the `k = 2` agreement with the orient note
  and the `k = 3` specialisation, verified the McDiarmid exponent and the
  `n = 1000L(u+2)` budgets and yardstick exactly, and checked Theorem OBS's
  class, construction, `S in SING \ H^(16)`, wrongness, non-reversal (repair
  R-T1: true but unstated) and acceptance bound on paper plus a synthetic
  proof-sized instance. The `L = 600` instance and the `L = 33` gap
  `931/37125` reproduce exactly. Repairs R-T1 (non-reversal) and R-T2
  (`tau3` gap sentence) are applied. No FAIL.
- **Epistemic class.** Independent audit of an analytical research note with
  exact finite verification: PASS/PASS-with-repair per item; the obstruction
  is a scoped method obstruction, not a lower bound, and no milestone
  completion is claimed. Not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; scope lock; slice `B = L`;
  `L >= 400` for the slice statements; the audited note's imports at their
  stated scopes. The audited note's Theorem OBS is about deterministic
  candidate-only rules with `k, M, gamma` fixed before `L`.
- **Evidence.** Sections 1-6;
  [`verify_506_x10_triple_audit.py`](verify_506_x10_triple_audit.py) (88
  exact checks, `audit checks passed (88 recorded checks)`); the author's
  `verify_506_x10_triple.py` reproduced at `all checks passed (44 recorded
  checks)`.
- **Failed approaches.** None of my checks failed; the only false start was
  my own first reading of the orient remark "(1,5)" as the literal offset set
  `(0,1,5)`, which does not separate the pair (the `(p,q)` reading `(0,1,6)`
  does).
- **Recommended next packet.** Estimator-side off-home `ANCHOR` analysis on
  `SING \ H^(16)` (what can `ANCHOR` actually output there?), or a decoder for
  `U cap (H^(16))^c`; any new verifier proposal should first be tested
  against the diagonal construction (growing patterns, read-dependent lags,
  or non-frequency statistics). Formal treatment of growing-pattern /
  shared-computation statistics within `O(nL)` remains open.
- **Branch and commit.**
  `research/506-s50-x10tripleaudit-20261215`, based on
  `origin/research/506-s50-x10triple-20261215` at `4fb18893` with
  `origin/optimal-noisy` (`bc56a343`) an ancestor; signed commits per
  `AGENTS.md`, pushed to `origin` via the ssh URL.
