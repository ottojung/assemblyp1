# Independent re-audit of the repaired guard4 note (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent re-audit, not the author's note.** Session 50, 2026-12-12,
branch `research/506-s49-g4reaudit-20261212`, based on `origin/optimal-noisy`
at `5c8fc132`. Audited packet: `docs/research/full-read-bl-guard4-506.md` and
`docs/research/verify_506_full_read_bl_guard4.py` at `e35297af` /
`140911e4` of `origin/research/506-s49-g4fix-20261212` (the repair of the guard4
note at `ff0e24e2`), read out of the object store together with the first audit
`docs/research/full-read-bl-guard4-audit-506.md` at `456ceb67` of
`origin/research/506-s49-g4audit-20261212`. I did not write any of these. Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate is considered. No
Lean, no manuscript or slide change, no merge into `main`, no GitHub post. This
re-audit does not complete milestone 2, does not discharge `X10'`, and claims no
general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Sources read and used at their stated scope:
the scope lock above;
[composition3-promise-506.md](composition3-promise-506.md) (Definition P/V,
`C_506`, `N*`, `X5` items 1-4, `X2'(c)`, `X10'`);
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) on `origin/optimal-noisy`
(Theorem G1c and `MI`, Section 3.2; Lemma 1.1 and Definition 2.1 for the
population meaning of `c_9`);
[full-read-bl-guard3-reaudit-506.md](full-read-bl-guard3-reaudit-506.md)
(`MI` exactly the Bernstein condition; crude `MI-9` threshold only for `L <= 10`);
[full-read-bl-guard-506.md](full-read-bl-guard-506.md) (`(GUARD)`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) (tags 0-11);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`, `C = 2^4149`);
the guard4 audit at `456ceb67` and the guard4 repair at `e35297af` named above
(off-branch files, cited by branch and commit, not linked).

Companion finite verifier:
[verify_506_full_read_bl_guard4_reaudit.py](verify_506_full_read_bl_guard4_reaudit.py)
(standard library only; exact `Fraction`/integer arithmetic in every decision;
it imports nothing from the shipped guard4 verifier and rebuilds the channel
inverse, all noise moments, the defect family and every constant check from the
definitions; decimal printouts are labelled NUMERIC). Recorded output: Section 5.

Labels: **proved** (argument here or in the repaired note, re-derived),
**imported** (proved in a named note at its stated scope), **verified finite**
(exact bounded computation, evidence only), **finding** (re-audit observation),
**open**, **heuristic** (labelled scaling argument, not a proof),
**conjecture** (labelled, unproved).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem S stated exactly and honestly (unconditional on `E_9 \ E*`, conditional on `MI` elsewhere, unconditional for `L <= 11856`); correctness of the `L <= 11856` proof | **PASS** |
| 2 | Theorem C true as displayed, at the implemented gate, with exact constants | **PASS** |
| 3 | `E17` slips fixed; open parts labelled correctly (`(GUARD)` for `L < h < 2L` open, tags 7/8/11 not upgraded, `U_aud'''` and `C = 2^4149` unchanged) | **PASS with repair** (one minor textual cardinal in Section 5.1, `b+1` should be `b+2`; no statement or conclusion changes) |
| 4 | Shipped verifier's recorded output reproduces; guard4 -> g4audit -> g4fix cleanly mergeable into the newest `origin/optimal-noisy`; no merge commits in the ranges | **PASS** (with a minor caveat on a few opaque proxy asserts in the shipped verifier, whose conclusions are rechecked directly here) |

Overall: **PASS with repair.** No theorem statement in the repaired note needs
changing. The single repair is textual (Section 3.3): the complementary arc
`Miss` in the Section 5.1 membership proof has `b+2`, not `b+1`, adjacency
positions; the inequality that proof needs (`2b-4 > b+2` for `b >= 22`) still
holds, so the membership conclusion is unchanged.

## 1. Item 1: Theorem S and the unconditional range `L <= 11856`

### 1.1 The `MI` transcription is exact

Guard3-fixed Theorem G1c (Section 3.2 of
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md), on
`origin/optimal-noisy`) states soundness off `E_9` only under `MI`, where at
exponent `v`, `MI-UM(a)` is `tau_1 <= gap_a/2` and
`n(gap_a/2)^2 / (2 sigma_a^2 + (2/3)(gap_a/2)) >= (v+1) ln 2`, and `MI-9(w)`
(for `w` in `supp_9(g)`) is `tau_w <= gap_w/2` and
`n(gap_w/2)^2 / (400(f_w+1/L) + (2/3)(17/10)(gap_w/2)) >= (v+1) ln 2`, with
`tau_1`, `tau_w` the Definition 2.0 thresholds at exponent `v`. The repaired
note's Section 6.1 restates exactly this at `v = u+2`: denominators identical,
exponent `(u+3) ln 2 = ((u+2)+1) ln 2`, `w` restricted to `supp_9(g)`,
`sigma_a^2 = Var_S(X_a/L)`, `MI` = one differing coordinate satisfies its
inequality. The scale step is also exact: G1c at `v = u+2` needs
`n >= 2^40 N*(B,L,2^{-(u+2)})`, and `X2'(c)` at shift `s' = 2` gives
`N*(B,L,2^{-(u+2)}) <= 5 N*(B,L,2^-u)`, so `n >= 5 * 2^40 N*(B,L,2^-u)`
suffices (imported `X2'(c)`, [composition3-promise-506.md](composition3-promise-506.md)
Section X2'). Completeness of `Psi_9` is unconditional in G1c and is the only
part Theorem C imports; soundness of `Psi_9` is imported only in the conditional
form. No unconditional off-`E_9` claim remains in the repaired note: Section 0
(Theorem S bullet), Section 1.3, Section 6.1, Section 8.1, Section 10 and the
ledger all state the `MI` hypothesis off `E_9` and deny an unconditional theorem
for `L >= 11857`.

### 1.2 The `E_9` routes are unconditional, and the trichotomy is exhaustive

Off `E*` means: `E_9` fails (conditional `Psi_9` route above), or `E_9` holds
with some lag gap `Delta_{s,a,b} != 0`, or `E_9` holds with all lag gaps zero
and letter gap `>= 1/(250 sqrt L)`. The last two routes use no guard3 soundness:

- **Lag integrality (Lemma 4.3).** One terminology point, checked against
  guard3 Definitions/Lemma 1.1: the population frequencies `c_9(w; X)/|X|` in
  `E_9` are *cyclic* counts of the truth (the linear windows are in the reads;
  Lemma 1.1 gives `E fhat_w = c_9(w;S)/h` for the cyclic count). Hence for
  `s <= 8`, the cyclic lag frequency `R_X(s;a,b)` is a marginal of the cyclic
  order-9 frequencies, `E_9` gives `R_g(s;b,a) = R_S(s;b,a)`, and
  `Delta_{s,a,b} = R_S(g_0+s;b,a) - R_S(s;b,a)` is a difference of rationals
  with denominator `h`. Nonzero implies `|Delta| >= 1/h > 1/(2L)`. Correct.
- **Lag Bernstein.** At `n >= 5*2^40 N*` with `X5(2)` (`N* >= B^4 u/(52500 L)`,
  `B > L`), `tau_lag < 1/(4L) <= |Delta|/2` and the two-sided Bernstein
  exponent is `>= (u+3) ln 2`. Re-derived exactly in verifier [E]
  (`64*52500*16 <= 5*2^40*18`; exponent coefficient `5*2^40*L/7560000 > 7/10`
  checked at `L = 18`, `u = 3` with positive slope in `u`). The variance/range
  inputs are re-derived in verifier [A]: `E[M(a,Y)^2|clean] <= 3307/3136`, so
  `Var(xi) <= (3307/3136)^2 < 4`, and `|xi - E xi| < 2`.
- **Letter route on `E_9` (Lemma 6.2).** On `E_9`, order-1 equality gives
  `p_a(S) = p_a(g)`, so `gap_full = lambda^2 W_block(S)` and the Section 4.1
  mean identity applies. The two checks are re-derived in verifier [E]:
  `tau_L <= 1/(500 sqrt L)` (equivalently `514500 * 250000 <= 2^40`), and
  `n >= 32 G L^2 (1+3g)/g^2` whenever `g >= 1/(250 sqrt L)` (Section 1.3 below).
  The median-of-means step (Chebyshev per group at deviation `g/2`, Hoeffding
  at threshold `G/2` for indicators of mean `<= 1/4`, failure `<= exp(-G/8)`)
  is the same argument as in completeness and re-derives; the group size
  `m >= n/(2G)` needs only `n/G >= 2` (smallest group `floor(n/G) >= n/(2G)`),
  which the soundness scale gives with a wide margin.

So Theorem S as restated — unconditional on `E_9 \ E*`, conditional on `MI`
(off `E_9`, in the `MI` sense of Section 1.1) — is exact and honest. **PASS.**

### 1.3 The `L <= 11856` proof (Lemma 6.3 + Corollary 6.4) is correct

Lemma 6.3's generalization is legitimate: its proof uses only
`E_S[Z] = 29L/300 + gap_full` (Section 4.1, valid for every `S, g`) and
`Var_S(Z) <= L^2(1 + 3 gap_full)` (Lemma 4.2). I re-derived Lemma 4.2's
coefficients from the per-position moments (verifier [A]/[B]): with
`Z = ||M + H||^2` conditional on the clean window,
`Var(Z|W) = Var(||H||^2) + 4Var(M.H) + 4Cov(M.H, ||H||^2)`, the third moments
are exactly `-133/1500` (`a = s`) and `133/4500` (`a != s`), so the covariance
term is `-(532/1125) lambda sum_a count_a(W) dev_a(W)` with absolute value
`<= (532/1125) L^2`; `E[4Var(M.H|W)] <= (116/300) L gap_full`;
`Var(E[Z|W]) <= 2 L^2 gap_full`; and `Var(||H||^2|W) <= L/5 + L^2/100`.
Summing, with `L <= L^2/2` for the `(116/300) L gap` term (this is the note's
`29/150`), the constant coefficient is `1/100 + 1/2 + 1/10 <= 1` and the gap
coefficient is `29/150 + 2 <= 3`. The bound holds (my verifier checks the
sharper `L >= 18` grouping in [B]).

Lemma 4.1's proof re-reads correctly: if the modal missing-block count vector
has frequency `>= 1/2`, the non-modal fraction `q` satisfies
`W_block >= (1-q) * 2q >= q >= E_g/(2h)` (steps `B_{r+1} != B_r` can occur only
at indices in `Z cup (Z-1)`; `||E Y||^2 <= q E||Y||^2` by Cauchy-Schwarz on the
support of `Y = B - mode`; nonzero count-vector differences have squared norm
`>= 2`); if the modal frequency is `< 1/2`,
`W_block = (1/2) E||B-B'||^2 >= 1 - sum freq^2 > 1/2`. And `E_g >= 2`: shift by
`g_0 = h-L` permutes `Z_h` in cycles over the cosets modulo `d = gcd(h,g_0)`;
invariance of `S` under this shift would make `S` a repetition of its length-`d`
pattern with `d <= g_0 < h`, contradicting primitivity, and a nonconstant cycle
has at least two colour changes. Hence `W_block >= 1/h > 1/(2L)` for `h < 2L`,
and `gap_full >= lambda^2/(2L) = 98/(225L)`. (Finite sanity only: verifier [B]
checks the inequality on 6078 primitive `(word,L)` cases; the proof above is
the evidence for all `h, L`.)

The threshold comparison `98/(225L) >= 1/(250 sqrt L)` is
`24500^2 >= 225^2 L`, i.e. `225^2 * 11856 = 600210000 <= 600250000 < 600260625
= 225^2 * 11857` (verifier [B]). The remaining letter-route condition: since
`(1+3g)/g^2 = g^{-2} + 3g^{-1}` is decreasing in `g > 0`, at
`g >= 1/(250 sqrt L)` the requirement `32 G L^2 (1+3g)/g^2` is at most
`32 * 62500 * (253/250) G L^3 = 2024000 G L^3` (using `1 + 3/(250 sqrt L) <=
1 + 3/250`); and `n >= 5*2^40 * L^3 u/52500 >= 2024000 G L^3` for all `u >= 3`
because `5*2^40 * u >= 106260000000 (6u+13)` (value at `u = 3` and slope
`5*2^40 - 6*106260000000 > 0` both checked in verifier [E]). Together with
`tau_L <= 1/(500 sqrt L)` this gives Lemma 6.3's hypothesis at
`gap_full >= 1/(250 sqrt L)`, hence rejection with probability
`>= 1 - 2^{-(u+2)}` for **every** pair, no `E_9`/`MI` split needed. `E*` is
empty for `18 <= L <= 11856` (its defining letter gap is `>= 98/(225L)` there),
and with Theorem C at `C_G = 3*10^7` (Section 2) `Psi_2` is a weak `(GUARD)`
for `L < h < 2L` in that range at `(3*10^7, 5*2^40)`. The range starts at 18
because `Psi_2` is stated for `L >= 18` (Section 10 of the repaired note;
`L < 18` is guard3 Proposition 3.3's different test, imported). **PASS.**

## 2. Item 2: Theorem C at the implemented gate

**PASS.** Definition 2.0's gate is `n < 10^7 L (u + ceil(log2 L) + 1)` (reject),
and Theorem C is now stated with exactly the complementary hypothesis
`n >= 10^7 L (u + ceil(log2 L) + 1)`. The three completeness allocations
re-derive at the gate (verifier [D], with the actual linear inequalities, not
proxies):

- `Psi_9` at `u+2`: the gate gives `n >= 10^7 L(u + ln L)` (since
  `ceil(log2 L) >= ln L`), and `10^7(u + ln L) >= 10^6(u+2+ln L)` for `u >= 3`
  (`9*10^6 u >= 2*10^6`). Imported G1c completeness (unconditional) gives
  failure `<= 2^{-(u+2)}`.
- Letter: `Var(Z_i) <= L^2/9` from `L/5 + L^2/100 <= L^2/9` (worst case checked
  at `L = 18`; the note's `L >= 2` form `900 <= 455L` also holds);
  `m >= n/(2G)` above the gate; Chebyshev per-group failure
  `8G/(441u) <= 1/4` iff `416 <= 249u`; Hoeffding median failure
  `exp(-G/8) <= 2^{-(u+2)}` since `G/8 - (7/10)(u+2) = (2u+9)/40 > 0` and
  `ln 2 < 7/10` (verifier [A] bracket).
- Lag: `tau_lag <= 1/500` above the gate
  (`64/(10^7 * 18) <= 1/250000`); Bernstein denominator `< 9`; exponent
  `>= 64u/9 >= (u+10) ln 2` (`577u >= 630`); per-component `<= 2^{-(u+9)}`,
  union over 128 components `<= 2^{-(u+2)}`.
- Total `<= 3 * 2^{-(u+2)} <= 2^-u`.

The coarser form is also correct: `ceil(log2 L) + 1 <= log2 L + 2 <= 2 ln L + 2
<= 2 ln L + 2u` (using `log2 L = ln L / ln 2 <= 2 ln L`, from `ln 2 > 1/2`),
so `u + ceil(log2 L) + 1 <= 3u + 2 ln L <= 3(u + ln L)` and
`n >= 3*10^7 L(u + ln L)` implies the gate. The refutation of the old display
is exact and reproduced: `ceil(log2 18) = 5` (`2^4 < 18 <= 2^5`), gate
`= 1620000000`, `n = 1619999999`, and `ln 18 < 29/10` because
`e^{29/10} > sum_{k=0}^8 (29/10)^k/k! = 18.118... > 18` (verifier [A]), so
`n > 10^7 * 18 * (3 + 29/10) > 10^7 * 18 * (3 + ln 18)` while `Psi_2` rejects
below the gate. Lemma 2.2's `O(nL)` cost is unaffected: above the gate
`nL >= 10^7 * 18^2 * 3 > 36 * 4^9` still holds (the gate only grew).

## 3. Item 3: `E17` slips and labelling of the open parts

### 3.1 The three named slips are fixed

Rebuilt independently at `b = 22, 40, 80` (verifier [C]): both words primitive,
`S_b` has all `3b` cyclic `(L-1)`-mers distinct (so `S_b in C_506`;
`T_b in C_506` by primitivity at `h = L`, imported Lemma 1.1), cyclic
frequencies agree at every order `1..17`, `W_block = 8/(3b)`, letter gap
`3136/(675L)`, defect-pattern count variances agree exactly, pure-pattern
count-variance differences are `4/(3b)` each, `Delta_mu = 16/(3L(L-8)^2)`,
lag equality gaps `4/(3L), 8/(3L), -4/(3L)`. The three repairs:

- `G = 6u+13 = 31` at `u = 3` in Proposition 7.1 (no `G = 25` remains), and
  the ratio is now `tau_L/SD_g -> sqrt(11907000/18073) = 25.668...` (NUMERIC;
  `147/(31 * 583/81000) = 11907000/18073`, checked in verifier [C]).
- Pure-pattern `Var(T_w)` difference is now stated as
  `1/(3b(b-4)^2) = (8/(3L^3))(L/(L-8))^2` (Section 7 aggregate paragraph;
  checked: `(4/(3b))/(2b-8)^2`), not exactly `8/(3L^3)`.
- Per-letter lag split is now `Delta_{1,A,A} = Delta_{1,C,C} = 1/(3b)`, summing
  to `2/(3b) = 4/(3L)`, with the lag-1 baseline `1/b` per letter (Section 5.4;
  checked directly from the pair counts in verifier [C]).

Proposition 7.1's variance line also re-derives for this family, which resolves
the first audit's `O(L)` covariance concern: for a window `W` of `S_b`,
`sum_a count_a(W) dev_a(W) = 2 dev_A(W)^2` (only letters `A, C` occur, with
opposite deviations), so the covariance contribution to `Var(Z|W)` is
`-(1064/1125) lambda dev_A^2 in [-0.883, 0]` (using `dev_A in {-1,0,1}`), in
particular `> -1` per window; dropping the nonnegative diagonal and
`4Var(M.H)` terms gives `Var(Z) >= 2 inner_diff L(L-1) - 1 >= L^2/400` for
`L >= 102` (checked at `L = 102` with positive derivative, verifier [C]).
The upper bound `Var(Z) <= L^2/25` follows from the same decomposition:
`Var(||H||^2) <= L/5 + L^2/100`, the averaged `4Cov` term is
`-(1064/1125) lambda * 4/(3b) < 0`, `E[4Var(M.H|W)] <= (116/300) L * gap`
with `gap = 3136/(675L)` (a constant `< 2`), and
`Var(E[Z|W]) <= 2 lambda^2 * gap`; the sum is `<= L^2/25` for `L >= 102`
(checked in verifier [C]). My exact values at the tested points are
`Var(Z)/L^2 = 0.011272, 0.009302, 0.008788` (NUMERIC) at `L = 44, 80, 104` —
inside `[1/400, 1/25]` and tending to `c_2 = 583/81000`; the decomposition
itself is validated by brute-force enumeration on a length-6 window
(verifier [C]). (The first audit printed slightly different decimals,
`0.011694 / 0.009372 / 0.008820`; both sets lie in the same interval and have
the same limit, so no conclusion is affected.) The Lyapunov/CLT step is as in
the note: ratio `O(L/sqrt(m)) -> 0` with `m = Theta(L^3)`, `tau_L/SD_g -> 25.668`,
`gap/SD_g -> 0`, hence acceptance of the wrong candidate with probability
tending to `1` at the `X5(2)`-certified scale — correctly labelled a failed
approach at that scale, conditional on `N* = o(L^4)` for this `(B,L)`, not an
impossibility at the true `N*` scale.

### 3.2 Residual minor slip: `Miss` has `b+2` positions (repair recommended)

Section 5.1 still says the complementary missing arc `Miss` "has `b+1`
positions". A length-`(2b-1)` window has `2b-2` adjacency positions out of
`3b`, so `Miss` has `3b - (2b-2) = b+2` (verifier [B]). The conclusion of that
paragraph is unchanged: intersecting three defect segments requires covering
from the first segment to the third, a span of at least `2b-6` positions
(segment starts are `>= b-2` apart), and `2b-6 > b+2` for `b >= 22`; hence
`Miss` meets at most two segments and at most four doubles are deleted, as
claimed. Recommended textual repair: replace `b+1` by `b+2` in that sentence
(and the span comparison by `2b-6 > b+2`). This is the only repair this
re-audit recommends; it changes no statement. **Item 3 verdict: PASS with
repair** (this cardinal).

### 3.3 Open parts are labelled correctly

- `(GUARD)` for `L < h < 2L`: OPEN for `L >= 11857` (Section 8.1, title,
  Section 10, ledger), with the two missing steps stated exactly:
  `(E*-emptiness)` and `(MI-everywhere)` (or a new separator). Weak form
  proved for `18 <= L <= 11856` (Corollary 6.4). Strong form additionally
  needs candidate uniformity (guard3 Section 6.4 gap, labelled a
  proof-technique gap, not an impossibility). Nothing open is called proved.
- `E*`-emptiness for `L >= 11857` is labelled **conjecture**; the two-flip
  partial result (Section 5.4) is scoped to spacings in `[b-2, b+2]` with
  irregular spacings explicitly not covered. The aggregate-`9`-mer
  fluctuation scale in Section 7 is labelled **heuristic**.
- Tags 7, 8, 11 are **not** upgraded: Section 8.2 keeps their refuted full
  `(P-sound)`, home classes `H_ACAG^bal`, `R1`, `A_dag`, and gives only the
  conditional table at `5 max(C_0^{slice}, C_0^g)` (tag 7/8: `25 * 2^40 =
  27487790694400`; tag 11: `1.5 * 10^14` — arithmetic rechecked in verifier
  [F]). `U_aud'''` and `C = 2^4149` are unchanged (`125 * 5 * 2^40 < 2^4148`,
  verifier [F]). Even conditionally, `X10'` is not discharged (home classes
  do not cover `H_10 = {S : |S| = L}`), as stated.

## 4. Item 4: shipped verifier reproduction and merges

**Shipped verifier.** Running the shipped
`verify_506_full_read_bl_guard4.py` at `e35297af` exits `0`, prints `74 [ok]`
lines over 80 lines, and matches the recorded block in Section 9 of the
repaired note **exactly** (string-for-string, including the final
`OK: all guard4 checks passed`). Caveat (minor, verifier quality only): a few
`[C]` asserts are opaque encodings of the intended inequalities (e.g. the
median-failure line asserts `4*3+18 > 0`, the numerator of
`(2u+9)/40 > 0` at `u = 3` rather than the coefficient form), and the `ln 2`
printout rounds both endpoints to `0.693147` at 6 decimals (the underlying
`Fraction` bracket assert against `(0.693147, 0.693148)` is correct). Every
conclusion those lines name is rechecked directly, with the actual
coefficient inequalities, in my verifier [A]-[F], so this does not affect any
verdict.

**Merges into the newest `origin/optimal-noisy` (`5c8fc132`).** All tested
with `git merge-tree --write-tree` (exit `0`, clean):

- pairwise into `optimal-noisy`: guard4 (`ff0e24e2`) tree `1f0bf442...`,
  g4audit (`456ceb67`) tree `4f229eff...`, g4fix (`e35297af`) tree
  `3f4c36f8...`;
- pairwise among the three packet branches: all clean;
- **sequential** actual merges guard4 -> g4audit -> g4fix on top of
  `origin/optimal-noisy` (test branch, since deleted): all three `ort` merges
  clean, final tree `89e84bcfedc9218e9307c6f3de05ce46acde1fda`, with the
  repaired guard4 note/verifier and the audit note/verifier all present.

Ancestry, stated precisely: g4fix is a descendant of guard4 (its two repair
commits sit on `ff0e24e2`); g4audit is **not** a descendant of guard4 — it is
based on `69d374ad` (already in `optimal-noisy`) plus its two audit commits.
The sequential merge is nevertheless clean because the audit branch adds two
new files and the fix branch updates the two guard4 files.

**Merge commits.** In the branch-unique ranges against the target,
`origin/optimal-noisy..guard4`, `..g4audit` and `..g4fix` each contain **0**
merge commits (with 2, 2 and 4 unique commits respectively). For completeness:
the literal range `ff0e24e2..456ceb67` contains one merge, `69d374ad`
(PR #597), which is inherited from `optimal-noisy`'s own history via the audit
branch's rebased base — it is not a merge created by the audit branch (its
unique range above has none). All six packet commits (`fac4fe72`, `ff0e24e2`,
`e9896e24`, `456ceb67`, `140911e4`, `e35297af`) are signed (`%G? = U`, author
Otto Jung). **Item 4 verdict: PASS.**

## 5. Recorded output (independent verifier)

`python3 docs/research/verify_506_full_read_bl_guard4_reaudit.py` (about 3 s):

```
== [A] channel, inverse, noise moments, log brackets ==
[ok] K inverse by own Gauss-Jordan: M=59/56 diag, -1/56 off; K M = I
[ok] lambda=14/15, lambda^2=196/225, lambda^2/2=98/225
[ok] per clean letter: E||eta||^2=29/300, E||eta||^4=15737/90000<=1/5, tr C=29/300
[ok] third moments E[eta_a||eta||^2]: -133/1500 (a=s), 133/4500 (a!=s); 4*(difference)= -532/1125 (asserted below from the values)
[ok] Frobenius inners: same=137/30000, diff=2131/810000, all in [1/400,1/200]
[ok] E[M(a,Y)^2|clean] in {3307/3136, 59/3136}; max^2=(3307/3136)^2<4 (lag Var<=4)
[ok] ln2 bracket lo=0.693147181 hi=0.693147181 (NUMERIC) in (0.693147,0.693148); 1/2<ln2<7/10
[ok] e^(29/10) > partial sum (k<=8) = 18.118572 (NUMERIC) > 18, so ln18<29/10
== [B] Lemma 4.1 finite sanity (evidence only) and range boundary ==
[ok] Lemma 4.1 inequality W_block>=min(1/2,E_g/(2h))>=1/h on 6078 primitive (word,L) cases (finite evidence; proof is analytic)
[ok] boundary 225^2*11856=600210000<=24500^2=600250000<600260625=225^2*11857; Miss arc has b+2 adjacency positions (not b+1), and 2b-4>b+2
[ok] Lemma 4.2 re-derived: constant coeff 1/100+532/1125+1/(5L)<=1 and gap coeff 2+116/(300L)<=3 at L>=18, hence Var(Z)<=L^2(1+3*gap_full)
== [C] defect family: exact gaps and Var(Z) scale ==
[ok] b=22: |S|=66, |T|=44, both primitive; S has 66 distinct cyclic (L-1)-mers
[ok] b=22: cyclic frequencies agree at every order 1..17 (E17, hence E9)
[ok] b=22: W_block=4/33=8/(3b); letter gap lambda^2*W=784/7425=3136/(675L)
[ok] b=22: defect-pattern count vars agree; pure diffs 4/(3b) each; Delta_mu=1/10692=16/(3L(L-8)^2) NUMERIC=9.353e-05
[ok] b=22: lag equality gaps 1/33,2/33,-1/33 = 4/(3L),8/(3L),-4/(3L); per-letter Delta_1 A=C=1/66=1/(3b) (sum 2/(3b)=4/(3L))
[ok] b=22: pure-pattern Var(T_w) difference 1/21384=1/(3b(b-4)^2)=(8/(3L^3))(L/(L-8))^2
[ok] b=40: |S|=120, |T|=80, both primitive; S has 120 distinct cyclic (L-1)-mers
[ok] b=40: cyclic frequencies agree at every order 1..17 (E17, hence E9)
[ok] b=40: W_block=1/15=8/(3b); letter gap lambda^2*W=196/3375=3136/(675L)
[ok] b=40: defect-pattern count vars agree; pure diffs 4/(3b) each; Delta_mu=1/77760=16/(3L(L-8)^2) NUMERIC=1.286e-05
[ok] b=40: lag equality gaps 1/60,1/30,-1/60 = 4/(3L),8/(3L),-4/(3L); per-letter Delta_1 A=C=1/120=1/(3b) (sum 2/(3b)=4/(3L))
[ok] b=40: pure-pattern Var(T_w) difference 1/155520=1/(3b(b-4)^2)=(8/(3L^3))(L/(L-8))^2
[ok] b=80: |S|=240, |T|=160, both primitive; S has 240 distinct cyclic (L-1)-mers
[ok] b=80: cyclic frequencies agree at every order 1..17 (E17, hence E9)
[ok] b=80: W_block=1/30=8/(3b); letter gap lambda^2*W=98/3375=3136/(675L)
[ok] b=80: defect-pattern count vars agree; pure diffs 4/(3b) each; Delta_mu=1/693120=16/(3L(L-8)^2) NUMERIC=1.443e-06
[ok] b=80: lag equality gaps 1/120,1/60,-1/120 = 4/(3L),8/(3L),-4/(3L); per-letter Delta_1 A=C=1/240=1/(3b) (sum 2/(3b)=4/(3L))
[ok] b=80: pure-pattern Var(T_w) difference 1/1386240=1/(3b(b-4)^2)=(8/(3L^3))(L/(L-8))^2
[ok] b=22 (L=44): exact Var(Z)/L^2=0.011272 (NUMERIC) in [1/400,1/25]; mean 4Cov=-0.053499 (NUMERIC) > -1
[ok] b=40 (L=80): exact Var(Z)/L^2=0.009302 (NUMERIC) in [1/400,1/25]; mean 4Cov=-0.029424 (NUMERIC) > -1
[ok] b=52 (L=104): exact Var(Z)/L^2=0.008788 (NUMERIC) in [1/400,1/25]; mean 4Cov=-0.022634 (NUMERIC) > -1
[ok] brute-force L=6 enumeration: conditional Var(Z|W) decomposition (diag+off+4Var(M.H)+4Cov) matches exactly
[ok] Prop 7.1: G=31 at u=3; tau_L/SD_g -> sqrt(11907000/18073) (NUMERIC 25.668) > 1; variance bounds hold for L>=102 by the reductions in the reaudit note (mean covariance term > -1)
== [D] Theorem C at the implemented gate ==
[ok] old Theorem C threshold refuted: L=18,u=3,n=1619999999>=10^7*L*(3+lnL) (ln18<29/10) but n<gate=1620000000, so Psi_2 rejects
[ok] C_G=3*10^7 sufficient: gate<=10^7*L*3*(u+lnL) via ceil(log2 L)<=log2 L+1, log2 L<=2lnL (ln2>1/2), 2<=2u
[ok] Psi_9 gate at u+2: 10^7(u+lnL)>=10^6(u+2+lnL) for u>=3 (9*10^6 u>=2*10^6)
[ok] lag completeness: tau_lag<=1/500, denominator<9, exponent>=64u/9>=(u+10)ln2 (577u>=630), per-component<=2^{-(u+9)}, union 128<=2^{-(u+2)}
[ok] letter completeness: Var<=L^2/9; group failure 8G/(441u)<=1/4 (416<=249u); median exp(-G/8)<=(u+2)ln2<=2^{-(u+2)}
[ok] group size: above gate n>=10^7*L*(u+1)>=180000000*(u+1)>=2G, so m>=n/(2G)
[ok] completeness allocation: 3 components <=2^{-(u+2)} each give total <=2^-u
== [E] Theorem S routes: lag integrality scale and letter route ==
[ok] lag route threshold: 64*52500*16=53760000<=5*2^40*18, so tau_lag<1/(4L)<=|Delta|/2
[ok] lag Bernstein exponent >=5*2^40*L*u/7560000>=(u+3)ln2 (ln2<7/10), two-sided <=2^{-(u+2)}
[ok] letter (i): tau_L^2<=514500/(2^40*L)<=1/(250000L), so gap>=1/(250 sqrtL)>=2*tau_L
[ok] letter (ii): need<=2024000*G*L^3<=n since 5*2^40*u>=106260000000*(6u+13) for u>=3 (value at 3 and slope both positive)
[ok] unconditional range: gap_full>=98/(225L)>=1/(250 sqrtL) exactly for L<=11856 (boundary checked in [B]); Lemma 6.3 then applies without E_9/MI
== [F] composition bookkeeping (conditional, unchanged) ==
[ok] 125*(5*2^40)<2^4148<2^4149: U_aud''' and C=2^4149 unchanged
[ok] conditional tags: 5*max(2.4e12,5*2^40)=25*2^40=27487790694400; 5*max(3e13,5*2^40)=1.5e14 (conditional arithmetic, no upgrade)
OK: all 48 independent guard4-reaudit checks passed
```

The computations are evidence for the finite instances only, except where a
witness is the whole content of a refutation; the repair's all-parameter
statements are the proofs in its Sections 2-8, re-derived in Sections 1-3
above.

## 6. Findings

- **R1 (item 1, PASS, no repair).** Theorem S is now stated exactly: the
  off-`E_9` route carries `MI` at exponent `u+2` in precisely guard3 G1c's
  form; the `E_9` lag/letter routes are unconditional; for `18 <= L <= 11856`
  the letter route alone rejects every pair (Lemma 6.3 + Lemma 4.1), so `E*`
  is empty there and no `MI` is needed. The `L <= 11856` proof re-derives in
  full (Section 1.3).
- **R2 (item 2, PASS, no repair).** Theorem C is now displayed at the
  implemented gate `10^7 L(u + ceil(log2 L) + 1)` and is true there with the
  stated allocations; the coarser `C_G = 3*10^7` form is proved, and the old
  `10^7 L(u + ln L)` display is refuted by the exact counterexample
  `L = 18, u = 3, n = 1619999999` (reproduced independently).
- **R3 (item 3, PASS with repair).** The three named `E17` slips (`G = 31`;
  pure-pattern `Var(T_w)` difference `1/(3b(b-4)^2)`; per-letter lag split
  `1/(3b) + 1/(3b)`) are fixed and reproduce exactly; Proposition 7.1's
  variance bounds re-derive for the family (the covariance term is
  `-(1064/1125) lambda dev_A^2 > -1` per window, not `O(L)`, because
  `sum_a count_a dev_a = 2 dev_A^2` here). One residual textual slip: Section
  5.1's `Miss` has `b+2`, not `b+1`, adjacency positions — the membership
  conclusion is unchanged (`2b-6 > b+2` for `b >= 22`). Repair: change that
  cardinal (and its span comparison) in the guard4 note.
- **R4 (item 3 labelling, PASS).** `(GUARD)` for `L < h < 2L` is OPEN for
  `L >= 11857` with `(E*-emptiness)` and `(MI-everywhere)` named as the
  missing steps; the strong form's uniformity gap is labelled; tags 7/8/11
  are not upgraded; `U_aud'''` and `C = 2^4149` are unchanged; `X10'` is not
  discharged even conditionally.
- **R5 (item 4, PASS).** Shipped verifier output reproduces exactly (80 lines,
  `74 [ok]`); pairwise and sequential merges of guard4 -> g4audit -> g4fix
  into the newest `origin/optimal-noisy` (`5c8fc132`) are clean; `0` merge
  commits in each branch-unique range `origin/optimal-noisy..branch` (the one
  merge in the literal range `ff0e24e2..456ceb67` is `69d374ad`, inherited
  from `optimal-noisy`'s base history). Minor caveat: a few shipped-verifier
  `[C]` asserts are opaque encodings rather than the coefficient inequalities
  themselves; all are rechecked directly in the companion verifier here.

## Limitations

- This re-audit re-derives the guard4-internal constants, the `MI`
  transcription, Lemma 4.1/4.2/6.3 and the defect family. It does not re-prove
  the imported inputs: guard3 G1c/completeness, `X5(2)`, `X2'(c)`, guard2
  Proposition 3.2 (used only in the note's conditional combination remark),
  or the nstar-sharp Lemma 1.1 singleton-fibre fact for `T_b`.
- Lemma 4.1's proof is analytic; the 6078-case brute force in verifier [B] is
  finite evidence only and is not used as a proof step.
- Proposition 7.1's CLT step (Lyapunov ratio `-> 0`, Berry-Esseen) is the
  note's standard analytic step, rechecked at the level of its hypotheses
  (variance bounds, ratio asymptotics); no new probabilistic method is claimed.
- The unconditional range is `18 <= L <= 11856` for `Psi_2` as defined; nothing
  is claimed here for `L < 18` (guard3 Proposition 3.3's separate test),
  for `L >= 11857` off `E_9` without `MI`, for `E*` inhabitation, or for the
  strong form. No Lean, no milestone claim, no general lower bound.

## Ledger

- **Question.** Is the repaired guard4 note (`e35297af`) correct as restated:
  (1) Theorem S honest (unconditional on `E_9 \ E*`, conditional on `MI` off
  `E_9`, unconditional for `L <= 11856`) with a correct `L <= 11856` proof;
  (2) Theorem C true at the implemented gate with exact constants;
  (3) the `E17` slips fixed and the open parts (`(GUARD)`, tags 7/8/11,
  `U_aud'''`, `C = 2^4149`) labelled correctly; (4) shipped verifier output
  reproduced and guard4 -> g4audit -> g4fix cleanly mergeable into the newest
  `origin/optimal-noisy` with no merge commits in the ranges?
- **Result.** **Item 1 PASS, item 2 PASS, item 3 PASS with repair, item 4
  PASS; overall PASS with repair.** Theorem S's `MI` transcription matches
  guard3 G1c at exponent `u+2` exactly (denominators, `(u+3) ln 2`, thresholds,
  `supp_9(g)`); the `E_9` routes are unconditional; Lemma 4.1 + Lemma 6.3 prove
  `E*` empty and a weak `(GUARD)` for `18 <= L <= 11856` at `(3*10^7, 5*2^40)`.
  Theorem C at the gate `10^7 L(u + ceil(log2 L) + 1)` re-derives with all
  allocations; `C_G = 3*10^7` is proved sufficient and the old
  `10^7 L(u + ln L)` display is refuted at `L = 18, u = 3, n = 1619999999`.
  The three named `E17` slips are fixed (`G = 31`, ratio
  `sqrt(11907000/18073)`; pure-pattern difference `1/(3b(b-4)^2)`; per-letter
  split `1/(3b) + 1/(3b)`); Proposition 7.1's variance bounds re-derive
  (covariance term `-(1064/1125) lambda dev_A^2 > -1`). One textual repair
  remains: Section 5.1's `Miss` has `b+2` adjacency positions, not `b+1`
  (conclusion unchanged). `(GUARD)` open for `L >= 11857`, tags 7/8/11 not
  upgraded, `U_aud'''`/`C = 2^4149` unchanged. Shipped verifier output
  reproduces exactly; sequential merges into `5c8fc132` clean; `0` merge
  commits in each branch-unique range.
- **Epistemic class.** Independent re-audit: one exact transcription check
  against guard3 G1c, analytic re-derivation of Theorems C/S and the
  `L <= 11856` range, exact finite verification (`48 [ok]`, plus a brute-force
  decomposition check), merge testing. No new general theorem beyond what the
  repair already proves, no refutation of the guard, no lower bound.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; Definition P with
  Definition V; single-strand oriented uniform-start common-length reads;
  `N*` comparator knows `B` not `h`; audited `X5` items 1-4 and `X2'(c)`;
  guard3 G1c (conditional on `MI`) and Proposition 3.3 at their merged
  statements; `L >= 18` for `Psi_2`.
- **Evidence.** Sections 1-4; shipped verifier at `e35297af` (`74 [ok]`,
  80-line output identical to the note's recorded block);
  [verify_506_full_read_bl_guard4_reaudit.py](verify_506_full_read_bl_guard4_reaudit.py)
  (`48 [ok]`, recorded in Section 5); `git merge-tree` clean pairwise and
  sequential (final tree `89e84bcf...`) into `origin/optimal-noisy` at
  `5c8fc132`; `0` merge commits in `origin/optimal-noisy..guard4`,
  `..g4audit`, `..g4fix`.
- **Failed approaches.** None needed for the verdicts. Two candidate objections
  were investigated and discharged: (i) Proposition 7.1's `-1` covariance bound
  looks unjustified generically, but for this family
  `sum_a count_a dev_a = 2 dev_A^2 <= 2`, so the term is `> -1` per window
  (exact third moments, brute-force-validated decomposition); (ii) Lemma 4.3's
  cyclic marginals follow from `E_9` because guard3's `c_9` population
  frequencies are cyclic counts of the truth (Lemma 1.1), despite the
  "linear" estimator terminology. One audit decimal discrepancy noted and
  discharged: my exact `Var(Z)/L^2` values differ from the first audit's
  printed decimals at the third decimal; decomposition brute-validated, bounds
  and limit identical.
- **Recommended next packet.** (i) Apply the one-line `Miss` cardinal repair
  (`b+1 -> b+2`, span `2b-6 > b+2`) in the guard4 note at integration;
  (ii) decide the remaining `L >= 11857` steps: `(MI-everywhere)` off `E_9`
  (or a new separator for order-9-only disagreement) and `(E*-emptiness)`
  (extend Lemma 4.1 range via `gcd(h,L)`/defect structure, or construct a
  paired-defect inhabitant of `E*`); (iii) strong-form uniformity for
  `Psi_2`. No further re-audit of the repaired statements is needed beyond
  checking the one-line cardinal fix.
- **Branch and commit.** `research/506-s49-g4reaudit-20261212`, based on
  `origin/optimal-noisy` at `5c8fc132`; this note and its verifier are the
  only files added on the branch (signed commits, pushed to origin). Not merged.
