# Independent audit of the cross-length self-check at 5% noise (#506, milestone 2, leaf O7)

> **Repair note (2026-12-13).** The repairs R-1..R-7 recommended below were
> applied to [psound-crosslength-506.md](psound-crosslength-506.md) and
> `verify_506_psound_crosslength.py` in commit `3a21e718` on branch
> `research/506-s50-psound2fix-20261213`: R-1 deconvolved statistic
> `(K^{-1})^{tensor k}` with `G' = 2^23` (the repaired note's exact
> recomputation needs only `2^20`), Theorem D re-proved with no spread
> hypothesis; R-2 `U >= L` (the `U < L` branch is its Remark D3); R-3
> general `delta` at `C_0 = 2^63`; R-4 KEY-L consistency via
> `Dmax`/`PER-S`, factor `1/h`; R-5 exact `c2 = (3248/3600)^2/16`,
> `V_0 = L c2`; R-6 boundary `L >= 2172`; R-7 the missing `1/L`. The body
> of this audit is unchanged.

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-psound2audit-20261213`, based on
`origin/research/506-s50-psound2-20261213` at `0ad282bd` (which is based on
`origin/optimal-noisy` at `7c9a8635`). The audited object is
[psound-crosslength-506.md](psound-crosslength-506.md) together with
[verify_506_psound_crosslength.py](verify_506_psound_crosslength.py) at that
commit. The auditor wrote neither note nor verifier and did not edit the
audited branch. This is an audit of a research note: it settles no
milestone, makes no Lean claim, supplies no estimator, and proves no general
lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). No other noise rate is considered.

Companion verifier:
[`verify_506_psound_crosslength_audit.py`](verify_506_psound_crosslength_audit.py)
(standard library only; integers and `Fraction`s only; no floating point in
any decision; no code shared with the shipped verifier; 46 exact checks;
about 40 s). Recorded output is in Section 11.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the audited
note's claims; **proved here** means re-derived in this note; **imported
audited** means a named note with an independent audit at that scope;
**verified finite** means exact bounded computation, evidence for the
listed instances only; **open** is unchanged from the source notes.

## 0. Verdicts per packet item

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every statement has the right quantifiers (`h`, `B >= L`, `0 < delta <= 1/8`, truth `S`, candidate `g`; the estimator knows neither `h` nor `B`) | **PASS with repair R-2, R-3** (Section 2): `h <= B`, `B >= L`, `S in C_506`, arbitrary `g` and length-blindness are right; Theorem D omits the branch hypothesis `U >= L` (its completeness claim is false without it), and only `delta = 2^-u` is treated |
| 2 | Lemma A (gap lemma) | **PASS** (Section 3): the proof is correct; the exhaustive block reproduces (443712 comparisons) and my independent search over 2128993 comparisons finds no violation |
| 3 | Proposition B2 (the gap is not a separation) | **PASS** (Section 3): recomputed exactly |
| 4 | Proposition B3 (reads alone do not recover `h`) | **PASS** (Section 3): recomputed exactly, including `q_S = q_g` |
| 5 | Remark A2 / Lemma C (`E[P_hat(w)] = D_w(S)/h`) | **FAIL** (Section 4): the reads are substituted; `E[P_hat] = K^{tensor k}(D(S)/h)`, not `D(S)/h`. Exact counterexample: `S = AACC`, `L = 2`: `E[P_hat(AA)] = 841/3600 != 1/4` |
| 6 | Theorem D (completeness for every truth, soundness claims, read count, worst-case `O(nL)` time, constants) | **FAIL** (Sections 4-5): completeness and the soundness proof both rest on Lemma C; the exact counterexample `L = 2`, `B = 4`, `S = g = AACC` violates the completeness bullet in the theorem's whole `n` range. Read count, runtime and the constant arithmetic are separately right |
| 7 | Theorem F (KEY-L analogue identity and integrality) | **PASS** for the identity/integrality (Section 6); the "Consistency with KEY-L" paragraph is **FAIL** (wrong pairing argument, wrong factor `L/h^2`; repair R-4) |
| 8 | Proposition E (pair-count variance `Omega(L^2)`) | **PASS with repair R-5** (Section 7): the conclusion is true, but the displayed `Var(P_hat) >= L/(100n)` is impossible, `Delta` is miscomputed, and the verifier's `V_0 = 3L/20` is neither the note's `L/100` nor the exact constant |
| 9 | Proposition G (zero KEY-L instance at `|g| > L`) | **PASS** (Section 8): recomputed exactly |
| 10 | Proposition H (one quantum below the `(V)` threshold) | **PASS with repair R-6** (Section 8): the exact boundary is `L >= 2172`, not `L > 2150` |
| 11 | Section 5.1 (the necessary KL condition is met at `C N*`) | **PASS with repair R-7** (Section 9): the displayed chain drops a factor `1/L`; it gives `>= u` only for `L <= 38259913634360` |
| 12 | Section 5.3 (Hellinger exponent) | the pure inequality is exact, but its application inherits item 5 (Section 9) |
| 13 | Epistemic labels are honest | **FAIL** for `Lemma C`/`Theorem D` ("PROVED"); the other labels need the repairs above (Section 10) |
| 14 | Which gap-map leaves change status | **none** (Section 12): O7 stays OPEN; the note adds no proved check as written |

No item is a PASS on the note's main positive theorem. The gap lemma and the
two refutations (B2, B3) and the identity/integrality of Theorem F survive;
Theorem D does not.

## 1. The audited object

[psound-crosslength-506.md](psound-crosslength-506.md) continues the
recommended order of [psound-selfcheck-audit-506.md](psound-selfcheck-audit-506.md)
§11 for O7 of [m2-gap-map-506.md](m2-gap-map-506.md): (1) order-`<= 9`
recovery for `h <= B` at the `N*` scale with the `1/(h|g|)` gap, (2) a KEY-L
analogue at `|g| > L`, (3) cross-length separation and the Chernoff
conversion. It imports the benchmark and the audited inventory of its §1.3
and proves:

* Lemma A: `|D_{t,c}(S)/h - D_{t,c}(g)/m|` is `0` or at least `1/lcm(h,m)`;
* Proposition B2 (`L = 2`, `S = AACC`, `g = AAACCCAC`: equal normalised
  order-2 spectra, `h != m`) and Proposition B3 (`q_S = q_g` for the same
  pair, `S in C_506(2)`);
* Lemma C and Theorem D: the candidate-conditioned check `Psi_cross` on the
  spread slice `p_max <= 1/L`, with `G' = 2^20`, `C_0 = 2^60`;
* Proposition E: the two-run obstruction, per-read pair-count variance
  `Omega(L^2)`;
* Theorem F: `Delta Var_a = (2/(hm)) sum_t (L-t) n_t(a)` and hence
  `Delta Var_a in (2/(hm))Z`; Proposition G (a primitive zero instance) and
  Proposition H (a single quantum below `(V)`).

## 2. Quantifiers and the interface (item 1): PASS with repairs R-2, R-3

What is right. Every statement is about the #506 benchmark at
`epsilon = 1/20`, truths `S in C_506` with `h = |S| >= L` and `h <= B`,
`B >= L`, integer `u >= 3` (`delta = 2^-u <= 1/8`), and `n` at the scale
`C_0 N*(B,L,2^-u)`. `Psi_cross` receives `n, L, u`, the reads and `g`, and
never `h` or `B`; the ceiling `U` is computed from `n, L, u` only. The
candidate `g` is arbitrary with `|g| <= U`, and the union bound over
patterns makes the soundness claims uniform over read-dependent `g`
(verified by reading, not by finite search). This matches `(P-sound)` of
Definition P apart from the points below.

R-2 (Theorem D needs `U >= L`). The note's §1.2 defines `Psi_cross` as the
`k`-mer check only when `U >= L`, and otherwise as `(m = L)` followed by the
merged `Psi^sharp_u` of [psound-selfcheck-506.md](psound-selfcheck-506.md);
it says "the note proves the `U >= L` branch". Theorem D's statement,
however, does not carry `U >= L`, and its completeness bullet ("for every
candidate `g`": if `g` is a rotation of `S` then `Pr[accept] >= 1 - 2^-u`)
is asserted in both branches. In the `U < L` branch it is false for every
truth on which `Psi^sharp` is incomplete: `Psi^sharp` is complete only on
the rigid slice `h = L`, `S` R1 at width `min(9,L)` (merged note Theorem 1
and §7; its `X10'` `(P-complete)` on `H_10 \ H_R1` is exactly the open O4),
and non-R1 primitive truths exist at `h = L` (merged note §7 line for
`X10'`, alignment §5). Since `U < L` implies `B = L` and `h = L` (composition3
`X1'`(3), imported), the repair is to add `U >= L` to Theorem D, or to
restrict the `U < L` branch's completeness claim to R1 truths.

The hypothesis is not redundant: the imported bounds do not exclude
`U < L` at `n = C_0 N*`. At `B = L` the yardstick is only
`10^{-8} L(t + ln L) <= N* <= 15000 L(t + ln L)` (`X5` items 3-4), and if
`N*` were at its lower bound then at `L = 1000`, `u = 3`,
`n = C_0 10^{-8} L(u + ln L)` one has `n < G' L^3 u`, i.e. `U < L`
(verifier `[F]`; certified `ln 1000` bounds by an exact atanh series with
geometric tail). Nothing imported excludes that value of `N*`.

R-3 (general `delta`). The note works at `delta = 2^-u` only and says so in
§1.1. The scope asks for `0 < delta <= 1/8`; the standard conversion
(`ti = ceil(max(3,t))`, `2^-ti <= delta`, `ti - t < 1`, and `X2'`(c) costs at
most a factor `5`) is not stated. It is routine and would cost at most
`C_0 = 2^63`, but it is not in the note.

## 3. Lemma A, Proposition B2, Proposition B3 (items 2-4): PASS

**Lemma A** is correct: `m D_{t,c}(S) - h D_{t,c}(g)` is an integer;
if nonzero it is a nonzero multiple of `gcd(h,m)` (write `m = g m'`,
`h = g h'`), so the absolute gap is at least `gcd/(hm) = 1/lcm(h,m)`;
the upper bound `1` is `max(D/h, D'/m) <= 1`. The statement is for all
`r >= 1`, all offset tuples and all patterns, and the proof does not
use finiteness. The verifier's `[B]` count is reproduced exactly (443712);
its offsets are only `0..min(h,m,3)-1` and its `assert` style means a
violation would crash rather than print `[FAIL]`, but no false claim is
made. My independent search (binary `h,m <= 5`, `r <= 3`; ternary
`h,m <= 4`, `r <= 2`; 2128993 comparisons) finds no violation and also
checks the `gcd` refinement.

**Proposition B2** is exact: for `S = AACC` the cyclic pairs are
`AA, AC, CC, CA`, for `g = AAACCCAC` they are each exactly twice, both
words are primitive, `h = 4 != 8 = m`, the normalised order-2 spectra agree
and the order-3 spectra differ. It is a correct refutation of "the gap
alone separates" and does not contradict Lemma A (the gap is `0`).

**Proposition B3** is exact. `S = AACC` has pair multiset
`{AA, AC, CC, CA}`; every word with that multiset has length 4, and the
exhaustive DNA enumeration gives exactly the four rotations of `S` as its
length-2 spectrum fibre, so `S in C_506(2)`. Both words are primitive.
`g`'s pair law is `S`'s, so at `L = 2` the clean window laws agree and
`q_S = K^{tensor 2} p_S = q_g` (checked on all 16 read words). The
conclusion (no estimator seeing only the reads can determine `h`, hence
none can always recover the truth's global spectrum) is valid; it refutes a
recovery subgoal, not the self-check, as the note says.

Small wording points, not verdicts: "(a) in `{a in W_p}`" in §4.1 should be
"the number of `a`'s in `W_p`"; `Dmax(S,g)` in Proposition G is imported
from the guard-long note where `|g| = L`, and is used here for `|g| = 8 > L
= 2` without a definition (its natural normalised-spectrum extension gives
`0`, which is what the note means; my verifier checks it under that
definition).

## 4. Remark A2 and Lemma C (item 5): FAIL

This is the decisive finding. Remark A2 says:

> Under `q_S`, for a read offset `j` and pattern `w` of length `k <= L`,
> `Pr[Y_{j..j+k-1} = w] = D_w(S)/h` (the average start is uniform over
> `Z_h` and the clean `k`-window of `S` at `p+j` is a cyclic `k`-window).

The parenthetical ignores the substitution: `Y` is the **noisy** read. With
`p^k_S(u) = D_u(S)/h` the clean `k`-window law,

    Pr[Y_{j..j+k-1} = w] = (K^{tensor k} p^k_S)(w),

not `p^k_S(w) = D_w(S)/h`. The equality `K^{tensor k} p = p` would need
`p` to be the uniform law, which it is not. Consequently `E[P_hat(w)]` is
the noisy `k`-mer probability and Lemma C's mean identity is false (its
variance inequality survives with the noisy probability in place of
`P_S`).

Exact counterexample (verifier `[E]`): `S = AACC`, `L = k = 2`, `w = AA`.
The clean pair law is uniform on `AA, AC, CC, CA`, so

    E[P_hat(AA)] = (1/4)[(19/20)^2 + (1/60)(19/20) + (1/60)^2 + (19/20)(1/60)]
                 = 841/3600 = 0.233611...,   while   D_AA(S)/h = 1/4,

a bias of `59/3600`.

Consequence for Theorem D (not merely a missing hypothesis). Take
`L = 2`, `B = 4`, `S = AACC in C_506(2)`, `g = S`, `u = 3`,
`p_max = 1/4 <= 1/L = 1/2`. Then `M = n`, `P_hat = N_AA/n`,
`Var(P_hat) = P(1-P)/n <= 1/n`, and for `n >= 2^36` one has `U >= 3`, hence
`tau = 1/(8U^2) <= 1/72` and

    Pr[|P_hat - 1/4| <= tau] <= Pr[|P_hat - 841/3600| >= 1/400]
                              <= 160000/n <= 1/8 = 2^-3,

by Chebyshev, while Theorem D claims `Pr[accept] >= 1 - 2^-3 = 7/8`. Since
`N*(4,2,2^-3) >= 10^{-8}*2*(3+ln 2) > 6*10^{-8}`, the theorem's range
`n >= C_0 N* > 2^36` lies inside that region, so the completeness bullet is
false for every `n` in its range. (The check also requires all 16 patterns;
one failing pattern suffices.)

Exact repair R-1 (deconvolve, as the merged `V` front end does). Replace the
raw frequency by `P_hat_dec := (K^{-1})^{tensor k} P_hat`. Then
`E[P_hat_dec] = p^k_S(w) = D_w(S)/h`, and since
`K^{-1} = (15/14) I - (1/56) J` has maximum absolute column sum `31/28`
(checked exactly), `Var(P_hat_dec(w)) <= (31/28)^{2k} max_u Var(P_hat(u))
<= (31/28)^18/(nL) < 7/(nL)` on the spread slice. The Bernstein argument of
Theorem D then goes through with `G' = 2^23` in place of `2^20` (`(31/28)^18
< 7`, checked exactly), the separation step
`|P_S(w) - P_g(w)| >= 1/(hm) >= 1/U^2` is unchanged, and the inversion costs
`O(k 4^k) = O(1)`. Section 5.3's Hellinger paragraph must be redone for the
deconvolved statistic. This repair is not carried out or verified here; the
note as written is false.

## 5. Theorem D (item 6): FAIL

Independently of Section 4:

* **Completeness.** Refuted exactly in Section 4. Even with R-1 applied, the
  statement still needs R-2 (`U >= L`).
* **Soundness.** The spectrum-separated bullet uses
  `|P_S(w) - P_g(w)| >= 1/(hm) >= 1/(BU) >= 1/U^2`; the arithmetic is right
  (`B <= U` is derived from `X5(2)` and `C_0 c_B >= G'` for `B > L`, and
  `B = L <= U`; `h <= B`, `m <= U`). The rigid-slice bullet is right: on
  the concentration event acceptance forces `|D_w(S) - D_w(g)| < 1` for
  every `w`, hence equal `k`-spectra, and R1 gives `g in [S]`. But both
  rest on the concentration event around the **wrong mean** (Lemma C), so
  the soundness proof is invalid as written; after R-1 it can be re-derived.
  Note that a wrong `g` with the same noisy `k`-marginal as the truth is not
  separated by this statistic at all - that is the note's own open item.
* **Read count.** `n >= C_0 N*` with `C_0 = 2^60`: correct as a constant
  multiple.
* **Worst-case time.** Counting all `k`-mers is `O(nL)`; comparing `4^k =
  O(1)` patterns is `O(1)`; computing `D_w(g)` is one `O(m)` scan and
  `m <= U <= (nL/(G'u))^{1/4} <= nL`; the header is `O(1)`. `O(nL)` for
  `n >= 1`, correct (with the deconvolution it stays `O(nL)`).
* **Constants.** `C_0 c_B >= G'`, `G'u/192 >= (u+19) ln 2`,
  `G'u/8704 >= (u+17) ln 2` at `u = 3`, `2 tau < 1/U^2`, `L(L-1)+L = L^2`,
  `1/(BU) >= 1/U^2` for `B <= U`: all recomputed exactly and correct
  (they are block `[F]`). They are correct for the proof as written; the
  proof is what fails.

## 6. Theorem F and the KEY-L consistency paragraph (item 7)

**Theorem F: PASS.** The identity

    Var_t^S(C_a) - Var_t^g(C_a) = (2/(hm)) sum_{t=1}^{L-1} (L-t) n_t(a),
    n_t(a) = m C_S(t;a,a) - h C_g(t;a,a)

is correct: `sum_p C_a(p)^2 = L h c_a + 2 sum_t (L-t) C_S(t;a,a)` (the
diagonal gives `L h c_a`, the off-diagonal pairs give both signs of each
distance `t`, and `C_S(-t) = C_S(t)` on the diagonal), the mean-square terms
`L^2 c_a^2` cancel because `p(S) = p(g)`, and `n_t(a) in Z` gives
`Delta Var_a in (2/(hm))Z`. My independent grid (binary `h,m <= 6`, equal
letter counts, all `L <= min(h,m)`, 14296 instances - the shipped count is
reproduced) confirms it and the quantum `|Delta Var| >= 2/(hm)`.

**"Consistency with KEY-L": FAIL (repair R-4).** The paragraph says
"when `m = L`, cyclic symmetry of `g` gives `n_{L-t} = n_t`". It does not:
`n_{L-t} = L C_S(L-t) - h C_g(L-t)` and only the `g` term is symmetric.
Exact counterexample: `S = AAACCC`, `g = AACC`, `L = 4`, `a = A`:
`n_1 = 2`, `n_3 = -6`, and `p` is equal. What makes the pairing true is the
KEY-L hypothesis: under `Dmax < 1/(2h)`, Lemma PER-S of
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §5 gives
`C_S(L-t) = C_S(t)^T`, hence `n_{L-t} = n_t` on the diagonal (I found no
counterexample to the pairing among all binary instances with
`Dmax < 1/(2h)`, `h <= 10`). Also the factor is wrong: from
`(2/(hL))(L/2) = 1/h`, the identity reads `Delta Var = (1/h) sum_t n_t`
(and with `sum_t n_t = L E_a` this is KEY-L's `Delta Var = (L/h) E_a`),
not `(L/h^2) sum_t n_t`. Exact counterexample: `h = 10`, `L = 6`,
`S = AAACACCACC`, `g = AACACC`, `a = A`, `Dmax < 1/(2h)`: `Delta Var = 3/5 =
(1/h) sum n_t` but `(L/h^2) sum n_t = 9/25`.

## 7. Proposition E (item 8): PASS with repair R-5

The conclusion is true: for the two-run truth `S = A^m C^{m+1}` (primitive and
in `C_506` by `(OB)`) the per-read AA-pair count `X` has
`Var(X) = Omega(L^2)` and no absolute `G'` closes the Bernstein argument
uniformly in `L`. The displayed proof has three exact errors:

1. `Var(P_hat) >= L/(100n)` is impossible: always
   `Var(P_hat) = Var(X)/(n(L-1)^2) <= 1/(4n)`, so the claim fails for
   `L > 25`. What is true is `sigma^2 := n Var(P_hat) >= c2`.
2. `Delta = (L-1)((19/20)^2 - (1/60)^2) = (L-1)*3248/3600`; the note writes
   `3249/3600`, forgetting `(1/60)^2`.
3. With `c2 = (3248/3600)^2/16` and `U` maximal (`G'(U+1)^4 u > nL`,
   `(U+1)^4 <= 16 U^4` for `U >= 1`), the exact exponent bound is
   `E <= n/(128 U^4 c2) < G'u/(8 c2 L)`, not `G'u/(64(2V_0+1))` with
   `V_0 = L/100` (the note silently takes `(U+1)^4/U^4 = 1`; keeping the
   factor `16` and `V_0 = L sigma^2 >= L/100` gives `E <= G'u/(8V_0)`,
   and with the exact `c2`, `E <= 1.843` at `L = 2^22`, `u = 3`, which is
   below `8*(69/100) < (u+5) ln 2`; the required `G'` is `3.15*10^6 >
   2^20`).

The repair: state `sigma^2 >= c2`, define `V_0 = L sigma^2`, and quote the
bound with the `(U+1)^4/U^4 <= 16` factor; the verifier's `V_0` should be
`L*c2` (the shipped `3L/20` matches neither the note's `L/100` nor `c2`).

## 8. Propositions G and H (items 9-10)

**Proposition G: PASS.** For `S = AACC` and `g = AAACCCAC` at `L = 2`, both
primitive with equal letter frequencies, the exact window-count variances
are `1/2` for `A` and `C` (and `0` for `G, T`) on both sides, so
`Delta Var_a = 0` for every `a`; the normalised pair spectra agree, so the
failure is not a large lag gap (under the natural extension of `Dmax`; the
note does not define it for `|g| != L`). The contrast with KEY-L is right:
KEY-L's pairing `t <-> L-t` is available only because `g` has length `L`.

**Proposition H: PASS with repair R-6.** The arithmetic is right
(`tau_V^2 = (9/5)L^3(u+2)/n`, `(u+2)/u <= 5/3`,
`4 lambda^4 C_0 c_B/(3 L^4)`) but the boundary is not `L > 2150`: the first
`L` with the ratio below `1` is `2172` (exact: the ratio is
`1.03985...` at `L = 2150` and `1.00020...` at `L = 2171`). Repair: replace
`2150` by `2171` in §4.3 and in the verdict table (or state the exact
comparison).

## 9. Section 5 (item 11): PASS with repair R-7

Section 5.1: `n KL >= C_0 c_B B^4 u/L * 2 lambda^2/(h^2 m^2) >=
C_0 c_B 2 lambda^2 u / L`. The note's displayed
`n KL >= C_0 c_B 2 lambda^2 u >= u` drops the factor `1/L`. The conclusion
`>= u` holds for `L <= C_0 c_B 2 lambda^2 = 38259913634360.5...`
(about `3.83*10^13`), not uniformly. The rest of Section 5 is honest: a KL
lower bound does not bound Chernoff information, the balanced-second-moment
conversion hypothesis is not established (imported audit), and the direct
Hellinger chain of §5.3 is the same computation as Theorem D - exact as an
inequality about Bernoulli laws, but applied to the wrong statistic
(Section 4).

## 10. Epistemic labels (item 13)

* "PROVED here" for Lemma C and Theorem D is not honest: both are false as
  stated (Sections 4-5). They should be marked refuted/needing R-1.
* Lemma A, B2, B3, F, G are correctly labelled (F with the R-4 caveat on
  its consistency paragraph).
* Proposition E is labelled PROVED but its displayed chain is wrong;
  the conclusion needs R-5.
* Proposition H's "L > 2150" needs R-6.
* The status line ("unaudited") and the absence of milestone/lower-bound
  claims are honest.

## 11. My verifier and its output

`verify_506_psound_crosslength_audit.py` is written from scratch (no shared
code), uses only integers and `Fraction`s, and checks 46 exact items:
Lemma A on an independent search; the B2/B3 examples; the Lemma C
counterexample and the Chebyshev consequence; the Theorem D constants that
are right and the missing `U >= L`; Proposition E (exact variances, the
impossible `L/(100n)`, the exact `c2`, the corrected obstruction at
`L = 2^22`); Proposition H's boundary; §5.1's missing factor; Theorem F's
grid and both consistency counterexamples; Proposition G; and the
deconvolution repair constants.

```
== [A] ln 2 bracket by the alternating harmonic series (independent method) ==
[ok] [A] 69/100 < ln 2 < 7/10 (S_2001 <= ln2 <= S_2000)
== [B] Lemma A: |D/h - D'/m| in {0} u [1/lcm, 1] (independent exhaustive search) ==
[ok] [B] 2128993 independent exact comparisons (binary h,m<=5 r<=3; ternary h,m<=4 r<=2), no violation
== [C] Proposition B2: normalised order-2 spectra do not separate lengths ==
[ok] [C] |S| = 4 != 8 = |g|
[ok] [C] both primitive
[ok] [C] pair multiset of g is exactly twice that of S
[ok] [C] normalised order-2 spectra agree
[ok] [C] normalised order-3 spectra differ
== [D] Proposition B3: reads alone cannot recover h (S = AACC, g = AAACCCAC, L = 2) ==
[ok] [D] length-2 spectrum fibre of S over DNA words of length 4 is exactly its rotation class
[ok] [D] g is primitive and |S| != |g|
[ok] [D] q_S = q_g exactly for all 16 length-2 read words
== [E] Remark A2 / Lemma C: E[raw k-mer frequency] is the NOISY law, not D_w(S)/h ==
[ok] [E] E[P_hat(AA)] = 841/3600 (exact)
[ok] [E] D_AA(S)/h = 1/4 and the bias is 59/3600 (exact)
[ok] [E] U >= 3 at n = 2^36, L = 2 (so tau <= 1/72)
[ok] [E] Var(P_hat) = P(1-P)/n <= 1/n exactly at L = k = 2, P = 841/3600
[ok] [E] Chebyshev: Pr[accept g=S] <= 160000/n <= 1/8 at n = 2^36
[ok] [E] while Theorem D claims >= 1 - 2^-3 = 7/8: contradiction
== [F] Theorem D constants (the parts the verifier checks) ==
[ok] [F] C_0 c_B >= G'
[ok] [F] G' u/192 >= (u+19) ln 2 at u = 3 (using ln2 < 7/10)
[ok] [F] G' u/8704 >= (u+17) ln 2 at u = 3 (using ln2 < 7/10)
[ok] [F] 2 tau = 1/(4U^2) < 1/U^2
[ok] [F] L(L-1) + L = L^2
[ok] [F] B <= U implies 1/(B U) >= 1/U^2
[ok] [F] certified ln 1000 bounds
[ok] [F] at L = 1000, u = 3, n = C_0 * 10^-8 L (u + ln L) gives U < L (n < G' L^3 u)
== [G] Proposition E: the variance step is wrong, the obstruction survives ==
[ok] [G] exact Var(X) >= L^2/100 on the grid m = 2..20, L = 2..min(m,9)
[ok] [G] exact Var(X) >= L^2/30 on the smaller grid m = 2..6, L = 2..m
[ok] [G] Var(P_hat) <= 1/(4n) always, so L/(100n) fails for L > 25 (exact at L = 100)
[ok] [G] Delta = 3248/3600, not 3249/3600 (the note forgets (1/60)^2)
[ok] [G] E < G'u/(8 c2 L) at L = 2^22, u = 3 is below 8*69/100
[ok] [G] required G' at L = 2^22 exceeds 2^20
[ok] [G] shipped verifier V0 = 3L/20 differs from the note's V0 = L/100
== [H] Proposition H: the threshold L > 2150 is not exact ==
[ok] [H] first L with ratio < 1 is 2172 (not 2151)
[ok] [H] ratio > 1 at L = 2151, so '< 1 for L > 2150' is false
== [I] Section 5.1: the KL chain is missing a factor 1/L ==
[ok] [I] n KL >= C_0 c_B 2 lambda^2 u / L, so the chain needs L <= C_0 c_B 2 lambda^2
[ok] [I] C_0 c_B 2 lambda^2 < 2^46 and > 2^45 (exact threshold ~ 3.83e13)
[ok] [I] the displayed chain n KL >= C_0 c_B 2 lambda^2 u (without /L) is false for L = 2^46
== [J] Theorem F: the identity holds; the KEY-L 'consistency' pairing does not ==
[ok] [J] 14296 independent exact instances of DeltaVar = 2 sum (L-t) n_t/(hm) and the quantum
[ok] [J] the shipped verifier's instance count 14296 is reproduced
[ok] [J] counterexample to 'cyclic symmetry of g gives n_{L-t} = n_t': n_1 = 2, n_3 = -6
[ok] [J] Dmax instance: DeltaVar = (1/h) sum n_t, and (L/h^2) sum n_t is different
== [K] Proposition G: a primitive zero instance at |g| > L ==
[ok] [K] Var_t^S(C_a) = Var_t^g(C_a) for every a at L = 2 (exact)
[ok] [K] both primitive, p equal
== [L] the recommended repair: deconvolve the k-mer counts, G' = 2^23 ==
[ok] [L] K^{-1} = (15/14) I - (1/56) J reproduces K K^{-1} = I (4x4, exact)
[ok] [L] max absolute column sum of K^{-1} is 31/28
[ok] [L] variance inflation for k <= 9: (31/28)^18 < 7
[ok] [L] G' = 2^23 dominates 7 * 2^20

OK: all psound-crosslength audit checks passed
```

The shipped verifier
[verify_506_psound_crosslength.py](verify_506_psound_crosslength.py) reruns
and passes (`OK: all psound-crosslength checks passed`, 12 s). Its coverage
is real for the finite items (Lemma A search, B2/B3, Theorem F instances,
Proposition G), but it checks no part of Theorem D or of Lemma C, it
contains a tautological check (`[F] pi <= 1/L and Var <= L^2 pi gives Var <=
L` is `Fraction(1,1) >= Fraction(1,1)`), and its `[E]` uses `V_0 = 3L/20`
which matches neither the note's `L/100` nor the exact `c2`. As the note
says, it "checks no analytical proof"; that is honest, but the reader
should not take its `OK` as support for Theorem D.

## 12. What changes in the gap map (item 14)

No leaf changes status. O7/E27 remains **OPEN**: the note closes no branch
obligation, and its main positive theorem is not proved. What survives the
audit is: the exact gap lemma (Lemma A) and the statement that it is not a
separation (B2, B3), the KEY-L analogue identity/integrality (Theorem F)
with a primitive zero instance (Proposition G), the two-run variance
obstruction (Proposition E, with corrected constants) and the quantum
threshold obstruction (Proposition H, with the corrected boundary). What
remains is exactly what the merged note's §8 listed - order-`<= 9` recovery
for `h <= B` at the `N*` scale with the `1/(h|g|)` gap, a KEY-L positivity
argument at `|g| > L`, and cross-length separation/Chernoff - plus a
corrected spread-slice check (R-1) and its `U >= L` branch (R-2).
[m2-gap-map-506.md](m2-gap-map-506.md) §O7 records this without changing
E27's label.

## 13. Ledger

**Question.** Is the unmerged milestone-2 result at `0ad282bd` correct and
honest: are the quantifiers right (`h`, `B >= L`, `0 < delta <= 1/8`, truth
`S`, candidate `g`, estimator blind to `h` and `B`); are Lemma A, Theorem D
and Theorem F proved; are the finite examples and refutations B2, B3, E, G, H
exactly right; and which gap-map leaves change status?

**Result.** Lemma A, B2, B3, the Theorem F identity/integrality and
Proposition G are correct. Theorem D is not proved: its Lemma C assumes the
raw noisy `k`-mer frequency is unbiased for the clean spectrum, but the means
are `K^{tensor k}(D(S)/h)`, and the exact instance `S = g = AACC` at `L = 2`
shows the check rejects the truth with probability `>= 1 - 160000/n` in the
theorem's whole range. The statement also lacks `U >= L` and the general
`delta` conversion. Proposition E's conclusion is true but its displayed
constant chain is wrong (the exact `c2` is essential); Proposition H's
boundary is 2172, not 2150; §5.1 drops a `1/L`; Theorem F's KEY-L
consistency paragraph has a wrong pairing argument and a wrong factor. No
gap-map leaf changes status; O7 stays OPEN.

**Epistemic class.** Independent audit of a research note: the
all-parameter claims are re-derived by reading (one is refuted by an exact
counterexample), the finite claims are rechecked by an independent exact
verifier. Not Lean, no new theorem of the benchmark, no lower bound, no
milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length reads;
`N*` with a `B`-knowing comparator; Definition P with Definition V; the
imports of the audited note at their audited scopes.

**Evidence.** The re-derivations of Sections 2-9; the exact counterexamples
of Sections 4, 6, 7, 8, 9; `verify_506_psound_crosslength_audit.py` (46
exact checks) and the shipped `verify_506_psound_crosslength.py` (passes);
`verify_506_m2_gap_map.py`; `check-research-docs.py`.

**Failed approaches.** Touting the `1/(h|g|)` gap as a separation (B2) or as
a recovery of `h` (B3) - both correctly refuted by the note itself.
Comparing raw noisy `k`-mer frequencies against a clean candidate spectrum
(Lemma C/Theorem D) - this is the failure found here. Deriving `n_{L-t} =
n_t` from `g`'s symmetry alone (needs KEY-L's `Dmax`/PER-S). Using
`Var(P_hat) >= L/(100n)` (impossible) or `V_0 = L/100`/`3L/20` in the
two-run exponent. Treating the KL inventory as a Chernoff exponent (CONV).
Hoping the `(V)` threshold absorbs a single quantum (H, with a corrected
boundary).

**Recommended next packet.** (i) Redo Theorem D with the deconvolved
statistic `(K^{-1})^{tensor k} P_hat` and `G' = 2^23`, adding `U >= L` and
the `ti` conversion; re-audit the constants. (ii) Proposition E with the
exact `c2` (or an exact autocorrelation bound on `C_506` truths) as the
recorded obstruction. (iii) KEY-L positivity at `|g| > L` needs an
`Omega(L)`-quantum argument or another statistic (Proposition G rules out
the naive one).

**Branch and commit.** `research/506-s50-psound2audit-20261213`, based on
`origin/research/506-s50-psound2-20261213` at `0ad282bd`; this note and
`verify_506_psound_crosslength_audit.py` are committed on it (signed; see
branch history).
