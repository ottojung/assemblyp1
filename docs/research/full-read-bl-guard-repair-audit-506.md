# Independent audit of the strong-guard repair: Theorem OB, the variance dichotomy, Theorem SG-2L and Proposition SP (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, not the author's note.** Audited material:
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) and
[verify_506_full_read_bl_guard_repair.py](verify_506_full_read_bl_guard_repair.py) at `027ddd9f` on
`origin/research/506-s50-guardfix-20261213` (unaudited). Overall verdict: **PASS with repairs
(R-1 to R-8); no FAIL and no counterexample to a load-bearing claim.** The two-run family, the exact variance
identity, the dichotomy constants, the threshold separation and the sample-splitting constant are correct; the
`L < |S| < 2L` restoration (Theorem SG-2L) survives its repairs. Two side statements are wrong as written
(the description of `U'` and one `h >= 2L` sentence about `A^13 C^14`), and the concentration lemmas and the
completeness allocation need explicit constants and corrected bookkeeping. No new milestone completion, no
general lower bound, no other noise rate. Exactly `epsilon = 1/20`. **Update 2026-12-13:** the `h >= 2L` half audited here as open is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited PASS with repairs R-1..R-3 and verifier items V-1..V-2); with Theorem SG-2L the strong `(GUARD)` holds for all `h > L` at exactly `eps = 1/20` in the contiguous circular uniform-start read model, with `B >= |S|` in soundness and the imports at audited scopes. `X10'`'s decoder half remains separate.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case
word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite verifier:
[`verify_506_full_read_bl_guard_repair_audit.py`](verify_506_full_read_bl_guard_repair_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating
point in any decision; shares no code with the audited note's verifier; about 11 s). Recorded output is in
Section 8.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the audited note's claims; **proved here**
means re-derived in this note; **imported audited** means a named note with an independent audit at that scope;
**verified finite** means exact bounded computation, evidence for the listed instances only; **open** is
unchanged from the source notes.

## 0. Verdict table

| # | Packet item | Verdict |
|---|---|---|
| 1 | Exact variance identity `Var(X_a) = 59L/3600 + (112/3600)L p_a + (196/225)Var_t(C_a)` against the merged contiguous circular read model at `eps = 1/20` | **PASS** |
| 2 | Theorem OB: `S = A^m C^{m+1}` in `C_506(L)`, primitive, singleton own-length fibre, `D -> L^2/2`, `D/L` unbounded | **PASS with repair R-6** (the theorem is correct; the `A^13 C^14` remark "also `h >= 2L`" is false) |
| 3 | Dichotomy constants `955/3600`, `27/100` and the threshold separation | **PASS** |
| 4 | `U'` candidate-independent, `O(nL)`, no `h`/`B`; "empirical variance of `Z_i`" | **PASS with repair R-1** (the statistic is the right one; the description is false) |
| 5 | `U'` concentration at the `N*` scale, including `D` near `L/4` (Lemma VE items 3-4) | **PASS with repairs R-2, R-3** (true, but the displayed exponent and constants do not prove the stated tails) |
| 6 | Theorem SG-2L constants and what it restores | **PASS with repairs R-4, R-5, R-7, R-8** |
| 7 | Proposition SP sample splitting and constant | **PASS with repair R-7** |
| 8 | Status honesty (what is closed, what is open) | **PASS with repair R-6/R-8** |

No item is FAIL. The repaired statements are: Theorem SG-2L as stated (after R-4/R-5), Lemma VE items 3-4
(after R-2/R-3), and Proposition SP (after R-7).

## 1. The exact variance identity and the structural form of `D` (PASS)

The merged model is `noisy5Law S L y = (1/h) sum_t readChannel (1/20) (S.window L t) y` with
`K(a,a) = 19/20`, `K(a,b) = 1/60`, `lambda = 14/15`; this is the kernel-checked `noisy5Law_eq_window` of
[lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md) Section 1.

Re-derived independently. Given the clean window `W`, `X_a` is a sum of independent indicators with
`b_i = 1/60 + lambda [W_i = a]`. Hence `E[X_a|W] = L/60 + lambda C_a(W)` and
`Var(X_a|W) = sum_i b_i(1-b_i) = 59L/3600 + (112/3600) C_a(W)` (the values are `59/3600` at `W_i != a` and
`171/3600` at `W_i = a`). Since `E C_a = L p_a`, the law of total variance gives

```
Var(X_a) = 59L/3600 + (112/3600) L p_a + (196/225) Var_t(C_a),
sum_a Var(X_a) = 29L/300 + (196/225) D(S),   D(S) = sum_a Var_t(C_a).
```

The finite verifier [A] checks the identity and the `D` formula by full enumeration of the 5% channel on 1434
`(S,L)` instances: every `S` over the DNA alphabet at `L = 2,3` with `h = L..2L-1`, plus ten selected
4-letter words at `L = 4`. The audited note's own `[E]` checks 74 instances. The identity holds as an
identity, not an approximation.

Proposition 1.3 (`D = sum_a [L p_a(1-p_a) + 2 sum_{k=1}^{L-1}(L-k) r_k(a)]`) is a correct expansion of
`Var_t(C_a)` into cyclic autocorrelations: `r_0(a) = p_a(1-p_a)` and `r_{-k} = r_k`.

## 2. Theorem OB (PASS; repair R-6 on its corollary)

**Re-derived.** Let `S = A^m C^{m+1}`, `h = 2m+1`, `m >= L`. The proof is correct, with two details worth
recording.

- *Primitivity.* A rotation fixing `S` maps the unique `A`-run (a proper arc) to itself, hence is the identity;
  the displayed `gcd(m,m+1)` argument reaches the same conclusion.
- *Singleton fibre.* Let `X` be a length-`h` word with the same multiset of cyclic `L`-windows as `S`. Both
  `A^L` and `C^L` occur in the spectrum, so `X` contains both letters and every run of `X` is a proper arc.
  Then the multiplicity of `A^L` in `X` is `sum over A-runs r of max(r-L+1,0)`; it equals `m-L+1` only if
  there is exactly one `A`-run of length `>= L` (two would give at most `m-2(L-1) < m-L+1`) and it carries all
  `m` `A`'s. The single `A^{L-1}C` and `C^{L-1}A` occurrences force every other run to have length `<= L-2`.
  An extra `A`-run of length `s <= L-2` would produce a window containing `C A^s C`; no length-`L` window of
  `S` contains that pattern, since crossing from a `C` to the next `C` through `A` needs the whole `m`-run,
  `m+2 > L`. Hence `X` has one `A`-run and one `C`-run of lengths `m`, `m+1`: `X` is a rotation of `S`. The
  case `X` all-`A` or all-`C` cannot occur, since both `A^L` and `C^L` occur in the spectrum (the audited
  proof does not say this, but its run-multiplicity formula needs it).
- *Limit.* With counts `L` (mult `m-L+1`), `0` (mult `m-L+2`), `j` (mult 2), `1 <= j <= L-1`, one gets
  `sum C_A = Lm`, `sum C_A^2 = L^2(m-L+1) + L(L-1)(2L-1)/3`, hence
  `Var_t(C_A) = (1/h)[L^2(m-L+1) + L(L-1)(2L-1)/3] - (Lm/h)^2 -> L^2/4` and `D = 2 Var_t(C_A) -> L^2/2`.
  The family has `p_A -> 1/2`, so even a bound tied to the most frequent letter fails.

The verifier [B] enumerates the fibre exhaustively for 18 two-run instances (`L = 2..5`, `h <= 15`), checks the
multiplicities, the exact formula, `D <= L^2/2`, the decreasing gap `L^2/2 - D < 1/100` at `m = 10000L`, and
the alphabet reduction on the `h = 5` instance. Theorem OB's conclusion `D/L` unbounded on `C_506` is correct.

**Repair R-6 (factual).** Corollary OB' says of `S = A^13 C^14`, `L = 18`: "This instance also lies in the
regime `h >= 2L`." It does not: `h = 27 < 36 = 2L`. The statement is contradicted by the same note's own
Section 5.1 and by the Lean audit Section 6 ("block27 alone is `h = 27 < 2L` and does not refute part 4").
Exact repair: delete the sentence, or replace it by "This instance lies in `L < h < 2L`; the `h = 2L` witness
is `S = A^18 C^18`, `Var_t(C_A) = 163/6`, `Var(X_A) = 130897/5400 > 243/50`." The verifier [H] checks
`h = 27 < 2L = 36` and the `A^18 C^18` values.

## 3. The dichotomy constants (PASS)

Recomputed exactly:

```
171/3600 + (196/225)(1/4) = 955/3600 <= 972/3600 = 27/100,
E[U'] at D = L/4: 29L/300 + 49L/225 = Theta + 49L/450,   Theta = 29L/300 + 49L/450,
E[U'] at h = L:  29L/300 = Theta - 49L/450.
```

So the threshold sits exactly halfway, with a margin of `49L/450` on both sides; the margin for
`D = L/4 + d` is `49L/450 + (196/225)d`, so the case `D` near `L/4` is not degenerate. Lemma CV_cond is
correct: `D <= L/4` gives `Var_t(C_a) <= D <= L/4` for every `a`, hence
`Var(X_a) <= 171L/3600 + (49/225)L = 955L/3600 <= 27L/100`. The verifier [C] checks all of these.

## 4. The statistic `U'` and its concentration (PASS with repairs R-1, R-2, R-3)

**Candidate independence, computability, length blindness (PASS).** `U' = (1/(n-1)) sum_i sum_a
(X_{i,a} - Xbar_a)^2 = (n/(n-1))(V - W)` with `V = (1/n) sum_i sum_a X_{i,a}^2` and `W = sum_a Xbar_a^2` is a
function of the reads and `L` only, uses neither `h` nor `B`, and is computed in one `O(nL)` pass over the
reads (per-read letter counts and sums of squares) with `O(1)` extra comparisons on `O(log(nL))`-bit words.
`E[U'] = sum_a Var(X_a)` is the unbiased sample-variance identity.

**Repair R-1 (factual).** "It is the unbiased empirical variance of the scalar sequence `Z_i =
sum_a X_{i,a}^2`" is false. `U'` is the sum over letters of the per-coordinate sample variances (the trace of
the empirical covariance of the count vector), not the sample variance of `Z_i`. Exact counterexample
(verifier [E]): with two reads `AA`, `CC` at `L = 2`, `U' = 4` while the sample variance of `Z = (4,4)` is
`0`. Exact repair: replace the sentence by "`U' = sum_a (1/(n-1)) sum_i (X_{i,a} - Xbar_a)^2` is the sum of the
per-letter unbiased sample variances; it is not the sample variance of `Z_i`." The concentration proof below
already uses only the `V, W` form, so nothing else changes.

**Lemma VE items 1-2 (PASS).** `E[U'] = 29L/300 + (196/225)D`; at `h = L`, `D = 0`; at `D > L/4`, the
expectation is `> Theta + 49L/450`. All exact.

**Repair R-2 (Lemma VE item 3).** The argument sets `t = 49L/900`, notes `E U' - Theta > 49L/450 = 2t`, but
then checks the exponent only at deviation `t`. At `t` the exponent gives
`Pr[|U'-EU'| >= t] <= 4*2^{-(u+2)} = 2^-u`, not `2^{-(u+2)}`. The claim is true because the exponent at `2t`
is four times the checked one. Exact repair: after the exponent line, insert "at the required deviation
`2t` the exponent is `4` times this, so the failure probability is
`4 exp(-4 n t^2/(128 L^4)) = 4 exp(-n t^2/(32 L^4)) <= 4*2^{-4(u+2)} <= 2^{-(u+2)}` for `u >= 3`." The
verifier [D] checks `4*coef*u >= (u+2) ln 2` and `4*2^{-4(u+2)} <= 2^{-(u+2)}` for `u = 3..59`. (For Theorem
SG-2L only `2^-u` is needed, so even the unrepaired line would suffice there; the repair keeps the stated
lemma.)

**Repair R-3 (Lemma VE item 4).** The proof says "for an absolute `C`" and "for an absolute `c > 0`" and does
not produce them; it also uses `2L^2/n` for the bounded difference of `W` and `O(L)` for the range of the
linear term. Exact repairs, all checked in [D]:

- `Var(Z_i) <= (3/2) L^3`. With `Z = L + 2 sum_{i<j} h_{ij}`, `h_{ij} = [y_i = y_j]`:
  `Var(sum h) = sum_{P,Q} Cov(h_P,h_Q)`, zero for disjoint pairs, `<= C(L,2)/4` for `P = Q`, and
  `<= (1/4) * 6 C(L,3)` for the ordered pairs sharing one index; hence
  `Var(Z) <= 4(C(L,2)/4 + (6/4)C(L,3)) <= L^2/2 + L^3 <= (3/2)L^3`.
- The bounded difference of `W` is at most `2L^2/n + 4L^2/n^2 <= 4L^2/n` for `n >= 2`, not `2L^2/n`.
- The linear term `2 sum_a m_a e_a` is an average of `T_i = sum_a m_a X_{i,a}`, `T_i in [0,L^2]` (range
  `O(L^2)`, not `O(L)`), with `Var(T_i) = L Var(m_Y) <= L E[m_Y^2] <= L^3` because `m_a <= L` and
  `sum_a p_a m_a <= L`.
- `E[sum_a e_a^2] = (1/n) sum_a Var(X_a) = 29L/(300n)` at `h = L`, so dropping the non-negative
  `sum e_a^2` in the upper tail shifts the mean by at most `29L/(300(n-1)) < t/2` at `n >= 2^29 L(u+ln L)`;
  apply the tail at `t/2`.

With these constants the Bernstein exponents (deviation `t/2 = 49L/1800`) are at least
`80564191232/611175 * (u + ln L) > 131818 (u + ln L)` for the `V` term and
`80564191232/408675 * (u + ln L) > 197135 (u + ln L)` for the linear term; both exceed `(u+4) ln 2` with an
enormous margin at every `u >= 3`. So item 4 is true, but as written it is not proved; R-3 supplies the
constants.

## 5. Theorem SG-2L: constants and what it restores (PASS with repairs R-4, R-5, R-7, R-8)

**The two branches.** If `D(S) > L/4`, item 3 rejects every candidate (the conjunct is candidate-independent),
so the strong soundness failure is at most `2^{-(u+2)} <= 2^-u`. If `D(S) <= L/4`, Lemma CV_cond substitutes
for Lemma CV in every place the strong note uses it: Proposition CONC `(UM)` and the `corr_j` term of `(Q)`
both need only `Var(X_a/L) <= 27/(100L)`, and the completeness `(UM)` line needs the same at `h = L`
(where `D = 0`). Lemma SPLIT is deterministic, and `(BND)` uses `(I-BND)`; neither touches Lemma CV.
The `n` condition of item 3, `n >= 2^200 L^3 u/52500`, follows from `n >= 2^200 N*(B,L,2^-u)` and
`N* >= B^4 u/(52500 L)` with `B >= h > L`. The general-`delta` conversion is `25*2^200 <= 2^205` and
`32t >= ceil(t)+2` for `t >= 3`. So the theorem's conclusion is correct.

**Repair R-4 (completeness allocation).** The displayed allocation is not the one the test uses.
`(V)` runs at `u+2` (Section 3 of the strong note and the repair's own test definition), so its failure is
`2^{-(u+2)}`, not `2^{-(u+3)}`; and the displayed `(UM)` exponent `(u+5) ln 2` gives per-letter
`2*2^{-(u+5)}` and four-letter union `2^{-(u+2)}`, not `2^{-(u+3)}`. Exact repair: the consistent allocation is
`(V) 2^{-(u+2)} + (UM) 2^{-(u+2)} + (BND) 2^{-(u+3)} + (Q) 2^{-(u+3)} + (U') 2^{-(u+4)} = (13/16) 2^-u <= 2^-u`
(the `L <= 17` branch is `(V) 2^{-(u+2)} + (S) 2^{-(u+34)} + (U') 2^{-(u+4)} <= 2^-u`). Alternatively run `(V)`
at `u+3` and cite the true `(UM)` exponent `(19200/41)(u+3) >= (u+6) ln 2`; then
`8 exp(-(19200/41)(u+3)) <= 2^{-(u+3)}`. The verifier [F] checks `13/16 <= 1`, the `(UM)` factor `2`, the
`(V)` shift `(u+3) <= 2u` (for `u >= 3`), and the `(UM)` exponent at `u = 3..59`.

**Repair R-5 (imports).** Theorem SG-2L is said to hold "modulo the audited imports of the strong note
Section 2, with its Lemma CV replaced by Lemma CV_cond". Two of those imports are no longer usable:
`(I-VAR)` (guard2 Lemma 3.1(1), the hypergeometric `Var(C_a)`) is refuted for contiguous windows, and
`(I-VTEST)` (guard2 Proposition 3.2) now has only its completeness clause intact - its soundness proof used
Lemma 3.1(2)/(4), which are refuted at least outside the primitive class and not re-proved inside it. Exact
repair: list the imports actually used by the proof - `(I1)`, `(I7)`, `(I2)`, `(I-BND)`, `(I-UM)`,
`(I-VTEST)` *completeness only* (re-derived in [full-read-bl-guard-strong-audit-506.md](full-read-bl-guard-strong-audit-506.md)
Section 3), `(I-SMALL)`, `(I-LET1)`, `(I-LET2)`, `(I-TINY)`, `(I-MECH)`, `(I-LN2)` - and delete `(I-VAR)` and
the strong-soundness clause of `(I-VTEST)`.

**Repair R-7 (`h = 2L` and downstream scope).** The boundary `h = 2L` is not in `L < |S| < 2L`, and
`(GUARD)`'s soundness clause quantifies over all `|S| > L`. The note's Section 0 and table are careful
("the `|S| in (L,2L)` part"), but three sentences read as full restoration: "This restores ... the guard half
of `X10'`/`F12`/tags 7-8-11" (Section 0 with the qualifier), "Theorem SG, `L<h<2L` PROVED" (table), and "the
tag 7/8/11 composite `(P-sound)` can be obtained from the weak guard alone" (Section 5.2, qualified right
after). Exact repair: in each case write "the `(L,2L)` part of ...", and for the table row
"Theorem SG (`Psi_U`): `L<h<2L` PROVED for the modified test `Psi_U'` after the repairs of this audit".
Checked against the merged notes: `(I-SG)` in [x10-decoder-506.md](x10-decoder-506.md) Section 1.2 and
[x10-np1-506.md](x10-np1-506.md) Section 8 is Theorem SG for all `|S| > L`; `F12`'s `(P-sound)` uses it in
both the `|S| = L` and `|S| > L` bullets; the tag mechanism in guard2 Section 5 is conditional on the full
`(GUARD)`. So none of these is restored in full by SG-2L: `h = 2L` and `h > 2L` were open. **Update 2026-12-13:** they are now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new, audited), so the guard half is supplied for all `|S| > L`; `X10'`'s decoder half
is separate.

**Status honesty (R-8).** The note is right that `h >= 2L` was open (reduced to `{h >= 2L, D <= L/4}`) -- it is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new, independently audited) -- that
no milestone is completed, and that no general lower bound is proved. The only overstatement is the
`A^13 C^14` sentence (R-6) and the "PROVED" row without the qualification of R-7. The non-empty example
`S = A^{h-1} C` is indeed in `C_506(L)` (verifier [H] checks the singleton fibre on small instances) and has
`D = 2L(h-L)/h^2 <= L/4` already for `h >= 2L`, `L >= 2` (the note says `h >= 4L`, which is true but weaker).

## 6. Proposition SP (PASS with repair R-7)

The sample-splitting argument is correct: condition on the first half, so the branch's output `g` is fixed;
the second half is independent and iid, and Theorem GC's weak soundness at `n/2 >= 2^60 N*(B,L,2^-u)` gives
`Pr[Psi_W accepts g] <= 2^-u` for every fixed `g`. Hence `n >= 2^61 N*` and, for general `delta`,
`2^66 N*` (`2*2^60 = 2^61`, `2*2^65 = 2^66`; verifier [G]).

Two scope repairs: (i) the branch's own soundness at `n/2` would nominally cost `2 C_0^{slice}`; it is
absorbed because every slice constant is at most `3*10^13 < 2^60`, so `max(2 C_0^{slice}, 2^61) = 2^61` - the
note should say this rather than "the branch's own constants unchanged"; (ii) the `(P-sound)` claim is only
for truths with `L < |S| < 2L`, because for `h = L` the slice certificate is separate and for `h >= 2L` the
weak guard does not apply. The proposition's own statement already carries the regime; the composition
sentence should too.

## 7. What I could not break

- The two-run family really is in `C_506(L)` for every `L >= 2` and `m >= L`, and its fibre is a singleton:
  exhaustive enumeration for `L = 2..5`, `h <= 15`, agrees (18 instances), and the general argument is
  complete.
- The variance identity and `D` formula are exact identities; 1434 instances agree by independent
  enumeration.
- The threshold separation is exact with margin `49L/450` on both sides; the `D` near `L/4` case is covered.
- `U'` is candidate-independent and `O(nL)`; the `D > L/4` branch rejects every candidate uniformly.
- The `L < |S| < 2L`, `D <= L/4` branch is the historical proof with `CV_cond` in place of `CV`; every use of
  `CV` in the strong note is one of the three lines listed, and no other constant changes.

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard_repair_audit.py` (standard library and
`fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any
decision; shares no code with the audited note's verifier; about 11 s). It checks: [A] the exact identity, the
`D` formula and read-law normalisation on 1434 `(S,L)` instances by full channel enumeration; [B] Theorem OB
on 18 two-run instances (primitivity by distinct rotations, exhaustive singleton fibre, multiplicities,
`sum C_A = Lm`, the exact square-sum formula, `D <= L^2/2`), the alphabet reduction, and the decreasing gap
`L^2/2 - D < 1/100` at `m = 10000L`; [C] the dichotomy constants, the two-sided margin and the corrected
allocation `13/16 <= 1`; [D] the `U'` exponent at `2t`, the prefactor, `Var(Z) <= (3/2)L^3` for `L = 2..200`,
and the Bernstein coefficients; [E] the `U'`-versus-`Z` counterexample; [F] the Theorem SG-2L constants,
the `(UM)` factor `2`, the true `(UM)` exponent, the `(Q)` median line, the `(BND)` exponent and `16L <= 2^L`;
[G] the Proposition SP constants; [H] `A^13 C^14` has `h < 2L`, its exact values, the `A^18 C^18` witness,
`D <= L/4` for `A^{h-1}C` at `h = 2L`, its small-instance `C_506` membership, and `D = 0` at `h = L`;
[I] `C_506(18)` membership of `A^13 C^14` by the successor permutation.

Recorded output 2026-12-13:

```
== [A] exact variance identity and D formula (independent enumeration) ==
[ok] [A] identity, D formula and normalisation on 1434 (S,L) instances
== [B] Theorem OB: primitivity, singleton fibre, exact D ==
[ok] [B] 18 two-run instances: primitive, singleton fibre, D formula, D<=L^2/2
[ok] [B] no word with G/T shares the spectrum (h = 5 instance of the alphabet argument)
[ok] [B] L=2..8: L^2/2 - D strictly decreases and is < 1/100 at m = 10000L
== [C] dichotomy constants and the corrected allocation ==
[ok] [C] 171/3600 + (196/225)(1/4) = 955/3600
[ok] [C] 955/3600 <= 27/100
[ok] [C] E[U'] at D=L/4 is Theta + 49L/450
[ok] [C] E[U'] at h=L is Theta - 49L/450
[ok] [C] the note's total 5*2^-(u+3) <= 2^-u
[ok] [C] consistent allocation 13/16 * 2^-u <= 2^-u
[ok] [C] L<=17 branch: 2^{-(u+2)} + 2^{-(u+4)} <= 2^-u
== [D] Lemma VE concentration algebra ==
[ok] [D] soundness exponent coefficient at L=18 >= 7/6
[ok] [D] (u+2)/u <= 5/3 at u=3 converts to (u+2)ln2
[ok] [D] exponent at 2t gives 4*coef*u >= (u+2)ln2 (u=3..59)
[ok] [D] prefactor: 4*2^{-4(u+2)} <= 2^{-(u+2)} (u=3..59)
[ok] [D] Var(Z) <= (3/2)L^3 from the covariance count, L=2..200
[ok] [D] V Bernstein coefficient >= (7/3)(7/10)
[ok] [D] linear-term Bernstein coefficient >= (7/3)(7/10)
== [E] U' is the sum of coordinate sample variances, not the variance of Z ==
[ok] [E] reads AA, CC at L=2: U' = 4
[ok] [E] the same reads: empirical variance of Z_i is 0
[ok] [E] the two statistics differ (the note's description is wrong)
== [F] Theorem SG-2L constants ==
[ok] [F] 2^28 * 25 <= 2^200
[ok] [F] 2^44 * 5^17 <= 2^200
[ok] [F] 25*2^200 <= 2^205
[ok] [F] 5*2^205 <= 2^208
[ok] [F] 125*2^208 < 2^4148
[ok] [F] 2^205/25 >= 2^200
[ok] [F] 32t >= ceil(t)+2 (general-delta conversion, t=3..199)
[ok] [F] (V) at u+3 implied by 2^29 at u (u=3..199, ln L >= 0)
[ok] [F] (UM) with (u+5)ln2: four-letter union is 2^{-(u+2)}, not 2^{-(u+3)}
[ok] [F] (UM) true exponent (19200/41)(u+3) >= (u+3)ln2
[ok] [F] (UM) 8 exp(-(19200/41)(u+3)) <= 2^{-(u+3)} at u=3 (ln8 < 21/10)
[ok] [F] the same for u=3..59 (linear)
[ok] [F] (6u+25)/8 >= (u+3)ln2 (u=3..59)
[ok] [F] (64/9) >= ln2 (BND per-coordinate exponent)
[ok] [F] 16L <= 2^L for L=8..100
== [G] Proposition SP constants ==
[ok] [G] 2*2^60 = 2^61
[ok] [G] 2*2^65 = 2^66
[ok] [G] largest slice constant 3*10^13 < 2^60
== [H] the open sub-case is non-empty and A^13 C^14 has h < 2L ==
[ok] [H] A^13 C^14: h = 27 < 2L = 36 (the note's Corollary OB' sentence is false)
[ok] [H] A^13 C^14: Var_t(C_A) = 34/3
[ok] [H] A^13 C^14: D = 68/3
[ok] [H] A^13 C^14: Var(X_A) = 18787/1800
[ok] [H] A^18 C^18: Var_t(C_A) = 163/6
[ok] [H] A^18 C^18: Var(X_A) = 130897/5400 > 243/50 (the h = 2L witness)
[ok] [H] A^(h-1)C at h=2L: D = 2L(h-L)/h^2 <= L/4 for L=2..39 (h>=2L suffices)
[ok] [H] A^(h-1)C has a singleton L-spectrum fibre on 9 small instances
[ok] [H] h = L gives D = 0 for every primitive binary S, L=2..6
== [I] C_506(18) membership of A^13 C^14 by the successor permutation ==
[ok] [I] the 27 length-18 windows are distinct
[ok] [I] the successor permutation is a single 27-cycle
[ok] [I] S is a rotation of the reconstructed word
OK: all independent guard-repair audit checks passed
```

The computations are evidence for the finite instances and exact constant identities in the listed ranges;
the all-parameter statements are the propositions of the audited note as repaired above.

## 9. Limitations

- This audit checks the note's load-bearing claims and constants; it does not re-audit the imported audited
  theorems of the strong note `(I1)`, `(I2)`, `(I7)`, `(I-BND)`, `(I-UM)`, `(I-SMALL)`, `(I-LET1)`,
  `(I-LET2)`, `(I-TINY)` at their own scopes. Theorem SG-2L is as strong as those imports.
- The `h >= 2L` half of the strong guard was **OPEN** at this audit, including `h = 2L`, on the sub-case
  `D(S) <= L/4`; **update 2026-12-13:** it is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new, audited). The note's reduction is exact: `D > L/4` is rejected by `U'` for every `h > L`.
- The `X10'` guard half, the `H_R1` `F12` composite and the tag 7/8/11 `(P-sound)` were restored by SG-2L only on
  `L < |S| < 2L`; **update 2026-12-13:** the guard half is now supplied for all `|S| > L` for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (`h >= 2L`) plus Theorem SG-2L (`L < |S| < 2L`); `X10'`'s decoder half is separate.
- The `L < |S| < 2L`, `D <= L/4` branch is a proof from the historical strong note; I did not re-derive
  guard4's letter passage or e9word's EMPTY-TINY-E2, only their use under `CV_cond`.
- No lower bound, no milestone completion, no Lean claim, exactly `eps = 1/20`.

## Ledger

- **Question.** Independently audit the guard repair note (Theorem OB, the variance dichotomy and `U'`,
  Theorem SG-2L for `L < |S| < 2L`, Proposition SP) against the merged notes at exactly `eps = 1/20`, and
  find any gap before it is merged into `optimal-noisy`.
- **Result.** **PASS with repairs R-1 to R-8; no FAIL.** Theorem OB is correct (`D/L` unbounded on `C_506`,
  `D -> L^2/2`), but its `A^13 C^14` "also `h >= 2L`" sentence is false (R-6). The exact variance identity,
  the constants `955/3600 <= 27/100`, the two-sided threshold margin `49L/450`, the candidate independence and
  `O(nL)` cost of `U'`, the `L < |S| < 2L` restoration of the strong guard, and the Proposition SP constant
  `2^61`/`2^66` are correct. Repairs: `U'` is not the empirical variance of `Z_i` (R-1); Lemma VE item 3 must
  be applied at `2t` (R-2); item 4 needs explicit constants `Var(Z) <= (3/2)L^3`, `Var(T) <= L^3`,
  `4L^2/n` and the mean-shift absorption (R-3); the completeness allocation must be corrected to
  `13/16 * 2^-u` (R-4); `(I-VAR)` and `(I-VTEST)`'s soundness clause must be removed from the imports
  (R-5); the downstream restorations are only on `(L,2L)` (R-7); and the "PROVED" row should be qualified
  (R-8).
- **Epistemic class.** Independent audit: proofs re-derived, exact finite checks in the companion verifier;
  the kernel-checked refutation is cited from the merged audit, not redone. The repaired statements are my
  re-derivations, not independently audited in turn.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; the merged read model of Fact 1.1; the strong
  note's imports at their stated scopes, minus the refuted ones; `N*` as in composition3; `B >= |S|`.
- **Evidence.** Sections 1-7; the verifier in Section 8; [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md),
  [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md),
  [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md),
  [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md),
  [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md),
  [composition3-promise-506.md](composition3-promise-506.md).
- **Failed approaches.** Trying to find a counterexample to Theorem OB's singleton fibre (exhaustive search agrees), to the variance identity (exhaustive enumeration agrees), or to the threshold separation (exact algebra). Trying to make `U'` equal the empirical variance of `Z_i` (it is not), and to derive the stated `2^{-(u+2)}` item-3 tail from the exponent at `t` (needs `2t`).
- **Recommended next packet.** Close `{h >= 2L, D <= L/4}` for the strong guard: a population separation for contiguous windows that does not need `Var_t(C_a) = Omega(L)`, then re-audit guard2 Proposition 3.2 under the contiguous model. Also apply R-1 to R-8 to the repair note before merging.
- **Branch and commit.** Branch `research/506-s50-guardfixaudit-20261213`, based on
  `origin/research/506-s50-guardfix-20261213` at `027ddd9f` (which descends from `origin/optimal-noisy` at
  `13065465`). This audit note and its verifier are committed on that branch. Not merged; no GitHub post.
