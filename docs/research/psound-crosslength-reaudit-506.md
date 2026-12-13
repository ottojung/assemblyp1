# Independent re-audit of the repaired cross-length self-check at 5% noise (#506, milestone 2, leaf O7): Theorem D without spread is false; with spread restored it passes

Status: **independent re-audit**, session 50, 2026-12-13, branch
`research/506-s50-psound2reaudit-20261213`, based on
`origin/research/506-s50-psound2fix-20261213` at `ee1e49bb` merged with
`origin/optimal-noisy` at `31549252` (merge `14776111`). The audited
object is [psound-crosslength-506.md](psound-crosslength-506.md) as
repaired in `3a21e718` (Theorem D on the deconvolved statistic, no
spread hypothesis), together with
[verify_506_psound_crosslength.py](verify_506_psound_crosslength.py) at
that commit, against the earlier audit
[psound-crosslength-audit-506.md](psound-crosslength-audit-506.md). The
re-auditor wrote none of the audited note or verifier, and did not edit
the audited branch before this packet; the R-8 repairs below are applied
on this re-audit branch only. This is an audit of a research note: it
settles no milestone, makes no Lean claim, supplies no estimator, and
proves no general lower bound for the benchmark.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506; milestone 2: exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n`
iid uniform-start oriented reads of common length `L`; the estimator
gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1`, including preprocessing and output). No other noise rate is
considered.

Companion verifier:
[`verify_506_psound_crosslength_reaudit.py`](verify_506_psound_crosslength_reaudit.py)
(standard library only; integers and `Fraction`s only; no floating
point in any decision; no code shared with the shipped verifier;
52 exact checks). Recorded output is in Section 11.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the
audited note as repaired in `3a21e718`; where R-8 is applied on this
branch the verdict says so explicitly. **Proved here** means re-derived
in this note; **imported audited** means a named note with an
independent PASS audit at that scope; **verified finite** means exact
bounded computation, evidence for the listed instances only.

## 0. Verdicts per packet item

| # | Packet item | Verdict |
|---|---|---|
| 1 | Quantifiers and interface (`B >= L`, `0 < delta <= 1/8`, length-blindness, uniformity over read-dependent candidates) | **PASS with repairs** (Section 2): R-2 (`U >= L`) and R-3 (general `delta`) are correctly in `3a21e718` apart from the `2^63 = 5*2^60` equality slip (it is `>=`; `2^63 = 8*2^60`); three wording repairs (`tau` only in the `U >= L` branch; Remark D3's `Psi^sharp` constants are the merged note's `2^203`/`2^206`, not `C_0`; check `m <= U` before scanning `g`) applied on this branch |
| 2 | Lemma A (gap lemma) | **PASS** (Section 3; 280800 independent comparisons) |
| 3 | Proposition B2 (gap is not a separation) | **PASS** (Section 3) |
| 4 | Proposition B3 (reads alone do not recover `h`) | **PASS** (Section 3, including `q_S = q_g` on all 16 words and the fibre) |
| 5 | Remark A2 / Lemma C (deconvolved means, variance `(31/28)^{2k}`, range) | **PASS with repair** (Section 4): the statement is true and recomputed exactly; the proof's `lambda_max` chain is invalid as written (counterexample in Section 4) and is replaced by Minkowski on this branch; the spread corollary `Var <= 7/(nL)` is added |
| 6 | Theorem D (completeness, soundness, read count, time, constants; `U >= L` bookkeeping and Remark D3) | **FAIL as written in `3a21e718`** (Section 5): the Bernstein exponent double-counts `n` (mean variance `7/n` inserted as per-read variance), and the no-spread completeness bullet is refuted by an explicit two-run family (Paley-Zygmund, `<= 55/64 < 7/8`). **PASS with repair R-8 as restored on this branch** (spread `max_w Q_S(w) <= 1/L` restored; correct exponent `>= G'u/960` in one case; separation/rigid/union/`B <= U`/delta arithmetic then correct; time `O(nL)` with the `m <= U` pre-check). Remark D3 itself is PASS with the constant clarification of item 1 |
| 7 | Theorem F (identity/integrality; KEY-L consistency, R-4) | **PASS** (Section 6; 14296 instances, both counterexamples exact) |
| 8 | Proposition E (raw-statistic obstruction, R-5 constants) | **PASS** (Section 7; brute-force enumeration on a small grid plus exact constant recomputation; the cap/`U >= 1` clarifiers added on this branch) |
| 9 | Proposition G (zero KEY-L instance) | **PASS** (Section 8) |
| 10 | Proposition H (boundary `L >= 2172`, R-6) | **PASS** (Section 8; exact integer inequality) |
| 11 | Section 5.1 (KL chain's `1/L`, R-7) | **PASS** (Section 9) |
| 12 | Section 5.3 (Hellinger exponent, noisy factor) | **PASS with repairs** (Section 9): the inequality and the `(28/31)^k` factor are right; the maximising word must be named (triangle inequality gives some `v`, not the same `w`), the spread sentence's constant is the sqrt form on the chain as written, and "Theorem D bypasses" holds only on the spread slice |
| 13 | Epistemic labels honest | **FAIL for Theorem D in `3a21e718`** ("PROVED", no spread); PASS for Lemma A/B2/B3/F/G/E/H/5.1 as repaired; PASS with repairs for Lemma C's proof chain and Section 5.3 wording. As repaired on this branch the labels are honest again |
| 14 | Gap-map leaf O7 | **O7 stays OPEN** (Section 12): this branch updates the leaf to record the FAIL (no-spread), the PASS with spread restored, and exactly what remains; E27 keeps its label |

The headline finding for the packet question: dropping the spread
hypothesis `p_max <= 1/L` is **not** valid. With only
`Var(P_dec) <= 7/n` per word, the gap `1/(hm) >= 1/U^2` forces
`tau = Theta(1/U^2)` while `U^4 <= nL/(G'u)`, so the correct Bernstein
exponent scales like `G'u/L`, not `G'u`: a factor `L` is hidden, and
the read count at `C N*` cannot close it uniformly in `L`. (No factor
of `lcm(h,m)` is hidden: the proof's weaker `1/(hm)` bound is the safe
direction.) With spread restored, `Var(P_dec) <= 7/(nL)` supplies
exactly that factor `L`.

## 1. The audited object and branch state

[psound-crosslength-506.md](psound-crosslength-506.md) at `3a21e718`
claims: Lemma A (exact gap); Propositions B2/B3 (gap is not a
separation; reads do not determine `h`); the deconvolved
candidate-conditioned check `Psi_cross` (Remark A2, Lemma C, Theorem D:
`U >= L`, general `delta`, no spread hypothesis, `G' = 2^23`,
`C_0 = 2^60`/`2^63`); Proposition E (raw-statistic obstruction);
Theorem F with Propositions G/H (KEY-L analogue); and the Section 5
KL/Hellinger inventory. This re-audit branch starts from that state
(`ee1e49bb`, which records the `3a21e718` repairs in the audit header
and gap map) merged with current `origin/optimal-noisy`, so the
accepted notes on `optimal-noisy` (in particular
[psound-selfcheck-506.md](psound-selfcheck-506.md) Theorem 1 and
[composition3-promise-506.md](composition3-promise-506.md) `X5`/`X2'`)
are the import base. The shipped verifier at `3a21e718` reruns and
passes; as in the first audit, its `OK` covers finite instances and
downstream constant arithmetic, not the Bernstein step: block [F]
checks consequences of the displayed exponent, which is where the
error lives.

## 2. Quantifiers and the interface (item 1): PASS with repairs

R-2 and R-3 are correctly discharged in `3a21e718`: Theorem D carries
`U >= L` (Remark D3 covers `U < L` by dispatch to `Psi^sharp`, complete
only on the rigid slice), and Remark D4 converts `0 < delta <= 1/8` via
`u = ceil(t)`, `(X2'-c)` costing a factor `5`, at `C_0' = 2^63`. Two
exact slips in that conversion, both repaired on this branch:
(i) Remark D4 writes `2^63 = 5 * 2^60`; in fact `2^63 = 8 * 2^60`, and
only `2^63 >= 5 * 2^60` (all the conversion needs) holds — verifier
[F]. (ii) The shipped verifier's `[F] 2^63 >= 5 * 2^60` was already the
correct form, so no finite check was wrong. Uniformity over
read-dependent candidates via the union bound over `4^k` patterns is
right (Section 5.4), and `Psi_cross` is length-blind as defined.

Three further interface wordings, repaired on this branch:
`tau = 1/(8U^2)` is formed only in the `U >= L` branch (at `U = 0` the
dispatch branch runs and `tau` is never formed); Remark D3's
`Psi^sharp` guarantees carry the merged note's constants
(`2^203` integer `u`, `2^206` general `delta`), not this note's
`C_0 = 2^60`/`2^63`, and the remark now says so; and the time proof now
checks `m <= U` (an `O(1)` length comparison) before the `O(m)` scan
for `D_w(g)`, so an over-long candidate costs no scan (Section 5.5).

## 3. Lemma A, Proposition B2, Proposition B3 (items 2-4): PASS

Lemma A's proof is correct (nonzero numerator a multiple of
`gcd(h,m)`, gap at least `1/lcm(h,m)`, at most `1`). Independently
recomputed with doubled-word counting: 280800 comparisons (binary
`h,m <= 5`, `r <= 3`), no violation; the shipped verifier's 443712
comparisons also reproduce. Proposition B2 is exact (pair multiset of
`AAACCCAC` twice that of `AACC`, both primitive, normalised order-2
spectra equal, order-3 differ). Proposition B3 is exact: `AACC`'s
length-2 fibre over all DNA words of length 4 is its rotation class,
both words are primitive, and `q_S = q_g` on all 16 length-2 read
words (verifier [C]) — so no read-only statistic determines `h`, which
refutes the recovery subgoal and not the candidate-conditioned check.

## 4. Remark A2 and Lemma C (item 5): PASS with repair

The R-1 repair is substantively right. `E[P_hat] = K^{tensor k}(D(S)/h)`
(exact regression: `S = AACC`, `L = k = 2`, `E[P_hat(AA)] = 841/3600`,
bias `59/3600`), `K K^{-1} = I` for `K^{-1} = (15/14)I - (1/56)J`,
every row of `K^{-1}` has absolute sum `59/56 + 3/56 = 31/28`, so the
tensor row sum is `(31/28)^k`, `(31/28)^18 < 7` and `(31/28)^9 < 3`
(integer cross-multiplications, verifier [D]), and `E[P_dec] = D(S)/h`
on all 16 words in the regression instance. The variance bound
`Var(Z_1) <= (L-k+1)^2 Q_S` by termwise covariance bounds is right,
and exact `Var(X_1(w)) <= (31/28)^4` holds in the `L = k = 2` instance
by full enumeration.

The proof's justification chain is not: "`c^T Cov c <=
lambda_max(Cov) |c|_2^2 <= (max_v Var) |c|_1^2`" is false in the second
step (`lambda_max` can exceed the maximum diagonal: for
`Cov = [[1,1],[1,1]]`, `lambda_max = 2`, and with `c = (1,0)` the
claimed `2 <= 1` fails). The inequality itself is true by Minkowski's
inequality in `L^2` (`Var(sum c_v Y_v)^{1/2} <= sum |c_v| Var(Y_v)^{1/2}`),
which is what the repaired proof on this branch uses. The range bound
`(31/28)^k` via the cube is correct (the simplex only shrinks it).

What Lemma C does **not** give without spread is enough concentration
at the `C N*` scale: `Var(P_dec) <= 7/n` with `tau = 1/(8U^2)` and
`U^4 <= nL/(G'u)` leaves a factor `L` short (Section 5.1). On the
spread slice `max_v Q_S(v) <= 1/L`, the same Minkowski bound gives
`Var(P_dec) <= 7/(nL)` and per-read `Var(X_i) < 7/L`; this corollary is
now stated in Lemma C.

## 5. Theorem D (item 6): FAIL as written; PASS with repair R-8

### 5.1 The Bernstein step double-counts `n`

Theorem D's proof says `P_dec(w)` is an average of iid variables with
"variance `sigma^2 <= 7/n` and range `< 3` (Lemma C)" and applies
`Pr <= 2 exp(-n eta^2/(2 sigma^2 + M eta/3))` to get
`2 exp(-n^2/(16U^2(56U^2+n)))`. Bernstein's inequality in that form
takes `sigma^2` to be the **per-read** variance `Var(X_1)`. Lemma C
gives `Var(X_1) <= (31/28)^{2k} < 7` (no spread) — the `7/n` is the
variance of the mean `P_dec`, i.e. `Var(X_1)/n`. Substituting `7/n`
for the per-read variance double-counts `n`. Exactly: the displayed
exponent equals `n eta^2/(2*(7/n) + 2 eta)` at `eta = 1/(8U^2)`,
i.e. Bernstein with per-variable variance `7/n` and bound `M = 6`
(verifier [E], exact identity on a grid) — not `Var(X_1) <= 7`,
`M = 3` as asserted. The correct exponent is
`n eta^2/(2 Var(X_1) + eta)`, smaller by a factor of order `n` in the
Gaussian regime. Both "cases" (`n >= 56U^2`, `n <= 56U^2`) are internal
arithmetic consequences of the wrong display (verifier [E] recomputes
the case-B fraction `40841091379192947277824/68359375` exactly); with
the correct exponent and `Var(X_1) <= 7`, `U^4 <= nL/(G'u)` gives only
an exponent of order `G'u/L`, which is `< (u+19) ln 2` for large `L`
at any absolute `G'` (verifier [E]: at `L = U = 2^30`,
`n = G'L^3*3`, the correct exponent is `< 22*(7/10)` while the claimed
one is `> 22*(7/10)`). No absolute constant `G'` repairs this uniformly
in `L`: the missing factor is `L` itself. This is the same factor the
spread hypothesis supplies (`Var(X_1) <= 7/L`).

### 5.2 The no-spread completeness bullet is false (two-run family)

The flaw is not only in the proof. Fix `u = 3`, `G' = 2^23`,
`L >= 402653184` (`= 16*G'*3`), `k = 9`, `m = 2L`,
`S = A^m C^{m+1}` (so `h = 4L+1`; `S in C_506(L)` by the audited import
(OB), since `m >= L`), `B = h`, `g = S`, `w = A^9`. Choose any integer
`n >= max(C_0 N*(B,L,2^-3), G'L^3*3)`; then `n >= C_0 N*` and
`U >= L` (the value `v = L` satisfies `G'L^4*3 <= nL` and lies in the
defining interval), so every hypothesis of Theorem D as written in
`3a21e718` holds, including spread's absence.

Per-read variable `X = X_1(w)` as in Lemma C. Conditioning on the
clean start `p`, `E[X|p]` is the fraction of clean `9`-windows equal
to `A^9` in the length-`L` window at `p` (deconvolution of the
conditional noisy frequencies). It equals `1` for the `L+1` starts
with the window inside the `A`-run and `0` for the `L+2` starts with
the window inside the `C`-run; with `p_1 = (L+1)/(4L+1)`,
`p_2 = (L+2)/(4L+1)` both `>= 1/4`, minimising over the mean gives
`Var(X) >= Var(E[X|p]) >= p_1 p_2/(p_1+p_2) >= 1/16` (verifier [D]
finite grid `L = 9,10,12,20`, and [E] at `L = 402653184`).
Also `|X - E X| <= 2` (Lemma C range), so with `sigma^2 = Var(X)`,
`mu_4 = E[(X-EX)^4] <= 4 sigma^2`.

Let `root^4 = nL/(9G')` (real). The cap `n+L+1` is inactive
(`G'(n+L+1)^4*3 > nL` since `(n+L+1)^2 >= 4nL`), maximality gives
`U + 1 > root`, hence `U > root/2` (as `root >= L >= 2`), and
`U^4 <= nL/(G'*3)`. With `tau = 1/(8U^2)` and `sd_bar^2 = sigma^2/n`
the ratio `r = tau/sd_bar` satisfies
`r^2 = n tau^2/sigma^2 <= 16n/(64U^4) = n/(4U^4) <= 4G'*3/L <= 1/4`
(using `U^4 > root^4/16 = nL/(48G')`).

Fourth moment for iid centred summands:
`E[((sum)(X_i-EX))^4] = n mu_4 + 3n(n-1) sigma^4`. Paley-Zygmund for
`Z = (sum)^2` at threshold `(n tau)^2 = theta E Z` with
`theta = r^2 <= 1/4` gives
`Pr[|P_dec(w)-P_S(w)| > tau] >= (1-theta)^2 (EZ)^2/E[Z^2]
>= (9/16)/(3 + 64/n) >= 9/64` (using `mu_4 <= 4sigma^2` and
`sigma^2 >= 1/16`; the bound increases in `n`, and `n >= 64` here).
Acceptance requires `|P_dec(w)-P_S(w)| <= tau`, so
`Pr[Psi_cross accepts g = S] <= 1 - 9/64 = 55/64 < 7/8 = 1 - 2^-3`,
contradicting the completeness bullet. Hence Theorem D as written in
`3a21e718` is **false**, and its soundness bullets, whose proofs rest
on the same concentration event `E_conc`, are not proved there either.
The exact obstruction is the dropped factor: spread would give
`Var(X) <= 7/L` and per-read variance `O(1/L)`, restoring the factor
`L` in the exponent; this two-run truth has `Q_S(A^9) > 1/L`
(verifier [D] at `L = 9`, `m = 18`) and is off the spread slice.

### 5.3 The exact repair R-8 (applied on this branch)

Restore `max_w Q_S(w) <= 1/L` in Theorem D (with `k = min(9,L)`).
Then `Var(X_1) < 7/L` (Lemma C spread corollary), Bernstein with
`M = 3` has denominator `<= 14/L + 1/(8U^2) <= 15/L` (using
`U >= L`), exponent `>= nL/(960U^4) >= G'u/960`, and
`G'u/960 >= (u+19) ln 2` for all `u >= 3` (at `u = 3`:
`131072/5 >= 22*(7/10)` via `ln 2 < 7/10`; slope `G'/960 > 7/10`;
verifier [E]/[F] — `G' = 2^20` also suffices). One case; no `56U^2`
split and no `(X5-3)` in the concentration. The source note and its
verifier blocks [F]/[L] are updated accordingly on this branch.

### 5.4 What was already right (conditional on concentration)

`B <= U` for `B > L` from `(X5-2)` with `C_0/52500 >= G'` (the cap
`B <= n+L+1` argument is now written out); separation
`1/(hm) >= 1/(BU) >= 1/U^2 > 2tau`; the rigid-slice step
(`2tau < 1/h` forces equal integer `k`-spectra, then (R1)); the union
bound `2^19 * 2^{-(u+19)} = 2^-u`; and the `delta` conversion modulo
the `=` slip. All recomputed exactly (verifier [E]/[F]). These are
correct **conditional** on `E_conc`; without spread `E_conc` is not
available at the claimed probability.

### 5.5 Time bound: PASS with the pre-check repair

Counting `k`-mers is `O(nL)` (rolling code, `k <= 9` in one word);
deconvolution `O(k4^k) = O(1)` with fixed denominators (no reads);
`D_w(g)` is one `O(m)` scan **after** the `O(1)` check `m <= U`
(repair), and `m <= U <= (nL/(G'u))^{1/4} <= nL`. Computing `U` by
binary search over `[0, n+L+1]` (or a scan bounded by `U <= nL`) is
`O(nL)` on every input `n >= 1`, including undersampled inputs, where
the `U < L` dispatch runs `Psi^sharp` (worst-case `O(nL)` by the merged
note's Theorem 1). Candidates with identical consecutive `k`-gram
spectra remain unseparated — correctly stated, and unchanged by R-8.

### 5.6 Remark D3 (`U < L` branch): PASS with the constant clarification

The restated scope is right: dispatch to `Psi^sharp` (sound for every
truth, complete only on the rigid `B = L` `R1` slice), and `U >= L` is
not redundant (certified `ln 1000` bounds give `n < G'L^3u` at the
`(X5-3)` lower bound, verifier [F]; nothing imported excludes it).
The only correction is the merged note's own constants (`2^203`/
`2^206`) for that branch, now stated in Remark D3.

## 6. Theorem F and KEY-L consistency (item 7): PASS

The identity `Delta Var_a = (2/(hm)) sum_t (L-t) n_t(a)` and
integrality are correct: the diagonal `C_S(-t) = C_S(t)` pairing is
valid on the diagonal `a = b`, and equal `p` cancels the mean squares.
14296 exact instances recomputed (binary `h,m <= 6`, equal letter
counts, all `L`), quantum included. R-4 is correct as repaired:
`n_{L-t} = n_t` does not follow from `g`'s symmetry (counterexample
`S = AAACCC`, `g = AACC`, `L = 4`: `n_1 = 2`, `n_3 = -6`, outside the
`Dmax` hypothesis) and under `Dmax < 1/(2h)` via (PER-S) the factor is
`1/h` (`h = 10`, `L = 6` instance: `Delta Var = 3/5 = (1/h) sum n_t`,
not `9/25 = (L/h^2) sum n_t`), matching KEY-L's `(L/h)E_a` at
`m = L` where the `g`-window variance vanishes. Verifier [J].

## 7. Proposition E (item 8): PASS

The R-5 constants are exact: `Delta = (19/20)^2 - (1/60)^2 = 3248/3600`,
`c2 = Delta^2/16 = 41209/810000`, `V_0 = L c2`, and
`Var(X) >= (1/16)(L-1)^2 Delta^2` for `L <= m/2` — here verified by
brute-force enumeration over starts and all noisy reads (independent
of the shipped verifier's moment shortcut) on `m = 2..6`,
`L = 2..min(m,4)`, plus the shipped grid. The universal
`Var(P_hat) <= 1/(4n)` refutes the first version's `L/(100n)` for
`L > 25`. The exponent bound `151875/82418 < 8*(69/100)` at
`L = 2^22`, `u = 3`, `G' = 2^20` and the required constant
`3975390691328/1265625 > 2^20` recompute exactly (verifier [G]).
Two proof clarifiers added on this branch: the
`p_1 p_2/(p_1+p_2)` minimisation behind the `1/16`, and the cap
argument (`U >= 1` and `U < n` at the `N*` scale, so maximality
applies to `U+1`). This obstructs the raw pair statistic only; it
does not obstruct the spread-slice deconvolved check of R-8.

## 8. Propositions G and H (items 9-10): PASS

Proposition G: at `L = 2`, `S = AACC`, `g = AAACCCAC`, window-count
variances are `1/2` (`A`,`C`) and `0` (`G`,`T`) on both sides,
`Delta Var_a = 0` for every `a`, both primitive, `p` equal, and
`Dmax = 0` under the note's extended definition (verifier [K]) — a
correct refutation of KEY-L positivity at `|g| > L`.
Proposition H: the ratio is `4 lambda^4 C_0 c_B/(3L^4)`, `> 1` at
`L = 2171` and `< 1` at `L = 2172`, first crossing at `2172` by exact
integer comparison (verifier [H]). R-6 is correct.

## 9. Section 5 (items 11-12): PASS with repairs

Section 5.1: `C_0 c_B 2 lambda^2 = 16140901064495857664/421875`,
`2^45 < value < 2^46`, and the chain needs `L <= C_0 c_B 2 lambda^2`
with the restored `1/L` (verifier [I]); R-7 is correct.
Section 5.3: the Bernoulli Hellinger inequality is exact (recomputed
on a rational grid by squaring, verifier [L]); the noisy factor
`(28/31)^k` is correct as a bound at the **maximising** word `v`
(triangle inequality on `P_S - P_g = c(Q_S - Q_g)`), not necessarily at
the same `w` — wording repaired. With `p_max <= 1` the exponent bound
is below `u` at `L = 2^30` (verifier [L]); on the chain as written
(`B^2 U^2` via `(X5-2)` and `U`'s definition) the spread form is the
sqrt constant `(28/31)^18 sqrt(C_0 c_B G') u/8 >= u`, whose square is
checked; the `C_0 c_B` form needs `m <= B`. The closing claim is
repaired to: Theorem D bypasses the conversion **on the spread slice**
only.

## 10. Epistemic labels (item 13)

In `3a21e718`, "PROVED here" for Theorem D (no spread) is not honest:
the theorem is false as stated (Section 5.2). Lemma C's statement is
true but its displayed proof chain has the invalid `lambda_max` step.
Remark D4's `2^63 = 5*2^60` equality is false (the inequality it
stands for is true). Section 5.3's same-`w` phrasing and closing
no-spread sentence overclaim. Lemma A, B2, B3, Theorem F (with R-4),
Propositions E (with R-5), G, H (with R-6) and Section 5.1 (with R-7)
are correctly labelled. On this branch every one of these is repaired
in the source note, so the labels are honest for the repaired text.

## 11. My verifier and its output

`verify_506_psound_crosslength_reaudit.py` is written from scratch, uses
only integers and `Fraction`s, and checks 52 exact items: Lemma A on an
independent doubled-word search; B2/B3 including `q_S = q_g` and the
fibre; the deconvolution regression and finite variance instances; the
Bernstein double-count identity, the corrected spread exponent
`G'u/960` (with `G' = 2^20` also sufficient), the Paley-Zygmund
counterexample thresholds, and the two-run conditional-mean variance;
separation/union/delta/time arithmetic; Proposition E by brute force;
Proposition H's boundary; Section 5.1's value; Theorem F's grid and
both consistency counterexamples; Proposition G; and Section 5.3.

```
== [A] ln 2 bracket (alternating harmonic, independent method) ==
[ok] [A] harmonic400: S_400 < ln2 < S_399 straddles, and 69/100 < ln2 < 7/10
[ok] [A] atanh(1/3) bracket agrees and refines: 69/100 < ln2 < 7/10
[ok] [A] certified 69/10 < ln 1000 < 7 (8*ln2 + ln(125/32) atanh brackets)
== [B] Lemma A on binary words h,m<=5, r<=3 (doubled-word counting) ==
[ok] [B] 280800 comparisons, gap in {0} u [1/lcm,1]
== [C] S=AACC vs g=AAACCCAC at L=2: primitivity, spectra, q equality, fibre ==
[ok] [C] both primitive, lengths 4 != 8
[ok] [C] pair multiset of g is exactly twice that of S
[ok] [C] q_S(y) = q_g(y) for all 16 length-2 read words y
[ok] [C] length-2 spectrum fibre of S over DNA^4 is exactly its rotation class
== [D] deconvolution: means, row sums, variance instances, two-run conditional means ==
[ok] [D] K K^{-1} = I (4x4 exact)
[ok] [D] every row of K^{-1} has absolute sum 31/28 (59/56 + 3/56)
[ok] [D] tensor row sum (31/28)^k: integer cross-multiplications 31^18 < 7*28^18 and 31^9 < 3*28^9
[ok] [D] E[P_hat(AA)] = 841/3600 != 1/4 (bias 59/3600)
[ok] [D] E[P_dec(w)] = D_w(S)/4 for all 16 words w (unbiased)
[ok] [D] exact Var(X_1(w)) <= (31/28)^4 for all w at S=AACC, L=k=2 (finite instance of Lemma C's bound)
[ok] [D] two-run S=A^(2L)C^(2L+1), w=A^9: Var_p(E[X|p]) >= 1/16 for L=9,10,12,20
[ok] [D] two-run truth at L=9, m=18 violates spread: Q_S(A^9) > 1/9
== [E] Bernstein exponent: claimed formula double-counts n; spread repair closes ==
[ok] [E] E_claim = n*eta^2/(2*(7/n) + 2*eta) exactly on a grid (i.e. per-variable variance 7/n and M=6, not Vp<=7 and M=3)
[ok] [E] no-spread correct exponent at L=U=2^30, n=G'L^3*3 is < 22*7/10
[ok] [E] claimed exponent at the same parameters is > 22*7/10 (the gap is the flaw)
[ok] [E] spread denominator 14/L + 1/(8U^2) <= 15/L for U>=L (grid incl. 2^30)
[ok] [E] G'*3/960 >= 22*ln2_hi (u=3, using certified ln2 upper bracket)
[ok] [E] G'/960 > ln2_hi, so G'u/960 - (u+19)ln2 increases in u (holds all u>=3)
[ok] [E] G'=2^20 also suffices after repair: 2^20*3/960 >= 22*ln2_hi and 2^20/960 > ln2_hi
[ok] [E] claimed case-B constant equals the note's fraction and exceeds 22*7/10
[ok] [E] C0*cB >= G' (so B<=U derivation arithmetic is right)
[ok] [E] counterexample threshold L >= 16*G'*3 = 402653184 gives r^2 <= 1/4
[ok] [E] PZ bound (9/16)/(3+64/64) = 9/64 > 1/8, and bound increases with n
[ok] [E] at L=402653184 (m=2L): p1,p2 >= 1/4 and p1*p2/(p1+p2) >= 1/16
== [F] separation/union/delta/time arithmetic (conditional on concentration) ==
[ok] [F] 2*tau = 1/(4U^2) < 1/U^2 <= gap whenever B<=U (grid)
[ok] [F] 4^k <= 2^18 for k<=9, two tails: factor 2^19 * 2^-(u+19) = 2^-u (grid u)
[ok] [F] delta conversion constant: 2^63 >= 5 * 2^60 (the note's '= 5*2^60' is a slip; 2^63 = 8*2^60, and >= is all the conversion needs)
[ok] [F] u=ceil(t): 2^-u <= delta and 0 <= u-t <= 1 (exact grid)
[ok] [F] U>=L not forced: at L=1000,u=3 the X5(3) lower-bound n satisfies n < G' L^3 u
[ok] [F] time inequalities on a grid: (nL/(G'u)) <= (nL)^4 and n+L+1 <= 3nL
== [G] Proposition E: exact pair-count variance by full enumeration (small grid) ==
[ok] [G] brute-force Var(X) >= (1/16)(L-1)^2 Delta^2 for m=2..6, L=2..min(m,4)
[ok] [G] Delta = 3248/3600 (not 3249/3600) and c2 = 41209/810000
[ok] [G] Var(P_hat) <= 1/(4n) universal bound refutes L/(100n) for L>25 (at L=100)
[ok] [G] raw-statistic exponent bound at L=2^22,u=3,G'=2^20 is 151875/82418 < 8*(69/100)
[ok] [G] required ceiling constant 3975390691328/1265625 > 2^20
== [H] Proposition H: first L with ratio < 1 is 2172 (integer inequality) ==
[ok] [H] ratio > 1 at L=2171 and < 1 at L=2172 (exact Fractions)
[ok] [H] crossing is unique (L^4 strictly increasing): no L<=2171 has ratio<1, checked at 2100..2171
== [I] KL chain: C0 cB 2 lambda^2 value and bracket ==
[ok] [I] C0 cB 2 lambda^2 = 16140901064495857664/421875
[ok] [I] 2^45 < that value < 2^46
== [J] Theorem F identity grid + KEY-L consistency counterexamples ==
[ok] [J] 14296 exact Theorem F instances (identity + quantum)
[ok] [J] pairing counterexample: n_1=2, n_3=-6 and Dmax > 1/(2h) there
[ok] [J] Dmax=1/30<1/20 instance: DeltaVar=(1/h)sum n_t=3/5 != (L/h^2)sum=9/25
== [K] Proposition G zero instance ==
[ok] [K] window variances equal for all letters at L=2 (S=AACC, g=AAACCCAC)
[ok] [K] both primitive, p equal, Dmax(extended) = 0
== [L] Hellinger inequality and exponent bounds ==
[ok] [L] (sqrt p - sqrt q)^2 >= gamma^2/(4 pmax) on exact rational grid
[ok] [L] spread-slice sqrt-form: (28/31)^36 * C0 cB G' / 64 >= 1
[ok] [L] pmax<=1 form below u at L=2^30: (28/31)^36 C0 cB G'/64 < (2^30)^2
[ok] [L] note's C0 cB form: (28/31)^18 C0 cB / 8 >= 1 (value only; derivation needs m<=B)

OK: all psound-crosslength re-audit checks passed
```

The shipped verifier (as repaired on this branch, block [F] updated to
the spread exponent) also passes:
`OK: all psound-crosslength checks passed`. Its finite coverage is
real for the listed instances; the analytical steps above (Bernstein
correction, Paley-Zygmund family, Minkowski repair) are proved in
text, not by the finite checks.

## 12. What changes in the gap map (item 14)

O7/E27 remains **OPEN**. This branch updates gap-map leaf O7 (keeping
the previous paragraphs as history) to record: the no-spread Theorem D
of `3a21e718` is refuted (Bernstein double-counts `n`; two-run
Paley-Zygmund counterexample, §5.2); with the spread hypothesis
restored (`max_w Q_S(w) <= 1/L`) Theorem D passes at `G' = 2^23`
(`2^20` also suffices), `C_0 = 2^60`/`2^63`, `U >= L`, in `O(nL)`;
Lemma A, B2, B3, Theorem F (with R-4), Propositions E (R-5), G, H
(R-6, boundary `2172`) and Section 5.1 (R-7) stand. What remains open
is exactly: completeness in the `U < L` branch beyond the rigid
`R1` slice (Remark D3, at the merged `Psi^sharp` constants);
candidates with an identical consecutive `k`-gram spectrum (not
separated; whether such primitive cross-length pairs exist for
`L >= 9` at every `k <= 9` is open); any variance-efficient check
without spread at the `C N*` scale (the two-run obstruction is exact
for the raw and deconvolved `k`-mer statistics, not a benchmark lower
bound); KEY-L positivity at `|g| > L`; and the general Chernoff
conversion. No other leaf changes status.

## 13. Ledger

**Question.** Is the repaired (#506, milestone 2, `epsilon = 1/20`)
cross-length note at `3a21e718` correct — in particular Theorem D on
the deconvolved statistic with no spread hypothesis, `U >= L`, general
`delta`, `G' = 2^23`/`2^20` — and which of its items pass, pass with
repair, or fail, with exact repairs?

**Result.** Lemma A, Propositions B2/B3/E/G/H, Theorem F (identity and
R-4 consistency), Section 5.1 (R-7), and Lemma C's statement pass
(Lemma C's proof chain repaired by Minkowski). Theorem D without
spread is **FAIL**: its Bernstein exponent inserts the mean variance
`7/n` as per-read variance, double-counting `n`, and the explicit
family `S = A^{2L}C^{2L+1}`, `w = A^9`, `L >= 402653184`, `u = 3`,
`n = max(C_0 N*, G'L^3*3)`, `g = S` satisfies every other hypothesis
while `Pr[accept] <= 55/64 < 7/8`. Dropping spread hides a factor `L`
in the exponent (`G'u/L` vs `G'u`); it does not stay within `C N*`
uniformly in `B >= L`, `0 < delta <= 1/8`. With spread
`max_w Q_S(w) <= 1/L` restored (R-8, applied on this branch), Theorem
D passes: correct exponent `>= G'u/960 >= (u+19) ln 2`, `G' = 2^23`
(`2^20` also suffices), `C_0 = 2^60` (`2^63` general `delta`, with
`2^63 >= 5*2^60`), `O(nL)` including deconvolution and undersampled
dispatch. Minor repairs: `2^63 = 5*2^60` slip, `tau` guard, Remark D3
constants, `m <= U` pre-check, Section 5.3 maximising-word and sqrt
forms. Gap-map O7 stays OPEN with the leaf updated.

**Epistemic class.** Independent re-audit of a research note: one
all-parameter claim refuted by an exact asymptotic argument
(Paley-Zygmund over an explicit imported family) plus an exact
algebraic identification of the Bernstein error; the repaired
spread version re-proved from the audited imports; finite claims
rechecked by an independent exact verifier. Not Lean, no new theorem
of the benchmark, no general lower bound, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length
reads; `N*` with a `B`-knowing comparator; the audited note's imports
at their audited scopes ((X5-1..3), (X2'-c), (OB), (R1), (KL-CL),
(CONV), (PER-S), (KEY-L)); standard Bernstein and Paley-Zygmund
inequalities.

**Evidence.** Sections 2-10 re-derivations;
`verify_506_psound_crosslength_reaudit.py` (52 exact checks, output in
Section 11); the shipped `verify_506_psound_crosslength.py` as repaired
on this branch (passes); `verify_506_m2_gap_map.py` after the leaf
update; `check-research-docs.py`.

**Failed approaches.** Comparing raw noisy frequencies with the clean
spectrum (first audit; repaired by deconvolution). Dropping spread
while keeping `Var <= 7/n` (this re-audit: Bernstein double-counts
`n`; the two-run family defeats completeness). Deriving `n_{L-t} = n_t`
from symmetry alone. Treating the `1/(hm)` gap as a separation.
Converting KL to Chernoff without the balanced second moment.
(KEY-L positivity at `|g| > L` and one-quantum detection remain
obstructed exactly as in Propositions G/H.)

**Recommended next packet.** (i) A variance-efficient statistic or
check that closes the non-spread truths at `C N*` (the two-run
obstruction rules out the raw/deconvolved `k`-mer statistics analysed
here, nothing more), or a scoped impossibility for this check family.
(ii) Identical consecutive `k`-gram spectra: construct or rule out
primitive cross-length pairs at `L >= 9` for all `k <= 9`, and a check
that separates them. (iii) `U < L` completeness beyond rigid `R1`
(gap map O4 direction), and KEY-L positivity needs `Omega(L)` quanta
or a different statistic.

**Branch and commit.** `research/506-s50-psound2reaudit-20261213`,
based on `origin/research/506-s50-psound2fix-20261213` at `ee1e49bb`
merged with `origin/optimal-noisy` at `31549252`; this note,
`verify_506_psound_crosslength_reaudit.py`, the R-8 repairs to
`psound-crosslength-506.md`/`verify_506_psound_crosslength.py`, and
the gap-map O7 update are committed on it (signed; see branch
history).
