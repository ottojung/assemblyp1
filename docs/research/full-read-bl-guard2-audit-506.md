# Independent audit of the `B = L` guard2 note: pairwise information, exact read-law KL, and the partial variance guard (#506 milestone 2)

Status: **independent audit, not the author's note.** Session 49, 2026-12-12,
branch `research/506-s49-g2audit-20261212`, based on the newest
`origin/optimal-noisy` at `e3a58c03` (pulled first; the audited branch is based
on its ancestor `f5e762c6`). Audited packet: `full-read-bl-guard2-506.md` and
`verify_506_full_read_bl_guard2.py` at `2b72b616` of
`origin/research/506-s49-guard2-20261212`, read out of the object store; the
audited branch is not edited. Exactly `epsilon = 1/20` symmetric substitution;
no other noise rate is considered. No Lean, no manuscript or slide change, no
merge, no GitHub post. This audit does not complete milestone 2, does not
discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Sources read and used at their accepted statements:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `C_506`, `N*`, `X5`, `X10'`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(the shared `VERIFY_u`, tags 0-11);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(the `(GUARD)` statement, the refuted guard forms, the `h = 2L` ambiguity);
[full-read-bl-guard-506.md](full-read-bl-guard-506.md) with
[full-read-bl-guard-audit-506.md](full-read-bl-guard-audit-506.md) and
[full-read-bl-guard-reaudit-506.md](full-read-bl-guard-reaudit-506.md) (the
repaired dominant-run hypothesis `R >= h-9`);
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md);
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md) with
[full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`,
`C = 2^4149`).

Companion finite verifier:
[`verify_506_full_read_bl_guard2_audit.py`](verify_506_full_read_bl_guard2_audit.py)
(standard library only; exact `Fraction`/integer arithmetic for every decision;
decimal logarithms at 100 digits only for displayed KL values, labelled
NUMERIC; it imports nothing from the shipped verifier). Recorded output is in
Section 5.

Labels: **proved** (argument here), **imported** (proved in an accepted note
named), **verified finite** (exact bounded computation, evidence only),
**finding** (audit observation), **open**, **conjecture** (labelled,
unproved).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem A / Lemma 2.1; comparator `B`; exact KL `L = 4..8`; `L = 400` marginal; cyclic `k`-spectrum invariance | **PASS with repair** (the displayed `C` and its value disagree; the two-point upper bound needs one extra TV step; a pair-distinctness caveat; every number reproduces) |
| 2 | Proposition 3.2: Bernstein constants, `O(nL)` cost, both `(GUARD)` clauses for `h >= 2L` | **PASS with repair** (Lemma 3.1(2), `Var(X) >= Var(clean)` and `mu4 <= 2L^3` are false as stated; the soundness margin is re-derived and survives; no counterexample found) |
| 3 | Open and conditional parts: `L < h < 2L` OPEN; tags 7, 8, 11; `U_aud'''`; `C = 2^4149`; `X10'`; two-term mixture; rotation decomposition | **PASS** (nothing open is called proved; the two-term reduction is false and the rotation decomposition is exact; one tag-8 constant is stated conservatively but not exactly) |
| 4 | Shipped verifier, independent verifier, merge safety, merge-commit count | **PASS** (shipped `89 [ok]`, mine `176 [ok]`; `merge-tree` clean; `0` merge commits in every research-branch range) |

No blocking defect was found in the main conclusions. The repairs of items 1-2
are to displayed constants and intermediate lemmas, not to the final
statements; the only statement-level defects are in Lemma 3.1(2) and
Lemma 3.1(4), whose conclusions are not needed in the form stated.

## 1. Theorem A and Lemma 2.1 (item 1)

### 1.1 Re-derivation

Let `P = q_S`, `Q = q_T`, `rho = sum_y sqrt(P(y)Q(y))` and `D_B = -ln rho`.
For `n` iid reads and any test with errors at most `delta` under both
`P^{tensor n}` and `Q^{tensor n}`:

```
max(err_P, err_Q) >= (1 - TV(P^n, Q^n))/2,
TV(P^n, Q^n) <= sqrt(1 - rho^{2n}),
```

the second by Cauchy-Schwarz on `(sqrt p - sqrt q)(sqrt p + sqrt q)` with
`sum (sqrt p - sqrt q)^2 = 2(1 - rho)` and `sum (sqrt p + sqrt q)^2 = 2(1 + rho)`,
and `rho(P^{tensor n}, Q^{tensor n}) = rho^n`. Hence
`(1 - 2 delta)^2 <= 1 - rho^{2n}`, i.e.

```
n >= ln(1/(1 - (1 - 2 delta)^2)) / (2 D_B).            (lower bound)
```

At `delta = 1/8`, `1 - (1 - 2 delta)^2 = 7/16` exactly.

The upper side is subtler than the note's Lemma 2.1 says. The ML test has
error at most `rho^n` under each hypothesis, so `n >= ln(1/delta)/D_B`
suffices; that gives the constant `2 ln(1/delta)/ln(1/(1-(1-2 delta)^2))`,
which at `delta = 1/8` is `6 ln 2/ln(16/7) = 5.0308...`. The theorem displays
the **smaller** requirement `ln(1/(2 delta))/D_B`. It is true, but not by the
ML argument: since `TV >= 1 - rho` (as `1 - rho = (1/2) sum (sqrt p - sqrt q)^2
<= (1/2) sum |p - q| = TV`), `rho^n <= 2 delta` gives `TV >= 1 - 2 delta`, and
the optimal test has `max` error `(1 - TV)/2 <= delta`. So the displayed
statement holds after adding that step; the note's proof as written establishes
only the larger constant.

**Repair.** Either add the `TV >= 1 - rho^n` step, or state the constant
`2 ln(1/delta)/ln(...)`. The consequence is unchanged: both constants are
valid, and the larger one is the safe claim.

### 1.2 The comparator `B` and what is proved

Both `S` and `T` are required to satisfy `|S|, |T| <= B`, so both belong to the
finite class `C_506(B)` over which `N*` is the minimax requirement; therefore
`N*` is at least the two-point requirement of the pair, and no monotonicity in
`B` is needed. This is the right `B` for each pair. One caveat: the theorem
divides by `D_B`, so the pair must satisfy `q_S != q_T` (distinct circular
words). If `S = T` the two-point requirement is zero and the statement is
vacuous; the note should say "distinct pair" or handle it separately.

What is proved is exactly the information statement: no pair of class truths
is separated by less than a constant factor of `N*`. It does **not** construct
the composite `O(nL)` test over all `4^L` candidates, and the note says so.
The phrase "no pair can force abstention" is about an optimal pairwise test,
not about any particular branch's algorithm; the note's consequence 1 is
worded as an information statement, and I read it that way.

### 1.3 The rotation-offset decomposition

Proposition 2.2 is correct. For `h = L+1`, `S = A^a C^{h-a}`, missing a `C` at
position `y` gives `C^{h-1-y} A^a C^{y-a}` with `m = h-1-y` in `0..L-a`, and
missing an `A` at `x` gives `A^{a-1-x} C^{L-a+1} A^x`, `x = 0..a-1`; the `L`
windows of `T = A^a C^{L-a}` are its rotations, displayed. My verifier checks
both multisets and `p_S != p_T` exactly for every `L = 5..8` and every
`1 <= a <= L-1` (`a = 1` included). The conclusion `q_S != q_T` follows because
`K^{tensor L}` is invertible.

### 1.4 Cyclic `k`-spectrum invariance

For a read `y` and a `k <= L`, the multiset of cyclic `k`-windows of `y` is
unchanged by rotating `y`, since the windows are taken modulo `L`. The claim is
trivial and true; my verifier checks it exhaustively for every word over
`{A,C,G,T}` of length `2..5` and every `k`.

### 1.5 Exact read-law KL

The read weight is `q_S(y) = A_y/(h 60^L)` with `A_y = sum_w 57^{m_w(y)}`
(`m_w(y)` matches between window `w` and read `y`), because
`(19/20)^m (1/60)^{L-m} = 57^m/60^L`. I recomputed independently, with exact
`Fraction` weights whose sum is checked to be exactly `h 60^L`, and 100-digit
decimal logarithms for display (NUMERIC):

| `L` | `KL(q_S||q_T)` | `KL(q_T||q_S)` | `KL(count_A)` | `L^2 KL` |
|---|---|---|---|---|---|
| 4 | 1.008913 | 0.882285 | 0.407213 | 16.143 |
| 5 | 0.838722 | 0.708337 | 0.292504 | 20.968 |
| 6 | 0.716454 | 0.591366 | 0.220294 | 25.792 |
| 7 | 0.624429 | 0.507340 | 0.171717 | 30.597 |
| 8 | 0.552694 | 0.444053 | 0.137410 | 35.372 |

All values reproduce the note's table to six decimals, forward and reverse,
and `KL(count) <= KL(full)` holds with margin. Positivity is exact (all read
weights are positive because `K > 0`, so the support inclusions are trivial).
The table is finite evidence for the `L^{-2}` scaling, as the note says; it is
not a general bound.

### 1.6 The `L = 400` anchor marginal

For `S = A^9 C^392` (`h = 401`) a length-`400` window misses one position, so
the clean `A`-count is `9` with probability `392/401` and `8` with probability
`9/401`; for `T = A^9 C^391` it is always `9`. Convolving the substitution
Bernoullis exactly (`19/20` at a true `A`, `1/60` elsewhere) and taking the KL
of the two exact count laws gives

```
KL_A = 4.15953136e-05,  L^2 KL_A = 6.6553,
KL_C = 1.29464952e-05,  L^2 KL_C = 2.0714,
```

reproducing the note. Data processing gives `KL_A <= KL(full)`. The count-based
test needs `(u + ln 2)/KL_A` reads. At `u = 3` this is `8.8788e4`, i.e.
`2.9596e4 u` (as the note's own verifier prints), **not** `2.4e4 u` as the text
says: `2.4e4 = lim_{u->infty} (u+ln2)/(u KL_A)` is the asymptotic coefficient,
and the displayed inequality `(u+ln2)/KL_A <= 2.4e4 u` is false for every
finite `u`. The conclusion survives: `8.8788e4 <= 25 N*` because
`N* >= c_B B^4 u/L >= 3693` at `B = 401`, `u = 3`.

**Repair.** Replace `2.4e4 u` by `2.96e4 u` (or state the asymptotic
coefficient separately).

## 2. Proposition 3.2 (item 2)

### 2.1 Setting

Under a length-`L` truth `g`, `X_{i,a}` is a sum of `L` independent
Bernoullis, with `c_a(g)` positions of probability `19/20` and the rest
`1/60`, so `V_a(g) = 19 c_a(g)/400 + 59(L - c_a(g))/3600 <= 19L/400`. Under a
truth `S` of length `h`, the clean count `C_a` is hypergeometric with
`p_a = c_a(S)/h`, and `X_a` is `C_a` Bernoullis of `19/20` plus
`L - C_a` of `1/60`. Hence exactly

```
E[X_a | C_a] = L/60 + (14/15) C_a,
Var(X_a) = (59/3600)L + (112/3600)L p_a + (196/225) Var(C_a),
Var(C_a) = L p_a (1-p_a)(h-L)/(h-1).
```

The cost is `O(nL)`: one pass for the letter counts and the four empirical
variances, then `O(L)` per candidate `g`; the strong-form existential over `g`
needs no enumeration because the soundness argument rejects every `g` through
one coordinate.

### 2.2 What is false in Lemma 3.1

- **Lemma 3.1(2) is false.** `S = A^{h-1} C` is in `C_506` (its `L`-spectrum has
  a unique Euler circuit up to rotation: exactly one window ends in `C`, so
  every Euler circuit spells a word with one `C`). Its counts are
  `p_A = (h-1)/h`, `p_C = 1/h`, and `max_a p_a(1-p_a) = (h-1)/h^2 < 3/16` for
  `h >= 6`. The proof's "`p(1-p) >= 1/4` outside `[1/4,3/4]`" is wrong near
  `p = 1`. My verifier checks the singleton fibre for `L = 2..4` and
  `h <= 2L+2` by exhaustive comparison of spectra.
- **Lemma 3.1(4), first claim, is false.** `Var(X_a) >= Var(clean)` fails:
  `L = 2`, `h = 1000`, `p = 1/2` gives `Var(X) = 897317/1798200 = 0.499008...`
  `< Var(C) = 499/999 = 0.499499...` (exact `Fraction` check). The law of total
  variance gives
  `Var(X) = E[Var(X|C)] + (14/15)^2 Var(C)`, and the coefficient
  `(14/15)^2 < 1`.
- **Lemma 3.1(4), fourth moment, is false as displayed.** The bound
  `8(3(0.0475L)^2 + 0.0475L + L^2 Var(clean)) <= 2L^3` fails at `L = 2`:
  the left side is `16.9766 > 16`.

### 2.3 The repaired soundness margin

Let `a` have maximal `p := p_a >= 1/4`; since `S` is primitive, `1 - p >= 1/h`.
For every candidate `g`, `V_a(g) <= 19L/400`, and

```
Var(X_a) - 19L/400
  = L(1-p)[ -112/3600 + (196/225) p (h-L)/(h-1) ]
  >= (7/90) L/h,
```

because `p >= 1/4` and `(h-L)/(h-1) >= 1/2` give
`-112/3600 + (196/225)(1/8) = 7/90`. At `n >= C_0 N*` with `B >= h` and
`u >= 3`, `N* >= c_B h^4 u/L`, so

```
tau^2 = 36(1/20)L^3/n <= (9/5)L^4/(C_0 c_B u h^4),
```

i.e. `tau <= 0.0109 L^2/h^2` at `C_0 = 2^28`, `c_B = 1/52500`, `u = 3`.
The margin `(7/90)L/h` exceeds `tau` by a factor at least `14 h/L >= 28`.
Bernstein on `Var_hat_a` with the exact fourth-moment bound gives an exponent
at least `70` on the checked grid (the minimum is at `L = 2`, `h = 2L`), far
above the `ln(2^u * 2) = 2.77` needed at `u = 3`. Hence no length-`L` candidate
is accepted with probability above `2^-u`: I found no truth with `h >= 2L`
that the test accepts at `n >= C N*`.

The note's own route to this margin uses the false `3L/32` bound. It happens
that at `h = 2L` the repaired margin `7L/180` dominates the `37L/1600` the note
uses, so its `>= 100` exponent display is still valid there, but the stated
derivation is not.

### 2.4 Completeness

Under `|S| = L` and `g` a rotation of `S`, the second-moment Bernstein bound is

```
Pr[|Var_hat_a - V_a| >= tau/2] <= 2 exp(-n tau^2/(8(3V_a^2 + V_a + L^2 tau/6)))
```

(the note omits the range term `L^2 tau/6`). With `n >= C_G L(u + ln L)` and
`C_G = 2^28` the exponent is at least `14` on the range I checked
(`L = 2..59`, `100`, `400`, `1000`), and the centering exponent is `18.6` at
`L = 2`. Both are far above what `2^-u` needs. No true `T` that the test
rejects was found.

**Verdict: PASS with repair** (repair Lemmas 3.1(2) and 3.1(4) to the margin
calculation of Section 2.3 and add the range term; the proposition's statement
survives).

## 3. Open and conditional parts (item 3)

### 3.1 Nothing open is called proved

`(GUARD)` for `L < h < 2L` is stated OPEN, Proposition 3.2 is explicitly "not
`(GUARD)`", and the tag table is labelled "Conditional statement (not
claimed)". `X10'` is stated open. This is accurate.

### 3.2 The conditional tag constants

- Tag 7 (ACAG): slice `C_0 = c_q = 2.4 x 10^12` (blocks Theorem 3, audit
  repair; the length-guard note's table), and the guard composition gives
  `5 max(2.4 x 10^12, C_0^g)`. Correct.
- Tag 11 (anchor): `C_0 = 3 x 10^13` from
  [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
  Section 5.4, hence `5 max(3 x 10^13, C_0^g)`. Correct.
- Tag 8 (Euler): the note writes `5 max(c_8, C_0^g)` with `c_8 ~ 2.4 x 10^12`.
  The dispatch slice constant recorded by its audit is `C_0 >= 1.4 x 10^12`
  and `c_E ~ 2.4 x 10^12`; using `c_8` is conservative but is a scale
  constant, not the slice soundness constant. **Repair:** write
  `5 max(max(c_8, C_0^{slice}), C_0^g)` with `C_0^{slice} >= 1.4 x 10^12`.
- The factor `5` is the `u -> u+1` shift via `X2'(c)`, and `125 = 5^3` is the
  composition's bookkeeping; `125 * 3 x 10^13 < 2^4148` is checked.

### 3.3 Composition

`U_aud''' = {L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^2` and `C = 2^4149`
match [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1
(`ceil(2^4148 N*) <= 2^4149 N*` since `N* >= 1`). `X10'` is not discharged:
its home class is `H_10 = {S in C_506 : |S| = L}`, while the guarded branches
cover `A_dag u R1 u H_ACAG^bal` and `R1` is disjoint from `H_10`; the `B = L`
slice selector covers `H_V u H_ACAG^bal`, a proper subset of `H_10` (the
guard-note audit records the same). Correct.

### 3.4 The two-term mixture and the rotation decomposition

The two-term reduction is genuinely false in general. Two exact
counterexamples:

- `L = 5`, `a = 2`, `S = A^2 C^4`, `T = A^2 C^3`, `U = A C^4`. The window
  `A C^3 A` has weight `1/5` under `p_T`, but `0` under `p_U` and `0` under
  `p_S`. The tempting identity `p_S = ((L-a+1)/h) p_T + (a/h) p_U` would give
  it weight `(4/6)(1/5) = 2/15 > 0`.
- `g = 2`, `S = A^2 C^8`: deleting two consecutive letters yields three
  distinct circular words (`C^8`, `A C^7`, `A^2 C^6`), not two.

The general census is over `A^{a-j} C^{L-a+j}`, `j = 0..min(a,g)`, with integer
multiplicities summing to `h`; I checked it for five `(a,g,L)` instances. The
special `g = 1` anchor identity `E[Dhat] = ((L-8)D(S') + 9D(A^8C^{L-8}))/(L+1)`
of the anchor soundness note is a true two-term identity at `g = 1`; the
falsehood is the general reduction. The rotation-offset decomposition of
Proposition 2.2 is exact (Section 1.3).

### 3.5 Minor

The summary of the dominant-run collision cites the repaired `R >= h-9`
statement but omits the concentration hypothesis `n >= n0` of Theorem 2.3;
`Dhat = D(T)` is only a high-probability statement at `n0`. Non-blocking.

## 4. Verifier and merge (item 4)

### 4.1 Shipped verifier

`python3 verify_506_full_read_bl_guard2.py` from `2b72b616`: `89 [ok]`, no
`[FAIL]`, ends `OK: all full-read B=L guard2 checks passed`, in `54.7 s` on
this machine (the note records about `26 s`; machine-dependent). Every check it
performs passes. Its coverage is as recorded; note that Section 1.6's `2.4e4`
does not come from its output (which prints `2.9596e+04`).

### 4.2 Independent verifier

[`verify_506_full_read_bl_guard2_audit.py`](verify_506_full_read_bl_guard2_audit.py)
imports nothing from the shipped verifier and reimplements every check from the
definitions: the two-point constants with rigorous `ln` brackets; the exact
read-law KL at `L = 4..8` with exact weights and exact probability normalization;
the `L = 400` count marginal; the rotation decomposition; cyclic-spectrum
invariance; the two-term counterexamples; the h-term census; and the repaired
Proposition 3.2 margins and Bernstein exponents. It prints `176 [ok]`, no
`[FAIL]`, in about `26 s`.

### 4.3 Merge safety and merge commits

The newest `origin/optimal-noisy` at `e3a58c03` already contains the
blguard, blgaudit, blgfix and re-audit branches as ancestors (each was
integrated with a merge commit). Hence "together with" those branches is
automatic. Pairwise `git merge-tree --write-tree`:

- `origin/optimal-noisy` + `research/506-s49-guard2-20261212` (`2b72b616`):
  exit `0`, tree `0e45e3365296d61823bf993e3111b1a7a0a04e5d`, no conflicts;
- `origin/optimal-noisy` + this audit branch: exit `0`, no conflicts;
- guard2 + this audit branch with merge base `origin/optimal-noisy`: exit `0`,
  no conflicts.

Merge commits in the research ranges: guard2 `0` (3 commits,
`f5e762c6..2b72b616`), blguard `0` (1 commit), blgaudit `0` (2 commits),
blgfix `0` (3 commits), this audit branch `0`. The 11 merge commits in
`f5e762c6..e3a58c03` are the integration merges into `optimal-noisy`, not part
of any research branch.

## 5. Recorded output of the audit verifier

`python3 docs/research/verify_506_full_read_bl_guard2_audit.py` (key lines;
the full run prints `176 [ok]` and no `[FAIL]`):

```
== [A] two-point arithmetic and the C(1/8) display ==
[ok] 1-(1-2 delta)^2 = 7/16 at delta = 1/8
[ok] the note's 5.0308... is 6 ln2/ln(16/7), not the displayed 4 ln2/ln(16/7)
    NUMERIC C_displayed(1/8) in [3.353890, 3.353890]
    NUMERIC 6 ln2/ln(16/7)   in [5.030834, 5.030834]
== [B] exact full read-law KL, two-run pairs, L = 4..8 ==
[ok] L=4: sum_y A_y = h 60^L exactly
[ok] L=4: KL(S||T), KL(T||S) reproduce the note's table
    NUMERIC L=4 KL(S||T) = 1.008913  KL(T||S) = 0.882285  L^2 KL = 16.143
    ...
[ok] L=8: KL(S||T), KL(T||S) reproduce the note's table
    NUMERIC L=8 KL(S||T) = 0.552694  KL(T||S) = 0.444053  L^2 KL = 35.372
== [C] L = 400 anchor pair: exact letter-count marginal KL ==
[ok] KL_A reproduces 4.15953136e-05
    NUMERIC L=400 KL_A = 4.15953136e-05   L^2 KL_A = 6.6553
[ok] KL_C reproduces 1.29464952e-05
[ok] the note's text '<= 2.4e4 u' is false; the correct value is 2.9596e4 (still <= 25 N*)
== [D] rotation-offset decomposition, cyclic spectrum, two-term mixture ==
[ok] L=8 a=7: S windows = C-rotations of T + U rotations
[ok] cyclic k-spectrum invariant under rotating the read (all words L<=5)
[ok] the two-term identity p_S = ((L-a+1)/h) p_T + (a/h) p_U is FALSE
[ok] a=2 g=2 L=7: deletion census is A^(a-j) C^(L-a+j), j=0..2, multiplicities sum to h
== [E] partial guard constants (h >= 2L) ==
[ok] Lemma 3.1(4) 'Var(X) >= Var(clean)' is FALSE (L=2, h=1000, p=1/2)
[ok] Lemma 3.1(2) 'max p(1-p) >= 3/16' is FALSE for S = A^(h-1) C, h >= 6
[ok] repaired margin (7/90)L/h exceeds tau for h >= 2L
[ok] repaired soundness Bernstein exponent >= 40 (min over grid 70.6; need ln(2^u 2) = 2.77)
[ok] Lemma 3.1(4) 'mu4 <= 2L^3' is FALSE at L=2 (16.9766 > 16)
[ok] L=2: soundness Bernstein exponent 123 >= 100 at h=2L (exact mu4)
== [F] composition bookkeeping ==
[ok] 125 * 3e13 < 2^4148
[ok] 5 max(3e13, C_0^g) < 2^4148

OK: all independent guard2 audit checks passed
```

## 6. Findings

| # | Finding | Severity |
|---|---|---|
| F1 | Theorem A displays `C(delta) = 2 ln(1/(2 delta))/ln(...) = 4 ln2/ln(16/7) = 3.3539` at `delta = 1/8`, but states `C = 5.0308 = 6 ln2/ln(16/7)`; the proof's ML argument gives the latter, the former needs the `TV >= 1 - rho^n` step. Both bounds are true; the display is inconsistent. | repair (constants) |
| F2 | Lemma 2.1's upper statement is quoted as `ln(1/(2 delta))/D_B`; the written ML proof gives `ln(1/delta)/D_B`. | repair |
| F3 | Section 2.1 says the count test needs `<= 2.4e4 u` reads; the correct value is `2.9596e4 u` (the note's own verifier prints it). The `<= 25 N*` conclusion is unaffected. | repair (numeric) |
| F4 | Lemma 3.1(2) (`max p(1-p) >= 3/16`) is false for `S = A^{h-1}C in C_506`. | repair; not needed |
| F5 | Lemma 3.1(4)'s `Var(X) >= Var(clean)` is false, and `mu4 <= 2L^3` fails at `L = 2` (`16.9766`). | repair; conclusion survives |
| F6 | The completeness Bernstein display omits the range term `L^2 tau/6`. | repair; exponents survive |
| F7 | Tag 8's conditional constant uses `c_8` rather than the dispatch slice `C_0^{slice} >= 1.4 x 10^12`. Conservative but not the exact source. | clarification |
| F8 | The dominant-run summary omits `n >= n0` for the concentration. | cosmetic |
| F9 | Theorem A should exclude `S = T` (or say the pair is distinct), since `D_B = 0` there. | cosmetic |

## 7. Limitations

- The exact KL values are reproduced with 100-digit decimal logarithms
  (NUMERIC); the weights, supports and normalizations are exact, but the
  logarithms are not certified rational brackets.
- The repaired Proposition 3.2 margin is an analytical re-derivation; the
  Bernstein exponents are checked on a finite grid, not for every `L`. No
  counterexample to the proposition was found.
- `(GUARD)` remains open: nothing here proves or refutes it for
  `L < h < 2L`.
- The merge test is against the tip fetched at audit time; branches may move.
- No Lean, no milestone claim, no lower bound.

## Ledger

- **Question.** Audit `full-read-bl-guard2-506.md` at `2b72b616`
  adversarially: (1) Theorem A / Lemma 2.1 and the exact read-law KL; (2)
  Proposition 3.2 and its Bernstein constants; (3) the open/conditional parts,
  the two-term mixture and the rotation decomposition; (4) the shipped
  verifier, an independent verifier, merge safety and merge-commit counts.
- **Result.** (1) **PASS with repair.** Lemma 2.1's lower bound re-derives.
  Theorem A is true at `B = max(|S|,|T|)` for distinct pairs, but the displayed
  `C` (`3.3539` at `delta = 1/8`) and the stated value (`5.0308`) differ; the
  exact KL table `1.008913, 0.838722, 0.716454, 0.624429, 0.552694` (reverse
  `0.882285, 0.708337, 0.591366, 0.507340, 0.444053`) and the `L = 400`
  marginals `4.15953136e-05` / `1.29464952e-05` reproduce. Rotation invariance
  holds. (2) **PASS with repair.** Lemma 3.1(2) and the `Var`/`mu4` parts of
  Lemma 3.1(4) are false (exact counterexamples); the soundness margin is
  re-derived as `(7/90)L/h > tau` for `h >= 2L`, giving Bernstein exponents at
  least `70` on the checked grid, and completeness survives with the range
  term. No accepted long truth and no rejected true `T` was found. (3)
  **PASS.** The open verdicts are accurate, the conditional constants are the
  imported ones (tag 8 conservatively), `U_aud'''` and `C = 2^4149` are
  unchanged, `X10'` stays open, the two-term reduction is false
  (`AC^3A`: `1/5` under `p_T`, `0` under `p_U`, `p_S`) and the rotation
  decomposition is exact. (4) **PASS.** Shipped verifier `89 [ok]` in
  `54.7 s`; independent verifier `176 [ok]`; `merge-tree` clean for guard2 and
  this branch; `0` merge commits in every research-branch range.
- **Epistemic class.** Independent audit of a research note: re-derived
  proofs, exact counterexamples to intermediate lemmas, exact finite
  computations (own verifier), source reconciliation and merge tests. No new
  theorem about the problem is claimed here.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; Definition P
  with Definition V; single-strand oriented uniform-start common-length reads;
  `N*` comparator knows `B` not `h`; the audited branch statements at their
  stated scopes; `X5` items 1-4 imported.
- **Evidence.** Sections 1-4;
  [`verify_506_full_read_bl_guard2_audit.py`](verify_506_full_read_bl_guard2_audit.py)
  (`176 [ok]`), recorded in Section 5; the shipped verifier run; the
  `git merge-tree` and `git rev-list --merges` checks.
- **Failed approaches.** Reading Lemma 2.1's ML bound as proving the displayed
  `ln(1/(2 delta))` constant (it proves the larger one). Using
  `max p(1-p) >= 3/16` to bound the clean variance (false for `A^{h-1}C`).
  Using `Var(X) >= Var(clean)` (false; the noise channel shrinks the variance
  by `(14/15)^2`). Using a fixed `tau` independent of `h` (the `N*` lower bound
  grows as `h^4`, so `tau` shrinks as `L^2/h^2`). Expecting the two-term
  deletion mixture to be exact for `g >= 2`. Treating the integration merge
  commits of `optimal-noisy` as commits of the research branches.
- **Recommended next packet.** (i) Repair the guard2 note's Theorem A display
  and its `2.4e4` line, and restate Lemma 3.1(2)/(4) with the margin of
  Section 2.3. (ii) `(GUARD)` for `L < h < 2L`: an `O(nL)` composite test with
  uniform separation over `4^L` candidates, a word-RAM lower bound, or a
  branch-specific abstention proof. (iii) Independent re-audit of the repaired
  Proposition 3.2 once the note is amended.
- **Branch and commit.** `research/506-s49-g2audit-20261212`, based on
  `origin/optimal-noisy` at `e3a58c03`; this note and its verifier are
  committed on the branch (signed) and pushed to origin. Not merged.
