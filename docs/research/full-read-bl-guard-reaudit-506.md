# Independent re-audit of the repaired B = L guard note: F1-F9, the exact numbers and the merge (#506 milestone 2)

Status: **independent re-audit, not the author's note.** Session 49, 2026-12-12,
branch `research/506-s49-blgreaudit-20261212`, based on
`origin/optimal-noisy` at `6bbc3546` (pulled first). Objects read out of the
object store, without editing their branches: the original note at `f832fb04`
of `origin/research/506-s49-blguard-20261212`; the independent audit at
`4426b851` of `origin/research/506-s49-blgaudit-20261212`
(`full-read-bl-guard-audit-506.md`, findings F1-F9); the repair at `92d63f3a`
of `origin/research/506-s49-blgfix-20261212` (commits `b32b3eb7`,
`cd1d4d87`, `92d63f3a`), which edits `full-read-bl-guard-506.md` and
`verify_506_full_read_bl_guard.py`. Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript or
slide change, no merge, no GitHub post. This re-audit does **not** complete
milestone 2, does **not** discharge `X10'`, and claims **no general lower
bound**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Companion finite verifier:
[`verify_506_full_read_bl_guard_reaudit.py`](verify_506_full_read_bl_guard_reaudit.py)
(standard library only; exact `Fraction`/integer arithmetic; no randomness; no
floating point in any decision; it imports nothing from
`verify_506_full_read_bl_guard.py`, `verify_506_full_read_bl_guard_audit.py`
or any other shipped verifier). Recorded output is in Section 6.

Sources read and used at their accepted statements:
[composition3-promise-506.md](composition3-promise-506.md) (Definition P,
Definition V, `C_506`, `N*`, `X10'`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) (the
shared `VERIFY_u`, tags 0-9, the branch table; tag 10 is the short-read tag of
`short-read-shared-verify-506.md` and tag 11 the anchor tag of
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md));
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) (Theorem A,
the tag-7 refutation);
[full-read-blocks-506.md](full-read-blocks-506.md) (the ACAG branch and pair
estimator, Sections 4-5);
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
(the tag-11 refutation, Theorem 1);
[full-read-length-guard-506.md](full-read-length-guard-506.md) (`(GUARD)`,
Theorem 5 for the Euler branch);
[near-periodic-final-506.md](near-periodic-final-506.md) (tag 6);
[alignment-promise-check-506.md](alignment-promise-check-506.md) (the tag-9
verifier `V` and the `(H)` promise);
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) (the anchor branch);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (the `U_aud'''`
composition and `C = 2^4149`).

Labels: **proved** (argument here), **imported** (proved in an accepted note
named), **verified finite** (exact bounded computation, evidence only unless it
is the whole content of a realisable witness), **finding** (an audit
observation), **open**, **conjecture** (labelled, unproved).

## 0. Verdicts

| Packet item | Findings | Verdict |
|---|---|---|
| 1 Theorems 2.2-2.3 under `R >= h-9`, exact range, counterexamples | F1 | **PASS** |
| 2 Theorem 3.1 spectrum and pair concentration | F2, F3 | **PASS** |
| 3 tag 7 imported from the abstain note | F4 | **PASS** |
| 3 anchor extension labelled a finite computation | F5 | **PASS** |
| 3 verifier coverage | F6 | **PASS** |
| 3 `g <= sqrt(h)/3` threshold | F7 | **PASS** (conservative for integer `g`; see 3.6) |
| 3 tag-6 range caveat | F8 | **PASS** |
| 3 composition status restatement | F9 | **PASS** |
| 3 nothing open is called proved or impossible | tag 9, tag 6, `(GUARD)` | **PASS** |
| 4 shipped verifier and `check-research-docs` | - | **PASS** |
| 4 independent exact verifier | - | **PASS** |
| 4 merge into the newest `origin/optimal-noisy` | - | **PASS** |

Every finding F1-F9 is resolved in the repaired note. No blocking defect
remains in the repair. The repair does not change the milestone status: tag 9,
tag 6 and `(GUARD)` stay open.

## 1. F1: Theorems 2.2-2.3 (item 1)

### 1.1 Re-derivation

The setting is `h = L+g`, a circular word `S` with a run of length `R >= g`, and
`T` the word obtained by deleting `g` consecutive letters from that run. With
`D_c` the cyclic `9`-mer count and `R_d = S \ [d, d+g)`,

```
E[Dhat_c] = (1/h) sum_{d in Z_h} D_c(R_d)
```

is Lemma 3.1 of the anchor soundness note (the identity
`sum_y K(a,y) Mtilde(c,y) = 56 [a = c]` applied coordinatewise). Lemma 2.1
gives `|D_c(R_1) - D_c(R_2)| <= 2(g+k-1)` for two deletion blocks; I rechecked it
exhaustively on all binary words `h <= 7`, all `g`, block pairs and `k`
(verifier [C]).

The `R-g+1` starts inside the run give exactly `T`, so

```
|E[Dhat_c] - D_c(T)| <= (h - (R-g+1))/h * 2(g+8)
                     = ((h-R+g-1)/h) 2(g+8)
                     <= ((h-R+g)/h) 2(g+8),
```

and under `R >= h-9` one has `h-R+g-1 <= g+8`, hence
`|E[Dhat_c] - D_c(T)| <= 2(g+8)^2/h`. This is a correct proof of the repaired
statements. The rounding condition is `4(g+8)^2 < h`; the concentration
condition is `8(g+8)^2 <= h`, i.e. `g <= sqrt(h/8) - 8`. At `h = 1601` it gives
`g <= 6`; at `h = 401` it is empty (verifier [C]).

Edge case (non-blocking): for `R = h` the phrase "there are `R-g+1` starts
inside the run" overcounts (there are `h`), but then every deletion gives `T`,
the deviation is `0`, and the bound holds. It does not affect the statement.

### 1.2 Counterexamples checked exactly

My verifier enumerates the `h` deletion starts directly and reproduces:

- `S = A^200 C^200`, `g = 1`, `T = A^199 C^200`, `h = 400`: the `A^9`
  coordinate of the mixture is `383/2`, `D_{A^9}(T) = 191`, so the deviation is
  `1/2 > 81/200 = 2(g+8)^2/h`. Here `R = 200 < h-9 = 391`.
- `S = A^100 C^600`, `g = 1`, `T = A^99 C^600`, `h = 700`: the mixture
  coordinate is `643/7 = 91.857...`, which rounds to `92`, while
  `D_{A^9}(T) = 91`; and `8(g+8)^2 = 648 <= 700 = h`. Here `R = 100 < 691`.
- The general bound `((h-R+g)/h) 2(g+8)` holds on both words (trivially, since
  it is large there).
- The note's own ACAG witness `S = A^1001 C^200 A^200 G^200`, `h = 1601`,
  `g = 1`: the maximum deviation is `400/1601 = 0.24984 > 162/1601 = 0.10119`;
  its run `R = 1001` is outside `R >= h-9 = 1592`, so the repaired theorem does
  not cover it and its rounding is checked directly (Section 2).

### 1.3 Summary and range

The summary now says `g = o(sqrt L)` (hence `g = o(sqrt h)`), and that such
`g` is eventually inside the exact range: `8(g+8)^2/h -> 0`. This no longer
overstates the range (the old `g = O(sqrt h)` did, since the constant `8`
matters). Corollary 2.4 no longer writes `R = h - O(1)` but `R >= h-9`.
Verdict **PASS**.

## 2. F2-F3: Theorem 3.1 (item 2)

The witness is `L = 1600`, `S = A^1001 C^200 A^200 G^200` (`h = 1601`),
`T = A^1000 C^200 A^200 G^200`. I recomputed everything from the definitions,
without the shipped code (verifier [E], [F]).

- **Membership.** `S` is primitive and all `1599`-mers are distinct, so its
  own-length `L`-spectrum fibre is a singleton; `T` is a balanced four-block
  word.
- **Spectrum.** Enumerating the `1601` deletions (grouped into the four run
  classes of sizes `1001, 200, 200, 200`, after checking each class is one
  rotation class), the maximum distance of `E[Dhat]` from an integer is
  `400/1601 = 0.24984`, so the exact margin is
  `1/2 - 400/1601 = 801/3202 = 0.25016 >= 1/4`. The Chebyshev bound at
  `n0 = max(10^14, 2^27 L^2 alpha^18)` is exactly
  `3202^2/(512 * 801^2) = 2563201/82124928 = 0.031211 <= 1/32`. The mixture
  rounds to `D(T)` with support exactly the `35` four-block windows, and the
  parse is `(m_2, m_4, S_A) = (200, 200, 1200)`, `S_A + m_2 + m_4 = 1600`.
- **Pair vector.** At the `14` grid lags `d_j = 200 + 100 j`, the exact
  population means (average of `Q_{d_j}(G,C)` over the four deletion classes)
  have maximum fractional part `600/1601 = 0.37477`, so the minimum margin is
  `401/3202 = 0.12523`. The rounded vector equals `V(s)` for exactly one split
  `s in [200,1000]`, namely `s = 1000`; the nearest competitor `s = 999` has
  `L1` distance `4`.
- **Non-constant `E[T|R]`.** At `h = L+1` the read is `S` minus one letter, so
  `E[T|R] = Q_d(read)` is not constant. The exact variance over the deletion
  classes is at most `600600/2563201 = 0.23432 <= 0.2344`, attained at
  `d = 1100`.
- **Bernstein exponent.** With `Var(T) <= 3L alpha^4 + 0.2344`, range
  `2L alpha^2`, deviation `401/3202` and `n >= n0`, the exponent is exactly
  `1136971270.936... >= 1.1 x 10^9`; the union over the `14` lags is at most
  `34 e^{-1.1 x 10^9} <= 1/32`.
- **The `15/16` for every finite `C_0`.** The theorem's sample size is
  `n = max(ceil(C_0 N*(1601,1600,1/8)), 24000 L(3+ln L), n0)`. All three
  thresholds are below `n`, so the two failure probabilities `1/32` apply and
  `1 - 1/32 - 1/32 = 15/16 > 1/8 = 2^-3` follows for every finite `C_0`
  (verifier [F]). A fully formal reading takes the integer ceiling of the
  whole max, not only of `C_0 N*`; this is bookkeeping.

Verdict **PASS**. The repaired steps are correct and the conclusion is the one
the original note claimed.

## 3. F4-F9: the remaining findings (item 3)

### 3.1 F4: tag 7 is imported

[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) Theorem A
states that for every `C_0 >= 1` and `u >= 3` there are `L = 1600`, `B = h =
L+1`, a truth `S in C_506` and `n >= C_0 N*` such that the ACAG branch returns
a verified wrong word with probability at least `1 - 2^-u`; hence tag 7 has no
full `(P-sound)` clause for any `C_0`. The shared-verify branch table already
records ACAG as "slice; full refuted". The repaired note now says
"REFUTED (imported; second witness)" and its Theorem 3.1 is explicitly a second
witness, not a new verdict. Its arithmetic (Section 2) is independently
reconfirmed. **PASS.**

### 3.2 F5: the anchor extension is a finite computation

The repaired note labels the `g = 1..8` extension "verified finite; not a
consequence of Theorems 2.2-2.3". My exact computation (verifier [D]) gives
the rounding margins `0.4776, 0.4552, 0.4330, 0.4109, 0.3889, 0.3670, 0.3452,
0.3235`, Chebyshev unions `0.00471 ... 0.01025 <= 1/32` at `n0 = 10^14`, and
the minimum vote mean with the exact false-match weight `0.499686` at `g = 8`,
which exceeds `gap/2 + 1/4 = 0.490917`. The mixture rounds to `D(T)` for
`g = 1..12`, and `S_g` leaves `C_506` at `g = 9` (the `399`-mer `C^399`
repeats). At `L = 400` the concentration range is empty and the rounding range
holds only for `g = 1,2`. **PASS.**

### 3.3 F6: verifier coverage

The repaired shipped verifier checks the `L = 400` mixture for all
`g = 1..12`, the per-`g` extension margin and Chebyshev bound for `g = 1..8`,
the exact ACAG spectrum margin and Chebyshev union, the pair margin
`401/3202`, `Var(E[T|R])` and the Bernstein exponent (I read its output: block
`[C]` now lists every `g = 1..12`, and block `[E]` the pair items). My verifier
checks the same facts independently. **PASS.**

### 3.4 F7: the `sqrt(h)/3` threshold

The quadratic `h^2 - 156672 h + 21233664` is negative at `h = 401` and at
`h = 156536`, and nonnegative at `h = 156537`; the real-`g` threshold
`h >= 156537` is therefore correct as a shorthand. For integer `g` it is
conservative: the sharp threshold is `h >= 154568` (at `h = 154567`,
`g = floor(sqrt(h)/3) = 131` still violates `8(g+8)^2 <= h`). No claim depends
on sharpness, so this is cosmetic. **PASS.**

### 3.5 F8: tag 6

The repaired note now says `(P-complete)` on `H_q` only for `s <= 16L-3`
(audited range), which matches
[near-periodic-final-506.md](near-periodic-final-506.md) (the `(P-complete)`
statement holds only for `s <= 16L-3`). Tag 6 remains **OPEN** for
`(P-sound)` outside `H_q`; nothing is claimed otherwise. **PASS.**

### 3.6 F9: the composition section

The section is now titled "What changes in the composition" and says
"Not changed here (status restated)". The three removals it lists are indeed
prior accepted results: tag 7 in
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) Theorem A,
tag 8 in [full-read-length-guard-506.md](full-read-length-guard-506.md)
Theorem 5, tag 11 in
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
Theorem 1. `U_aud'''` and `C = 2^4149` are unchanged, and the note no longer
claims that the `B = L` slice discharges `X10'`. **PASS.**

### 3.7 Nothing open is called proved or impossible

In the repaired note: tag 9 is "OPEN (settled as open, not proved sound)", tag
6 is "OPEN", and `(GUARD)` is "OPEN" with "Neither the positive statement nor
its impossibility is proved" and "a failed construction is not an
impossibility proof". The tag-7 theorem says explicitly it is "not an
impossibility proof for other block decoders". **PASS.**

## 4. Machine checks (item 4)

- **Shipped verifier.** `verify_506_full_read_bl_guard.py` at `92d63f3a`:
  exit `0`, `106 [ok]`, no `[FAIL]`, about `20 s`, ending
  `OK: all full-read B=L guard checks passed`.
- **`check-research-docs`.** `python3 scripts/check-research-docs.py` on the
  repaired branch (`blgfix`): exit `0`, "research documentation integrity
  checks passed". On this branch with the present note: exit `0`.
- **Independent verifier.** `verify_506_full_read_bl_guard_reaudit.py`:
  exit `0`, `102 [ok]`, no `[FAIL]`, about `11 s`, ending
  `OK: all independent B=L guard re-audit checks passed`. It shares no code
  with the shipped verifiers.
- **Merge.** The three branches were cut from
  `f5e762c6 = merge-base(origin/optimal-noisy, branch)`, which is an ancestor
  of the newest `6bbc3546`. `git rev-list --merges origin/optimal-noisy..<branch>`
  is `0` for each of the three branches (`1`, `2` and `4` ordinary commits in
  their ranges). Sequential `git merge-tree --write-tree` into `6bbc3546`:
  `optimal-noisy + blguard` -> `23340ad248ed8a497289a4f7e8b413680fad7ec8`,
  `+ blgaudit` (base `f5e762c6`) ->
  `e4eed5ea07ea82b8f32fd493c92cc5e178a75ac8`,
  `+ blgfix` (base `f832fb04`) ->
  `81b11c916364a45c9704040aa0d891b95b9c169c`, all exit `0`, no conflict.

## 5. Limitations

- This re-audit re-derives the repaired statements and rechecks the exact
  numbers. It does not re-prove the audited tag-7 branch's `(P-complete)` or
  `(P-sound)` clauses in general; it checks the witness's tag-7 checks
  (i)-(v) at `L = 1600` and the concentration bounds claimed for it.
- The finite computations are evidence for the finite instances only, except
  where the instance is a counterexample or the whole content of a realisable
  refutation.
- The `h >= 156537` threshold is conservative for integer `g`; the sharp
  integer threshold is `154568`.
- `(GUARD)` is untouched: no new positive test and no impossibility is proved.
- No Lean, no milestone claim, no lower bound.

## 6. Recorded output of the re-audit verifier

`python3 docs/research/verify_506_full_read_bl_guard_reaudit.py`:

```
== [A] channel and inverse-channel constants ==
[ok] K row sums to 1 (19/20 + 3/60 = 1)
[ok] K M = I on the 4-letter simplex (both diagonal and off-diagonal)
[ok] Mtilde = 56 M has entries 59 on the diagonal and -1 off it
[ok] alpha^18 < 3 (alpha = 59/56 = 1.053571)
== [B] C_506 membership of the witnesses ==
[ok] anchor witness |S| = 401 = L+1 and |T| = 400 = L
[ok] anchor witness and candidate are primitive
[ok] anchor witness has a singleton L-spectrum fibre (all 399-mers distinct)
[ok] anchor candidate has a singleton L-spectrum fibre
[ok] ACAG witness |S| = 1601 = L+1 and |T| = 1600 = L (L = 1600)
[ok] ACAG witness is primitive
[ok] ACAG witness has a singleton L-spectrum fibre (all 1599-mers distinct)
[ok] ACAG candidate is not a rotation of the witness (lengths 1600 vs 1601)
[ok] pair witness L = 54 and h = 108 = 2L
[ok] the block pair T, T' has identical cyclic 9-spectra
[ok] pair witness S = T T' is primitive
[ok] pair witness has a singleton L-spectrum fibre (all 53-mers distinct)
[ok] cyclic 9-spectrum of S = T T' is exactly 2 D_9(T)
== [C] F1: dominant-run mixtures, range, counterexamples ==
[ok] Lemma 2.1 |D_c(R_1)-D_c(R_2)| <= 2(g+k-1) (all binary h <= 7, all g, blocks, k)
[ok] L=400 g=1: the rounded deletion mixture is D(T) (max frac dist 0.0224)
[ok] L=400 g=2: the rounded deletion mixture is D(T) (max frac dist 0.0448)
[ok] L=400 g=3: the rounded deletion mixture is D(T) (max frac dist 0.0670)
[ok] L=400 g=4: the rounded deletion mixture is D(T) (max frac dist 0.0891)
[ok] L=400 g=5: the rounded deletion mixture is D(T) (max frac dist 0.1111)
[ok] L=400 g=6: the rounded deletion mixture is D(T) (max frac dist 0.1330)
[ok] L=400 g=7: the rounded deletion mixture is D(T) (max frac dist 0.1548)
[ok] L=400 g=8: the rounded deletion mixture is D(T) (max frac dist 0.1765)
[ok] L=400 g=9: the rounded deletion mixture is D(T) (max frac dist 0.2176)
[ok] L=400 g=10: the rounded deletion mixture is D(T) (max frac dist 0.2585)
[ok] L=400 g=11: the rounded deletion mixture is D(T) (max frac dist 0.2993)
[ok] L=400 g=12: the rounded deletion mixture is D(T) (max frac dist 0.3398)
[ok] L=100: for every g <= 39 with 4(g+8)^2 <= h (0 values) the exact rounding is D(T)
[ok] L=200: for every g <= 39 with 4(g+8)^2 <= h (0 values) the exact rounding is D(T)
[ok] L=400: for every g <= 39 with 4(g+8)^2 <= h (2 values) the exact rounding is D(T)
[ok] Theorem 2.3 exact range at h=1601: 8(g+8)^2 <= h iff g <= 6
[ok] Theorem 2.3 exact range at h=401 (L=400) is empty
[ok] Corollary 2.4: h^2-156672h+21233664 changes sign between 156536 and 156537
[ok] for h >= 156537, g = floor(sqrt(h)/3) satisfies 8(g+8)^2 <= h
[ok] sharp integer threshold is h >= 154568, not 156537 (last failure h = 154567)
[ok] Theorem 2.2 is false as stated: h=400, S=A^200 C^200, g=1: deviation 1/2 > 81/200 = 2(g+8)^2/h
[ok] the general bound ((h-R+g)/h) 2(g+8) does hold on the h=400 counterexample
[ok] Theorem 2.2 is false as stated: h=700, S=A^100 C^600, g=1: deviation 6/7 > 81/350 = 2(g+8)^2/h
[ok] the general bound ((h-R+g)/h) 2(g+8) does hold on the h=700 counterexample
[ok] Theorem 2.3 is false as stated: h=700 satisfies 8(g+8)^2 <= h but rounds to 92 at A^9, not to D_{A^9}(T) = 91
[ok] Theorem 2.2 under R >= h-9 holds on the anchor word for g = 1..12 (R = h-9 there)
[ok] Theorem 2.2 is false on the ACAG witness: max deviation 400/1601 > 162/1601 = 162/1601
[ok] the ACAG witness run R = 1001 is outside the repaired hypothesis R >= h-9 = 1592
== [D] F5: anchor (tag 11) static checks and the g = 1..8 extension ==
[ok] anchor candidate T has exactly one A^9
[ok] W(A^9) over D(T) = 0.0338983051 <= 1/20
[ok] A^9 is the lexicographically least admitted unique 9-mer (14 admitted)
[ok] pT = (19/20)^9 = 0.6302494097 >= 63/100
[ok] gap = 1097/2000 - 1/15 = 2891/6000
[ok] anchor vote mean E[Z] = 0.5072339402 >= gap/2 + 1/4 = 0.4909166667
[ok] at L=400 Theorems 2.2-2.3 cover only g=1,2 for rounding and no g for concentration
[ok] g=1: S_g is in C_506
[ok] g=1 finite computation: rounds to D(T), exact margin 0.4776, Chebyshev union 0.00471 <= 1/32
[ok] g=2: S_g is in C_506
[ok] g=2 finite computation: rounds to D(T), exact margin 0.4552, Chebyshev union 0.00518 <= 1/32
[ok] g=3: S_g is in C_506
[ok] g=3 finite computation: rounds to D(T), exact margin 0.4330, Chebyshev union 0.00572 <= 1/32
[ok] g=4: S_g is in C_506
[ok] g=4 finite computation: rounds to D(T), exact margin 0.4109, Chebyshev union 0.00636 <= 1/32
[ok] g=5: S_g is in C_506
[ok] g=5 finite computation: rounds to D(T), exact margin 0.3889, Chebyshev union 0.00710 <= 1/32
[ok] g=6: S_g is in C_506
[ok] g=6 finite computation: rounds to D(T), exact margin 0.3670, Chebyshev union 0.00797 <= 1/32
[ok] g=7: S_g is in C_506
[ok] g=7 finite computation: rounds to D(T), exact margin 0.3452, Chebyshev union 0.00900 <= 1/32
[ok] g=8: S_g is in C_506
[ok] g=8 finite computation: rounds to D(T), exact margin 0.3235, Chebyshev union 0.01025 <= 1/32
[ok] g=1..8 finite computation: min vote mean (exact W_false) = 0.499686 >= 0.499686 > gap/2+1/4 = 0.490917
[ok] anchor extension stops at g=8: for g=9..12 the 399-mer C^399 repeats and S_g is not in C_506
== [E] F2-F3: ACAG (tag 7) spectrum, parse, pair vector, concentration ==
[ok] the 1601 deletions fall into four rotation classes of sizes [1001, 200, 200, 200]
[ok] ACAG spectrum: max fractional distance 400/1601, exact margin 801/3202 = 0.25016 >= 1/4
[ok] ACAG spectrum rounds to D(T) (total L = 1600)
[ok] ACAG support is exactly the four-block pattern (35 windows)
[ok] ACAG parse (m_2,m_4,S_A) = (200,200,1200) with S_A+m_2+m_4 = L
[ok] ACAG candidate spectrum equals the estimated spectrum (check (ii))
[ok] ACAG candidate T is balanced (every block >= ceil(L/8) = 200)
[ok] 14 grid lags d_j = m_4 + x_j, x_j = j*100 < L - m_4
[ok] ACAG pair means: max fractional part 600/1601 = 0.37477 < 1/2
[ok] ACAG pair vector matches V(s) for exactly one split s in [200,1000], s = 1000
[ok] the nearest competing split s = 999 has L1 distance 4
[ok] E[T|R] is not constant at h = L+1: max_lag Var = 600600/2563201 = 0.23432 <= 0.2344
[ok] the maximum Var(E[T|R]) is attained at lag d = 1100
[ok] L=1600: n0 = 2^27 L^2 alpha^18 = 879025697967718.25 > 10^14
[ok] ACAG pair Bernstein exponent at n >= n0 is >= 1.1e9 (exact 1136971270.9)
[ok] ACAG pair union bound 34 exp(-exponent) <= 1/32 (exponent >= 7 and 34*32 = 1088 < e^7)
== [F] tail arithmetic at n0 and the 15/16 conclusion ==
[ok] L=1600 spectrum Chebyshev at n0: 2563201/82124928 = 0.031211 <= 1/32
[ok] L=400 spectrum Chebyshev at n0 = 10^14: 0.00471 <= 1/32
[ok] n0 is above the branch scale 24000 L(t+ln L) at t=3 for both L (using ln 400 < 6, ln 1600 < 8)
[ok] wrong-emission probability >= 1 - 1/32 - 1/32 = 15/16 > 1/8
== [G] tag 9 flat-profile obstruction ==
[ok] k_a = ceil(ln 400) = 6
[ok] W_d(T) >= L-2(k+8) for every d != 0 (exact min 372.1480)
[ok] (H) fails on T: exact max W_d = 388.4280 > L/10 = 40
[ok] vote ratio L/(L-2(k+8)) = 100/93 <= 2 (flat profile), L >= 4(k+8) = 56
[ok] T is R1, so the tag-9 check (spectrum match plus R1) accepts D(T)
== [H] composition bookkeeping ==
[ok] 125 * 1.4e13 = 1.75e15 < 2^4148
[ok] 2^4148 + 1 <= 2^4149 (so ceil(2^4148 N*) <= 2^4149 N*)
[ok] 125 c_7(2) < 2^4148 and 125 C_0,7(2) < 2^4148 (X7' bookkeeping, using the 2.4e12 / 3.5e10 constants)
== [I] (GUARD): linear-window identity, denominator fact, h = 2L ambiguity ==
[ok] average linear k-window count / (L-k+1) = c_k(w)/h exactly (all binary S, h <= 7, L <= h, k <= 3)
[ok] h=L+1: no primitive binary S has every 2-mer count divisible by L+1 (L = 2..8)
[ok] h=2L: c_9(S)/h equals c_9(T)/L exactly for S = T T' in C_506, T = A^9C^9A^9G^9A^9T^9

OK: all independent B=L guard re-audit checks passed
```

The computations are evidence for the finite instances only, except where the
instance is a counterexample or the whole content of a realisable witness; the
all-parameter statements are the re-derivations in Sections 1-3.

## Ledger

- **Question.** Is the repair at `92d63f3a` of the B = L guard note correct on
  the audit findings F1-F9: do Theorems 2.2-2.3 now hold under `R >= h-9` with
  the exact range and the stated counterexamples; are Theorem 3.1's spectrum
  and pair concentration steps exact; is tag 7 correctly imported; is the
  anchor extension correctly labelled finite; are the verifier coverage, the
  `sqrt(h)/3` threshold, the tag-6 caveat and the composition restatement
  resolved; and is nothing open called proved or impossible?
- **Result.** F1 **PASS**: the repaired bound and its proof are correct, both
  counterexamples are exact (`1/2 > 81/200` at `h = 400`; `6/7 > 81/350`, rounds
  to `92` not `91`, at `h = 700`), and the summary no longer overstates the
  range. F2-F3 **PASS**: spectrum margin `801/3202`, Chebyshev
  `2563201/82124928 <= 1/32`; pair margin `401/3202`, max
  `Var(E[T|R]) = 600600/2563201`, Bernstein exponent `1136971270.9 >= 1.1e9`;
  `15/16` follows for every finite `C_0`. F4-F9 **PASS**: tag 7 imported
  (abstain Theorem A), anchor extension finite (`g = 1..12` rounding,
  `g = 1..8` margins, min vote mean `0.499686`), verifier coverage repaired,
  `h >= 156537` correct as a real-`g` shorthand (sharp integer `154568`), tag-6
  caveat `s <= 16L-3` present, composition a status restatement. Tag 9, tag 6
  and `(GUARD)` remain OPEN and are not called proved or impossible. Shipped
  verifier `106 [ok]`; my verifier `102 [ok]`; `check-research-docs` passes;
  the three branches merge cleanly into `6bbc3546` with no merge commits.
- **Epistemic class.** Independent re-audit of a research note: re-derived
  proofs, exact counterexamples, exact finite computations with an own
  verifier, and source reconciliation. No new theorem about the problem is
  claimed here.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; Definition P
  with Definition V; the audited branch definitions at their stated scopes;
  `N*` comparator knows `B` not `h`; `X5` items 1-4 imported.
- **Evidence.** Sections 1-4;
  [`verify_506_full_read_bl_guard_reaudit.py`](verify_506_full_read_bl_guard_reaudit.py)
  (exact, independent, `102 [ok]`), recorded in Section 6; the shipped
  verifier run; `check-research-docs`; the `git merge-tree` and
  `git rev-list --merges` checks.
- **Failed approaches.** Expecting the repaired dominant-run theorem to fail
  for some `R >= h-9` (none found; the only edge case is `R = h`, where the
  proof's start count is off but the deviation is `0`). Expecting
  `h >= 156537` to be the sharp integer threshold (it is `154568`). Expecting
  the written `1/2` pair deviation or a constant `E[T|R]` to be valid (the
  margin is `401/3202` and `Var(E[T|R]) = 0.23432`). Treating the tag-7
  refutation as new (abstain Theorem A already refuted it) or the `g = 1..8`
  extension as an instance of Theorems 2.2-2.3 (the range at `L = 400` is
  empty for concentration).
- **Recommended next packet.** Decide tag 9 (offset concentration surviving
  the flat profile, or a no-output proof); attack `(GUARD)` with an `O(nL)`
  composite test with uniform separation over `4^L` candidates, or a word-RAM
  lower bound; close tag 6 `(P-sound)` outside `H_q`. Within the milestone,
  the repaired dominant-run lemma is now a candidate for Lean formalization.
- **Branch and commit.** `research/506-s49-blgreaudit-20261212`, based on
  `origin/optimal-noisy` at `6bbc3546`; the verifier commit is `64423dd0` and
  this note is the following signed commit on the branch. Not merged.
