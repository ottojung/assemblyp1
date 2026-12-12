# Independent audit of the B = L guard note: the dominant-run collision, the ACAG refutation, the alignment verdict and (GUARD) (#506 milestone 2)

Status: **independent audit, not the author's note.** Session 49, 2026-12-12,
branch `research/506-s49-blgaudit-20261212`, based on `origin/optimal-noisy`
at `f5e762c6` (pulled first). Audited packet: `full-read-bl-guard-506.md` and
`verify_506_full_read_bl_guard.py` at `f832fb04` of
`origin/research/506-s49-blguard-20261212`, read out of the object store; the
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
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
with [full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) with
[full-read-blocks-abstain-audit-506.md](full-read-blocks-abstain-audit-506.md);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md);
[alignment-promise-check-506.md](alignment-promise-check-506.md) with
[alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md);
[near-periodic-final-506.md](near-periodic-final-506.md);
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md);
[x9-word-soundness-506.md](x9-word-soundness-506.md).

Companion finite verifier:
[`verify_506_full_read_bl_guard_audit.py`](verify_506_full_read_bl_guard_audit.py)
(standard library only; exact `Fraction`/integer arithmetic; no randomness; no
floating point in any decision; it imports nothing from the audited verifier).
Recorded output is in Section 6.

Labels: **proved** (argument here), **imported** (proved in an accepted note
named), **verified finite** (exact bounded computation, evidence only unless it
is the whole content of a realisable witness), **finding** (an audit
observation, blocking or non-blocking), **open**, **conjecture** (labelled,
unproved).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorems 2.2-2.3: dominant-run collision, rounding margins, exact range of `g`, `o(sqrt L)` | **FAIL as stated** (exact counterexample to both theorems); the repaired dominant-run statement **PASSES** |
| 2 | Theorem 3.1: `S = A^1001 C^200 A^200 G^200`, `C_506`, tag 7, wrong `T` at probability `>= 15/16` | **PASS with repair** (two concentration steps repaired; the verdict is not new) |
| 3 | Anchor extension `g = 1..8` at `L = 400`, tag 8 | **PASS with repair** (exact finite computation, not the cited theorems) |
| 4 | OPEN verdicts (tag 9, tag 6, `(GUARD)`), weakest abstention, composition | **PASS** (minor findings) |
| 5 | Shipped verifier, independent verifier, merge into the newest `origin/optimal-noisy` | **PASS** |

No blocking defect was found in the two refutations or in the open verdicts.
Finding F1 is a blocking defect in the *statement* of Theorems 2.2-2.3 as
written; F2-F3 are gaps in the written proof of Theorem 3.1 that the exact
computation repairs; F4-F9 are non-blocking.

## 1. Theorems 2.2-2.3 (item 1)

### 1.1 What is re-derived

The setting is `h = L + g`, a circular word `S` with a run of length `R >= g`,
and `T` the word obtained by deleting `g` consecutive letters from that run.
The front-end expectation

```
E[Dhat_c] = (1/h) sum_{d in Z_h} D_c(R_d),   R_d = S \ [d, d+g),
```

is Lemma 3.1 of the anchor soundness note, and I re-derived it from
`sum_y K(a,y) Mtilde(c,y) = 56 [a = c]` coordinatewise. Lemma 2.1
(`|D_c(R_1) - D_c(R_2)| <= 2(g+k-1)`) I checked by exhaustive enumeration over
all binary words `h <= 7`, all `g`, all block pairs and all `k`; no violation.
The deletion identity `R_d = T` for the `R-g+1` starts inside the run is
correct (deleting from a homopolymer run has no other effect).

### 1.2 The error

The proof then writes

```
|E[Dhat_c] - D_c(T)|
  <= (h - (R-g+1))/h * 2(g+8)
  <= (g+8)/h * 2(g+8) = 2(g+8)^2/h,
```

"using `R >= g` only to make `R-g+1 >= 1` and `h-(R-g+1) <= h`". The second
displayed inequality needs `h - (R-g+1) <= g+8`, i.e. `R >= h-9`; it does not
follow from `R >= g`. The proof as written establishes only
`|E[Dhat_c] - D_c(T)| <= 2(g+8)`, which is far too weak for rounding.

### 1.3 Counterexample (exact)

Take `S = A^R C^c`, `g = 1`, and `T = A^{R-1} C^c` (delete one `A` from the
`A`-run, so `R >= g`). For the `9`-mer `A^9`:

```
E[Dhat_{A^9}] = R - (9R+8c)/h,    D_{A^9}(T) = R-9,
deviation = c/h,                 2(g+8)^2/h = 162/h.
```

With `(R,c) = (200,200)`, `h = 400`: deviation `1/2 > 81/200`. With
`(R,c) = (100,600)`, `h = 700`: deviation `6/7 > 81/350`, and
`8(g+8)^2 = 648 <= 700 = h`, so Theorem 2.3's hypothesis holds while the
mixture rounds to `92` at `A^9`, not to `D_{A^9}(T) = 91`: Theorem 2.3 is
false as well.

The note's *own* ACAG witness is a further counterexample to the stated
Theorem 2.2: its maximum deviation is `0.24984 > 2*81/1601 = 0.10119`
(`R = 1001`, `h = 1601`, `g = 1`).

### 1.4 Repair, exact range of `g`, and `o(sqrt L)`

**Repair (proved).** Replace the hypothesis `R >= g` by `R >= h-9` in
Theorems 2.2-2.3 (or state the general bound
`((h-R+g)/h) * 2(g+8)`). Then `h-(R-g+1) <= g+8`, the displayed inequality is
correct, and the conclusion `2(g+8)^2/h` follows. This is exactly the
"dominant run" of Corollary 2.4 and the setting of the anchor and ACAG
witnesses (`h-R = 9` and `600`; only the first is covered). I checked the
repaired bound exactly on the anchor word for `g = 1..12`.

**Exact range.** The rounding condition is `4(g+8)^2 < h` and the
concentration condition is `8(g+8)^2 <= h`, i.e. `g <= sqrt(h/8) - 8`. At
`h = 1601` this is `g <= 6`; at `h = 401` (`L = 400`) it is empty. The
summary's "`g = O(sqrt h)`" is loose but true with the explicit constant; "`h =
L + o(sqrt L)`" is eventually inside the range. Corollary 2.4's parenthetical
"`g <= sqrt(h)/3`" implies the condition only for `h >= 156537` (for
`h > 4608` the condition is equivalent to
`h^2 - 156672 h + 21233664 >= 0`, which is negative at `h = 401` and positive
from `156537`).

## 2. Theorem 3.1 (item 2)

### 2.1 What reproduces exactly

My verifier enumerates all `1601` deletion starts directly (no run classes,
no code from the audited verifier) and reproduces every load-bearing number:

- `S = A^1001 C^200 A^200 G^200` is primitive and has a singleton own-length
  `1600`-spectrum fibre (all `1599`-mers distinct; the order-`1599` de Bruijn
  successor map is one cycle through all `1601` vertices);
- the exact mixture over all deletions rounds to `D(T)` with maximum
  fractional distance `0.24984` (margin `0.25016`);
- the parse is `(m_2, m_4, S_A) = (200, 200, 1200)`, `S_A+m_2+m_4 = 1600`,
  support exactly the `35` four-block windows;
- the pair means have fractional parts at most `0.37477`, and the rounded
  vector `V(s)` matches for exactly one `s in [200,1000]`, namely `s = 1000`;
  the nearest competitor `s = 999` is at `L1` distance `4`;
- `T = A^1000 C^200 A^200 G^200` is balanced and is not a rotation of `S`
  (lengths differ); the candidate's exact spectrum equals the estimated one.

So the branch does parse, does uniquely match `s = 1000`, and does output
`T`; the tag-7 checks (i)-(v) of the blocks note pass. **This part is
confirmed.**

### 2.2 Spectrum concentration: wrong citation (repaired)

Step 4 of the proof says "The spectrum estimate is exact apart from
probability `<= 1/32` by Theorem 2.3 (the margin is `0.2502 >= 1/4`)". By
Section 1, Theorem 2.3 is false as stated and its proof does not apply to
this witness (`R = 1001`, not `h-O(1)`), so the citation is invalid. The conclusion is nevertheless true:
Chebyshev with the exact margin gives
`2^18 L^2 alpha^18/(n0 * 0.25016^2) = 0.031211 <= 1/32`, and independently the
blocks branch's imported front end at exponent `u+2 = 5` gives error
`2^-5 = 1/32` at `n >= 24000 L(3+ln L) >= 14000 L(5+ln L)`. The repair is to
cite one of these, not Theorem 2.3.

### 2.3 Pair concentration: two gaps (repaired)

The note says the per-read variance bound of the blocks note "applies
verbatim at `h = L+1`" because it conditions on the latent start. The
blocks-note step uses `E[T|R] = Q_d(G,C)` **constant in `R`**. At `h = L+1`
it is not constant: the read is `S` minus one letter, and
`Var(E[T|R])` is up to `0.2344` at the computed lags (exact). The correct
conclusion is `Var(T) <= 3L alpha^4 + Var(E[T|R])`; the extra term is
harmless (even the crude bound `Var(E[T|R]) <= L^2` leaves a Bernstein
exponent above `19` at `n >= 24000 L(3+ln L)`, far above `ln(34*32)`).

Second, the note uses a deviation of `1/2`. But two of the pair means have
fractional part `0.62523`, so the rounding margin is `0.12523 < 1/2`: a
`1/2` deviation can flip the rounded value. With the exact per-lag variances
and the true margins the Bernstein exponent is at least `1.1 x 10^9` at
`n >= n0`, so the pair vector rounds correctly with failure far below
`1/32`. The written argument needs this repair; the conclusion stands.

The final `1 - 1/32 - 1/32 = 15/16 > 1/8` is then correct.

### 2.4 The verdict is not new

`full-read-blocks-abstain-506.md` Theorem A (independently audited in
`full-read-blocks-abstain-audit-506.md`, on `origin/optimal-noisy`) already
proves that the ACAG tag-7 branch has no full `(P-sound)` clause at any
`C_0`, with the different `L = 1600`, `h = L+1` family
`S_a = A^a C^975 A^{423-a} G^203`. `shared-verify-composition-506.md` already
records the branch as "full refuted". The audited note neither cites this
nor explains why a second witness is needed, and its "REFUTED (new)" label is
wrong. The correct label is "REFUTED (imported), independently reconfirmed
with a new witness"; the new witness and its arithmetic are valid.

## 3. The `g = 1..8` extension and tag 8 (item 3)

### 3.1 The extension

For `S_g = A^9 C^{391+g}` and `T = A^9 C^{391}` (`L = 400`), I checked
`g = 1..8` exactly: `S_g in C_506` (primitive, singleton fibre), the mixture
rounds to `D(T)`, the exact rounding margin is `0.4776, 0.4552, 0.4330,
0.4109, 0.3889, 0.3670, 0.3452, 0.3235`, and the Chebyshev union at
`n0 = 10^14` is `0.00471 ... 0.01025 <= 1/32`. With the exact false-match
weight `W_false` (at most `W_0 + 9/(401 60^9)`), the vote mean is at least
`0.499686 > gap/2 + 1/4 = 0.49092`. So the extension's conclusion is correct
for `g = 1..8`, and `g = 9..12` are not in `C_506` (the `399`-mer `C^399`
repeats).

**Finding (non-blocking).** The extension is *not* an instance of Theorems
2.2-2.3: `4(g+8)^2 < 401+g` holds only for `g = 1,2`, and
`8(g+8)^2 <= 401+g` holds for no `g >= 1`. The section's attribution "Theorem
2.2 gives the rounded spectrum ... and Theorem 2.3 the concentration" is
therefore wrong for `g = 3..8`; those cases are exact finite computations
(rounding, Chebyshev at the exact margins, vote mean), as the status line
partly says ("verified finite for the vote side") but not for the spectrum.
The shipped verifier checks only `g in {1,2,3,4,6,8,10,12}` (not `1..12` as
Section 7 says), and checks no Chebyshev bound per `g`; my verifier checks
all of `1..8`.

### 3.2 Tag 8

The tag-8 statements are imported, and the import is correct: on
`Dhat = D(S')` with `S' = A^9 C^391`, `S'` is R1 (I rechecked every `G_9`
vertex has at most one non-loop out-edge) and `S' in C_506`, so `D(S')` has
the unique realization `[S']` and the Euler check accepts it. The `h = 2L`
refutation in `full-read-length-guard-506.md` Theorem 5 is also correctly
quoted. No new claim is made here.

## 4. The OPEN verdicts, the abstention and the composition (item 4)

### 4.1 Tag 9

**OPEN is correct, and the flat-profile obstruction is verified.** For
`T = A^9 C^{391}`, `k = ceil(ln 400) = 6`, `beta = 29/813`, I recomputed the
exact `W_d`: minimum `372.148`, maximum `388.428 > L/10 = 40`, so `(H)` fails.
The lower bound `W_d >= L-2(k+8)` is correct: a length-`k` window differs
from its shift only if one of the two windows meets the `A`-run, which
happens for at most `2(9+k-1) = 2(k+8)` starts, and `beta^H > 0` on the
others. The vote ratio `L/(L-2(k+8)) <= 2` holds for `L >= 4(k+8)`. `T` is
R1, so the tag-9 check accepts `D(T)`. The note does not claim the decoder
emits `T`; it states the exact missing step. **No overclaim.**

### 4.2 Tag 6 and (GUARD)

Tag 6: **OPEN** is consistent with `near-periodic-final-506.md`, which proves
`(P-complete)` on `H_q` only within its audited range and leaves `(P-sound)`
outside `H_q` unproved. The guard note omits the audited range caveat
(`(P-complete)` holds for `s <= 16L-3`); non-blocking.

`(GUARD)`: the statement quoted in Section 4.1 is verbatim the strong form of
`full-read-length-guard-506.md` Section 6.1, and the verdict **OPEN** with
"neither the positive statement nor its impossibility is proved" is exactly
right. The listed obstructions (exact-match counts, threshold order-`L` law,
fixed-span marginals, cyclic fixed-order spectrum, linear window law at
`h = 2L`) are correctly attributed; the cyclic-spectrum obstruction inherits
the Theorem 2.2 repair of Section 1 (it is fine for dominant runs and for the
`h = 2L` doubled family). I rechecked the linear-window identity
`E[count]/ (L-k+1) = c_k(w)/h` exhaustively on binary words, and the `h = 2L`
ambiguity: `T, T'` have identical `9`-spectra, `S = T T'` is primitive with
a singleton `L`-fibre, `c_9(S) = 2 c_9(T)`, hence `c_9(S)/h = c_9(T)/L`
exactly.

### 4.3 The weakest abstention

The slice restriction `B = L` is sound (every truth in the quantifier has
`h = L`, so the proved slice `(P-sound)` applies) and is the weakest of the
named proved-sound rules that keeps a nonempty `(P-complete)`. What it loses
is the `B > L` part of `R0`, i.e. the uniform-in-`B` target on `R0`. Minor
imprecision: at `B = L` the surviving composition covers only
`H_V u H_ACAG^bal`, a proper subset of `H_10`, so `X10'` is not discharged
even on the slice; the note does say `X10'` stays open.

### 4.4 The composition

`U_aud''' = {L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^2` and
`C = 2^4149` match `x9-word-soundness-506.md` Theorem 6.1, and
`ceil(2^4148 N*) <= 2^4149 N*` since `N* >= 1`. The statement that tags 7, 8
and 11 are removed as possible discharges is correct as a status. **Finding
(non-blocking):** it is not a change made by this note. Tag 11 was refuted in
`full-read-bl-anchor-soundness-506.md`, tag 8 in `full-read-length-guard-506.md`
Theorem 5, and tag 7 in `full-read-blocks-abstain-506.md` Theorem A, all
accepted notes on `origin/optimal-noisy`. So the section's "Changed" is a
restatement; nothing new is covered and no constant changes.

## 5. Verifier and merge (item 5)

### 5.1 The shipped verifier

`python3 verify_506_full_read_bl_guard.py` from the audited branch runs in
`6.7 s`, prints `69 [ok]`, no `[FAIL]`, and ends
`OK: all full-read B=L guard checks passed`. It uses exact `Fraction`
arithmetic in its decisions. Its coverage is narrower than the note's
Section 7 text in the places recorded above (anchor `g` values, no per-`g`
Chebyshev, no pair margin), but every check it performs passes.

### 5.2 My verifier

[`verify_506_full_read_bl_guard_audit.py`](verify_506_full_read_bl_guard_audit.py)
imports nothing from the shipped verifier and reimplements every check from
the definitions: `92 [ok]` in about `12 s`, no `[FAIL]`, ending
`OK: all independent B=L guard audit checks passed`. It reproduces the key
numbers: anchor margins and vote mean, ACAG parse `(200,200,1200)`, mixture
margin `0.24984`, unique split `1000` with competitor distance `4`, flat
profile `372.148 .. 388.428`, `h = 2L` spectrum equality, composition
bookkeeping, and it records the Theorem 2.2/2.3 counterexample
`S = A^R C^c` (deviation `c/h`).

### 5.3 Merge

The branch is a single commit `f832fb04` whose parent is
`f5e762c6 = origin/optimal-noisy` (the newest tip, refetched). Hence the
merge is a fast-forward: `git rev-list --merges origin/optimal-noisy..f832fb04`
is `0`, and `git merge-tree --write-tree origin/optimal-noisy f832fb04`
exits `0` with tree `ac944d09bf39b8812621b7c40c62e8184fb54ee6`. Clean, no
merge commits in range.

## 6. Recorded output of the audit verifier

`python3 docs/research/verify_506_full_read_bl_guard_audit.py`:

```
== [A] channel constants ==
[ok] K row sums to 1
[ok] K M = I (diagonal)
[ok] K M = I (off-diagonal)
[ok] alpha^18 < 3
== [B] C_506 membership of the witnesses ==
[ok] anchor witness |S| = L+1, candidate |T| = L
[ok] anchor witness and candidate primitive
[ok] anchor witness and candidate have singleton L-fibre (single de Bruijn cycle)
[ok] ACAG witness |S| = 1601, |T| = 1600
[ok] ACAG witness primitive
[ok] ACAG witness singleton L-fibre (single de Bruijn cycle)
[ok] ACAG candidate is not a rotation of the witness (lengths differ)
[ok] pair witness L = 54, h = 108 = 2L
[ok] block pair T, T' have identical cyclic 9-spectra
[ok] pair witness S = T T' and T primitive
[ok] pair witness S = T T' has singleton L-fibre
[ok] cyclic 9-spectrum of S = T T' is exactly 2 D_9(T)
== [C] dominant-run mixtures and the exact range of g ==
[ok] Lemma 2.1 |D_c(R_1)-D_c(R_2)| <= 2(g+k-1) (all binary h<=7)
[ok] L=400 g= 1: rounded mixture is D(T) (max frac dist 0.0224)
[ok] L=400 g= 2: rounded mixture is D(T) (max frac dist 0.0448)
[ok] L=400 g= 3: rounded mixture is D(T) (max frac dist 0.0670)
[ok] L=400 g= 4: rounded mixture is D(T) (max frac dist 0.0891)
[ok] L=400 g= 5: rounded mixture is D(T) (max frac dist 0.1111)
[ok] L=400 g= 6: rounded mixture is D(T) (max frac dist 0.1330)
[ok] L=400 g= 7: rounded mixture is D(T) (max frac dist 0.1548)
[ok] L=400 g= 8: rounded mixture is D(T) (max frac dist 0.1765)
[ok] L=400 g= 9: rounded mixture is D(T) (max frac dist 0.2176)
[ok] L=400 g=10: rounded mixture is D(T) (max frac dist 0.2585)
[ok] L=400 g=11: rounded mixture is D(T) (max frac dist 0.2993)
[ok] L=400 g=12: rounded mixture is D(T) (max frac dist 0.3398)
[ok] Theorem 2.3 range at h=1601: 8(g+8)^2 <= h iff g <= 6 (got 6)
[ok] Theorem 2.3 range at h=401 (L=400) is empty
[ok] Corollary 2.4 parenthetical g <= sqrt(h)/3 gives 8(g+8)^2 <= h only for h >= 156537 (it fails at h = 401)
[ok] Theorem 2.2 is FALSE as stated: h=400, S=A^200 C^200, R=200, g=1: |E[Dhat_{A^9}]-D_{A^9}(T)| = 1/2 > 81/200 = 2(g+8)^2/h
[ok] Theorem 2.2 is FALSE as stated: h=700, S=A^100 C^600, R=100, g=1: |E[Dhat_{A^9}]-D_{A^9}(T)| = 6/7 > 81/350 = 2(g+8)^2/h
[ok] Theorem 2.3 is FALSE as stated: h=700, S=A^100 C^600, g=1 satisfies 8(g+8)^2 <= h, but the mixture rounds to 92 at A^9, not D_{A^9}(T) = 91
[ok] repaired Theorem 2.2 (run R >= h-9) holds on the anchor word for g=1..12
[ok] Theorem 2.2 is FALSE on the note's ACAG witness: max deviation 0.24984 > 0.10119
[ok] ACAG direct mixture rounds to D(T) (max frac dist 0.2498)
== [D] anchor (tag 11) static checks and the g = 1..8 extension ==
[ok] T has exactly one A^9
[ok] W(A^9) over D(T) = 0.0338983051 <= 1/20
[ok] A^9 is the lexicographically least admitted unique 9-mer (14 admitted)
[ok] gap = 2891/6000
[ok] g=1: S_g in C_506
[ok] g=1: rounds to D(T), exact margin 0.4776, Chebyshev union 0.00471 <= 1/32
[ok] g=2: S_g in C_506
[ok] g=2: rounds to D(T), exact margin 0.4552, Chebyshev union 0.00518 <= 1/32
[ok] g=3: S_g in C_506
[ok] g=3: rounds to D(T), exact margin 0.4330, Chebyshev union 0.00572 <= 1/32
[ok] g=4: S_g in C_506
[ok] g=4: rounds to D(T), exact margin 0.4109, Chebyshev union 0.00636 <= 1/32
[ok] g=5: S_g in C_506
[ok] g=5: rounds to D(T), exact margin 0.3889, Chebyshev union 0.00710 <= 1/32
[ok] g=6: S_g in C_506
[ok] g=6: rounds to D(T), exact margin 0.3670, Chebyshev union 0.00797 <= 1/32
[ok] g=7: S_g in C_506
[ok] g=7: rounds to D(T), exact margin 0.3452, Chebyshev union 0.00900 <= 1/32
[ok] g=8: S_g in C_506
[ok] g=8: rounds to D(T), exact margin 0.3235, Chebyshev union 0.01025 <= 1/32
[ok] g=1..8: vote mean >= 0.499686 > gap/2 + 1/4 (exact W_false)
[ok] g=9: not in C_506 (C^399 repeats)
[ok] g=10: not in C_506 (C^399 repeats)
[ok] g=11: not in C_506 (C^399 repeats)
[ok] g=12: not in C_506 (C^399 repeats)
== [E] ACAG (tag 7) witness ==
[ok] 14 grid lags d = m_4 + x, x = 0,100,...,1300
[ok] parse (m_2,m_4,S_A) = (200,200,1200)
[ok] parse S_A + m_2 + m_4 = L
[ok] support is exactly the four-block pattern (35 windows)
[ok] candidate spectrum equals the estimated spectrum (check (ii))
[ok] pair vector matches exactly one split: s = [1000]
[ok] pair vector equals V(s) at s = 1000
[ok] nearest competing split s=999 has L1 distance 4
[ok] pair rounding at the TRUE margins (min 0.12523) fails with probability <= 1/32 (exact variances, Bernstein at n >= n0: min exponent 1.1e+09)
[finding] the pair means have a rounding margin as small as 0.12523 < 1/2, so the note's written 1/2-deviation Bernstein argument does not by itself establish the rounded pair vector (the exact-variance bound above does)
[finding] E[T|R] is not constant at h = L+1: max_lag Var(E[T|R]) = 0.2343, so the blocks-note step 'Var(T) <= 3L alpha^4' needs the extra term
== [F] concentration arithmetic ==
[ok] L=400: Chebyshev union at n0 (margin 1/4) <= 1/32
[ok] L=400: n0 above the front-end threshold
[ok] L=400: n0 above the 24000 L(t+ln L) branch scale (using ln L <= 8)
[ok] L=1600: Chebyshev union at n0 (margin 1/4) <= 1/32
[ok] L=1600: n0 above the front-end threshold
[ok] L=1600: n0 above the 24000 L(t+ln L) branch scale (using ln L <= 8)
[ok] pair Bernstein denominator with the 3L alpha^4 variance <= 33
[ok] tag-7 wrong-emission probability >= 15/16 > 1/8
== [G] alignment (tag 9): flat-profile obstruction ==
[ok] W_d(T) >= L-2(k+8) for every d != 0 (exact min 372.1480)
[ok] (H) fails on T: exact max W_d = 388.4280 > L/10 = 40
[ok] vote ratio L/(L-2(k+8)) <= 2 (flat profile)
[ok] T is R1, so the tag-9 check accepts D(T)
== [H] composition constants ==
[ok] U_aud''' roster matches x9-word-soundness Theorem 6.1
[ok] 125 * 1.4e13 = 1.75e15 < 2^4148
[ok] 2^4148 + 1 <= 2^4149
[ok] 125 c_7(2) < 2^4148
[ok] 125 C_0,7(2) < 2^4148
== [I] (GUARD): linear-window identity and the h = 2L ambiguity ==
[ok] read k-mer marginal = c_k(w)/h exactly (all binary S, h<=7, L<=h, k<=3)
[ok] h=L+1: no primitive binary S has every 2-mer count divisible by L+1 (L<=8)
[ok] h=2L: c_9(S)/h equals c_9(T)/L exactly (S = T T', both in C_506)

OK: all independent B=L guard audit checks passed
```

The computations are evidence for the finite instances only, except where the
instance is a counterexample (Theorems 2.2-2.3) or the whole content of a
refutation (the ACAG witness, whose concentration I bound separately); the
all-parameter statements are the re-derivations in Sections 1-4.

## 7. Findings

| # | Finding | Severity |
|---|---|---|
| F1 | Theorem 2.2 is false with `R = 200`, `h = 400` (counterexample `S = A^200 C^200`, `g = 1`, `T = A^199 C^200`: deviation `1/2 > 81/200`), and Theorem 2.3 is false as stated (`S = A^100 C^600`, `h = 700`, `g = 1` satisfies `8(g+8)^2 <= h` but rounds to `92`, not `91`, at `A^9`). The proof needs `R >= h-9`; with that repair both hold. | blocking for the stated theorems; repaired form passes |
| F2 | Theorem 3.1 step 4 cites Theorem 2.3, which is invalid at `R = 1001`; the exact margin `0.25016` (Chebyshev `0.031211 <= 1/32`) or the imported front end gives the same bound. | blocking step; repaired |
| F3 | The pair Bernstein argument uses a `1/2` deviation (the minimum margin is `0.12523`) and assumes `E[T|R]` constant (it is not at `h = L+1`; `Var(E[T|R]) <= 0.2344`). With exact variances and margins the exponent is `>= 1.1e9`. | blocking step; repaired |
| F4 | Tag 7's full `(P-sound)` was already refuted in the audited `full-read-blocks-abstain-506.md` Theorem A; "REFUTED (new)" is wrong and the source is not cited. The new witness is valid. | non-blocking (novelty) |
| F5 | The `g = 1..8` extension is attributed to Theorems 2.2-2.3, which cover only `g = 1,2` (rounding) and no `g` (concentration) at `L = 400`; it is an exact finite computation. | non-blocking |
| F6 | The note's Section 7 says the verifier checks `g = 1..12`; it checks `{1,2,3,4,6,8,10,12}`, and no per-`g` Chebyshev or pair-margin bound. | non-blocking |
| F7 | Corollary 2.4's "e.g. `g <= sqrt(h)/3`" needs `h >= 156537`. | cosmetic |
| F8 | The tag-6 row omits the audited `(P-complete)` range caveat `s <= 16L-3`. | cosmetic |
| F9 | The composition's "Changed" (tags 7, 8, 11 removed) is a restatement of already accepted refutations, not a change made here. | cosmetic |

## 8. Limitations

- The counterexample of F1 is a proof for the stated theorem, not a claim
  that the dominant-run mechanism is wrong: the repaired theorem is what the
  anchor and (for the spectrum) the ACAG witness use, and the ACAG rounding is
  confirmed exactly.
- The concentration repairs of F2-F3 are checked for the two witnesses in
  the note, not for every word; they are finite computations at those
  instances.
- Tag 9's decoder output is not decided here either; the OPEN verdict is
  confirmed, not resolved.
- `(GUARD)` is untouched: no new positive test and no impossibility is
  proved here.
- The merge test is against the tip fetched at audit time; the branch has
  not been merged.
- No Lean, no milestone claim, no lower bound.

## Ledger

- **Question.** Is `full-read-bl-guard-506.md` at `f832fb04` correct: do
  Theorems 2.2-2.3 give the dominant-run length collision with the stated
  margins and range of `g`; is the tag-7 ACAG refutation realisable at
  `S = A^1001 C^200 A^200 G^200`, `L = 1600`, with a tag-7-verified wrong
  `T` at probability `>= 15/16` for every finite `C_0`; does the anchor
  extension `g = 1..8` and the tag-8 claim hold; are the tag-9, tag-6 and
  `(GUARD)` verdicts OPEN with accurate missing steps; is the weakest
  abstention the slice `B = L` and the composition unchanged; does the
  shipped verifier run, does an independent verifier reproduce the numbers,
  and does the branch merge cleanly?
- **Result.** F1: **FAIL as stated** - Theorems 2.2 and 2.3 are false with the
  exact counterexample `S = A^R C^c`, `g = 1` (deviation `c/h`), repaired
  by the hypothesis `R >= h-9`; the exact range is `8(g+8)^2 <= h` and
  `g <= sqrt(h)/3` needs `h >= 156537`. F2-F3: the ACAG witness, parse
  `(200,200,1200)`, unique split `1000` and rounding margin `0.24984` all
  reproduce exactly, but the spectrum citation is invalid and the pair
  argument has the wrong deviation and a non-constant mean; both repair to
  failure probabilities far below `1/32`, so `T` is emitted tag-7-verified at
  probability `>= 15/16`. The verdict is not new (blocks-abstain Theorem A).
  F5: the `g = 1..8` extension holds exactly but is finite computation, not
  Theorems 2.2-2.3; tag 8 is correctly imported. The OPEN verdicts for
  tag 9 (flat profile `372.148..388.428 > 40`), tag 6 and `(GUARD)` are
  accurate (F8 is cosmetic), and the slice abstention with unchanged
  `U_aud'''`, `C = 2^4149` is correct (F9 is cosmetic). Shipped verifier: `69 [ok]`, `6.7 s`; independent verifier
  `92 [ok]`, `12 s`; merge fast-forward, `0` merge commits.
- **Epistemic class.** Independent audit of a research note: re-derived
  proofs, exact counterexamples (F1), exact finite computations (own
  verifier), and source reconciliation. No new theorem about the problem is
  claimed here.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; Definition P
  with Definition V; the audited branch definitions at their stated scopes;
  `N*` comparator knows `B` not `h`; `X5` items 1-4 imported.
- **Evidence.** Sections 1-5; `verify_506_full_read_bl_guard_audit.py`
  (exact, independent, `92 [ok]`), recorded in Section 6; the shipped
  verifier run; the `git merge-tree` and `git rev-list --merges` checks.
- **Failed approaches.** Expecting Theorem 2.2 to hold for an arbitrary run
  (it fails already at `R = L`); expecting the ACAG spectrum rounding to
  follow from the dominant-run collision (the run is `5h/8`, so it does not);
  expecting a `1/2`-deviation pair bound to round the pair vector (the margin
  is `0.125`); treating `E[T|R]` as constant at `h = L+1`; treating the tag-7
  refutation as new.
- **Recommended next packet.** (i) Repair the statement of Theorems 2.2-2.3
  to `R >= h-9` (or the general `((h-R+g)/h) 2(g+8)` bound) and re-audit the
  corollary; (ii) decide tag 9 (offset concentration surviving a flat
  profile, or a no-output proof); (iii) attack `(GUARD)` with an `O(nL)`
  composite test with uniform separation over `4^L` candidates, or a
  word-RAM lower bound; (iv) a branch-specific abstention proof for tags 6
  and 9.
- **Branch and commit.** `research/506-s49-blgaudit-20261212`, based on
  `origin/optimal-noisy` at `f5e762c6`; this note and its verifier are
  committed on the branch (signed) and pushed to origin. Not merged.
