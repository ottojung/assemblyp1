# Independent audit of the `X8'` spectrum note and its folded repairs (#506 milestone 2, `X8'`, `L >= 400`)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-r2wsaudit-20261212`, based on the newest
`origin/optimal-noisy` at `6bbc3546`. I wrote neither the audited note nor its
verifier. Audited objects: `docs/research/r2-open-wspec-506.md` and
`docs/research/verify_506_r2_open_wspec.py` at `8700ae78`, and the edits of
`2b7182eb` to [r2-open-wstar-506.md](r2-open-wstar-506.md),
[r2-open-wlist-506.md](r2-open-wlist-506.md) and
[verify_506_r2_open_wstar.py](verify_506_r2_open_wstar.py), on
`origin/research/506-s49-r2wspec-20261212` (base `75298f68`). Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion. **Full
`X8'` and milestone 2 remain open.**

Erratum (2026-12-12): `(SUP)` as stated is now known to be false and `(SUP')` is open; see [r2-sup-algorithm-506.md](r2-sup-algorithm-506.md) (independently audited on `research/506-s50-supaudit-20261212`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Folded repairs match the re-audit's residuals; the edited verifier checks all four letter differences and passes | **PASS for R1-R4 and the stale premise; PASS with repair for the wording repair** (the "underlying window" direction is right, the retained `B^3` is not: the underlying-window count gives `B^3/L`; see item 2). `verify_506_r2_open_wstar.py` checks `A, C, G, T` (the last two share one expression) and still prints 2138 exact checks |
| 2 | Re-derive the new note's proved lemmas | **FAIL for Lemma 4.1** (the per-window exponent is `B^3/L`, not `B^3`; exact gap below). **PASS** for Lemmas 3.1, 3.2, 3.3, 4.2, Proposition 3.4, Proposition 5.2 and Lemma 5.1; **PASS with repair** for Lemma 4.3 (it needs `|S| <= B`, which every use supplies) |
| 3 | Open items: nothing open called proved; witnesses tested against the certificate gates; the `Theta(L^2)` obstruction scoped; the Fisher heuristic labelled | **PASS with repairs**: every status is `NOT CONSTRUCTED (OPEN)` or `OPEN`; the anchor and `h = 2L` witnesses are tested correctly; the `Theta(L^2)` variance is an obstruction for the natural rival, not an impossibility; the Fisher step is labelled a heuristic. Repairs: the `h = 2L` existence at all `L >= 400` is cited to a lemma stated only at `L = 16000` (it is true via [full-read-length-guard-506.md](full-read-length-guard-506.md) Lemma 4.1), and the `(W3)` remark's "gcd 1 forces an entry 1" is false as stated |
| 4 | Run the shipped verifiers; independent exact verifier; merge safety into the newest tip; merge-commit count | **PASS**: the shipped verifiers print 204497, 2138 and 165 checks (the first independently counted by tracing `check()`); my verifier imports nothing from them and passes 260068 exact checks; `git merge-tree` into `origin/optimal-noisy` exits 0 with tree `63094251b275a318b403c3d51448af1d4162e9d9`, and there are 0 merge commits in the 2-commit branch range |

Headline: **the folded repairs match the residuals they claim to fold, the
new note's main lemmas re-derive, and the two main tasks are honestly open.**
One proved lemma is quantitatively wrong (`B^3` instead of `B^3/L`), and one
side remark has a false justification; neither changes the open/closed
status of anything. No theorem-level counterexample to the scale-free
recovery lemmas was found.

## 1. Method

I read the accepted context on `origin/optimal-noisy` at `6bbc3546`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock),
[r2-open-wstar-506.md](r2-open-wstar-506.md) with
[r2-open-wstar-audit-506.md](r2-open-wstar-audit-506.md) and
[r2-open-wstar-reaudit-506.md](r2-open-wstar-reaudit-506.md),
[r2-open-wlist-506.md](r2-open-wlist-506.md) with
[r2-open-wlist-audit-506.md](r2-open-wlist-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) (Definitions P/V,
`X5`, `X2'`), [shared-verify-composition-506.md](shared-verify-composition-506.md)
(the shared `VERIFY_u`), and the imports the audited note uses
([r2-low-distance-closure-506.md](r2-low-distance-closure-506.md),
[r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md),
[r2-open-rivals-506.md](r2-open-rivals-506.md),
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md),
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md),
[x9-branch-repair-506.md](x9-branch-repair-506.md),
[full-read-length-guard-506.md](full-read-length-guard-506.md)). I then read the
audited note and verifier at `8700ae78` and re-derived every analytic claim
from the definitions rather than from the audited arithmetic. I wrote the
independent verifier
[verify_506_r2_open_wspec_audit.py](verify_506_r2_open_wspec_audit.py)
(standard library only, no import of any shipped verifier, exact
`int`/`Fraction` throughout), ran the shipped verifiers separately, counted
the `check()` calls of the new verifier by tracing rather than trusting its
printed total, and tested the merge with `git merge-tree`. No verdict rests
on agreement between agents.

## 2. Item 1: the folded repairs

The re-audit's residual findings are [r2-open-wstar-reaudit-506.md](r2-open-wstar-reaudit-506.md)
Sec. 4 points 1-3 and Sec. 6, plus its Sec. 3 scope correction; the list
audit's are [r2-open-wlist-audit-506.md](r2-open-wlist-audit-506.md) Sec. 2.5,
Sec. 4 and findings 3-5.

### 2.1 R1: comparable, not bounded, reduced lengths

The body of [r2-open-wstar-506.md](r2-open-wstar-506.md) Sec. 5.1 now writes
`a = h_S/g`, `b = h_T/g` (coprime), `H = g max(a,b)`, `lcm = g a b`, and

```
(2lambda^4/lcm^2)/(g^2/H^4) = 2lambda^4 max(a,b)^4/(a^2 b^2)
                            = 2lambda^4 (max(a,b)/min(a,b))^2.
```

I re-derived this by substitution. It is exactly the re-audit's correction:
the general closure bound (Theorem 3.1 at `m >= 2`, whose displayed
`(2lambda)^{2m}/(8 lcm^2)` is `>= 2lambda^4/lcm^2` at `m >= 2`) only forces
**comparable** reduced lengths for an lcm-scale pair. The `F_L`
specialisation `a = 1` is correct because letter matching forces `2L | h_T`,
hence `g = 2L`; the two-block family `a = L`, `b = 2L - 1` is the witness that
"bounded" is too strong. The checklist line 6 and the status line were updated
(the status-line count is noted in Sec. 2.5). **PASS.**

### 2.2 R2: Proposition 6.1 on rotation classes

Proposition 6.1 is now a statement about a set of rotation classes, the union
bound is over "the at most `2^{c'u} - 1` non-truth classes", and the
equal-length step invokes closure Corollary 3.2 "because `T` is not a rotation
of `F_L`". This is exactly the re-audit's point 1: for a rotation `q_T = q_S`,
`C = 0`, the Chernoff bound gives no decay, and Corollary 3.2 is stated for
non-rotations. The proof re-derives with the class quotient. **PASS.**

### 2.3 R3: the Block G label, and the verifier

For `F_L = A^{L-1} C G T A^{L-3} C` and `T_L = A^L C G T A^{L-3} C` the
letter-frequency differences are exactly

```
A: -4/lcm,   C: 2/lcm,   G: 1/lcm,   T: 1/lcm,     lcm = 2L(2L+1),
```

so the full `l1` is `8/lcm`, split `4/lcm` for `A` and `4/lcm` for
`C+G+T`. The note's label now says this. The edited verifier computes `dA`,
`dC`, `dG` and uses `dG` for `T` as well (their differences are equal
because both occur once in each word), and checks `|dA| = 4/lcm`,
`|dC| + |dG| + |dG| = 4/lcm` and the total `8/lcm`. That covers all four
letters, though an explicit `dT` name would read better. I ran it: it prints
`OK: 2138 exact checks passed ...` exactly as before the edit. **PASS.**

### 2.4 R4: Remark 4.1 on non-rotation pairs

The note now says "every **non-rotation** pair of length-`L` truths (for a
rotation pair `q_T = q_S`, `C = 0`, and the two-point bound is vacuous)". This
is the re-audit's point 3, and the algebra
`t/(t+ln L) >= 3/(3+ln L)` for `t >= 3` is unchanged. **PASS.**

### 2.5 The wording repair and the stale premise

The list note now says "is the underlying window of `Omega(B^3)` reads" in
the short answer and in Sec. 5.2, as the list audit requested, and the
"not on `origin/optimal-noisy`" premise plus the "not independently audited"
status are updated. That part is **PASS**.

The retained exponent is not right, however. If `w in A` is a fixed window of
the truth, the number of reads **whose underlying window is `w`** has mean
`n m_w/h`, and `X5(2)` only gives `n >= C c_B B^4 t/L`; hence

```
n m_w/h  >=  C c_B t B^4/(L h)  =  C c_B t B^3 * (B/(L h)).
```

At `h = B` the factor is `B/(L h) = 1/L`. So what is proved is
`Omega(B^3/L)`, not `Omega(B^3)`; the old `Omega(B^3)` was correct for the
number of reads **covering a fixed position**, `nL/h`, not for the number of
reads with a fixed underlying window. The same slip is in the new note Sec. 1.3
and Lemma 4.1 (item 2 below). **PASS with repair**: either write
`Omega(B^3/L)` for the per-window count, or state the coverage form
`nL/h >= C c_B B^3 t` and say "reads covering a position", not "underlying
window".

A status-line nit: the `W*` note says "The three residual items are now
repaired" and then lists four (Sec. 5.1, Proposition 6.1, Block G,
Remark 4.1); the re-audit had three minor points plus the Sec. 5.1 scope
correction. **Repair:** say four, or "three minor points plus the scope
correction".

## 3. Item 2: the proved lemmas

| Lemma | Verdict |
|---|---|
| 3.1 primitive spectrum | **PASS** |
| 3.2 `k`-mer front-end bias | **PASS** (the "exact only at `h = L`" in the verdict table needs one line, below) |
| 3.3 minimal-multiple scale rule | **PASS** |
| 3.4 naive rule at `AACA` | **PASS** |
| 4.1 per-window read count | **FAIL**: the proved exponent is `B^3/L`, not `B^3` |
| 4.2 `(15/14)^L` conditioning | **PASS** |
| 4.3 two-point exponent at `N*` | **PASS with repair**: add the hypothesis `|S| <= B` |

### 3.1 Lemma 3.1

Suppose `m = c m'` with `c >= 2`. Flow conservation is homogeneous, so `m'` is
balanced, and its support equals that of `m`, which is connected because `S`
is one circular word. An Eulerian circuit `S'` of `m'` has length `h/c`, and
the length-`L` spectrum of `S'^c` is `c m' = m` (each period of `S'` supplies
the same windows, wrapping included). Singleton own-length fibre then makes
`S` a rotation of `S'^c`, contradicting primitivity. This uses the fibre over
**all** own-length words, not only primitive ones -- which is the definition in
[composition3-promise-506.md](composition3-promise-506.md) Sec. 1.1 ("the
multiset of the `h` length-`L` windows determines `S` up to rotation"). The
argument is correct. My verifier also checks that at `h = L` the fibre is
automatically a singleton (the spectrum is the multiset of rotations), and
the explicit `AAACAC` witness (`gcd = 2`, two Euler classes).

### 3.2 Lemma 3.2

For a read start `x`, the inverse-channel identity makes the expected
weighted `k`-mer count at offset `j` equal to the clean indicator. The linear
front end has `L-k+1` offsets, each averaging to `D_c(S)`: `((L-k+1)/h) D_c(S)`.
The cyclic front end has `L` offsets; for `j <= L-k` the offset is the
contiguous window at `x+j`, and for `j > L-k` it wraps, giving exactly

```
N_c(j) = #{x : S[x..x+k-L+j-1] = c[L-j..k-1],
                 S[x+j..x+L-1] = c[0..L-j-1]}.
```

At `h = L` every offset is a full turn of the same circle, so the cyclic
estimate is exactly `D_c(S)`, while the linear factor is
`(L-k+1)/L`, equal to 1 only for `k = 1`. I checked all of this exhaustively
for `h <= 5`, every `L <= h` and every `k <= L`.

The verdict table says "exact only at `h = L` (Lemma 3.2)". Lemma 3.2 itself
only proves exactness **at** `h = L`; the converse is true but needs one line:
summing the formula over `c` gives `sum_c E[Dhat_c] = L` while
`sum_c D_c(S) = h`, so exactness for every `c` forces `h = L`. **Repair:**
add that line, or drop "only" from the table.

### 3.3 Lemma 3.3

At `h' = h` the count error is `< 1/(2 Bcap)`, so `h` is accepted and the
rounding is `m`. For `h' < h`, if every `h' m_w/h` were an integer then
`h/gcd(h,h')` would divide every `m_w`, hence `gcd(m) = 1`, forcing
`h | h'`, impossible. So some `w` has distance `>= 1/h`; the count error is
`<= h' eta/n < 1/(2 Bcap)`, and `1/h - 1/(2 Bcap) >= 1/(2h) >= 1/(2 Bcap)`.
The proof is correct, with the strict inequality in `eta` genuinely used. My
verifier reproduces the recovery on several spectra, and the failure above the
threshold (`m = (2,1,1)`, `Bcap = 5`, `n = 40`, counts `(80/3,40/3,40/3)`:
`h' = 3` is accepted while the error `20/3` exceeds `eta = 1`).

### 3.4 Proposition 3.4

For `S = AACA`, `L = 2`, `m = (AA:2, AC:1, CA:1)`, the word is primitive and
its fibre is a singleton (`AAAC` up to rotation). With exact counts
`(n/4) m`, `h' = 5` rounds to `(3,1,1)`, which sums to 5, has gcd 1 and is
balanced; it is in fact the spectrum of `A^4 C`. The minimal rule rejects 5
(`dist(2.5, Z) = 1/2 > 1/10`) and accepts 4. Correct.

### 3.5 Lemma 4.1: FAIL

The mean of the reads with underlying window `w` is `n m_w/h`, and that part
is right. The chain then proves `n >= C c_B B^3 h t/L >= C c_B B^3 t`
(using `h <= B` for the first step and `h >= L` for the second), but the note
concludes `n/h >= C c_B B^3 t`. Dividing by `h` gives

```
n/h >= C c_B t B^3 * B/(L h),
```

not `C c_B B^3 t`. At `B = h = 2L` (an `X8'` instance: `h = 2L` is in `R2`,
`B = h`) the factor is exactly `1/L`. Concretely at `L = 400`, `B = h = 800`,
`X5(2)` gives `n >= C c_B 800^4 t/400`, so

```
n/h >= C c_B t * 800^3/400 = C c_B B^3 t / 400,
```

a factor 400 below the claimed bound. What is available in general is
`n/h >= C c_B t B^3/L` (equivalently `C c_B t B^4/(L h)`). The separate
Fisher-heuristic chain `n >= C c_B B^3 h t/L >= C c_B h^3 t` is correct,
because `B^3 h/L >= h^3` follows from `B >= h >= L`; the error is only in the
per-window division. **Repair:** `n m_w/h >= n/h >= C c_B t B^3/L`, and the
same in Sec. 1.3 and in the list note Sec. 5.2 (or state the coverage form
`nL/h >= C c_B B^3 t`). The shipped verifier's Block H check
`C*cB*8 >= 1` does not test this division.

### 3.6 Lemma 4.2

`K = lambda I + (1-lambda)J/4` has eigenvalue 1 on constants and `lambda` on
the mean-zero subspace, so `K^{tensor L}` has smallest eigenvalue
`lambda^L` and inverse norm `(15/14)^L`. The consequence is correctly
labelled a route refutation, not an impossibility. Correct.

### 3.7 Lemma 4.3

Given `n >= C_0 N*` and the audited two-point bound
`N* >= c u/C(q_S,q_g)` (from Theorem 2.6 of
[r2-composite-check-506.md](r2-composite-check-506.md): `N* D >= ((u-2) ln 2)/2`
and `D <= C`), we get `n C >= C_0 c u` with `c = ln 2/6`, because
`u/6 <= (u-2)/2` for `u >= 3`. Correct. **Repair:** the lemma omits the
hypothesis `|S| <= B`; the two-point bound is stated for both truths of length
at most `B`, and every use inside `(PSOUND)` has it. Without it the proof does
not apply (and I do not claim a counterexample).

### 3.8 The remaining statements

Proposition 5.2 is correct: a spectrum-only predicate that is complete on
valid `(g, spectrum(g))` pairs must accept `(S', spectrum(S'))` for
`S' = A^9 C^{391}`, and the predicate never sees the reads, so it cannot be a
soundness gate. Lemma 5.1 (tag 0 accepts any `(g, spectrum(g))` in the
envelope) is immediate from the shared `VERIFY_u` definition, whose envelope
is `L >= 2`, `n >= L`, `L <= |g| <= n+L+1`.

## 4. Item 3: the open items and the witnesses

**Nothing open is called proved.** The two main tasks are `NOT CONSTRUCTED
(OPEN)` in the verdict table and in the ledger, `(SUP)` and `(PSOUND)` are
named as the missing steps, `X8'` is not stated as promise-certified, and the
composition is left unchanged (`U_aud''' = U_aud''`, `C = 2^4149`, matching
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
Theorem 5.2). The one proved lemma with a wrong exponent (4.1) does not change
this.

**(W1) `S = A^9 C^{392}`, `L = 400`.** I checked the imported numerals in
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md):
`h = 401`, `S' = A^9 C^{391}`, exact expectation
`((L-8)D(S') + 9D(A^8 C^{L-8}))/(L+1)`, `392/401` and `153592/401 = 383 + 9/401`
with smallest half-integer margin `383/802`, and `n = max(ceil(C_0
N*(401,400,1/8)), 10^14)` giving the wrong tag-11 word with probability
`> 7/8`. The audit of that note also refutes tag 8 with the same witness. The
new note's use is right: tag 0 accepts `(S', spectrum(S'))`, and the witness
does not refute a branch that estimates the exact `L`-spectrum. It correctly
notes `S not in R2` at `L = 400` (`401 < 480`) but that `(P-sound)`
quantifies over all truths `|S| <= B`.

**(W2) `h = 2L`, two close starts.** [x9-branch-repair-506.md](x9-branch-repair-506.md)
Theorem 3.3 is exactly at `L = 16000`, `h = 32000`, `u = 3`: the repaired
separated branch emits a tag-0 verified word that is not a rotation with
probability `> 1/8` for every finite `C_0`. The new note quotes this correctly,
and `2L` is in `R2` there. I checked the elementary structure separately: the
windows at distance `L` differ in one position and the merged support has `L`
entries.

**(W3) identical windows.** The period argument is correct: at `h = 2L`,
`W_i = W_{i+L}` for all `i` forces period `L`, i.e. imprimitivity, excluded by
`C_506`. But the sentence "`gcd(m) = 1` ... forces another entry
`m_{w'} = 1`" is false as stated: `m = (2,3,5)` has gcd 1, an entry `>= 2`,
and no entry 1. Whether a `C_506` spectrum with all entries `>= 2` and gcd 1
exists is not settled here, but the stated implication does not prove it, and
Lemma 3.3 does not need an entry 1 (it uses `gcd(m) = 1` for every `h' < h`, as
my verifier checks on `m = (2,3,5)`). **Repair:** delete "forces another entry
`m_{w'} = 1`" and say the scale test uses `gcd(m) = 1`.

**The `h = 2L` existence citation.** Sec. 3.2 says "At `L >= 400` ... `C_506`
contains `h = 2L` truths (... with probability at least `1/32`;
[x9-branch-repair-506.md](x9-branch-repair-506.md) Lemma 3.2)". That lemma is
stated and proved at `L = 16000` only, so the citation does not cover all
`L >= 400`. The conclusion is true for every `L >= 18` by
[full-read-length-guard-506.md](full-read-length-guard-506.md) Lemma 4.1
(`S = A^a C A^b C` with `8 <= b < (L-2)/2` is in `C_506`), but the `1/32`
random construction is the `L = 16000` one. **Repair:** cite the guard lemma
for existence, or restrict the `1/32` sentence to `L = 16000`.

**The `Theta(L^2)` window-variance obstruction.** It is stated as an
obstruction for the natural insertion rival ("the natural insertion rival has
`chi2` of order `g^2 L^2/H^4`, a factor `L` above the target") and the note
adds "No `O(nL)` tag with (ii) over all truths is constructed here; none is
refuted either." That is the right scope: an obstruction for a method, not an
impossibility. The variance identity it imports is correct (I re-derived it:
`Var_X(N_a(X)) = L f(1-f) + 2 sum_{d=1}^{L-1}(L-d)(p_d(a,a)-f^2)`).

**The Fisher heuristic.** It is explicitly "recorded as a heuristic, not a
theorem", and the ledger repeats the label. One nit inside it: the
two-component Fisher eigenvalue is exactly `1/(theta(1-theta))` only for
orthogonal components; in general it is
`sum_y (q_1-q_2)^2/(theta q_1 + (1-theta) q_2)`, which is smaller (e.g.
`4/3` instead of `4` for `q_1 = (1,0)`, `q_2 = (1/2,1/2)`, `theta = 1/2`).
This does not affect the labelled heuristic status.

## 5. Item 4: verifiers and merge safety

**Shipped verifiers.**

* `verify_506_r2_open_wspec.py`: prints
  `OK: 204497 exact checks passed (r2-open-wspec-506)` in 5.9 s; tracing
  `check()` in a fresh run counts exactly 204497, so the number is not merely
  asserted.
* [verify_506_r2_open_wstar.py](verify_506_r2_open_wstar.py) (edited): prints
  `OK: 2138 exact checks passed (blocks A-I and the read-law checks in J),
  block J ratios are float evidence`.
* [verify_506_r2_open_wlist.py](verify_506_r2_open_wlist.py): prints
  `OK: 165 exact checks passed (A-F, H and I exact; G exhaustive reads with
  60-digit Decimal Chernoff exponents, no sampling)` in 18.6 s.

**My verifier.** [verify_506_r2_open_wspec_audit.py](verify_506_r2_open_wspec_audit.py)
imports none of them and passes 260068 exact checks in about 6 s. It
re-derives the channel constants (`E_{q0} r^2 = 46327/855`), the
primitive-spectrum lemma on exhaustive small words plus `AAACAC`/`AACA`, the
`k`-mer bias formulas and the total identity, the minimal-multiple rule and its
threshold failure, the `AACA` candidate (including that `(3,1,1)` is the
spectrum of `A^4 C`), the `h = 2L` scale test and `2L in R2`, the `(15/14)^L`
conditioning, the two-point algebra, the anchor numerals (`392/401`,
`383/802`, `383 + 9/401`), the folded Block G `l1` split at `L = 12, 400`, and
the true read law (`AC`, `AA`: `S_w = 2/57`; normalisation). It also records
the exact `B^3/L` gap of Lemma 4.1 and the false gcd implication.

**Merge safety.** With the newest `origin/optimal-noisy` at `6bbc3546`:

| fact | value |
|---|---|
| audited branch | `origin/research/506-s49-r2wspec-20261212` at `8700ae78` |
| merge-base | `75298f68` |
| commits in `origin/optimal-noisy..8700ae78` | 2 |
| merge commits in that range | 0 |
| `git merge-tree --write-tree origin/optimal-noisy 8700ae78` | exit 0, tree `63094251b275a318b403c3d51448af1d4162e9d9` |
| files changed vs base | the two added (`r2-open-wspec-506.md`, `verify_506_r2_open_wspec.py`) and the three edited (`r2-open-wstar-506.md`, `r2-open-wlist-506.md`, `verify_506_r2_open_wstar.py`) |

The branch is based on the older tip `75298f68`, but the newest tip has moved
and the merge is clean.

## 6. Findings

1. **Major:** Lemma 4.1 (and the same sentence in Sec. 1.3 and in the list note
   Sec. 5.2) claims `n/h >= C c_B B^3 t`; the proof gives
   `n/h >= C c_B t B^3 * B/(L h)`, and at `B = h = 2L` this is `B^3/L`. Repair
   to `B^3/L`, or state the coverage form `nL/h`.
2. **Minor:** `(W3)`'s "gcd 1 forces an entry 1" is false (`m = (2,3,5)`); the
   scale test uses gcd 1, not an entry 1.
3. **Minor:** the `h = 2L` existence for all `L >= 400` is cited to a lemma
   stated at `L = 16000`; the guard note's Lemma 4.1 proves existence in
   general.
4. **Minor:** Lemma 4.3 needs `|S| <= B`.
5. **Minor:** "cyclic exact only at `h = L`" needs the one-line total
   identity.
6. **Minor:** the `W*` status says "three residual items" and lists four.
7. **Minor:** `Bcap = O(B)` is asserted for arbitrary `n >= C N*`; at that
   generality only `Bcap = O((nL/u)^{1/4})` follows (and `Bcap >= B` only
   because the dispatch takes `C c_B = Gamma`).
8. **Minor:** the list note's Sec. 5.2 step 1 still calls the observed
   multiplicity `(nL/h) m`; the new note's Lemma 3.3 correctly uses `(n/h) m`.
9. **Minor:** the two-component Fisher eigenvalue is exact only for orthogonal
   components (inside a labelled heuristic).

None of these changes an open status, and none is an impossibility claim.

## Ledger

* **Question.** Independent adversarial audit of `r2-open-wspec-506.md` and
  `verify_506_r2_open_wspec.py` at `8700ae78`, and of the folded repairs of
  `2b7182eb` to the `W*` and `W*` list notes and their verifier: do the body
  edits match the re-audit's residuals, do the new proved lemmas re-derive,
  are the open items honestly open and the witnesses tested correctly, and do
  the shipped verifiers, an independent verifier and the merge facts hold?
* **Result.** The folded repairs match the residuals; the edited verifier
  checks all four letter differences and still prints 2138 checks. Lemmas
  3.1, 3.2, 3.3, 4.2, Proposition 3.4, Proposition 5.2 and Lemma 5.1
  re-derive; Lemma 4.3 needs `|S| <= B`; **Lemma 4.1 fails**: the per-window
  exponent is `B^3/L` (exact factor `B/(Lh)`, `= 1/L` at `h = B`), not `B^3`.
  Both main tasks are honestly `NOT CONSTRUCTED`, the `Theta(L^2)` variance is
  stated as an obstruction for the natural rival, and the Fisher step is
  labelled. The shipped verifiers print 204497 (independently counted), 2138
  and 165; my 260068-check verifier imports nothing; the audited branch merges
  cleanly into the newest tip with 0 merge commits.
* **Epistemic class.** Independent audit: analytic re-derivations conditional
  on the audited imports at their scopes, exact finite computations in my own
  verifier, separate runs of the shipped verifiers, and git merge tests. No
  Lean, no impossibility proof, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `C_506`, `R2`, `R2_open'` as quoted; Definition P/V and the shared
  `VERIFY_u`; the audited lcm theorem with cross-length `p_S != p_T`; the
  audited Bernstein/Chernoff lemmas; `X5(2)` with `c_B = 1/52500`, `X5(3)` and
  `X2'`; the audited anchor and `X9'` refutations.
* **Evidence.** Secs. 2-5;
  [verify_506_r2_open_wspec_audit.py](verify_506_r2_open_wspec_audit.py)
  (260068 exact checks); the three shipped verifier runs; the `git
  merge-tree` and `git rev-list` facts.
* **Failed approaches.** Reading `n/h >= C c_B B^3 t` as following from
  `n >= C c_B B^3 t` (it does not: dividing by `h` loses `h`); reading
  `gcd(m) = 1` as forcing an entry 1 (`m = (2,3,5)` is a counterexample);
  using the `L = 16000` `h = 2L` construction at every `L >= 400`; applying
  the two-point bound to a truth of length `> B`.
* **Recommended next packet.** (i) Repair Lemma 4.1 and the list note's
  sentence to `B^3/L`, or distinguish the coverage count `nL/h` from the
  window count `n/h`. (ii) Attack `(SUP)`: a support-recovery procedure using
  the Eulerian constraint, or a realisable family where the support is not
  identifiable at `N*`. (iii) Design an `O(nL)` simultaneous separation check
  for `(PSOUND)` and test it on `A^9 C^{392}` and on the `h = 2L`
  two-close-start truth. (iv) Prove or refute `(LOW-D)` on the `F_L` slice.
* **Branch and commit.** `research/506-s49-r2wsaudit-20261212`, based on
  `origin/optimal-noisy` at `6bbc3546`; this note and its verifier are
  committed on the branch (signed), not merged.
