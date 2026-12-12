# Independent re-audit of the repaired `X8'` spectrum note (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent re-audit**, session 49, 2026-12-12, branch
`research/506-s49-r2wsreaudit-20261212`, based on the newest
`origin/optimal-noisy` at `64469a9d`. I wrote none of the audited material.
Audited objects: the repair branch `research/506-s49-r2wsfix-20261212` at
`af73c5a3` (`fc9f9c60`, `270d89af`, `af73c5a3`), whose `docs/research/r2-open-wspec-506.md`,
`docs/research/r2-open-wlist-506.md` and `docs/research/verify_506_r2_open_wspec.py`
are re-audited here; the original `research/506-s49-r2wspec-20261212` at
`8700ae78` (`2b7182eb`, `8700ae78`); and the independent audit
`research/506-s49-r2wsaudit-20261212` at `4967171e`
(`docs/research/r2-open-wspec-audit-506.md`). Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion.
**`X8'` and milestone 2 remain open.**

Erratum (2026-12-12): Sec. 4.5's `(SUP)` is now known to be false as stated and `(SUP')` is open; see [r2-sup-algorithm-506.md](r2-sup-algorithm-506.md) (independently audited on `research/506-s50-supaudit-20261212`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion independent finite check:
[`verify_506_r2_open_wspec_reaudit.py`](verify_506_r2_open_wspec_reaudit.py)
(standard library only; exact integers and `Fraction`s; no float in any
decision; no import of any shipped verifier; no randomness). It checks the
finite arithmetic of Secs. 2-4 below; it does not check any analytical proof.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma 4.1: coverage `nL/h >= C c_B B^3 t` separated from the per-window count `n/h >= C c_B t B^3/L` (sharper `B^4/(Lh)`); Sec. 1.3 and the `W*`-list sentence agree; the observed multiplicity correction `(n/h) m` | **PASS.** Re-derived exactly. The two forms differ by the factor `L` (`coverage = L * per-window`), the sharper form is exactly `B^4/(Lh) = (B^3/L)(B/h)`, and `(n/h) m` is the correct per-read multiplicity vector (`sum_w (n/h) m_w = n`). |
| 2 | Downstream: Lemma 3.3 and its gap `n/(2hBcap)` do not use Lemma 4.1; `eta/(n/h) = O(1/B)` within the corrected fluctuation scale; the Fisher chain; the `(SUP)` `1/(8hBcap)` scale; the new `Bcap = O((nL/u)^{1/4})` qualification with `C c_B t >= Gamma u` | **PASS with a scope repair.** (i)-(iv) all re-derive; the accuracy ratio is `r <= c (u/t)^{1/4}/(B sqrt(C c_B)) < 1`, so no downstream claim fails. The only false unqualified statement is `Bcap = O(B)`: it needs `n = O(B^4 t/L)`; for larger `n`, `Bcap` grows but `r^2` decreases like `n^{-1/2}` (counterexample in Sec. 3.5). Repair: qualify that equality with `n = O(B^4 t/L)` (the only sample size needed to bound `N_A`), or drop it. |
| 3 | Lemma 4.3 assumes `|S| <= B`; the `h = 2L` existence cites full-read-length-guard Lemma 4.1; (W3) replaced by the `m = (2,3,5)` counterexample; the Lemma 3.2 total identity; `(SUP)` and `(PSOUND)` still open | **PASS with one precision note.** All four repairs are correct. The guard construction actually needs `L >= 19`, not `L >= 18` (no `b` exists at `L = 18`); immaterial for `X8'` (`L >= 400`). `(SUP)` and `(PSOUND)` are still stated as open. |
| 4 | Run the shipped verifiers (205130, 2138, 165) and `check-research-docs`; an own exact verifier importing nothing shipped; `r2wspec + r2wsaudit + r2wsfix` merge cleanly into the newest `origin/optimal-noisy` with no merge commits in each range | **PASS.** All three verifiers print the claimed counts; `check-research-docs.py` passes; my verifier passes 20427 exact checks and imports nothing shipped; every merge order is clean, final tree `d07d6c4fe9051892bf7b72c13ef849486e887dc0`, 0 merge commits in each of the three ranges. |

Headline: **the repair closes every finding the packet lists, and the repaired
Lemma 4.1 re-derives exactly.** No theorem-level counterexample to the repaired
claims was found. The residual items are scope/precision nits, not changed open
or closed statuses.

## 1. Method

I read the accepted context on the newest `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[r2-open-wstar-506.md](r2-open-wstar-506.md) with
[r2-open-wstar-reaudit-506.md](r2-open-wstar-reaudit-506.md),
[r2-open-wlist-506.md](r2-open-wlist-506.md) with
[r2-open-wlist-audit-506.md](r2-open-wlist-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) and
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
(composition, Theorem 5.2), and the imports used by the repaired note:
[full-read-length-guard-506.md](full-read-length-guard-506.md),
[r2-composite-check-506.md](r2-composite-check-506.md),
[r2-low-distance-next-506.md](r2-low-distance-next-506.md). I then read the
repaired note and the audit note at the three heads above, re-derived every
item of the packet from the definitions, ran the shipped verifiers separately,
and wrote my own verifier. No verdict rests on agreement between agents: I
accepted an import only at its audited scope and re-derived the repair items
myself.

## 2. Item 1: Lemma 4.1

### 2.1 Re-derivation

The repaired lemma states, for a truth of length `h <= B` with `B > L` and
`n >= C N*`:

* window count: the number of reads whose underlying window is a fixed
  `w in A` has mean `n m_w/h >= n/h >= C c_B t B^3/L`, sharper
  `n/h >= C c_B t B^3 B/(L h)`;
* coverage: the expected number of read-window incidences covering a fixed
  genome position is `nL/h >= C c_B B^3 t`.

I re-derive it from `X5(2)`, `N*(B,L,2^-t) >= c_B B^4 t/L` for `B > L`
(audited in composition3). Under `n >= C N*`,

```
n >= C c_B B^4 t/L.
```

Each read start is uniform in `Z_h`, so the underlying-window count of `w`
has mean `n m_w/h`; with `m_w >= 1`,

```
n m_w/h >= n/h >= (C c_B B^4 t/L)/h = C c_B t B^3 * B/(L h) >= C c_B t B^3/L,
```

using `h <= B`. Multiplying by `L`,

```
nL/h >= C c_B B^4 t/h >= C c_B B^3 t,
```

again by `h <= B`. Both inequalities are exact consequences; the sharper form
is literally `B^4/(Lh) = (B^3/L)(B/h)`, and `B/h >= 1`. The `B = L` case is
`h = L`, `n m_w/L >= C c_= (t + ln L)` from `X5(3)`, unchanged.

### 2.2 Where the old exponent came from, and why the repair is exact

The audited defect was the step `n >= C c_B B^4 t/L >= C c_B B^3 h t/L`
followed by `n/h >= C c_B B^3 t`: dividing by `h` gives `C c_B B^3 t/L`,
not `C c_B B^3 t` (the `L` was lost). The correct per-window exponent is
`B^3/L` (or `B^4/(Lh)`), not `B^3`. At `h = B = 2L` the factor `B/(Lh)` is exactly `1/L`, so the old
`B^3` claim was off by exactly the factor `L` there; this is the extremal
case, and the repaired statement is attained (`h = B` gives exactly `B^3/L`
per window and `B^3` coverage).

### 2.3 The observed multiplicity correction

`m_w` is the multiplicity of `w` in the `L`-spectrum of `S`, `sum_w m_w = h`.
Each read contributes exactly one underlying window, hence
`E[count_w] = n m_w/h` and the observed multiplicity vector has expectation

```
(n/h) m,      sum_w (n/h) m_w = n.
```

The earlier `(nL/h) m` is the count of all `L` cyclic shifts of each read,
not of the read's own window. The repaired list note (Sec. 5.2 step 1) and
Lemma 3.3 now both use `(n/h) m`; that is correct. The exact-window count
(with noise) is a different, exponentially small object; the note does not
claim it.

### 2.4 Consistency of the three places

`r2-open-wspec-506.md` Sec. 1.3, its Lemma 4.1, and
`r2-open-wlist-506.md` (short answer and Sec. 5.2) now state the same pair:
per-window `Omega(B^3 t/L)`, coverage `Omega(B^3 t)`. I found no surviving
`n/h >= C c_B B^3 t` without the `/L` in the repaired files. **PASS.**

## 3. Item 2: the downstream uses

### 3.1 (i) Lemma 3.3 does not use Lemma 4.1

Lemma 3.3 assumes the support known and counts `c_w` with
`|c_w - (n/h) m_w| <= eta`. Its proof uses only that error bound: at `h' = h`
the rounding error is `eta h/n < 1/(2Bcap)`; at `h' < h` some
`dist(h' m_w/h, Z) >= 1/h` (because `gcd(m) = 1`), and
`1/h - 1/(2Bcap) >= 1/(2Bcap)` for `Bcap >= h`. No count lower bound enters.
The count lower bound (Lemma 4.1) says whether such an `eta` is attainable,
not that the rounding step is valid. **Correct.**

### 3.2 (ii) `eta/(n/h) = O(1/B)` at the fluctuation scale

The count fluctuation relative to its mean is at most
`sqrt(u/(n/h))` at `u` standard deviations. By Lemma 4.1,

```
sqrt(u/(n/h)) <= sqrt(u L/(C c_B t B^3)) = (1/B) sqrt(u L/(C c_B t B))
              <= (1/B) sqrt(u/(C c_B t)) = O(1/B)
```

for `u = Theta(t)` and `C c_B t` large. The demand is `eta/(n/h)` with
`eta < n/(2hBcap)`, i.e. at most `h/(2Bcap)`. With `Bcap = O(B)` this is
`Omega(h/B)`, and the ratio fluctuation/demand is

```
r = 2 Bcap sqrt(u/(n h)) <= 2 c B (t/u)^{1/4} sqrt(u/(C c_B B^4 t/L * h))
  <= 2 c (u/t)^{1/4}/(B sqrt(C c_B)),
```

using `h >= L` in the last step. So `r < 1` for every `B >= 1` once
`C c_B` is large, with no extra `L`-dependence. **Correct**, and the same
computation covers `h = L` (the worst case for the demand).

### 3.3 (iii) The Fisher chain is unchanged

The heuristic's chain is `n >= C c_B B^3 h t/L >= C c_B h^3 t`, because
`B^3 h/L >= h^3` is equivalent to `B^3 >= h^2 L`, which holds since
`B >= h` and `h >= L`. This does not involve the per-window division. The
repaired Fisher eigenvalue `sum_y (q_1-q_2)^2/(theta q_1 + (1-theta) q_2)`
is the correct two-component Fisher information, equal to
`1/(theta(1-theta))` for orthogonal components (I checked the disjoint-support
case exactly: `1/theta + 1/(1-theta)`). **Correct** (still a labelled
heuristic, not a theorem).

### 3.4 (iv) The `(SUP)` target `1/(8hBcap)`

The target is an absolute error on `theta_w = m_w/h`; relative to `theta_w`
it is `1/(8 Bcap m_w) <= 1/(8Bcap) = O(1/B)` at `Bcap = O(B)`, which is
exactly the fluctuation scale of Sec. 3.2. A concentration proof remains
part of `(SUP)`, as the note says. **Correct as a scale comparison.**

### 3.5 The `Bcap` qualification: one counterexample, to the equality only

`Bcap_G(n,L,u) = max{L, max{b : Gamma b^4 u <= nL}}`, so
`Bcap^4 = nL/(Gamma u)` (above the `L` floor). Hence

* `Bcap >= B` iff `Gamma B^4 u <= nL`; since `nL >= C c_B B^4 t` under
  `n >= C N*`, the condition `C c_B t >= Gamma u` is exactly sufficient.
  **Correct.**
* `Bcap = O((nL/u)^{1/4})` is unconditional. **Correct.**
* `Bcap = O(B (t/u)^{1/4})` additionally needs `n = O(B^4 t/L)`.

Counterexample to the last equality as written for arbitrary `n >= C N*`:
fix `L, B, u` and let `n` grow. Since `Bcap^4 = nL/(Gamma u)`, multiplying
`n` by `16` multiplies `Bcap` by `2`; at `n = 10^4 Gamma u B^4/L` one gets
`Bcap = 10 B`. So `Bcap/B` is unbounded in `n`; there is no absolute constant
in `Bcap = O(B)` for arbitrary `n >= C N*`.

This does not break (ii) or (iv): with `Bcap^4 = nL/(Gamma u)`, the ratio
above is `r^2 = 4u Bcap^2/(n h) = 4 sqrt(u L)/(sqrt(Gamma n) h)`, which
*decreases* like `n^{-1/2}` as `n` grows. Larger `Bcap` is harmless because
the threshold `n/(2hBcap)` grows faster than the fluctuation `sqrt(n)`.
The equality is only used at `n = Theta(N*)` (the only sample size needed to
bound `N_A`), where it holds. **Repair:** write `Bcap = O(B)` at
`n = O(B^4 t/L)`, or derive the accuracy comparison directly for arbitrary
`Bcap` (as above). My verifier checks the exact fourth-power scalings
(`16x` sample gives `16x` in `Bcap^4` and divides `r^4` by `16`).

No other claim in item 2 fails. The shipped `r2-open-wspec-506.md` Block H/I
checks `C c_B t B^3/L >= 1` and `C c_B B^3 >= 1` only at `B = 8, L = 4, t = 1`;
these are constant positivity checks, not the derivation (which is the text).

## 4. Item 3: the specific repairs

### 4.1 Lemma 4.3 assumes `|S| <= B`

The repaired hypothesis is `S in C_506` with `|S| <= B`, `g in C_506` not a
rotation of `S`, `|g| <= B`. The two-point bound of
[r2-composite-check-506.md](r2-composite-check-506.md) Theorem 2.6 is stated
for `|S|, |T| <= B`, and gives `N* D >= ((u-2) ln 2)/2`, hence
`N* >= ((u-2) ln 2)/(2D) >= (ln 2/6) u/D` for `u >= 3`. So
`n C(q_S,q_g) >= C_0 c u` at `n >= C_0 N*`, `c = ln 2/6`. The hypothesis is
supplied by `(PSOUND)` (which quantifies `S in C_506`, `|S| <= B`). Without it
the bound does not apply; the repair is necessary and correct. **PASS.**

### 4.2 The `h = 2L` existence

The repaired text constructs `S = A^a C A^b C`, `a = 2L-2-b`,
`8 <= b < (L-2)/2`, and cites
[full-read-length-guard-506.md](full-read-length-guard-506.md) Lemma 4.1
(proved: primitive, singleton fibre, in `C_506(L)`). At `L >= 400` take
`b = 8`; then `a = 790` and `h = 800 = 2L`. This is correctly inside `R2`
(`2L >= 6L/5`, and `2L < K`: `V = 3307/3136 > 1`, `V^400 > 4`, so
`V^L > 4` and `sqrt(V^L) > 2` for every `L >= 400`). **The conclusion
is correct.**

Precision note: the guard lemma needs an integer `b` with `8 <= b < (L-2)/2`,
which exists exactly for `L >= 19`; at `L = 18` there is none. So "it needs
only `L >= 18`" is off by one; the honest range is `L >= 19`. This is
immaterial at `X8'`'s `L >= 400`. The random two-close-start `1/32`
construction is now correctly restricted to the `L = 16000` instance of
`x9-branch-repair` Lemma 3.2. **PASS with the precision note.**

### 4.3 (W3) and the `m = (2,3,5)` counterexample

The repaired text no longer claims that `gcd(m) = 1` forces an entry `1`; it
says `m = (2,3,5)` is a counterexample and that Lemma 3.3 uses `gcd(m) = 1`.
I checked both: `gcd(2,3,5) = 1`, no entry is `1`, and the minimal-multiple
rule still recovers `m` at `h = 10` (my verifier, block B). The earlier period
argument is also correct: at `h = 2L`, `W_i = W_{i+L}` for one `i` already
forces `S[k] = S[k+L]` for every `k` (the `L` pairs of positions cover all
residues), i.e. period `L` and imprimitivity, excluded by `C_506`; I checked
this exhaustively for `L <= 5`. **PASS.**

### 4.4 The Lemma 3.2 total identity

The added converse is: sum the cyclic formula over `c`. The left side is
`sum_c E[Dhat_c] = (1/h) sum_x sum_c D_c(R_x) = (1/h) * h * L = L` (each
circularized read of length `L` has `L` cyclic `k`-windows); the right side is
`sum_c D_c(S) = h`. Hence exactness for every `c` forces `h = L`. I checked
this by exhaustive enumeration of all circular binary words of length `2..7`,
every `L <= h` and every `k <= L`, including that `h = L` does give exactness
for every `c`. **PASS.**

### 4.5 `(SUP)` and `(PSOUND)` remain open

The verdict table still has items 1-2 as `NOT CONSTRUCTED (OPEN)`, Sec. 3.5
states `(SUP)` as the missing support-recovery step, Sec. 5.5 states
`(PSOUND)`, and the ledger repeats both. `X8'` is not called promise-certified
and the composition is unchanged (`U_aud''' = U_aud''`, `C = 2^4149`). Nothing
open is called proved. **PASS.**

## 5. Item 4: verifiers, independent check, merge safety

### 5.1 Shipped verifiers

All run separately from the branch copies:

| verifier | source | printed |
|---|---|---|
| `verify_506_r2_open_wspec.py` | `r2wsfix` at `af73c5a3` | `OK: 205130 exact checks passed (r2-open-wspec-506)` (3.8 s) |
| `verify_506_r2_open_wstar.py` | `optimal-noisy` and `r2wspec` (edited) | `OK: 2138 exact checks passed ...` |
| `verify_506_r2_open_wlist.py` | `optimal-noisy` | `OK: 165 exact checks passed ...` (14.6 s) |

The spec count grew from the audited `204497` by exactly `633`: the 620 grid
checks plus 12 single checks of new block I, and the one extra constant check
in block H (`4 * 155 + 12 + 1 = 633`).

### 5.2 Independent verifier

[`verify_506_r2_open_wspec_reaudit.py`](verify_506_r2_open_wspec_reaudit.py)
imports nothing from any shipped verifier and passes **20427 exact checks**:
the `B^4/(Lh)` factorisation and its two inequalities, the `h = B = 2L`
endpoint, the `(n/h) m` identity; the `1/h` gap, the rounding-gap arithmetic,
exact Lemma 3.3 recovery including `m = (2,3,5)`, and the above-threshold
failure (`m = (2,1,1)`, `Bcap = 5`, `n = 40`, counts `(80/3,40/3,40/3)`,
`eta = 20/3 > 1`, `h' = 3` accepted); the Lemma 3.2 total identity
exhaustively; the guard family (first admissible `L` is 19; the de Bruijn graph
at `L = 19` is one cycle through `v0` after deleting the `v0` loops; `K > 2L`
at `L = 400`); the (W3) period equivalence exhaustively; the `Bcap` and
accuracy-ratio scalings; and `(u-2)/2 >= u/6`.

### 5.3 `check-research-docs`

`python3 scripts/check-research-docs.py` prints
`research documentation integrity checks passed` (also after adding this note
and verifier).

### 5.4 Merge safety into the newest `origin/optimal-noisy`

All merges were done with `git merge-tree --write-tree`, materialising each
intermediate result with `git commit-tree` (no branch or ref was moved).

| fact | value |
|---|---|
| `origin/optimal-noisy` | `64469a9d` |
| `r2wspec` | `8700ae78`, merge-base `75298f68`, 2 commits, **0 merge commits** |
| `r2wsaudit` | `4967171e`, merge-base `6bbc3546`, 2 commits, **0 merge commits** |
| `r2wsfix` | `af73c5a3`, merge-base `75298f68`, 5 commits, **0 merge commits** |
| sequential merges (spec, audit, fix) | exit 0 at every step, final tree `d07d6c4fe9051892bf7b72c13ef849486e887dc0` |
| other orders (fix, audit, spec and audit, spec, fix) | exit 0, the same final tree |

So the three branches merge cleanly together, in any order, into the newest
tip, and none of the ranges contains a merge commit.

## 6. Findings

1. **Minor (scope):** `Bcap = O(B)` in Sec. 3.3 needs `n = O(B^4 t/L)`; at
   larger `n` the accuracy ratio still decreases, so no downstream claim
   fails. Repair: qualify it.
2. **Minor (precision):** the `h = 2L` guard construction needs `L >= 19`,
   not `L >= 18`; immaterial at `L >= 400`.
3. **Minor (outside the packet, unrepaired):** on `r2wspec`/`r2wsfix` the
   `W*` status line still says "three residual items" while listing four
   (the re-audit's three minor points plus the Sec. 5.1 scope correction).
   It was not part of this repair.
4. **Minor (shipped verifier):** block I's guard check uses `(L-2)//2`;
   at odd `L` that is stricter than `b < (L-2)/2`. At `L = 400` it is exact.

None of these changes an open status, and none is an impossibility claim.

## Ledger

* **Question.** Independent re-audit of the repair at `af73c5a3` of the
  `X8'` spectrum note after the audit at `4967171e`: does the repaired
  Lemma 4.1 re-derive with the per-window `B^3/L` and coverage `B^3` forms
  separated (and do Sec. 1.3 and the `W*` list agree, with `(n/h) m`); do
  the downstream uses survive; are the Lemma 4.3, `h = 2L`, (W3) and Lemma
  3.2 repairs correct and `(SUP)`/`(PSOUND)` still open; do the shipped
  verifiers, an independent verifier, `check-research-docs` and the
  three-branch merge hold?
* **Result.** Lemma 4.1 re-derives exactly: per-window
  `n/h >= C c_B t B^3/L` (sharper `B^4/(Lh)`), coverage
  `nL/h >= C c_B B^3 t`, the two differing by `L`; the three places agree;
  `(n/h) m` is correct. The downstream claims (i)-(iv) all hold; the only
  unqualified false statement is `Bcap = O(B)` for arbitrary `n`, which is
  not needed since the accuracy ratio decreases with `n`. Lemma 4.3's
  `|S| <= B`, (W3)'s `(2,3,5)`, the Lemma 3.2 total identity and the
  `h = 2L` guard citation are correct (the last with `L >= 19`); `(SUP)`
  and `(PSOUND)` are still open. The verifiers print 205130, 2138 and 165;
  my 20427-check verifier imports nothing; the three branches merge cleanly
  into `64469a9d` with 0 merge commits in each range.
* **Epistemic class.** Independent re-audit: analytic re-derivations
  conditional on the audited imports at their scopes, exact finite
  computations in my own verifier, separate runs of the shipped verifiers,
  and git merge tests. No Lean, no impossibility proof, no milestone
  completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `C_506`, `R2`, `R2_open'` as quoted; Definition P/V; `X5(2)` with
  `c_B = 1/52500`, `X5(3)`; the audited two-point bound with both truths of
  length at most `B`; the guard-family lemma at its stated scope.
* **Evidence.** Secs. 2-5;
  [verify_506_r2_open_wspec_reaudit.py](verify_506_r2_open_wspec_reaudit.py)
  (20427 exact checks); the three shipped verifier runs; the `git merge-tree`
  and `git rev-list` facts.
* **Failed approaches.** Reading `n/h >= C c_B B^3 t` as following from
  `n >= C c_B B^4 t/L` without keeping `h` (the original defect); reading
  `Bcap = O(B)` as unconditional in `n`; reading `gcd(m) = 1` as forcing an
  entry `1`; using the `L = 16000` `h = 2L` construction at every `L`; taking
  `(L-2)//2` for `b < (L-2)/2` at odd `L`.
* **Recommended next packet.** (i) Attack `(SUP)`: a support-recovery
  procedure using the Eulerian constraint, or a realisable family where the
  support is not identifiable at `N*` (a counterexample, not a lower bound).
  (ii) Prove or refute `(LOW-D)` on the `F_L` slice. (iii) Design an `O(nL)`
  simultaneous separation check for `(PSOUND)` and test it on `A^9 C^392`
  and on the `h = 2L` two-close-start truth.
* **Branch and commit.** `research/506-s49-r2wsreaudit-20261212`, based on
  `origin/optimal-noisy` at `64469a9d`; this note and its verifier are
  committed on the branch (signed), not merged.
