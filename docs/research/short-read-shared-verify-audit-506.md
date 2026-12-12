# Independent audit of the short-read shared-verify note (#506, milestone 2)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-srfaudit-20261212`, based on `origin/optimal-noisy`. The
audited packet is `short-read-shared-verify-506.md` together with
`verify_506_short_read_shared_verify.py` at commit `16e446d7` of
`research/506-s49-srfit-20261212`; the audited branch is not on my branch, so
it is cited by name and commit rather than linked. I did not write the
audited note. Exactly `epsilon = 1/20`; no Lean; no manuscript change; no
milestone completion is claimed here. The audited note itself does not claim
milestone 2.

Context read on `origin/optimal-noisy` (newest tip pulled:
`e18cebbe`): [shared-verify-composition-506.md](shared-verify-composition-506.md)
with [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
[dense-long-read-sound-506.md](dense-long-read-sound-506.md) with
[dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md),
[short-read-branch-506.md](short-read-branch-506.md) with
[short-read-branch-audit-506.md](short-read-branch-audit-506.md),
[short-read-long-genome-final-506.md](short-read-long-genome-final-506.md)
with [short-read-long-genome-final-audit-506.md](short-read-long-genome-final-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md),
[alignment-promise-check-506.md](alignment-promise-check-506.md) with
[alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md),
and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion finite check:
[`verify_506_short_read_shared_verify_audit.py`](verify_506_short_read_shared_verify_audit.py)
(standard library only, exact integers and `Fraction`s, a rigorous rational
bracket for `ln 2`, no floating point, no Monte Carlo, no import of the
audited verifier or of any other shipped verifier). It prints
`OK: 18847 short-read-shared-verify audit checks passed`.

## 0. Verdicts

Verdicts are per claim: **PASS**, **PASS with stated repair/caveat**, or
**FAIL** (as stated).

| # | Packet item | Verdict |
|---|---|---|
| 1 | `SHORT` tag: all-window coordinate test `O(nL)` with absolute constant `2^1016` because `L < 400` is an absolute cap | **PASS**: `D = 4^L <= 2^798`, `h < K4 < 2^208`, so the loop is at most `D(K4 L + 1) < 2^1016` word operations; the histogram is `nL` |
| 2 | The tag is fixed, deterministic and fits `VERIFY_u`'s specification | **PASS with a clarification**: it is tag 10 of an *extended* `VERIFY_u` (the audited one has tags `0..9`), which is within Definition V; see also the `u`-uniformity caveat in Sec. 2.3 |
| 3 | `(P-sound)` for every truth with `C_0 = 2^4096` | **PASS with one stated repair**: the line `n >= 2^4096 c_B L^3 u` ("both cases") is false at `B = L`; the separate `B = L` bound gives `s >= A` (checked exactly) |
| 4 | `(P-complete)` on `H(L) = R0 u R1 u R2 u R3` with `c_q = 2^4140` | **PASS**: the certificate union bound re-derives; the `c_q` comparison is exact |
| 5 | No hidden `L`-, `B`- or `h`-dependence | **PASS**: `C_0` and `c_q` are absolute; `N_q(B,L,u)` and `A^2(L,u)` are the allowed interface quantities; `h` enters only as `h <= B` |
| 6 | The observed-window-only counterexample at `N_y = 0` | **PASS**: exact and correct; it refutes the `N_y = 0` shortcut stated in the shared-verify audit |
| 7 | Dense witness at `n_0 = ceil(2 C_U K4^4 u/L)` and `K4 > U` at `n = 4D` | **PASS**: both propositions re-derive; all five `F*` guards hold at `n_0`; both divergence terms diverge |
| 8 | Near-periodic `R2` concentration/bias obligation added to Theorem 4.6 | **PASS with a caveat**: recorded in the new note (Sec. 4.3, 5.3, 5.5) with the `H_q^NP cap R0` context; `shared-verify-composition-506.md` itself is not edited on this branch, so its Theorem 4.6 is unchanged |
| 9 | `+1` ceiling giving `C = 2^4149` | **PASS** (given the audited `N* >= 1`) |
| 10 | `5/4` tightened to `4/3` | **PASS**: `u+1+ln L <= (4/3)(u+ln L)` iff `3 <= u+ln L`; the displayed chain suppresses the `10^8` factor but `c_V = 2 x 10^12` is right |
| 11 | Restated composition unconditional on `{L < 400} u R4 u W_R1 u H_gamma3` | **PASS** |
| 12 | All truths conditional only on `X7'`-`X10'` at `L >= 400`; `R2` band and near-periodic corner accounted for | **PASS**: the `R2` band is `X8'`, the near-periodic route is inside `R0` (`X10'`) and is listed separately in Sec. 5.5 |
| 13 | Verifier: runs, exact where claimed | **PASS with a minor gap**: it runs (15175 checks) and is exact throughout; block C's log-envelope check is the soundness one, not the completeness one it is also cited for |
| 14 | Merge safety | **PASS**: clean `merge-tree` into `e18cebbe`, no merge commits, one commit, two files added |
| 15 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

No fatal error was found. The repairs and caveats are local; none changes
the note's central conclusions.

## 1. The audited packet

The packet adds two files to `origin/optimal-noisy` and edits nothing else:
`docs/research/short-read-shared-verify-506.md` (706 lines) and
`docs/research/verify_506_short_read_shared_verify.py` (406 lines), one
signed commit `16e446d7` on top of `0921f1da`. In particular it makes no
edit to `shared-verify-composition-506.md` or `dense-long-read-sound-506.md`;
the composition repairs are restated inside the new note.

## 2. Item 1: the `SHORT` tag

### 2.1 Work

`check_SHORT(g, c, Y, L, u)` rejects at `L >= 400` in `O(1)`. For
`L < 400` it computes the histogram `N_y` (`nL`), then for every
`y in {A,C,G,T}^L` computes `q_g(y)` from the sparse `c` and compares.
Since `c` is the length-`L` window multiset of `g` in the shared core,
`|support(c)| <= |g| = h < K4`, and each `q_g(y)` costs `O(h L)`:

```
step 5 <= D (h L + 1) <= D (K4 L + 1).
```

With `D = 4^L <= 4^399 = 2^798` and `K4 <= 2^209`,
`D (K4 L + 1) <= 2^798 (2^209 * 399 + 1) < 2^798 * 2^218 = 2^1016`.
The primitive check is `O(h log h) < 2^218`. The histogram is `nL`, and
`n >= L` gives `nL >= 4`, so

```
nL + 2^1016 + 2^218 <= nL + 2^1017 <= (1 + 2^1015) nL < 2^1016 nL.
```

The constant `2^1016` is therefore correct as an absolute constant. My
block B computes `K4` exactly for every `L = 2..399` (in fact
`K4 < 2^208`) and block C checks `D (K4 L + 1) < 2^1016`.

The note's remark that numbers have `O(log n + L) = O(log n)` bits is
literally false when `L` is comparable to `n` (`n = L = 399`). The correct
statement is that they have `O(log n + L)` bits, which is `O(1)` words only
because `L < 400` is an absolute cap. The conclusion `O(nL)` is unaffected.

### 2.2 Fixed, deterministic, and Definition V

The tag depends only on `(g, c, Y, L, u)`: no branch identity, no `B`, no
truth `h`, no coins. Definition V asks for a fixed deterministic predicate on
`(C, Y_1..Y_n, L)` with worst-case `O(nL)` work for each integer `u >= 3`,
and no soundness. The tag satisfies this. It does, however, extend the
concrete tag table of the audited note from `{0,...,9}` to `{0,...,10}`; the
note says so explicitly ("extending the shared tag set"). This is a new
version of `VERIFY_u`, not the audited ten-tag predicate. That is a
compatibility statement, not a defect, but it should not be read as "the
audited `VERIFY_u` already contained tag 10".

### 2.3 Uniformity in `u` (caveat)

The note claims the constant is uniform in `u`. The comparison `A^2 =
2^13(u+K4+L+1)` has `O(log u)` bits, so the constant is uniform over
`u = O(n^{O(1)})`; at the promise `u <= n` holds (from `n >= C_0 N*` and
`N* >= c_B B^4 u/L` or `N* >= 10^-8 L(u+ln L)`), where it is absolute. For
arbitrarily large `u` the per-`u` constant grows with `log u`, which
Definition V permits because `u` is fixed for each `VERIFY_u`, but the
word "uniformly in `u`" is stronger than what is proved. This is not
load-bearing for the composition, whose `u = ti + 4` is `<= n + 4`.

## 3. Item 2: `(P-sound)` and `(P-complete)`

### 3.1 `(P-sound)`, `C_0 = 2^4096`

I re-derived the chain. For a home `g` not a rotation of `S`, `p = q_S`,
`q = q_g`, `K0 = KL(p||q) >= c_L/(h^2 h_g^2)`, and choosing `y` maximizing
`(p_y-q_y)^2/q_y` gives `(p_y-q_y)^2/q_y >= K0/D` (using
`KL <= chi^2`), hence `X = n|p_y-q_y| >= s sqrt(n K0/D)` with
`s = sqrt(n q_y)`.

* `B > L`: `n >= 2^4096 c_B B^4 u/L`, `c_B >= 2^-16`, `h <= B`,
  `h_g < K4`, so `n K0 >= 2^3950 B^2 u/(L K4^2) >= 2^3532 u`.
* `B = L`: `h = L` and `n >= 2^4096 10^-8 L(u+ln L)`, so
  `n K0 >= 2^3512 u`.

With `A^2 D <= 2^1022 u` this gives `n K0 >= 2^14 A^2 D`. The case analysis
is correct: `X >= 2(As+A^2)` gives `|N_y - np_y| >= X/2` on acceptance, the
Bernstein exponent is at least `6A^2` in both cases `s^2 <= X` and `s^2 > X`
(the `3X/52` computation is right), the other case contradicts `X >= 128As`,
and `6A^2 >= (u+2)ln 2 + K4 ln 4`. The union over `<= 4^{K4}` home words
closes at `2^-u`. My block E checks the envelopes with a rational `ln 2`
bracket and block F checks the two `n K0` chains and both `s >= A` forms.

### 3.2 The `B = L` line (stated repair)

The note says "`n >= 2^4096 c_B L^3 u` (both cases)". This is false at
`B = L`: `X5(3)` gives only `N* >= 10^-8 L(u+ln L)`, and
`10^-8 L u < c_B L^3 u` for every `L < 400`. The `s >= A` step is still
true in that case with the correct bound:
`n q_y >= 2^4096 10^-8 L u 60^{-L} >= A^2`, checked exactly in my
block F (the margin is enormous: at `u = 3`, `L = 399` the left side is
about `2^1721` against `A^2 < 2^222`). So `(P-sound)` stands with the line
replaced; only the written justification, not the theorem, is affected.

### 3.3 `(P-complete)`, `c_q = 2^4140`

The certificate argument is the valid one (the branch's own ML argument was
already rejected by the short-read audit). For a wrong home `g`,
`n = N_q = 2^4096 B^4 u/L` gives
`n K0 >= 2^3966 B^2 u/(L K4^2) >= 2^3548 u >= 2^14 A^2 D`, so
`P[E_g] <= 2 exp(-6A^2) <= 2^-u-1 / 4^{K4}` and the union is `2^-u-1`.
For the truth, Bernstein per coordinate with `t_y = A sqrt(n q_S(y)) + A^2`
gives `2 exp(-A^2/2)` by the exact algebra
`t^2 - (A^2/2)(2x^2 + 2xA/3 + 2A^2/3) = (5/3)A^3 x + (2/3)A^4 >= 0`, and
`2D exp(-A^2/2) <= 2^-u-1` needs `A^2/2 >= (u+2)ln 2 + L ln 4`, which holds
with a large margin (my block E).

The `c_q` comparison is exact: for `B > L`,
`N_q/N* <= 2^4096/c_B = 2^4096 * 52500 < 2^4112`; for `B = L`,
`N_q/N* <= 2^4096 L^2 10^8 <= 2^4096 400^2 10^8 < 2^4140` because
`1.6 x 10^13 < 2^44`. My block J checks both.

One implementation caveat: the decoder's `argmin_g R_g` compares maxima of
expressions `a - A sqrt(b)` with rational `a, b`. Such comparisons are
decidable exactly (algebraic numbers of degree at most four), but the note
only asserts "after squaring twice"; it does not spell out the comparison
of two different `R_g` values. This is inherited from the short-read branch
and does not affect the statistical claims.

### 3.4 No hidden `L`-, `B`- or `h`-dependence

`C_0 = 2^4096` and `c_q = 2^4140` are absolute numerals. `N_q(B,L,u)` is
the interface read count and is allowed to depend on `B, L, u`. `A^2(L,u)`
is part of the fixed verifier at exponent `u`. The proof uses `h <= B` and
never `h < K4` for the truth (only `h_g < K4` for the output), so it covers
`R4` truths as well. Nothing depends on a truth-specific `h`.

### 3.5 The observed-window counterexample

`L = 2`, `u = 3`, `K4(2) = 192`, `A^2 = 1622016`, `g = AA`,
`q_{AA}(AA) = 361/400`, `n = 10^7`, `N_{AA} = 0`. Then
`n q = 9025000` while `A sqrt(nq) + A^2 < 5448000`, so the coordinate
inequality fails at an unobserved window. My block L checks this exactly,
together with `n q > A^2` and the fact that the fully observed histogram
passes. The shortcut quoted in the shared-verify audit ("when `N_y = 0` the
inequality holds automatically since the right side is non-negative") is
therefore wrong: both sides are non-negative and the left can be larger.
The note's conclusion that the all-window loop is not just an artifact is
correct; the shared-verify audit's main `Omega(D)` conclusion is unaffected
(it is strengthened, not weakened, by the absence of that shortcut).

## 4. Item 3: the composition repairs

### 4.1 Dense witness

**Proposition 3.1** (`K4 > U` at `n = 4D`) re-derives: `U^4 <= 4DL/(C_U u)`
and `K4^4 >= D K L`, so `(K4/U)^4 >= C_U K u/4 = 2048 K u > 1`. My block G
checks it for every `L = 2..399`; the proof itself is general.

**Proposition 3.2** re-derives at `n_0 = ceil(2 C_U K4^4 u/L)`:
`n_0 L >= 2 C_U K4^4 u` makes `K4` admissible for `U`, so `U >= K4`; then
all five guards of the `F*` branch (`n >= 4`, `u <= n`, `U >= L`,
`U >= 64K`, `D <= n/4`) hold, and the dense truth `A^{K4-1}C` has
`h = K4 <= U`, so the verifier is reached. The work ratio is
`D^2/n_0 >= min((D/K^2)^2 L/(48 C_U 65^4 u), D/(48 C_U K u))`, and both
terms diverge since `4/V > 1` and `4/V^{1/2} > 1`. My block G checks the
guards, `U >= K4`, `D <= n_0/4`, and the divergence terms (`> 1` from
`L = 50`, growth spot checks at 100, 200, 399).

The correction is real: at `n = 4D` no `R4` truth has `h <= U`, so the
sentence in [dense-long-read-sound-506.md](dense-long-read-sound-506.md)
Sec. 7 ("on a dense truth `h <= U` the verifier is reached") was not
established. The divergence conclusion is independent of it.

### 4.2 Near-periodic `R2` obligation

[near-periodic-decline-506.md](near-periodic-decline-506.md) Sec. 4 lists the
open pieces as the marginal band, the high-frequency total `>= 2` case, the
`R2` concentration/bias control under selection (`(H-NOBIAS)+(H-CONC)`), the
untouched `R4` item, and full `(P-sound)`/`X10'`. The new note's Sec. 4.3
names the first three plus full `(P-sound)`, and correctly observes that
`H_q^NP` alone does not force `h = L`, so the near-periodic route is only
`H_q^NP cap R0`. Its `R4` item is outside that route and is covered in the
composition by `G*`.

The one caveat: the repair is recorded in the new note, not applied to
Theorem 4.6 of [shared-verify-composition-506.md](shared-verify-composition-506.md)
(the audited branch edits no other note). The restated Theorem 5.3 refers to
Sec. 4.3 rather than repeating the four pieces inline, but Sec. 5.5 lists
them. So the substance is present; the original theorem's inline
parenthetical remains as it was.

### 4.3 The `+1` ceiling

For integer read counts, error `<= delta` for every `n >= C N*` gives
`N_A <= ceil(C N*) <= C N* + 1 <= (C+1) N* <= 2C N*` when `N* >= 1`. The
audited `N* >= 1` (two rotation classes `A^{L-1}C`, `A^{L-1}G` in `C_506`,
read-free error at least `1/2`) supplies it. With `C = 2^4148` this is
`N_A <= 2^4149 N*`. My block H checks the arithmetic for exact rational
instances. Correct.

### 4.4 `5/4` to `4/3`

`u+1+ln L <= (4/3)(u+ln L)` is equivalent to `3 <= u+ln L`, true for
`u >= 3`, `L >= 2`. The source's `5/4` step does fail at `u = 3, L = 2`
(`4+ln2 > (5/4)(3+ln2)`), as the note says. The displayed chain in the note
omits the `10^8` from `N* >= 10^-8 L(u+ln L)`, but the conclusion is right:
`14000 * (4/3) * 10^8 = 1.866... x 10^12 <= 2 x 10^12`. My block I checks
the bracket comparison and the constant.

## 5. Item 4: the restated composition

**Theorem 5.2** (`U_aud' = {L < 400} u R4 u W_R1 u H_gamma3`). At `L < 400`
every `S in C_506` is in `R0 u R1 u R2 u R3 = H(L)` (`SHORT`) or in `R4`
(`G*`), so the coverage is complete; at `L >= 400`, `R4` is `G*`,
`W_R1 subset R1` is `B_R1*`, `H_gamma3 subset R2` is `B_gamma3`. The dispatch
and read-count bookkeeping is the same `125 c_q <= 2^4148` argument
(block K checks every scheduled constant, including `125 * 2^4140 <
2^4148`), and `(k+1)2^-u <= 16 * 2^-ti-4 = 2^-ti <= 2^-t = delta`. The
`N_A <= 2^4149 N*` conclusion is Sec. 4.3. Correct.

**Theorem 5.3** (conditional). At `L >= 400`, `R0`-`R4` partition `{h >= L}`:
`R4` by `G*`, `R1` by `B_R1*` on `W_R1` and `X9'` on the complement, `R2` by
`B_gamma3` on `H_gamma3` and `X8'` on `R2 \ H_gamma3` (the band below the
audited tiers), `R3` by `X7'`, `R0` by `X10'`. Thus `X7'`-`X10'` at
`L >= 400` is exactly the remaining list; the near-periodic corner lies in
`R0` and is covered by `X10'` (and listed separately as the optional
route). Correct.

Minor wording: Theorem 2.6's display `H_q = {S : L < 400, |S| < K4(L)}`
omits the `S in C_506(L)` restriction that `H(L)` carries; the surrounding
text has it.

## 6. Item 5: the verifier

I ran `python3 verify_506_short_read_shared_verify.py` on the audited file
read from the branch: all blocks A-H pass, `OK: 15175 short-read-shared-verify
checks passed`, in about 2 s. It uses only integers, `Fraction`s and a
rigorous `atanh(1/3)` bracket for `ln 2`; there is no floating point, no
Monte Carlo and no imported verifier. Block F's exhaustive cases are
`L = 2, |g| <= 6` and `L = 3, |g| <= 5`, and block H is a brute-force
singleton-fibre check for `L = 2..4`, `h <= 8`: finite evidence for
Lemma 3.3, whose proof is general.

One minor gap: block C's check `6A^2 >= (u+2) + 2K4` does establish the
soundness envelope `6A^2 >= (u+2)ln2 + K4 ln4` (since `ln2 < 1`,
`ln4 < 2`), but it does **not** establish the completeness envelope
`A^2/2 >= (u+2)ln2 + L ln4`, which the note also cites block C for
(Theorem 2.5's truth certificate). The latter is true; my block E checks it
exactly with the rational bracket. The audited script is otherwise exact
where it claims to be.

## 7. Item 6: merge safety

At the newest fetched tip `origin/optimal-noisy = e18cebbe2e2a`:

* `git merge-tree --write-tree origin/optimal-noisy 16e446d7` exits `0`
  (tree `6a6733aa`);
* `git rev-list --merges origin/optimal-noisy..16e446d7` is empty; the range
  has one commit, `16e446d7`;
* the merge base is `0921f1da`, and the branch changes only the two new
  files above; `main` is an ancestor of `origin/optimal-noisy`.

The audited branch was not edited by this audit.

## 8. What this audit does not do

It does not re-audit the branch notes it cites, does not re-prove their
statistical theorems line by line, does not formalize anything in Lean, and
does not claim milestone 2, a general lower bound, or any manuscript change.
The analytical claims are checked by re-reading and re-derivation, not by
machine; the companion script checks the finite arithmetic and small
instances it names.

## Ledger

* **Question.** Are the `SHORT` tag (fixed, deterministic, absolute-constant
  `O(nL)`), the `(P-sound)`/`(P-complete)` pair with `C_0 = 2^4096` and
  `c_q = 2^4140` on `H(L) = R0 u R1 u R2 u R3`, the four composition
  repairs, and the restated composition with `C = 2^4149` correct, and does
  the audited branch merge cleanly?
* **Result.** Yes, with local repairs and caveats. The tag's `2^1016` work
  bound is correct for `L < 400` and it fits Definition V as tag 10 of an
  extended verifier; `(P-sound)` and `(P-complete)` re-derive with absolute
  constants, except that the `B = L` line `n >= 2^4096 c_B L^3 u` is false
  and must be replaced by the separate `10^-8` bound (the conclusion `s >= A`
  is true). The observed-window counterexample is exact and correct. The
  dense witness is repaired at `n_0`, the `+1` ceiling gives `2^4149`, and
  the `4/3` step is right. The composition is unconditional on
  `{L < 400} u R4 u W_R1 u H_gamma3` and conditional exactly on `X7'`-`X10'`
  at `L >= 400`, with the near-periodic route inside `R0` and listed
  separately. The verifier runs and is exact; block C's log-envelope check
  covers only the soundness form. Merge is clean with no merge commits.
* **Epistemic class.** Independent audit: re-derived analytical steps, exact
  finite checks, documentary cross-checks against audited sources. No new
  estimator, no Lean, no lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  oriented uniform-start common-length reads; primitive circular truths with
  singleton own-length spectrum fibre; `N*` with a comparator that knows `B`
  but not `h`; Definition P with Definition V; the audited branch statements
  at their quoted scopes.
* **Evidence.** The audited packet at `16e446d7`; the audited context notes
  on `origin/optimal-noisy = e18cebbe`; the re-derivations of Secs. 2-7;
  `verify_506_short_read_shared_verify_audit.py` (18847 exact checks); the
  merge-tree and merge-commit checks of Sec. 7.
* **Failed approaches.** Reading the `N_y = 0` coordinate as automatic
  (it is not: `nq > A sqrt(nq) + A^2` is possible). Using
  `n >= 2^4096 c_B L^3 u` at `B = L`. Reading tag 10 as already part of the
  audited ten-tag `VERIFY_u`. Citing block C for the completeness
  Bernstein envelope. Treating `H_q^NP` as forcing `h = L` without `R0`.
  Assuming `K4 <= U` at `n = 4D`.
* **Recommended next packet.** (i) `X7'`/`X8'`/`X9'`/`X10'` at `L >= 400`
  with certificates fitting the shared verifier. (ii) A small follow-up
  correcting the two local lines (the `B = L` bound, the block-C envelope
  label) and re-checking the `u`-uniformity wording. (iii) Independent
  audit of the composition's conditional branches once they exist.
* **Branch and commit.**
  `research/506-s49-srfaudit-20261212`, based on `origin/optimal-noisy`;
  this note and `verify_506_short_read_shared_verify_audit.py` are committed
  on it (signed).
