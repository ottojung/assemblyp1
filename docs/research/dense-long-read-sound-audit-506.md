# Independent audit of the dense long-read soundness note (#506, `X6'`)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-r4baudit-20261211`, based on `origin/optimal-noisy` at
`13c51f1`. It audits `dense-long-read-sound-506.md` and
`verify_506_dense_long_read_sound.py` at `b54d75a` on
`research/506-s49-r4big-20261211` (which is based on `b186095`, an ancestor
of the current tip). I did not write the audited note. Exactly
`epsilon = 1/20`; no Lean; no manuscript change; no milestone completion is
claimed here. The audited note is not on my branch, so it is cited by name
and branch rather than linked.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Imports at their audited, corrected statements with hypotheses met | **PASS** |
| 2 | Theorem 6.1, (P-complete) on `R4` at every `L >= 2`, `C0 = 2^42` | **PASS** |
| 3 | Theorem 5.1, (P-sound) for every truth, absolute `C0` | **PASS with repairs** (mesh exponent, `N* >= 1`, `B = L` case, verifier representation) |
| 4 | Worst-case `O(nL)` work with an absolute constant; the `D = 4^L` training step | **PASS** |
| 5 | Comparison with `F*`; `R4` at `L < 400`; consistency with the short-read branch | **PASS with repairs** (the displayed `F*` work witness is not a valid inequality) |
| 6 | Honesty of what remains | **PASS** (one imprecise reason in Remark 8.2) |
| 7 | Verifier and merge safety | **PASS** |

The two central theorems survive re-derivation. I found no fatal error. The
repairs of item 3 are local and are needed for the proof as written; the
repair of item 5 concerns an expository inequality imported from the `F*`
note, not the `G*` claim.

## 1. Method

I read the audited note and verifier at `b54d75a`, and the context notes at
the newest `origin/optimal-noisy` tip: the three dense-regime notes
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) (`#550`),
[dense-certified-prefix-506.md](dense-certified-prefix-506.md) (`#551`),
[projected-dense-prefix-506.md](projected-dense-prefix-506.md) (`#553`),
their audit records in
[coverage-selector-audit-506.md](coverage-selector-audit-506.md) and
[composition2-audit-506.md](composition2-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P/V),
[short-read-long-genome-506.md](short-read-long-genome-506.md) with
[short-read-long-genome-audit-506.md](short-read-long-genome-audit-506.md),
[short-read-long-genome-final-506.md](short-read-long-genome-final-506.md)
with
[short-read-long-genome-final-audit-506.md](short-read-long-genome-final-audit-506.md),
[short-read-branch-506.md](short-read-branch-506.md),
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(`X5(2)`), [full-read-length-guard-506.md](full-read-length-guard-506.md)
(`X5(3)`), and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

I re-derived the guard arithmetic, the Bernstein exponent, the `D = 4^L`
union, the Fano conversion, the row-sum certificate and the work accounting;
I ran the audited verifier read-only; and I wrote an independent exact
verifier,
[`verify_506_dense_long_read_sound_audit.py`](verify_506_dense_long_read_sound_audit.py),
whose 5840 checks are exact integer/`Fraction` arithmetic only (no floating
point, no Monte Carlo).

## 2. Item 1: imports

Each cited result is quoted at the statement its audit records.

* **`#550` (P15).** Audited PASS at `631eacf` (two audits recorded in
  `c9e2789`; the coverage row's evidence label is repaired, no mathematical
  change). The note uses Sec. 2-3: the event `E`, the Bernstein guard,
  the exact support, the count-one minimizer, the eligibility band,
  `|H-h| <= 2K`, `M <= 4K+1`, and the lap closure. These are the audited
  statements. `#550`'s `F_w` bounds are `Var(F_w) <= V^L` and
  `|F_w| <= V^L`, so the centered Bernstein bound is `2V^L`; its guard is
  `n1 >= 16384 U^2 V^L a`. `G*` re-derives the weaker sufficient guard
  `n1 u0^2 >= 3 V^L a` with `u0 = K/U^2 <= 1/(64U)`, and the exponent is
  then `>= 1.5a/(1+1/96) > a`. I re-derived this from
  `n1 u0^2 >= 2^11 u L V^L` and `2^11 u L >= 3(u+2L+8)`; it is correct.
  Nothing depends on a numeric value of the kernel-checked imports.
* **`#551` (P16).** Audited at `00e2dad` / `7238a89`, PASS. The note uses
  Sec. 3 (lap closure), Sec. 4 (comparable-law prefix certificate and
  sentinels) and Sec. 5 (bounded-word implementation, fixed-point log
  series). The hypotheses are `B > L`, `t >= 3`, `m >= 4096 s`; `G*` has
  `m = n2 >= 2^20 s` and `t = u`.
* **`#553` (P17) and the `9dcdd1f` projected-distance claims.** Audited
  PASS at `9dcdd1f`, conditional on the audited `#550`/`#551` (recorded in
  `c9e2789`; the coverage row's evidence label is repaired). The note uses
  (1) `KL <= 4d` and `H^2 >= d/72`, (2) `s d >= (t+log2(r+1))/64`, the
  Johnson-Lindenstrauss dimension `k = ceil(C1(t+log2(2M+2)+10))` with
  conditional projection failure `2^{-t-4}`, and (3)
  `d/4 - 5eps/4 <= dlow <= d`. I re-derived (1) and (3) exactly (see the
  audit verifier, block D): (1) is chi-square `<= 4d` plus the
  `(sqrt(r)-1)^2` factor `1/9` and `q_i <= 4q_1`; (3) follows from
  `(d-eps)/2 <= dtilde <= 3(d+eps)/2` and `dlow = max(0, dtilde/2 - eps)`.
  `C1` is an absolute constant with no numeric value; the audited note
  says so in Sec. 9 and `C0` does not depend on it.
* **`X4`.** The partition `R0`-`R4` and `K4 = max(64K, ceil((DKL)^{1/4}))`
  is proved and audited (`selector-composition-506.md` Lemma 3.1). Hence
  `R4 = {h >= K4} = {h >= 64K} cap {h^4 >= DKL}`.
* **`X5(2)`.** `N* >= (ln2)/(684 v5) B^4 t/L` with `v5 = 45472/855`
  ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  Sec. 7), i.e. about `B^4 t/(52480 L)`. The note's `c_B = 1/52500` is a
  valid smaller constant: my verifier checks exactly that
  `52500 ln2_lb >= 684 v5` with a 10-term rational lower bound for `ln2`.
* **`X5(3)`.** `N*(L,L,delta) >= 10^{-8} L(t+ln L)` (audited, through
  `X5`); the note uses the weaker `10^{-8} L u`.
* **Definition P/V** ([composition3-promise-506.md](composition3-promise-506.md)
  Sec. 3.2, audited). (P-complete) is on the home class at `N_q`, (P-sound)
  is for every truth `|S| <= B` at `C_0 N*`; `VERIFY_u` is fixed,
  deterministic, `O(nL)`, and no soundness is assumed of it. The note's
  theorems match these quantifiers.

Verdict: **PASS**. All imports are used at the audited statements, and no
import is used outside its proved hypothesis except the vacuous `B = L`
case of item 3.

## 3. Item 2: Theorem 6.1, (P-complete) on `R4` at every `L >= 2`

`H_q = R4`, `N_q(B,L,u) = C0 N*(B,L,2^-u)`, `c_q = C0 = 2^42`.

For `S in R4` and `B >= h = |S|`: `h >= K4 > L` (since
`K4 >= 64K >= 64L > L`), so `B > L` and `X5(2)` applies. With
`C0 c_B = 2^42/52500 >= 2^13 = C_U`, `B` is feasible for the maximum
defining `U`, hence `U >= B >= h`; also `B <= (nL)^{1/4} <= n+L+1`. This is
the same guard lemma as `X1'(3)` in composition3 (there with a `4/3`
factor), and the note proves the `B <= n+L+1` line that the parent
short-read audit flagged as missing. Then `U >= K4 >= 64K` and `U >= L`.

The remaining guards follow from `n >= C0 N*`:
`D <= n/4` because `nL >= C0 c_B B^4 u >= C0 c_B D K u` and
`C0 c_B K u >= 4`; `u <= n`; `n >= 4`. On `E`, `M <= 4K+1 <= 5K`, the
truth is eligible, `A` is the exact support, and every eligible spectrum is
in `C_506` by the lap closure. With `n2 >= n/2 >= C0 N*/2 >= 2^20 s`
(`s <= 2N*`, item 3), the reconstructible prefix is certified on the
projection event, and the holdout ML error is at most `2^{-u}/4`. The
total is `2^{-u-7}+2^{-u-4}+2^{-u}/4 < 2^{-u}`. The emitted `g_h` spells the
true spectrum and is a rotation of `S` by the singleton fibre, and
`VERIFY_u` accepts it.

The proof is uniform in `L`: `K4`, `K`, `D` and `M` enter only through the
guards and the budget checks, all of which are bounded by `U^4 u = O(nL)`.
The constant `C0` needs only `C0 >= 2^22`,
`C0 c_B >= C_U`, `C0 10^{-8} 2 >= 1` and `C0 c_B K u >= 4`; the worst
cases are `K = 3`, `u = 3`, `L = 2`. I checked them exactly (block B).

Verdict: **PASS**.

## 4. Item 3: Theorem 5.1, (P-sound) for every truth

The statement is Definition P's (P-sound) verbatim with `C_0 = C0 = 2^42`.
I checked each requested step.

* **`U >= h` before the loop.** If `B > L`, `X5(2)` gives
  `nL >= C0 c_B B^4 u >= C_U B^4 u`, so `B` is feasible and `U >= B >= h`.
  If `B = L`, then `h = L` and the guard `U >= L` gives `U >= h`. This is
  correct. The `B = L` case uses only the explicit guard, not `X5(3)`.
* **The truth is in the certified prefix.** On `E`, `h` is eligible and
  `c_h = c`; the reconstructible prefix consists of candidates of length
  `<= B`, all in `C_506` by the lap closure, and `h <= B` lies in it. At
  `s = N*(B,L,2^{-u})`, the unrestricted minimax rule has error `<= 2^{-u}`,
  and `n2 >= 2^20 s` lets `#553` (2) certify the whole prefix by the row-sum
  argument. The certificate is independent of the holdout. Correct.
* **ML plus `VERIFY_u`.** `VERIFY_u` accepts `(g, c)` iff `c` is the cyclic
  `L`-window multiset of `g`. The branch returns `g_H` spelling `c_H`, so
  the verifier accepts. A verified `g_H` is a rotation of `S` iff
  `c_H = c`: if `c_H = c` then `H = sum c = h` and the singleton fibre
  identifies the rotation class; if `g_H` is a rotation of `S` then
  `c_H = c`. So a wrong verified output implies the holdout ML picked a
  candidate beating the truth, whose probability the row-sum certificate
  bounds by `2^{-u}/4`. Correct.
* **The error sum.** `1/128 + 1/16 + 1/4 = 41/128 < 1` (block C).
* **`s <= 2N*`.** `s = N*` and `N* >= 1`, so `s <= N*+1 <= 2N*`. This is
  correct but **not justified in the note**: `N*` is a sample count
  (an infimum over integers, per composition3 `X2'`'s remark), and
  `N* >= 1` because with zero reads no estimator can have error
  `<= 1/8` (there are at least two rotation classes at every `L`).
  One line should say this, or the proof should use `N*+eta` as
  composition3 does.
* **The `D = 4^L` union.** `2D e^{-a} = 2 * 4^L e^{-(u+2L+8)}` and
  `2^8 (4/e^2)^L e^{-8} <= 1` at `L = 2`, with `(4/e^2)^L` decreasing. I
  checked the exact rational `256 (2304/4225)^2 (24/65)^8 < 1` and the
  monotonicity. There is **no hidden `L`-, `B`- or `h`-dependence**: the
  per-window Bernstein exponent is `>= a` uniformly (the guard
  `n1 u0^2 >= 3 V^L a` uses `U^4 u <= nL` and `K^2 >= L^2 V^L`), the
  union is over exactly `D` windows, and the error terms are `2^{-u-7}`,
  `2^{-u-4}`, `2^{-u}/4` with no `L`. The comparability ratio also needs no
  density: `H/h in [31/32,33/32]` follows from `|H-h| <= 2K` and
  `U >= 64K`, since `|H/h - 1| <= 2K/U <= 1/32`; the clean-mass ratio and
  the noisy ratio are both in
  `[31/95*32/33, 95/31*33/32]` (the `H` ratio is `[32/33,33/32]` in the
  direction of the ratio), which is inside `[1/4,4]` (block D). So
  (P-sound) does extend to non-dense truths as claimed.

**Repairs.**

1. **Mesh exponent (real gap as written).** Sec. 2 fixes `a = u+2L+8`
   (the Bernstein exponent), and step 4 requires the dyadic projection
   mesh `2^{-a}` to satisfy `2^a >= 10^4 n2 D`. These are incompatible in
   general: at `u = 3`, `L = 2`, `n2 = 10^6`, `2^a = 2^15 = 32768` while
   `10^4 n2 D = 1.6 * 10^{11}` (block F). The repair is to use a separate
   mesh exponent `a0 = ceil(log2(10^4 n2 D))`; then the rounding error
   `sqrt(D) 2^{-a0}` is at most `1/(10^4 n2) <= eps = 1/(100 n2)`, and the
   work is unchanged in order (`a0 = O(log n)` under `D <= n/4`). The
   branch cannot guard `2^a >= 10^4 n2 D` instead: at `u = 3` and large
   `n` it would abstain on inputs above the (P-complete) threshold.
2. **`N* >= 1`** (above).
3. **`B = L` and `#553`.** `#553` is stated for `B > L`. For `B = L` the
   reconstructible prefix is a singleton, so `#553` (2) is vacuous and the
   row-sum certificate is trivial; the note should say this explicitly
   rather than cite Sec. 4 uniformly. The projection and comparability
   parts do not need `B > L`.
4. **Verifier representation and wording.** `VERIFY_u` must be `O(nL)` as
   an interface on every input (Definition V), including `D >> n`. The
   dense vector `c` should be passed sparsely (support at most `|g|`), so
   the comparison with the window multiset of `g` costs `O(|g| L)`. Also
   "VERIFY_u accepts exactly the emitted pairs" (Sec. 2) is too strong: it
   accepts every pair whose `c` is the window multiset of `g`, not only
   emitted pairs. "Accepts every emitted pair" is the true statement.

Verdict: **PASS with repairs**.

## 5. Item 4: worst-case `O(nL)` work with an absolute constant

* Base steps: guards, histogram `O(nL)`, inverse tensor `O(LD)` with
  `D <= n/4`, event sweep `O(U+D)` with `U <= n+L+1` and `L <= n` on
  guard-passing inputs. All `O(nL)` with absolute constants.
* Candidate loops: `O(MDL + MD log(n+2) + DMk + M^2k)`, `M <= 5K`,
  `k = O(u+L)`. They are preceded by explicit saturated budget checks
  against `c_w(nL+L)`, so on every input the work is `O(nL)` with the
  absolute constant `c_w` (or the branch abstains).
* On `R4 cap E` the checks pass: `DKL <= h^4 <= U^4` and `U^4 u <= nL/C_U`
  give `D K L = O(nL)` and `D K u = O(nL)`; `K <= U/64` gives
  `M^2 k = O(K^2(u+L)) = O(U^4 u)`; `M D L = O(U^4)`;
  the `MD log(n+2)` term is split at `log2(U+1) <= 4L` (using
  `DK <= 2^{4L}`) or `U > 2^{4L}` (using `DK <= U`). No hidden
  `L`-dependence remains.
* **The `D = 4^L` training step is not enumeration.** `z_w` is the
  `L`-fold tensor product of the 4x4 inverse channel applied to the read
  histogram: `O(LD)` work, not `O(nD)` evaluations of every `F_w` on every
  read. `#550` states this explicitly ("It is not a separate evaluation of
  every `F_w` on every read"). The dense allocation is guarded before it
  happens, so undersampled inputs with `n << 4^L` abstain in `O(L)`.

Minor wording: "all powers have `O(L log n)` bits, a fixed number of
benchmark words" is pessimistic; the powers have `O(L)` bits, and
`L = O(log n)`, so `O(1)` logarithmic-width words (ordinary multiword
arithmetic). The conclusion is unaffected.

Verdict: **PASS**.

## 6. Item 5: comparison with `F*`

`F*` is the coordinate-certificate branch of
[short-read-long-genome-final-506.md](short-read-long-genome-final-506.md)
(`R4` at `L < 400`, `C0'(L) = 2C0(L)`), audited in
[short-read-long-genome-final-audit-506.md](short-read-long-genome-final-audit-506.md).

* **The `C0(L)` blow-up is a feature of that proof.** Proposition 3.3 is
  correct: its seventh term is `2^27 3 K4 D/kappa`, `K4 >= 64K >= 384L/5`,
  `D = 4^L`, and `kappa <= c_L c_B/(4L)` with
  `c_L = 2lambda^2(28/31)^{2L}`. This gives
  `C0(L) >= c L^2 (961/196)^L` with
  `c = 26091926323200000/7`, since `4(31/28)^2 = 961/196 > 1`. The audit
  confirmed it, and my verifier re-computes `C0(L)` from the note's own
  definition and checks the inequality for `L = 2..60`. It is a statement
  about that proof's union over `D` window coordinates and its pairwise
  separation `K_0 >= c_L/(h^2 h_g^2)`; it is not a lower bound on `N*` or
  on any other algorithm. The `G*` explanation is correct: `G*` has no
  union over windows (the `D` factor is absorbed by `(4/e^2)^L < 1`), no
  pairwise `KL` separation (Fano at `s = N*`), and the candidate union is
  the row-sum certificate over `M <= 5K` laws.
* **`G*` covers `R4` at `L < 400` too.** Theorem 6.1 is stated and proved
  for every `L >= 2`, and `#553` has no `L >= 400` restriction, so `F*` is
  no longer needed for `X6'` (if this audit is accepted). It is also
  cheaper: `2^42` versus `C0* < 2^2599`. The note's verdict table row 1
  still says "at every `L >= 400`" and the ledger's question still says
  "At `L >= 400`"; these are stale against the proved all-`L` theorem
  (repair: say every `L >= 2`).
* **Consistency with the short-read branch.** The short-read branch has
  home class `R0 union R1 union R2 union R3` and `(P-sound)` for every
  truth at `L < 400` with `C0 = 2^4096`; `G*` covers the disjoint `R4`
  with `2^42`. No statement conflicts, and at `L < 400` the combined
  soundness constant is `max(2^4096, 2^42) = 2^4096`. They are not yet a
  composition: the selector needs one fixed `VERIFY_u`, and `G*`'s verifier
  is spectrum consistency.
* **Work-divergence display (repair).** Proposition 7.1 also says the `F*`
  work constant diverges, with
  `4^L/(C_U 64^4 K^4 u) >= (4/V^2)^L/(C_U 64^4 L^4 u)`. The conclusion may
  well be true, but the displayed chain is not valid as written: it uses
  `K^4` as an upper bound while `K >= L V^{L/2}` gives a lower bound. The
  correct bound is
  `4^L/K^4 >= (4/V^2)^L/(16 L^4)` (from `K <= 2L V^{L/2}`), and the
  inequality `D/(nL) >= D/(C_U 64^4 K^4 u)` does not follow from
  `nL >= C_U 64^4 K^4 u` (the direction is opposite). At `n = 4D`, where
  `D <= n/4` is tight and `C_U 64^4 K^4 u <= nL` for large `L`, one has
  `D/(nL) = 1/(4L)`, which is at most the displayed ratio (block G). The
  `C0(L)` divergence, which is the point of the comparison, is unaffected.

Verdict: **PASS with repairs**.

## 7. Item 6: honesty of what remains

The note does not claim milestone 2, Lean, a manuscript change, or a
general lower bound. Sec. 9 lists the shared `VERIFY_u` across all five
branches and the rebuilt selector, `X7'`-`X10'`, the missing Lean
formalization, the imported `C1`/projection probability, and the fact that
`c_q = 2^42` is an overestimate. Remark 8.3 states that `G*`'s verifier is
not the short-read verifier and that rebuilding the composition is not
done. This is an honest list; if anything it is conservative, since it does
not mention that `G*` also supersedes `F*` at `L < 400`.

One imprecision: Remark 8.2 explains the inapplicability of the old
Definition-3.1 refutation by "the branch emits only prefix-certified
candidates, and (P-sound) is a statement about that emission". The precise
reason is Definition P's per-truth `C_0 N*(B,L,2^{-u})` soundness threshold:
the coupling of Theorem 3.3' needs the same `n` at the truth `g` and at
`S_k`, whereas `N*(B,L,2^{-u})` grows quartically in `B`, so at the
soundness scale for `S_k` the total-variation distance `n * O(L)/h_k` is
not small. The conclusion (the old refutation does not apply under
Definition P) is correct.

Verdict: **PASS**.

## 8. Item 7: verifier and merge safety

The audited verifier runs in about 10 s and prints
`dense-long-read soundness checks passed (52311 checks)`. Blocks A-E are
exact integer/`Fraction` arithmetic; block F is an exhaustive small-case
enumeration at `L = 2, h <= 7` and `L = 3, h <= 6` (labelled finite
evidence for Lemma 3.1(5), not a proof); block G is a seeded Monte Carlo
block explicitly labelled "corroboration only, load-bearing for nothing".
The checks I spot-checked are correct (the `K` binary search, the union
absorption, the row-sum budget, the `M < 2^b/16` grid and the `F*`
constant). Two caveats: several loops repeat one inequality over a grid
(the 52311 count is not a count of independent claims), and block E's
`DK <= 2^{4L}` is checked only to `L = 200`; my note supplies the all-`L`
argument `K <= 2L V^{L/2}` and `2L <= (4/sqrt V)^L`. Neither affects a
conclusion. Line `check(Fraction(5 * K, 5) * 5 >= 6 * L, ...)` is
redundant with the next line.

My independent verifier
[`verify_506_dense_long_read_sound_audit.py`](verify_506_dense_long_read_sound_audit.py)
passes 5840 exact checks in about 3 s: thresholds and `K` bounds (A), the
sample constants including the exact `X5(2)` comparison (B), Bernstein and
the `D`-union (C), projected distances and Fano (D), the row-sum
certificate (E), the mesh counterexample and repair (F), the `F*` comparison
(G), and an exhaustive `L = 2, h <= 6` lap/eligibility check (H).

**Merge safety** into the current tip `origin/optimal-noisy` (`13c51f1`):

```
git log origin/optimal-noisy..b54d75a | grep -c 'Merge pull request'
0
git rev-list --count origin/optimal-noisy..b54d75a
2
git merge-tree --write-tree origin/optimal-noisy b54d75a   # exit 0
```

The audited branch is `b186095` plus two commits, and `b186095` is an
ancestor of `13c51f1`; the only files it changes are the note and the
verifier, which the newer tip does not touch. No `main` merge is present.

Verdict: **PASS**.

## 9. Repairs, in one list

1. Use a separate dyadic-mesh exponent `a0 = ceil(log2(10^4 n2 D))`; do not
   reuse the Bernstein `a = u+2L+8` (Sec. 2 and step 4).
2. Justify `N* >= 1` (or use `N* + eta`) before `s <= 2N*`.
3. State the `B = L` singleton case explicitly when citing `#553`.
4. Pass the certificate `c` sparsely so `VERIFY_u` is `O(nL)` for every
   input; say "accepts every emitted pair", not "exactly".
5. Correct the `F*` work-divergence display (factor 16 and the direction
   of the `nL` bound); the `C0(L)` divergence is unaffected.
6. Say every `L >= 2` in the verdict table and ledger question, matching
   Theorems 5.1/6.1.
7. Minor: `O(L)` bits, not `O(L log n)`, for the powers; the `K >= 6L/5`
   finite check in the verifier can be completed by monotonicity
   (`L <= 6` direct, `L >= 7` from `V^7 >= (6/5)^2`).

## 10. What this audit does not do

It does not formalize anything in Lean, does not audit `X7'`-`X10'`, does
not rebuild the selector with one shared verifier, and does not prove a
lower bound. It does not edit the audited branch. It gives no verdict on
the composition as a whole, only on the branch obligation `X6'` as
presented.

## Ledger

* **Question.** Does `dense-long-read-sound-506.md` at `b54d75a` really
  prove `X6'` at every `L` under Definition P: (P-complete) on `R4` and
  (P-sound) for every truth, with one absolute `C0 = 2^42`, absolute-constant
  `O(nL)` work, and no hidden `L`-, `B`- or `h`-dependence?
* **Result.** Yes, modulo the repairs of Sec. 9. The imports are at their
  audited statements; Theorem 6.1 and Theorem 5.1 survive re-derivation;
  the `D = 4^L` union is absorbed by `(4/e^2)^L < 1` with no hidden
  `L`-dependence; the work is `O(nL)` with an absolute constant and the
  training step is a tensor transform, not enumeration; `G*` covers `R4`
  at `L < 400` as well, superseding `F*`. The main repair is the dyadic
  mesh exponent, which must be chosen as `ceil(log2(10^4 n2 D))` rather
  than `u+2L+8`.
* **Epistemic class.** Independent audit: re-derived analytical proofs,
  exact finite arithmetic, source-scope reconciliation. No new estimator,
  no Lean, no lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  oriented uniform-start common-length reads; `N*` with a comparator that
  knows `B` but not `h`; Definition P/V; the audited context notes at the
  current `origin/optimal-noisy` tip.
* **Evidence.** The audited note and verifier at `b54d75a`; the audited
  source notes and their audit records at `13c51f1`; the re-derivations of
  Secs. 2-8; `verify_506_dense_long_read_sound_audit.py` (5840 exact
  checks); the merge-tree and merge-commit checks of Sec. 8.
* **Failed approaches.** Treating the F* finite-range constant `C0*` as
  `L`-uniform. Treating the old Definition-3.1 refutation as applying to
  Definition P. Reading `#553`'s `B > L` as needed in the `B = L`
  singleton case (it is vacuous there). Using `K^4` as an upper bound in
  the `F*` work display. Assuming `2^{u+2L+8} >= 10^4 n2 D` without a
  choice of mesh.
* **Recommended next packet.** (i) Apply the repairs and re-audit the two
  lines that changed. (ii) One shared `VERIFY_u` and the rebuilt selector
  composition with `G*` scheduled for `R4`. (iii) The same
  certificate-first soundness treatment for `X7'`-`X10'`.
* **Branch and commit.** `research/506-s49-r4baudit-20261211`, based on
  `origin/optimal-noisy` at `13c51f1`; this note and its verifier are
  committed on it (signed).
