# Independent audit of the same-length support note (nstar6) (#506)

Status: **independent audit**, session 49. The auditor wrote neither the
audited note nor its verifier. Audited source, fetched from
`origin/research/506-s49-nstar6-20261211` at `e8a94ac` (base `696dfa3`;
proof commit `b7d3f96`, repair commit `e8a94ac`):

* `docs/research/nstar6-same-length-support-506.md`, with
  `docs/research/verify_506_nstar6_same_length_support.py`.

Context read first: the accepted notes on `main` (`docs/research/*-506.md`),
the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), and on
`origin/optimal-noisy` the same-length notes
[nstar3-uniform-separation-506.md](nstar3-uniform-separation-506.md) with
[nstar3-audit-506.md](nstar3-audit-506.md),
[nstar4-uniform-separation-506.md](nstar4-uniform-separation-506.md) with
[nstar4-audit-506.md](nstar4-audit-506.md) (whose Theorem A failed at
`k* >= 3` because a mixture-convexity step went the wrong way), and
[nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
with [nstar5-audit-506.md](nstar5-audit-506.md). The audited note itself is not
on this branch; it is cited by branch and commit only, and every step relied on
is re-derived below.

Scope is exactly the #506 lock: `epsilon = 1/20` symmetric substitution
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; primitive circular truths with
singleton own-length `L`-spectrum fibre, unknown length `L <= h <= B`,
`L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common
length `L`; the estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`, with
worst-case word-RAM `O(nL)`. No other noise rate is considered, no Lean
formalization is claimed, and no milestone completion is asserted.

Finite verifier (independent code; it imports neither the shipped verifier nor
any research-branch file):

    python3 docs/research/verify_506_nstar6_audit.py

It ends with `all checks passed` (about one minute). All verdicts are per
claim.

## 0. Verdict summary

| # | Claim (nstar6) | Verdict |
| --- | --- | --- |
| 1 | Lemma 1: a non-zero `f` on `Sigma^m` with all marginals of order `< m` zero has `\|supp f\| >= 2^m` | **PASS**; the `e8a94ac` repair of the one-slice case is correct, and the remaining induction is valid |
| 2 | Lemma 2: `K^{tensor m} D_J = lambda^m D_J` for `\|J\| = m` | **PASS** |
| 3 | Lemma 3: `\|\|D_J\|\|_1 >= 2^m/h` | **PASS** |
| 4 | Theorem: `KL(q_S\|\|q_T) >= (1/2)(4 lambda^2)^m/h^2` | **PASS** |
| 5 | `k* >= 3` forces equal one-letter composition, hence `m >= 2` | **PASS**; `k* >= 2` already suffices |
| 6 | Corollary: `KL >= 8 lambda^4/h^2 >= 8 lambda^4 L/B^4` | **PASS** |
| 7 | Sec. 5 comparison with the `k* = L` family (`m = 3`, "the upper bound is smaller") | **PASS with correction**: `m = 3` is right, but the upper bound is *larger* than the audited bound; the non-counterexample conclusion stands |
| 8 | Cross-length pairs | **Outside the audited packet**; the same argument does give a bound (Sec. 7), which does not decide `(US)` |

No claim of the audited note is a **FAIL**. The audited theorem is correct as
stated; item 7 is a mis-stated numerical comparison in a remark, not a
load-bearing step.

Notation: `lambda = 14/15`, `4 lambda^2 = 784/225 > 1`,
`8 lambda^4 = 307328/50625 = 6.070677...`.

## 1. The exact marginal argument

Let `S, T` be circular words with window laws `p_S, p_T` on `Sigma^L` and
`D = p_S - p_T`, so `D` has total mass zero. For a coordinate set `J`,
`D_J` is the marginal. Let

    m = min { |J| : J nonempty, D_J != 0 }.

Every marginal of `D` of order `< m` is zero, and the full marginal at
`J = [L]` is `D`, so `m <= L` when `D != 0`. With `q_S = K^{tensor L} p_S`,

    (q_S)_J - (q_T)_J = K^{tensor m} (p_S)_J - K^{tensor m} (p_T)_J
                      = K^{tensor m} D_J,

because marginalizing the output of `K^{tensor L}` onto `J` leaves exactly
`K^{tensor m}` applied to the input marginal on `J` (the remaining channel
factors are stochastic). This identity is exact and is the object the note
works with; it is *not* the failed bridge of the nstar4 note, which averaged
read-side conditional divergences. There is no convexity or averaging step
anywhere in the audited proof.

## 2. Lemma 1 and the `e8a94ac` repair

**Statement.** If `f` is a non-zero real function on `Sigma^m` and every
marginal of order `< m` vanishes (the empty marginal is the total mass), then
`|supp f| >= 2^m`.

**Why the proof is right.** Identify `Sigma` with a finite abelian group `G`
(any group structure on the set works). In the character basis, a vanishing
marginal of order `k` kills every Fourier coefficient whose multi-index has
size `<= k`, so `f` has degree at least `m` (all coefficients of size `< m`
vanish). Slice on the last coordinate, `f = sum_a delta_a tensor f_a`, and
use

    hat f(S union {m}, chi_S tensor psi)
        = (1/|G|) sum_a psi(a) hat f_a(S, chi_S).

For `|S| < m-1` this vanishes for every `psi`, hence each `f_a` has degree at
least `m-1`. For `|S| = m-1` the trivial-`psi` coefficients of `f` vanish, so
`sum_a hat f_a(S, chi_S) = 0`.

* If two slices are non-zero, induction gives support `>= 2^{m-1}` each, and
  the slices are disjoint, so `|supp f| >= 2^m`.
* If exactly one slice `f_{a_0}` is non-zero, the last equation makes all its
  degree-`(m-1)` coefficients vanish; with degree `>= m-1` in the remaining
  `m-1` coordinates every coefficient vanishes, so `f_{a_0} = 0`, a
  contradiction.
* If all slices vanish then `f = 0`, excluded.

**What the repair changed.** At `b7d3f96` the one-slice case read "it has
degree at least `m`; induction gives `|supp f| >= 2^m`". That misapplies the
induction: `f_{a_0}` lives on `m-1` coordinates, and a degree-`m` function on
`m-1` coordinates cannot be fed to the induction hypothesis with parameter
`m`. The repair at `e8a94ac` replaces that sentence by the correct conclusion
`f_{a_0} = 0`, a contradiction. I re-derived the argument above and the
repaired version is valid for every finite alphabet. The two-slice case and
the base case are unchanged and correct.

Finite checks: the verifier reproduces the exact minimum support `2^m`
exhaustively over the Boolean alphabet for `m <= L <= 4` and over
`(Z/2 x Z/2)` at `L = m = 2`, and samples random combinations over `Z/3`.
These are corroboration only; the lemma is proved.

## 3. Lemmas 2 and 3

**Lemma 2.** Expand

    K^{tensor m} = sum_{T subseteq J} lambda^{m-|T|} (1-lambda)^{|T|} Pi_T,

where `Pi_T` averages the coordinates in `T`. The measure `Pi_T D_J` is
supported on `J \ T`: it is the marginal of `D` on `J \ T` tensored with the
uniform law on `T`. For `T != J` that marginal has order `m - |T| < m` and
vanishes; for `T = J` it is `(total mass of D_J)` times uniform, and the total
mass is `D(Sigma^L) = 0`. So only the `T = empty` term `lambda^m D_J`
survives. Correct.

**Lemma 3.** For same-length `h`, entries of `D_J` are integer multiples of
`1/h`. By Lemma 1, `|supp D_J| >= 2^m`, and a non-zero multiple of `1/h` has
absolute value at least `1/h`; hence `||D_J||_1 >= 2^m/h`. Correct.

The verifier checks both exactly in `Fraction` arithmetic on the nstar3 pair
`0000101`/`0001001` at `L = 3` (`m = 2`), the nstar4 family at `L = 5`
(`m = 3`) and the `m = 4` pair of the note (`m = 4`), including
`|supp D_J| >= 2^m` and `||D_J||_1 >= 2^m/h`.

## 4. The theorem

Choose `J` of size `m` with `D_J != 0`. Data processing for the marginal gives
`KL(q_S||q_T) >= KL((q_S)_J||(q_T)_J)`. By Lemma 2 the difference of the two
marginals is `lambda^m D_J`, so Pinsker and Lemma 3 give

    KL >= (1/2) ||lambda^m D_J||_1^2
       >= (1/2) lambda^{2m} (2^m/h)^2
        = (1/2)(4 lambda^2)^m / h^2.

For `m >= 2` this is at least `8 lambda^4/h^2`. The corollary uses
`h <= B` and `B^2 >= L` (`B >= L >= 2`) to get
`1/h^2 >= 1/B^2 >= L/B^4`. All correct.

`D` is the right object: it is the difference of the *pre-noise* window laws of
the true words, and the channel is applied only afterwards, through the exact
marginal identity of Sec. 1. Nothing depends on the read-side mixture whose
convexity defeated the nstar4 proof.

## 5. Quantitative sanity: can `(4 lambda^2)^m` exceed what is possible?

`4 lambda^2 > 1`, so the bound grows with `m`; this is the one place worth
checking. It cannot run away:

* `D_J` is a difference of two window marginals, so
  `|supp D_J| <= h + h'` (`2h` in the same-length case). Lemma 1 gives
  `2^m <= |supp D_J| <= 2h`, i.e. `m <= log_2(2h)`. Hence
  `(1/2)(4 lambda^2)^m/h^2 = O(h^{log_2(4 lambda^2) - 2}) = O(h^{-0.199})`,
  which is small, not impossible. A naive bound `2^m <= h` would be wrong:
  the `m = 4`, `h = 12` pair of the note itself has `|supp D_J| = 16 > h`,
  which is consistent because `D_J` is a *difference* of marginals. The
  audited note does not make the wrong claim; it only says `m` cannot grow
  independently of the word length, which is correct.
* The `k* = L` family of nstar4 Proposition C has `m = 3`, so the audited bound
  at `h = 2L` is `8 lambda^6/L^2 = 5.288.../L^2`, while the proved upper bound
  is `(28/15) log 57 / L = 7.5475.../L`. Since `5.288/L^2 <= 7.5475/L` for all
  `L >= 1`, the lower bound does not contradict the upper bound; the family is
  a non-counterexample, exactly as the note says. The note's sentence "the
  upper bound is smaller" is reversed: the upper bound is larger, which is why
  the method is far from tight there.
* Exact census (`h <= 10`, `L <= 5`, binary; `h <= 6`, `L <= 3`, four-letter):
  every pair satisfies the bound, with worst ratio `1.0828` (binary,
  `h = 10`, `L = 2`, `m = 2`) and `1.1067` (four-letter, `h = 6`, `L = 2`,
  `m = 2`). The shipped verifier's census stops at `h <= 8` and so does not
  include the `m = 4` witness; that witness has exact `KL = 1.4425` against the
  bound `0.5118`, also consistent.

## 6. The `k*` step and the hypotheses

`k*` is the first window order at which the contiguous window laws differ.
`k* >= 2` already makes the length-1 window laws agree, i.e. the one-letter
compositions agree, i.e. the order-1 marginal of `D` vanishes and `m >= 2`.
The note uses `k* >= 3`, which is sufficient but not sharp. The converse
"equal composition implies `m >= 2`" is checked on every census pair.

The argument uses neither the singleton-fibre nor the primitivity hypothesis.
It needs only that the two read laws differ (equivalently, since `K` is
invertible, that the two window laws differ). For #506 truths those hypotheses
are what upgrades "different truths" to "different window laws" at the same
length: if the length-`L` window laws agreed, each word would lie in the
other's own-length spectrum fibre, and a singleton fibre forces the same
rotation class. The corollary states "different read laws" explicitly, so this
step is not hidden.

## 7. Does the same argument give cross-length bounds?

Yes, with one change, and it stays short of `L/B^4`. This is outside the
audited packet and is recorded only to answer the question; it is not used by
the audited note and I do not claim `(US)` or milestone completion.

For circular words of lengths `h, h'` and `g = gcd(h,h')`, the entries of
`D = p_S - p_T` are integer multiples of `g/(h h')` (the common denominator is
`lcm(h,h')`). Lemma 1 is unchanged, so `||D_J||_1 >= 2^m g/(h h')`, and the
same Pinsker step gives

    KL(q_S||q_T) >= (1/2)(4 lambda^2)^m g^2/(h^2 h'^2).

At `m = 2` this is exactly `8 lambda^4 g^2/(h^2 h'^2)`, which is nstar5's
audited `k* = 2` bound. For proportional compositions the order-1 marginal
vanishes, so `m >= 2`, and since `4 lambda^2 > 1` the right-hand side is at
least the `m = 2` value for every `k*`. For primitive proportional survivors
nstar5 proves `g >= 2`, giving `KL >= 32 lambda^4/B^4`, a `B^-4` bound with an
`L`-independent constant. This is still short of the target `c L/B^4` by a
factor `L`, so `(US)` remains open; it does not decide the cross-length
question. A finite census (`h < h' <= 8`, `L <= 4`, binary) satisfies the
bound with worst ratio `1.1254`.

## 8. Corrections to the audited note

1. Sec. 5, family comparison: "The upper bound is smaller" should read "the
   upper bound is larger" (the audited lower bound is `5.29/L^2`, the nstar4
   upper bound is `7.55/L`). The conclusion "far from tight; remains a
   non-counterexample" is correct.
2. Sec. 5, first bullet: the `8 lambda^4/h^2` statement covers `k* >= 2`
   (equal composition). For `k* = 1` the same theorem gives `2 lambda^2/h^2`,
   which still dominates the nstar4 note's claimed `lambda^2/h^2`, so "covers
   every `k*`" is true only with that qualification.
3. Ledger, "Recommended next packet": the common denominator for cross-length
   pairs is `lcm(h,h') = h h'/g`, so the mass bound is `g/(h h')`, not
   `1/(h h')`; the resulting bound is the one in Sec. 7 above.
4. The note's "k* >= 3 forces equal composition" can be sharpened to
   `k* >= 2`. Harmless.

## 9. What this audit does not do

* It does not formalize anything in Lean and makes no manuscript claim.
* It does not decide the cross-length `(US)` question; Sec. 7 only records what
  the argument yields there.
* It does not search for a counterexample to the audited theorem, because the
  theorem is proved; the census is consistency evidence, not a substitute for
  the proof.

## Ledger

* **Question.** Independently audit the same-length separation note at
  `origin/research/506-s49-nstar6-20261211` (`e8a94ac`): the support lemma and
  its one-slice repair, the marginal collapse, the mass bound, and the
  Pinsker/data-processing step giving
  `KL >= (1/2)(4 lambda^2)^m/h^2 >= 8 lambda^4/h^2 >= 8 lambda^4 L/B^4` for
  `k* >= 3`.
* **Result.** All four analytical claims pass. The `e8a94ac` repair fixes a real
  induction gap in the one-slice case and is correct. `k* >= 3` can be
  sharpened to `k* >= 2`. The family comparison in Sec. 5 has a reversed
  inequality but its conclusion stands. The same argument gives the
  cross-length bound `(1/2)(4 lambda^2)^m g^2/(h^2 h'^2)`, which at `m = 2`
  reproduces nstar5's `8 lambda^4 g^2/(h^2 h'^2)` and still misses `L/B^4` by a
  factor `L`.
* **Epistemic class.** Independent analytical audit with exact finite
  verification; the audited theorem is a proved analytical result (no Lean).
* **Assumptions.** `epsilon = 1/20` symmetric substitution; circular truths;
  `L >= 2`; same length `h` for the theorem; `k* >= 2` for the `m >= 2`
  conclusion; the #506 singleton-fibre/primitivity hypotheses are not used by
  the proof, only to identify distinct truths with distinct window laws.
* **Evidence.** `verify_506_nstar6_audit.py` (ends `all checks passed`):
  exact support-lemma searches, exact collapse and mass checks, the
  `m = 4` #506 witness with its KL, a wider same-length census (33377 binary
  and 537587 four-letter pairs) and a cross-length census (8403 pairs).
* **Failed approaches.** Expecting `m <= log_2 h` (false: a difference of two
  window laws has support up to `2h`); treating the `m = 4` pair's absence
  from the shipped census as evidence against the note (it is outside the
  census range, and its KL clears the bound).
* **Recommended next packet.** The same-length `k* >= 3` column is now closed
  at `8 lambda^4/h^2`; the remaining same-length question is the optimal
  constant or a matching upper bound. The cross-length `(US)` question is
  unchanged and still open; Sec. 7's `32 lambda^4/B^4` is the `k* = 2` level
  for every `k*` and is the natural starting point.
* **Branch and commit.** `research/506-s49-ns6audit-20261211`; commit recorded
  in the branch history. The audited branch was not edited.
