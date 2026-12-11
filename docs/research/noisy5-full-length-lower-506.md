# #506 milestone 3: full-length 5%-noise lower bound, `t` term formalized

Status: **update: the `ln L` term and the combined `B = L` bound
`10^-8 L (t + ln L) <= n` are now kernel-checked** in
`AssemblyP1/StatisticalFano.lean` and `AssemblyP1/Noisy5TwoDefectLower.lean`,
independently reviewed in `noisy5-statistical-fano-review-506.md` and
`noisy5-two-defect-lower-review-506.md`. Earlier status:
**kernel-checked Lean formalization of the `t` term, independently
reviewed** in `noisy5-full-length-lower-review-506.md` (PASS: targeted build,
no placeholder, standard axioms only, statement matches (A) of
`full-read-nstar-sharp-506.md` section 3.2), plus a precise
plan for the `ln L` term. This packet does not complete the `B = L` lower
bound and does not claim milestone completion.

Base: `origin/research/506-s49-leanfeas-20261211` at `1601bd2`, on branch
`research/506-s49-leanbl-20261211`. Source note:
`docs/research/full-read-nstar-sharp-506.md` on
`origin/research/506-s49-blnstar-20261211` at `793e29c` (with the independent
audit repairs at `58d2f8f` read as well; the mathematical claim is unchanged).
Scope lock: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths, `h >= L >= 2`, branching
allowed; `n` iid uniform-start oriented reads of common length `L`; estimator
gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L`, `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. Controlling plan:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

The source note proves, at exactly 5% noise and `B = L`,

    N*(L,L,delta) >= 10^-8 L (t + ln L),   t = log_2(1/delta),  0 < delta <= 1/8.

Its lower bound is the sum of a two-point `t` term (§3.2) and a Fano `ln L`
term (§3.3). This packet formalizes the `t` term for every `Feasible5` and
`Feasible5U` comparator and leaves the `ln L` term as a plan.

## 1. What milestone 1 already provides, and what is reused

Reused without change:

- `AssemblyMinimax.iid_binary_risk`: for one-read laws `p,q` and a randomized
  binary test `f`, `(hellinger p q)^(2n)/4 <= max(error_p, error_q)`.
- `CleanSharpLower.kl_le_chiSq`: `KL(p||q) <= chi^2(p,q)` for pmfs with
  `q` positive on the support of `p`.
- `Noisy5AdjacentLower.testing_lower_of_divergence_le`: the Jensen affinity
  form of the binary testing lemma, keeping `exp(-KL/2)` and therefore not
  requiring `KL <= 1`. For a test with maximal error `<= delta`,
  `log(1/(4 delta)) <= C n` whenever `KL(p||q) <= C`.
- `CleanBoundaryL`: `InClass`, `outputMass`, `errorMass`,
  `outputMass_add_error`, `outputMass_add_le_one`,
  `runGenome_mem_class`, `runGenomeSym_mem_class`,
  `not_rotation_runGenome_runGenomeSym`.
- `Noisy5AdjacentLower`: `noisy5Law`, `base5`, `ratio5`, `inc5`, `Z5`,
  `noisy5Law_runGenome_eq`, `Z5_second_moment`, `prod_expect_single`,
  `prod_expect_pair`, `Feasible5`.

**No Fano-type or multiple-hypothesis lemma exists in the milestone-1 files**
(`grep -ri fano AssemblyP1/*.lean` is empty). The `ln L` term therefore
needs new generic formalization; see §4.

## 2. Formalized `t` term

Module: [Noisy5FullLengthLower](../../AssemblyP1/Noisy5FullLengthLower.lean).

New 5% algebra:

- `ratioB5 b a = baseChannel (1/20) b a / baseChannel (1/20) 0 a`,
  `incB5 b a = ratioB5 b a - 1`, `ZB5 b y = sum_k incB5 b (y k)`,
  `RB5 b y = sum_k ratioB5 b (y k)`.
- `readChannel_oneB`: the one-`b` read has channel ratio `ratioB5 b` at the
  `b` position.
- `sum_allA_oneB`: split a read sum into the all-`A` word and the single-`b`
  words.
- `noisy5Law_runGenomeSym_succ`: on `DNARead (m+1)`, the full-length law of
  `A^m b` is `P0 (1 + Z_b/(m+1))`.
- `w5 = 1568/15`, `K1_5 = 57 w5 = 29792/5`.
- `incD5 a = inc5 a - incB5 2 a`, `Z5 y - ZG5 y = sum_k incD5 (y k)`.
- `ZD5_second_moment`: `E_{P0}[(Z_C-Z_G)^2] = L w5`.
- `one_add_ZG5_div_ge`: `q_G/P0 = 1 + Z_G/L >= 1/57`.
- `noisy5_full_length_chiSq_le`:
  `chi^2(q_C,q_G) <= 57 w5 / L`.
- `noisy5_full_length_kl`:
  `KL(q_C||q_G) <= 57 w5 / L`.

Packaged results, all at `B = L` inside `InClass L L`:

```
noisy5_full_length_testing_lower (m) (hm : 1 <= m) ... :
  Real.log (1 / (4 * delta)) <= (57 * w5 / ((m+1 : Nat) : Real)) * n

feasible5_full_length_two_point (m) (hm) (delta) (hdelta0) (hdelta)
    (h : Feasible5 (m+1) (m+1) n delta) :
  (Real.log 2 / (3 * K1_5)) * ((m+1 : Nat) : Real) *
    (Real.log (1/delta) / Real.log 2) <= (n : Real)

feasible5U_full_length_two_point ... (h : Feasible5U (m+1) (m+1) n delta) : ...

feasible5_full_length_two_point_L (L n) (hL : 2 <= L) ... (h : Feasible5 L L n delta) :
  (Real.log 2 / (3 * K1_5)) * L * (Real.log (1/delta) / Real.log 2) <= n
```

The constant is `a = ln 2 / (3 K1) > 3.8 * 10^-5` (using `ln 2 > 0.69`). This
is exactly the `t` part of the source note's §3.2, not the `10^-8` combined
constant. No `ln L` term is claimed.

Axioms: the eight `#print axioms` reports at the end of the module list only
`propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `admit` or
`axiom`.

## 3. Finite verifier

[verify_506_full_length_lower.py](verify_506_full_length_lower.py) prints
`OK: 5463 checks passed`. It checks:

- exact channel constants `v5 = 45472/855`, `w5 = 1568/15`, `K1 = 29792/5`;
- for every read word and `L = 2,3,4,5`, exactly over the rationals: the
  density forms `q_C/P0 = 1+Z_C/L`, `q_G/P0 = 1+Z_G/L`,
  `q_G/P0 >= 1/57`, `E[(Z_C-Z_G)^2] = L w5`, and
  `chi^2(q_C,q_G) <= 57 w5/L`;
- the arithmetic of the planned Fano step: `K2 = 4135405568/225`,
  `K2 < 21875000` (equivalently `b/4 > 10^-8`), and `8^8 < 14^7`
  (the entropy inequality `h(1/8) <= (7/16) ln 4`).

The enumeration is a finite supplement only; the general statements are the
Lean theorems.

## 4. Plan for the `ln L` term (not formalized)

Source note §3.3: for `M = floor((L-1)/2)` and spacings
`d in {1,...,M}`, let `S_d` be `A` except `C` at positions `0` and `d`. Then
`q_d/P0 = 1 + 2 Z_C/L + (1/L) sum_i Z_i Z_{i+d}`, and for `d != e`

    E_{P0}[(q_d/P0 - q_e/P0)^2] = 2 v5^2 / L,
    KL(q_d||q_e) <= K2/L,   K2 = 57^2 * 2 v5^2 = 4135405568/225.

With `D` uniform on the `M` spacings and `Y^n` the reads, Fano gives

    (7/8) ln M - h(1/8) <= n K2 / L,
    hence n >= L (b ln L - e),  b = 7/(8 K2),
    e = ((7/8) ln 4 + h(1/8))/K2.

Exact missing Lean lemmas, in dependency order:

1. **Tensorization of divergence.**
   `theorem divergence_tupleLikelihood {W} [Fintype W] (p q : W -> Real)
   (hp : IsPmf p) (hq : IsPmf q) (hpos : forall w, 0 < q w) (n : Nat) :
   divergence (tupleLikelihood p n) (tupleLikelihood q n) = n * divergence p q`.
   (Needed to pass from one-read KL to `n`-read KL.)
2. **KL to a mixture.**
   `theorem divergence_le_average {i W} [Fintype i] [Fintype W]
   (pi : i -> Real) (hpi0 : forall j, 0 <= pi j) (hpi1 : sum j, pi j = 1)
   (q : i -> W -> Real) (hq : forall j, IsPmf (q j))
   (d : i) :
   divergence (q d) (fun w => sum j, pi j * q j w) <=
     sum j, pi j * divergence (q d) (q j)`.
   (Convexity of `x log x` or Jensen for `log`; Mathlib has the convexity of
   `Real.xlogx`.)
3. **Mutual-information bound.**
   `theorem mutualInformation_le_average_pairwise_kl` with
   `MI := sum d, (1/M) * divergence ((q d)^n) (fun t => sum e, (1/M) * (q e)^n t)`:
   `MI <= (n/M^2) * sum d, sum e, divergence (q d) (q e)`.
   (Apply 1 and 2, then symmetry of the double sum.)
4. **Fano for a uniform finite hypothesis.**
   `theorem fano_uniform {M n W} [Fintype W] (hM : 0 < M)
   (q : Fin M -> W -> Real) (hq : forall j, IsPmf (q j))
   (hat : (Fin n -> W) -> Fin M) :
   Real.log M <=
     (sum d, (1/M) * divergence ((q d)^n) (fun t => sum e, (1/M) * (q e)^n t))
     + binaryEntropy (Pe) + Pe * Real.log (M - 1)`,
   where `Pe = P_{D uniform, Y ~ q_D^n}[hat Y != D]`.
   (Data-processing `I(D;Y) >= H(D) - H(D|Y)`, `H(D) = log M`, and Fano's
   conditional-entropy inequality.)
5. **Two-defect KL bound.**
   `theorem two_defect_kl (L d e : Nat) (hL : 5 <= L)
   (hd : 1 <= d) (hd' : d <= (L-1)/2) (he : 1 <= e) (he' : e <= (L-1)/2)
   (hne : d != e) :
   divergence (noisy5Law (twoDefect d) L) (noisy5Law (twoDefect e) L) <=
     (K2 : Real) / L`,
   with the density and pair-set orthogonality of the source note §3.3.
6. **Packaging.**
   Combine 4 and 5 with `M >= L/4`, `h` increasing on `[0,1/2]`,
   `delta <= 1/8`, and the arithmetic `8^8 < 14^7`.

A natural split is a generic `AssemblyP1/StatisticalFano.lean` for 1–4 and a
`Noisy5TwoDefectLower.lean` for 5–6. Items 1–4 are law-independent and would
also serve other lower bounds; item 5 is the 5%-specific computation.

## 5. Status

| Claim | Status |
|---|---|
| `q_G/P0 = 1+Z_G/L` at full length | **kernel-checked** (`noisy5Law_runGenomeSym_succ`) |
| `E_{P0}[(Z_C-Z_G)^2] = L w5` | **kernel-checked** (`ZD5_second_moment`) |
| `KL(q_C||q_G) <= 57 w5/L` | **kernel-checked** (`noisy5_full_length_kl`) |
| `t` term for every `Feasible5`/`Feasible5U` at `B=L` | **kernel-checked** (`feasible5_full_length_two_point`, `feasible5U_full_length_two_point`) |
| `ln L` term (Fano over two-defect spacings) | **planned**, exact missing lemmas in §4 |
| Combined `10^-8 L(t+ln L)` lower bound | **open** |
| 5% upper bound / algorithm / runtime | **open** (milestone 2) |

## Ledger

- **Question.** At exactly 5% noise and `B = L`, does every `Feasible5`
  estimator require `Omega(L(t + ln L))` samples?
- **Result.** The `t` term is kernel-checked:
  `(ln2/(3*57*w5)) L t <= n` with `w5 = 1568/15`; the `ln L` term is planned.
- **Epistemic class.** The `t` term is a Lean theorem with no new axioms.
  The `ln L` plan is a proof sketch and a list of missing lemmas, not a proof.
- **Assumptions.** Scope lock above; `2 <= L`, `0 < delta <= 1/8`;
  comparator may know `B = L` (it is unrestricted in the minimax sense).
- **Evidence.** `AssemblyP1/Noisy5FullLengthLower.lean`; eight axiom reports
  with only `propext`, `Classical.choice`, `Quot.sound`; finite verifier
  `5463` checks.
- **Failed approaches.** Reusing the adjacent one-`C` pair at `B = L` cannot
  work: all one-`C` words are rotations of one another. The naive
  maximum-likelihood union bound is vacuous at cyclic distance one (source
  note §5), and no uniform per-pair divergence bound was attempted here.
- **Recommended next packet.** Formalize §4 items 1–4 in a generic
  `StatisticalFano` module (reusing `AssemblyMinimax.iid_binary_risk` where
  possible), then item 5, then package.
- **Branch / commit.** `research/506-s49-leanbl-20261211`; see the final
  commit of this packet.
