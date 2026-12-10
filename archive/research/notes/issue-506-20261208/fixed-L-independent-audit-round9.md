# Research final audit: exact fixed-L Gaussian minimax theorem and estimators

- **Date:** 2026-12-08 UTC (checked with `date -u`).
- **Commit audited:** `4793456` (`47934561cb37a17b101c714029a4599683300cfb`),
  "Record successful targeted Lean build".
- **Branch / checkout:** `research/506-independent-final-audit-round9`,
  `/workspace/assemblyp1-unknown-length-20261207/round9/final-audit`.
- **Auditor:** SubQ Savant 1.4 Free (OpenCode agent).
- **Owner scope:** fixed read length `L` only. No variable or growing `L`
  claim is audited or pursued here.

## 0. Evidence classes used below

- **[P] Analytical proof:** a written mathematical argument in the repository.
- **[K] Kernel-checked:** a Lean theorem in this checkout, with the module named.
- **[C] Computational evidence:** an exact or numerical script run in this
  audit. A finite census is evidence, not proof of a universal statement.

No statement in the exact Gaussian minimax theorem, the local-compactness
argument or the two new fixed-L estimator analyses is [K] in this checkout.
The bounded censuses are [C]. The structural and statistical core is [P].

## 1. Verdict

I found **no fatal counterexample and no blocking mathematical error** in the
exact fixed-L Gaussian minimax theorem or in the unified and pointwise
estimator analyses. The overall chain is coherent:

1. the finite ray-information optimization is positive and finite;
2. bounded-radius competitors converge, after compactness, to one integer
   ray with a limiting information at least `I_{L,epsilon}` (or `L` in the
   clean case);
3. the local likelihood experiment is a one-dimensional Gaussian shift with
   information `tJ`;
4. the matching uniform-prior lower bound gives the same two-sided normal
   tail;
5. both estimators reduce to "any competitor beats the truth" on the full
   sample, so the same upper bound applies without conditioning.

I did find **two repairable proof omissions**, **one constant typo**, and
**two expository gaps** around re-centering. They should be fixed before the
notes are described as complete proofs, but none changes the final constant.
The compressed-cactus and heavy-cycle/lap results are [P] with strong [C]
support; the compressed-cactus BEST step has an acknowledged [K] adapter gap.

## 2. Findings

| ID | Severity | Location | Finding | Status |
|---|---|---|---|---|
| F1 | Major, repairable | `docs/research/fixed-L-exact-minimax-506.md` §4, lines 229-246 | The case `c_e = 0 < d_e` in the oriented near pair is not handled. Without it `k = d-c` is not yet known to be supported on heavy edges of `c`, so the lap-edit lemma does not apply. | Fix: if `c_e=0`, then `|c_e/g-d_e/h| = d_e/h >= 1/h`, while the pair bound is `<= C H = o(1/B)`. Contradiction. |
| F2 | Major, repairable | `docs/research/fixed-L-unified-estimator-506.md` lines 101-110 and §4; `docs/research/fixed-L-pointwise-reliability-506.md` lines 211, 243-262, 264-278 | The clean full-length rotation shortcut can fire and return a wrong rotation on the complement of the good/exact-support event, but that error is not charged in the displayed error budgets. | Fix: for `G>L` the largest rotation-class mass is `<=1-1/G`; a union bound over `<=4^L` classes gives shortcut error `<=4^L(1-1/G)^n <= 4^L e^{-n/G}`. This is `<= delta/4` in the stated regimes (after enlarging the constant) and exponential pointwise. The older `unknown-length-minimax-506.md` §3 already contains this charge. |
| F3 | Minor | `docs/research/fixed-L-unified-estimator-506.md` line 165 | `D(hat q||q') <= D0 + 2/n^2` is written. Two approximate scores, each with error `<= 1/n`, give slack `2/n`, not `2/n^2`. | Correct to `D0 + 2/n`. The conclusion `D0 >= c'/B^a` is unchanged because `1/n = o(1/B^a)` in the regime. |
| F4 | Minor, expository | `docs/research/fixed-L-exact-minimax-506.md` §5 lines 372-397 versus §6 lines 445-449 | The Gaussian expansion is derived at the base ray point (`j0=0`). The Bayes prior uses truths `c_m+j0 k0` for `j0 != 0`, and the note asserts the same expansion "under each true lattice index j" without showing the re-centering. | It follows because `q_{j,m}=u+O(1/B)`, the score ratio tends to the offset `j`, and `I` is ray-invariant. A short lemma should be added. |
| F5 | Minor, expository | `docs/research/fixed-L-exact-minimax-506.md` line 296 | `q_{1,m}-q_m = w_0K/[g_m(g_m+Delta_0)]` is exact only at the base point. At truth `c_m+j0 k0` the denominator is `(g_m+j0 Delta_0)(g_m+(j0+1)Delta_0)`. | The difference is a bounded factor tending to one, so (6) and the Gaussian limit are unchanged. Reword as a limit or state it for the shifted base. |
| F6 | Formalization gap | `docs/research/branch-compressed-singleton-506.md` lines 97-110 and audit response lines 240-261 | The BEST identity is applied to the compressed multigraph `H`, while the existing Lean identity is specialized to de Bruijn spectra. The note itself says a general arc-copy BEST adapter is needed for formalization. | [P] uses the standard multigraph BEST theorem; [K] does not yet cover it. The 114,595-fibre census is [C]. |
| F7 | Minor | `algorithms/length_blind_fixed_L.py` lines 481-502 versus `docs/research/fixed-L-unified-estimator-506.md` lines 47-67 | In the confidence-free/pointwise branch the implementation takes `E` to be all `4^L` coordinates and the cap `H_n = L + floor(n^{2/5})`. The unified note's clean paragraph describes `E={w: phat_w>0}` and `[L,L+ceil(sqrt n)]` intersected with the `m` interval. | The implementation is covered by the pointwise note's `H_n` analysis, but it is not literally the unified note's clean algorithm. Document the mapping or align them. |

## 3. Component audit

### 3.1 Statement and information constant

`fixed-L-exact-minimax-506.md` §1-2. [P]

The statement is internally consistent: `0<epsilon<=1`, `epsilon != 3/4`,
fixed `L>=2`, and the benchmark `C(B,L)` is the same primitive singleton class
as in `unknown-length-minimax-506.md`. The clean case is kept separate at
scale `B^3`.

The definition

```
I(c,k) = sum_{y:u_y>0} (wK)_y^2 / u_y,
w = g k - Delta c,  u = (k/Delta)K
```

is ray-invariant for a fixed ray: replacing `c` by `c+j k` changes
`g k - Delta c` by `(g+jDelta)k - Delta(c+jk) = w`, and leaves
`u` unchanged. Positivity and finiteness follow from:

- a count-one edge outside the increment, where `w_e = -Delta`;
- `u_y <= 1`;
- invertibility of `K`, giving `I >= ||wK||_inf^2 >= a_{L,epsilon} ||w||_inf^2 >= a_{L,epsilon} Delta^2`.

The finite-representative reduction is also sound. The searched variables
`w` and `k` are bounded by `R`; subtracting complete laps preserves `w`,
validity, support and eligibility; the representative length is bounded by
`max(L+R,3R)`. Dividing `k` by its gcd leaves `u` fixed and decreases `I` by
the square of the divisor.

At `epsilon=1` the reference ray is the doubled ternary Hamilton cycle plus
one `A^L` loop, with `k` one Hamilton lap. I checked the two nontrivial points:

- the base is primitive singleton: cut at the unique light loop, then the
  Hamilton successor is forced;
- `u=(k/P)K` has full support. For any output `y`, choose a ternary suffix
  avoiding the internal letters of `y`; at least two first letters avoid
  `y_1`; their Hamilton successors are distinct, so one avoids `y_L`.

Thus eligibility holds at the endpoint. No flaw found.

### 3.2 Local ball count and likelihood tails

`fixed-L-exact-minimax-506.md` §3. [P]

I checked the two support-coincidence arguments (`a=4`: `x<cB`; `a=3`:
`x<c sqrt B`), the min-Lipschitz comparison on a common support, the
uniqueness of the integer count vector for each `h`, and the two regime splits
(`x` small versus total cardinality). The Hellinger-to-sup-norm step uses
invertibility of the fixed tensor channel; the inequality
`H^2 >= (1/8) sum (q-q')^2` is weaker than the standard bound and is valid.
The shell union bound is

```
sum_{j>=A} C(2+j)^{2D} exp(-t j^2/2)
```

up to constants, which tends to zero. No extra `log B` is lost. No flaw found.

### 3.3 Local compactness

`fixed-L-exact-minimax-506.md` §4. [P] with F1.

The length-ratio limit `h_m/g_m -> 1`, the subsequence `g_m/B_m -> gamma in (0,1]`,
the normalization `c_m/g_m -> k0/Delta0`, the lattice discreteness and the
eventual validity of all fixed `j` are all correct conditional on F1. The
`a=3` lower bound on `g_m/B_m` is implicit: from
`|1/sqrt g - 1/sqrt h| <= sqrt(2) H <= C A/B^{3/2}` and `h<=2B`, one gets
`g >= c B`. The `a=4` case is explicit.

The noisy eligibility proof is sound after one notes that `w_m` is a bounded
integer vector, hence constant on a subsequence. If `u_y=0` and
`(w0 K)_y>0`, then that output has probability `b/g` and `b/h` at the two
lengths, giving `B^4 H^2 -> infinity`, contradicting bounded radius. Hence
`(w0 K)_y=0`.

The clean information lower bound (7), `Delta0^2 M >= L`, is the most delicate
part. I checked the cases:

- multiple changed cycles: `M = sum_i s_i >= m L - 2 sum_i p_i >= 2L-2Delta0`;
- one changed cycle of period `p<=L`: overlapping periodic extensions agree
  on `p-1` letters, hence coincide, so `M >= L-p+1`;
- `Delta0^2>=L`: `M>=1` suffices;
- `Delta0<sqrt L`: `Delta0=1` gives `M>=L`; `Delta0>=2` gives either
  `M>=L/2` (one cycle) or `M>=L` (several cycles), so `Delta0^2 M>=L`.

No counterexample found. The only written gap is F1.

### 3.4 Gaussian lattice experiment and upper risk

`fixed-L-exact-minimax-506.md` §5. [P] with F4/F5.

The triangular-array CLT, the convergence of the sum of squares, the Taylor
remainder, the joint expansion for finitely many `j`, and the maximization

```
max_{j' in Z} (j' Z - (1/2) t J j'^2) >= 0
  iff |Z| >= tJ/2
```

are correct. The uniform passage from a finite local set to all competitors
uses the tail bound of §3 and the compactness of §4. The upper bound is

```
limsup error <= 2 Phi(-sqrt(tJ)/2) <= 2 Phi(-sqrt(t I_{L,epsilon})/2)
```

because `J >= I_{L,epsilon}` and `Phi` is increasing. F4/F5 concern the
re-centering of the expansion at non-base lattice truths; they do not change
the limit.

### 3.5 Matching lower bound and sample-size conversion

`fixed-L-exact-minimax-506.md` §6. [P] with F4.

The uniform prior on `[-J0,J0]`, the Bayes risk

```
[ (2J0-1) * 2 Phi(...) + 2 * Phi(...) ] / (2J0+1)
  = 4J0/(2J0+1) Phi(...)
```

and the passage `J0 -> infinity` after `B -> infinity` are correct. The
sample-size conversion is the standard sandwich: for `t<t_delta` the risk is
eventually above `delta`, for `t>t_delta` below, using monotonicity in `n`.
The high-confidence coefficient `8 log(1/delta)/J_min` is correctly labeled as
a second-order statement, not a joint uniform limit.

### 3.6 Length-blind deterministic attainment

`fixed-L-exact-minimax-506.md` §7. [P]

The block sizes (`n1` of order `n^{3/4}`, `e_n` of order `n^{-17/48}`), the
inverse-channel concentration (`n1 e_n^2 = n^{1/24}`), support recovery,
candidate interval, rounding at `h=G`, second-block scoring precision
`<=1/n`, and the input-linear runtime bookkeeping are consistent. On the good
event a wrong selected candidate beats the truth by at most `2/n` on the
independent block, so §5 applies. No flaw found.

### 3.7 Unified full-sample estimator

`docs/research/fixed-L-unified-estimator-506.md`. [P] with F2/F3/F7.

The confidence threshold `u` is chosen so that

- the inverse-channel Hoeffding event fails with probability
  `<= min(delta/4,(n+2)^{-2})`;
- under `n >= C B^a log(1/delta)`, `u <= 1/(10B)`;
- hence `E` is exactly the true clean support and `m` is within 10% of `1/G`;
- every proposed `h` is `<2G`, and `h=G` rounds exactly.

The empirical-divergence bound (A) is correct. Its proof is worth recording:
for each coordinate, the Bernoulli KL `d_i` satisfies `sum_i d_i >= D0` by the
log-sum inequality on the complementary mass; ordinary binomial Chernoff
gives `Pr[d_i>=v] <= 2e^{-nv}`; a union bound with `d_i >= x/D` gives
`Pr[D0>=x] <= 2D e^{-nx/D}`. Hence no type-counting factor is needed.

If a wrong candidate wins, `D(hat q||q') <= D0+2/n` (F3), and Hellinger
triangle plus `D>=2H^2` gives `H^2(q,q') <= 2D0+O(1/n)`. Distinct-spectrum
separation is `c/B^a` (`a=4` noisy, `a=3` clean), so `D0 >= c'/B^a` and (A)
gives the claimed power. The shortcut error F2 must be added to the budget.

### 3.8 Pointwise-reliability estimator

`docs/research/fixed-L-pointwise-reliability-506.md`. [P] with F2.

The characterization

```
accumulation  <=>  nonbranching + allowed detour
```

is correct:

- accumulation forces every edge of `E_S` to be heavy in `T_j`, hence
  nonbranching; an extra edge gives a detour in `A(q_S)`;
- a detour `P:v->w` plus the cycle path `w->v` gives
  `c_m = m c_S + c_{PR}`, which is balanced, strongly connected, primitive
  (the one outside edge occurs once), and has unique spelling by the
  functional-graph argument after cutting at that edge;
- `p_{T_m}->p_S` and `q_{T_m}->q_S`, with observed support contained in
  `supp q_S`.

The KL domination argument for zero exponential rate is correct:
`q_T <= r q_S` gives `P_T(E) <= r^n P_S(E)`; applying it to the output event
and using consistency at `T` gives `limsup -n^{-1} log P_S(error) <= log r`,
then `r -> 1`. The confidence-free estimator's consistency, pointwise
exponential reliability at nonaccumulation truths, exact fixed-confidence
minimax risk and clean finite-sample guarantee are all sound after F2 is
charged. At `epsilon=1` the support-mask formulation of `A(q_S)` correctly
avoids assuming full support of `q_S`.

The bounded detour census reproduced below supports the classification at
[ C ]; it is not a proof.

### 3.9 Structural inputs: compressed cactus and heavy-cycle lap lemma

`docs/research/branch-compressed-singleton-506.md` and
`docs/research/heavy-cycle-runs-506.md`. [P] with F6.

The compressed-cactus criterion is coherent. For a nonbranching support,
balance plus outdegree one gives equal multiplicities, and primitivity forces
one. In the branching case, the BEST identity at a branching vertex has
factorial factor

```
(d_v-1)! / (a! 1!) = a!/a! = 1,
```

and at a nonbranching vertex the factor `1/d_v` is canceled by the unique
outgoing arc weight `d_v` in the tree sum. Thus singleton spelling is
`tau_r=1` at every root. The unique tree gives a unique simple path between
each pair, hence a unique simple cycle through each arc, arc-disjoint cycles
and a tree-shaped vertex/cycle incidence graph. The converse reconstruction of
the unique in-tree is standard. This is a genuine [P] argument. The general
multigraph BEST adapter is F6.

The heavy-cycle lemma is also coherent: the weighted BEST argument with a
branching root on a heavy cycle excludes a second branching vertex on that
cycle; the entrance/exit multiplicities are one; the run is contiguous and
`p_i`-periodic; Fine-Wilf gives

```
s_i >= L - p_i - p_{i+1} + gcd(p_i,p_{i+1}),
G >= m L + sum_i gcd >= m(L+1)  (m>=2).
```

The lap insertion/deletion bijection is valid because the unique entrance and
exit edges remain count one, so every Euler spelling has one run and replacing
that run is a bijection on rotation classes. Primitivity is preserved by the
unchanged count-one edge. The census checks the resulting inequalities and
spellings.

### 3.10 Adjacent fixed-L notes (limited audit)

- `fixed-L-maximal-noise-506.md`: the `epsilon=1` full-support background
  construction is the same ternary Hamilton argument; the `chi^2 <= P-1`
  bound follows from `q1/q0 <= P` and `E_{q1}[q1/q0] = 1+chi^2`. The
  lower-bound chain is sound [P].
- `fixed-L-information-examples-506.md`: the exact L=2 optima were reproduced
  [C]; the singular `lambda^-4` calculation is a separate analytical note and
  was not fully re-audited here.
- `fixed-L-confidence-free-impossibility-506.md`: the directed-KL obstruction
  and the all-confidence contradiction are sound [P]. The clean contrast is
  consistent with the estimator.
- `singular-ray-exponent-506.md`: adjacent strengthening; its L=2 values are
  consistent with the runs above, but I did not make it part of this verdict.

## 4. Tests run in this audit

All commands were run from the audited checkout on 2026-12-08 UTC.

| Command | Result | Class |
|---|---|---|
| `date -u` | Tue Dec 8 06:13:01 UTC 2026 | environment |
| `git status --short --branch` | branch `research/506-independent-final-audit-round9`, clean except generated `__pycache__` | environment |
| `python3 docs/research/verify_506_compressed_cactus.py` | `FINAL {'all_fibres':114595,'rejected':8271,'primitive_singletons':106324,'lap_edits':30864,'heavy_runs':7716,'independent_BEST_edits':994,'multiple_heavy_cycles':573}` | [C] |
| `python3 docs/research/verify_unknown_length_structure.py` | `FINAL Counter({'primitive_singletons':106324,'separations':23725,'heavy_cycles':7716,'heavy_cycle_spectra':7141})` | [C] |
| `python3 docs/research/verify_506_fixed_L_exact_minimax.py` | ray information and Hellinger limits L=2..5 PASS; exclusion eligible ray `17/2` PASS | [C] |
| `python3 docs/research/verify_506_fixed_L_exact_minimax.py --census` | binary G<=14: 5,006 rays; DNA G<=7: 2,436 rays; max marginal degree `L-1` examples recorded | [C] |
| `python3 docs/research/verify_506_fixed_L_exact_minimax.py --l2 1/4 1/2 3/5` | 47 configurations; `I=320/27` (10,757 reps), `I=16/9` (360,418 reps), `I=36/125` (989,273 reps) | [C] |
| `python3 docs/research/verify_506_fixed_L_estimator.py` | `PASS: channel normalization, exact inverse, 50 singleton population-histogram cases in both modes, clean one-read boundary` | [C] |
| `python3 docs/research/verify_506_branch_packing.py` | `FINAL {'singletons':26176,'branching':7387,'cycles':16705,'max_scaled_ratio_permille':2250}` | [C] |
| `python3 docs/research/verify_506_fixed_L_detours.py` | `TOTAL {'clean_isolated':7025,'interior_accum':7025,'constructed':28827,'exclusion_isolated':4441,'nonbranching':7025,'exclusion_accum':2584,'independent_BEST':296} ... PASS` | [C] |
| independent exact-rational check (inline): L=2, epsilon=1/4, one-defect ray, `g^4 chi^2(q_{j+1},q_j)` at `g` about 1001 for shifts `j=0,1,5,20` | `11.7451, 11.7452, 11.7456, 11.7471` versus `I=320/27=11.8519` (ratio about 0.991); finite-`g` convergence | [C] |

I did **not** rerun a Lean build: this checkout has no `.lake` build tree, and
the recorded commit says a targeted build passed. `lean --version` is
4.34.0, matching `lean-toolchain`. The kernel-checked statements cited below
are therefore inherited from the repository's formal modules, not
independently rebuilt in this audit.

## 5. Evidence ledger

### Kernel-checked in this checkout [K]

- `AssemblyP1/ConfidenceFreeObstruction.lean`: generic iid weighted
  domination and the no-geometric-error statement at accumulation truths.
- `AssemblyP1/SingleExceptionalEdge.lean`: rotation uniqueness and free
  rotations under one-exception hypotheses. This is a graph-level ingredient,
  not the full genome detour construction.
- Existing BEST/count-one/weighted-fibre identities
  (`SpectrumBEST`, `GenomeSpectrumFibre`, `PrimitiveFibreCount`,
  `SpectrumFibreBurnside`) are the formal inputs quoted by the structural
  notes. The general compressed-multigraph adapter (F6) and the Gaussian
  minimax theorem are not formalized.

### Analytical proof in the repository [P]

- exact fixed-L Gaussian minimax limit, finite ray optimization, local
  compactness, Gaussian lattice upper bound and Bayes lower bound;
- clean information bound `M Delta0^2 >= L`;
- eligibility at `epsilon=1` and the reference ray;
- unified confidence-aware estimator finite-sample and asymptotic analysis;
- pointwise accumulation/detour classification and confidence-free estimator;
- compressed-cactus criterion and heavy-cycle run/lap-edit lemma;
- confidence-free impossibility and maximal-noise endpoint.

### Computational evidence [C]

The nine script runs and one inline rational check in §4. In particular:

- 114,595 fibres and 106,324 primitive singletons in the compressed-cactus
  census;
- 30,864 lap edits and 7,716 heavy runs in the same census;
- 26,176 primitive singletons and 16,705 heavy cycles in the packing census;
- 7,025 nonbranching spectra, 28,827 constructed detours, 4,441 exclusion
  isolated and 2,584 exclusion accumulating truths;
- exact L=2 ray minima at three noise rates.

## 6. Residual risks and recommended next steps

1. Apply F1 (zero-count case) and F2 (shortcut error) to the written proofs.
2. Correct F3 and add the re-centering lemma F4/F5.
3. If formal verification is the goal, formalize the general BEST adapter
   (F6), the heavy-cycle/lap lemma, and then the Gaussian lattice theorem.
   The generic obstruction and one-exception rotation facts already exist.
4. The exact numerical value `I_{L,epsilon}` is only computed at L=2 for
   three rates. There is no closed form, and the finite search may be
   impractical for large L. This is consistent with the note's fixed-L scope.
5. No uniform-in-L, variable-L or growing-L conclusion should be inferred
   from this audit.

## Maintainer reconciliation (round 10)

F1 is made explicit, although section 4 had already established support
coincidence. F2 is clarified: the shortcut is correct on the good support
event, so its complement was already charged; the independent exponential
bound is now also written explicitly. F3 is not a numerical error: 2/n is
the total log-likelihood slack and division by n gives the per-read KL
slack 2/n^2. The normalization is now explicit. F4/F5 are addressed by
re-centering the one-step ray formula and the local information at every
prior point. F7 is addressed by documenting the clean implementation's
alternative cap/support algorithm. F6 remains a formalization obligation;
the newer BEST-derived degree and count-one results are kernel-checked
but do not alone prove the entire compressed-cactus/lap theorem.
