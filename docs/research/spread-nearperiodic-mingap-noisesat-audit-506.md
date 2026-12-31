# Audit: spread-nearperiodic mingap noise-saturation note (#506 M2)

Status: audit note (independent). 2026-12-31. Audits commit
`af786a9895cda0f9d243aecd685c6ad4e50b3949` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/spread_nearperiodic_followup5_506`
(branch `research/506-s51-spread-nearperiodic-followup5-20261231`), which adds:

- `docs/research/spread-nearperiodic-mingap-noisesat-506.md`
- `docs/research/verify_506_spread_nearperiodic_mingap_noisesat.py`

Scope lock (unchanged): exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case
word-RAM `O(nL)`. No other noise rates. No milestone 2 closure.

Labels: **[proved]** (checked), **[numerical]** (independently re-enumerated),
**[judgement]** (audit interpretation), **[open]**.

## What was checked

- Ran original verifier:
  `python3 -I docs/research/verify_506_spread_nearperiodic_mingap_noisesat.py`
  in the audited worktree: PASS (`A_small_L<=9 + structured, B_exact_enum_L<=11,
  C_scale<=2000, D_unique_lag_L in {7,9,11,13}}, E_witness, F`).
- Ran original mutate:
  `python3 -I ... --mutate` exits 1 with `FAIL: [B] mutated bound` (confirmed).
- Independent re-enumeration (Python, exact `Fraction`) of the M4 witness
  probabilities for `(L,d0) in {(11,3),(11,5),(15,3),(15,5)}`: matches note
  values to stated precision (`g_obs=1`/`g_obs=d0` masses; totals 1).
- Independent arithmetic for Corollary M3 constants:
  `M(400,50)=150`, `(399/400)^150=0.68697`; `M(1600,200)=600`, `0.22271`;
  `M(3200,400)=1200`, `0.04960`. Matches note.
- Independent structural audit of the M2 combinatorial bound (see below).
- Scope/cost review against #506 M2 and the 2026-12-08 plan.
- Added this audit note and
  `docs/research/verify_506_spread_nearperiodic_mingap_noisesat_audit.py`
  (independent checks; `--mutate` exits 1).

## Claim-by-claim audit

### M1 (O(L) one-pass mingap) — [proved, defensible]

The cyclic minimum gap over all marked pairs equals the minimum over consecutive
marked pairs in cyclic order: any non-consecutive pair spans a cyclic interval
containing a consecutive marked pair, so it cannot be smaller. The one-pass scan
keeps first/previous/current and the wrap gap `L+first-prev`; O(L) time, O(1)
auxiliary state beyond the read, uses only `Y,a`, no all-lag table. Verifier [A]
exhaustively compares to the all-pairs reference for all binary vectors of
lengths 2--9 and structured larger cases. **Accept.**

### M2 (disjoint bg-bg pair bound) — [proved, defensible]

- `m_edges >= L-2f`: each defect index removes at most the two incident adjacent
  edges from the bg-bg class; edges are adjacent on the L-cycle. Correct.
- Matching lower bound: available bg-bg edges form a disjoint union of paths (or
  the whole cycle when `f=0`). A path of `k` edges has a matching of size
  `ceil(k/2)`; a cycle of `k` edges has `floor(k/2)`. Therefore total matching
  `M >= sum ceil(k_i/2) >= floor(sum k_i/2) = floor(m_edges/2)`. The note's
  weaker `>= floor(m_edges/2)` is correct. (The verifier computes the actual
  component-wise maximum matching, which is >= this bound.)
- Independence: for disjoint edges the index sets are disjoint; marks are
  conditionally independent given `S,R` (iid symmetric substitution per read
  position given the source word and start). Hence the edge-mark events are
  independent. Correct.
- `P(E_i)=p_bg^2=(1/20)^2=1/400` for a bg-bg edge. Correct.
- Inclusion: `g_obs>=2` means no adjacent marked pair occurs, hence no selected
  disjoint bg-bg adjacent pair occurs. Correct (contrapositive of "some selected
  pair marked => some adjacent pair marked => g_obs==1").
- Bound direction: `P(g_obs>=2) <= (1-p_bg^2)^M <= (1-p_bg^2)^{floor((L-2f)/2)}`
  is directionally correct because `M >= floor((L-2f)/2)` and `0 < 1-p_bg^2 < 1`
  (larger exponent gives a smaller value, hence a weaker/equal upper bound).
  Correct.
- Verifier [B] exhaustively enumerates all defect sets for `L<=11` and checks the
  edge count, matching bound, probability normalization, and the exact
  probability inequality. **Accept.**

### M3 (spread-regime noise saturation) — [proved, defensible]

For `f <= L/8`, `L-2f >= 3L/4`, so `M >= floor((L-2f)/2) >= floor(3L/8)`.
Using `(1-x)^k <= exp(-k x)`: `(1-1/400)^{floor(3L/8)} <= exp(-3L/3200)`.
Arithmetic spot checks match. The note's concrete values at
`L=400,1600,3200` (`f=L/8`) are correct. **Accept.**

The parenthetical remark that `P(m(Y)<=1)` is exponentially small by a Chernoff
lower tail for `Z=m(Y)` since `E[Z]>=L/20` is plausible and clearly marked as
not re-proved here; the main M3 bound is on `P(g_obs>=2)` and does not depend on
that parenthetical.

### M4 (two-defect unique-lag family) — [numerical/judgement, defensible]

The two-defect unique-lag family is inherited from the cited audit note
(`P={0,d0}`, odd `L>=5`, `d0 in D_u(L)`). The exact witness probabilities were
independently re-enumerated and match. The interpretation is appropriately
hedged: small-L mode can equal the true `d0` numerically, but this is not a
finite-sample certificate, does not extend to arbitrary spread near-periodic
words, and is overwhelmed by noise at large `L` by M3. **Accept as
[numerical]+[judgement], not as a certificate.**

## Scope / cost / hygiene

- Scope: exactly `epsilon=1/20`, exact `h=L`, spread near-periodic/near-constant
  defect words, observed mingap statistic. No other noise rates, no non-uniform
  `h!=L` claim, no M2 closure. Consistent with #506.
- Cost: original verifier is stdlib-only, exact `Fraction` for probability
  checks, deterministic, runs under a second (exhaustive L<=11 for [B] is
  2^L * small binomial work; C is a cheap integer loop to 2000). No large
  artifacts.
- The note does not edit merged notes, does not change leaf labels, and does not
  claim milestone 2 closure.
- The note is honestly labeled "Status: research note; not audited;
  not Lean-checked" at the time of the audited commit.

## Minor non-blocking issues

1. **Notation:** Lemma M2 uses `Mset` in the product but defines only `M`
   (`Let M be the maximum number...`). Should be a named matching set, e.g.
   `\mathcal M`, with `M = |\mathcal M|`.
2. **M3 parenthetical:** the Chernoff claim for `P(m(Y)<=1)` is not re-proved
   and not checked by the verifier; the bound that is proved/checked is
   `P(g_obs>=2)`. This is already disclosed in the note.
3. **"Maximum matching" wording:** the proof only needs existence of a matching
   of size `>= floor(m_edges/2)`; "maximum" is harmlessly stronger but slightly
   over-specific.

None affect the validity of the obstruction claim.

## Verdict

**PASS (defensible).** The audited commit is a scoped, honest obstruction note:
mingap is O(L) but noise-saturated at `epsilon=1/20` in the spread regime, so it
is not a uniform placement-free proposer/certificate for the exact `h=L` spread
near-periodic family. The core M1--M3 claims are mathematically correct and
independently rechecked; M4 numerical values match; mutate exits 1. No M2
closure, no scope extension, no leaf-label change.
