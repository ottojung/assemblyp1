# Re-audit: h=L spread all-lag finite certificate boundary note (#506 M2)

Status: independent re-audit note. 2026-12-28.

Target (already pushed, not modified by this audit except by this re-audit note
on the audit branch):
`origin/research/506-spread-alllag-hL-cert-20261228-repair` @
`85bcbe674cd8fd39d9e9cf4567e4a7b9306bbb0f` ("Repair h=L all-lag certificate
note R-SAHL-1..R-SAHL-5 (#506)").

Prior audit:
`origin/research/506-spread-alllag-hL-cert-20261228-audit` @
`1072d235becbc15ade9c902aa3c4a3b2a5a34dd0` (PASS with minor repairs
R-SAHL-1..R-SAHL-5), file `docs/research/spread-alllag-hL-506-audit.md`.

Audited files (on repair branch):
- `docs/research/spread-alllag-hL-506.md`
- `docs/research/verify_506_spread_alllag_hL.py` (unchanged by repair commit;
  only the note was repaired)

Scope lock (checked, unchanged): exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates. No milestone closure claim.

## Verdict

**PASS.**

R-SAHL-1..R-SAHL-5 are applied correctly. The repaired certificate/boundary
math remains correct, the note stays within the #506 scope lock, and no
milestone-closure claim is introduced. The verifier passes and is non-vacuous
(mutation exits 1). `python3 scripts/check-research-docs.py` passes. No
remaining R-* repairs.

## R-SAHL-1..R-SAHL-5 check

- **R-SAHL-1 (applied, correct).** `delta in (0,1/8]` remains listed as a
  certificate input but is now explicitly annotated as "intended for the open
  finite-sample attainment theorem; this pass/fail inequality itself does not
  use `delta`". This matches the actual inequality (`PASS iff err(P) < gamma/2
  AND sep(P,C_adm) >= gamma`) and resolves the dangling-input ambiguity without
  inventing a delta-dependent claim.
- **R-SAHL-2 (applied, correct).** `D_all(L)` is now named "all nonzero
  directed lags modulo `L`" and the note states `c_P(d)=c_P(L-d)`, identifying
  the undirected candidate set of size `(L-1)/2` used in the correlation-note
  SNR boundary as the corresponding quotient. This removes the directed/
  undirected naming drift. The certificate computation over directed lags is
  finite and equivalent (redundant by the symmetry, but not incorrect).
- **R-SAHL-3 (applied, correct).** Obstruction 5 now defines `m_u` locally as
  the number of candidate undirected nonzero lags to be certified (`(L-1)/2`
  for the full all-lag profile after the `c_P(d)=c_P(L-d)` identification;
  restricted families may use their own count), defines `u` as the log-size
  parameter with `|C_adm(L)| <= e^u` giving the `#506` read-budget form
  `n <= C L (u + ln L)`, and defines `T(L,delta)=2 ln(m_u/delta)` with citation
  to correlation-note Proposition 3. The inherited formula
  `k_avg >= m_u*s0^2*T(L,delta)/(C(u+ln L)) ~ (s0^2/C)L` is unchanged in
  meaning and now locally parameterized.
- **R-SAHL-4 (applied, correct).** Corollary 2a now states that the lag profile
  is rotation-invariant (`c_{rot^k P}=c_P`), that identification is of the
  rotation/profile class, and that the representative `{0,d0}` is used
  (consistent with h=L note Corollary C2). The conclusion is accordingly
  phrased as "exact identification of this profile class (equivalently of `d0`
  in this representative family)". This is mathematically correct:
  `c_{rot^k P}(d)=c_P(d)` by the bijection `x |-> x-k`.
- **R-SAHL-5 (applied, correct).** Lemma 4 now includes "(with chi values
  handled in integer or rational scaled form, as in the correlation-note cost
  model)". This matches the correlation-note cost model and prevents reading
  the rational chi expression as literal rational arithmetic in the inner loop.

## Math / scope recheck

- **Lemma 2 (triangle inequality), rechecked.** PASS => `err(P) < gamma/2` and
  `sep(P,C_adm) >= gamma`; for `Q != P` choose `d` with
  `|c_P(d)-c_Q(d)| >= gamma`; then
  `|barX_d-c_Q(d)| >= |c_P(d)-c_Q(d)| - |barX_d-c_P(d)| > gamma-gamma/2 =
  gamma/2 > err(P)`. Correct.
- **Corollary 2a (two-defect unique-lag separation), rechecked.** For odd
  `L>=5`, `P={0,d0}`, `Q={0,d1}`, distinct `d0,d1 in {1,...,(L-1)/2}`:
  `c_P(d0)=1` (`0+d0=d0 in P`, `d0+d0=2d0` is neither `0` nor `d0 mod L` since
  `L` odd and `d0!=0`); `c_Q(d0)=0` (`d0 notin {0,d1}`, and `d1+d0 == d1` is
  impossible, `d1+d0 == 0 mod L` would mean `d0 == L-d1`, impossible in this
  range). So `sep >= 1`. Correct and consistent with h=L note Lemma C1.
- **Cost/obstruction boundary, rechecked.** Direct evaluation is
  `O(L)` per lag per read, `O((L-1)*L)=O(L^2)` per read, `O(nL^2)` for `n`
  reads; factor `L` above `O(nL)`. The SNR/read-budget obstruction is the
  inherited direct-route Gaussian-surrogate boundary (not a word-RAM lower
  bound), with fixed `k=O(1)` failing for large `L`. No `O(nL)` certifier is
  claimed.
- **Scope/claims, rechecked.** Note remains "research note; not audited; not
  Lean-checked"; "No leaf label is changed and milestone 2 is not claimed";
  open items still include `O(L)`-per-read evaluator, finite-sample attainment,
  any word-RAM lower bound, any FFT/sub-quadratic method, and milestone 2.
  Only `epsilon = 1/20` appears. No milestone closure claim.

## Verifier / docs check

- `python3 -I docs/research/verify_506_spread_alllag_hL.py` ->
  `verify_506_spread_alllag_hL: OK` (exit 0).
- Mutation: `python3 -I docs/research/verify_506_spread_alllag_hL.py --mutate`
  -> `verify_506_spread_alllag_hL: FAIL:` / `AssertionError` (exit 1).
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed` (exit 0).

## Remaining R-* repairs

None.

## Non-claims

This re-audit does not claim milestone 2 closure, no `O(nL)` all-lag
certifier, no finite-sample noisy-read attainment theorem, no word-RAM lower
bound beyond the stated direct-per-lag route obstruction, and no other noise
rate.
