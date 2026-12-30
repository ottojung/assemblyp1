# Audit: h=L spread near-periodic all-lag certification boundary (#506 M2)

Status: independent audit note. 2026-12-30.

Target (audited as provided in this packet):
- `docs/research/bl-balanced-spread-nearperiodic-alllag-506.md`
- `docs/research/verify_506_bl_balanced_spread_nearperiodic_alllag.py`
- source commit for the target note: `69649830e35336dda3c09ecdeec5c5b3c65c1a72`
  (`research: sharpen h=L spread near-periodic all-lag certification boundary (#506 M2)`)

Cited sources checked:
- `docs/research/joint-input-linear-goal-506.md`
- `docs/research/spread-nearperiodic-correlation-506.md`
- `docs/research/spread-nearperiodic-correlation-506-audit.md`
- `docs/research/bl-balanced-spread-nearperiodic-audit-506.md`
- `docs/research/spreadnearperiodic4-sparsepair-506.md`
- `docs/research/spread-near-constant-proposer-506.md`
- `docs/research/verify_506_spread_nearperiodic_correlation.py`

Scope lock (checked, unchanged): exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates. No milestone closure claim.

## Verdict

**PASS (with minor repairs R-ALLLAG-1..R-ALLLAG-2).**

The note's core boundary is correctly stated and scoped: it exhibits no
`O(L)`-per-read all-lag certificate, proves a schedule-optimal direct
chi-quadratic route obstruction (Omega(L) lag-evaluations/read, hence
Omega(L^2) work/read) under `n=O(L log L)`, records the QS chi-quadratic SNR
budget `2/(L*s0^2)=672.65.../L` per read, and keeps the word-RAM / non-
quadratic / finite-sample gap explicitly open. No milestone-2 completion is
claimed.

## Checklist

### 1. Model/constants (epsilon=1/20, 4-ary symmetric substitution)

PASS. `p_bg = P(Y!=a|S=a)=epsilon=1/20`; `p_def = P(Y!=a|S=b!=a)=1-epsilon/3=59/60`.
`chi = (60 z - 3)/56`, so `A=57/56`, `B=-3/56`.
`E[chi|bg]=(1/20)(57/56)+(19/20)(-3/56)=0`;
`E[chi|def]=(59/60)(57/56)+(1/60)(-3/56)=1`;
`s0=E[chi^2|bg]=(1/20)(57/56)^2+(19/20)(-3/56)^2=171/3136`;
`s1=E[chi^2|def]=(59/60)(57/56)^2+(1/60)(-3/56)^2=3195/3136`.
`2/(s0^2)=19668992/29241=672.6511405...`. All match the note and verifier.

### 2. O(L)-per-read / Theta(L^2) / all-lag boundary statements

PASS.
- Lemma 1 (inherited, correlation note): `E[X_d|R]=c_P(d)`, one pass, `O(L)`
  per read for a fixed lag `d`. Correct.
- Corollary 1a / Lemma 2 (inherited): `k` lags cost `O(kL)` per read, so
  `O(L)` only when `k=O(1)`. Correct.
- Lemma 3 (inherited): `E[Z(Z-1)] >= L^2/400-L/400` for all `f>=0` (equality
  at `f=0`), hence pair enumeration is `Theta(L^2)` expected per read. The
  formula is correct for the #506 mark model (see arithmetic below). Correct.
- Proposition 6 gives `k_avg = Omega(L)` lag-evaluations/read and therefore
  `Omega(L^2)` work/read, `Omega(L^3 log L)` total, for direct per-lag
  chi-quadratic all-lag certification on the two-defect unique-lag family
  under `n <= C L (u+ln L)`. This is a route/class obstruction only; the note
  does not claim a word-RAM lower bound. Correctly scoped.
- No `O(L)`-per-read all-lag certificate is exhibited. The note states this
  explicitly in (A) and in the ledger.

### 3. Arithmetic / proof checks

PASS.

- **Lemma 4 (unique-lag family):** for `P={0,d0}`, `0+d=d0` iff `d=d0`;
  `d0+d==0 mod L` iff `d==L-d0`; no other translate lands on a defect. Hence
  profile is 1 at `d0,L-d0` and 0 otherwise. Correct.
- **Corollary 4a:** fixed `d!=0` misses every `d0` not in `{d,L-d}` by
  Lemma 4 / Lemma 1 expectation. Correct (expectation-level blindness).
- **Proposition 6 algebra:** averaging `r_{d0}` independent evaluations gives
  mean gap 1 and null variance `L*s0^2/r_{d0}` (non-half lag), so SNR
  `r_{d0}/(L*s0^2) >= T(L,delta)=2 ln(m_u/delta)` gives
  `R_* = L*s0^2*T(L,delta)`. Minimax over unknown `d0`: if any lag has
  `r_d < R_*`, adversary places truth there, so worst-case certification
  needs `r_d >= R_*` for all `d`, hence `S_e >= m_u*R_*` and
  `k_avg >= m_u*R_*/n = m_u*s0^2*T/(C(u+ln L))`. Asymptotically
  `m_u~L/2`, `T~2 ln L`, `u+ln L~ln L`, so `k_avg ~ (s0^2/C)L`. Correct.
- **Schedule optimality:** the minimax-uniformity argument is the standard
  least-covered-coordinate adversary; non-uniform schedules do not reduce the
  worst-case total because the minimum coordinate controls the adversary.
  Correct as a route/class statement.
- **Proposition 7 (QS identity):** for symmetric `K^s(d)=K(d)+K(-d)`,
  `Q_K=sum_{j!=j'} K(j'-j) chi_j chi_{j'}` has null mean 0. Distinct unordered
  pairs are uncorrelated under the null (independent mean-zero chi_j), and
  each unordered undirected lag contributes `K^s(d)^2*s0^4` variance in the
  usual paired form, giving `Var_null(Q_K)=(L*s0^2/2) sum_{d!=0} K^s(d)^2`.
  On a two-defect unique-lag profile `d0`, `E_{d0}Q_K-E_null Q_K=K^s(d0)`.
  Therefore `sum_{d0!=0} SNR_K(d0)=sum_{d0!=0} K^s(d0)^2/Var_null(Q_K)=2/(L*s0^2)`.
  Independently checked by exhaustive null/channel enumeration for small `L`
  in the audit verifier. Correct.
- **Lemma 3 lower bound algebra (correlation-note form, #506 model):**
  `E[Z]=L/20+14f/15`, `Var(Z)=(L-f)*19/400+f*59/3600=19L/400-7f/225`,
  `E[Z(Z-1)]- (L^2/400-L/400)=f*(21L+196f-217)/225 >= 21f/225 >= 0` for
  integer `L>=2,f>=0`. Equality at `f=0`. Correct.

### 4. Certification boundary / non-claims

PASS. The note defines "certificate" as finite-sample error <=delta under the
#506 read budget (not moment-unbiasedness). It labels Proposition 6's
threshold as Gaussian-surrogate (judgement) and the whole result as a
route/class obstruction, not a word-RAM lower bound. It explicitly lists open
gaps: non-quadratic `O(L)`-per-read statistic, `O(L)` word-RAM global
convolution, FFT `O(L log L)` route (not `O(L)` and not a certificate as
stated), finite-sample non-surrogate theorem, and true word-RAM lower bound.
No milestone-2 closure claim.

### 5. Verifier audit

PASS (non-vacuous).

- Original verifier: `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_alllag.py`
  -> `OK` (exit 0).
- Original mutation: `--mutate` flips fixed-lag blindness (`c_P({0,3},11,1)==1`)
  and exits 1 (AssertionError). Meaningful.
- Independent audit verifier:
  `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_alllag_audit.py`
  -> `OK` (exit 0). Checks constants from first principles; exhaustive
  unique-lag family/profile for several odd `L`; fixed-lag blindness;
  schedule algebra/minimax counting; direct exhaustive QS identity (null
  variance and mean shift) for symmetric kernels; pair lower-bound formula and
  model-mismatch evidence; note-scope/citation guard.
- Independent audit mutation: `--mutate` exits 1 (asserts an under-covered
  schedule certifies all lags). Meaningful.
- Existing cited verifier recheck:
  `python3 -I docs/research/verify_506_spread_nearperiodic_correlation.py`
  -> `OK`; `--mutate` exits 1.

## Repairs

- **R-ALLLAG-1 (minor, citation).** Proposition 7 was labeled "imported from
  spread-near-constant-proposer-506.md Proposition QS; finite-checked", but no
  `Proposition QS` exists in `spread-near-constant-proposer-506.md` or
  elsewhere in `docs/research/`. The proof is already inline in the note and is
  finite-checked by the verifiers. Repaired the label to
  `[proved here; finite-checked]`.
- **R-ALLLAG-2 (minor, citation precision).** Lemma 3 cited
  `spreadnearperiodic4-sparsepair-506.md` alongside the correlation note for
  the same lower bound. The correlation note is correct for the #506 4-ary
  symmetric mark model (`p_def=59/60`, `E[Z]=L/20+14f/15`,
  `p_def(1-p_def)=59/3600`). The spreadnearperiodic4 note states the same
  lower bound but uses a mismatched mark-indicator model (`p_def=19/20`,
  `E[Z]=L/20+9f/10`, and incorrectly claims `p_bg(1-p_bg)=p_def(1-p_def)` for
  that convention). The lower-bound inequality itself still holds under either
  convention, but the intermediate constants are not interchangeable.
  Repaired the citation to mark the correlation note as authoritative for the
  #506 model and qualify the spreadnearperiodic4 reference.

No mathematical conclusion changed; no milestone closure claim added.

## Evidence

- Original verifier: `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_alllag.py` -> `verify_506_bl_balanced_spread_nearperiodic_alllag: OK` (exit 0).
- Original mutation: same with `--mutate` -> `AssertionError` (exit 1).
- Audit verifier: `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_alllag_audit.py` -> `verify_506_bl_balanced_spread_nearperiodic_alllag_audit: OK` (exit 0).
- Audit mutation: same with `--mutate` -> `AssertionError` (exit 1).
- Cited verifier: `python3 -I docs/research/verify_506_spread_nearperiodic_correlation.py` -> `OK`; `--mutate` exits 1.
- Docs check: `python3 scripts/check-research-docs.py` -> `OK`.
- Manual arithmetic: chi moments, `s0/s0^2`, QS constant, Lemma 4 profile,
  Proposition 6 SNR/minimax algebra, Lemma 3 difference formula
  `f*(21L+196f-217)/225`.

## Non-claims

This audit does not claim milestone 2 closure, no O(L)-per-read all-lag
certificate, no word-RAM lower bound for arbitrary statistics, no
non-quadratic/FFT certificate, no finite-sample non-surrogate theorem, and no
other noise rate.

## Ledger

- Question: is the h=L spread near-periodic all-lag boundary note mathematically
  and evidentially sound within its stated scope?
- Result: PASS with minor repairs R-ALLLAG-1 (false Proposition-QS import
  citation) and R-ALLLAG-2 (spreadnearperiodic4 model-constant citation
  qualification). Core boundary claims are correct and properly scoped.
- Epistemic class: audit/proved-check (constants, Lemma 4, QS identity,
  schedule algebra, pair lower bound) + judgement preserved (Gaussian-surrogate
  threshold, chi-quadratic class scope) + open preserved (all-lag O(L)
  certificate / word-RAM lower bound / non-quadratic route / milestone 2).
- Assumptions: #506 M2 scope lock; epsilon=1/20; h=L spread near-periodic
  two-defect unique-lag witness family; estimator blind to h,B; n <= C L (u+ln L)
  accounting.
- Evidence: commands above; independent audit verifier added.
- Failed approaches / not claimed: no O(L) all-lag certificate exhibited; no
  general lower bound; no milestone-2 closure.
- Recommended next packet: either (1) exhibit a genuine non-quadratic or
  structural O(L)-per-read global all-lag certificate for the h=L
  near-periodic class with finite-sample error control under the #506 budget,
  or (2) prove a word-RAM/cell-probe lower bound for admissible per-read
  statistics; keep claims scoped as route/class obstruction until then.
- Branch: `research/506-s51-bl-balanced-spread-nearperiodic-alllag-audit-20261230`
- Commit: (this commit)
