# Audit: h=L spread all-lag finite certificate boundary note (#506 M2)

Status: independent audit note. 2026-12-28.

Target (already pushed, not modified by this audit):
`origin/research/506-spread-alllag-hL-cert-20261228` @
`71f99193ae558e754541c7c6b7d9fdb280f0780c` ("Add h=L all-lag finite certificate
boundary note and verifier (#506)").

Audited files:
- `docs/research/spread-alllag-hL-506.md`
- `docs/research/verify_506_spread_alllag_hL.py`

Scope lock (checked, unchanged): exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates. No milestone closure claim.

## Verdict

**PASS (with minor repairs R-SAHL-1..R-SAHL-5).**

The all-lag finite certificate condition is mathematically correct as a
finite pass/fail profile-certificate condition, and its separation implication
is correctly proved by the stated triangle inequality. The note is clearly
labeled (definition/proved/numerical/open/judgement) and does not claim
milestone 2 closure or an `O(nL)` all-lag certifier. The verifier passes and
is non-vacuous (mutation exits 1). The cost/obstruction boundary is
consistent with the cited correlation and h=L notes, with minor naming/
parameterization drift inherited from the correlation-note route.

## Checklist

### 1. All-lag finite certificate condition / boundary

- **Definition (ALLLAG-hL certificate), PASS with R-SAHL-1/2.** Inputs are
  explicit and finite (`L, a, C_adm(L), P, c_P, sample, delta, gamma`). The
  computation is finite: `c_P(d)` over `d in D_all(L)={1,...,L-1}`, `barX_d`
  over the same lags, `err(P)=max_{d in D_all(L)} |barX_d-c_P(d)|`,
  `sep(P,C_adm)=min_{Q!=P} max_{d in D_all(L)} |c_P(d)-c_Q(d)|`. The pass/fail
  inequality is explicit: `PASS iff err(P) < gamma/2 AND sep(P,C_adm) >= gamma`.
  It is correctly labeled as a certificate condition on observed statistics
  and declared profiles, not a proof that reads were generated from `P`.
- **Lemma 2 (PASS implies separation / nearest-profile identification), PASS.**
  Triangle inequality is correct: for a separating lag `d` with
  `|c_P(d)-c_Q(d)| >= gamma` and `|barX_d-c_P(d)| < gamma/2`,
  `|barX_d-c_Q(d)| >= |c_P(d)-c_Q(d)| - |barX_d-c_P(d)| > gamma/2 > err(P)`.
  Hence `P` is the unique minimizer of `err(*)` over `C_adm(L)`.
- **Corollary 2a (two-defect unique-lag family), PASS with R-SAHL-4.** For
  odd `L>=5`, `P={0,d0}`, `Q={0,d1}`, `d0!=d1`, `d0,d1 in {1,...,(L-1)/2}`:
  `c_P(d0)=1` because `0+d0=d0 in P` and `d0+d0=2d0` is neither `0` nor `d0`
  mod `L` (`L` odd). `c_Q(d0)=0` because `0+d0=d0` is not in `{0,d1}` and
  `d1+d0` is neither `d1` nor `0` mod `L` (the latter would require
  `d0 == -d1 mod L`, impossible for this range). Therefore
  `max_d |c_P(d)-c_Q(d)| >= 1` and `sep(P,C_adm) >= 1`. The note correctly
  separates this exact profile-separation identity from the unproved
  finite-sample attainment `err(P) < 1/2` under noisy reads.
- **Finite pass/fail witnesses, PASS.** `L=11, P={0,3}, gamma=1`: exact
  profile gives `err(P)=0`, `sep=1`, PASS; wrong candidate `Q={0,1}` against
  the same sample gives `err(Q)=1`, FAIL; null sample `barX_d=0` gives
  `err(P)=1`, FAIL. Family separation `sep=1` is checked for
  `L in {5,7,11,17,31,401}`. These certify pass/fail semantics and the
  separation implication, not noisy-read attainment.
- **Lemma 4 (direct all-lag evaluation cost), PASS with R-SAHL-5.** Direct
  per-lag evaluation is `O(L)` per lag per read (Lemma 1 / Corollary 1a of the
  correlation note), hence `O((L-1)*L)=O(L^2)` per read and `O(nL^2)` for `n`
  reads. This is a factor `L` above the #506 `O(nL)` obligation.
- **Obstruction 5 (direct-route SNR/read-budget boundary), PASS with
  R-SAHL-3.** Correctly inherited as proved algebra + Gaussian-surrogate
  threshold (not a word-RAM lower bound). The formula
  `k_avg >= m_u*s0^2*T(L,delta)/(C(u+ln L)) ~ (s0^2/C)L` and the
  "fixed `k=O(1)` fails for all sufficiently large `L`" conclusion match
  Proposition 3 of the correlation note and §D of the h=L note. It is
  explicitly scoped to the direct fixed-k all-lag certification route.

### 2. Consistency with correlation / h=L notes

PASS. The setup/constants (`epsilon=1/20`, `p_bg=1/20`, `p_def=59/60`,
`chi = (60 z - 3)/56`, `s0=171/3136`, `s1=3195/3136`, `X_d`, `c_P(d)`) match
the correlation note and h=L note. The note correctly cites
`spread-nearperiodic-correlation-506.md` (audited PASS with R-SPCA-1..R-SPCA-4),
`spread-nearperiodic-hL-506.md`, and `spread-nearperiodic2-alllag-506.md`.
Lemma 4 / Obstruction 5 are the same direct-route boundary as correlation note
Corollary 1a / Proposition 3 and h=L note §D; the note adds the missing
explicit finite certificate condition (PASS/FAIL) without changing that
boundary. The h=L note's Lemma C1 is the same two-defect unique-lag identity
used by Corollary 2a. No contradiction found.

### 3. Verifier

PASS (non-vacuous).

- `python3 -I docs/research/verify_506_spread_alllag_hL.py` -> `verify_506_spread_alllag_hL: OK` (exit 0).
- Mutation: same command with `--mutate` -> `verify_506_spread_alllag_hL: FAIL: ` / `AssertionError` (exit 1), after flipping the key separation implication to claim a wrong candidate passes.
- The verifier is stdlib-only and runs under `python3 -I`.
- Non-vacuity: `check_constants` checks exact rational channel/chi moments;
  `check_mean_identity_small` exhaustively enumerates all `2^L` binary mark
  vectors for `L in {5,7}` and checks `E[X_d|R]=c_P(d)` exactly; family
  separation is checked exactly for `L in {5,7,11,17,31,401}`; pass/fail and
  separation-implication checks use explicit rational witnesses including a
  borderline `err == gamma/2` FAIL; obstruction arithmetic checks the
  `O(L^2)` count and the inherited SNR-threshold crossover
  (`k_needed < 0.01` at `L=401`, `k_needed > 1.8` at `L=10^7+19` under the
  stated constants).

### 4. Scope/claims

PASS. The note states "research note; not audited; not Lean-checked"; "No leaf
label is changed and milestone 2 is not claimed". Obstruction 5 is labeled as
a direct-route SNR/read-budget boundary (Gaussian-surrogate threshold), not a
word-RAM lower bound. Open items explicitly include `O(L)`-per-read all-lag
evaluation, finite-sample attainment, word-RAM lower bound, FFT/sub-quadratic
method, and milestone 2. No other noise rates.

### 5. Docs check

`python3 scripts/check-research-docs.py` passes (see Evidence).

## Repairs

- **R-SAHL-1 (minor, dangling input):** `delta in (0,1/8]` is listed as a
  certificate input but is never used in the computation or pass/fail
  inequality. Either remove it from the certificate inputs or state its
  intended role (e.g. a parameter of a future finite-sample attainment
  theorem, which is currently open).
- **R-SAHL-2 (minor, directed/undirected lag naming):** The note defines
  `D_all(L) := {1,...,L-1}` (all nonzero directed lags), while the correlation
  note uses `D_all` for candidate undirected nonzero lags and `m_u` for its
  cardinality. Obstruction 5 then says "all `m_u` candidate lags" in the
  directed-lag context. Rename or annotate to make the directed/undirected
  convention explicit (and note `c_P(d)=c_P(L-d)` gives the equivalence).
- **R-SAHL-3 (minor, inherited parameterization):** Obstruction 5 uses
  `n <= C L (u + ln L)` and `T(L,delta)=2 ln(m_u/delta)` but does not define
  `u` or `m_u` locally; this inherits correlation-note R-SPCA-2/R-SPCA-3.
  Define `m_u` in this note and state `u` / its relation to the #506
  read-budget form (or cite the correlation-note parameterization).
- **R-SAHL-4 (minor, profile/rotation class):** Corollary 2a identifies
  `P={0,d0}` among defect-set representatives but does not state that `c_P` is
  rotation-invariant and the identification is up to rotation/profile class.
  Add the rotation-class caveat (consistent with h=L note Corollary C2).
- **R-SAHL-5 (minor, cost-model footnote):** Lemma 4 cites "O(L) word-RAM work
  per lag per read" but omits the correlation-note caveat that the chi values
  are handled in integer/rational scaled form. A short citation note would
  prevent over-reading the rational-form expression as literal rational
  arithmetic in the inner loop.

## Evidence

- Source audited: `origin/research/506-spread-alllag-hL-cert-20261228` @
  `71f99193ae558e754541c7c6b7d9fdb280f0780c`.
- Verifier: `python3 -I docs/research/verify_506_spread_alllag_hL.py` ->
  `verify_506_spread_alllag_hL: OK` (exit 0).
- Mutation: same command with `--mutate` -> `AssertionError` / exit 1.
- Docs check: `python3 scripts/check-research-docs.py` -> `OK` (exit 0).
- Manual algebra recheck: `c_P(d0)=1`, `c_Q(d0)=0` for the two-defect family
  (`L` odd, distinct `d0,d1 in {1,...,(L-1)/2}`); Lemma 2 triangle inequality;
  direct cost `L*(L-1)` per read; consistency of constants with correlation/h=L
  notes.

## Non-claims

This audit does not claim milestone 2 closure, no `O(nL)` all-lag certifier,
no finite-sample noisy-read attainment theorem, no word-RAM lower bound beyond
the stated direct-per-lag route obstruction, and no other noise rate.
