# Independent audit2: two-block certificates candidate delta (#506 M2, epsilon=1/20)

**Date:** 2026-12-26 (audit packet; independent)
**Auditor:** Antonina (Codex CLI agent), read-only audit; no M2 closure claim.

## Question

Audit the local worktree result at
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/two_block_certificates_506`
(HEAD `7f082d9d76c846d4af9a4b1a6e2cc03423171239`, branch
`packet-506-m2-two-block-certificates`, "research: restore full two-block
certificates verifier (#506 M2)", note+verifier present but verifier slow).
Also consult saved branch `research/two-block-certificates-506`
(`78dcc019f2ec2577e19feb6d917dd30ad857c2e5`). Check scope lock,
witness/constants, no closure/overclaim, and whether claims are supported.
Run the verifier if feasible and record what could/could not be verified.

## Scope lock (checked)

The audited material is within the #506 M2 scope lock
(`docs/research/joint-input-linear-goal-506.md`): exactly `epsilon = 1/20`
symmetric substitution noise; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`;
worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output.
No other noise rates, no fixed-`L`-only claim, no known-`h`/`B` claim,
no practical engineering/benchmarks, no exact leading-constant claim,
and no milestone-2 closure claim. The note states "No leaf label is
changed..." and "milestone 2 is not claimed".

## What was audited

- Candidate worktree: `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/two_block_certificates_506`, HEAD `7f082d9d7`.
- Delta vs `origin/optimal-noisy` (`git diff --name-only origin/optimal-noisy...HEAD`): only
  `docs/research/two-block-certificates-506.md` (27 insertions, 0 deletions).
  The verifier `docs/research/verify_506_two_block_certificates.py` is byte-identical
  to `origin/optimal-noisy`.
- The 27-line delta adds a subsection "Truth cases for h above about 2L (full regime)"
  inside §6 of `two-block-certificates-506.md`.
- Saved branch consulted: `research/two-block-certificates-506` at `78dcc019`
  (contains the base two-block-certificates note/verifier; same package already
  reviewed by `docs/research/two-block-certificates-506-review.md`).
- Existing review/audit on optimal-noisy: `docs/research/two-block-certificates-506-review.md`
  (PASS with repairs R-TBC-1..R-TBC-5, 2026-12-25) and
  `docs/research/verify_506_two_block_certificates_audit.py`.

## Evidence / commands run

From the candidate worktree (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/two_block_certificates_506`):

- `python3 -I docs/research/verify_506_two_block_certificates.py`
  - PASS: `OK: 45 checks passed (10 blocks: A B C D E F G H I L)` (exit 0).
  - Recorded constants/facts (from verifier output): exact max `116819002487.9985` at `(512, 2, 34, True)`;
    added max `81714624631.31004` at `(524, 2, True)`; RM max `57750047182.14062` at `(404, 1)`;
    maj max `82908536279.03192`; `A = 81910996428.8`; tail `2.583026727200259e-16`.
  - Witness facts matched the note: SAMECTX `h=7724,kS=40,H0=8000`, 62 uncertified/62 end certs;
    SHADOW `h=6603,kS=39`, 1 uncertified, cert `(378,621)`, end count 2;
    SHADOW' `h=6603,kS=39`, 0 uncertified, refuted `(G,(378,621))`;
    O2 `h=7000,kS=39`, 204 uncertified/204 end certs.
  - Runtime: slow (completed in background after 120s shell timeout; output captured).

From this audit worktree (origin/optimal-noisy base):

- `python3 -I docs/research/verify_506_two_block_certificates_audit.py`
  - PASS: `OK: 48 checks passed (8 blocks: T1 T2 T3 T4 T5 T6 T7 T8)` (exit 0).

New fast audit2 verifier (this packet):

- `python3 -I docs/research/verify_506_two_block_certificates_audit2.py`
  - FAIL on the candidate delta (see findings below); supported-claim blocks pass.
  - `--mutate`: expected to fail when the overclaim strings are absent/patched.

`python3 scripts/check-research-docs.py` passes (run in this worktree).

## Findings

### F1 (FAIL, overclaim / unsupported characterization) — candidate 27-line delta

The added subsection "Truth cases for h above about 2L (full regime)" in the
candidate note contains unsupported exhaustiveness/characterization claims:

1. "The four witness types below are the only truth subtypes in `C_506(L)` with
   `h > 2L` that are certified by two-block patterns..." is unsupported.
   The note proves these four are certified witnesses (§6) but gives no argument
   that no other `C_506(L)` truth with `h>2L` is certified by a contiguous
   `k_S`-mer or a two-block/end pattern. Counterexample to the phrasing:
   a deterministic primitive random word with `L=80`, `h=260 > 2L` (full regime,
   `H0=320`, `k_S=25`) has all 260 windows certified by contiguous k-mers/end
   patterns (260/260 contiguous, 260/260 end in the sampled construction;
   see `verify_506_two_block_certificates_audit2.py` COUNTEREXAMPLE). This is
   not claimed to be in `C_506`, but it directly refutes the "only ... truth
   subtypes" wording as an unsupported universal claim.
2. "Exact certified subclass/witness for h > 2L" is an overclaim: the section
   gives examples, not a characterization/subclass proof.
3. Header says "certified by two-block patterns (not merely end patterns)"
   but the SAMECTX and O2 rows are listed as certified by end patterns.
   End patterns are members of the tested two-block family, so the parenthetical
   is contradictory/misleading.
4. Under "Remaining truth cases not covered by two-block certificates for h > 2L"
   the first bullet is "Band-type truths (`L < h <= 2L`)..." which is a regime
   category error (band is not `h>2L`).

These are presentation/claim-scope errors in the candidate delta, not a
counterexample to Theorem X2 or to the four witnesses.

### F2 (PASS) — Base theorem/witness package

The underlying two-block certificate package (as already on optimal-noisy and
reviewed by R-TBC-1..5) remains supported:

- Scope lock respected (epsilon=1/20 only; no closure claim).
- Main verifier passes (45/45). Existing audit verifier passes (48/48).
- Repaired constants are consistent: `c_X2 = 1.5 x 10^11`, exact max
  `1.16819 x 10^11` at `(512,2,34)`, added `8.1715 x 10^10` at `(524,2)`,
  RM max `5.775005 x 10^10` at `(404,1)`, `A=8.19109964288 x 10^10`,
  tail factor `< 0.84786` (hence tail negligible). The audit2 verifier
  recomputes `A` and the tail factor independently and cross-checks the
  recorded main-verifier maxima.
- Witness recounts (independent scan): SAMECTX/SHADOW/SHADOW'/O2 match the
  stated `h,k_S,H0,Full` and certificate/refutation facts.
- Band obstruction B2 matches the stated counts/anchors exactly.
- Existing review `two-block-certificates-506-review.md` covers R-TBC-1..R-TBC-5;
  no new mathematical repair found in the base package.

### F3 (note) — Verifier feasibility

The main verifier is slow (~>120s in this environment) but completed and passed.
The existing audit verifier is fast (28s class) and passed. The new audit2
verifier is fast and focuses on the delta overclaim plus key invariants.

## What could not be verified

- I did not re-prove Theorem X2 end-to-end beyond the existing audited review,
  the existing audit verifier, the main verifier pass, and the targeted
  recounts above.
- I did not run Lean (no Lean claim in this packet).
- I did not independently rederive the full `Need`/majorant formula implementation
  line-by-line against the 2088-line target verifier; I relied on the main
  verifier's PASS and the existing audit verifier's constant block for that,
  plus independent A/tail arithmetic checks.
- The counterexample word (`L=80,h=260`) was not checked for `C_506` membership;
  it is used only to refute the "only four truth subtypes" phrasing.

## Verdict

**FAIL (candidate delta overclaim).**

The base two-block certificates package on `origin/optimal-noisy` remains
audited (PASS with R-TBC-1..R-TBC-5). The candidate branch delta
(`7f082d9d7` over `origin/optimal-noisy`, 27-line note addition only)
should not be merged as written because it adds unsupported
"only/exact certified subclass" claims and a regime-category confusion.
No M2 closure claim is supported.

## Recommended next packet

1. Remove or rewrite the candidate delta to a non-exhaustive summary
   (e.g. "four certified witness types in §6") and fix the
   end-pattern/two-block wording and band-regime category placement.
2. If a characterization is desired, state it as an open question or prove
   it explicitly with a quantified class definition.
3. Keep the existing R-TBC-1..R-TBC-5 repairs and verifier evidence intact.
