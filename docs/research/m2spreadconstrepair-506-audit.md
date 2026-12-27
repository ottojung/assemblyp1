# Audit: spread anchor-verifier component repair (#506, milestone 2)

Status: independent audit note. 2026-12-27. Audited target:
`origin/research/506-s51-m2spreadconstrepair-20261226` at `0a772daa`
("Repair spread anchor-verifier component audit findings (#506)"),
which repairs `0739970f` ("Add spread anchor-verifier component note
and verifier (#506)") per prior audit `658c0a6b` on
`origin/research/506-s51-m2spreadconstaudit-20261226`
(`docs/research/m2spreadconst-506-audit.md` on `origin/research/506-s51-m2spreadconstaudit-20261226`, PASS with
repairs). Target files:
`docs/research/spread-anchor-verify-component-506.md` and
`docs/research/verify_506_spread_anchor_verify_component.py` (as on
the repair branch). This audit is written on
`research/506-s51-m2spreadconstrepairaudit-20261226` based on
`origin/optimal-noisy`.

Scope lock (unchanged): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).
No other noise rate, no general lower bound, no closure claim.

## Checks performed

- Read `AGENTS.md`, `docs/research/joint-input-linear-goal-506.md`, the
  prior audit (`m2spreadconst-506-audit.md` at `658c0a6b`), the target
  note and verifier at `0a772daa`, the pre-repair/original commit
  `0739970f`, and the merged/accepted spread-near-constant notes cited by
  the target: [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
  (SNC, Lemmas U/VB/B/RC/Definition N, B1/B2 rows),
  [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md),
  and [spread-nearl-506.md](spread-nearl-506.md). `HANDOVER.md` was
  requested by the packet but does not exist on `origin/optimal-noisy` or
  the target branch; scope was taken from the controlling plan and
  AGENTS.md.
- Ran the target verifier (extracted from `0a772daa`):
  `python3 -I /tmp/opencode/spread_repair_verify.py` → `A-E OK, ALL: OK`
  (exit 0).
- Ran mutation check:
  `python3 -I /tmp/opencode/spread_repair_verify.py --mutate` →
  `MUTATE:A:FAIL ...` (exit 1), as expected.
- Ran `python3 scripts/check-research-docs.py` on this audit branch
  (after adding this note) → `research documentation integrity checks passed`.
- Merge-clean check vs current `origin/optimal-noisy` (`ac0fa28d`): the
  repair branch is based on older optimal-noisy tip `329c25f7` (two commits
  ahead: `0739970f`, `0a772daa`); `git merge-tree` from that merge base
  shows no "changed in both" conflict, only disjoint additions (the
  target's two files on the branch; four unrelated files added later on
  optimal-noisy). A merge into current optimal-noisy is clean (no content
  conflict).

## Prior audit repairs (all required) — verification

### R1. DFT-2 scale exponent / stray backtick
APPLIED. The repaired note replaces the muddled `Omega(L^5)` / "variance
scale `L^2` against a `1/L^2` signal gap" text with: `m = Omega(L^6)`
reads at this naive moment scale, with the explicit calculation
"per-read standard deviation `~ L*s0` against a `~ 1/L^2` signal gap gives
`m >> (L / L^{-2})^2 = L^6`" and the caveat "the exponent is a scale
calculation, not a proved lower bound". The stray backtick before "at
least" is removed. The proof sketch is updated to "cosine-gap scale" and
to cite verifier [C] as an exact-enumeration null-mean check. The scale
calculation is internally consistent: on the null/background model
`E[|F_k|^2]=L*s0` and `Var(|F_k|^2)=Theta(L^2*s0^2)` (complex-Gaussian
scale for the sum of `L` independent centered terms), while the two-defect
cosine gap is `Theta(1/L^2)` away from endpoints; averaging needs
`m >> Var/gap^2 = Theta(L^6)`. The note labels this as a scale
calculation / obstruction to this route, not a lower bound.

### R2. Verifier [C] alignment
APPLIED. Verifier [C] is now an actual null-mean enumeration: for
`L in (5,7,11)`, `k in (1,2)` it enumerates all `2^L` background-noise
mark patterns with exact rational `chi` values and background mark
probability `1/20` (float trig for the Fourier coefficients), accumulates
`E[|F_k|^2]`, and compares to `L*s0` within `1e-9`. It also retains the
numerical cosine-gap scale check for `L=401` (`min_gap < 0.001`). The
note's verifier list and DFT-2 proof sketch match this ("null mean
`E[|F_k|^2]=L*s0$ by exact enumeration over background-noise patterns
(float trig)"). The `--mutate` path flips the C assertion and exits 1.

### R3. CAV-2 B1/B2 naming
APPLIED. CAV-2 now states: "The variance/range bounds are the B1/N1 row
for `X_{d0}` and the B2/N2 row for the 9 labelled-pair statistics
`H_{b,b'}` (`b,b'!=a`) in SNC Lemma B; we use the B2 constant
conservatively (`gamma=17`, `s=2`, which dominates B1's `gamma=6`) for
the whole 10-statistic family." This matches SNC: `X_{d0}=sum_j chi_j
chi_{j+d0}` is an N1 single-lag statistic (Lemma U(N1), B1 row, `gamma=6,
s=1`), while `H_{b,b'}` are N2 labelled-pair statistics at fixed lag `d0`
(Lemma U(N2), B2 row, `gamma=17, s=2`). Using the B2 constant/range budget
conservatively for the 10-statistic subset is safe (larger `m`, and
`Q=10 <= 2^{b+2}` for `L>=400`).

### R4. SPARSE-2 Chernoff wording
APPLIED. The repaired note states: for `L>=1600`,
`sqrt(L) <= L/40 <= E[Z]/2$, hence by Chernoff
`Pr(Z <= sqrt(L) | R) <= exp(-E[Z]/8) <= exp(-L/160)`. The proof gives the
standard lower-tail form with `delta=1/2`,
`Pr(Z <= E[Z]/2) <= exp(-E[Z]/8) <= exp(-L/160)`. This removes the prior
mixed `L/40`/`sqrt(L)` parenthetical and makes the threshold chain
explicit. Verifier [E] matches (`B <= L//40` and exponent `L/160 >= 10`
for `L>=1600`; also confirms `E[Z] in [L/20, L/6]`).

## Additional checks (no new blocking issues)

- Scope/epistemic labeling remains intact: "small research note; unaudited;
  not Lean-checked", claims labeled [proved]/[numerical]/[judgement], and
  "No closure or lower-bound claim" / "milestone 2 is not claimed" in
  header, §4, and ledger.
- CAV-1/2/3 mathematical content unchanged by the repair and remains sound
  (placement-free cyclic-sum argument; SNC Lemma U/RC means; conservative
  B2-specialized Bernstein/union bound; reduction stated as reduction).
- DFT-1 identity unchanged and correct (`E[|F_k|^2]=(L-f)s0+f(t1-1)+G_P(k)`;
  two-defect cosine specialization). SPARSE-1/2 mean/exactness unchanged
  and correct.
- No new theorem/closure claim was introduced. No scope-lock field changed.
- Residual non-blocking notes (unchanged from prior audit / not repair
  items): CAV-2 informally calls the conservative count "B2 read count"
  though the family mixes one B1 and nine B2 statistics (safe/conservative);
  verifier module docstring says "exact rationals in algebraic blocks"
  broadly while A/C use float trig (the note discloses C as float trig);
  verifier [B]'s labelled-pair mean uses an algebraic shortcut rather than
  noise-pattern enumeration (the single-lag mean is exactly enumerated);
  the note ledger still names the original branch/commit line as
  `research/506-s51-m2spreadconst-20261226` (historical). None affects the
  repaired claims or the CAV component.

## Verdict

PASS.

All four prior-audit repairs are applied and mathematically/claim-aligned.
The verifier passes (`A-E OK`) and `--mutate` fails on block A as expected.
`python3 scripts/check-research-docs.py` passes. No new theorem/closure
claim and no scope-lock change. Merge into current `origin/optimal-noisy`
is clean (disjoint file additions; no content conflict).
