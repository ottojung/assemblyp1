# Audit: spread anchor-verifier component note / verifier (#506, milestone 2)

Status: independent audit note. 2026-12-27. Audited target:
`origin/research/506-s51-m2spreadconst-20261226` at `0739970f`
("Add spread anchor-verifier component note and verifier (#506)").
Target files:
`docs/research/spread-anchor-verify-component-506.md`
and `docs/research/verify_506_spread_anchor_verify_component.py`
(as on that branch). This audit is written on
`research/506-s51-m2spreadconstaudit-20261226` based on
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
  target note and verifier at `0739970f`, and the merged/accepted
  spread-near-constant notes on `origin/optimal-noisy` cited by the target:
  [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
  (SNC, Lemmas U/VB/B/RC/Definition N),
  [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md),
  and [spread-nearl-506.md](spread-nearl-506.md).
- Ran the target verifier (extracted from `0739970f`):
  `python3 -I /tmp/opencode/m2spread/verify_506_spread_anchor_verify_component.py`
  → `A-E OK, ALL: OK` (exit 0).
- Ran mutation check:
  `python3 -I /tmp/opencode/m2spread/verify_506_spread_anchor_verify_component.py --mutate`
  → `MUTATE:A:FAIL ...` (exit 1), as expected.
- Ran `python3 scripts/check-research-docs.py` on this audit branch
  (after adding this note) → `research documentation integrity checks passed`.
- Merge-clean check vs `origin/optimal-noisy`:
  `git merge-base origin/optimal-noisy 0739970f` = `329c25f7...`
  (target is one commit ahead of `origin/optimal-noisy`); `git merge-tree`
  shows only the two new files added, no conflict.

## Claim-by-claim audit

### Scope / epistemic labeling
PASS. The note states the #506 scope lock, marks itself "small research
note; unaudited; not Lean-checked", labels claims as [proved]/[numerical]/
[judgement], and says "No closure or lower-bound claim" / "milestone 2 is
not claimed" in header, body, §4, and ledger. No new theorem/closure claim.

### §0 Setup constants
PASS. `A=57/56`, `B=-3/56`, `M(w,y)=59/56` or `-1/56`,
`E[chi_j|defect]=1`, `E[chi_j|background]=0`, `t1=3195/3136`,
`s0=171/3136`, `c_P(d)=#{x in P : x+d in P}` match SNC §0/§2.1 and the
verifier constants.

### Lemma CAV-1 (cost / placement-freeness)
PASS. One pass over `j in Z_L` reads `Y_j,Y_{j+d0}`; 9 defect-letter
pair accumulators for a 4-letter alphabet is `O(1)` accumulators;
placement-freeness follows from the cyclic-sum substitution `x=R+j` as in
SNC Lemma U.

### Lemma CAV-2 (soundness on true UD anchor)
PASS with a naming repair needed (non-soundness). The means are correct:
`E[X_{d0}|R]=c_P(d0)=1` by SNC Lemma U(N1), and
`E[H_{b,b'}|R]=#{x:S_x=b,S_{x+d0}=b'}=[S_{p0}=b][S_{p0+d0}=b']` by
SNC Lemma U(N2) plus the UD/anchor argument of SNC Lemma RC(N). The read
count `m >= 17 L (u+b+5)`, `b=ceil(log2 L)`, matches SNC Lemma B with
`gamma=17`, `s=2` (`m >= gamma L (u+b+s+3)`), so the Bernstein/union
bound gives failure `<= 2^{-u-2}` for the relevant statistic family
(`Q <= 2^{b+s}` is ample for the 10 statistics when `L>=400`, and
`H_N(L)` requires `L>=400`).

Repair (naming): the note says "variance/range bounds are the B2 row of
SNC Lemma B..." for the 10 statistics `{X_{d0}} union {H_{b,b'}}`.
`H_{b,b'}` is indeed a B2/N2 labelled-pair statistic, but `X_{d0}` is an
N1 pair statistic (SNC's B1 row). The conclusion is still safe because B1
has the smaller constant (`K=1.9618, gamma=6`) and B2's `gamma=17` covers
it conservatively; the text should say "B1/B2 rows (conservatively B2)".

### Corollary CAV-3 (reduction)
PASS as stated. Correctly labeled [proved] for the reduction composition
and [judgement] for "reduction, not a closure". The runtime side assumes
an `O(L|D|)`/O(L)-per-read generator as stated.

### Lemma DFT-1 (DFT-moment identity)
PASS. The algebra is standard and correct:
`E[|F_k|^2]=sum_j E[chi_j^2] + |sum_j E[chi_j]omega^{kj}|^2 - sum_j E[chi_j]^2`
gives `(L-f)s0 + f(t1-1) + G_P(k)` with
`G_P(k)=|sum_{x in P}omega^{kx}|^2`; rotation invariance follows from
`F_k(rot_r Y)=omega^{-kr}F_k(Y)`. The two-defect specialization
`G_P(1)=2+2cos(2*pi*d0/L)` is correct (`2d0!=0 mod L` ensures the two
off-diagonal terms are conjugates at distance `d0`).

### Lemma DFT-2 (read-inefficiency scale)
PASS with repairs needed (scale arithmetic / verifier claim). The
qualitative conclusion is sound and is labeled [judgement]: O(L ln L)
reads are insufficient to identify `d0` from `|F_1|^2` because the
cosine-gap signal is polynomially small in `L` while per-read fluctuation
is polynomially large. The cosine-gap scale `Theta(1/L^2)` (for `d0` not
near `0,L/2`) is correct by mean value theorem.

Repairs needed:
1. The exponent/arithmetic is muddled: the note states "variance scale
   `L^2` against a `1/L^2` signal gap" => `m = Omega(L^5)`. The standard
   mean/SE calculation gives `m >> Var(|F_1|^2)/gap^2 ~ L^2 / L^{-4} =
   L^6` (using `std(|F_1|^2) ~ L*s0`, gap `~ 1/L^2`). The exact exponent
   does not affect the conclusion, but the stated `L^5` and the parenthetical
   "variance scale/gap" formula should be corrected or made explicitly
   heuristic.
2. Stray backtick/typo: "needs `at least `m = Omega(L^5)`..." has a stray
   backtick before `at least`.
3. Verifier [C] does not actually perform the "exact null mean identity"
   enumeration it claims. It builds `total/total2` but never accumulates
   them (`pass` / unused `re`), then checks a tautology
   (`L*S0 == L*Fraction(171,3136)`). It does check the cosine-gap scale
   numerically. The note should say [C] checks the rational constant and
   cosine-gap scale (or the verifier should compute the null mean).

### Lemma SPARSE-1 (exactness/cost)
PASS. Every marked-pair contributes exactly once to its cyclic difference
class; the loops give `M^2` increments and `O(L)` scan/space. Verifier [D]
exhaustively checks equality with direct convolution for all binary vectors
of lengths 2..8.

### Lemma SPARSE-2 (noise-model density)
PASS with a minor wording repair. The mean/interval is correct:
`E[Z|R]=(L-f)/20 + 59f/60 = L(1/20 + 14f/(15L)) in [L/20, L/6]` for
`0 <= f <= L/8`. The Chernoff bound gives
`Pr(Z <= E[Z]/2) <= exp(-E[Z]/8) <= exp(-L/160)`, and for `L>=1600`
`sqrt(L) <= L/40 <= E[Z]/2`. The parenthetical
`Pr(Z <= L/40 | R) <= exp(-L/320) for all L>=400` is looser than needed
and mixes thresholds (sqrt(L) vs L/40); it is not wrong as stated but
should be tightened/clarified (the direct bound gives `exp(-L/160)`).

### Verifier
PASS (runs) / PASS with repairs (claim alignment). `python3 -I` passes all
blocks A-E; `--mutate` fails on block A. The verifier is standard-library
only and finite. Issues: [A] is float-enumeration (acceptable at this
size) though the header says "exact rationals in algebraic blocks" broadly;
[B] uses an algebraic shortcut for the labelled-pair mean (not noise
enumeration) while the comment says "Exact enumeration over noise/rotations";
[C] is a tautology for the mean identity (see DFT-2 repair 3). None affects
the main positive claim (CAV), but [C] should be brought into alignment
with the note.

## Required checks summary

- Claims precise / proved-numerical-judgement-open distinguished: PASS with
  minor repairs (DFT-2 exponent wording; CAV-2 family naming).
- No new theorem/closure claim: PASS.
- Scope lock intact (#506, epsilon=1/20, h=L, O(nL), etc.): PASS.
- Verifier passes (`python3 -I`): PASS.
- `--mutate` fails as expected: PASS.
- `python3 scripts/check-research-docs.py`: PASS.
- Merge-clean vs `origin/optimal-noisy`: PASS (one-commit fast-forwardable
  addition; merge-tree adds two files only).

## Verdict

PASS with repairs.

Repairs required before integration/merge (non-blocking to the main CAV
component, but should be fixed):
1. Fix DFT-2 scale arithmetic: correct the `Omega(L^5)` / "variance scale
   L^2 against 1/L^2 signal gap" derivation (standard calculation gives
   `Omega(L^6)` under the stated Gaussian-variance scale) or mark the
   exponent explicitly heuristic; remove stray backtick.
2. Make verifier [C] match its claim: either actually enumerate the null
   mean `E[|F_k|^2]=L*s0` or relabel [C] as a constant/gap sanity check.
3. In CAV-2, name `X_{d0}` as an N1/B1-type statistic covered
   conservatively by the B2 constant (or cite B1/B2 rows explicitly).
4. Tighten SPARSE-2 parenthetical Chernoff wording (L/40 threshold vs
   sqrt(L) threshold).

No blocking mathematical error was found in the positive CAV component
(CAV-1/2/3), DFT-1 identity, SPARSE-1 exactness, or SPARSE-2 mean bound.
The note does not claim closure/lower bound and keeps the #506 scope lock.
