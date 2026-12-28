# Audit: km-hygiene-row29-506.md (M2 #506, epsilon=1/20 only)

**Verdict: FAIL (minor repairs required).**

Audited target (already pushed, not edited here):
`origin/research/506-km-hygiene-row29-20261228` @
`e3126f250a88dc52df1882770dedeec27bfce978` ("Add K_M/row-29 proof-hygiene note
for M2 #506"). The task prompt named `e3126f251cff1b18aef8e9f3c4b0d44dfc0d3cd7`;
`git ls-remote` and `git show` resolve the pushed branch tip to
`e3126f250a88dc52df1882770dedeec27bfce978` (same commit message/contents).

Scope lock (re-read): `docs/research/joint-input-linear-goal-506.md` (M2 only,
exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid uniform-start
oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No other noise rates. No closure
claim.

## Checklist

1. **Row-29/K_M dependency restated with explicit quantified K_M formula/value
   from km-quantified-506?** **PASS (with one stale-source repair).**
   - The note correctly cites `km-quantified-506.md` and reproduces the
     quantified formulas/values: `need(h)=2h+h*ceil(log2 h)+1`, `X(h)`/`S(X(h))`,
     `P(h)=pi(X(h))`, `K_M^{res}(h) <= X(h)*bitlen(X(h)) + P(h)*(h^3 + 3*h^2 + 4*h) + h^2 + h`,
     explicit sufficient bound `K_M^{res}(h) <= 20*h^4` for all `h >= 2`, finite
     max `T/h^4 = 11.875` at `h=2`, and word-RAM normalization
     `K_M_word(h) <= 20 * C_word(c0) * h^4` / `K_M^{res}:=20`, `K_M:=20*C_word(c0)`.
     These match `docs/research/km-quantified-506.md`.
   - The row-29/K_M dependency is correctly restated against v2:
     row 29 = monotone lap, `(D)+(A)-(E)`, `R3`, `L >= 400`, absolute/judgement
     constant in v2 table; Guard M / tournament condition `C >= 17500 k K_M`
     (v2 §5 step 2 / LC-K step 3); v2 R-V2-5 / §1.3 / line-315 equality-caveat
     coupling including `K_M > 2^4123` and "K_M is not quantified; C_LO(k) is
     quoted at K_M = 10^9" are quoted consistently with
     `docs/research/list-completeness-map-v2-506.md`.
   - The note correctly states the consequence: `K_M <= 2^4123` is vacuous on the
     Lemma-M side (polynomial in `h`), without changing Lemma M / Guard M / row
     29 / closure status.

2. **B-independence / word-RAM dependence and remaining hygiene obligations
   stated accurately?** **FAIL (see R-KMHA-1, R-KMHA-2).**
   - B-independence is stated accurately for Lemma M/K_M (`h`/model constants
     only, no ambient `B`; Guard M condition B-independent; estimator gets
     neither `h` nor `B`; `B` enters only the statistical target) and for row
     29 (v2 states absolute/O(nL)/R3/L>=400, no B dependence).
   - Word-RAM dependence is stated accurately: R-BG-1 residue size
     `O(1/c0)` under `c0*log2(nL+2)`-bit model, residue-op count vs
     `C_word(c0)` word-op normalization, no B dependence introduced, scope-lock
     `O(nL)` preserved.
   - Remaining-hygiene obligations are mostly explicit, but row-29
     "still unquantified in source/map" is stale relative to the monotone-lap
     source (R-KMHA-1). The K_M asymptotic RS-envelope and rows-17-24 caveats are
     stated accurately.

3. **`python3 -I docs/research/verify_506_km_hygiene_row29.py` run; non-vacuous?**
   **PASS.** Ran on the target commit content (extracted to
   `/tmp/opencode/kmhygiene-audit/` alongside the referenced
   `km-quantified-506.md` and `list-completeness-map-v2-506.md`): exit 0,
   output `verify_506_km_hygiene_row29: OK`.
   Non-vacuous: it asserts required scope/dependency/B-independence/word-RAM
   strings, checks >=4 completed and >=3 remaining checkboxes, cross-checks
   formulas/values against `km-quantified-506.md` and v2 R-V2-5 text, and
   recomputes sampled `K_M^{res}` arithmetic (`h=2,3,4,5,10,100,1000,20000`,
   including the `h=2` max-ratio case `190/16 = 11.875`, `X(2)=11`, `P(2)=5`,
   `need(2)=7`).

4. **No closure claim / no scope drift?** **PASS.** The note states "small
   proof-hygiene note (no new math, no closure claim)", "No new mathematical
   claim is introduced", and "No new theorem, no milestone-2 closure claim".
   Scope is fixed to M2 epsilon=1/20 and the joint-input-linear-goal-506 lock.
   No other noise rates, no general lower-bound claim, no milestone completion.

5. **`python3 scripts/check-research-docs.py` passes?** **PASS.**
   - On current `origin/optimal-noisy` worktree baseline: passed.
   - On detached worktree of target commit `e3126f250...`: passed
     (`research documentation integrity checks passed`).

## Repairs

### R-KMHA-1 (required): row-29 source-quantification is stale

The note says row 29's source "still states a sufficiently large fixed integer
`C = C_Q` (absolute) but gives no explicit numeric value" and lists "Row 29
constant still unquantified in source/map (judgement). Quantifying it would
require reading the monotone-lap proof source..." However,
`docs/research/monotone-lap-certificate-506.md` now contains R-MLC-1 (2026-12-25)
with an explicit sufficient choice
`C_Q(Q) = 160000 * (8*Q^2*16^Q + 2)` (see also
`docs/research/monotone-lap-cq-506.md`, "explicit sufficient bound, not a claimed
optimum", Q-dependent). The note should acknowledge R-MLC-1 as the source-side
quantification for row 29 while keeping the separate map-side caveat that v2
still records row 29 as judgement/absolute in its table/§1.3 wording.
Suggested edit: replace "unquantified in source/map" by "explicit in source via
R-MLC-1 (`C_Q(Q)=160000*(8*Q^2*16^Q+2)`, Q-dependent sufficient bound); v2 map
row/§1.3 still carries judgement wording" and adjust the remaining-obligation
checkbox accordingly.

### R-KMHA-2 (minor): make R-MLC-1 / Q-dependence visible where C_Q is named

Where the note mentions `C = C_Q` as "sufficiently large absolute" (dependency
bullet and row-29 B-independence bullet), add a parenthetical pointer to
R-MLC-1 / `monotone-lap-cq-506.md` so a reader is not sent back to the
pre-R-MLC-1 reading. This is hygiene only; no new math.

## Non-blocking notes

- R-KMHA-N1: The equality-caveat `K_M > 2^4123` is now mechanically vacuous
  given the explicit polynomial `K_M` bound; the note already says this. A
  future map-hygiene packet may cite the bound in v2 text, but that is outside
  this packet and the note correctly marks it optional/not done.
- R-KMHA-N2: The verifier samples `h` values (including the known max case) and
  relies on `verify_506_km_quantified.py` / km-quantified note for the full
  finite+asymptotic argument. This is acceptable because the note cites that
  source and does not claim a new proof.

## Evidence

Commands run (read-only except temp extraction under `/tmp/opencode/`):

```sh
git ls-remote origin refs/heads/research/506-km-hygiene-row29-20261228
git show --name-only e3126f250a88dc52df1882770dedeec27bfce978
python3 -I /tmp/opencode/kmhygiene-audit/verify_506_km_hygiene_row29.py
python3 scripts/check-research-docs.py   # baseline origin/optimal-noisy
# detached worktree of e3126f250..., then:
python3 scripts/check-research-docs.py
```

All passed. No files on the target branch were modified.
