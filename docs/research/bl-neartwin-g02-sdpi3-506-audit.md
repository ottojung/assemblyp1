# Independent audit: repaired BL near-twin g0=2 sdpi3 A-count packet (506, exactly `epsilon=1/20`)

Status: **independent audit note (PASS; no closure claim).** Session 51,
2026-12-30, branch
`research/506-s51-bl-neartwin-g02-sdpi3-repair-audit-20261230`, based on
`origin/optimal-noisy`. Audited packet: commit
`7915d4783f5aefe03bd1ae5c63d4fff26710f108` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blneartwin_g02_sdpi3_repair_506`
(`docs/research/bl-neartwin-g02-sdpi3-506.md`,
`docs/research/verify_506_bl_neartwin_g02_sdpi3.py`,
`docs/research/bl-neartwin-g02-sdpi3-506-repair-audit.md`), which repairs
original `d35d69547`.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(only `epsilon = 1/20`; M2 only; no closure).

## 1. What was audited

The repaired packet claims (g0=2 near-twin two-block family, `epsilon=1/20`):
A-count is a coarse-graining of the full 4^L noisy read output, so
`BC(q_S,q_g) <= BC_AC` and `D_B(q_S,q_g) >= D_AC := -ln(BC_AC)` (a lower
bound). It also states `D_AC >= TV_ac^2/2` and cites the channel-note
large-L TV lower bound `TV_ac^2/2 >= (3.52L-29)^2/(2*prod^2) ~ 6.1952*L^2/B^4`
as a lower bound on `D_AC` (not an equality for `D_AC`). It reports small-L
exact table values and a fixed-L vanishing of `D_AC/D_B(clean)` in the tested
range, concluding this A-count route cannot certify a uniform constant-factor
lower bound. No near-twin/M2/general-lower-bound closure is claimed.

## 2. Original R1-R4 (confirmed)

I confirmed the original `d35d69547` issues by code inspection and by running
the original verifier:

- **R1 (scaling conflation):** original note stated `D_AC ~ 6.1952 * L^2 / B^4`
  as an asymptotic for `D_AC`. The `6.1952*L^2/B^4` expression is the
  large-L asymptotic of the TV^2/2 lower bound, not `D_AC` itself.
  Independent computation shows `D_AC/(TV_ac^2/2)` is 1.76/1.47/1.50/1.44 on
  the table rows and `D_AC/(6.1952*L^2/B^4)` is 7.33/7.20/5.98/5.49, so the
  equality claim is false.
- **R2 (proof/observation separation):** original mixed the proved lower bound
  packaging with the unsupported exact scaling claim for `D_AC`.
- **R3 (TV table mismatch):** original verifier printed `TV_clean`/`TV_noisy`
  as `0.000000e+00` while the note table gave nonzero values. Confirmed by
  running original verifier (`python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3.py`
  from a temp copy of commit `d35d69547`): TV columns printed as zero.
- **R4 (broken/slow mutation):** original mutation used a large case
  (`L=1000,B=2010`) and an unmotivated/unclear assertion; code inspection shows
  it was not a fast meaningful DPI-direction mutation.

## 3. Independent checks (this audit)

Independent verifier:
`docs/research/verify_506_bl_neartwin_g02_sdpi3_audit.py` (stdlib only,
imports only the shared `verify_506_bl_neartwin_g02_sdpi.py` base module;
independent convolution + direct noisy pushforward cross-check).

Commands run:

- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3.py` (repair
  worktree, repaired packet) -> `OK` with TV columns reproduced.
- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3.py --mutate`
  (repair worktree) -> `MUTATION FAIL`, exit 1.
- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3_audit.py` (this
  worktree) -> `AUDIT PASS`.
- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3_audit.py --mutate`
  (this worktree) -> `MUTATION FAIL`, exit 1.
- `python3 scripts/check-research-docs.py` (this worktree) -> `OK`.

### 3a. BC/DPI direction

Independently re-derived: A-count is a deterministic coarse-graining of the
full 4^L output, so data processing gives `BC_AC >= BC(q_S,q_g)` and therefore
`D_AC = -ln(BC_AC) <= D_B(q_S,q_g)`. The repaired note states this direction
(`BC(q_S,q_g) <= BC_AC`, hence `D_B(q) >= D_AC`) correctly.

Independently recomputed on L,B in {(3,24),(4,24),(4,32),(5,40)}: BC_full <=
BC_AC and D_B_noisy >= D_AC in all cases (with independent A-count pmf
convolution cross-checked against direct noisy pushforward and against the
base module's `noisy_A_count_dist`).

### 3b. TV^2/2 lower bound is not D_AC equality

The repaired note states `D_AC >= TV_ac^2/2` as a lower bound and explicitly
says the `6.1952*L^2/B^4` expression is a large-L TV-lower-bound asymptotic,
not an asymptotic equality for `D_AC`. This is correct.

Independent check: `D_AC >= TV_ac^2/2` holds on all table cases. Also
`D_AC/(TV_ac^2/2)` is 1.44--1.76 on the table cases, and
`D_AC/(6.1952*L^2/B^4)` is 5.49--7.33, so identifying D_AC with that asymptotic
would be wrong. The repaired note's separation (Section 3a proved lower bound,
Section 3b observed decay) matches this.

Minor notation nit (non-blocking): the note writes
`D_B = -ln(1-H^2/2) >= H^2/2 >= TV^2/2`, which mixes common Hellinger
conventions but the resulting scalar inequality `D_B >= TV^2/2` is correct and
is the one checked by the verifier.

### 3c. Table / verifier reproduction

The repaired verifier reproduces the table including nonzero TV columns:

| L | B | D_B clean | D_B full noisy | D_B A-count | TV clean | TV noisy |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 1.699686e-03 | 1.387620e-03 | 1.231843e-03 | 4.040404e-02 | 3.768949e-02 |
| 4 | 24 | 2.843136e-03 | 2.437963e-03 | 2.152254e-03 | 6.060606e-02 | 5.587290e-02 |
| 4 | 32 | 8.140806e-04 | 6.740012e-04 | 5.655351e-04 | 3.076923e-02 | 2.836624e-02 |
| 5 | 40 | 4.847923e-04 | 4.075871e-04 | 3.322152e-04 | 2.476780e-02 | 2.305930e-02 |

Independent recomputation matches these values (within the note's rounding).

### 3d. Mutation

Repaired packet mutation is fast and meaningful: it asserts the false reversed
DPI claim `BC(q_S,q_g) >= BC_AC` and is caught (`MUTATION FAIL`, exit 1).
Independent audit mutation also asserts the same false reversed direction and
is caught. This catches the R4 broken/slow mutation problem and would catch a
direction reversal.

### 3e. Qualitative obstruction

The supported obstruction is narrow and correctly stated: A-count coarse-graining
gives a valid lower bound direction but discards information (G/T pattern and
per-coordinate A/C identities) and the resulting `D_AC` lower bound is too weak
for the near-twin D_B scale in this family. The note supports this by (i) proved
DPI/TV lower-bound packaging, (ii) exact small-L ordering/gap checks, and (iii)
observed fixed-L decay of `D_AC/D_B(clean)`. It does **not** claim a proof that
no signal-specific bound exists, and does **not** claim near-twin
refutation/certificate/M2 closure. That scope is appropriate.

## 4. Verdict

| Check | Verdict |
|---|---|
| R1 repaired: no D_AC ~ 6.1952*L^2/B^4 equality claim | PASS |
| R2 repaired: proved lower bound separated from observed decay | PASS |
| R3 repaired: TV columns reproduced/nonzero | PASS |
| R4 repaired: fast meaningful mutation | PASS |
| BC/DPI direction D_B(q) >= D_AC | PASS (independently recomputed) |
| TV_ac^2/2 is lower bound, not D_AC equality | PASS |
| Table/verifier reproduce | PASS |
| Qualitative obstruction supported (narrow) | PASS |
| No M2 / no general lower-bound closure claim | PASS |

**Overall verdict: PASS.** The repaired packet is defensible as a narrow
obstruction note. No repairs needed.

## 5. Limitations / non-claims

- No signal-specific lower bound on `D_B(q_S,q_g)` for the g0=2 family.
- No proof that no such bound exists.
- No near-twin refutation/certificate for this family above the crossing.
- No milestone-2 closure, no general lower bound, no other noise rate.
- Not Lean-checked.
