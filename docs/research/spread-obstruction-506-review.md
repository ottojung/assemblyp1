# Review: spread-obstruction-506 (independent audit)

Audit target (not written by this reviewer): `origin/research/506-s51-spreadobstruct-20261225` at `4341fdec09a4c068accd492c90cfb9791af6468c` ("research: spread near-periodic h=L uniform O(nL) obstruction (#506)").

Scope: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`, `h=L`, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h>=L>=2`, iid uniform-start oriented reads of common length `L`, worst-case word-RAM `O(nL)` for `n>=1`).

Read: `docs/research/joint-input-linear-goal-506.md`, target `docs/research/spread-obstruction-506.md` + `scripts/verify_506_spread_obstruction.py`, `docs/research/spread-near-constant-proposer-506.md` (SNC), `docs/research/list-completeness-map-v2-506.md` (v2, unaudited/unmerged context).

## Item 1 — obstruction/partial-step statement, scope

PASS (with R-SPDO-1). The note is explicitly an obstruction-to-this-route note: "obstruction to this route, not a proof that no uniform O(nL) proposer exists" (plain words, §3 title/body, §4). It is scoped to the spread near-periodic `h=L` / SNC boundary (`H_N`, `H_COP`, and the `p|L` extension named only as an obstruction target with no completeness theorem). It does not change SNC theorems, the map, or milestone-2 status, and it carries the scope lock / no-other-noise-rates / no-closure caveats (§0, §4). Labels separate [proved]/[proved, by citation]/[numerical]/[judgement] appropriately (the uniform-obstruction conclusion is marked [judgement: obstruction to this route; not a lower bound for all proposers]).

## Item 2 — verifier rerun + mutation

PASS. Reran on the audit branch (based on target, merged with `origin/optimal-noisy`, already up to date).

- `python3 -I scripts/verify_506_spread_obstruction.py` -> `OK: spread-obstruction-506 checks passed`.
- `python3 -I scripts/verify_506_spread_obstruction.py --mutate` -> exit nonzero, `AssertionError: (400, 0, 0.05, 0.1)` (noise-floor lower bound flipped to `1/10`).

## Item 3 — arithmetic/witness claims

PASS after R-SPDO-1.

- SNC reduction/call counts match SNC source: B1 gives 1 AC/read and B2 gives 6 AC/read (3 letters x `(w⋆y^b)` + `(z⋆y^b)`), COP gives B0 4 / B1 1 / B2 20 (`docs/research/spread-near-constant-proposer-506.md` §4, Theorems SNC/COP). Checked by verifier.
- LOGTRADE cap arithmetic: `m1+6m2 <= 209.74 L(u+ln L)` (SNC [D], cited) and `N* >= 10^-8 L(u+ln L)` (`X5(3)`, cited) imply `2.0974e10*b*N* >= b*(m1+6m2)`; verifier checks this implication and the `ceil(log2 L) <= Lambda <=> L <= 2^Lambda` cap equivalence. The `L <= 2^4105` at `c_q=2^4140` is SNC Corollary SNC-I/F arithmetic (cited).
- Noise-floor lower bound / Chernoff / Jensen / sparse-enumeration identity: for background positions `Pr(z_j=1)=3/60=1/20`; for defect positions (true letter != `a`) `Pr(z_j=1)=1-Pr(Y_j==a)=59/60`. Hence `E[Z|R]=L q_f >= L/20` is correct and the Chernoff/Jensen steps in the note are valid. The exhaustive small-`L` identity `sum_{d!=0} N(d)=Z^2-Z=2*binom(Z,2)` is checked by the verifier.
- The note's `p|L` extension is only named as an obstruction target (no completeness theorem claimed), consistent with SNC §8.3's sketch status.

## Item 4 — no closure/milestone-2 claim

PASS. The note states "No leaf label is changed and milestone 2 is not claimed" (§0), "not a proof that no uniform O(nL) proposer exists" (plain words/§3/§4), "uniform question ... stays open" / "No such uniform route is proved here" (§3), and "No change to `SNC` Theorems SNC/COP, to the map, or to milestone 2 status" (§4).

## Repairs applied (this audit branch)

- **R-SPDO-1 (arithmetic formula, conclusion unchanged).** Corrected the mark-probability formula in Lemma NF: a defect position has `Pr(z_j=1)=59/60` (not `1`), so `p_j = 1/20 + (14/15)[S_{R+j}!=a]`, `q_f = 1/20 + 14 f/(15L)`, `1/20 <= q_f <= 1/6` (for `f <= L/8`), and `Var(Z|R)= (L-f)*19/400 + f*59/3600 <= 19L/400`. The previous formula used `19/20` for the defect mark probability and an inconsistent variance identity; the noise-floor lower bound, Chernoff bound, Jensen bound, and the obstruction conclusion are unchanged (the corrected density is slightly higher). Updated `scripts/verify_506_spread_obstruction.py` to check the corrected formulas; verifier still passes and `--mutate` still fails.

## Residual risk / non-blocking

- The obstruction is route-specific (SNC all-lag correlation route), as the note states; it is not a lower bound for all proposers. No repair needed.
- The note cites SNC/map-v2 evidence by name; SNC is repaired but still unaudited/unmerged per its own header, and map v2 is unaudited/unmerged context. The note's own claims are scoped accordingly.
- `U(a)`/SPREAD naming is used only as context (map-v2 context); no map row/label is changed.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-SPDO-1 applied on this audit branch).**
