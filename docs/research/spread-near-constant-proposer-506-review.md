# Independent audit: spread-near-constant-proposer-506.md

Audit target: `docs/research/spread-near-constant-proposer-506.md`
Target verifier: `docs/research/verify_506_spread_near_constant_proposer.py`
Independent verifier: `docs/research/verify_506_spread_near_constant_proposer_audit.py`
Branch: `research/506-s51-spreadaudit-20261225` (base `dcd9b4b0`)
Scope lock: #506 milestone 2, exactly `epsilon = 1/20`, whole `n = Theta(L (u + ln L))` input reads.

This audit does **not** claim milestone 2 completion. It preserves the
source/proved/numerical/finite distinction and does not extend the note's
claims beyond the stated length cap.

**Post-repair status (2026-12-25, R-SNCF-1):** R-SNC-1..R-SNC-8 were applied in commit `64fa1548` on `origin/research/506-s51-spreadfix-20261225`. An independent post-repair audit is recorded in `docs/research/spread-near-constant-proposer-506-fix-audit.md`; see that file for the post-repair merge verdict.

## Per-item verdicts

1. **Classes/scope / unaudited imports — PASS with repair (R-SNC-1, R-SNC-8).**
   Definitions N/T/COP, Lemma 1.1, and the `h=L`/primitive scope are
   mathematically coherent and match the small-L checks. However, the note
   cites unmerged unaudited `list-completeness-map-v2-506.md` by file name
   only (absent from this worktree; present only as unmerged commit
   `b0dd9a2b`). The claims that depend on map v2 but are not supported by
   the merged audited map v1 (`list-completeness-map-506.md`) are: family
   count `k=48 (41 minimal)`, SPREAD/Proposition-SPREAD row-membership
   claims, and the §9 witness/map-change text. The merged v1 map does
   support `C_LO(k)=1.75e13*k` and LC-K for `k<=128`, hence
   `C_LO(48)=8.4e14` is arithmetically consistent, but the family-count and
   SPREAD-row claims remain unaudited v2 imports.

2. **Lemmas U/VB/B and §2 statistics — PASS (minor wording only).**
   Exact moments/identities/ranges were rechecked independently (`[A]`):
   `chiN` background/defect `(0,171/3136),(1,3195/3136)`, `chiT`
   `(0,70731/614656),(1,639915/614656)`, `tau3` bg/max
   `(57607497/963780608,1042053561/963780608)`, agreement max
   `685387/614656`, and affine identities/ranges. Lemma U/VB were
   independently exact-enumerated on 868 statistics (`[B]`) including the
   `d0==1` tau3 anchor and labelled 3/4-window cases, for several
   rotations. Lemma B constants/gammas are exact for the stated K rows:
   `K1N=1.961823`, `K2N=6.112010`, `K1T=7.789615`, `K2T=32.563389`,
   `K0=7.394101`, gammas `6,17,22,91,21`. Q bounds checked (`L-1, L+1 <=
   2^{b+1}`, `3(L-2)+9 <= 2^{b+2}`, `4L+144 <= 2^{b+3}`, `L-1 <= 2^b`).

3. **Lemmas RC/BIS/NZ and Proposition QS — PASS with repair (R-SNC-2).**
   RC(N) passed on 60290 (word,letter) cases and RC(T) on 17100 words
   (`[C]`), including the `d0==1` busy-window case. MULT exact read laws and
   COP-RUNS coset identity passed on 63972 (word,g) cases (`[E]`).
   3-deck composite collisions and prime-L NZ sanity checks passed (`[G]`).
   Proposition QS's chi-quadratic identity is proved as written for
   `Q_K(Y)=sum_{j!=j'} K(j'-j) chi_j chi_{j'}`. But the proposition title/body
   overclaims "every translation-invariant quadratic statistic": the fixed-
   letter translation-invariant quadratic statistic
   `Q^C_K(Y)=sum_{j!=j'} K(j'-j) M(C,Y_j) M(C,Y_{j'})` has the same shift but
   null variance `(L*QOFF^2/2) sum K^s(d)^2`, so total SNR
   `2/(L*QOFF^2)=19668992/(3481 L)≈5650.7/L > 19668992/(29241 L)=672.65/L`
   on the two-defect C-word. The consequence direction is unchanged, but the
   universal wording is false.

4. **Algorithms SNC-N/SNC-COP and §5–§9 — PASS with repairs (R-SNC-3..R-SNC-7).**
   The algorithm structure, guard logic, B1/B2/B0 formulas, and reconstruction
   path are consistent with the proved lemmas. The B2 formulas for
   `G_b(d)` and `H_{bb'}` were re-derived from the affine identities and match
   the note/verifier. Guard/read constants `c_N=2.1e10`, `c_COP=3.93e11`
   remain correct. The intermediate ratio ceilings stated in the note are
   slightly too tight: exhaustive `L=400..65536` plus `2^k+1`/analytic tail
   gives actual sups `readsN<=44.1546`, `callsN<=209.7340`,
   `readsT<=263.9532`, `callsT<=3928.2377` (the target grid missed the true
   max). Safe ceilings are `44.16/209.74/263.96/3928.24`; `c_N/c_COP`
   unchanged. §6 misstates the B1-only read count as `m1 = 6L(u+b+4) <= 44.1
   L(u+lnL)` (44.1 is the total m1+m2 ratio; m1 alone is <=11.04). §6
   "exactly on the length cap..." is loose. §7 "60 of 60 trials" should be
   reported as 20/20,20/20,20/20 (and 3/3 for f=1450), matching the verifier.
   The §5 background Hoeffding bound `3 e^{-0.2421 m1}` is safe: 3 letters,
   one-sided, coefficient 0.2421 <= 0.245 exact (`[H]`).

5. **Verifier quality — PASS with repair (R-SNC-3).**
   The target verifier is stdlib-only, runs with `python3 -I`, and passes
   default in ~50s; `--mutate` fails on `[D] (mutated) gamma >= 4 ln2 K for
   K1N` and `[E] RC-N fails on AAACC (a=C)`. It covers exact moments,
   unbiasedness/variance enumeration, constants, RC brute force, UD/3-deck,
   MULT/COP-RUNS, members, QS identity, and one full-threshold simulation.
   Its ratio grid misses the true sup (step/range gap), which explains
   R-SNC-3. The independent audit verifier adds exhaustive 400..65536 ratio
   checks and the QS fixed-letter counterexample.

6. **Repairs — listed below.**

## Repairs

- **R-SNC-1 (blocking for merge claim hygiene):** Mark all map-v2-only
  imports as unaudited/unmerged-in-worktree (Corollary SNC-I/F family-count
  `k=48/41`, SPREAD/Proposition-SPREAD row memberships, §6/§8/§9 witness
  text). Where possible, downgrade to merged-v1-supported statements
  (`C_LO(k)=1.75e13*k`, LC-K k<=128, `C_LO(48)=8.4e14` arithmetic only).
- **R-SNC-2 (important):** Restrict Proposition QS title/body/consequence to
  chi-quadratic statistics `Q_K` (or state the null-variance hypothesis
  explicitly). Add the fixed-letter counterexample or a note that other
  translation-invariant quadratic forms can have larger SNR.
- **R-SNC-3 (minor):** Replace ratio ceilings `44.1/209.48/263.62/3923.30`
  by safe ceilings `44.16/209.74/263.96/3928.24` (or give exact sups).
  Keep `c_N=2.1e10`, `c_COP=3.93e11`.
- **R-SNC-4 (minor):** Fix §6 read count to distinguish B1 (`m1 = 6L(u+b+4)
  <= 11.04 L(u+lnL)`) from total `m1+m2 <= 44.16 L(u+lnL)`.
- **R-SNC-5 (minor):** Replace "exactly on the length cap of Corollary SNC"
  with "up to the same length-cap scale / under the same cap condition".
- **R-SNC-6 (minor):** Report SPREAD UD trials as 20/20 for `f=3,10,100` and
  3/3 for `f=1450`.
- **R-SNC-7 (checked, no change):** Background Hoeffding factor 3 is correct
  (one-sided, 3 letters); coefficient 0.2421 is safe.
- **R-SNC-8 (status):** Keep handover status unaudited/unmerged; do not
  present as milestone-2 closure.

## Evidence

- Target verifier default: PASS (~50s), final line includes
  `[L] simulation {'f2': (True, 38496, 115889), 'f3': (True, 38496, 115889)}`.
- Target verifier `--mutate`: FAIL as expected
  (`[D] (mutated) gamma >= 4 ln2 K for K1N`, `[E] RC-N fails on AAACC (a=C)`).
- Independent verifier: PASS (`python3 -I docs/research/verify_506_spread_near_constant_proposer_audit.py`).
- `python3 scripts/check-research-docs.py`: PASS.

## Overall

Original audit verdict (pre-repair): **PASS with repairs (R-SNC-1..R-SNC-8; no theorem-breaking flaw found in Theorems SNC/COP, Lemma RC/BIS/NZ/MULT, or QS's chi-quadratic identity; QS universality wording and ratio ceilings need repair; map-v2-dependent claims remain unaudited/in-worktree-unavailable).**

Post-repair status (R-SNCF-1, 2026-12-25): repairs R-SNC-1..R-SNC-8 applied in `64fa1548`; see `docs/research/spread-near-constant-proposer-506-fix-audit.md` for the independent post-repair audit verdict.

---

# Independent audit (S51, 2026-12-25): spread-near-constant-proposer-506

Audit target: `origin/research/spread-near-constant-proposer-506` at `dcd9b4b01ad99b97b6df173ef5411df5f460046e` (original, unaudited); audited artifact on `origin/optimal-noisy`: `docs/research/spread-near-constant-proposer-506.md` (repaired revision, commit `64fa1548`) and `docs/research/verify_506_spread_near_constant_proposer.py`.
Independent verifier: `docs/research/verify_506_spread_near_constant_proposer_audit.py`.
Branch: `research/506-s51-spreadnearconstaudit-20261225` (base `origin/optimal-noisy`).
Scope lock: #506 milestone 2, exactly `epsilon = 1/20`, whole `n = Theta(L (u + ln L))` input reads.

This audit was performed from scratch against the repaired note. The prior repairs R-SNC-1..R-SNC-8 are already applied in the audited revision; I did not author them.

## Per-item verdicts

1. **Statement/proof correct and scoped — PASS.** Theorems SNC and COP, Lemmas U/VB/B/RC/BIS/NZ/MULT/LOGTRADE, and Propositions COP-RUNS/QS are scoped to `H_N(L) ∩ {lambda(L) <= Lambda}` / `H_COP(L) ∩ {lambda(L) <= Lambda}` with `L >= 400`, `u >= 3`, `f <= L/8`, and the stated failure probability `3 * 2^{-u-2}`. Lemma RC is uniform in `f` under UD; Lemma BIS is prime-`L` only and composite collisions are recorded. QS is correctly restricted to the chi-quadratic class, with the fixed-letter counterexample recorded. Map-v2-only family/witness claims are marked unaudited/unmerged in this worktree. No milestone-2 or uniform-`O(nL)`-for-every-`L` claim is made; `U(a)` is stated nonempty and milestone 2 remains open.

2. **Verifier rerun — PASS.** `python3 -I docs/research/verify_506_spread_near_constant_proposer.py` exits 0 with all `[A]`..`[L]` lines `OK` (simulation `f2`/`f3` both recover a rotation). `python3 -I ... --mutate` exits 1 with exactly the two expected failures: `[D] (mutated) gamma >= 4 ln2 K for K1N` and `[E] RC-N fails on AAACC (a=C)`. The independent audit verifier also exits 0.

3. **Arithmetic checked — PASS.** Read/AC-call ceilings are safe: `readsN <= 44.15`, `callsN <= 209.73`, `readsCOP <= 263.95`, `callsCOP <= 3928.24` (exhaustive `L=400..65536` plus `2^k+1` plus analytic tail; safe ceilings `44.16/209.74/263.96/3928.24` hold). Constants `c_N = 2.1 x 10^10 Lambda`, `c_COP = 3.93 x 10^11 Lambda` follow from `X5(3)` and the ceilings. Batch `m1/m2/m0` formulas match Lemma B gammas/s. Background Hoeffding coefficient `0.2421` is safe against the exact `0.245`. QS identity and fixed-letter counterexample totals `19668992/146205` vs `19668992/17405` check out. `c_N/c_COP` unchanged.

4. **No closure/milestone-2 claim — PASS.** The note and handover state the note is unaudited/unmerged, not Lean-checked, and milestone 2 remains open. The uniform `O(nL)` question is explicitly open; raw completeness holds only below the length cap.

## Repairs applied in this packet

None. R-SNC-1..R-SNC-8 were already applied in `64fa1548`; this audit finds no further theorem-breaking flaw and no new math claim requiring repair. The note's status remains unaudited/unmerged and not Lean-checked.

## Checks rerun

- `python3 -I docs/research/verify_506_spread_near_constant_proposer.py` — PASS (exit 0).
- `python3 -I docs/research/verify_506_spread_near_constant_proposer.py --mutate` — FAIL as expected (exit 1, two named failures).
- `python3 -I docs/research/verify_506_spread_near_constant_proposer_audit.py` — PASS (exit 0).
- `python3 scripts/check-research-docs.py` — PASS.

Overall for merge into `optimal-noisy`: **PASS**
