# Independent audit of `x10-o3-force-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-19, PASS with repairs R-O3F-1 to
R-O3F-4.** The audited packet is [x10-o3-force-506.md](x10-o3-force-506.md)
(branch `research/506-s50-o3force-20261219`, tip `c606492e`), with its
verifier [verify_506_x10_o3_force.py](verify_506_x10_o3_force.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3forceaudit-20261219`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The chain this packet builds on was previously audited: `x10-o3-dindfix-506.md`
(R-O3DF-1), `x10-o3-dind-506.md` (R-O3D-1..2), `x10-o3-mind-506.md`
(R-O3M-1..3), `x10-o3-span-506.md` (R-O3S-1..5), `x10-o3-ring-506.md`
(R-O3R-1..6), `x10-o3-eid-506.md` (R-O3E-1..3), `x10-o3-base11-506.md`
(R-O3B11-1..3), the base chain `base6..10`, and the `ROT-CLS-(1)` chain
`rotcls..rotcls5` (R-A1..R-A4, R-LF1..2, R-RC1-1..6, R-O3RC2-1..5,
R-O3RC3-1..6, R-O3R4-1..7, R-O3R5-1..6). **All repairs stay in force.**

The independent verifier is
[verify_506_x10_o3_force_audit.py](verify_506_x10_o3_force_audit.py), written
**from scratch for this audit with no code shared with the packet verifier**.
Its only engine is the *definitional* `c = 2` normal form: `w` is the length-`m`
prefix of the `q`-periodic `p`, `v = w[G:m]`, `z` is the `k`-rotation of
`P = w[:G]`, `S = w+v+z`, `T = w+w`, and `D_s = A_s(S) - A_s(T)` with
`A_s(X)` the number of ordered pairs of `1`-positions at circular distance `s`
(mod `2m`). The autocorrelation is computed exactly for all `s` at once with
a bit-slot big-integer product `X(x) X(1/x)` (every slot holds a count
`<= 2m < 2^16`, so there are no carries between slots). Forms are evaluation
vectors on the binary cube; span and rank questions are decided on their
Moebius subset coefficients by exact rational RREF. Standard library only,
exact integers and `Fraction`, no randomness, no floating point in any
decision. Every block count is asserted against a pin and every block failure
is fatal. Default run `OK` in about `85` s (`25457` checks), `--long` `OK` in
about `110` s, `--mutate` `6/6` caught, peak memory far below `1.5 GB`.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | E-FORCE-K and LIMIT-REDUCTION, line by line, at the audited scope of M-IND and BRIDGE/TRANSFER | **PASS with repairs** R-O3F-1, R-O3F-2 |
| 2 | LIMIT-Z is a conjecture and is assumed nowhere | **PASS** |
| 3 | The low-`E`-system strengthening is refuted at `q = 8`, `rho = 1`, `k = 3`, `p = 10110110` | **PASS** |
| 4 | The extended census (`40` instances, `44848` forms, `6414` zeros, `0` primitive zeros, the two alternatives, the `k <-> G-k` symmetry, the `S0` maxima) | **PASS** |
| 5 | The stratified disjunction is a labelled conjecture with evidence separated from proofs | **PASS** |
| 6 | Scope: statuses, no leaf upgraded, milestone 2 not complete, `eps = 1/20`, no new axiom/sorry/admit | **PASS** |
| 7 | The verifier: rerun `--mutate`, counts pinned, failures fatal, exact parsing, non-vacuous, further mutations | **PASS with caveats** (four statement-level mutations survive; see item 7) |
| 8 | The gap-map update: accurate, labelled unaudited, upgrades no label | **PASS with repair** R-O3F-1 |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3F-1, R-O3F-2 (E-FORCE-K re-derived line by line and independently recomputed: the side conditions `D0 >= 2`, `1 <= k <= d-q`, `s > 4d`, `s <= L-q-1`, `k <= G-s-q`, `m > 6d` all hold at the `84` pinned instances and `E_s = -cut_A` as forms; its only chain inputs are the audited M-IND/BRIDGE/TRANSFER (R-O3DF-1) and G-DIFF-POS; LIMIT-REDUCTION is valid at fixed `d`, but the `d`-free reading of `L_s` is not proved -- M-IND moves `G` at fixed `d` only, and `d`-independence is COMPUTED (packet Block C2 `d in {q,2q,3q}`; audit scan `1120` slices at `q <= 6`, no dependence)); item 2 **PASS** (LIMIT-Z is labelled a conjecture and assumed nowhere; LIMIT-REDUCTION takes LIMIT-FORCE as a hypothesis); item 3 **PASS** (the low-`E` refutation recomputed from the definitional pair counts: `q = 8`, `d = 8`, `G = 57`, `k = 3`, `p = 10110110` is primitive, `E_1 = ... = E_7 = 0`, `E_8 = 1 != 0`); item 4 **PASS** (the whole census reproduced by an independent definitional engine: `40` instances, `44848` forms, `6414` zeros, `0` primitive, `1976`/`4438` by `rho`, histogram `{1:5398,2:562,3:454}`, `102`/`102` single-alternative failures, `0` disjunction violations, `max |Z| = 10`, `1080` ordered `k <-> G-k` pairs and `0` asymmetric; the ranges are not vacuous); item 5 **PASS** (the stratified disjunction is COMPUTED in the census and listed as a conjecture in the epistemic class, with its evidence separated from the proofs); item 6 **PASS** (E-FORCE for `rho != 0` OPEN, ROT-CLS-(1) for `h >= 2d` OPEN, `c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit, no repaired claim reintroduced); item 7 **PASS with caveats** (packet verifier rerun `--mutate`: `OK`, `30738` checks, `6/6` caught, `5` min; counts pinned, block failures fatal, exact equality not substring; four further statement-level mutations survive: `F`'s `s` range cut to `1..2`, removal of the `D:mind` side-condition check, `C2`'s `d`-equality replaced by `True`, and `B`'s locus equality weakened to a subset); item 8 **PASS with repair** R-O3F-1 (the O3-force paragraph is accurate and upgrades no label, but calls M-IND/BRIDGE/TRANSFER unaudited although R-O3DF-1 audited them); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md), the scope lock, and the `c = 2`
  chain at its repaired scope: `dindfix` (R-O3DF-1), `dind` (R-O3D-1..2),
  `mind` (R-O3M-1..3), `span` (R-O3S-1..5), `ring` (R-O3R-1..6), `eid`
  (R-O3E-1..3), `base11` (R-O3B11-1..3), the base chain `base6..10`, the
  `ROT-CLS-(1)` chain `rotcls..rotcls5`, and the imported statements they
  cite (`E-SYSTEM`, Lemma E-FIX, G-DIFF-POS, E-FORCE-0, EFORCE-ROTCLS,
  CUT-A-KERNEL).
- Checked the note's definitions and each proof step against the statement
  actually available at the repaired scope.
- Wrote an independent definitional verifier (no shared code) and ran it in
  default, `--long` and `--mutate` modes.
- Reran the packet verifier with `--mutate` and probed its harness with
  additional statement-level mutations.

## 2. Item 1: E-FORCE-K and LIMIT-REDUCTION

**E-FORCE-K (Sec. 2).** The statement is correctly quantified
(`q >= 2`, `D0 >= 2`, `m > 6d`, `L` admissible with `L <= G`, `k` non-orbit,
`1 <= k <= d-q`, `s` the least integer `> 4d` with `s = G (mod q)`,
`s <= L-q-1`, `k <= G-s-q`). The proof is sound:

- (i) At `G' = s+d`, `m' = s+2d`, we have `m' > 6d` (`s > 4d`),
  `1 <= k <= G'-d = s` (`k <= d-q < d < s`) and the shifted instance is
  admissible with `L = G'`; the audited Theorem G-DIFF-POS at kernel lag
  `G'-d = s` gives `D_{s+q}(m'+q) - D_s(m') = -cut_A`, exactly its audited
  kernel-lag reading.
- (ii) `D-IND` at lag `s+q` (`s+q <= s+d-k = G'-k` from `k <= d-q`) gives
  `D_{s+q}(m'+q) = D_{s+q}(m')`, hence `E_s(m') = -cut_A`. This is
  Theorem BRIDGE, whose side conditions are exactly those above; R-O3DF-1
  audited it and confirmed it does not use the `d`-step periodicity of
  R-O3S-3.
- (iii) `M-IND` transfers `E_s` from `G'` to `G` along `q`-steps; the smaller
  endpoint is `min(G,G') >= s+q+k` since `G >= s+q+k` and
  `G' = s+d >= s+q+k` (`k <= d-q`). M-IND is now PROVED (D-IND corollary)
  and was audited (R-O3DF-1).
- (iv) At a primitive `p`, `cut_A(p) > 0`: `cut_A(p) = 0` makes `p`
  `k`-invariant, so `minperiod(p) | gcd(q,k) < q` because `q` does not
  divide `k`. Correct (CUT-A-KERNEL, audited).

The side-condition arithmetic `s <= 4d+q`, `4d+2q+1 <= L` and `k <= G-s-q`
is correct; the stated sufficient condition `k <= G-5d-2q` is conservative
and the conclusion for `G >= 5d+q`, `k <= d-q` follows from the actual
conditions (`k <= d-q <= G-4d-2q <= G-s-q`). The verifier's Block D and my
Block D reproduce the `84` instances and the form identity exactly.

**LIMIT-REDUCTION (Sec. 3.2).** At a fixed `d` the proof is correct: each
`s <= S0` has `G0 <= G` (since `G >= S0+q+k >= s+q+k` and `G0` is least),
M-IND applies at every step, and a primitive common zero of the instance
would make `L_s(p) = 0` for `1 <= s <= S0`, contradicting LIMIT-FORCE.

**The `d`-dependence (R-O3F-2).** `L_s(q,rho,k)` is defined without `d`, and
the note attributes its well-definedness to M-IND. But M-IND (and D-IND)
compare `m` and `m+q` at fixed `d`, `k`, `rho`, `s`; neither changes `d`.
The step `E_s(G) = L_s(q,rho,k)` at an instance with arbitrary `d` therefore
needs the independence of the limit form from `d`, which is not proved in
the note. It is COMPUTED: the packet's Block C2 checks `d in {q,2q,3q}`
(`1112` slices) and my independent scan checks `d in {q,2q,3q,4q}` for
`q <= 5` plus `d in {q,2q,3q}` for `q = 6` (`1120` slices, `0` with any
`d`-dependence). So the theorem is proved at fixed `d`, and the reduction to
the `d`-free LIMIT-FORCE is conditional on a computed fact. The note is
narrowed accordingly (R-O3F-2).

**R-O3F-1 (labels).** The ledger still calls D-IND, M-IND, BRIDGE and
TRANSFER "imported unaudited". They were audited on 2026-12-19 in
[x10-o3-dindfix-506-review.md](x10-o3-dindfix-506-review.md) (R-O3DF-1:
item 1 PASS for D-IND and the M-IND corollary, item 3 PASS with repair for
BRIDGE/TRANSFER). Nothing in E-FORCE-K needs more than those audited forms
plus G-DIFF-POS. The labels are corrected.

## 3. Item 2: LIMIT-Z

LIMIT-Z is introduced as "**Conjecture LIMIT-Z**" in Sec. 3.3, verdict row 6
is **CONJECTURE**, and the ledger lists it under conjectures. No proof
assumes it: LIMIT-REDUCTION takes LIMIT-FORCE as a hypothesis, and the
sentence "By Theorem LIMIT-REDUCTION it implies E-FORCE for every `k` once
`S0` is known" is a conditional implication, not an assumption. **PASS.**

## 4. Item 3: the low-`E`-system refutation

Recomputed from the definitional pair counts at `q = 8`, `d = 8`, `G = 57`
(`rho = 1`), `k = 3`, `p = 10110110` (`p` as a bit pattern, bit `i` = letter
`i`): `minperiod(p) = 8`, `E_s(p) = 0` for `s = 1..7`, and
`E_8(p) = 1 != 0`. The forms `E_1..E_7` are nonzero as forms, so the check is
not vacuous. **PASS.**

## 5. Item 4: the extended census

Independently recomputed with the definitional engine over exactly the
stated family (`q in [2,6]`, `d in {q,2q}`, every `rho`, `G` least `>= 6d+2`
with `G = rho (mod q)`, every non-orbit `k in [0,G)`, every admissible
`L`, every binary `q`-periodic `p`). Every pin of the note is reproduced:

| quantity | note | independent |
|---|---|---|
| instances | 40 | 40 |
| `(k,p)` forms | 44848 | 44848 |
| zeros `(instance,k,p,L)` | 6414 | 6414 |
| primitive zeros | 0 | 0 |
| zeros `rho = 0` / `rho != 0` | 1976 / 4438 | 1976 / 4438 |
| `minperiod` histogram | 1:5398, 2:562, 3:454 | same |
| `minperiod ∤ gcd(q,k)` | 102 | 102 |
| `minperiod ∤ gcd(q,G-k)` | 102 | 102 |
| both alternatives fail | 0 | 0 |
| largest `|Z|` at one instance and `L` | 10 | 10 |
| `k <-> G-k` pairs / asymmetric | 1080 / 0 | 1080 / 0 |

The ranges are not vacuous: there are `6414` zeros, each single alternative
fails on `102` of them (so the disjunction is genuinely needed), the
histogram has three strata, and `max |Z| = 10 > 0`. The `1080` pairs are
counted as ordered pairs (`540` unordered, R-O3F-4). **PASS.**

## 6. Item 5: the stratified disjunction

The disjunction is a general statement, and the note keeps it apart from
the proofs: Sec. 5 says it is COMPUTED, not proved, and the epistemic class
lists it among the conjectures, together with LIMIT-Z and the `k <-> G-k`
symmetry. Its evidence is the census above. **PASS.**

## 7. Item 6: scope

- `E-FORCE` for `rho != 0` stays **OPEN** (no counterexample; only `k <= d-q`
  is proved).
- `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` stays **OPEN**; `q | m` and `h < 2d`
  stay PROVED (imported).
- `c = 3` is **NOT STARTED**; O3 stays **OPEN**; no leaf is upgraded;
  milestone 2 is not claimed complete.
- Exactly `eps = 1/20` (`5m < 6L`); no other noise rate appears.
- The packet commit `90530071` changes only `docs/research/` (no Lean), so no
  `axiom`, `sorry` or `admit` is introduced.
- No claim removed by an earlier audit is reintroduced: the note does not use
  the `d`-step periodicity of R-O3S-3, the shifted-instance tally of R-O3M-1,
  the strong zero-set containment, the `D_{jq} = -j cut_A` identity, the
  fixed-`k` monotonicity of R-O3B11-3, or the minperiod-strata claim of
  R-O3D-1; `E-SYSTEM` is used as unconditional (R-O3RC2-1).
- The ledger sentence "item 2 of the packet is not reached" contradicts the
  body, which correctly derives `ROT-CLS-(1)` for `k <= d-q`; it is narrowed
  (R-O3F-3).

**PASS.**

## 8. Item 7: the verifier

Rerun of [verify_506_x10_o3_force.py](verify_506_x10_o3_force.py) with
`--mutate`: `OK`, `30738` checks, `6/6` semantic mutations caught, `5` min
`7` s (the note's count and the gap-map figure are exact).

- Counts pinned and asserted: Block A pins `27104`, B pins `280` and
  `S0_MAX`, C pins `550`/`85`, C2 pins `1112`, D pins `84`, E pins every
  census quantity. Block F asserts no count of its checks (a count pin is
  missing there).
- Failures fatal: `check` raises and `main` catches `AssertionError` and
  returns `1`; blocks are called sequentially inside the `try`, so any block
  failure stops the run.
- Exact parsing, not substring: every check is an equality of integers,
  sets, dicts or polynomials.
- Non-vacuous: my independent verifier reproduces every count and pin, so
  the packet's checks are not empty.
- Further mutations (copies of the verifier, affected block only):
  - `F`: the `s` range cut from `1..q-1` to `1..2` **survives** (no count pin
    in F).
  - `D`: removing the `D:mind` side-condition check **survives** (side
    conditions are not counted).
  - `C2`: replacing the `d`-equality by `True` **survives** (the `1112`
    count is still reached).
  - `B`: weakening the locus equality `zs == target` to `zs <= target`
    **survives** (`119` s rerun of the block).

So the built-in mutations are all caught, but four statement-level
weakenings survive; the count pins do not cover F, the D side conditions or
the C2 content. This is a verifier-quality caveat, not a mathematical error
(my independent verifier checks those statements). **PASS with caveats.**

## 9. Item 8: the gap-map update

The O3-force paragraph states the note's content accurately (E-FORCE-K,
LIMIT-REDUCTION, `280`/`550` limit cases, `S0` maxima, the low-`E` witness,
the census pins), labels the packet `UNAUDITED`, and upgrades no label:
`E16`/O3 stay `OPEN`. It says E-FORCE-K is "PROVED from the unaudited M-IND
and BRIDGE/TRANSFER" and LIMIT-REDUCTION "PROVED from M-IND"; the first is
stale (R-O3DF-1) and the second inherits R-O3F-2. The audit paragraph and
AUDIT-STATUS below are appended to the entry. **PASS with repair R-O3F-1.**

## 10. Repairs applied to the note

- **R-O3F-1.** D-IND/M-IND/BRIDGE/TRANSFER are labelled audited (R-O3DF-1) in
  Sec. 1, the ledger and the epistemic class, not "unaudited".
- **R-O3F-2.** `L_s` well-definedness is narrowed to `G` at fixed `d`; the
  `d`-free reading of LIMIT-FORCE and the phrase "removes `d`" are marked as
  depending on the COMPUTED `d`-independence. Verdict row 2 says "PROVED at
  fixed `d`".
- **R-O3F-3.** The ledger no longer says item 2 is unreached: it is reached
  for `k <= d-q` and not in general.
- **R-O3F-4.** The `1080` `k <-> G-k` pairs are identified as ordered
  (`540` unordered).

Date: 2026-12-19.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3F-1 to R-O3F-4; E-FORCE-K is correct at the audited scope, the low-`E` refutation and the whole census reproduce exactly, and LIMIT-REDUCTION is valid at fixed `d` (its `d`-free step is computed, not proved).**
