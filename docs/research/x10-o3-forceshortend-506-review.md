# Independent audit: x10-o3-force-shortend-506 (O3 `c = 2`, `q ∤ m`: E-FORCE short-end remainder)

Status: **independent audit, 2026-12-24, PASS with repairs R-O3FRC-1 to
R-O3FRC-2.** The audited target is
[x10-o3-forceshortend-506.md](x10-o3-forceshortend-506.md) and
[verify_506_x10_o3_force_shortend.py](verify_506_x10_o3_force_shortend.py) on
branch `origin/research/506-s51-o3force-20261224` at
`380e3303d95ab7340ce3852895902bf2fca7c9cc` (merge of packet commit
`6423bdd7` with `origin/optimal-noisy`). This audit is carried on
`research/506-s51-o3forceaudit-20261224`, based on the target branch with
`origin/optimal-noisy` merged in (`0ef9a883`, merge of `e51912ed` into the
target tip). I did not write the target; I checked it from scratch. The
scope lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
#506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on `R1`,
gap-map `E16`), estimator knowing neither `h` nor `B`,
`N_A <= C N*` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case
`O(nL)`.

Documents read first, in their repaired/audited forms: the scope lock; the
`E16` entry of [m2-gap-map-506.md](m2-gap-map-506.md) and its O3 section;
the target note and verifier; [x10-o3-s0-506.md](x10-o3-s0-506.md) and
[x10-o3-s0-506-review.md](x10-o3-s0-506-review.md) (R-O3S0-1..6,
REMAINDER-UNREACHABLE / S0-BOUND); [x10-o3-period-506.md](x10-o3-period-506.md)
and [x10-o3-period-506-review.md](x10-o3-period-506-review.md) (R-O3PD-1..2,
E-ID-BAND); [x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) (M-IND / D-IND,
R-O3DF-1); [x10-o3-midid-506.md](x10-o3-midid-506.md) and
[x10-o3-midid-506-review.md](x10-o3-midid-506-review.md) (R-O3MI-1..4,
MID-ID); [x10-o3-phizero-506.md](x10-o3-phizero-506.md) and
[x10-o3-phizero-506-review.md](x10-o3-phizero-506-review.md) (R-O3PZ-1..3);
[x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) and
[x10-o3-midhalf-506-review.md](x10-o3-midhalf-506-review.md) (R-O3MH-1..3);
[x10-o3-limit-506.md](x10-o3-limit-506.md) and
[x10-o3-limit-506-review.md](x10-o3-limit-506-review.md) (R-O3L-1..6,
L-IND / LIMIT-REDUCTION context); [x10-o3-force-506.md](x10-o3-force-506.md)
and [x10-o3-force-506-review.md](x10-o3-force-506-review.md) (R-O3F-1..4);
[x10-o3-limitz-506.md](x10-o3-limitz-506.md) and
[x10-o3-limitz-506-review.md](x10-o3-limitz-506-review.md) (R-O3LZ-1..4);
[m2-route-review-506.md](m2-route-review-506.md) and
[m2-route-review2-506.md](m2-route-review2-506.md).

Commands run (all in the audit worktree):

- `python3 docs/research/verify_506_x10_o3_force_shortend.py` ->
  `TOTAL: 363522`, `PEAK_MB: 11.3`, `OK` (target, unmodified);
- `python3 docs/research/verify_506_x10_o3_force_shortend.py --mutate` ->
  `MUTATE: 6/6`, `OK`;
- `python3 docs/research/verify_506_x10_o3_force_shortend_audit.py` (written
  for this audit, no shared code) -> `A=25918 B=700 C=163092 D=118/0/16824
  E=30220 (match=7384 diff=17678 same=5158) F=134952 TOTAL=355000
  PEAK_MB=10.7 OK`;
- `python3 docs/research/verify_506_x10_o3_force_shortend_audit.py --mutate`
  -> `MUTATE=5/5 OK`;
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1759 gap-map
  checks passed`;
- `python3 scripts/check-research-docs.py` -> `research documentation
  integrity checks passed`.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Main claim correct (remainder = `A=G-k in [1,q-1], q ∤ k`; transfer `G >= s+q+k` fails for every `s>=1`; E-ID-BAND instance identity still holds; G-free MID-ID/L_s formula can differ from actual `E_s` in remainder; no common zero in pinned scan) | **PASS with repair R-O3FRC-1** (math/computation correct; Sec. 3.2 wording clarified so it does not suggest the MID-ID closed formula is an instance identity in the remainder) |
| 2 | Finite computations/verifier pinned/non-vacuous | **PASS with repair R-O3FRC-2** (target verifier reruns to pinned totals and 6/6 mutations; independent audit verifier reproduces the key counts; misleading Block E comment corrected) |
| 3 | Imports at audited scope; no new axiom/sorry/admit; O3/E16 remain OPEN; no `c=2` closure | **PASS** (imports used at cited repaired scope; only negative/identity uses of M-IND/L-IND/LIMIT-REDUCTION/E-ID-BAND; no closure claim) |
| 4 | Exactly `epsilon = 1/20` only | **PASS** (scope lock stated; no other epsilon) |
| 5 | Target verifier run and independent audit verifier provided | **PASS** (both run; independent verifier stdlib only, no shared code, <1.5 GB, <20 min) |

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3FRC-1..R-O3FRC-2 (applied on this audit branch); O3/E16 remain OPEN.**

## 1. Item 1: main claim

**Remainder characterization (PROVED).** The target states `A := G-k in
[1,q-1]`, `q ∤ k` (equivalently `q ∤ (rho-A)`, since `k ≡ rho-A (mod q)`)
and cites Proposition REMAINDER-UNREACHABLE (R-O3S0-1..6). This matches the
audited source [x10-o3-s0-506.md](x10-o3-s0-506.md) §2.3 / review R-O3S0-1:
the non-orbit remainder is exactly `k in [G-q+1,G-1]` with `q ∤ k`,
equivalently `G-k in [1,q-1]` and `q ∤ k`. The equivalence is arithmetic.

**No-transfer obstruction (PROVED).** For `s >= 1`, `G-(s+q+k)=A-q-s <=
(q-1)-q-s = -1-s <= -2`, so `G >= s+q+k` fails for every `s>=1`. This is
exactly the transfer-condition form of REMAINDER-UNREACHABLE and is
re-derived independently in the audit verifier (`B=700` arithmetic cases over
`q<=8`, `Gmult<=6`, all remainder `(q,rho,k)` with no L-admissibility
restriction; the note's general statement is stronger than the target
verifier's L-filtered `252` cases).

**E-ID-BAND still holds (PROVED by audited import, COMPUTED exact on scan).**
Lemma E-ID-BAND ([x10-o3-period-506.md](x10-o3-period-506.md) §2, R-O3PD)
is stated for `d=q`, `G=rho (mod q)`, `0 <= s <= G-q`, with no hypothesis
`G >= s+q+k`. The identity is `E_s = B_s + C2_s + C3_s` with the displayed
band/boundary terms. The target uses it only as an instance identity in that
range. Correct. The independent audit verifier reproduces `C=163092` exact
E-ID-BAND identities on the same pinned remainder scan (`q<=7`, `Gmult<=5`,
`d=q`, all admissible `L` via `Lmax=G`, all primitive words).

**MID-ID/L_s mismatch (COMPUTED exact).** Theorem MID-ID
([x10-o3-midid-506.md](x10-o3-midid-506.md) §2, R-O3MI-1..4) is proved under
`G >= 2k+q` (equivalently transfer for the worst middle index) and gives the
G-free formula identified with `L_s` by M-IND/L-IND. In the remainder,
`G = k+A <= k+q-1 < 2k+q`, so that hypothesis fails. Therefore comparing the
G-free MID-ID RHS to the actual instance `E_s` is exactly the right
obstruction test: equality would mean accidental transfer-free identity;
inequality means the limit form is not a proxy. The independent audit
verifier recomputes the same comparison and reproduces
`E=30220` (transfer-match `7384`, remainder-diff `17678`, remainder-same
`5158`). The `7384` transfer-match cases come from an explicit non-remainder
sanity sub-scan with `G >= 2k+2q` (same construction as target) and confirm
the formula implementation is right when transfer holds.

**No common zero scan (COMPUTED exact).** The independent verifier reproduces
`D=118` remainder instances, `16824` primitive non-orbit word tests, `0`
common zeros of `E_1,...,E_{L-q-1}` on the pinned range (`q<=8`, `Gmult<=5`,
`d=q`, all admissible `L`). The scan is non-vacuous (it evaluates actual
`E_s` values and would fail on a planted zero).

**R-O3FRC-1 (wording, applied).** Sec. 3.2 originally said "The middle-block
algebraic split of MID-ID is derived from E-ID-BAND..." and concluded that
"the E-ID-BAND decomposition of `E_s` in the middle block is available in the
remainder". The conclusion (E-ID-BAND is available) is correct, but the first
sentence could be read as claiming the MID-ID closed formula applies in the
remainder; it does not (MID-ID needs `G >= 2k+q`). Reworded to: E-ID-BAND
applies in the middle block; the MID-ID closed formula is the G-free limit
form and is not identified with `E_s` in the remainder. No theorem/count
changed.

## 2. Item 2: verifier

Target verifier rerun: `TOTAL 363522` with the pinned block counts matching
the note (`A=34888, B=252/252/0, C=163092, D=118/0/16824,
E=30220/7384/17678/5158, F=134952`), `PEAK_MB 11.3`, `OK`. Mutation mode:
`6/6` caught.

The checks are substantive: A compares C2-DEFECT against definitional 2m
circular pair counts (and cross-checks against naive counts); B checks the
arithmetic obstruction on every remainder case; C checks E-ID-BAND
identities; D searches for actual common zeros; E compares the G-free formula
against actual `E_s` and separately checks E-ID-BAND; F checks front-range
E-ID-BAND and transfer failure.

**R-O3FRC-2 (verifier comment, applied).** The target verifier's file header
and `block_E` docstring said "MID-ID middle-block identity holds for `E_s` in
the remainder..." which contradicts what block E demonstrates (it finds
`17678` mismatches when transfer fails). Reworded to describe the comparison
and the mismatch. No code path or count changed; rerun is `OK`.

The independent audit verifier (`verify_506_x10_o3_force_shortend_audit.py`,
stdlib only, no shared code, exact integer arithmetic) uses a different
implementation: naive circular `n11` pair counts, direct `D_s/E_s`
evaluation, independent E-ID-BAND and MID-ID RHS evaluation, independent
remainder enumeration. It reproduces all key target counts
(`C/D/E/F` identical) and adds a broader B arithmetic scan (`700` cases) and
an independent A cross-check (`25918` checks). Mutations `5/5` caught. Peak
`11.1` MB.

## 3. Item 3: imports / scope / no closure

The note uses only the named repaired/audited imports at their cited scope:
C2-DEFECT/E-SYSTEM (R-O3RC2-1), E-ID-BAND (R-O3PD), M-IND/L-IND
(R-O3DF-1/R-O3L), LIMIT-REDUCTION (R-O3F/R-O3L), TAIL-CUT/LIMIT-CONTAIN
(R-O3LZ), S0-BOUND/REMAINDER-UNREACHABLE/E-FORCE-TAIL (R-O3S0),
MID-ID (R-O3MI), FRONT-POLY/FRONT-ZERO/TAIL-POLY (R-O3KU), MID-LAG/MID-HALF
(R-O3FP/R-O3MH). No refuted route is retried (LIMIT-FORCE(1), unrestricted
periodicity, rotation closure at `q=6`, `q-1` route, reversal, `Phi=0`
sharpening are all recorded as not retried). No new axiom, no `sorry`, no
`admit`, no Lean. No `c=2` closure is claimed; E-FORCE-SHORT-END is stated as
OPEN; O3/E16 remain OPEN.

## 4. Item 4: epsilon

Exactly `eps = 1/20` throughout the target note and this audit. No other
noise rate is considered.

## 5. Item 5: verifiers / reproducibility

Target verifier and `--mutate` pass as recorded above. Independent audit
verifier provided and passes (default and `--mutate`). Both are stdlib only,
deterministic, exact integer arithmetic, no randomness, peak < 1.5 GB, well
under 20 minutes.

## Residual risk / not claimed

- E-FORCE on the short-end remainder remains **OPEN**. The note gives a proved
  obstruction to the limit-form transfer route and exact negative evidence (no
  common zero in the pinned scan), not a closure.
- O3 and gap-map E16 remain **OPEN**. No leaf is upgraded. Milestone 2 is not
  complete.
- The scan range is finite (`q <= 8` / `q <= 7`, `Gmult <= 5`, `d = q`); it is
  evidence only.
- The MID-ID closed formula is used only as a comparison object outside its
  transfer hypothesis; the note does not assert it as an instance identity in
  the remainder.

AUDIT-STATUS: <<Independent audit `o3forceshortendaudit-20261224` (2026-12-24), [x10-o3-forceshortend-506-review.md](x10-o3-forceshortend-506-review.md) §0. Verdicts (target verifier [verify_506_x10_o3_force_shortend.py](verify_506_x10_o3_force_shortend.py) rerun `OK 363522` checks, `--mutate 6/6`; independent audit verifier [verify_506_x10_o3_force_shortend_audit.py](verify_506_x10_o3_force_shortend_audit.py), stdlib only, no shared code, `OK` `A=25918 B=700 C=163092 D=118/0/16824 E=30220 (match=7384 diff=17678 same=5158) F=134952 TOTAL=355000`, `--mutate 5/5`, `11.1` MB peak): overall **PASS with repairs** R-O3FRC-1 (Sec. 3.2 wording: E-ID-BAND applies in the middle block but the MID-ID closed formula is the G-free limit form and is not identified with `E_s` in the remainder) and R-O3FRC-2 (target verifier Block E comment/header corrected to describe the formula-vs-`E_s` comparison; no code/count change). Main claim is correct: remainder is exactly `A=G-k in [1,q-1]`, `q ∤ k`; transfer `G >= s+q+k` fails for every `s>=1`; E-ID-BAND remains a valid instance identity (`0 <= s <= G-q`); the G-free MID-ID/L_s formula differs from actual `E_s` in `17678/22836` checked remainder middle-block evaluations (matches in all `7384` transfer-holding non-remainder checks); no primitive non-orbit common zero in `118` instances / `16824` word tests. O3/E16 remain **OPEN**; no `c=2` closure; no leaf upgraded; milestone 2 not complete; exactly `eps = 1/20`; no new axiom/`sorry`/`admit`.>>
