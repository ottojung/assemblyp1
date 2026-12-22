# Independent audit of the O2 weight-clause note (`x10-o2-weightI-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-22, branch
`research/506-s50-o2weightIaudit-20261222`, based on
`origin/research/506-s50-o2weightI-20261222` at `7cb73b7c` with
`origin/optimal-noisy` (`bf5d1131`) merged in. The auditor wrote neither the
audited note nor its verifier. The audited objects are
`docs/research/x10-o2-weightI-506.md` and
`docs/research/verify_506_x10_o2_weightI.py`; the audited verifier is
unchanged. The repairs below are applied to the note and to the `O2` entry of
the gap map on this audit branch only. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on `R2_open`,
`(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`, `O2`, `E13`
and milestone 2 remain open; no leaf is upgraded.**

Read first in the accepted/repaired state on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock); the `O2` and `E13` entries of
[m2-gap-map-506.md](m2-gap-map-506.md) with all their `AUDIT-STATUS`
paragraphs; [x10-o2-selrule-506.md](x10-o2-selrule-506.md) with
[x10-o2-selrule-506-review.md](x10-o2-selrule-506-review.md) (`R-O2SR-1..10`);
[x10-o2-supclose-506.md](x10-o2-supclose-506.md) with
[x10-o2-supclose-506-review.md](x10-o2-supclose-506-review.md)
(`R-O2SC-1..10`); [x10-o2-uniform-506.md](x10-o2-uniform-506.md) with
[x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md) (`R-O2U-1..7`);
[x10-o2-support-506.md](x10-o2-support-506.md) with
[x10-o2-support-506-review.md](x10-o2-support-506-review.md)
(`R-O2SU-1..7`); [x10-o2-fluct-506.md](x10-o2-fluct-506.md) with
[x10-o2-fluct-506-review.md](x10-o2-fluct-506-review.md) (`R-O2FL-1..6`);
[x10-o2-mid-506.md](x10-o2-mid-506.md) with
[x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) (`R-O2M-1..7`);
[r2-sup3-506.md](r2-sup3-506.md) with
[r2-sup3-audit-506.md](r2-sup3-audit-506.md) and
[r2-sup3-reaudit-506.md](r2-sup3-reaudit-506.md) (`R1-R14`);
[r2-open-506.md](r2-open-506.md) with
[r2-open-audit-506.md](r2-open-audit-506.md) (`R1-R4`); and the earlier `O2`
notes with their reviews.

Companion verifier written for this audit (no code shared with the audited
verifier): [verify_506_x10_o2_weightI_audit.py](verify_506_x10_o2_weightI_audit.py)
(standard library only; exact `int`/`Fraction`; logarithms from an alternating
`ln(1+t)` series with `ln 2 = sum_{k>=1} 1/(k 2^k)`, not the audited `atanh`
series; `sqrt(A) + c sqrt(B)` against `D` decided exactly by squaring; no
floating point in any decision; no randomness; every block fatal; `814`
checks pinned; a `17`-mutation black-box matrix on the audited verifier, `15`
killed and `2` documented survivors, and exact full-line parsing of `(I)`).
It runs in about `27` s at under `40` MB peak.

## 0. Verdicts

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The weight clause `(I)`: exact statement, proof line by line with exact constants, or the exact obstruction at the tightest instance | **PASS with repairs.** `(I)` is stated verbatim as in `r2-sup3` §9.1 (exact full-line match), `(I_tri) => (I_pair)` is correct, the extremal reduction is correct, and the two obstructions (cap band with exact minimizer, reference scale) are proved with exact constants and exact brackets. The non-strict display is not the strict form Lemma 6.5 needs, and Corollary 2.4 was stated with `>=`. | R-O2WI-1 |
| 2 | What it gives for the `O2` leaf if proved: check exactly | **PASS with repair.** The delivered answer was `Not applicable`; the exact conditional consequence is Theorem 7.2 (exact `m`, `h`, weight error `0`), which still does not close `O2` without the support half on `R2_open` and uniform `(DET)`/`(MAR)`. | R-O2WI-3 |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with your own code | **PASS.** The packet verifier reruns `OK: 407 exact checks passed` in about `1.4` s; my independent code reproduces `Kguard`, `cap` and `hmin` pins, the whole `176`-value band, the pin `1.2567 < R(551,662) < 1.2568`, the boundary `R(576,692) < 0.9308`, `n`, `n_b`, `x`, `U` and `m_ref(400,480) = 1891060164`, `C_m < 13680`, `(2/13680)(6/5) = 1/5700`, `(1/5700) 400^2 ln(1920000) > 406`, `R(400,480) in (185.14,185.15)` at `m_ref`, and the support `19.5` consistency. | -- |
| 4 | Imports: every imported statement at its audited scope, in repaired form; no claim removed by an earlier audit reintroduced | **PASS with repair.** `(I)`, the `R2` envelope, `K <= Kguard`, `Bcap_eff >= h`, `m <= 60 L Kguard`, `M_G <= h` and `eps_C = eps_A = 1/1000` are imported at the repaired `r2-sup3` scope; `R-O2SU-4`'s narrowed reference-scale wording is respected; the support Theorem 6.1 is used at its audited scope; `r2-open` Theorem 2.2 is imported audited. The only reintroduced form is the `M_G = h` equality, removed as an attained value by `R-O2U-7`. | R-O2WI-2 |
| 5 | The failed approaches are recorded, not used | **PASS.** The ledger records that none is retried and lists two not attempted; the sub-read obstruction, the fixed-point contraction, the `Q_s` route and the withdrawn `s^2 K_1`/`kappa = KL_1` forms are not used. | -- |
| 6 | Scope: `O2` `OPEN`, `E13` `OPEN`, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS.** The note keeps `O2`, `E13`, `X8'`, `(SUP')`, `(P-complete)`, `(P-sound)` and milestone 2 `OPEN`; the channel constants are `19/20` and `1/60` (exactly `epsilon = 1/20`); the branch touches only three documentation files; no `axiom`, `sorry` or `admit` appears. | -- |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations including statement-level ones | **PASS with observations.** `CHECKS == 407` is asserted, every block failure is fatal, all numerical decisions are exact `Fraction`/`int`, and the checks are non-vacuous. Block G is whitespace-normalized **substring** matching of four fragments, and two statement-level black-box mutations survive it (the `(I_pair)`/`(I_tri)` label swap and a `(I_tri)` threshold change in `r2-sup3`); the exact full-line parsing of the audit verifier rejects both. The delivered mutation block tests the sensitivity of `pinned_551` to changed parameters rather than mutating end-to-end inputs. My `17` further mutations: `15` killed, `2` survivors as documented. | -- |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS.** The delivered Progress paragraph is labelled `UNAUDITED`, every number in it recomputes (`407` checks, `(551,662)`, `(1.2567,1.2568)`, `0.9308`, `C_m < 13680`, `1/5700`, `406`, `1891060164`, `(185.14,185.15)`), it keeps `O2` `OPEN` and upgrades no label. The `AUDIT-STATUS` quote is added by this audit. | -- |

No item FAILs. The repairs are listed in §9 and are applied in
[x10-o2-weightI-506.md](x10-o2-weightI-506.md) with dated notes. The note's
own `O2`, `E13`, `X8'`, `(SUP')`, `(P-complete)` and `(P-sound)` labels stay
`OPEN`.

## 1. The weight clause `(I)`

**Statement.** I compared the complete `(I_pair)` and `(I_tri)` lines,
whitespace-normalized, against [r2-sup3-506.md](r2-sup3-506.md) §9.1: they are
identical, and they are the expected expressions

```
(I_pair) sqrt(ln(4h/eps_C)/(2m)) + (15/14) sqrt(ln(4hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)
(I_tri)  sqrt(ln(4h/eps_C)/(2m)) + 3 (15/14) sqrt(ln(8hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)
```

with `eps_C = eps_A = 1/1000` at the audited boundary (`r2-sup3` §9.2). The
`(I)` of Theorem 7.2 is per block, uses `J_min = m M_G/(2h)`, and is
conditional on `Bcap_eff >= h`; the note states this.

**Lemma 2.1.** `(I_tri) => (I_pair)` is correct: the first terms and the
right-hand sides coincide, and `3 sqrt(ln(8hL/eps_A)) >= sqrt(ln(4hL/eps_A))`
because `9 ln(8hL/eps_A) >= ln(4hL/eps_A)` for positive logarithms with
`8hL >= 4hL`. The claim `(I) <=> (I_tri)` follows.

**Lemma 2.2.** The ratio `(t_C + 3 t_T)/Delta_round` is `m^{-1/2}`-times a
sum, `M_G^{-1/2}` in the second term, and multiplied by `2hBcap_eff`; it is
decreasing in `m` and `M_G` and increasing in `Bcap_eff`. With
`m <= 60 L Kguard`, `M_G <= h`, `Bcap_eff >= h` this gives the lower bound
`R(L,h)` of Definition 2.3, which I confirmed is exactly the `(I_tri)` left
side times `2h^2` at the extremal values (`4h/eps_C = 4000h`,
`8hL/eps_A = 8000hL`, `3*15/14 = 45/14`, `h/(m M_G) = 1/m`). The delivered
"with equality at ... `M_G = h`" is narrowed by R-O2WI-2: `M_G = h` is an
envelope bound, not an admitted parameter (`R-O2U-7`).

**Lemma 2.5.** `R` is strictly increasing in `h` (both logarithms increase,
the factor `2h^2` increases, and all terms are positive). I also certified the
difference at all `176` band points by exact interval arithmetic.

**The cap band (Theorems 3.1-3.2, Proposition 3.3).** For every
`400 <= L <= 575`, `hmin(L) = ceil(6L/5)` is in `R2` (checked exactly as
`hmin^2 3136^L < 3307^L L^2`), so by Lemma 2.5 it suffices to test `hmin(L)`.
My exact decision (rational log brackets, exact square comparison) gives
`R(L,hmin(L)) > 1` for all `176` values, `R(551,662) > 1.2567` and
`< 1.2568`, `R(L,hmin(L)) > 1.2568` for every other `L`, and
`R(576,692) < 0.9308`. Since `R` increases in `h`, each `L` has its minimum at
`hmin(L)`, and since `R(551,662) < 1.2568` is below every other minimum, the
tightest band value is at `(551,662)`. The remark that the band is not a band
in `h` globally is correct: `R -> infinity` as `h -> infinity` at fixed `L`.

**The reference scale (Lemma 4.1, Lemma 4.2, Theorem 4.3, Proposition 4.4,
Remark 4.5).** At `u = 3`, `B = h`, `n = 30000 B^4 u/L`:

* `n = 225 h^4`, `n_b = floor(n/4)`, `U = floor((n_b L/192)^{1/4})`; at
  `L = 400`, `h = 480`: `n = 11943936000000`, `n_b = 2985984000000`,
  `x = 6220800000000`, `1579^4 <= x < 1580^4`, `m_raw = 1891060164 < cap`.
* `n_b <= 22500 h^4/L` and `n_b >= 22500 h^4/L - 1 >= 15000 h^4/L` (as
  `7500 h^4/L >= 1`), hence `x >= 78 h^4 >= 16`, `U >= x^{1/4}/2`, and
  `m_ref <= 2 n_b^{3/4} (192/L)^{1/4} <= C_m h^3/L` with
  `C_m^4 = 16*22500^3*192`, i.e. `C_m = 13677.04... < 13680`.
* `2 h^4 ln(4000h)/m_ref >= (2/C_m) h L ln(4000h)`
  `>= (2/13680)(6/5) L^2 ln(4800L) = (1/5700) L^2 ln(4800L)`, and
  `(1/5700) 400^2 ln(1920000) = 406.114... > 406`, increasing in `L`.
* The exact instance `R(400,480)` at `m_ref = 1891060164`, `M_G = 480`,
  `Bcap_eff = 480` is `185.148...`, inside `(185.14,185.15)`.
* The support consistency at `L = 400`, `h = 800`, `m = cap`: the mass-only
  squared ratio is `19.5031...` in `(19.50,19.51)`, matching the audited
  `19.5` of [x10-o2-support-506.md](x10-o2-support-506.md) Theorem 6.1; the
  full `R(400,800)` is `28.558... > 28`.

The one imprecision is R-O2WI-4: the displayed `t_C^2/Delta_round^2 =` is the
value at `Bcap_eff = h`; for `Bcap_eff >= h` it is `>=` (the mass term does
not depend on `M_G`).

## 2. What it gives for the `O2` leaf if proved

If `(I)` held at a parameter, Theorem 7.2 (with support recovery from
Lemma 5.2 directly) would return the exact `(A_S, m)`, hence `h = sum m` and
exact weights `m/h`, satisfying the `(SUP')` weight clause with error `0`, in
`O(nL)` with probability `>= 1 - 2^-u`. It would still be conditional on the
guard, `(DET)`, `(MAR)` and the support step, so it would not upgrade `O2` or
`E13` by itself: on `R2_open` the support half is open, and `(DET)`/`(MAR)`
are not uniform (Remark 7.1a). The delivered row said only `Not applicable`;
R-O2WI-3 states this exactly. As delivered, `(I)` is not proved and the
obstructions give nothing positive for the leaf.

## 3. Exact computations

The packet verifier reruns `407` checks. My verifier independently recomputes
the pins and all decisions listed in §0 item 3 with a different logarithm
series and an exact square comparison, and it certifies the `h`-monotonicity
at every band point and the `m`/`M_G`/`Bcap_eff` monotonicity at the pin by
exact interval differences. All agree.

## 4. Imports

* `(I)` statement, `Delta_round`, `J_min = m M_G/(2h)`, the `m`-guard
  consequence: [r2-sup3-506.md](r2-sup3-506.md) Theorem 7.2, §9.1, repaired
  `R1-R14`; used at that scope.
* `R2 = {ceil(6L/5) <= h < K}`, `K = ceil(L sqrt(V^L))`, `V = 3307/3136`,
  `K <= Kguard`, `Bcap_eff = min(Bcap, Kguard)`, `Bcap_eff >= h`,
  `m <= 60 L Kguard`, `M_G <= h`, `eps_C = eps_A = 1/1000`:
  [r2-sup3-506.md](r2-sup3-506.md) §1.1, §4.3-4.4, §9.2; repaired `R2`,
  `R3`, `R6`, `R8`. The note respects `R-O2SU-4`'s narrowed reference-scale
  wording ("the scale at which the tier cap is `B`", not "the smallest
  scale").
* Theorem 6.1 of [x10-o2-support-506.md](x10-o2-support-506.md) is used only
  for the `19.5` consistency, at its audited scope (`R-O2SU-1..7`; item 4 of
  that review is `PASS` with no repair).
* `A^{h-1}C in C_506 cap R2_open` for every `h in R2`:
  [r2-open-506.md](r2-open-506.md) Theorem 2.2, audited `R1-R4`.

The single reintroduced form is the attained `M_G = h` (R-O2WI-2), removed as
an attained value by `R-O2U-7`.

## 5. Failed approaches

The ledger records that no recorded failed approach is retried and lists two
directions not attempted (sharpening the same constants inside the obstructed
region; extending the cap band past `L = 575` at `hmin(L)`, which Proposition
3.3 shows must fail). I checked that the note does not use the withdrawn
`kappa(W) = KL_1(s)`, `chi2 = K_1 s^2` for a general mixture, the attained
`s = 1/h`, the unconditional `(DET)` probability, or the uncapped `(I)`
evaluation. Correct.

## 6. Scope

The note and the gap map keep `O2` and `E13` `OPEN`; no leaf is upgraded; milestone 2 is not claimed; the noise rate is exactly `epsilon = 1/20` (`K(a,a) = 19/20`, `K(a,b) = 1/60`); no `axiom`, `sorry` or `admit` appears in the note or the verifier, and the branch touches no Lean file.

## 7. The verifier

* The count is pinned: `assert CHECKS == 407`.
* Every block is fatal (`ok` asserts; no exception handler).
* Decisions are exact `Fraction`/`int` with rational `ln` brackets and exact `sqrt` bracket directions; no floating point and no randomness.
* It is non-vacuous: it reads the real documents and decides real inequalities.
* **Observation (substring parsing).** Block G checks that four fragments occur in the whitespace-normalized documents. It does not parse the full statements. Two statement-level mutations survive it: swapping the `(I_pair)`/`(I_tri)` labels in the note, and changing the `(I_tri)` threshold to `1/(4hBcap_eff)` in `r2-sup3` (the string `1/(2hBcap_eff)` occurs elsewhere). The exact full-line comparison in my block C rejects both. This is a fidelity cross-check, not a numerical decision, so I record it rather than repair the note (whose §6 says "fragments").
* **Observation (mutation block).** The delivered block F calls `pinned_551` with changed parameters and checks that the pin fails; these are sensitivity tests of the pin, not mutations of the verifier's own inputs.
* **My black-box matrix (`17` mutations).** Killed (`15`): cap multiplier `60 -> 61`; `Kguard` exponent; `hmin` ceil; `n_b` block divisor; triple factor `3 -> 2`; `M_G h -> h+1`; `Bcap h -> h-1`; shortened band range; `t_C` log factor `4h -> 2h`; boundary instance `576,692 -> 575,690`; `m_ref` instance `480 -> 481`; `atanh` remainder dropped; `PREC` reduced; `r2-sup3` log argument `eps_A -> eps_B`; note drops the factor `3`. Survivors (`2`, documented): the label swap and the `(I_tri)` threshold change above.

## 8. The gap-map update

The delivered paragraph is the `O2` Progress item of 2026-12-22: labelled `UNAUDITED`, it summarises only proved or computed-exact statements, keeps `O2` `OPEN`, and upgrades no label. Its verifier count (`407`), the pins `(551,662)`, `(1.2567,1.2568)`, `0.9308`, `C_m < 13680`, `1/5700`, `406`, `1891060164` and `(185.14,185.15)` all recompute. This audit adds the `AUDIT-STATUS` quote after it; `E13`'s label and `STATUS` are unchanged.

## 9. Repairs (R-O2WI-1..4)

| Repair | Location | Change |
|---|---|---|
| R-O2WI-1 | [x10-o2-weightI-506.md](x10-o2-weightI-506.md) §1.2, Corollary 2.4 | The displayed `(I)` is non-strict (as in `r2-sup3` §9.1) while Lemma 6.5 and Theorem 7.2 need `Delta < 1/(2hBcap_eff)`; the rounding sentence is read under the strict form `(I^<)`, and Corollary 2.4 is narrowed to `R > 1` for the display (with `R >= 1` for `(I^<)`). |
| R-O2WI-2 | Lemma 2.2, proof | "With equality at ... `M_G = h`" is narrowed to the infimum over the envelope; `M_G = h` is not asserted admissible (`R-O2U-7`). |
| R-O2WI-3 | §0 row 2 | `Not applicable` replaced by the exact conditional consequence of Theorem 7.2 and what it would still miss (`R2_open` support, uniform `(DET)`/`(MAR)`). |
| R-O2WI-4 | Theorem 4.3 display, proof | `t_C^2/Delta_round^2 = 2h^4 ln(4000h)/m_ref` is an inequality for `Bcap_eff >= h` (equality at `Bcap_eff = h`). |

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2WI-1..4 (applied on this audit branch); `O2` stays `OPEN`, no leaf is upgraded, and milestone 2 is not claimed complete.**
