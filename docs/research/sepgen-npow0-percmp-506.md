# R-SEPG-4 (NPOW0 use): per-comparison bound for every relevant `L` (#506 M2)

Status: **proof-hygiene packaging note (no new theorem, no milestone-2 claim).**
2026-12-30, branch `research/506-s51-sepgen-rsepg4-20261230`, based on
`origin/optimal-noisy`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`, `B = L`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h = L`, common read length `L`). No other noise
rates, no `B > h`, no heterogeneous lengths, no milestone-2 closure.

## Question

NPOW0 ([near-power-proposer-506.md](near-power-proposer-506.md), Theorem NP0)
uses sepgen's per-comparison wrong-minimizer bound: for a read whose true
anchor offset is `r*`, the bad event `Bad_i` is
`Sc_i(r*) >= T0` or `Sc_i(r* + g) <= T0` for some shift `g` with
`D(S,g) >= tau_0(L)`. NPOW0 needs
`Pr[Bad_i] <= 1/(1000 L)` for every `L >= 31`, for every wrong shift with
`D(S,g) >= tau_0(L)`. This is exactly the R-SEPG-4 gap named in
[sepgen-506-review.md](sepgen-506-review.md) and tracked in the v2 list map.

## Explicit constants (all from [sepgen-506.md](sepgen-506.md) §1/§4.3)

| constant | value | meaning |
|---|---:|---|
| `p0` | `29/300 = 0.096666...` | correct-alignment mismatch prob. |
| `lambda` | `14/15` | channel bias factor |
| `lambda^2` | `196/225` | mean-gap coefficient |
| `q1` | `p0 + lambda^2 = 871/900 = 0.967777...` | wrong-position mismatch prob. |
| `tau_0(L)` | `ceil(sqrt(L*ln(4*L+4)/0.4355)) + ceil(ln(8*L)/1.255)` | separation threshold |
| `T_th(L,D)` | `p0*L + lambda^2*D/2` | midpoint threshold |
| `D0(L)` | `tau_0(L)` | binding separation |

Per-comparison Chernoff decomposition (sepgen §4.3, R-SEPG-4 notes):
`p_cmp(L,D) <= exp(-Ec(L,D)) + L*exp(-Ew(L,D))`, where
`Ec(L,D) = L*KL(p0 + lambda^2*D/(2L) || p0)` and `Ew` is the explicit
heterogeneous-Chernoff exponent for `Bin(D,q1)+Bin(L-D,p0)` at `T_th`.

## Bound needed by NPOW0 (exact statement)

For every integer `L >= 2` and every integer `D` with `D >= tau_0(L)` (the
only relevant case is `L >= 31`; `L <= 30` is vacuous because
`tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)`):

`p_cmp(L,D) <= 1/(1000 * L)`.

Consequently, for NPOW0's alignment event,
`Pr[Bad_i] <= (L-? )` is controlled by union over wrong shifts: for one wrong
shift with separation `D >= tau_0(L)`, the wrong-minimizer/correct-threshold
comparison probability is `<= 1/(1000 L)` (up to the same Chernoff
decomposition used by sepgen); NPOW0 states `Pr[Bad_i] <= 1/(1000 L)` for the
per-comparison bound at `D=tau_0` and uses monotonicity/coupling for larger
`D` (see near-power note §5, "Alignment event").

## Status (already proved / packaged)

No gap remains for the stated bound in this scope. The existing proof chain is:

1. **Binding case `D = tau_0(L)`, every `L>=2`** — proved.
   [sepgen-r4-506.md](sepgen-r4-506.md): vacuous `L<=30`; exhaustive finite
   certificate `31<=L<=50000` (`49970` cases, worst `p_cmp*L = 0.000266...` at
   `L=35, D=25`); analytic Bernstein/KL tail for `L>=50000` gives
   `exp(-Ec)+L*exp(-Ew_B) <= 1/(2000 L)+1/(2000 L)`. Verifier
   [verify_506_sepgen_r4.py](verify_506_sepgen_r4.py) (`OK`, `--mutate 4/4`).
2. **Extension to every `D >= D0` (true Chernoff), every `L>=31`** — proved as
   a global-maximum statement, not as Ew monotonicity.
   [sepgen-r4fix-506.md](sepgen-r4fix-506.md) gives the analytic split and
   finite evidence; [sepgen-r4close-506.md](sepgen-r4close-506.md) closes the
   global-maximum argument: Region I (`D <= u0*L`, `u0~0.86397`) is decreasing
   in `D` because both `Ec` and `Ew` increase; Region II is bounded by
   `B(L)=exp(-c1*L)+L*exp(-c2*L) <= 1/L^3 <= exp(-Ec(L,D0))` for `L>=50000`
   and checked for `31<=L<=50000`. Verifier
   [verify_506_sepgen_r4close.py](verify_506_sepgen_r4close.py) (`OK`,
   `1830707` checks, `--mutate 5/5`).
3. **Constants hygiene / row packaging** —
   [506-proof-hygiene-sepgen-constants-506.md](506-proof-hygiene-sepgen-constants-506.md)
   and [bl-proof-hygiene-506.md](bl-proof-hygiene-506.md) record the explicit
   constant table; they do not change the bound.

Independent audit trail: [sepgen-506-review.md](sepgen-506-review.md) (R-SEPG-4
gap recorded), [sepgen-r4-506-review.md](sepgen-r4-506-review.md),
[sepgen-r4-506-fix-audit.md](sepgen-r4-506-fix-audit.md),
[sepgen-r4fix-506-review.md](sepgen-r4fix-506-review.md),
[sepgen-r4close-506-audit.md](sepgen-r4close-506-audit.md).

## What this means for NPOW0

- The NPOW0 citation "numerical beyond `L=2000` (sepgen review R-SEPG-4)" in
  [near-power-proposer-506.md](near-power-proposer-506.md) is stale relative to
  the R-SEPG-4 closure chain: the bound is now proved for every `L>=2` in scope
  by the cited notes/verifiers. This packaging note does **not** edit the
  near-power note; it records the citation/status for the M2 hygiene packet.
- The bound is sufficient for NPOW0's stated use (`D(S,g) >= tau_0(L)`).
- No claim is made that the bound is tight, optimal, or extends to other noise
  rates / other `B`.

## Local verifier

[verify_506_sepgen_npow0_percmp.py](verify_506_sepgen_npow0_percmp.py) is a
small self-contained check (stdlib only). It rechecks:
- explicit constants (`p0,lambda,q1,tau_0` formula);
- vacuity for `L<=30`;
- exhaustive binding-case bound `p_cmp(L,tau_0(L)) <= 1/(1000 L)` for
  `31<=L<=50000` (true Chernoff exponents);
- global-max certificate: packaged verifier exhausts `D>=D0` for `31<=L<=400`
  (compact recheck) and checks `B(L) <= p_cmp(L,D0)` for `31<=L<=50000`; the
  cited `verify_506_sepgen_r4close.py` certifies `31<=L<=2000` all `D` (and
  the same `B(L)`/binding ranges);
- existence of the cited proof-chain files.

It does not replace the cited verifiers; it packages the NPOW0-needed bound.

## Non-claims

- No milestone-2 closure claim.
- No change to NPOW0 / sepgen / leaf labels.
- No claim that `Ew` is monotone in `D` (it is not; the global maximum is the
  proved statement).
- No claim beyond `epsilon=1/20`, `B=L`, `h=L`, common read length `L`.

## Ledger

**Question.** Package the R-SEPG-4 per-comparison bound needed by NPOW0 with
explicit constants and scope, for every relevant `L`.

**Result.** The needed bound is already proved for every relevant `L>=2` in
scope: vacuous for `L<=30`; for `L>=31`, `p_cmp(L,D) <= p_cmp(L,tau_0(L)) <=
1/(1000 L)` for all `D>=tau_0(L)` (binding case by exhaustive+analytic proof;
all-`D` extension by global-maximum proof). Explicit constants and citations
recorded; local verifier rechecks the bound.

**Epistemic class.** Packaging/citation of proved results plus finite
recheck. No new mathematical claim.

**Evidence.** This note; `verify_506_sepgen_npow0_percmp.py`;
`sepgen-r4-506.md` / `verify_506_sepgen_r4.py`; `sepgen-r4close-506.md` /
`verify_506_sepgen_r4close.py`; `near-power-proposer-506.md` Theorem NP0.
