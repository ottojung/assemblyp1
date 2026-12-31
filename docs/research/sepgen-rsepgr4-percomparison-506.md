# R-SEPG-4 hygiene: sepgen per-comparison bound for every `L` (#506 M2)

Status: **proof-hygiene packaging note (no new theorem, no milestone-2 claim).**
2026-12-31, based on `origin/optimal-noisy`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`, `B = L`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h = L`, common read length `L`). No other noise
rates, no `B > h`, no heterogeneous lengths, no milestone-2 closure.

## 1. Exact R-SEPG-4 gap (identified)

[sepgen-506-review.md](sepgen-506-review.md) recorded R-SEPG-4 for
[sepgen-506.md](sepgen-506.md) §4.3:

1. The note claimed D-monotonicity was "checked on the verifier grid", but the
   target verifier checked only `D = tau_0(L)`.
2. The per-comparison bound was checked on `L = 31..2000` and a sparse grid to
   `10^12`, not proved for every relevant `L`.

The bound is needed by sepgen's Theorem 4.1 and is used downstream by NPOW0
([near-power-proposer-506.md](near-power-proposer-506.md), Theorem NP0): for a
read whose true anchor offset is `r*`, a wrong shift `g != 0` with
`D(S,g) >= tau_0(L)` must satisfy
`Pr[Sc_i(r*) >= T_th or Sc_i(r*+g) <= T_th] <= 1/(1000 L)`.
The gap is therefore: prove (or fail closed on) this per-comparison bound for
every integer `L >= 2` in scope and every relevant separation `D >= tau_0(L)`.

## 2. Explicit constants / objects

| symbol | value | role |
|---|---:|---|
| `p0` | `29/300` | correct-alignment mismatch probability |
| `lambda` | `14/15` | channel bias factor |
| `lambda^2` | `196/225` | mean-gap coefficient |
| `q1` | `p0 + lambda^2 = 871/900` | wrong-position mismatch probability |
| `tau_0(L)` | `ceil(sqrt(L*ln(4L+4)/0.4355)) + ceil(ln(8L)/1.255)` | separation threshold |
| `T_th(L,D)` | `p0*L + lambda^2*D/2` | midpoint threshold |
| `D0(L)` | `tau_0(L)` | binding separation |

Chernoff decomposition (sepgen §4.3):
`p_cmp(L,D) <= exp(-Ec(L,D)) + L*exp(-Ew(L,D))`, where
`Ec(L,D) = L*KL(p0 + lambda^2*D/(2L) || p0)` and `Ew(L,D)` is the true
heterogeneous Chernoff exponent for `X_D + Y_{L-D}` at `T_th`,
`X_D ~ Bin(D,q1)`, `Y_{L-D} ~ Bin(L-D,p0)`, independent given the alignment.

## 3. Proved bound (every `L>=2` in scope)

**Proposition (R-SEPG-4 per-comparison bound).** For every integer `L >= 2`
and every integer `D` with `tau_0(L) <= D <= L` (equivalently, every wrong
shift with separation `D(S,g) >= tau_0(L)`), 
`p_cmp(L,D) <= 1/(1000*L)`.
For `2 <= L <= 30` this is vacuous because `tau_0(L) > 3L^2/(4(L-1)) >=
max_{|S|=L} min_{s!=0} D(S,s)`.

*Proof status (cited, not re-proved here).* The gap is closed by the existing
proof chain:

- **Vacuity, `L<=30`.** Finite boundary check: `tau_0(30)=24 > 2700/116` and
  `tau_0(31)=24 < 2883/120`; averaging gives `min_{s!=0} D(S,s) <=
  3L^2/(4(L-1)) < tau_0(L)`. ([sepgen-r4-506.md](sepgen-r4-506.md) §2.)
- **Binding case `D=D0=tau_0(L)`, every `L>=31`.** Proved by exhaustive finite
  certificate `31 <= L <= 50000` (49970 cases, worst `p_cmp*L = 0.000266...` at
  `L=35,D=25`, true Chernoff exponents) plus analytic KL/Bernstein tail for
  `L>=50000` (`Ec >= 2.14*ln(4L+4)`, `Ew_B >= 2.434*ln(4L+4)`, hence
  `exp(-Ec)+L*exp(-Ew_B) <= 1/(2000L)+1/(2000L)`).
  ([sepgen-r4-506.md](sepgen-r4-506.md); verifier
  [verify_506_sepgen_r4.py](verify_506_sepgen_r4.py), `--mutate 4/4`.)
- **Extension to all `D >= D0`, every `L>=31` (true Chernoff).** Proved as a
  global-maximum statement, not as Ew monotonicity.
  `Ec` is strictly increasing in `D`. `Ew(L,D)=L*F(D/L)` rises on
  `[0,u0*L]` and falls on `[u0*L,L]`, `u0=0.86397` (R-SEPG-4 close). Region I
  (`D0<=D<=u0*L`): both `exp(-Ec)` and `L*exp(-Ew)` are non-increasing, so
  `p_cmp(L,D) <= p_cmp(L,D0)`. Region II (`u0*L<=D<=L`):
  `p_cmp(L,D) <= B(L) := exp(-Ec(L,u0*L)) + L*exp(-Ew(L,L)) = exp(-c1*L) +
  L*exp(-c2*L)`, `c1=KL(p0+lambda^2*u0/2||p0)=0.466988...`,
  `c2=F(1)=0.594081...`; `c1*L >= 3*ln L + ln 2` and `c2*L >= 4*ln L + ln 2`
  for `L>=31`, so `B(L) <= 1/L^3`; and `1/L^3 <= exp(-Ec(L,D0)) <=
  p_cmp(L,D0)` for `L>=50000` by the Taylor/D0 envelope, while
  `B(L) <= p_cmp(L,D0)` is finite-checked for `31<=L<=50000`.
  ([sepgen-r4close-506.md](sepgen-r4close-506.md); verifier
  [verify_506_sepgen_r4close.py](verify_506_sepgen_r4close.py), `--mutate 5/5`.)

Therefore the R-SEPG-4 gap is closed for the bound needed by sepgen and NPOW0:
for every relevant `L>=2` and every `D>=tau_0(L)`, `p_cmp(L,D) <= 1/(1000*L)`.

## 4. What remains unproved / fail-closed

- `Ew(L,D)` is **not** monotone in `D` (maximum near `D/L ~ 0.864`); the proved
  statement is the global maximum of `p_cmp`, not monotonicity of `Ew`.
- The large-`L` global-maximum argument uses analytic inequalities plus finite
  certificates (`31<=L<=50000` for `B(L)<=p_cmp(L,D0)` and the binding value;
  exhaustive `D` for `31<=L<=2000` in r4close). No fully closed-form proof
  without finite support is claimed here.
- This does **not** prove raw completeness at `tau_*` or below `tau_0`, does
  **not** close NPOW0 as a whole, and does **not** close milestone 2.
- No other noise rate, no `B>h`, no heterogeneous lengths.

## 5. Local verifier

[verify_506_sepgen_rsepgr4_percomparison.py](verify_506_sepgen_rsepgr4_percomparison.py)
(stdlib only) rechecks the explicit quantitative claims made here:
constants; vacuity for `L<=30`; exhaustive binding bound
`p_cmp(L,tau_0(L)) <= 1/(1000*L)` for `31<=L<=50000`; global max-at-`D0`
exhaustive in `D` for `31<=L<=400`; Region-II certificate
`B(L) <= p_cmp(L,D0)` for `31<=L<=50000`; analytic coefficients
`c1,c2,u0` and the linear inequalities at `L=31`/`L=50000`; and presence of
the cited proof-chain files. It does not replace the cited verifiers.

## Ledger

**Question.** Identify the exact R-SEPG-4 gap: is sepgen's per-comparison
wrong-minimizer bound stated/proved for every relevant `L>=2` and every
`D>=tau_0(L)` as needed by NPOW0 / the map?

**Result.** The gap is identified (D-monotonicity claim over-reached the
target verifier; bound was not proved for every `L`). It is closed by the
existing proof chain: vacuous `L<=30`; binding `D=D0` proved for every
`L>=31` (exhaustive `31..50000` + analytic tail `L>=50000`); all-`D>=D0`
extension proved for every `L>=31` by the true-Chernoff global-maximum split
(Region I monotone, Region II bounded by `B(L) <= 1/L^3 <= p_cmp(L,D0)`).
Explicit constants are recorded above.

**Epistemic class.** Proof-hygiene packaging of proved/certified results plus a
local finite recheck. No new mathematical claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L`; `h=L`; common read length `L`; sepgen
definitions of `p0,lambda,q1,tau_0,T_th`.

**Evidence.** This note;
[verify_506_sepgen_rsepgr4_percomparison.py](verify_506_sepgen_rsepgr4_percomparison.py);
[sepgen-506-review.md](sepgen-506-review.md) (R-SEPG-4);
[sepgen-r4-506.md](sepgen-r4-506.md) / [verify_506_sepgen_r4.py](verify_506_sepgen_r4.py);
[sepgen-r4close-506.md](sepgen-r4close-506.md) / [verify_506_sepgen_r4close.py](verify_506_sepgen_r4close.py);
[sepgen-npow0-percmp-506.md](sepgen-npow0-percmp-506.md).

**Failed approaches.** N/A (hygiene packaging of an already-closed gap).

**Recommended next packet.** If needed, a separate integration packet may
update stale "numerical beyond L=2000 / R-SEPG-4 open" citations in downstream
notes; do not claim M2 closure.
