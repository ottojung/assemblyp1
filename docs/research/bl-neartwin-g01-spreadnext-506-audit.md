# Independent audit: B>L near-twin g0=1, k=1 spreadnext R1/near-twin/menu check (506)

Status: independent audit note (not Lean-checked). Session 51, 2026-12-29.
Audited target: `origin/research/506-s51-bl-neartwin-g01-spreadnext-20261229` @ `f1885ff8e64e3938bc95fe64685348dd86d76f25` (target branch / commit as supplied).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, `B > L`, branching allowed,
`n` iid uniform-start oriented reads of common length `L`, estimator gets
neither `h` nor `B`; no closure claim).

## Files audited

- `docs/research/bl-neartwin-g01-spreadnext-506.md`
- `docs/research/verify_506_bl_neartwin_g01_spreadnext.py`

Reference notes checked for consistency:
- [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-narrow-506.md](near-twin-narrow-506.md)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)

## Checklist

1. **Clean window-law / TV / R1 / near-twin-gap / target-violation arithmetic correct?** PASS.
2. **g0>=2 parameter table arithmetic correct?** PASS.
3. **Near-twin is left undecided (not proved/refuted)?** PASS.
4. **No closure claim / no scope drift (`epsilon=1/20` only)?** PASS.
5. **Verifier run and mutation/non-vacuity behavior?** PASS.
6. **`python3 scripts/check-research-docs.py` passes?** PASS.

## Mathematical review

### Regime/constants/scope

Constants match the residual/witness4 notes: `epsilon=1/20`, `lambda=14/15`,
`K = lambda I + (1-lambda)Pi` with entries `57/60` identity and `1/60`
otherwise (consistent with `lambda + (1-lambda)/4 = 57/60`), `C=3x10^14`,
`v5=45472/855`, `c_B=ln 2/(684*v5)`, `kappa=18.08/(C*c_B) ~ 3.163e-9`,
`G0=0.0111*C=3.33e12`, `Q_LC=4.2e-4*C=1.26e11`, `Q_B=2.1e7`. The candidate is
the witness4 two-block family (`L=10^9`, `B=2^20000`, `h=B-1`, `h'=B-3`,
`S=A^(B/2)C^(B/2-1)`, `g=A^(B/2-1)C^(B/2-2)`) in the remaining `g0=1,k=1`
regime `B > G0/(kappa*L)`. No other noise rate is considered.

### Section 2 (explicit clean window-law difference)

For `A^p C^q` with `p,q >= L`, `h=p+q`, the L-window multiset count is
`p-L+1` for `A^L`, `q-L+1` for `C^L`, and one for each mixed `A^r C^{L-r}`,
`C^r A^{L-r}` (`r=1,...,L-1`), total `h`; this is the standard cyclic-window
count for a two-block word. The probability difference coefficients are
checked exactly:

- `A^L`: `((p-L+1)h' - (p-L)h)/(h*h') = (2L-3)/lcm` (using `h'=h-2`, `p=B/2`);
- `C^L`: `((q-L+1)h' - (q-L)h)/(h*h') = (2L-1)/lcm` (using `q=B/2-1`);
- mixed: `1/h - 1/h' = -2/lcm`, with `2(L-1)` mixed windows;
- mass check: `(2L-3) + (2L-1) + 2(L-1)*(-2) = 0`.

So `D = p_S-p_g` is as stated. The L1/TV identity is also correct:
`||D||_1*lcm = (2L-3) + (2L-1) + 2(L-1)*2 = 8L-8`, hence
`TV(p_S,p_g) = (4L-4)/lcm ~ 4L/B^2`.

The Bhattacharyya-coefficient formula is algebraically correct:
`BC(p_S,p_g) = (sqrt((p-L+1)(p-L)) + sqrt((q-L+1)(q-L)) + 2(L-1))/sqrt(h*h')`.

### Section 3 (R1 via A-count projection)

The projection is valid: `N_A(y)` depends only on per-position source letters
under independent K-noise, so the read law pushes forward by `N_A` and data
processing gives `TV(q_S,q_g) >= TV(N_A#q_S, N_A#q_g) >= q_S(E_A)-q_g(E_A)`
for `E_A={N_A >= 0.9L}`.

Hoeffding bounds are correct:
- under `A^L`, mean `0.95L`, `P_A(E_A^c) <= exp(-2*0.05^2*L)=exp(-0.005*L)`;
- under `C^L`, mean `L/60`, so `P_C(E_A)` is negligible and may be dropped in
  a lower bound (conservative);
- under mixed window with `r` A's, mean `mu(r)=r*14/15 + L/60 <= 0.894L` for
  `r <= 0.94L`, hence `P_r(E_A) <= exp(-2*0.006^2*L)=exp(-0.000072*L)`;
  for the at most `0.06L` remaining `r`, use `P_r(E_A) <= 1`.

The mixed-window symmetry used in the note is correct: `A^r C^{L-r}` and
`C^{L-r}A^r` have the same `N_A` distribution (same multiset of source-letter
channel parameters), and the two mixed families are the same `r=1..L-1` index
set in reverse, so
`2*sum_{r=1}^{L-1}(P_{A^rC^{L-r}}(E_A)+P_{C^rA^{L-r}}(E_A)) = 4*sum_{r=1}^{L-1}P_r(E_A)`.

Therefore
`q_S(E_A)-q_g(E_A) >= (1/lcm)((2L-3)(1-exp(-0.005*L)) - 4*(0.06L + o(L))) >= (1/lcm)(1.76L-12)`.
With `L=10^9` this gives `TV(q_S,q_g) >= 1.76L/lcm` and
`D_B(q_S,q_g) >= TV^2/2 >= (1.76L)^2/(2*lcm^2)`, hence
`Gamma = D_B*lcm^2 >= 1.5488*L^2 = 1.5488e18 > G0 = 3.33e12` (factor ~4.65e5).
This proves R1 for the candidate. It does **not** refute near-twin-ness.

### Section 4 (near-twin gap / undecided)

The threshold/order-of-magnitude comparisons are correct:
- near-twin threshold `kappa*L/B^3`: `log2 ~ -59998.34`;
- Lemma S lower bound `lambda^2/(2*lcm^2)`: `log2 ~ -80001.20` (below threshold);
- A-count/TV lower bound gives `D_B >= ~1.55*L^2/lcm^2`: `log2 ~ -79939.57`
  (still below threshold, so it does not rule out near-twin);
- clean-law upper bound by data processing: `D_B(q_S,q_g) <= D_B(p_S,p_g)`;
- exact Decimal small-B check (B=10^6,10^7,10^8, L=1000) gives
  `D_B(p_S,p_g)*B^3/L` close to 1 (1.001006, 0.999200, 0.999020 respectively),
  supporting the asymptotic `D_B(p_S,p_g) ~ L/B^3` (`log2 ~ -59970.10` for the
  candidate), which is a factor `1/kappa ~ 3.16e8` above the near-twin
  threshold.

The note correctly concludes the near-twin inequality is undecided: the current
bounds leave a wide gap (`~2^{-79940} <~ D_B(q_S,q_g) <= ~2^{-59970}` with
threshold `~2^{-59998}` inside that range). The note's parenthetical "factor
about `2^{19942}` over the TV^2 projection bound" is a rough log2 gap
(independent calculation gives `19941.24`); this is harmless as approximate
language and does not affect the undecided conclusion.

### Section 5 (promise-sized n / target and B^4 violation)

Promise/Guard-T arithmetic is correct:
`n >= C*N*(B,L,delta) >= 3*C*c_B*B^4/L` (using `t>=1`), so
`log2(n) >= log2(3*C*c_B) + 4*20000 - log2(10^9) > 80000`.
Guard T fails because `4^L*L` has log2 `2L+log2(L) ~ 2e9+30`, vastly above
`(9/4)*C*c_B*B^3` log2 `~60032`.

Target-form violation is arithmetically correct from the stated proved bounds:
`(1+beta(f_*))*Gamma >= (1+2.1e7)*1.5488e18 >= 3.2525e25`, while
`Q_LC*L = 1.26e20`, ratio ~2.58e5. (The note's displayed intermediate rounding
`2.1e7*1.5488e18 = 3.253e25` is a harmless presentation rounding; the actual
lower bound is slightly larger.)

B^4 violation is correct: `(lcm/B^2)^2 = ((B-1)(B-3)/B^2)^2 = (1-4/B+3/B^2)^2`
is extremely close to 1, so `(1+beta)*(lcm/B^2)^2 >= (1+2.1e7)*(1-4/B)^4 > Q_B`
for the candidate's huge `B`. The verifier checks the stronger exact integer
form `(1+21_000_000)*b4_factor > 21_000_000*b4_den`.

The note correctly labels these as target/certificate violations under the
candidate's proved bounds, not as a closure of the residual.

### Section 6 (g0>=2 parameter table)

The R2 forcing `g0 < sqrt(L/5.5e8)` (hence `g0>=2 => L>2.2e9`) is used
consistently with the residual/witness4 notes. The three table rows were
independently recomputed:

| g0 | L | m | R2 (`g0 < sqrt(L/5.5e8)`) | drift (`L > m*(Q_B*g0^2-4)`) | B marker `G0*g0^2/(kappa*L)` |
|---:|---:|---:|:---:|:---:|---:|
| 2 | 3,000,000,000 | 1 | 2 < 2.3355 | 3e9 > 83,999,996 | ~1.404e12 |
| 2 | 10,000,000,000 | 2 | 2 < 4.264 | 1e10 > 167,999,992 | ~4.211e11 |
| 3 | 10,000,000,000 | 1 | 3 < 4.264 | 1e10 > 188,999,996 | ~9.475e11 |

All arithmetic checks pass. The note's B-marker values are slightly rounded
(`~1.406e12`, `~4.219e11`, `~9.493e11`) but marked approximate and do not
affect any pass/fail condition. The note correctly states these are parameter
checks only (no constructed `C_B` singleton-fibre near-twin pair, no R1/near-
twin/read-law computation for a genomic pair).

### Non-claims / scope

The note explicitly does **not** claim: proof/refutation of the near-twin
inequality for this candidate; a confirmed residual member; proof of the
two-point target in `g0=1,k=1`; closure of the `B>L` residual; closure of
milestone 2; any general lower bound; or a Lean-checked statement. The
near-twin status is stated as undecided in the header, §4, §7, and ledger.
Scope is fixed to `epsilon=1/20`.

## Verifier reproduction

Commands run on the audited commit (this audit branch is based on
`f1885ff8e64e3938bc95fe64685348dd86d76f25`):

- `python3 -I docs/research/verify_506_bl_neartwin_g01_spreadnext.py` -> `OK` (exit 0).
- `python3 -I docs/research/verify_506_bl_neartwin_g01_spreadnext.py --mutate` -> `MUTATION FAIL` (exit 1).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0).

The verifier is deterministic, stdlib-only, and checks the note's main
arithmetic load-bearing claims: constants; D coefficient identities and TV
numerator; A-count Hoeffding tail bounds and R1 lower bound; near-twin/clean-
law/Lemma-S/R1 log2 threshold ordering; clean `D_B(p_S,p_g)*B^3/L ~ 1` by
exact Decimal arithmetic for small `B`; g0>=2 R2/drift/B-marker parameter
checks; Guard-T/promise-size arithmetic; and target/B^4 violation from the
proved bounds. `--mutate` perturbs `kappa` and is caught by the
`ratio < 3.15e8` assertion.

Non-vacuity note: the verifier would catch sign/mass errors in D, wrong
Hoeffding exponents (via the explicit threshold checks), wrong R1/threshold
ordering, a broken clean-law ratio, wrong g0>=2 inequalities, and a missing
target/B^4 violation. It does not independently re-derive the A-count
order-symmetry argument in prose, but that argument is mathematically trivial
and was manually checked.

## Repairs

No mathematical repairs required.

Minor presentation nits (not required for PASS): the log2 gap to the TV^2
projection bound is `~19941.24` (note says "about `2^{19942}`"); the g0>=2
B-marker table values are slightly rounded relative to the exact displayed
constants (all still `~1.4e12/4.2e11/9.5e11` scale). Neither affects any
claimed inequality or the undecided status.

## Verdict

**PASS.**

The audited note's clean window-law difference, TV identity, A-count
Hoeffding/projection R1 lower bound, threshold ordering, clean-D_B small-B
identity, Guard-T/promise arithmetic, target/B^4 violations, and g0>=2
parameter arithmetic are correct. The near-twin inequality is explicitly and
correctly left undecided; no closure claim is made; scope remains locked to
`epsilon=1/20`.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-neartwin-g01-spreadnext-20261229` @
  `f1885ff8e64e3938bc95fe64685348dd86d76f25`.
- Result: PASS (no repairs). Verifier and mutation checks reproduced; clean
  window-law/TV/R1/near-twin-gap/target-violation arithmetic and g0>=2
  parameter table confirmed; near-twin remains undecided; no closure claim;
  scope lock `epsilon=1/20` respected.
- Epistemic class: audit (independent recomputation + verifier reproduction);
  not Lean-checked.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  `epsilon=1/20`; `B>L>=2`; candidate/witness4 structural facts as cited.
- Evidence: `python3 -I docs/research/verify_506_bl_neartwin_g01_spreadnext.py`
  (`OK`); `python3 -I docs/research/verify_506_bl_neartwin_g01_spreadnext.py --mutate`
  (`MUTATION FAIL`, exit 1); `python3 scripts/check-research-docs.py`
  (`research documentation integrity checks passed`); independent Python
  recomputation recorded in this audit session.
- Failed approaches: none (audit packet).
- Recommended next packet: per source note recommendation - sharpen a
  channel-aware noisy `D_B(q_S,q_g)` bound for the two-block family (or prove
  a stronger lower bound) to decide near-twin-ness; for `g0>=2`, construct an
  actual singleton-fibre genomic pair before any read-law distance claim.
- Branch / commit: `research/506-s51-bl-neartwin-g01-spreadnext-audit-20261229` / (this commit)
