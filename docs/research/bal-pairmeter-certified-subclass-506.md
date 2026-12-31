# BAL certified rich-same-pair subclass above the pair-meter variance floor (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass/family + sharp
complement). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed
family in the XREP-RM sense
([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
`P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

`bal-pairmeter-floor-obstruction-506.md` (merged packet, read from commit 25294c679)
gives the variance-floor obstruction and the abstract threshold condition
(i)-(ii) for route-A Lemma-CMB Bernstein certificates. This follow-up makes the
complement explicit: a named, realizable BAL-like subclass/family whose
singleton-pair AA Lemma-CMB certificate is certified above the floor, together
with the sharp opposite-side obstruction on the same family.

## 1. Sources

- `bal-pairmeter-floor-obstruction-506.md` (merged packet, read from commit 25294c679)
  (Proposition VFO, Corollary CT; audit PASS with repairs).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CPU/CMB, Proposition BLB).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [bl-balanced-mapv3-status-506.md](bl-balanced-mapv3-status-506.md) (BAL open
  in the status map).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix
`rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 = log(8192)`,
`p = 2`, `L >= 2`, `m = p*floor((L-1)/p)`, and
`H_floor(L,p) := 18*ln8192 * L / (m*c_B)`.

## 3. The BAL-AC balanced-tail family

**Definition (BAL-AC).** [definition] For integers `w >= 2` and
`1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular word), of even length
`h = 2w`.

**Lemma BAL-AC (realization and pair counts).** [proved finite/structural]
For every `w >= 2` and `1 <= t <= w-1`:

1. `S_{w,t}` is a primitive circular word over `{A,C}` of length `h=2w`.
2. `N_A = N_C = w`, hence `delta_A = p*N_A - h = 0` and `delta_C = 0`
   (single-letter balanced: Lemma M route D is obstructed, as in BAL).
3. The cyclic pair counts are `f_AA = f_CC = t`, `f_AC = f_CA = w-t`; in
   particular the route-A pair `AA` is absent from `P=AC` (`n_AA=0`) and has
   signal `f_AA=t >= 1`, while `delta_AA = p*f_AA = 2t`.
4. The BAL witness has the same meter-relevant counts as this family at
   `w=2500, t=13, h=5000, L=1000` (`f_AA=f_CC=13`, `f_AC=f_CA=2487`,
   `delta_A=delta_C=0`); the witness is a different shuffle realization of the
   same balanced pair-count class.

*Proof.* (1) The word uses both letters and has a unique maximal `A`-run of
length `t+1 >= 2` when `t < w-1`, so no proper circular period exists; when
`t = w-1` it is `A^w C^w`, primitive for `w>=2` because only the identity
rotation preserves the unique `A`-block. (2) Count letters directly:
`t+1 + (w-t-1) = w` A's and `t+1 + (w-t-1) = w` C's. (3) Boundary count:
`A^{t+1}` gives `t` AA adjacencies, `A^{t+1}C^{t+1}` gives one AC,
`C^{t+1}` gives `t` CC, `C^{t+1}(AC)^{w-t-1}` gives one CA, `(AC)^{w-t-1}`
gives `w-t-1` AC and `w-t-2` CA internally, and the final C wraps to the
initial A giving one CA; total `f_AA=t, f_CC=t, f_AC=1+(w-t-1)=w-t,
f_CA=1+(w-t-2)+1=w-t`, summing to `2w=h`. (4) is the BAL witness pair-count
table [numerical, bal-meter]. QED.

## 4. Certified subclass and sharp complement

**Proposition BAL-CERT (certified rich-same-pair BAL-AC subclass).** [proved
algebra + finite arithmetic] Let `S_{w,t}` be as above, with
`L>=2, p=2, m=p*floor((L-1)/p), h=2w`.

(A) *Sharp obstruction side (imported VFO/BLB, same family).* The singleton-AA
Lemma-CMB Bernstein certificate fails if `h < H_floor(L,p)`. Independently of
the floor, the leading signal term fails the budget unless
`t = f_AA >= sqrt(54*rho^2*ln8192 / c_B) * sqrt(L/m)`, which is `5335.24...`
for `L=1000,m=998` (integer `t >= 5336`); the full certificate also needs the
floor condition.

(B) *Certified rich-same-pair subclass.* Assume the floor has half-budget
margin `h >= 2*H_floor(L,p)`. Then the available Lemma-CMB budget after the
variance floor is
`D(h,L,p) := c_B*h^4/(L*ln8192) - 18*h^3/m >= c_B*h^4/(2*L*ln8192) > 0`.
The singleton-AA Lemma-CMB certificate (condition (ii) of Corollary CT for
`Q={AA}`, `f_Q=t`, `V2=rho^2`) holds whenever
`54*rho^2*h^4/(m*t^2) + 2*(R^2+1)*h^2/t <= D(h,L,p)`.
In particular it holds under the explicit sufficient split
`t >= t_sig(L,p) := ceil(sqrt(216*rho^2*L*ln8192/(m*c_B)))` and
`t >= t_rng(h,L,p) := 8*(R^2+1)*L*ln8192/(c_B*h^2)`.
For `L=1000,p=2,m=998` this gives `t_sig = 10671` and `t_rng < 1` whenever
`h >= 2*H_floor` (indeed `t_rng <= 2.75e-5` at `h=2*H_floor`), so every
`S_{w,t}` with `h=2w >= 17,064,756` and `10671 <= t <= w-1` is certified.

(C) *Concrete certified witness.* For `L=1000,p=2,m=998,h=10^7,w=5*10^6,t=13927`,
one has `h >= H_floor` and
`Bpair({AA}) = 190,474,788,448,852,740,000 <= 190,476,190,476,190,476,190 = c_B*h^4/L`
(a margin of `1,402,027,337,736,190` reads, i.e. `7.36e-6` relative).

*Proof.* (A) is VFO plus the BLB leading-term bound with `V2({AA})=rho^2`.
(B) Under `h >= 2*H_floor`, `18*h^3/m <= c_B*h^4/(2*L*ln8192)`, giving the
stated lower bound on `D`. The sufficient split uses
`54*rho^2*h^4/(m*t^2) <= D/2` and `2*(R^2+1)*h^2/t <= D/2`, with the displayed
`D/2` lower bound; the `h^4` cancels in the signal condition. The range bound
uses `D >= c_B*h^4/(2*L*ln8192)`. (C) is direct finite arithmetic (verifier
block C). QED.

## 5. What this does not show

- No closure of BAL, no new XREP-RM branch, no change to `c_RM` or any open
  label.
- No claim that the certified subclass exhausts BAL-like instances above the
  floor; it is one explicit sufficient family.
- No claim that no statistic can read small-`t` or below-floor BAL instances.
- No claim about route D, larger alphabets, or non-BAL families.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_certified_subclass.py](verify_506_bal_pairmeter_certified_subclass.py)
(stdlib, `python3 -I`). It checks: [A] constants and `H_floor`; [B]
BAL-AC realization/count identities for the construction and reference
parameters; [C] obstruction side (BAL witness fails floor/signal) and certified
side (explicit threshold and concrete witness pass, with margin); [D] the
signal/range split algebra; [L] local links. `--mutate` makes one block fail and
exits 1.

## 7. Ledger

- Question: give one explicit certified BAL subclass/family or sharp
  obstruction, explicit, for the BAL pair meter in XREP-RM / BL-balanced
  residual (#506 M2).
- Result: the explicit BAL-AC balanced-tail family `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}`
  (`h=2w`, `delta_A=delta_C=0`, `f_AA=f_CC=t`) is primitive/realizable and
  splits sharply: below `H_floor` or below the signal threshold the singleton-AA
  Lemma-CMB certificate is obstructed (VFO/BLB), while above the half-floor
  margin `h >= 2*H_floor` the explicit rich-same-pair condition
  `t >= 10671` (for `L=1000,p=2`) certifies the AA Bernstein route-A certificate;
  a concrete certified witness is `(L,h,t)=(1000,10^7,13927)`.
- Epistemic class: proved algebraic/structural identities and finite numerical
  instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB/VFO/CT/BLB.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_certified_subclass.py`.
- Failed approaches: none (certification/obstruction split note; no closure
  attempted).
- Recommended next packet: a non-Bernstein or non-pair-indicator statistic for
  below-floor / small-signal BAL instances with an explicit budget comparison.
