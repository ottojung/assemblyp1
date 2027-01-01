# h=L spread near-periodic: D-regime structure / large-D route boundary (hL3) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-01, written
against `origin/optimal-noisy` (packet branch
`research-506-m2-spread-nearperiodic-hL3`). It is one concrete follow-up step
to `spread-nearperiodic-hL2-506.md` (residue/defect + FFT all-lag mismatch-count
routine; commit `bd7d74fb6`, merged on local `optimal-noisy` history but not
present in this `origin/optimal-noisy` worktree snapshot). The hL2 facts used
here are restated where needed. No merged note is edited, no leaf label is
changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (exact arithmetic on stated instances), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL3.py](verify_506_spread_nearperiodic_hL3.py)
(stdlib only; `python3 -I`; exact integer comparisons).

## Question (packet)

Extend hL2 by one concrete step: give a fast explicit small-case/structure check
showing when the residue/defect O(L log L) route applies vs when D is large, or
a fail-closed obstruction for the remaining large-D case. No closure claim.

## Setup (inherited from hL2)

Alphabet `Sigma`, `|Sigma|=q` (DNA `q=4`), circular strings `S,Y in Sigma^L`.
For a chosen background letter `a`, `P_a(S) := {j : S_j != a}`,
`D_a(S) := |P_a(S)|`. Best-background (minimum-defect) choice:

```
D_eff(S) := min_{a in Sigma} D_a(S),   a*(S) in argmin_a D_a(S).
```

All-lag circular match/mismatch counts (hL2):
`m(d)=sum_j [S_j==Y_{j+d}]`, `M(d)=L-m(d)`.
hL2 Lemma 1 (residue/defect identity, proved there): for every `a`,
`m(d)=n_a(Y) + sum_{j in P_a(S)} ([Y_{j+d}==S_j]-[Y_{j+d}==a])`.
hL2 Routine D (direct sparse): exact, `O(L + D_a*L)=O(D_a*L)` per read.
hL2 Lemma 2 / Routine F (FFT indicator correlation): exact identity
`m(d)=sum_{c in Sigma} sum_j [S_j==c][Y_{j+d}==c]`, computed by
`(2q+1)` length-`L` FFTs, `O(q L log L)` arithmetic operations per read.

## 1. Best-background structure check (proved)

**Lemma 1 (D_eff bound and fast check).** [proved]

For every `S in Sigma^L`, `|Sigma|=q>=2`:

1. `D_eff(S) = L - max_{a in Sigma} n_a(S)`.
2. `0 <= D_eff(S) <= L - ceil(L/q)` (pigeonhole on the majority letter).
3. `D_eff(S)=0` iff `S` is constant.
4. `D_eff(S)` and `a*(S)` are computable by one `O(L+q)` pass (or `O(L)` for
   fixed q=4).

*Proof.* (1) is `D_a = L-n_a`. (2) some letter occurs at least `ceil(L/q)`
times. (3),(4) immediate. QED. [proved; verifier `check_D_eff_bounds`.]

For DNA (`q=4`) this gives `D_eff(S) <= 3L/4`. The "near-periodic / small-defect"
regime is `D_eff(S) <= tau_*(L)`; its complement in this parameterization is the
large-defect regime `D_eff(S) > tau_*(L)`, up to the q-ary maximum `3L/4`.

## 2. Routine F applies for every D (including large D) (proved)

**Lemma 2 (D-independence of FFT route).** [proved]

Routine F (hL2 Lemma 2) computes the exact all-lag match/mismatch profile
`(m(d))_{d in Z_L}` for every pair `S,Y in Sigma^L`, with no assumption on
`D_eff(S)`, on `D_a(S)`, or on any near-periodic/defect bound. Its
`O(q L log L)` per-read cost depends on `L,q` only, not on `D`.

*Proof.* The identity `m(d)=sum_{c} sum_j [S_j==c][Y_{j+d}==c]` is a partition
of equality by alphabet symbols and holds for all strings. The FFT computes
each circular cross-correlation exactly in coefficient arithmetic (integer
rounding in the finite verifier). No defect decomposition is used. QED.
[proved; verifier `check_routine_F_D_independent` tests explicit and random
large-D cases, including balanced strings with `D_eff = L-ceil(L/4)`.]

**Consequence (structure check).** The residue/defect O(L log L) route
(Routine F) applies to the whole h=L all-lag mismatch-count problem, including
the large-D case. Therefore "large D" is not a case where this O(L log L)
all-lag mismatch-count computation fails.

## 3. Route comparison (explicit cost-model structure check) (proved)

**Lemma 3 (route selection by D_eff; cost-model).** [proved as cost-model
counting; not a word-RAM lower bound]

Use the explicit operation-count models
`C_D(L,D) := L + D*L = L(1+D)` (Routine D: one `n_a(Y)` pass + `D` defect checks
per lag) and `C_FFT(L,q) := (2q+1) * m(L) * log2(m(L))` (Routine F: `2q+1`
padded FFTs, `m(L)` the least power of two >= `2L-1`).

1. `D_eff=0` => Routine D is `O(L)` (constant template; `m(d)=n_{a*}(Y)` for all
   `d`). [proved]
2. `D_eff>=1` => `C_D(L,D_eff) >= 2L` and `C_D(L,D_eff)=Theta(D_eff * L)`;
   in particular Routine D is not `O(L)` when `D_eff=omega(1)`. [proved counting]
3. For worst-case large D, `D_eff` may be linear in `L` (`D_eff <= 3L/4`, attained
   by balanced q-ary strings), so Routine D is `Theta(L^2)` in that regime, while
   Routine F remains `O(q L log L)`. [proved counting]
4. In the crude envelope model, FFT is not cheaper at small/moderate `L` even at
   maximum `D_eff` (the constant `(2q+1)*m*log2(m)` dominates); the envelope
   crossover is visible at larger `L` (e.g. `L=256, D_eff_max=192`: direct
   `49408` vs FFT envelope `41472`, crossover `D=162`; `L=1024`: `787456` vs
   `202752`, crossover `D=198`). [numerical, model-specific]

*Proof.* (1)-(3) are algebraic/counting. (4) is direct evaluation of the two
formulas in the verifier. QED. [proved/numerical; verifier
`check_crossover_structure`, `check_constant_O_L_case`.]

## 4. Fail-closed obstruction for the remaining large-D O(L) goal (route-level)

**Corollary 1 (fail-closed within this route family).** [proved counting;
route-level, not a word-RAM lower bound]

Within the two hL2/hL3 routines for exact all-lag mismatch counts:

- `D_eff=0`: Routine D gives `O(L)` per read. (Only this case.)
- `D_eff>=1`: Routine D costs `Theta(D_eff*L)`, so it is not `O(L)` when
  `D_eff` is unbounded; at worst-case large `D_eff = Theta(L)` it is
  `Theta(L^2)`.
- Routine F gives `O(q L log L)=O(L log L)` for fixed `q`, for all `D_eff`,
  including large `D_eff`; it is not `O(L)` in this operation-count model.

Therefore, for the large-D regime `D_eff=omega(1)` (in particular for
non-near-constant strings with linear `D_eff`), neither certified route yields
an `O(L)` per-read all-lag mismatch-count routine. The O(L log L) FFT route
does apply and remains asymptotically better than direct in the worst large-D
regime, but it does not meet an `O(L)` target. Obtaining `O(L)` would require a
different mechanism (not certified here). [open]

This is a route boundary only. It is not a word-RAM lower bound, not an
impossibility proof for milestone 2, and not a closure claim.

## 5. Finite explicit structure-check witnesses (verifier)

The verifier checks:
- `D_eff` formula/bounds on constant, balanced, and random strings, including
  the q=4 bound `D_eff <= L-ceil(L/4)`.
- constant case `D_eff=0`: all lags give `n_{a*}(Y)`, route classified
  `direct-O(L)-constant`.
- Routine F == direct == residue/defect for random and explicit large-D cases
  (`L` in `{7,8,11,13,16,17,31,32}`, including balanced/high-diversity strings).
- cost-model crossover table for `L in {2,4,8,11,16,32,64,128,256,1024}` with
  explicit worst-case `D_eff_max`, direct/FFT costs, and route-at-max-D.
- large-D witnesses (`L=11,17,31`, balanced strings, `D_eff` linear): all three
  computations agree.

## Status / next step

- [proved] best-background defect count `D_eff` and q-ary bound.
- [proved] Routine F (O(L log L)) applies for every D, including large D.
- [proved counting/model] D=0 is the only O(L) case in this route family;
  direct is Theta(D_eff*L), worst-case Theta(L^2) at large D; FFT is O(L log L).
- [numerical/model] crude-envelope crossover is late (small/moderate L favor
  direct by this model even at max D); asymptotic large-D regime favors FFT.
- [open] any O(L) per-read all-lag mismatch-count/certifier mechanism; any
  finite-sample certificate under the #506 budget; any word-RAM lower bound;
  milestone 2.

No closure claim.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL3.py` (prints
  `verify_506_spread_nearperiodic_hL3: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- hL2 (local/merged history): `spread-nearperiodic-hL2-506.md` / commit
  `bd7d74fb6` (residue/defect + FFT routine; basis for this follow-up).
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-alllag-followup-506.md](spread-nearperiodic-alllag-followup-506.md)
- [spread-nearperiodic-fft-alllag-506.md](spread-nearperiodic-fft-alllag-506.md)
- [spread-alllag-hL-506.md](spread-alllag-hL-506.md)
- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
