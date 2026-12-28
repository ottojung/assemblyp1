# Audit: `B > L` near-twin contest residual note (#506, exactly `epsilon = 1/20`)

**Audit verdict: PASS (with minor repairs R-BLNTRA-1..R-BLNTRA-3 applied in place).**

Target (read-only): `origin/research/506-s51-bl-neartwin-residual-20261228` @ `119fb589b77281138924f9c471ea35b3ed883b35`.
Audited files: [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md), [verify_506_bl_neartwin_residual.py](verify_506_bl_neartwin_residual.py).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only, exactly `epsilon = 1/20`; no other noise rates; no milestone-closure claim). This audit does not claim milestone 2 closure, contest closure, or any general lower bound.

## 1. Correctness / regime / sourcing

**Regime (exact).** The note states the intended #506 M2 regime: primitive circular `S in C_B` (singleton own-length `L`-spectrum fibre, branching permitted), unknown true length `h=|S|`, `L <= h <= B`, `B > L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; symmetric substitution `epsilon=1/20`, `lambda=14/15`; `0 < delta <= 1/8`, `t=log2(1/delta)>=3`; promise `n >= C N*(B,L,delta)`, `C=3 x 10^14`; `c_B=ln 2/(684 v5)`, `v5=45472/855`; `kappa=18.08/(C c_B)`. This matches the scope lock and the cited source notes.

**Constants cross-check.** `v5=45472/855`, `c_B ~ 1.9053e-5`, `C*c_B ~ 5.716e9`, `kappa ~ 3.163e-9`, `G0=0.0111*C=3.33e12`, `Q_LC=4.2e-4*C=1.26e11`, `Q_B=2.1e7` match [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (Theorem G / Cor A) and [near-twin-narrow-506.md](near-twin-narrow-506.md). The BL threshold `(98/225)/kappa` is in `(1.377e8,1.378e8)`, matching near-twin-narrow Cor 2.

**"Already excluded" sourcing.** Each table row in §3 was checked against the cited audited source:
- same-length non-near-twin: near-twin-narrow Cor 1 (`D_B >= (98/225)/h^2 >= (98/225)/B^2 > kappa L/B^3`). Correct.
- `B*L <= (98/225)/kappa`: Cor 2. Correct.
- no-near-twin `TOUR2'_B`: Cor 3 (exact phase never runs on `E ∧ E4`; worst-case `O(nL)`). Correct.
- Guard `T` (`4^L (B+1) <= n`) => `TOUR3_B` every truth, automatic when `4^L L <= (9/4)C c_B B^3` (in particular `L <= min(3000, 1.5 log2 B + 11)`): Thm T. Correct.
- `Gamma <= G0`: uniform-near-twin Thm G. Correct.
- `L*lcm^2/B^4 <= 5.5e8`: uniform-near-twin Thm 5(3)(b) / Thm M automatic marginal certificate. Correct.
- equal `(L-1)`-window-law => `g0 >= L` contradicts R2: near-twin-residual Cor N1. Correct.
- Theorem P pair (any two members) fails R2 (`g0 >= p >= L`): near-twin-residual Cor F' / R-NR-4. Correct (Prop F is narrower/adjacent-only; the R2 argument is the right "any two members" reason and is correctly cited).
- one-`C` pair (any lengths `>=L+1`) explicit `f_*` certificate: Cor F' (scale-invariant multiple of `e_C-e_A`). Correct.
- explicit equal-`(L-1)`-law family `A^a(A^{L-2}C)^a` vs `A^{a+1}(A^{L-2}C)^{a+1}`: `Gamma <= U = 80612.2 < G0`, near-twin only for very large `a`: Prop E. Correct as imported.

No excluded-case row was found to be mis-sourced or overstated.

## 2. Residual condition

**Definition (§4).** `R_{B>L}` is stated as an open obstruction class (not a construction): `S,g in C_B`, `B>L>=2`, near-twin (`D_B(q_S,q_g) < kappa L/B^3`, `|g|!=|S|`), Guard `T` fails, and no menu contest of `TOUR5_B` is certified. The Guard-`T` failure implication is explicit: under promise `n >= 3 C c_B B^4 t/L >= 3 C c_B B^4/L` and `B>=3`, `4^L(B+1)>n` implies `4^L*L > (9/4)C c_B B^3`, equivalently `L > 1.5 log2 B + 16.8 - 0.5 log2 L` (constant `log2((9/4)C c_B)/2 ~ 16.80`). This matches near-twin-narrow Thm T / R-NT-6.

**Necessary conditions.** Imported Theorem R conditions are reproduced accurately: (R1) `Gamma > G0`; (R2) `L*lcm^2/B^4 > 5.5e8` equivalently `g0 < sqrt(L/5.5e8)` and `a,b > sqrt(5.5e8*L) > 5.5e8` (with `g0=1` when `L < 2.2e9`); (R3-wide) `k<=g0`, `N=L-k+1 > L(1-2e-9)`; (R3-spread) `beta(f_*) > 2.1e7*g0^2*(1-2e-9)-1 >= 2.09e7`; spread-out difference `D(x)!=0` on all but at most `g0` distinct `L`-windows and zero-difference windows have counts positive multiples of `a` (in `S`) / `b` (in `g`) per Lemma DV. The algebra for the beta lower bound is correct: failure of Cor A B^4 form gives `(1+beta)(L/N)(lcm/B^2)^2 > Q_B` and `lcm/B^2 <= 1/g0` implies `(1+beta) > Q_B*g0^2*(N/L) > Q_B*g0^2*(1-2e-9)`.

**Open/proved distinction.** The note clearly labels the class/target as open and all structural exclusions as proved/imported. It states "No member of R_{B>L} is known. The list is a necessary-condition obstruction, not a construction." Correct.

**Target formula (§5).** The Phi-kept spread certificate is explicit and checkable:
`(1 + beta(f_*)) * Gamma(S,g) <= Q_LC * (L-k+1)`, equivalent to `(1 + beta(f_*)) * Gamma(S,g) / N <= Q_LC` (since `N=L-k+1`), and sufficient to certify the `f_*` aggregated contest by Lemma 3.3 / Cor A. The B^4 form is also given as a sufficient alternative and correctly marked not algebraically equivalent. The `L < 2.2e9`, `g0=1`, `k=1`, singleton-`J` reduction is correct (R2 => g0<2 => g0=1; Lemma K => k<=g0 => k=1; level-1 difference = different letter compositions; Lemma GJ => N=L).

## 3. Verifier

Command run:
- `python3 -I docs/research/verify_506_bl_neartwin_residual.py` -> `OK`
- `python3 -I docs/research/verify_506_bl_neartwin_residual.py --mutate` -> `MUTATION FAIL` (exit 1)

The verifier is stdlib-only and deterministic. It non-vacuously checks finite arithmetic identities/bounds used by the note: constant values/ranges, BL threshold, Guard-`T` algebraic rearrangement and numeric lower-bound identity, R2 equivalence/quotient bounds, `g0=1` when `L<2.2e9`, `N/L > 1-2e-9`, spread lower bound, target-form equivalence and strengthening direction, and the `g0=1,k=1` singleton reduction. The mutation mode inflates `C*c_B` (hence changes `kappa`/threshold) and is caught.

Non-vacuity note (not a correctness failure): the Guard-`T` block checks algebraic rearrangements/identities rather than sampling concrete antecedent cases where `4^L*(B+1)>n` holds; this is sufficient for the arithmetic claim made.

## 4. Scope / claims

No contest closure, no milestone 2 closure, no general lower bound, and no other noise rates are claimed. The note is explicitly labeled as an obstruction statement / composition of imported audited statements plus arithmetic identities, not Lean-checked. Consistent with scope lock.

## 5. Docs check

`python3 scripts/check-research-docs.py` passes (see command output in the audit ledger / commit record).

## Repairs applied

- **R-BLNTRA-1 (clarity/correctness):** §1 regime now names `S in C_B` explicitly (with `C_506(L)`/singleton-fibre/length constraint explained), avoiding the informal "S in C_506(L)..." + separate `h<=B` phrasing.
- **R-BLNTRA-2 (precision):** §4 spread-out difference now states `c_S(x)` multiples of `a` and `c_g(x)` multiples of `b`, matching Lemma DV / Theorem R(4) for both words.
- **R-BLNTRA-3 (precision):** §4 residual definition makes the Guard-`T` failure condition explicit (`4^L(B+1)>n` for a relevant promise-sized `n`) and states the `B>=3` hypothesis used by the implication.

No mathematical claim was strengthened; repairs are wording/precision only.

## Ledger

**Question:** Independent audit of `bl-neartwin-residual-506.md` / `verify_506_bl_neartwin_residual.py` (B>L near-twin residual, #506 M2, exactly `epsilon=1/20`).

**Result:** PASS with minor repairs R-BLNTRA-1..R-BLNTRA-3 applied in place. Regime/parameters, sourced excluded cases, and the explicit residual target formula are correct and checkable; proved vs open is clearly distinguished.

**Epistemic class:** audit of a composition note (imported audited/proved statements + finite arithmetic verifier). Not Lean-checked.

**Evidence:** source cross-check against `near-twin-narrow-506.md`, `uniform-near-twin-contest-506.md`, `near-twin-residual-506.md`, `contest-residuals-beyond-506.md`; `python3 -I docs/research/verify_506_bl_neartwin_residual.py` (`OK`); `python3 -I docs/research/verify_506_bl_neartwin_residual.py --mutate` (`MUTATION FAIL`, exit 1); `python3 scripts/check-research-docs.py` (pass).

**Failed approaches:** none.

**Recommended next packet:** attack the stated open target in the `g0=1, k=1`, `L < 2.2 x 10^9` single-letter-contrast subcase (prove `(1+beta_{lcm D_1})*Gamma <= Q_LC*L` for near-twin cross-length pairs with different letter compositions, or construct an explicit witness satisfying all §4 necessary conditions).
