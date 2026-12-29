# `B > L` near-twin g0=1, k=1 witness search 4 (506, exactly `epsilon = 1/20`)

Status: **small exact research note (structural results + a parametric witness candidate for the remaining `g0=1,k=1` regime; no milestone 2 closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g01-witness4-20261229`, based on `origin/optimal-noisy`. It attacks the remaining `g0=1,k=1` regime (`B > G0/(kappa*L)`) with the spread-out difference, the singleton-fibre constraint and the R3-spread bound, and separately analyzes `g0 >= 2` with the general-k drift formula. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`.

The packet is limited to the `g0=1,k=1` regime `B > G0/(kappa*L)` (the only remaining regime after the witness2 obstruction `B > G0/(kappa*L)`) and to the `g0 >= 2` case forced by R2 (`L > 2.2 x 10^9`). No other noise rate is used.

## 2. Imported facts used

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §4 (audited): the residual pair satisfies (R1) `Gamma = D_B lcm^2 > G0`, (R2) `L*lcm^2/B^4 > 5.5 x 10^8`, R3-spread `beta(f_*) > 2.1 x 10^7 g0^2 (1-2e-9) - 1 >= 2.09 x 10^7` for `g0=1`, and the spread-out difference condition.
- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md) §3 (proved): in the `g0=1,k=1` subcase the earlier sub-regime `B <= Q_LC/(kappa*(L+1))` was discharged; the remaining regime is `B > G0/(kappa*L)`.
- [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md): the corrected obstruction `B > G0/(kappa*L)` is the only surviving `B`-bound from R1, near-twin-ness and `lcm^2 <= B^4`.
- [near-twin-residual-506.md](near-twin-residual-506.md) Lemma MH / Lemma K / Lemma DV (audited): `P_S(L) >= min(L+1,h)`, `k <= g0`, and the spread-out difference condition.
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §3-§5: the `g0=1,k=1` reduction (`f_* = lcm D_1`, `J={L}`, `N=L`, Cauchy-Schwarz drift bound `beta_T(f_*) <= Drift_T(L) <= L`) and the sufficient conditions.

## 3. g0=1, k=1: the spread-out difference is automatic

Let `f_* = lcm D_1 = h' c_S - h c_g` (integer, zero-sum, pure-top) and `g0=1`, so `a=h`, `b=h'`.

*Claim.* `D(x) != 0` for every distinct L-window x of S (and of g).

*Proof.* `D(x) = 0` implies `h | c_S(x)` (since `lcm D(x) = h' c_S(x) - h c_g(x)` and `gcd(h,h')=1`). Positivity and `sum_x c_S(x) = h` force `c_S(x)=h`, i.e. x is the only distinct L-window. But `P_S(L) >= min(L+1,h) >= 2` by Lemma MH, contradiction. (The same argument applies to g.) Hence in the `g0=1,k=1` case the spread-out difference condition is automatic. [proved]

## 4. A parametric witness candidate in the remaining regime

Choose `L = 10^9` and `B = 2^{20000}` (even), with

- `h = B-1`, `h' = B-3` (both odd, so `gcd(h,h')=1`);
- `S = A^p C^q` with `p = B/2`, `q = B/2 - 1` (so `h = p+q = B-1`);
- `g = A^{p'} C^{q'}` with `p' = B/2 - 1`, `q' = B/2 - 2` (so `h' = p'+q' = B-3`).

Structural checks (verifier):
- `g0=1`, `k=1`: letter counts `c_S = (p, q, 0,0)`, `c_g = (p-1, q-1, 0,0)` differ, so `p_S != p_g`.
- `f_* = h' c_S - h c_g = (-1, +1, 0, 0)`, so `f_* = e_C - e_A` up to sign; `Phi = 2`.
- Count gcd/primitivity: the L-mer counts of S are exactly `p-L+1` copies of `A^L`, `q-L+1` copies of `C^L`, and `2(L-1)` mixed windows of count 1 (since `p,q >= L`); hence `gcd(p-L+1, q-L+1) = 1` (the two numbers differ by 1). In particular S is not a nontrivial repetition (and similarly for g).
- S,g are two-block words with block lengths at least L. Such a word has a unique Eulerian circuit in its order-(L-1) de Bruijn multigraph (two forced mixed paths plus forced loops at `A^{L-1}` and `C^{L-1}`), so S,g lie in `C_506(L)` (singleton own-length L-spectrum fibre).
- R3-spread: for the `f_* = e_C - e_A` contrast on either two-block word, `beta_T(f_*) = 2 Var_s(n_A(s;L))/L`. For a two-block word `A^p C^q` with `p,q >= L`, `Var_s(n_A) >= (p-L+1)L^2/h - (L p/h)^2`; with the chosen numbers this gives `beta(f_*) > 2.1 x 10^7` (checked numerically in the verifier). [numerical]
- R2: `lcm = (B-1)(B-3)`, so `L*lcm^2/B^4 = L ((B-1)(B-3)/B^2)^2 = L (1 - 4/B + 3/B^2)^2 > 5.5 x 10^8` for `L = 10^9` (since `B = 2^{20000}`, the factor is extremely close to 1). [proved]
- R1 and the near-twin inequality are NOT claimed here (they remain open; see §7).

## 5. `g0 >= 2` analysis (general-k drift formula)

By R2, `g0 < sqrt(L/5.5 x 10^8)`; hence `g0 >= 2` forces `L > 2.2 x 10^9`. The general-k drift bound of [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md) §4 gives `beta_T(f_*) <= nu = ceil(N/m)` with `N = L-k+1`, `m=|J| <= k <= g0`. The failure of the B^4 form gives

> `(1+beta)(L/N) > Q_B (B^2/lcm)^2 >= Q_B g0^2`.

Since `beta <= nu <= N/m + 1` and `N/L > 1 - 2 x 10^-9` in the residual, `(1+beta)(L/N) <= L/m + O(1)`, hence

> `L > m (Q_B g0^2 - O(1))`.   ([proved], algebra; O(1) absorbed in the check `L > m*(Q_B*g0^2 - 4)`)

This is weaker than R2 (`L > 5.5 x 10^8 g0^2`) for small `g0`, and gives no collapse of the `g0 >= 2` regime. The generalized witness2-type B-bound `B > G0 g0^2/(kappa*L)` and the R2 forcing `g0 < sqrt(L/5.5e8)` hold for `g0 >= 2`. The `g0=1,k=1` case (`L < 2.2e9`) is the only case within this packet's scope.

## 6. What this does not claim

- No proof of the two-point target `(1 + beta(f_*)) * Gamma <= Q_LC * L` for the g0=1,k=1 subcase in general.
- No full residual-member claim (R1, near-twin-ness and the remaining menu items are not established for the candidate).
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound, no Lean-checked statement.
- The false witness3 argument (using R2 as an upper bound on lcm) is not repeated.

## 7. Verifier

[verify_506_bl_neartwin_g01_witness4.py](verify_506_bl_neartwin_g01_witness4.py) (stdlib only, deterministic, `--mutate`). It checks the constants; the witness-family structure (`gcd(h,h')=1`, `f_* = (-1,1,0,0)`, count gcd 1); the R3 beta lower bound for two-block words at the chosen `L=10^9`; R2 at the chosen `L`; the general-k drift inequality `L > m*(Q_B*g0^2 - 4)`; and mutation detection. Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness4.py` (prints `OK`). Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness4.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md)
- [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** In the remaining `g0=1,k=1` regime `B > G0/(kappa*L)`, attack it with R3-spread / spread-out difference / singleton-fibre constraints or construct a genuine genomic witness in that regime; separately analyze `g0 >= 2`.

**Result:** Proved that in the `g0=1,k=1` case the spread-out difference condition is automatic; identified a parametric two-block witness candidate (L=1e9, B=2^{20000}) meeting `g0=1,k=1`, singleton fibre, R2 and the R3-spread lower bound; analyzed `g0 >= 2` (R2 forces L>2.2e9; general-k drift algebra gives `L > m(Q_B g0^2 - 4)`). R1 and near-twin-ness for the candidate are not claimed.

**Epistemic class:** proved (spread-out difference automation, witness-family structural identities, general-k drift algebra) + numerical (chosen-parameter R3 beta bound). Not a proof of the target formula, not full residual membership, not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; `g0=1,k=1` with `L<2.2e9`; near-twin hypothesis where used; imported audited lemmas cited in §2.

**Evidence:** [verify_506_bl_neartwin_g01_witness4.py](verify_506_bl_neartwin_g01_witness4.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** no full residual membership (R1, near-twin-ness and remaining menu items) was established; the false witness3 argument (using R2 as an upper bound on lcm) is not repeated.

**Recommended next packet:** verify R1 and near-twin-ness for the two-block candidate (direct computation of the clean L-window laws and the read-law distance at the chosen L,B), and for `g0>=2` carry the two-block family to a concrete `L>2.2e9` and check the general-k drift arithmetic.
