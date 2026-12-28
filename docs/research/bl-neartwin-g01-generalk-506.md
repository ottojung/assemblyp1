# `B > L` near-twin residual, g0=1 / general-k drift certificate (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (general-k CS drift formula + g0=1 obstruction; not Lean-checked; no milestone 2 closure claim).** Session 51, 2026-12-28, branch `research/506-s51-bl-neartwin-g01-generalk-20261228`, based on `origin/optimal-noisy`. It extends the g0=1,k=1 drift-certificate subcase of [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) to a general first-differing-level `k` and records the obstruction that makes the g0=1 case collapse to k=1. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda)Pi`, `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`.

This note assumes the `B>L` near-twin residual regime of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §1,4: `S,g in C_B` (primitive circular DNA genomes, singleton own-length `L`-spectrum fibre, unknown true length `h=|S|`, `h'=|g|` with `L <= h,h' <= B`), `g` is a near-twin of `S` (`D_B(q_S,q_g) < kappa L/B^3`, not a rotation, `|g| != |S|`), `B>L>=2`, and (R2) holds (`g0 := gcd(|S|,|g|) < sqrt(L/5.5 x 10^8)`). The focus is the subcase `g0=1` (forced by R2 when `L < 2.2 x 10^9`), while the drift formula is stated for general first differing level `k`.

## 2. Imported facts

- Lemma K / Theorem R of [near-twin-residual-506.md](near-twin-residual-506.md) (audited): first differing level `k(S,g) <= g0`; greedy `J` lies in the last `k` positions and contains both endpoints, so `d_J=k-1`, `N=L-k+1`; `D != 0` on all but at most `g0` distinct `L`-windows.
- Lemma GJ of [near-twin-residual-506.md](near-twin-residual-506.md): `J subseteq {L-k+1,...,L}`, `N=L-k+1`.
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (audited): `f_* = lcm D_J` is integer pure-top, `<f_*,D_J>=Phi_{f_*}/lcm`; Cor A certifies the `f_*` contest when `(1+beta(f_*))(L/N)(lcm/B^2)^2 <= Q_B`, and the two-point form certifies when `(1+beta(f_*))Gamma/N <= Q_LC`.
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) (audited): the k=1, g0=1 singleton-letter reduction and drift bound.

## 3. General-k objects (reduction)

Let `k := k(S,g) >= 1` be the first differing level and `J={j_1<...<j_m}` the greedy inclusion-minimal separating set (Lemma GJ). Then `J subseteq {L-k+1,...,L}`, `j_1=L-k+1`, `j_m=L`, `d_J=k-1`, `N=L-k+1`, `m=|J| <= k`.

Normalize to `J0 := {j - (L-k) : j in J} subseteq {1,...,k}`, so `min J0=1`, `max J0=k=d_J+1`. Let `s0=0` and `Sel = {s0 + r*m : r=0,...,nu-1} = {r*m : r=0,...,nu-1}`, `nu=ceil(N/m)`; then `Sel subset {0,...,N-1}` since `(nu-1)*m <= N-1`. For a circular word `T` and window start `s in Z/|T|Z`, write `X_{T,s}(i) := T_{s+i}` (1-based in the L-window) and define the selected-shift pattern count
`N_{v,T,Sel}(s) := |{r in Sel : (X_{T,s}(j+r))_{j in J0} = v}|`, `v in Sigma^m`.
Then `sum_v N_{v,T,Sel}(s)=nu` and `E_s N_{v,T,Sel}(s)=nu * p_T^{(J)}(v)` (uniform cyclic shift invariance; the J-marginal is translation-invariant).

For a pure-top integer function `f:Sigma^m -> Z` (in particular `f_* = lcm D_J`), `W_{f,T}(s)=sum_{v} f(v) N_{v,T,Sel}(s)`, `E_s W_{f,T}=nu*<f,p_T^{(J)}>`, `Phi_f=sum_v f(v)^2`, and `beta_T(f)=Var_s(W_{f,T})/(nu*Phi_f)`.

Specialization `k=1`: `J0={1}`, `m=1`, `N=nu=L`, `Sel={0,...,L-1}`, and `N_{x,T,Sel}(s)` is the letter count `n_{x,T}(s;L)`; this is exactly the g0=1,k=1 reduction in [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §3.

## 4. Cauchy-Schwarz drift bound (proved, general k)

Define the selected-pattern drift
`Drift_{T,J,Sel}(L) := (1/nu) * E_{s in Z/|T|Z} [ sum_{v in Sigma^m} (N_{v,T,Sel}(s) - nu * p_T^{(J)}(v))^2 ] = (1/nu) * sum_{v in Sigma^m} Var_s(N_{v,T,Sel}(s))`.

**Lemma (Cauchy-Schwarz drift bound, general k).** [proved] For every pure-top `f:Sigma^m->Z` (in particular `f_* = lcm D_J`),
`beta_T(f) <= Drift_{T,J,Sel}(L)`.

*Proof.* Let `Y_v(s) := N_{v,T,Sel}(s) - nu*p_T^{(J)}(v)`, so `E_s Y_v = 0` and `W_{f,T}(s) - E_s W_{f,T} = sum_v f(v) Y_v(s)`. By Cauchy-Schwarz over `v` (for each `s`),
`(sum_v f(v) Y_v(s))^2 <= (sum_v f(v)^2) * (sum_v Y_v(s)^2) = Phi_f * sum_v Y_v(s)^2`.
Taking `E_s` and dividing by `nu*Phi_f` gives
`beta_T(f) = E_s[(sum_v f(v)Y_v(s))^2] / (nu*Phi_f) <= E_s[sum_v Y_v(s)^2] / nu = Drift_{T,J,Sel}(L)`. The identity `E_s sum_v Y_v(s)^2 = sum_v Var_s(N_{v,T,Sel}(s))` is by definition. ∎

*Remarks.* (i) `Drift_{T,J,Sel}(L) <= nu - nu*sum_v p_T^{(J)}(v)^2 <= nu <= L`, since `sum_v N_v^2 <= nu^2` and `E_s N_v = nu*p_T^{(J)}(v)`. (ii) `Drift_{T,J,Sel}(L)=0` iff every selected-shift pattern multiset in every `L`-window of `T` has exactly the same J-pattern composition. (iii) The bound is contrast-independent (it uses only the word's selected-shift J-pattern drift), and it generalizes [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §4, which is the `k=1, m=1, nu=L` case.

## 5. Sufficient conditions (proved, general k)

Let `Dmax_J := max(Drift_{S,J,Sel}(L), Drift_{g,J,Sel}(L))` and `Gamma(S,g)=D_B(q_S,q_g)*lcm^2`, `N=L-k+1`.

**Proposition (general-k drift sufficient conditions).** [proved] In the regime of §1:

(a) **B^4 sufficient condition.** If `(1 + Dmax_J) * (L/N) * (lcm/B^2)^2 <= Q_B`, then the B^4 form holds for `f_*` and the `f_*` contest is certified (Cor A); in particular `(S,g)` is not in `R_{B>L}`.

(b) **Two-point sufficient condition.** If `(1 + Dmax_J) * Gamma(S,g) <= Q_LC * N`, then the two-point target formula holds for `f_*`.

(c) **Near-twin two-point sufficient condition.** Since `g` is a near-twin, `Gamma(S,g) < kappa * L * lcm^2 / B^3`; therefore (b) holds whenever `1 + Dmax_J <= Q_LC * B^3 * N / (kappa * L * lcm^2)`.

*Proof.* (a) and (b) substitute Lemma §4 (`beta_{f_*} <= Dmax_J`) into the B^4 / two-point certification forms of Cor A / Lemma 3.3 ([uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)). (c) substitutes the near-twin upper bound on `Gamma` into (b). ∎

*Note on L/N.* `L/N = L/(L-k+1) <= 1/(1-g0/L)` by Lemma K; under R2 this is `< 1 + 2*10^-9` (and equals `1` when `k=1`).

## 6. Obstruction: g0=1 forces k=1 (proved)

**Proposition (g0=1 => k=1).** [proved] Let `(S,g)` be any near-twin residual pair satisfying R2 with `g0 := gcd(|S|,|g|) = 1`. Then `k(S,g)=1`.

*Proof.* Lemma K ([near-twin-residual-506.md](near-twin-residual-506.md), audited) gives `1 <= k(S,g) <= g0` for primitive circular words with `p_S != p_g`. With `g0=1` this is `k(S,g)=1`. ∎

**Consequences (g0=1 subcase is exhausted by k=1).**

- Under R2 and `L < 2.2 x 10^9`, Lemma GCD gives `g0 < sqrt(L/5.5e8) < 2`, hence `g0=1` and therefore `k=1` (Theorem R of [near-twin-residual-506.md](near-twin-residual-506.md)).
- Consequently there is **no** g0=1, k>=2 near-twin residual pair: the "g0=1, general k" extension collapses to the existing k=1 case.
- In that only case (`g0=1,k=1`), §3-§5 specialize exactly to [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md): `m=1`, `N=nu=L`, `f_* = lcm D_1` is a single-letter contrast, and `Drift_{T,{L},{0,..,L-1}}(L) = Drift_T(L)` is the letter-composition window drift. Thus the g0=1,k=1 sufficient conditions of bl-neartwin-g01-506.md are the complete g0=1 drift-certificate subcase.

This is the requested extension/obstruction: the general-k formula is explicit (§4-§5), and the obstruction is that g0=1 leaves no k>=2 case.

## 7. What this does not claim

- No proof of the two-point target for the g0=1,k=1 case (that remains open; see bl-neartwin-g01-506.md).
- No proof for any g0>=2 case.
- No witness/counterexample satisfying all section-4 necessary conditions.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

## 8. Verifier

[verify_506_bl_neartwin_g01_generalk.py](verify_506_bl_neartwin_g01_generalk.py) (stdlib only, deterministic) checks: constants; Lemma K obstruction (`g0=1 => k=1`); the k=1 specialization identity (`Drift_{T,J,Sel}=Drift_T` letter drift); the general Cauchy-Schwarz drift bound `beta_T(f) <= Drift_{T,J,Sel}(L)` for sampled words/level-k supports/contrasts; the `Drift <= nu` bound; B^4/two-point sufficient-condition algebra including the `L/N` factor; and a small sanity search. Mutation: `--mutate` breaks a constant and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_generalk.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_generalk.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Extend the g0=1,k=1 drift-certificate subcase to g0=1 with general k: give an explicit formula/condition or obstruction.

**Result:** (i) Proved the general-k Cauchy-Schwarz drift bound `beta_T(f_*) <= Drift_{T,J,Sel}(L) := (1/nu)E_s sum_{v in Sigma^m}(N_{v,T,Sel}(s)-nu*p_T^{(J)}(v))^2` for the greedy separating set J (level k, m=|J|, N=L-k+1, nu=ceil(N/m)), generalizing the k=1 letter-drift bound. (ii) Proved corresponding B^4 / two-point / near-twin sufficient conditions with the `L/N` factor. (iii) Obstruction (proved from Lemma K): `g0=1` implies `k(S,g)=1`, so there is no g0=1,k>=2 residual pair; the g0=1 subcase is exhausted by the existing k=1 note.

**Epistemic class:** proved identities/inequalities (CS drift bound and algebraic sufficient conditions) + proved obstruction from imported Lemma K. Finite sanity check only. Not a proof of the target in general; not a witness; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; near-twin hypothesis where used; R2 where g0=1 is derived from L<2.2e9; imported audited lemmas cited in §2.

**Evidence:** [verify_506_bl_neartwin_g01_generalk.py](verify_506_bl_neartwin_g01_generalk.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `scripts/check-research-docs.py` passes.

**Failed approaches:** none (the "general k" case under g0=1 is obstructed by Lemma K, not by a failed search).

**Recommended next packet:** attack the actual g0=1,k=1 target (the only g0=1 case) by bounding `Drift_T(L)` / `beta_{lcm D_1}` under singleton-fibre + near-twin constraints; separately, for the next g0>1 regime (possible only when `L >= 2.2e9`), use the general-k drift formula here with k<=g0.

**Branch:** `research/506-s51-bl-neartwin-g01-generalk-20261228`
**Commit:** (this commit)
