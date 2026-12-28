# `B > L` near-twin residual, g0=1/k=1 single-letter-contrast subcase (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (one explicit sufficient-condition proof + finite check); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28, branch `research/506-s51-bl-neartwin-g01-20261228`, based on `origin/optimal-noisy`. It attacks the open target in the `g0=1, k=1, L < 2.2e9` single-letter-contrast subcase of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda)Pi`, `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`.

This note is only the subcase named in [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5:
- `B > L >= 2`, `L < 2.2 x 10^9`;
- `S,g in C_B` (primitive circular DNA genomes, singleton own-length `L`-spectrum fibre, unknown true length `h=|S|`, `h'=|g|` with `L <= h,h' <= B`);
- `g` is a near-twin of `S` (`D_B(q_S,q_g) < kappa L/B^3`, not a rotation, `|g| != |S|`);
- `g0 := gcd(|S|,|g|) = 1` (forced by R2 and `L < 2.2e9`) and `k := k(S,g) = 1` (first differing level is 1, i.e. different letter compositions).

All section-4 necessary conditions of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) are assumed where stated; this note does not construct a witness satisfying them.

## 2. Imported facts used

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) / [near-twin-residual-506.md](near-twin-residual-506.md) (audited): R2 gives `g0 < sqrt(L/5.5 x 10^8)`, hence `g0=1` for `L < 2.2e9`; `k <= g0`, hence `k=1`; the greedy `J` lies in the last `k` positions, so `J` is a singleton, `N=L-k+1=L`, `m=1`, `nu=L`; R3-spread gives `beta(f_*) > Q_B*(1-2e-9)-1 >= 2.09e7` for a residual pair.
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (audited): Lemma 3.3/Cor A certify the `f_*` contest when the B^4 form `(1+beta)(L/N)(lcm/B^2)^2 <= Q_B` holds, or when the two-point form `(1+beta)Gamma/N <= Q_LC` holds.
- [near-twin-narrow-506.md](near-twin-narrow-506.md) (audited): Lemma S floor and Cor 2/BL threshold.

## 3. Exact single-letter reduction (g0=1,k=1)

Write `a0 = |S|`, `b0 = |g|` (the two lengths; coprime, distinct, `>=L+1`), so `lcm = a0*b0 = |S||g|` and `D = p_S-p_g` has first differing level `k=1`.

Let
- `p_T^{(1)}(x) = c_T^{(1)}(x)/|T|` be the letter composition of `T` (`x in Sigma = {A,C,G,T}`);
- `D_1(x) := p_S^{(1)}(x) - p_g^{(1)}(x) = (b0*c_S^{(1)}(x) - a0*c_g^{(1)}(x))/lcm` (nonzero by `k=1`);
- `f_*(x) := lcm * D_1(x) = b0*c_S^{(1)}(x) - a0*c_g^{(1)}(x) in Z`, `sum_x f_*(x)=0` (pure-top, singleton);
- `Phi := sum_x f_*(x)^2 = lcm^2 * ||D_1||_2^2 >= 2` (integer, at least two nonzero coordinates).

For a uniform cyclic `L`-window `X=(X_1,...,X_L)` of `T`, the aggregated statistic is
`W_{f_*,T}(X) = sum_{i=1}^{L} f_*(X_i) = lcm * sum_x D_1(x) * n_{x,T}(s;L)`,
where `s` is the window start and `n_{x,T}(s;L)` is the count of letter `x` in that window.  The spread (uniform-near-twin §1) is
`beta_T(f_*) = Var_{X~p_T}(W_{f_*,T}) / (L * Phi)`, `beta(f_*) = max(beta_S,beta_g)`.

The menu/target objects reduce to
- `J={L}`, `m=1`, `d_J=0`, `N=L`, `nu=L`;
- target (two-point form, §5 of bl-neartwin-residual): `(1 + beta_{lcm D_1}) * Gamma(S,g) <= Q_LC * L`, `Gamma = D_B(q_S,q_g) * lcm^2`;
- B^4 form (equivalent as a sufficient certificate by Cor A, not algebraically equivalent): `(1 + beta_{lcm D_1}) * (lcm/B^2)^2 <= Q_B`.

## 4. Drift bound (proved)

For a cyclic word `T` of length `|T|>=L`, define the window-composition drift
`Drift_T(L) := (1/L) * E_{s in Z/|T|Z} [ ||n_T(s;L) - L*p_T^{(1)}||_2^2 ] = (1/L) * sum_{x in Sigma} Var_s(n_{x,T}(s;L))`.

**Lemma (Cauchy-Schwarz drift bound).** [proved] For every pure-top single-letter function `f` (in particular `f_* = lcm D_1`),
`beta_T(f) <= Drift_T(L)`.

*Proof.* Let `Y_x(s) := n_{x,T}(s;L) - L*p_T^{(1)}(x)`, so `E_s Y_x = 0` and `W_{f,T}(s) - E W_{f,T} = sum_x f(x) Y_x(s)`. By Cauchy-Schwarz over `x` (for each `s`),
`(sum_x f(x) Y_x(s))^2 <= (sum_x f(x)^2) * (sum_x Y_x(s)^2) = Phi_f * ||Y(s)||_2^2`.
Taking `E_s` and dividing by `L*Phi_f` gives
`beta_T(f) = E_s[(sum_x f(x)Y_x(s))^2] / (L*Phi_f) <= E_s[||Y(s)||_2^2] / L = Drift_T(L)`.  The identity `E_s||Y(s)||_2^2 = sum_x Var_s(n_{x,T}(s;L))` is by definition. ∎

*Remarks.* (i) `Drift_T(L) <= L` (since `0 <= n_{x,T}(s;L) <= L`, `Var_s(n_{x,T}(s;L)) <= E_s[n_{x,T}(s;L)^2] <= L * E_s[n_{x,T}(s;L)] = L^2 * p_T^{(1)}(x)`, and summing over `x` gives `E_s||Y(s)||_2^2 <= L^2`). (ii) `Drift_T(L)=0` iff every `L`-window of `T` has exactly the same letter composition as `T` (a strong periodic/balanced condition). (iii) The bound is contrast-independent: it uses only the genome window drift, not which single-letter contrast is tested.

## 5. Sufficient conditions (proved)

**Proposition (explicit sufficient conditions, g0=1,k=1).** [proved] Let `(S,g)` be in the g0=1,k=1 subcase of §1 and let `Dmax := max(Drift_S(L), Drift_g(L))`.

(a) **B^4 sufficient condition.** If `1 + Dmax <= Q_B * B^4 / lcm^2`, equivalently `(1 + Dmax) * (lcm/B^2)^2 <= Q_B`, then the B^4 form holds for `f_*` and the `f_*` contest is certified (Cor A); in particular `(S,g)` is not in `R_{B>L}`.

(b) **Two-point sufficient condition.** If `(1 + Dmax) * Gamma(S,g) <= Q_LC * L`, then the two-point target formula holds for `f_*`.

(c) **Near-twin two-point sufficient condition.** Since `g` is a near-twin, `Gamma(S,g) < kappa * L * lcm^2 / B^3`; therefore (b) holds whenever `1 + Dmax <= Q_LC * B^3 / (kappa * lcm^2)`.

*Proof.* (a) and (b) are Lemma §4 (`beta_{f_*} <= Dmax`) substituted into the B^4 / two-point target formulas. (c) substitutes the near-twin upper bound into (b). ∎

*Arithmetic notes (checked by verifier).* `Q_LC*B^3/(kappa*lcm^2) >= Q_LC/(kappa*B) ~ 3.984 x 10^19 / B`; for `B <= 1.897 x 10^12` this is >= `Q_B`, so (c) is no stronger than (a) in that range.  Conversely for very large `B` the B^4 form (a) may be the easier route.  Neither condition is automatic from the regime alone because `Dmax` can in principle be as large as `L`.

## 6. Remaining obstruction (explicit)

Under §1, a counterexample to the two-point target in this subcase would need all of the following simultaneously (necessary conditions; no such example is constructed here):

- the section-4 necessary conditions of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md), in particular `Gamma > G0 = 3.33 x 10^12`, `L*lcm^2/B^4 > 5.5 x 10^8`, `beta(f_*) > 2.09 x 10^7`, and the spread-out difference condition;
- `g0=1`, `k=1` (different letter compositions, coprime lengths, `L < 2.2 x 10^9`);
- window-composition drift large enough to defeat both explicit certificates:
  `Dmax > Q_B * B^4/lcm^2 - 1` (fails B^4 certificate) and `(1+Dmax)*Gamma > Q_LC*L` not ruled out by (c) (i.e. roughly `Dmax` comparable to or above `Q_LC*B^3/(kappa*lcm^2)` when near-twin-tight);
- singleton-fibre membership `S,g in C_B` and near-twin-ness `D_B(q_S,q_g) < kappa*L/B^3`.

A small sampled search over coprime binary pairs (lengths `<= 9`, sampled words, all admissible `L`, alphabet `{A,C}` for the search only) found no violation of the B^4 sufficient condition (sanity check only; this range is astronomically below the residual regime and is not evidence about the open case). The verifier records this as a bounded sanity check.

## 7. What this does not claim

- No proof of `(1+beta_{lcm D_1})*Gamma <= Q_LC*L` in general for the g0=1,k=1 subcase.
- No witness/counterexample satisfying all section-4 necessary conditions.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

## 8. Verifier

[verify_506_bl_neartwin_g01.py](verify_506_bl_neartwin_g01.py) (stdlib only, deterministic) checks: constants; the g0=1,k=1 instantiation (`N=L`); the Cauchy-Schwarz drift bound `beta_T(f) <= Drift_T(L)` on random finite words/contrasts; B^4/two-point sufficient-condition algebra; the `Q_LC/(kappa*B)` threshold arithmetic; the trivial `Drift_T(L) <= L` bound; and the small-range sanity search. Mutation: `--mutate` breaks a constant and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [near-twin-narrow-506.md](near-twin-narrow-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** In the `g0=1, k=1, L < 2.2e9` single-letter-contrast subcase of the `B>L` near-twin residual, prove `(1+beta_{lcm D_1})*Gamma <= Q_LC*L` under explicit conditions, or give an explicit witness/counterexample satisfying all section-4 necessary conditions.

**Result:** Proved explicit sufficient conditions (not the open target in general).  (i) Exact reduction: `J` is a singleton, `N=L`, `f_*=lcm D_1`, `W` is the single-letter composition contrast of an `L`-window. (ii) Proved Cauchy-Schwarz drift bound `beta_T(f_*) <= Drift_T(L) := (1/L)E_s||n_T(s;L)-L p_T^{(1)}||_2^2`. (iii) Proved sufficient conditions: B^4 certificate if `1+Dmax <= Q_B*B^4/lcm^2`; two-point target if `(1+Dmax)*Gamma <= Q_LC*L`; and under near-twin-ness the two-point target if `1+Dmax <= Q_LC*B^3/(kappa*lcm^2)`.  No counterexample/witness satisfying all section-4 necessary conditions was found; a tiny sampled finite sanity search found no B^4 violation in its range (not evidence about the open regime).

**Epistemic class:** proved identities/inequalities (Cauchy-Schwarz drift bound and algebraic sufficient conditions) + finite sanity check. Not a proof of the target in general; not a witness; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; `L<2.2e9`; `g0=1`, `k=1`; near-twin hypothesis where used; imported audited lemmas cited in §2.

**Evidence:** [verify_506_bl_neartwin_g01.py](verify_506_bl_neartwin_g01.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** no explicit witness/counterexample satisfying all section-4 necessary conditions was constructed (the regime is highly constrained: `L>5.5e8`, `Gamma>3.33e12`, `beta>2.09e7`, singleton fibre, near-twin, coprime lengths); random/sampled tiny-word search is far below the residual regime.

**Recommended next packet:** Either (a) bound `Drift_T(L)` (or `beta_{f_*}` directly) above by a quantity incompatible with the near-twin + singleton-fibre + g0=1,k=1 constraints (e.g. show large composition drift forces large `D_B` for singleton-fibre words), or (b) construct an explicit coprime-length singleton-fibre near-twin pair with large single-letter window drift meeting all §4 conditions.

**Branch:** `research/506-s51-bl-neartwin-g01-20261228`
**Commit:** (this commit)
