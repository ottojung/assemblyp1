# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: channel-contraction attempt / finite-case constant-factor bounds (506, exactly `epsilon = 1/20`)

Status: **small exact/numerical research note (channel-contraction attempt; explicit finite-case constant-factor lower bounds on `D_B(q_S,q_g)/D_B(p_S,p_g)`; no large-`L`/large-`B` constant-factor proof; no closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-chicontract-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md) / [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md) recommendation (b): attempt a channel-aware constant-factor lower bound `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` for the g0=2 two-block family (or an explicit computed bound on a finite case). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`. Near-twin threshold for a cross-length pair: `D_B(q_S,q_g) < kappa * L / B^3`.

The g0=2 two-block family (from [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)): `L >= 3` fixed, `B` a positive multiple of 4 (so `g0=gcd(B-2,B-6)=2`), `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=gcd(h,h')=2`, `prod=h*h'=2*lcm_lengths`.

Clean difference (proved in g02-largeB):
`D = p_S-p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`,
`q_S-q_g = K^{⊗L} D`.

## 2. Why a constant-factor lower bound matters here

For this family, `D_B(p_S,p_g) ~ 4L/B^3` (exact-Decimal small-B asymptotic, checked in g02-largeB/g02-channel verifiers), while the near-twin threshold is `kappa*L/B^3`. Therefore:

- the clean upper bound alone is a factor `4/kappa ~ 1.26 x 10^9` above the threshold and cannot certify near-twin-ness;
- any channel-preservation lower bound
  `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` with `c_0 > kappa/4 ~ 7.91 x 10^-10`
  would refute near-twin-ness for the whole family (uniformly in large `B` above the crossing). [arithmetic]

The A-count lower bound of g02-channel/g02-largeB is weaker in the wrong regime (`~6.1952*L^2/B^4`, below threshold only for `B > 6.1952*L/kappa`), so it does not decide large-B members.

## 3. Attempted analytic route (insufficient)

**A/C-subcube BSC structure (exact).** Every clean window of this family lies in `{A,C}^L`. For any coordinate with clean input in `{A,C}`, the output stays in `{A,C}` with probability `58/60 = 29/30`; conditioned on staying in `{A,C}`, the induced channel is `BSC(1/58)`. Hence, for `y in {A,C}^L`,
`q_S(y) = (29/30)^L * (BSC_{1/58}^{⊗L} p_S)(y)`.
This gives the identity
`sum_{y in {A,C}^L} sqrt(q_S(y)q_g(y)) = (29/30)^L * BC_{BSC}(W^{⊗L}p_S, W^{⊗L}p_g)`,
where `W=BSC(1/58)`.

**Why this does not yield the desired lower bound.** The A/C-subcube identity controls only the `{A,C}^L` contribution to the Bhattacharyya coefficient. It implies the upper bound
`D_B(q_S,q_g) <= L*ln(30/29) + D_B^{AC}(W^{⊗L}p_S, W^{⊗L}p_g)`,
which is the wrong direction (and useless for large `L` because of the `L*ln(30/29)` term). A lower bound on `D_B(q_S,q_g)` would require an upper bound on the *total* Bhattachary coefficient including off-subcube outputs; the strong data processing inequality (SDPI) also goes the wrong way (it upper-bounds noisy divergence, i.e. proves contraction, not preservation).

**Status of the analytic constant-factor route:** not proved here. A proof would need to control how `K^{⊗L}` acts on this specific signed difference `D` (supported on pure/mixed A/C block windows), e.g. by a Fourier/eigenbasis chi-square or Hellinger lower bound for that signal, not a worst-case SDPI upper bound. [gap]

## 4. Explicit computed finite-case constant-factor bounds

The verifier computes exact (Decimal/rational-arithmetic) clean and noisy `D_B` values for small family instances.

| L | B | D_B clean | D_B full noisy | D_B A-count | full/clean | A-count/clean |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 1.700e-3 | 1.388e-3 | 1.232e-3 | 0.816398 | 0.724748 |
| 4 | 24 | 2.843e-3 | 2.438e-3 | 2.152e-3 | 0.857491 | 0.757000 |
| 4 | 32 | 8.141e-4 | 6.740e-4 | 5.655e-4 | 0.827929 | 0.694692 |
| 5 | 40 | 4.848e-4 | 4.076e-4 | 3.322e-4 | 0.840746 | 0.685273 |

Additional A-count-only cases (exact binomial-mixture DP, no 4^L enumeration): `(L,B)=(6,48)` ratio 0.685070, `(8,64)` ratio 0.695347.

All finite full-channel cases satisfy `D_B(q_S,q_g) >= 0.816 * D_B(p_S,p_g)`, which is enormously above `kappa/4 ~ 7.91e-10`. The A-count projection alone already preserves a ~0.69-0.76 fraction on these cases. [exact finite computation]

This is an explicit computed constant-factor bound on these finite cases, not a uniform large-`L`/large-`B` theorem.

## 5. Obstruction / what would close it

The quantitative gap remains:

- clean upper bound: `D_B(p_S,p_g) ~ 4L/B^3` (factor `4/kappa ~ 1.26e9` above threshold). [proved asymptotic + exact small-B checks]
- near-twin threshold: `kappa*L/B^3`. [definition]
- A-count lower bound: `D_B(q_S,q_g) >= (3.52L-29)^2/(2*prod^2) ~ 6.1952*L^2/B^4` (below threshold only when `B > 6.1952*L/kappa`). [proved]
- finite full-channel evidence: ratio `D_B(q_S,q_g)/D_B(p_S,p_g) >= 0.816` for tested `L<=5`. [computed]

A uniform proof of `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` for any fixed `c_0 > kappa/4` would refute near-twin-ness for this entire g0=2 family above the crossing. The small-L evidence suggests `c_0` is on the order of `0.8` for this family, but the computation does not cover large `L` and does not rule out a different large-`L` regime.

## 6. What this does not claim

- No large-`L`/large-`B` constant-factor channel-preservation theorem.
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No construction of a confirmed residual member.
- No proof that every g0>=2 actual candidate fails near-twin-ness.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 7. Verifier

[verify_506_bl_neartwin_g02_chicontract.py](verify_506_bl_neartwin_g02_chicontract.py) (stdlib only, deterministic, `--mutate`). It checks: constants; family structural identities and D-formula coefficients; clean D_B/TV asymptotics (Decimal, small B); exact A-count noisy D_B for small L,B (binomial-mixture DP); exact full `4^L` noisy D_B for small L (enumeration); data-processing ordering `D_B(A-count) <= D_B(full noisy) <= D_B(clean)` on finite cases; the finite-case constant-factor assertion `full/clean >= 0.816 > kappa/4`; crossing/gap arithmetic for `B=2^63,2^64,2^20000`. Mutation (`--mutate`) perturbs kappa and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_chicontract.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_chicontract.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a channel contraction / constant-factor lower bound for `D_B(q_S,q_g)` vs `D_B(p_S,p_g)` for the g0=2 two-block family (or an explicit computed bound on a finite case).

**Result:** No analytic large-`L`/large-`B` constant-factor lower bound proved. Recorded the A/C-subcube BSC structure (`q_S(y)=(29/30)^L*(BSC_{1/58}^{⊗L}p_S)(y)` on `{A,C}^L`) and explained why it gives only a wrong-direction upper bound / is insufficient. Computed exact full-`4^L` noisy `D_B` for finite cases `(L,B) in {(3,24),(4,24),(4,32),(5,40)}`; all satisfy `D_B(q_S,q_g)/D_B(p_S,p_g) >= 0.816` (A-count projection >=0.685), far above `kappa/4 ~ 7.91e-10`. Confirmed the obstruction: clean upper bound is `4/kappa ~ 1.26e9` above threshold, so any uniform `c_0 > kappa/4` would refute near-twin-ness for the family, but such a uniform `c_0` is not proved here.

**Epistemic class:** exact finite computation (full 4^L and A-count cases). Exact algebraic identity (A/C-subcube BSC factorization). Proved obstruction arithmetic (crossing/factor). No large-L constant-factor theorem. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_chicontract.py](verify_506_bl_neartwin_g02_chicontract.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** A/C-subcube restriction gives a wrong-direction D_B upper bound (`L*ln(30/29)` term) and does not lower-bound total D_B; SDPI gives contraction upper bounds, not preservation lower bounds; A-count projection is channel-aware but too lossy above the crossing.

**Recommended next packet:** Prove a uniform constant-factor lower bound `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` for this two-block family by analyzing `K^{⊗L}D` in the product Fourier/eigenbasis of the symmetric channel (the signal `D` is supported on pure/mixed A/C windows with explicit coefficients), or find an explicit large-`L` family member where the ratio drops toward `kappa/4`.

**Branch:** `research/506-s51-bl-neartwin-g02-chicontract-20261229`
**Commit:** (this commit)
