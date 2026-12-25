# R-SEPG-4 verification note: sepgen per-comparison bound for every `L` (#506)

Status: **research note (proof-hygiene verification; explicit constants and finite verifier).** 2026-12-25, branch `research/506-s51-sepgenbound-20261225`, based on `origin/optimal-noisy`. This is a concise verification/clarification note for the sepgen per-comparison bound. It does **not** claim milestone 2 completion, does not change leaf labels, and does not claim a global lower bound. Full proof and audit history are in [sepgen-r4-506.md](sepgen-r4-506.md) and [sepgen-r4-506-review.md](sepgen-r4-506-review.md).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (`epsilon = 1/20`, `B = L`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h = L`).

## 1. Bound being verified

For the sepgen anchor-Hamming generator, a wrong relative shift with separation `D := D(S,s) >= tau_0(L)` has per-comparison failure probability

`p_cmp(L,D) <= exp(-Ec(L,D)) + L * exp(-Ew(L,D))`.

The generator needs

`p_cmp(L,D) <= 1/(1000 L)`.

Constants (from [sepgen-506.md](sepgen-506.md) sections 1 and 4.3):

- `p0 = 29/300`
- `lambda = 14/15`, `lambda^2 = 196/225`, `lambda^4 = 38416/50625`
- `q1 = p0 + lambda^2 = 871/900`
- `tau_0(L) = ceil(sqrt(L * ln(4L+4) / 0.4355)) + ceil(ln(8L) / 1.255)`
- `T_th = p0 * L + lambda^2 * D / 2`
- `Ec(L,D) = L * KL(p0 + lambda^2*D/(2L) || p0)`
- `Ew(L,D)` is the explicit Chernoff exponent in [sepgen-506.md](sepgen-506.md) section 4.3 and [verify_506_sepgen.py](verify_506_sepgen.py).

## 2. Result for every `L >= 2`

- **`2 <= L <= 30`:** the `tau_0`-separated class is empty because `tau_0(L) > 3 L^2/(4(L-1))`. The sepgen theorem is vacuously satisfied. Finite check: boundary `L = 30` gives `24 > 2700/116 = 23.276...`; `L = 31` gives `24 < 2883/120 = 24.025...`.
- **`31 <= L <= 50000`:** at the binding separation `D0 = tau_0(L)`, `p_cmp(L,D0) <= 1/(1000 L)`. This is checked exhaustively for every integer in the range; worst observed `p_cmp * L = 0.000266...` at `L = 35`, `D = 25`.
- **`L >= 50000`:** the same binding bound follows from an analytic KL/Bernstein tail. The KL second-derivative bound gives `Ec >= 2.14 * ln(4L+4)`, so `exp(-Ec) <= 1/(2000 L)`. Bernstein's inequality gives `Ew_B >= 2.434 * ln(4L+4)`, and the coefficient gap closes for all `L >= 50000` because `0.434 * ln(50000) = 4.696 > 4.227`; hence `L * exp(-Ew_B) <= 1/(2000 L)`. Therefore `p_cmp <= 1/(1000 L)`.

For `D > D0`, the proof uses the monotone Bernstein upper bound `exp(-Ec(L,D0)) + L * exp(-Ew_B(L,D0))`; the correct-tail exponent `Ec` is proved monotone in `D`, while true-Chernoff `Ew` monotonicity is only sanity-checked. The theorem's use needs only `D(S,s) >= tau_0(L)`, which is the binding case above.

## 3. Verifier

Run:

    python3 -I docs/research/verify_506_sepgen_bound.py

Expected: `OK sepgen-bound: ...` with exhaustive range `31..50000`, worst `p_cmp*L = 0.000266` at `L = 35`, and analytic tail `L >= 50000`.

Mutation check:

    python3 -I docs/research/verify_506_sepgen_bound.py --mutate

Expected: `4/4` mutations caught.

The broader original verifier remains valid:

    python3 -I docs/research/verify_506_sepgen.py

## 4. Scope and non-claims

- This note verifies the sepgen per-comparison bound at the binding separation used by the generator. It does not prove raw completeness at `tau_*` or below `tau_0`, does not close milestone 2, and does not change any leaf label.
- No new axiom, `sorry`, or `admit` is introduced.
- The finite certificate is explicit computation, not a sparse sample; the analytic tail is an ordinary inequality proof.

## Ledger

**Question.** Verify/clarify the sepgen per-comparison bound `p_cmp(L,D) <= 1/(1000 L)` for every `L >= 2` and `D >= tau_0(L)`, with explicit constants.

**Result.** For `L <= 30` the class is vacuous; for `31 <= L <= 50000` the binding bound is exhaustively checked; for `L >= 50000` it follows from the KL/Bernstein tail. The uniform-in-`D` extension is stated only as a monotone Bernstein upper bound.

**Epistemic class.** Elementary analysis (KL, Bernstein) plus exhaustive finite computation (49970 binding cases); no Lean.

**Assumptions.** Scope lock (`epsilon = 1/20`, `B = L`, `h = L` unknown); sepgen definitions (`p0`, `lambda`, `q1`, `tau_0`, `T_th`).

**Evidence.** This note; [verify_506_sepgen_bound.py](verify_506_sepgen_bound.py) (`OK`, `--mutate 4/4`); [verify_506_sepgen_r4.py](verify_506_sepgen_r4.py); [sepgen-r4-506.md](sepgen-r4-506.md).

**Failed approaches.** None new; this note records verification only. Pinsker-only and Hoeffding-only bounds are too weak, as recorded in [sepgen-r4-506.md](sepgen-r4-506.md).

**Recommended next packet.** Continue the remaining M2 list-completeness/O(nL) gaps named in HANDOVER priority 5; no milestone-completion claim is made here.

**Branch.** `research/506-s51-sepgenbound-20261225`

**Commit.** tip of this branch (hash reported in the final ledger)
