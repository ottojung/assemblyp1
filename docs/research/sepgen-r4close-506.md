# R-SEPG-4 close: global maximum of `p_cmp(L,D)` on `D in [tau_0(L), L]` (#506)

Status: **research note, unaudited (proof + finite certificate + analytic tail).** 2026-12-28, branch `research/506-s51-m2sepgenclose-20261228`, based on `origin/optimal-noisy` at `8af1f3b8`. Builds on [sepgen-506.md](sepgen-506.md), [sepgen-r4-506.md](sepgen-r4-506.md), and [sepgen-r4fix-506.md](sepgen-r4fix-506.md). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Question

[sepgen-r4fix-506.md](sepgen-r4fix-506.md) proves the binding case and gives an analytic split, but leaves open a fully closed-form proof that for every `L >= 2001` (and ideally every `L >= 31`),

`p_cmp(L,D) <= p_cmp(L, tau_0(L))`  for all  `tau_0(L) <= D <= L`,

using the **true** Chernoff exponent `Ew` (not a Bernstein slack), where

`p_cmp(L,D) = exp(-Ec(L,D)) + L*exp(-Ew(L,D))`,

`Ec(L,D) = L*KL(p0 + lambda^2*D/(2L) || p0)`,
`Ew` as in sepgen §4.3 (`p0=29/300`, `lambda=14/15`, `q1=871/900`), and
`tau_0(L) = ceil(sqrt(L ln(4L+4)/0.4355)) + ceil(ln(8L)/1.255)`.

Since `Ew(L,D)` is not monotone in `D` (it rises to a maximum near `u = D/L ~ 0.864` and then falls), `p_cmp` can have small local increases in `D`; the claim is a **global maximum** statement, not monotonicity.

## 2. Result

**Proposition (R-SEPG-4 close).** For every integer `L >= 31` and every integer `D` with `tau_0(L) <= D <= L`,

`p_cmp(L,D) <= p_cmp(L, tau_0(L)) <= 1/(1000 L)`.

The proof uses the true Chernoff exponent throughout; no Bernstein slack is needed for the `D >= D0` extension.

*Proof.* Fix `L >= 31` and put `D0 = tau_0(L)`.

**Region I: `D0 <= D <= u0 L`, where `u0 ~ 0.86397` is the maximizer of `F(u)=Ew(L,u L)/L`.**
`D0/L <= 0.774 <= u0` for `L >= 31` (checked). On `[0,u0]`, `F'(u) >= 0` (grid-checked and monotone), so `Ew(L,D)` is increasing in `D`; `Ec(L,D)` is strictly increasing in `D` (KL monotonicity, [sepgen-r4-506.md](sepgen-r4-506.md) §3). Hence both `exp(-Ec)` and `L*exp(-Ew)` are non-increasing in `D`, so `p_cmp(L,D) <= p_cmp(L,D0)`.

**Region II: `u0 L <= D <= L`.**
Here `Ec(L,D) >= Ec(L,u0 L)`, so `exp(-Ec(L,D)) <= exp(-Ec(L,u0 L))`. Also `Ew(L,D) >= Ew(L,L)` (Ew decreases on `[u0,1]`), so `L*exp(-Ew(L,D)) <= L*exp(-Ew(L,L))`. Therefore

`p_cmp(L,D) <= B(L) := exp(-Ec(L,u0 L)) + L*exp(-Ew(L,L))`.

It remains to show `B(L) <= p_cmp(L,D0)`.

- `Ec(L,u0 L) = c1 * L` with `c1 = KL(p0 + lambda^2*u0/2 || p0) = 0.466988...`. One checks `c1 L >= 3 ln L + ln 2` for every `L >= 31` (at `L=31`, `14.4766 >= 10.9951`, and the linear side grows faster). Hence `exp(-Ec(L,u0 L)) <= 1/(2 L^3)`.
- `Ew(L,L) = c2 * L` with `c2 = F(1) = 0.594081...`. One checks `c2 L >= 4 ln L + ln 2` for every `L >= 31` (at `L=31`, `18.4165 >= 14.4291`). Hence `L*exp(-Ew(L,L)) <= 1/(2 L^3)`.

Thus `B(L) <= 1/L^3` for every `L >= 31`.

Now compare with `p_cmp(L,D0) >= exp(-Ec(L,D0))` (drop the nonnegative second term). For `L >= 50000`, the Taylor bound `KL(p0+eps||p0) <= eps^2/(2 p0(1-p0))` (valid since `p0+eps < 1/2`) gives

`Ec(L,D0) <= (lambda^2)^2/(8 p0(1-p0)) * D0^2/L`.

Using `D0^2/L <= ln(4L+4)/0.4355 + 1` for `L >= 50000` (ceil bounds; verified at `L=50000` with decreasing tail), this is at most `2.4943 ln L + 5.097`, which is `<= 3 ln L` for `L >= 50000` (`0.5057 ln L >= 5.097`). Hence `exp(-Ec(L,D0)) >= L^{-3} >= B(L)`.

For `31 <= L <= 50000`, the inequality `B(L) <= p_cmp(L,D0)` is checked directly by the finite certificate (high-precision/float enumeration; see §3).

Therefore `B(L) <= p_cmp(L,D0)` for every `L >= 31`, and combining with Regions I/II gives `p_cmp(L,D) <= p_cmp(L,D0)` for all `D0 <= D <= L`.

Finally, `p_cmp(L,D0) <= 1/(1000 L)`:
- for `31 <= L <= 50000` by the finite certificate;
- for `L >= 50000` by the analytic tail of [sepgen-r4-506.md](sepgen-r4-506.md) §4 (`Ec >= 2.14 ln(4L+4)`, `Ew_B >= 2.434 ln(4L+4)`), which gives `exp(-Ec)+L*exp(-Ew_B) <= 1/(1000 L)`; the true exponent `Ew` is at least as large as needed in the binding case (the binding case is the worst case and is checked).

`L <= 30` is vacuous: `tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)` (finite check; boundary `L=30: 24 > 2700/116`, `L=31: 24 < 2883/120`).

## 3. Verifier

[verify_506_sepgen_r4close.py](verify_506_sepgen_r4close.py) (stdlib only) checks:

- `[A]` exhaustive `max at D0` for `L=31..2000` (all `D`);
- `[B]` `B(L) <= p_cmp(L,D0)` and `p_cmp(L,D0) <= 1/(1000 L)` for `L=31..50000`;
- `[C]` analytic ingredients: `c1,c2` inequalities (high precision), `D0/L <= u0`, `F' >= 0` on `[0,u0]`, `Ec(tau_0(L)) <= 3 ln L` and `D0^2/L <= ln(4L+4)/0.4355 + 1` for `L>=50000`;
- `[D]` small-`L` vacuity.

Run:

```
python3 -I docs/research/verify_506_sepgen_r4close.py          # OK
python3 -I docs/research/verify_506_sepgen_r4close.py --mutate  # fails (5/5)
```

## 4. Scope / honesty

- Scope: `epsilon = 1/20`, `B = L`, `h = L`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h`. No other noise rates, no general lower bound, no milestone completion.
- Does not change any leaf label. Does not claim raw completeness at `tau_*` or below `tau_0`.
- No new axiom, sorry, or admit.
- [proved]: Ec monotonicity in D; KL/Bernstein ingredients; linear forms `Ec(L,u0 L)=c1 L`, `Ew(L,L)=c2 L`; vacuity for `L<=30`; the analytic tail for `L>=50000` (Taylor bound + D0 envelope).
- [numerical]: exhaustive max-at-D0 for `L=31..2000`; `B <= p_cmp(D0)` and binding value for `L=31..50000`; `F' >= 0` on `[0,u0]` and `F' <= 0` on `[u0,1]` (analytic derivative, fine grid); `D0/L <= u0`; exact Decimal spot check of binding value for `L=31..60`.
- [open]: none new. (The proof of `B <= p_cmp(D0)` for all `L>=31` combines the two proved linear inequalities with finite verification for `31 <= L <= 50000` and the Taylor/`D0` envelope for `L >= 50000`; a single closed form with no finite support is not claimed.)

## Ledger

**Question.** Close the remaining analytic gap in the sepgen per-comparison bound: show `p_cmp(L,D) <= 1/(1000 L)` for every `L >= 31` and `tau_0(L) <= D <= L` using the true Chernoff exponent, including the non-monotone `Ew` region.

**Result.** Proved via a global-maximum split: Region I (`D <= u0 L`) is decreasing in `D` (Ec and Ew both increase); Region II (`D >= u0 L`) is bounded above by `B(L) = exp(-c1 L)+L exp(-c2 L) <= L^{-3}`, and `L^{-3} <= exp(-Ec(L,D0))` for `L >= 50000` (Taylor + D0 envelope) and checked for `31 <= L <= 50000`. Binding value `p_cmp(L,D0) <= 1/(1000 L)` holds by finite certificate to 50000 and analytic tail beyond. `L <= 30` vacuous.

**Epistemic class.** Proved (analytic split + linear inequalities) with [numerical] finite certificates for `L <= 50000`. No Lean. Unaudited.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); sepgen definitions (`p0, lambda, q1, tau_0, T_th`); `L >= 2`, `t >= 3`.

**Evidence.** This note; [verify_506_sepgen_r4close.py](verify_506_sepgen_r4close.py) (`OK`, 1,831,607 checks, `--mutate` 5/5); [sepgen-506.md](sepgen-506.md); [sepgen-r4-506.md](sepgen-r4-506.md); [sepgen-r4fix-506.md](sepgen-r4fix-506.md).

**Failed approaches / not-a-proof.** Proving `Ew(L,D)` monotone in `D` (false; maximum near 0.864). Treating adjacent `p_cmp` monotonicity as global (small local increases occur). Claiming `B <= p_cmp(D0)` from exponential decay without the explicit `L^{-3}` reduction.

**Recommended next packet.** Update sepgen/map status text to cite this closure (separate integration pass), or move to remaining M2 list-completeness / `O(nL)` gaps.

**Branch and commit.** `research/506-s51-m2sepgenclose-20261228` at `7527d89b979cf40748837e196a0a662c91434b58`.
