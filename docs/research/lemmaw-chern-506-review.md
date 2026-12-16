# Independent audit of `lemmaw-chern-506.md` (#506, milestone 2, O7): PASS with repairs R-CH-1--R-CH-9

Status: **audit review**. Session 50, 2026-12-16, branch
`research/506-s50-o7chernaudit-20261216`, based on
`origin/research/506-s50-o7chern-20261216` (tip `fcb44551`) with
`origin/optimal-noisy` merged in. Audited: the note
[lemmaw-chern-506.md](lemmaw-chern-506.md) (486 lines as received), its
finite verifier [verify_506_lemmaw_chern.py](verify_506_lemmaw_chern.py),
and the O7 gap-map entry in [m2-gap-map-506.md](m2-gap-map-506.md)
(lines 3586--3607 as received).

Scope of this audit: exactly `epsilon = 1/20`, the #506 milestone-2 scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Nothing here closes O7, upgrades a leaf or proves a general lower bound;
E27 keeps its `OPEN` label.

Method: line-by-line proof reading; the audited imports
(J10), (J5), (JNEAR), (JMU), (JMUb) read at their recorded scopes in
[lemmaw-span-506.md](lemmaw-span-506.md),
[psound-wide-506.md](psound-wide-506.md),
[lemmaw-near-506.md](lemmaw-near-506.md) and
[lemmaw-mu-506.md](lemmaw-mu-506.md), the last with its repairs
R-MU-1--R-MU-9 [lemmaw-mu-506-review.md](lemmaw-mu-506-review.md);
every finite and numerical claim recomputed from scratch in
[verify_506_lemmaw_chern_audit.py](verify_506_lemmaw_chern_audit.py)
(standard library only, exact integers and `Fraction`s, no code shared
with the packet verifier, no floating point in any decision). The
transcendental constants are bounded by explicit rational Taylor
intervals.

## 0. Verdicts

| item | claim | verdict |
| --- | --- | --- |
| 1 | Class DF0 (read-independent thresholds, candidate-only subsets, `u = 3`, `B = 2L+12`, `n = poly(L)`) and the threaded-gap subclass: definitions precise, class exactly what the theorems use | **PASS with repairs** (R-CH-7: `m'` undefined and the witness pair unstated; DF0 itself is exactly class DF, not larger or smaller) |
| 2 | Lemma 2.1, the envelope `eta_L = (59/56)^L 59^{-(K_L+1)}` with `e^{-gamma L}/59 <= eta_L <= e^{-gamma L}`, and the imports (J10), (J5), (JNEAR), (JMU), (JMUb) at their audited scopes (MU as repaired by R-MU-1--9) | **PASS with repairs** (R-CH-4: MU-obs is overstated as ruling out every `phi`-gap at Hoeffding scale; Lemma 2.1 and the other four imports are correct at their scopes) |
| 3 | CHERN-1--3 and Lemma 4.1: far-average Bernstein tails at `eta_L/sqrt(n)` with explicit `s_H`, `s_B`; `Pdec = A + B`; inert above-window; below-window incomplete; all-above unsound; completeness forces `ell_w < phi_g + s_H`; soundness fails unless a `phi`-gap of size `s_H + s_B` is threaded; the textbook Bernstein statement with exact hypotheses and constants | **PASS with repairs** (R-CH-1: the centred range is `(60/59) eta_L`, not `eta_L`, so the displayed Bernstein constant is wrong, though both tail conclusions survive; R-CH-2: `U_w - eta_L >= 1/m'` is not what the hypotheses give, only `>= 0`; R-CH-3: near spikes have sign `(-1)^k`, not always positive; R-CH-5: threading is necessary, not equivalent to separation; R-CH-6: the (iii) hypothesis is the weak in-window one) |
| 4 | Scope: obstruction only for DF0 outside the threaded-gap subclass; Bernstein-scale `phi`-margin and far-average anti-concentration labelled open; O7 OPEN; E27 unchanged; no general lower bound; no other leaf upgraded | **PASS** (R-CH-8 narrows one "no near-spike route" sentence; scope lock respected, no claim upgraded) |
| 5 | The packet verifier: rerun, 233 checks test the stated claims and are not vacuous | **PASS with repairs** (R-CH-9: 14 checks of `mu == far_t/far_p` were tautologies by construction and one sign check was guarded; replaced by substantive unguarded checks, count unchanged at 233; independent audit verifier 72,583 exact checks) |

AUDIT-STATUS: <<item 1 **PASS with repairs** (DF0 = DF exactly: candidate-only T(g) subset supp(p_g), read-independent tau_w, header L <= |g| <= U, u = 3, B_L = 2L+12, n_L >= C0 N*(B_L,L,1/8); R-CH-7: m' = |g| is undefined and p_g >= 1/m', |T(g)| <= m' <= 2L+12 hold for the fixed in-class two-run witness candidates, which is how the obstruction instantiates g; the threaded-gap subclass is exactly the complement of the obstructed cases and is delimited, not closed); item 2 **PASS with repairs** (Lemma 2.1 correct: |F| <= eta_L, E F^2 <= eta_L^2, eta_L/e^{-gamma L} = 59^{frac(L/25)-1} in [1/59,1], eta_L <= eps_L/2 at L >= 100; J10 Lemma Typ, J5 Lemma Upoly, JNEAR NearDF setup, JMU Theorem MU/gamma >= 11/100/e^{11/4} <= 16/window decomposition correct at their audited scopes, and the unnormalised e^{-gamma L} form is the R-MU-4-compliant one; R-CH-4: MU-obs rules out the sufficient mu-condition with constant 2 sqrt(32), not every phi-gap); item 3 **PASS with repairs** (all proof lines rechecked; R-CH-1: centred range of F is exactly (60/59)eta_L, so Bernstein gives 2 exp(-n t^2/(2 eta_L^2 + (40/59) eta_L t)), and both s_H (tail 1/32) and s_B (tail 1/(32|T|) under 49n >= 24+4 bitlen) still follow; R-CH-2: U_w - eta_L >= 2/m' - 2/(2L+12) >= 0 only; R-CH-3: near spikes have sign (-1)^k; R-CH-5: threading is necessary, not sufficient; R-CH-6: (iii) only needs tau_w >= p_g - eps_L, and Lemma 4.1's rejection sentence holds on Z_w; the conclusions of CHERN-1--3 and Lemma 4.1 stand); item 4 **PASS** (O7 stays OPEN, E27 unchanged, Section 6 labelled open, no general lower bound, no other leaf upgraded, scope lock respected; R-CH-8 withdraws "no near-spike route is left open"); item 5 **PASS with repairs** (packet verifier reruns OK (233 exact checks) in about 0.6 s, not vacuous overall after R-CH-9; independent audit verifier 72,583 exact checks, no shared code)>>

No item is a FAIL. Lemma W and O7 stay **OPEN**; E27 keeps its label.

## 1. Item 1 - Class DF0 and the threaded-gap subclass

Class DF0 is defined as class DF of lemmaw-near Section 1.1. Reading the
source, class DF specifies: `T(g) subset supp(p_g)` with `T` a function
of `g` only, deterministic read-independent thresholds
`tau_w = tau(g,w,n,u,L) >= 0`, acceptance
`|Pdec(w) - p_g(w)| <= tau_w` for every `w in T(g)` together with the
header `L <= m <= U`. The note's list (candidate-only subsets,
read-independent thresholds, the acceptance form) is exact, and run at
`u = 3`, `B_L = 2L+12`, `n_L = ceil(4 C0 B_L^4 (B_L+3)) >=
C0 N*(B_L,L,1/8)` (by J5) these are exactly the parameters of
lemmaw-near Section 1.2. Nothing is added or dropped: read-dependent
variants stay outside, as does `U < L`.

The threaded-gap subclass is defined in (iv) relative to a pair
`(S, g)` and a coordinate `w`: `phi_S(w) - s_B(n,|T|) < ell_w < phi_g(w) + s_H(n)`.
It is a subclass of DF0 checks (a property of the threshold vector at one
pair). The note says explicitly that it is delimited, not closed, and
Section 6 items 1--2 leave the margin and the anti-concentration open.
That matches what (iii)--(iv) prove: a complete and sound check must be in
it, and nothing here shows any check is.

The one defect is notational (R-CH-7): `m'` appears in Section 3 (and
`|T| <= m'` in (iv)) without a definition, and the inequalities
`p_g(w) >= 1/m'`, `|T(g)| <= m' <= 2L+12` are only justified for the fixed
in-class witness candidate `g` of length at most `2L+12` (the two-run
words of (J6)), not for an arbitrary candidate up to the dispatch ceiling
`U`. The class of checks is all of DF0; the obstruction picks the pair.
The note now says so.

Verdict: **PASS with repairs**.

## 2. Item 2 - Lemma 2.1, the envelope, and the imports

**Lemma 2.1.** `|F| <= eta_L` is immediate from `k >= K_L+1`; squaring
gives `E F^2 <= eta_L^2`. The ratio computation is exact:
`eta_L / e^{-gamma L} = 59^{L - K_L - 1 - 24L/25} = 59^{frac(L/25)-1}`,
because `e^{-gamma L} = 56^{-L} 59^{24L/25}`; the exponent lies in
`[-1, 0)`, so the ratio lies in `[1/59, 1]`. (Equivalently,
`eta_L = (59/56)^L 59^{-(K_L+1)} = 56^{-L} 59^{24q+r-1}` with
`L = 25q+r`, which is an exact integer identity, checked for
`L = 2..400` in the audit verifier.) Finally
`eta_L <= e^{-gamma L} <= e^{-11L/100} = eps_L e^{-L/100} <= eps_L/2`
for `L >= 100`, since `e^{L/100} >= 2` follows from `e >= 5/2` at
`L >= 100`. All exact.

**Imports.**
- (J10) Lemma Typ: `Pr[k <= L/25] <= e^{-L/1250}` and `|T_w(Y)| <= e^{-L/10}`
  on `{k > L/25}` - used exactly as stated (CHERN-2, and the
  `Z_w` language). Audited scope respected.
- (J5) Lemma Upoly: `N*(B,L,2^{-u}) <= 4B^4(B+u)` for `B >= L >= 2`,
  `u >= 3` - used only through `n_L >= C0 N*(B_L,L,1/8)`; correct.
- (JNEAR) Theorem NearDF and Section 1.2: the `(T-N)/(T-D)` regime,
  `B_L`, `n_L`, `u = 3`; the SD/PD_c floors above the window and the
  `p_g`-scaled rules below it. The (T-D) condition is
  `n_L m' e^{-L/1250} <= 1/8` and the per-coordinate form
  `n_L e^{-L/1250} <= 1/(8m') <= 1/16`; the note uses exactly these.
- (JMU) Theorem MU, `gamma >= 11/100`, `e^{11/4} <= 16`, the
  Poisson-binomial window decomposition: used in Lemma 2.1
  (`gamma >= 11/100`), in the `s_H` certificate (`e^{11/4} <= 16` gives
  `ln 64 >= 33/8`), in the comparison
  `|phi_g - phi_S| <= 2 e^{-gamma L}`, and in the two-run instances.
  The unnormalised `e^{-gamma L}` (no `10/9` denominator) is exactly the
  R-MU-4-compliant form.
- (JMUb) Corollary MU-obs: the note's parenthetical in Section 1 is
  correct ("the Hoeffding-scale sufficient `mu`-separation condition
  fails at `n = C N*`"), but the comparison paragraph in Section 4
  turned it into "no `phi`-gap can be exploited at Hoeffding scale".
  MU-obs is about the sufficient condition with its constant
  `2 sqrt(32)` at `L >= 2880/5000`, `C <= 10^13`, `B <= 4L`; it does not
  exclude every use of a `phi`-gap. Narrowed (R-CH-4).

Verdict: **PASS with repairs**.

## 3. Item 3 - CHERN-1--3 and Lemma 4.1, line by line

### 3.1 CHERN-1 (Bernstein far average)

The proof structure is right: `A - phi` is an average of `n` iid
mean-zero summands with `Var(F) <= eta_L^2`, and Bernstein gives an
exponential tail at scale `eta_L/sqrt(n)`. The one incorrect constant is
the centred range.

The exact values of `F` are
`(59/56)^L (-1)^j 59^{-(K_L+1+j)}` for `0 <= j <= L-K_L-1`, so
`max F = eta_L`, `min F = -eta_L/59` (or the mirror when `K_L+1` is odd)
and the centred range is `eta_L (1+1/59) = (60/59) eta_L`, **not**
`eta_L`. The textbook statement (independent `X_i`, `E X_i = 0`,
`|X_i| <= D`, `sum E X_i^2 <= v`) gives
`2 exp(-n t^2/(2 eta_L^2 + (40/59) eta_L t))`. The packet verifier's own
value-set check is not part of its `[A]` block: `[A]` only tests
`K M = I` and `eta` identities, so this constant was not otherwise
checked.

Both tail conclusions survive with the corrected constant:
- `s_H(n) = 3 eta_L sqrt(ln 64/n)`: the exponent is
  `9 Lambda/(2 + (120/59) sqrt(Lambda/n))` with
  `Lambda = ln 64 in [33/8, 42/10]`; `sqrt(Lambda) <= 21/10` gives
  `(120/59) sqrt(Lambda) <= 4.272 <= 7`, so the exponent is `>= Lambda`
  and the tail `<= 2/64 = 1/32` for every `n >= 1`.
- `s_B(n,T) = 3 eta_L sqrt(ln(64|T|)/n)`: the exponent is `>= Lambda`
  when `sqrt(Lambda/n) <= 413/120`, i.e. `Lambda <= 170569 n/14400`.
  Under `49n >= 24 + 4 bitlen(|T|)` and
  `Lambda <= 4.2 + (7/10) bitlen(|T|)` (`ln |T| <= bitlen(|T|) ln 2`,
  `ln 2 <= 0.7`), one gets
  `Lambda <= 4.2 + (7/10)(49n-24)/4 <= 11.845 n`
  because `170569/14400 = 11.845...`. The note's text used
  `ln z <= log2 z`, which gives only `Lambda <= 6 + bitlen` and does not
  suffice with the corrected constant; the sharper `ln|T|` line does
  (R-CH-1). The condition `49n >= 24 + 4 bitlen(|T|)` is therefore kept.

The upper-side sentence "the threshold `U_w` needs no tail bound" is
correct in substance: on `Z_w`, `A(w) <= eta_L` pointwise.

### 3.2 CHERN-2 (decomposition)

`Pdec = A + B` and `B = 0` on `Z_w` are exact. `|Pdec| <= eps_L` on `Z_w`
is (J10). `Pr_x[Z_w^c] <= n e^{-L/1250}` is the union bound over reads of
Lemma Typ; `<= 1/16` uses the per-coordinate (T-D) form. The joint bound
`|T(g)| n e^{-L/1250} <= 1/8` is (T-D) with `|T(g)| <= m'`.

One wording defect (R-CH-3): a near read contributes
`(59/56)^L (-1/59)^k / n` with `k <= L/25`, a huge spike of sign
`(-1)^k`; it is positive only for even `k` (negative for odd `k`). The
argument does not need positivity: on `Z_w` the near part is zero, and off
`Z_w` the near event is counted in `Pr[Z_w^c]` under both truths. The
conclusions (both sides reduce to `A` plus counted terms) stand.

The `U_w` line is the second defect (R-CH-2): with
`p_g(w) >= 1/m'` and `eps_L + eta_L <= 2/(2L+12)` one only gets
`U_w - eta_L >= 2/m' - 2/(2L+12) >= 0` (equality possible at
`m' = 2L+12`), not `>= 1/m'`. The proof uses only the non-strict bound
`A(w) <= eta_L <= U_w`.

### 3.3 CHERN-3 and Lemma 4.1

- (i) is correct: on `Z_w`, `|Pdec - p_g| >= p_g - eps_L > tau_w`, so
  `Z_w` is contained in rejection and completeness fails since
  `Pr[Z_w^c] <= 1/16 < 7/8`. The fixed-`kappa` corollary follows from
  `(1-kappa) p_g(w) > eps_L` on the witness support, and the finite
  instances plus the induction are exact.
- (ii) is correct: on `cap_w Z_w` (probability `>= 7/8` by (T-D)) every
  tested coordinate accepts under every truth.
- (iii): the proof is correct as written, but it uses only
  `tau_w >= p_g(w) - eps_L` for all tested `w` (the mixed case), not that
  every threshold is in-window; the statement is narrowed (R-CH-6). The
  chain `reject_w contains Z_w cap {A < ell_w}`,
  `Pr[reject_w] >= Pr[A < ell] - Pr[Z_w^c] >= 31/32 - 1/16 > 1/8` is
  correct.
- (iv): the union bound decomposition is correct. `Pr_S[A < ell_w]`
  is `<= 1/(32|T|)` per coordinate by CHERN-1 under
  `ell_w <= phi_S - s_B`; the upper terms vanish on `Z_w` by Section 3;
  the near terms are already inside `sum_w Pr_S[Z_w^c] <= 1/8`. Total
  `>= 27/32 > 1/8`, so soundness fails. The contrapositive gives the
  threading condition, which is necessary and not sufficient (R-CH-5:
  Section 6 item 1 said "equivalently").
- Lemma 4.1: both inert-coordinate statements are correct. The closing
  sentence "can only reject a wrong truth at an in-window coordinate" is
  qualified to the far event `Z_w` (R-CH-6); off `Z_w` the near event is
  counted.

### 3.4 The textbook Bernstein statement

The note now states it with its exact hypotheses: independent `X_i`,
`E X_i = 0`, `|X_i| <= D` almost surely, `sum E X_i^2 <= v`, and
`Pr[|sum X_i| >= s] <= 2 exp(-s^2/(2v + 2Ds/3))`. The application is
`X_i = F(Y_i) - phi_x(w)`, `D = (60/59) eta_L`, `v = n eta_L^2`. With the
repaired `D` this is exactly the standard statement; with `D = eta_L` it
was not.

## 4. Item 4 - Scope

- The conclusion is an obstruction for DF0 outside the threaded-gap
  subclass only. The note says so in Section 6 and in the Ledger; the
  threaded subclass is delimited by (iv) and left open in items 1--2.
- Section 6 items 1--2 (the `phi`-margin and far-average
  anti-concentration) are labelled open in a separate section, and no
  claim in Sections 2--5 depends on them. The `[C]` margin is labelled
  evidence only.
- O7 stays **OPEN** in the note and in the gap-map entry; E27 keeps
  `LABEL: OPEN` (unchanged by this audit); no other leaf is upgraded.
- No general lower bound and no milestone completion are claimed; the
  scope lock (exactly `epsilon = 1/20`, unknown `h` and `B`, uniformity in
  `B >= L` and `0 < delta <= 1/8`) is respected. No runtime claim is made
  (none is needed for this statistical obstruction).
- R-CH-8: Section 6 item 3 said "No near-spike route is left open by
  (i)--(iv)". The near-event asymmetry between `S` and `g` is counted,
  not separated; the sentence is withdrawn and the item now says what is
  shown (near spikes cannot by themselves supply the `7/8` rejection,
  and their probability is `<= 1/8` under every truth).

Verdict: **PASS**.

## 5. Item 5 - The packet verifier

`python3 docs/research/verify_506_lemmaw_chern.py` prints
`OK (233 exact checks)` in about 0.6 s. It uses exact `Fraction`/integer
arithmetic only (the one `math.factorial` is exact), no randomness and no
floating point in a decision. Block by block: `[A]` channel inverse,
envelope values, the 25-step decay and `16*59^24 <= 56^25`; `[B]` the
`e`/`ln 2` certificates, the `s_H`/`s_B` constant comparisons, Bernstein
exponent instances and tail conversions; `[C]` two-run instances;
`[D]` the `kappa` instances; `[E]` the regime constants.

Defects found (R-CH-9): in `[C]`, the 14 checks `mu == far_t / far_p` are
tautologies - `far_data` returns `mu = far_t / far_p` - and the sign check
runs only `if mu != 0`. I replaced the tautologies by a comparison of
`mu` with the far mean over the far mass computed from the aggregate
mismatch law, and made the sign check unguarded (`mu != 0` is part of it);
the count stays 233 and every instance passes. The remaining checks are
substantive instances of the stated constants (some are weak but true
instances, e.g. the positive `eta_L` loop); the all-parameter statements
are the note's theorems, re-derived independently in my verifier.

Verdict: **PASS with repairs**.

## 6. Repairs applied

All applied inline in [lemmaw-chern-506.md](lemmaw-chern-506.md) and
summarised in its new Section 9 ("Audit repairs (2026-12-16)"):

- **R-CH-1** Bernstein centred range `eta_L` -> `(60/59) eta_L`; display
  constant `2 eta_L/3` -> `(40/59) eta_L`; `s_B` conversion uses
  `ln|T| <= (7/10) bitlen(|T|)` (condition `49n >= 24 + 4 bitlen` kept);
  scale remark corrected.
- **R-CH-2** `U_w - eta_L >= 1/m'` -> `>= 0` (equality possible).
- **R-CH-3** near spikes: sign `(-1)^k`, not always positive.
- **R-CH-4** MU-obs scope: the sufficient `mu`-condition, not every
  `phi`-gap.
- **R-CH-5** threading is necessary, not equivalent to separation.
- **R-CH-6** Theorem CHERN-3(iii) hypothesis is the weak in-window one;
  Lemma 4.1's rejection sentence is qualified to `Z_w`.
- **R-CH-7** `m' = |g|` defined; the `m' <= 2L+12` bounds are for the
  fixed in-class two-run witness candidates.
- **R-CH-8** Section 6 item 3: near-event asymmetry counted, not
  separated; "no near-spike route" withdrawn.
- **R-CH-9** packet verifier `[C]`: tautologies replaced, sign check
  unguarded, count 233 unchanged.

No mathematical conclusion of the note is withdrawn: the envelope, the
`1/32` and `1/(32|T|)` tails, the below-window/above-window obstructions,
the completeness consequence and the threading criterion all stand with
the repaired constants.

## 7. Independent audit verifier

`python3 docs/research/verify_506_lemmaw_chern_audit.py` prints
`OK: 72583 independent audit checks` in about 3 s. It shares no code with
the packet verifier and uses a different representation (integer
mismatch polynomials over `60^L`, exact integer identities for the
envelope, rational Taylor intervals for `e`). Blocks:
`[1]` channel inverse and the per-read transform (exhaustive at `L = 2`,
swept at `L = 3`); `[2]` `eta_L = 56^{-L} 59^{24q+r-1}`, the 25-step decay,
`16*59^24 <= 56^25`, and `eta_L <= eps_L/2`; `[3]` the exact centred range
`(60/59) eta_L` for `L = 2..80`, the `s_H` and `s_B` exponent certificates
with that range, and the tail conversions; `[4]` the alternating-sum
identities of Lemma 2.4 exhaustively at `L = 2,3,4` and Lemma Typ binomial
instances; `[5]` the upper-side base at residues `5000..5024`, the
induction step, and the equality case of R-CH-2; `[6]` two-run far means
via the aggregate law and the Lemma 2.4 form of Theorem 2.5, the mean
identity, `|phi| <= eta_L`, the sign and the margin; `[7]` the `kappa`
instances; `[8]` the obstruction regime: header, (T-D) for `m' = 2L+12`
and for every `|T| <= U`, `s_B` validity, and the `U`-based upper-side
bound; `[9]` text and scope checks (repairs present, O7 open, E27
`LABEL: OPEN`, the gap-map `AUDIT-STATUS`).

## 8. Epistemic summary

- Independently re-proved here: Lemma 2.1 and the envelope, the `s_H`
  and `s_B` tail consequences with the corrected Bernstein range, the
  `Z_w` decomposition, the (i)/(ii)/(iii)/(iv) chains of CHERN-3 and
  Lemma 4.1, and the finite instances.
- Relied on as audited imports at their recorded scopes: Lemma Typ,
  Lemma Upoly, Theorem NearDF's window setup, Theorem MU, `gamma >= 11/100`,
  `e^{11/4} <= 16`, the window decomposition, Corollary MU-obs. I read
  their audits; I did not re-prove them (the `e` constants used are
  re-proved from Taylor bounds).
- Not decided, labelled open: the Bernstein-scale `phi` margin, the
  far-average anti-concentration, the near-event asymmetry, and every
  other residue of Section 6.
- Finite evidence only: the two-run `L = 4..10` margins (in class only at
  `L = 10`), the `kappa` instances at `L = 100, 200, 300`.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-CH-1--R-CH-9; no FAIL, no mathematical conclusion withdrawn).
