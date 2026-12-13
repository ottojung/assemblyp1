# Independent audit of the span-`p` residual note (leaf O1) (#506, milestone 2)

Status: **independent audit; PASS with repairs R1-R10, applied on this
branch; no Lean; no manuscript change.** Session 50, 2026-12-13, branch
`research/506-s50-x7resaudit-20261213`, based on
`origin/research/506-s50-x7res-20261213` at `dd675e8f` (with
`origin/optimal-noisy` merged first). Audited object:
[x7-residual-506.md](x7-residual-506.md) with
[verify_506_x7_residual.py](verify_506_x7_residual.py), against leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md),
[x7-q3-506.md](x7-q3-506.md) and [x7-q3-audit-506.md](x7-q3-audit-506.md)
Secs. 7-8, and the imported monotone-lap certificate. Exactly
`epsilon = 1/20`; milestone 2 is **not** claimed and O1 stays OPEN
(Sec. 9).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion independent verifier (own code, standard library only; exact
integers/Fractions; no shared code with the note's verifier):
[`verify_506_x7_residual_audit.py`](verify_506_x7_residual_audit.py)
(92 checks). It recomputes every constant from its definition, re-derives
the variance bound with the overlap correction of R1 and checks it by
exact enumeration of `Z` on small instances, re-checks the guard
arithmetic analytically, recomputes the `L=400` family and both censuses
from scratch, tests the arm mechanism under independent per-cycle laps,
and tests Lemma 2.1(1) on every Euler spelling of `c_{H+}` for the small
residual truths. The note's own verifier was also rerun in full and
passes (82 checks).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Quantifiers: `h`, `B >= L`, `u >= 3` (hence `0 < delta <= 1/8` in composition), truth `S`; estimator knows neither `h` nor `B` | **PASS** (Sec. 1) |
| 2 | Lemma 2.1: mismatch exists; `d_H` constant; no varying edge matches | **PASS** (Sec. 2) |
| 3 | Lemma 2.2: `E[Z] = d/h`, `Var(Z) <= 16/q + d^2/q^2` | **PASS with repairs** (disjointness proof step, R1; Sec. 2) |
| 4 | (P-sound) of the span-`p` arm (Theorem 2.3) | **PASS with repairs** (scale must be `52500 C_eff`, R2; Sec. 2) |
| 5 | (P-complete) and coverage (Theorem 2.4, Sec. 2.4, Corollary 2.6) | **PASS with repairs** (home slice `L >= 400`, R4; Sec. 3) |
| 6 | (D)-guard replacement (Theorem 4.1) and training guard | **PASS** (Sec. 4; minor threshold R10) |
| 7 | Scheduling under the unchanged final `C = 2^4149` (Theorem 2.5) | **PASS with repairs** (`Q <= 1021` qualification, R3; Sec. 5) |
| 8 | Worst-case `O(nL)` including undersampled inputs | **PASS** modulo the audited source accounting (Sec. 6) |
| 9 | Obstructions Sec. 3 (pattern span, large gap, pinning, full window, deterministic interface) | **PASS with repairs** (R5-R9; Sec. 7) |
| 10 | Census Sec. 6 (D rows, not-(D) rows, mechanism rows) | **PASS** (recomputed; Sec. 8) |
| 11 | Gap-map status changes | Leaf O1 stays **OPEN**; extended class recorded (Sec. 9) |

Overall: **PASS with repairs** R1-R10 below, all applied to
[x7-residual-506.md](x7-residual-506.md) on this branch. No FAIL. The
mathematics of Theorems 2.3, 2.4, 2.5 and 4.1 is correct modulo the
audited imports at their stated scopes once the repairs are applied;
every finite numeral I recomputed agrees. The repairs are exact-text
repairs; none reverses a proved statement, but R1, R2, R4 and R5 each
close a real gap between a statement/proof as printed and what is proved.

### Repairs (all applied)

* **R1 (Lemma 2.2 proof; the one genuine proof error).** The printed
  proof claimed the `q` coordinate pairs `{j, j+p}` are pairwise disjoint
  "since `|j-j'| < q <= p`". This is false whenever `p < q` (e.g. at
  `L=400, p=2` there are 396 overlapping pairs; audit verifier [A]).
  Repaired with the correct overlap count: each pair meets at most three
  others (`j`, `j±p`), non-overlapping pairs are conditionally
  independent, and `Var(Z|window) <= 3(59/56)^4/q = 36352083/(9834496 q)
  < 16/q`. The bound of Lemma 2.2 is unchanged; the Chebyshev display of
  Theorem 2.3 is unaffected (it uses only the bound). Exact enumeration
  of `Var(Z)` at `L=5` (five patterns, including `p<q`) confirms
  `E[Z]=d/h` and the bound [A].
* **R2 (Theorem 2.3 scale).** As printed, (P-sound) was asserted at
  `n >= C_{0,7}' N*` with `C_{0,7}' = 52500 C'` for every fixed `Q`. The
  extended branch's ceiling constant is `C_eff = max(C_Q(Q), C')`, and
  `C_Q(3) = 22548731222 > C' = 1252698796` [A], so for `Q >= 3` the
  printed scale is below the branch scale and the cited assembly does
  not apply. Repaired: Theorem 2.3 is at `C_{0,7}^{eff} = 52500 C_eff`
  (equal to `52500 C'` for `Q <= 2`), and Sec. 2.3 now defines the
  extended branch explicitly (ceiling constant `C_eff`, guard
  `m >= 2^14 max(K_Q,K') U^4/L`, order singleton, large-gap,
  `(B)`/`(C_Q)`, span-`p`, fallback last), which the completeness proof
  also needed.
* **R3 (Theorem 2.5 scope).** The display `125 c_eff <= 2^4148` was
  unqualified; it holds only for `Q <= 1021` (for `Q >= 3` already
  `C_eff = C_Q(Q)`, and `125 c_7(Q) -> infinity`). Repaired with the
  `Q <= 1021` qualification and the `C_comp(Q)` form for larger fixed
  `Q`, as in the source Theorem 5.1. At `Q=2` the unchanged
  `C = 2^4149` conclusion is untouched.
* **R4 (Theorem 2.4 home slice).** As printed, Theorem 2.4 quantified
  over all of `R3` (every `L >= 2`), while its proof cites the source
  completeness theorem whose home class requires `L >= 400`, and Sec. 5
  simultaneously listed `L < 400` as uncovered — inconsistent. Repaired:
  Theorem 2.4 now requires `L >= 400` (matching Corollary 2.6's
  `H7''^Q` and the imports); verdict 2, Sec. 2.4 and the Sec. 6.1
  mechanism sentence are qualified accordingly (`L=3,h=9` is mechanism
  evidence only).
* **R5 (Sec. 3.2 scope).** "For a single cycle `Delta = p`" was asserted
  without proof. What the source proves is `(E) =>` every candidate gap
  passes the guard because every nonzero circulation contains a large
  lap; for one cycle the lap is `p`, so that argument cannot fire when
  `p^2 < L V^L`. Realized gaps could in principle skip laps
  (`(2p)^2 >= 49 V^49` at the least instance [C]), and no proof either
  way is given. Repaired: the obstruction is stated for the
  `(E)`-completeness argument, with skipping explicitly not excluded.
  My break attempts (exact eligibility plus hundreds of `E`-consistent
  random and targeted single-word perturbations on the `L=18` and
  `L=49` families) found no skipping, but that is evidence, not proof.
* **R6 (Sec. 3.4 constant).** The full-window paragraph used an unnamed
  branch constant. Repaired: the requirement is `C > 1024 D L/t`
  exactly, hence `C > 2^118` at `L=400` for `t <= 2^700`
  (`1024*400*4^400 > 2^818` [C]) — the `L`-dependence (`4^L`), not any
  particular `2^31`, is the obstruction to an `L`-independent constant.
* **R7 (Sec. 3.5 notation).** `ell` was used undefined. Repaired:
  `ell = h - p m_w`, the number of light edges.
* **R8 (Sec. 5 boundary).** "varying cycle of length `p >= 127L/128`"
  (twice) corrected to `p > 127L/128`: at exact equality the arm fires.
* **R9 (Sec. 3.3 exact range).** "differ by at least `1/U^2` ... i.e.
  `U < 32`" corrected to the exact statement: gaps
  `1/(h(h+1)) >= 1/(U(U-1))` for `h+1 <= U`, so pinning needs
  `U <= 33` [C]. The qualitative conclusion (absolute bound on `U`) is
  unchanged.
* **R10 (Sec. 4.3 threshold).** "`C_eff u >= 4`" corrected to
  `>= 16/3` (the proof needs `(4/3)/(C_eff u) <= 1/4`); `C_eff >= C'`
  makes this ample.

Cosmetic, not repaired: Corollary 2.6 is still numbered before Theorem
2.5; the Sec. 3.1 requirement display `C >= 32768 (u+4)/u * L(16/q+1/q^2)`
is the leading term of the exact absorption (the `+1/M` correction is
below 1 in absolute terms and every conclusion drawn from it — bound
`2^30` at `q >= L/128`, `>= 10^6 L` at `q=1` — was recomputed with slack
[A][C]).

## 1. Quantifiers and what the estimator knows

PASS (with R4). Theorems 2.3/2.4 quantify over every fixed `Q`, every
`B >= L`, `S in C_506` with `|S| <= B`, integer `u >= 3`, and `n` at the
stated `N*` scale; neither `h` nor `B` is received — `U >= h` is a proved
consequence at those scales (for `B = L` via the imported `U >= L`
guard-passing path, as audited at `Q=2`), not an assumption. In
composition the selector supplies `u = ti + 4 >= 7` for
`0 < delta <= 1/8` (imported audited selector), so uniformity in
`B >= L` and `delta` is inherited unchanged. The estimator is
deterministic given the reads; all probabilities are over the reads.
(P-sound) is for every truth (no arm, no `(D)`); (P-complete) only on
the home class (now `L >= 400`, `R3`, `D <= n/4`, arm or small `L0`, R4).

## 2. Lemma 2.1, Lemma 2.2, and (P-sound)

Lemma 2.1 PASS as printed. (1) If the Euler spelling `T` of `c_{H+}`
(`H+ >= h` on `E`, imported) were `p`-periodic with `p <= L-1`, every
support window would be `p`-periodic, so `S_i = S_{i+p}` for all `i`
(both letters lie in the window starting at `i`), contradicting
primitivity since `p < h`. (2) A varying cycle of length `d0 | p` spells
a `d0`-periodic word, so every edge on it has `w_0 = w_p`, unlike the
pattern; differences between eligible spectra are supported on those
cycles (imported monotonicity: the extreme difference contains every
varying edge), so `d_H` is constant, and `>= 1` from the window of `T`
at the mismatch position. (3) is (2). My break attempt: on the twelve
`L=3,h=9` residual truths and the `L=18` instance, every Euler spelling
of `c_{H+}` (36 and 6 circuits respectively, enumerated) has a mismatch
at distance `p` [E][F]; and `d` is constant under independent per-cycle
laps, not only simultaneous laps [E].

Lemma 2.2 PASS with R1. The statement is true; one proof step was false
as printed (R1). `E[Z] = d/h` by the `q`-fold coverage count (each
cyclic occurrence is hit once per placement offset), confirmed by exact
enumeration. The variance bound survives the overlap correction with
factor `3(59/56)^4 < 4` in place of `1`, far inside the claimed `16`.

(P-sound) PASS with R2. Wrong-emission paths, exhaustively: guards fail
=> abstain (probability 0 of emission). Training guard fails on the
emission path => abstain (imported assembly). Off the training event
`E` (probability `<= 2^{-u-7}`, imported Bernstein) anything may happen
and is charged to that budget. On `E` with ceiling constant `C_eff`
(R2), `U >= h` at the `C_{0,7}^{eff}` scale, the support and chain are
correct, and whichever fine method fires first (order now defined, R2)
is correct except with the per-method Chebyshev/majority budgets
`<= 2^{-u-4}`: singleton by eligibility plus the singleton-fibre promise
(a truth-class hypothesis, used only for the spelling step, as audited);
large-gap and old patterns by the source assembly at `C_eff >= C_Q(Q)`;
span-`p` by Lemmas 2.1-2.2 with `256*10240/2^28 < 1/64` per group
[A] and majority `2^{-2g} <= 2^{-u-4}`. Total
`2^{-u-7} + 2^{-u-4} < 2^-u`. No use of `(D)` or `(A)-(E)`. Constants
recomputed: `K' = 2^14`; `C' = 1252698796` least with slack exactly 16
(`C'-1` has slack 4 < 7); `c_7' = 131533373580000`;
`C_{0,7}' = 65766686790000`; `125 c_7' = 16441671697500000 < 2^4148` [A].
The variance-factor chain `16/q + d^2/q^2 <= 10240 d^2/L <= K' d^2/L`
holds for all `L >= 2`, `d >= 1` from `q >= L/128` alone
(`2048 + 16384/L <= 10240`) [A] — stronger than the note's finite grid.

## 3. (P-complete) and coverage

PASS with R4 (and R1 inside). On the home class (`L >= 400`, `R3`,
`D <= n/4`): `U >= B >= h` (ceiling definition at `n >= N_7`), guards
pass by Sec. 4 below and the absorption at `max(K_Q, K')` (R2; source
Sec. 4.1 at general `Q`, audited). On `E` the chain contains `h`; an old
arm firing is correct by the source Theorem 4.1; otherwise (order R2)
the span-`p` arm fires when `L0 <= 127L/128` — note `L0 <= L-1` is then
automatic for the integer `L0` (`127L/128 < L`), and `q = L - L0 >= L/128`
gives the variance budget of Sec. 2. The majority returns `h` except
with probability `<= 2^{-u-4}`; the output is the Euler spelling of
`c_h`, a rotation of `S` by singleton fibre. `N_7 <= c_eff N*` by
`X5(2)` with the usual ceil-factor 2 (`B > L` on the home class since
`h >= K > L`).

Coverage statements checked: `P(S) = {p}` or `{1,p}` or any period set
with `lcm <= 127L/128` gives `L0 | lcm P(S)`, hence `L0 <= 127L/128`
(the note's Corollary 2.6 argument, direction correct). The `L=400`
instance: `p = 201 <= 396 = floor(127*400/128)`, `q = 199`, `(D)` gives
`D <= n/4` at `n >= N_7` by the source Sec. 4.1 computation; decoded.
Its `not (D)` sibling (Sec. 4): `D L/h1^4 in (1,4/3)` recomputed
exactly [D], so `D <= n/4` at `B = h1` (R10); decoded. What stays
uncovered is exactly Sec. 5 as repaired (R4, R8): `lcm(varying) >
127L/128` with no old arm — including every truth with a varying cycle
`p > 127L/128`, in particular `p >= L` (pattern does not fit, `q <= 0`)
and the strip `127L/128 < p < L` — plus `not (D)` with `D > n/4`, plus
`L < 400` for this branch (the composition's `SHORT` tag is a separate
audited input, correctly not claimed here). Remark 5.1 verified: the
band arithmetic `(9/8)(64/63) = 8/7`, `(7/8)(64/65) = 56/65` gives
`kp/h <= 1/7` / `|k|p/h <= 9/65`, so `p > h/7` collapses the chain to
`{h}`; open single-period truths have `p <= h/7` in addition.

## 4. The (D)-guard replacement

PASS. I checked every use of `(D)` in the dense proof
([monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
Sec. 2, audited; [dense-split-certificate-506.md](dense-split-certificate-506.md)
Secs. 2-3 for the moment identity): the first clause `h^4 >= L D` is used
only to conclude `D <= n/4` for the dense allocation, which the branch
already guards at runtime by saturation; the Bernstein union bound over
`D` words uses `a = u+2L+8` (the `2L` absorbs `D = 4^L`), not the first
clause. The training guard uses `U >= h >= K`, i.e. the second clause,
which is `R3`'s definition: `n1 >= C_eff U^4 u/(3L) >= (C_eff L V^L u/3) U^2`
from `U^2 >= L^2 V^L`, and `>= 16384 U^2 V^L a` iff
`C_eff u L >= 49152 a`. The inequality `122880 uL >= 49152(u+2L+8)` for
all `u >= 3, L >= 2` is proved analytically (equality at `(3,2)`, both
increments positive) [B], cleaner than the note's grid. So on `R3` with
the runtime guard `D <= n/4`, `(D)` is indeed implied where used, and
Theorem 4.1's replacement is exact. Sec. 4.2 (`not (D) <=> h^4 < L4^L`
on `R3`, nonempty for large `L` since `sqrt(V) < 2`) and Sec. 4.4
(`D > n/4 => h^4 < 4DL/(C_eff u)`) recomputed [B][D].

## 5. Scheduling

PASS with R3. Tag 0 is the existing slot in the cited selector (audited;
shared with the dense branch); adding the arm inside the branch changes
no call count, so `k=5` at `L>=400` and the factor `125` are unchanged.
`C_eff` enters only through `125 c_eff` and `125 C_{0,7}^{eff}` in
`C_comp(Q)`; the dispatch gate `C_comp c_B >= (4/3)G` is `7*10^13 <
2^4148` at composition scale [G]. The `Qmax` boundary
`125 c_7(1021) <= 2^4148 < 125 c_7(1022)` recomputed from the definition
[G]. At `Q=2` (and `Q=1`), `C_eff = C'` and
`125 c_7' = 16441671697500000 < 2^4148`, so the final `C = 2^4149` is
unchanged after adding the arm; for `3 <= Q <= 1021` likewise by the
source bound. No `G` enlargement is used or needed (the `c_q` route, as
audited).

## 6. Worst-case work

PASS modulo the audited source accounting
([monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
Sec. 7), which the note restates correctly, plus the arm's own costs:
difference-cycle extraction and saturated lcm are in the source
accounting (`O(DL)` under the `D <= n/4` guard, capped off-guard);
Euler spelling of `c_{H+}` `O(D + UL)`; mismatch scan `O(U)`; `d`
computation `O(s) <= O(U)`; statistic `O(q) <= O(L)` per certification
read, `O(nL)` over the groups. All exact rationals are fixed-word
products of two `M` factors (denominators dividing fixed powers of 56
times `n1`-type denominators from the imported accounting). On
undersampled or malformed inputs the saturated guards abstain within
the same caps (imported). My verifier checks the exact-arithmetic
claims; it does not re-prove asymptotics.

## 7. Obstructions

PASS with R5-R9, each now stated no broader than proved; all are
method obstructions, not lower bounds.

* Sec. 3.1 (pattern span): PASS. For `p > floor(L/2)` every length-
  `floor(L/2)` word has period `p` vacuously (grid to `L=600` [C], and
  the one-line proof is exact), so the `(C_Q)` key claim and its unique
  bi-infinite extension step fail at every `p > L/2` for that
  construction; mismatch pairs inside a length-`W` prefix are
  impossible since `i+p >= W`. The `1/q > 2/L` factor and the
  `C_req` conclusions (`<= 2^30` at `q >= L/128` for `L >= 400` by the
  analytic bound `L(16/q+1/q^2) <= 2048 + 16384/L`; `>= 10^6 L` at
  `q=1`) recomputed [C]. `p >= L`: no placement exists (`q <= 0`), exact.
* Sec. 3.2 (large gap): PASS with R5. The `(E)` argument needs a lap
  `>= sqrt(L V^L)` in every nonzero circulation; `25^2 < 49 V^49`
  exact [C]. Skipping (`Delta = 2p` passing the guard) is now explicitly
  not excluded; see R5 for my (negative) break attempts.
* Sec. 3.3 (pinning): PASS with R9. Exact range `U <= 33` for the
  `u = 1/(64U)` test [C]; the sharper-`u` requirement
  `C > 768 V^L L a/t` (from `n < 16 C U^4 t/L`, i.e. `(U+1)^4 <= 16 U^4`)
  is strictly increasing in `L` (factorwise ratio `> 1`) and exceeds
  `10^16` at `L=400, t=3` by exact integer comparison [C]. Obstructs
  that estimator only, as stated.
* Sec. 3.4 (full window): PASS with R6. A light word is none of the `p`
  windows of the periodic word (those are exactly the cycle edges), so
  the full light word is a span-`L-1` annihilating pattern occurring in
  `S`; `R^2 = 4^L`, `d=1`, group need `m >= 16384 D U^4`, hence
  `C > 1024 DL/t > 2^118` at `L=400, t <= 2^700` [C]. Shorter guaranteed
  certificates for `p >= L` are correctly left open.
* Sec. 3.5 (deterministic interface): PASS with R7. In the uniform
  configuration (`ell` light edges) adjacent-lap spectra differ by
  `ell/(h(h+p))` (cycle edges) and `p/(h(h+p))` (light edges) exactly;
  if `32U max(p,ell) <= h(h+p)` the two spectra are within `2u`
  coordinatewise and no test using only `|z_w - p_w| <= u` decides
  [C equivalence]. At the `L=400` family (`ell = 798`) the condition is
  `25536 <= h+201`, true at `h1` [D]. Interface obstruction only, as
  stated; the positive-KL remark is informal and load-bearing nowhere.

## 8. Census and constructions, recomputed

PASS. I recomputed both censuses from scratch (audit verifier [F]:
fibres over all canonical words, imprimitive included; heavy
functionality asserted on every row). (D) rows match exactly:
`(L,h) = (2,8): 1164/24 {1,2}`; `(2,10): 2334/264` (`{1,2}` 240,
`{1,3}` 24); `(3,9): 23212/12 {1,2}`; `(4,9): 28880/0`. The not-(D)
census (all canonical primitive singleton truths with `not (D)`,
`h = L..K+2`, zero rows included) matches the note's table at every
row, including the `P` splits at `L=5,6` and the implicit zero rows
(e.g. `L=2, h>=3`, where `(D)` holds for every truth). The `L=400`
family recomputes exactly: `H1` least with `H1^4 >= 400*4^400`, `m0`
minimal, `h0` meets `(D)`'s first clause, sibling `h1 = h0-201` fails
it, `K <= h1 < h0 < K4`, `DL/h1^4 in (1,4/3)`, `m0-1 >= 4` (so the
sibling's residue counts are `>= 2` and the merged note's Lemma 7.1
argument applies unchanged) [D]. Mechanism: the twelve `L=3,h=9`
residual truths pass with `p = L0 = 2` under independent laps; the
`L=2,h=8` truths have `L0 = 2 > L-1` and the arm abstains [E][F].

## 9. Gap-map consequences

Leaf O1 stays **OPEN**: `X7'` on all of `R3` is not proved. What
changes: the extended branch (old arms plus the span-`p` arm) is now
audited promise-certified on `H7''^Q` (tag 0, `C_eff` scale above,
`L>=400`, `R3`, with `(D)` replaced by the derived/runtime
`D <= n/4`), which strictly enlarges `H7^Q` inside the home slice: it
adds every home-slice truth with an arm but `not (D)` and `D <= n/4`,
and every `(D)`-satisfying arms-failing truth with
`lcm P(S) <= 127L/128`, including the `L=400, P={201}` instance and
its `not (D)` sibling. Inside `{L>=400} cap R3` the residual after the
extended branch is exactly: `lcm(varying) > 127L/128` with no arm
`(A),(B),(C_Q),(E)` (in particular `p >= L` and `127L/128 < p < L`,
single-period `p <= h/7` nontrivial by Remark 5.1), union `not (D)`
with `D > n/4`. The map's O1 paragraph is updated on this branch with
entries E33/E34 and a dated progress note, keeping the previous text.
O7 (shared self-check) is unchanged — this packet neither uses nor
advances it. No other leaf changes status.

## Ledger

**Question.** Independently audit the unmerged span-`p` residual note
(leaf O1): soundness/completeness of the arm, every constant, `O(nL)`
including undersampled inputs, uniformity in `B >= L` and
`0 < delta <= 1/8`, the `(D)`-guard replacement, scheduling under
`C = 2^4149`, coverage and the exact uncovered residual, the six
obstructions, the censuses, and the epistemic labels; break attempts
first; PASS/repair/FAIL per item.

**Result.** PASS with repairs R1-R10 (all applied). The span-`p` arm is
(P-sound) at `52500 C_eff` for every truth and (P-complete) on
`H7''^Q` at `105000 C_eff`, tag 0, `O(nL)`, scheduled unchanged at
`Q <= 1021` (`C = 2^4149`); it decodes the `L=400, P={201}` instance
and its `not (D)` sibling. On `R3`, `(D)`'s first clause is exactly
replaceable by the runtime guard `D <= n/4` (training guard from
`h >= K`, `C >= 122880`). Obstructions are exact for the named methods
as narrowed by R5-R9. Uncovered in the home slice:
`lcm(varying) > 127L/128` with no arm (including `p >= L`),
`not (D)` with `D > n/4`. O1 remains OPEN; no milestone completion, no
lower bound.

**Epistemic class.** Independent audit of analytical proofs modulo
named audited imports; independent exact finite computations
([A]-[G], 92 checks) as evidence for the finite claims and for the
break attempts only. Repairs applied on this branch are covered by
the audit verifier rerun, not re-audited line by line.

**Assumptions.** #506 scope lock; exactly `epsilon=1/20`; Definition
P/V; imports of the note's Sec. 1.2 at audited scopes.

**Evidence.** This note; `verify_506_x7_residual_audit.py` (92 exact
checks, passes); rerun of `verify_506_x7_residual.py` (passes).

**Failed approaches.** Breaking Lemma 2.1 on the small residual truths
(every Euler spelling of `c_{H+}` has the required mismatch; `d`
constant under independent laps). Breaking Lemma 2.2's bound by exact
enumeration at `L=5` including overlapping placements (bound holds;
only its printed proof was wrong, R1). Finding a skipped eligible gap
(`Delta > p`) under `E`-consistent perturbations of the `L=18`/`L=49`
families (none found; R5 narrows the claim to what is proved regardless).
The `Q>=3` scale objection and the `L<400` scope objection — retained
as repairs R2/R4, not refutations of the arm.

**Recommended next packet.** A branch for `p >= L` and the strip
`127L/128 < p < L` (no pattern at distance `p` fits a read), and for
`not (D)` with `D > n/4` (below the dense allocation guard); candidates
already named in the note: likelihood ratio on read pairs, or exact
multiplicity calibration from count-one words. Then integration into
the current optimal selector with all calls counted in `k`.

**Branch and commit.** `research/506-s50-x7resaudit-20261213`, based on
`origin/research/506-s50-x7res-20261213` at `dd675e8f` with
`origin/optimal-noisy` merged; this note, the audit verifier, the
R1-R10 repairs to `x7-residual-506.md`, and the gap-map O1 update are
committed on it (signed).
