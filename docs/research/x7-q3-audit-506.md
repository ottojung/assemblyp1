# Independent audit of the X7' Q-extension note (every fixed Q; exact residual) (#506, milestone 2)

Status: **independent audit; PASS with repairs R1-R5, applied on this
branch; no Lean; no manuscript change.** Session 50, 2026-12-13, branch
`research/506-s50-x7q3audit-20261213`, based on
`origin/research/506-s50-x7q3-20261213` at `c3e0f7c9` (with
`origin/optimal-noisy` merged first; already up to date). Audited object:
[x7-q3-506.md](x7-q3-506.md) with
[verify_506_x7_q3.py](verify_506_x7_q3.py), against leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md) and the imported notes it cites.
Exactly `epsilon = 1/20`; milestone 2 is **not** claimed and O1 stays
OPEN (see Sec. 10).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion independent verifier (own code, standard library only; exact
integers/Fractions; no shared code with the note's verifier):
[`verify_506_x7_q3_audit.py`](verify_506_x7_q3_audit.py) (109 checks).
It recomputes the constants, the algebra grids, the abstract minima
with complete hit lists, the whole Sec. 7.1 census, the Sec. 7
constructions under a strict reading of Lemma 7.1, the composition
bookkeeping, a 3048-word ring-lemma stress test, and the repair
instance of Sec. 7.6. The note's own verifier was also rerun in full
and passes.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Quantifiers: `h`, `B >= L`, `0 < delta <= 1/8`, truth `S`; estimator knows neither `h` nor `B` | **PASS** (Sec. 1) |
| 2 | (P-sound) at every fixed `Q`, `C_{0,7}(Q) = 52500 C_Q(Q)` | **PASS with repairs** (training-guard wording, R2; Sec. 2) |
| 3 | (P-complete) on `H7^Q`, `c_7(Q) = 105000 C_Q(Q)`, `W`-lemma at general `J` | **PASS** (Sec. 3) |
| 4 | Read count against `N*` (ceil factor, `X5(2)`, `X2'(c)`) | **PASS** (Sec. 4) |
| 5 | Worst-case `O_Q(nL)` including undersampled inputs | **PASS** modulo the audited source accounting (Sec. 5) |
| 6 | Scheduling: tag 0, no `G` enlargement (`c_q` route), `Q <= 1021`, `C = 2^4149` | **PASS with repairs** (numeral R1; selector-scope sentence R5; Sec. 6) |
| 7 | `Psi^sharp` rejects all home outputs; no shared self-check needed | **PASS** (Sec. 7) |
| 8 | Residual characterization after all finite `Q` | **PASS with repairs** (scope `Res400`, R3; home-slice instance added, R4; Sec. 8) |
| 9 | Census Sec. 7.1 and residual examples Secs. 7.2-7.5 | **PASS** (recomputed; Sec. 9) |
| 10 | Growing-`Q` obstruction (route only) | **PASS** as stated; no lower bound (Sec. 8) |
| 11 | Gap-map status changes | Leaf O1 stays **OPEN**; new proved subresults recorded (Sec. 10) |

Overall: **PASS with repairs** R1-R5 below, all applied to
[x7-q3-506.md](x7-q3-506.md) on this branch. No FAIL. The mathematics
of Theorems 3.1, 4.1 and 5.1 is correct modulo the audited imports at
their stated scopes; every finite numeral I recomputed agrees except
R1. The repairs are exact-text repairs plus one added instance; none
changes a proved statement's truth value.

### Repairs (all applied)

* **R1 (numeral).** Sec. 5.1 printed
  `125 c_7(3) = 296702096038750000`; correct value
  `295952097288750000` (audit verifier [A]). The inequality
  `< 2^4148` is unaffected.
* **R2 (proof wording, Sec. 3.2).** The training guard also needs
  `U >= L sqrt(V^L)` to pass; for (P-sound) a failed guard means
  abstention. Sentence repaired to say so. (The same remark is in
  the audited Q=2 audit Sec. 3.3.)
* **R3 (residual scope, Secs. 0, 6.1, 7.2, 7.5).** The residual
  formula is now stated inside the home slice `{L>=400} cap R3`
  (`Res400`); the full band also contains `{L<400} cap R3`, excluded
  by the slice clause. The Sec. 7.2 (`L=2`) and Sec. 7.5 (`L=49`)
  instances are labelled period-set mechanism instances outside the
  home slice.
* **R4 (missing home-slice instance, new Sec. 7.6).** Single-period
  family at `L=400`, `p=201`, `g=399`, minimal `m` by closed form;
  `(D)`, `K <= h < K4`, `P={201}`, singleton via Lemma 7.1, checked
  by audit verifier [G]. So the second part of `Res400` is nonempty
  in the home slice. The `not (D)` part remains uninstantiated.
* **R5 (scheduling scope, Sec. 5.1).** Added: tag 0 is the existing
  slot (shared with the dense branch in the audited composition);
  Theorem 5.1 is for the cited selector (tags 0-5, 10, `k=5` at
  `L>=400`); any later branches must be counted in `k` (the design
  cap `k<=16` keeps the stability factor `<=125`).

## 1. Quantifiers and what the estimator knows

PASS. Theorem 3.1 quantifies over every fixed `Q >= 1`, every
`L >= 2`, `B >= L`, `S in C_506` with `|S| <= B`, integer `u >= 3`,
`n >= C_{0,7}(Q) N*(B,L,2^-u)`. Theorem 4.1 quantifies over
`S in H7^Q` (which itself requires `L >= 400`, `K <= |S| < K4`, `(D)`,
one arm), `B >= |S|`, `u >= 3`, `n >= N_7(B,L,u)`. The branch receives
`n, L, u` and the reads; its internal ceiling
`U = max{u' : C_Q(Q) u'^4 u <= nL}` (searched over `[0,n+L+1]`) uses
the design constant `Q` only. Neither `h` nor `B` is received or
estimated as input; `U >= h` is a proved consequence at the stated
`n`, not an assumption. In composition (Theorem 5.1) the selector
supplies `u = ti + 4` with `ti = ceil(max(3,t))`, `t = log2(1/delta)`,
`0 < delta <= 1/8`, so `u >= 7 >= 3` and the branch theorems apply.
Randomness: the estimator is deterministic given the reads; all
probabilities are over the reads. No quantifier is strengthened
anywhere: (P-sound) is correctly stated for *every* truth
`|S| <= B` (no `(A)-(E)`, no `(D)`), and (P-complete) only on
`H7^Q`.

On `H7^Q`, `B >= h >= K > L` (for `L >= 400`, audit verifier [F]
checks `K > L`), so `X5(2)` applies where the note uses it; there is
no `B = L` case on the home class, correctly.

## 2. (P-sound) at every fixed Q

PASS with R2. I re-derived the assembly (audited at `Q=2` in
[long-read-soundness-506.md](long-read-soundness-506.md) Theorem 5.1
and [long-read-soundness-audit-506.md](long-read-soundness-audit-506.md)
Sec. 3) at general `Q`:

* Constants: `K_Q = 8Q^2 16^Q + 2`; `C_Q(Q)` least with
  `12C - 56*2^14 K_Q >= 7`. Recomputed: `C_Q(1)=9939628`
  (slack 16), `C_Q(2)=626502316` (slack 16; the audited value),
  `C_Q(3)=22548731222` (slack 8) [A]. Training guard
  `C_Q(Q)/9 >= 16384` holds with huge margin [A].
* Variance: `Var(Z) <= r^2R^2/q + d^2/q^2 <= K_Q d^2/L` for
  `r <= 2Q`, `R = 2^{2Q}`, `q >= L/2`, `d >= 1`, checked exactly on
  grids to `Q=20` [B]; the audited Q=2 audit Sec. 3.2 records the
  same general-`Q` validity. Chebyshev at `d/(16U^2)` gives
  `256 K_Q U^4/(mL) <= 256/2^14 = 1/64` under the group guard [B].
  Large-gap: `16/(2^14 K_Q) <= 1/64` since `K_Q >= 130` [B].
* Guards: failures abstain (probability 0 of a wrong emission).
  `U >= h` at the soundness scale: for `B > L`,
  `nL >= C_{0,7}(Q) c_B B^4 u = C_Q(Q) B^4 u` since
  `C_{0,7}(Q) = 52500 C_Q(Q)` and `c_B = 1/52500`; for `B = L`,
  `h = L <= U` by the `U >= L` guard. R2 repairs the training-guard
  sentence: the guard `n1 >= 16384 U^2 V^L a` is *assumed passing*
  on the emission path (it can fail when `U < L sqrt(V^L)`, where
  the branch abstains); this is exactly the audited Q=2 situation
  and is harmless for soundness.
* Conditional on the training event `E` (Bernstein, failure
  `<= 2^{-u-7}`), the three fine methods are sound for every truth
  as audited: singleton (eligible singleton is `h`; Euler spelling
  is a rotation by the singleton-fibre promise — a truth-class
  hypothesis, correctly used only here); large-gap (Chebyshev
  above); short-pattern (the fixed-placement scan checks the
  pattern against all varying edges, giving the invariant `d_H = d`
  on `E`; variance as above). Majority over `g = u+4` groups fails
  with `<= 2^{-2g} <= 2^{-u-4}` [B]. Total
  `2^{-u}(1/128 + 1/16) < 2^-u` [B].

No step uses `(D)` or `(A)-(E)`. The only `Q`-dependent numerals are
`K_Q, C_Q(Q), C_{0,7}(Q)`, all recomputed [A].

## 3. (P-complete) on H7^Q; the W-lemma at general J

PASS. Assembly as audited at `Q=2`
([x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 5.2,
audit Sec. 4), with two general-`Q` steps rechecked independently:

*Guard absorption (Sec. 4.1).* `m = floor(n2/g) >= n/(2g) - 1`,
`g = u+4 <= 7u/3` (`u >= 3`), `n >= C_Q(Q) U^4 u/L` (by the ceiling
definition of `U`, and `U >= B` by `n >= N_7`), so
`m + 1 >= 3 C_Q(Q) M/14` with `M = U^4/L >= L^3 >= 8`. The
requirement `m >= 2^14 K_Q M` follows from
`(3C/14 - 2^14 K_Q) M >= 1`; the coefficient is
`(12C - 56*2^14 K_Q)/56 >= 1/8`, times `M >= 8` gives `>= 1` [B is
the endpoint check]. This is the definition of `C_Q(Q)`. Training
guard passes on the home class because `(D)` gives
`U >= h >= K`, i.e. `U^2 >= L^2 V^L`, and `a <= 3Lu` (source
Sec. 2, audited); `D <= h^4/L <= n/(C_Q(Q) u) <= n/4` by `(D)`.

*W-lemma (Lemma 4.1).* For `4p_i + 2 <= L`, `p_i + p_j <=
2 floor((L-2)/4) <= floor(L/2) - 1 = W-1` for all `i,j`: cases
`L mod 4` as in the note (`r=0,1`: `2k-2 <= 2k-1`; `r=2,3`:
`2k = W-1`), gridded exactly to `L=5000` [B]. The extension
argument of the audited source (monotone-lap Sec. 4) is
`J`-independent: consecutive `p_i`-periodic bi-infinite extensions
agree on `W-1 >= p_i+p_j` symbols, hence coincide (period-`p` and
period-`q` sequences agreeing on `>= p+q` symbols are identical),
so the whole extension is `p_i`-periodic for some `p_i < h`,
contrary to primitivity. Some length-`W` substring has no period
`p_i`; it is a prefix of a length-`L` support window, the scan
finds mismatch pairs, and the union pattern (degree `<= 2J <= 2Q`,
span `<= W-1`) occurs in `S` and annihilates every varying cycle
at fixed placement. I tried to break this with small exhaustive
searches (all period sets at `L<=80` in [C]; the `L=18` instances
in [E]): no failure. The `d_H = d >= 1` invariant and the Chebyshev
budget are as in Sec. 2.

Arms: `(A)` singleton eligible list; `(E)` every nonzero difference
contains a lap of length `>= sqrt(LV^L)`, so the large-gap guard
passes; `(B)` lcm divides the witnessing `p <= floor(L/2)` (no `Q`
dependence); `(C_Q)` by the lemma above with `J <= |P(S)| <= Q`.
Branch order safe as audited. Total failure
`<= 2^{-u-7} + 2^{-u-4} < 2^-u`. Corollary 4.2 (promise-certified,
tag 0, `O_Q(nL)`) follows by the audited transfer theorem.

## 4. Read count against N*

PASS. On `H7^Q`, `B > L`, so `X5(2)` (`N* >= B^4 u/(52500 L)`) gives
`C_Q(Q) B^4 u/L <= C_{0,7}(Q) N*`, and
`N_7 = ceil(C_Q(Q) B^4 u/L) <= C_{0,7}(Q) N* + 1 <= 2 C_{0,7}(Q) N*
= c_7(Q) N*` since `C_{0,7}(Q) N* >= 1` (`N* >= 1`). This is the
same ceil-factor-2 argument as audited at `Q=2`. In composition,
`X2'(c)` converts `N*(B,L,2^-u)` at `u = ti+4` to `N*(B,L,delta)`
with factor `<= 5^{ceil(5/2)} = 125` (exponent shift `<= 6` in the
worst case under the `k<=16` cap; `<=5` for the cited `k=5,s=4`
selector), giving the `125 c_7(Q)`, `125 C_{0,7}(Q)` terms of
`C_comp(Q)` [F].

## 5. Worst-case work, including undersampled inputs

PASS modulo the audited source accounting (monotone-lap Secs. 2-7,
two audits PASS), which the note restates correctly: saturated
ceiling search over `[0,n+L+1]`; `D <= n/4` guard before dense
allocation; capped event sweep, scans and fine stage; emitted
spectrum `O(|g|L)` with `|g| <= U`; verifier `O(nL)` by the shared
core. On undersampled inputs guards fail and the branch abstains
within the same caps; at `n=0` the composition returns `A^L`.
For a *fixed* `Q` the hidden constant is absolute for that design;
Theorem 5.1 fixes `Q` before stating `O(nL)`, which is the correct
quantifier order for milestone 2 (one absolute constant per chosen
design). The word-size accounting (fixed `Q`-dependent number of
`Theta(log(nL+2))`-bit words) is inherited from the audited source
Sec. 7; my verifier checks the exact-arithmetic claims that admit
finite checks and does not re-prove runtime asymptotics.
`VERIFY_u` accepts every emitted pair by the shared core (tag 0
adds nothing), as audited.

## 6. Scheduling: tag 0, no G enlargement, Qmax

PASS with R1, R5. This is the item most likely to hide a gap, so I
checked it against the merged composition directly.

*Tag.* In the cited selector ([x9-word-soundness-506.md](x9-word-soundness-506.md)
Sec. 6, audited) the registered tags are `0`-`5`, `10`, and tag 0 is
already shared by the dense branch `G*` and `out_7`. Replacing
`out_7^{(2)}` by `out_7^{(Q)}` in the same slot introduces no new
tag, no new call, and `k=5` at `L>=400` is unchanged. No clash.
(Later merged branches such as the order-16 packet's tag 20 belong
to their own restated selectors; R5 records that they must be
counted in `k` when the selectors are combined, with the factor
`<=125` preserved by the `k<=16` cap.)

*Why `C_Q(3) > G` is not an obstruction.* The dispatch ceiling
`U_G = max{u : G u^4 ti <= nL}` with `G = 10^9`
([composition3-promise-506.md](composition3-promise-506.md) Sec. 0.3)
is used only for the gate `U_G >= K`. By `X1'(3)`, at composition
scale `n >= C_comp N*` with `C_comp c_B >= (4/3)G` (`7*10^13`
[A][F], far below `2^4148`), `U_G >= B >= h >= K`: the gate passes
on `H7^Q` independently of the branch's own constant. Affordability
and the soundness threshold in the audited composition proof are
by the `c_q` route (`N_7 <= 125 c_7(Q) N* <= n`), exactly as at
`Q=2` (x9 Sec. 6.2 proof, audited); the branch's internal ceiling
uses `C_Q(Q)`, not `G`. The condition `C_Q < G` displayed in the
earlier notes was a sufficient condition for the alternative
straight `G`-route (branch scale `<= G B^4 t/L`, `X1'(4)`); it is
nowhere used in the `c_q`-route proof. The note's claim is right,
and the earlier "`Q>=3` exceeds the envelope" is correctly
reclassified as a property of that sufficient condition. No
enlargement of `G` is needed, and none is smuggled in: `G = 10^9`
unchanged in Theorem 5.1.

*Qmax.* `K_Q` and `C_Q(Q)` strictly increasing (direct computation
to `Q=1022` [A]; analytically the ratio exceeds 16). Boundary:
`125 c_7(1021) <= 2^4148 < 125 c_7(1022)`, and the same boundary for
`2^4149` [A], so `Qmax = 1021` for the unchanged final constant
`C = 2^4149`. For `Q > 1021`, `C_comp(Q)` as defined absorbs the
branch with the explicit larger constant; `N_A <= 2 C_comp(Q) N*`
by the ceil step (`N* >= 1`) [F]. R1 fixes the printed value of
`125 c_7(3)`.

## 7. The shared self-check: not needed, and Psi^sharp rejects home outputs

PASS. (P-sound) in Theorem 3.1 is proved internally (Sec. 2 above);
no property of `Psi^sharp`, `(O3)`, or cross-length separation is
used. The note's Sec. 8 claim about `Psi^sharp` is exact:
[psound-selfcheck-506.md](psound-selfcheck-506.md) Sec. 2.1 defines
it with a saturated header rejecting unless the encoded length
field of `g` equals `L`, and `V` also rejects unless `|g| = L`.
Every `H7^Q` home output has `|g| = h >= K > L` [F], so `Psi^sharp`
rejects all of them deterministically, before any statistical
test. Wrapping would give vacuous completeness on the home class.
The parallel cross-length extension is therefore correctly kept
off this leaf's critical path; gap-map O7 is unchanged by this
packet (Sec. 10).

## 8. Residual characterization and growing Q

PASS with R3, R4. The union computation is right: `(C_Q)` for some
finite `Q` iff every `p in P(S)` has `4p+2 <= L` (take
`Q = |P(S)|`; `P(S)` finite). Inside the home slice the residual
after every finite `Q` is exactly `Res400` as now stated (R3):
the `not (D)` part (on `R3` only the clause `h^4 >= L4^L` can
fail) and the part with `(D)`, failing `(A)`, `(B)`, `(E)`, and
some `p` with `4p+2 > L`. R4 adds the missing home-slice witness
for the second part (`L=400`, `p=201`, [G]); the first part is
still only characterized, correctly labelled.

Growing `Q`: `C_Q(Q) >= 2^14 K_Q` [A] and `K_Q = 8Q^2 16^Q + 2`, so
`c_7(Q) -> infinity` exponentially; through the `c_q` route any
absolute `C_comp` admits only `Q <= Qmax(C_comp)` (finite, explicit;
`1021` at `2^4148`). The additional `Theta(LQ)`-per-read accounting
is stated as implementation accounting, not a lower bound. The
note's honest-scope paragraph is correct: necessity would need
`X5(5)` (open, unused), and no general lower bound is claimed.
The coverage obstruction (`H7^inf` misses `Res400`) is
unconditional about the four arms themselves.

## 9. Census and constructions, recomputed

PASS. I recomputed the Sec. 7.1 census from scratch (audit
verifier [D]: fibres over all canonical words, imprimitive
included — counting only primitive representatives miscounts, e.g.
`CAACAA` shares the `L=2` spectrum of `CACAAA`; rows are primitive
singleton truths with `(D)`, all in the `R3` band, asserted).
Every total matches the note's table exactly:
`L=2: 20,60,180,374,744,1164,1700,2334,3072` (residuals
`0,0,0,0,0,24,96,264,456`); `L=3: 60,204,658,2244,7242,23212`
(residual `12` at `h=9`, `P={1,2}`); `L=4: 670,2340,8136,28880`;
`L=5: 29096,104682`. Residual period sets match (`{1,2}`; `{1,3}`
from `h=10`). Word by word at `L<=5`, `(Cinf)` coincides with
`(A)` (no `p>=1` has `4p+2<=L`), so each `(C_Q)` adds exactly 0
truths in this range, as claimed. (My first census draft had a
window-offset bug making every `P` empty; the corrected,
independent implementation above is what [D] records.)

Constructions [E]: `CGCGCAAA` (`L=2,h=8`) — `P={1,2}`, `(D)`,
primitive, fails all arms, rooted count 1; the `G^aT(AC)^mT`
family at the four stated `(a,m)`. Lemma 7.1's forced-walk step I
checked by a strict-hypotheses implementation (internal light-path
vertices outside heavy cycles, exactly one light in/out per cycle,
single ring order) — slightly stronger than the note verifier's
`ring_check` — and both full `L=18` instances (`{3,4}`, `h=1063`;
`{2,3,4}`, `h=1071`) satisfy it strictly, primitive, `(D)`, arms
as claimed; scaled analogues have rooted count 1 [E]. Abstract
minima [C]: least single intermediate period `(49,25)` unique;
`J=2` least `L=18` with complete hit list `[(3,4)]`; `J=3` least
`L=18` with `[(1,3,4),(2,3,4)]` — so "first strict gains at
`L=18`" and the uniqueness claim are exact. Lemma 7.2 (rooted
count = fibre size) is correct: a multiplicity-1 edge occurs once
per Euler circuit, so each rotation class has exactly one
representative beginning with it. Stress test [H]: 3048 primitive
words at `L=2,3,4` satisfying the strict ring hypotheses, all with
rooted count 1; no counterexample to Lemma 7.1 found. The `L=49`
parameters recompute by closed form (minimality at the `(D)`
first clause, `h` in `[K,K4)`), junction neighbourhood = 96
distinct light windows forming one path [E]. R3/R4 scope the
`L=2`/`L=49` instances correctly as mechanism instances and add
the `L=400` instance [G].

## 10. Gap-map consequences

Leaf O1 stays **OPEN**: `X7'` on all of `R3` is not proved. What
changes: for each fixed `Q`, `out_7^{(Q)}` is now audited
promise-certified on `H7^Q` (tag 0), with `Q<=1021` fitting the
unchanged `C=2^4149` in the cited selector and every fixed `Q`
fitting with explicit `C(Q)`. The exact remaining content inside
the home slice is `Res400` (Sec. 8): the `not (D)` part
(characterized, uninstantiated) and the arms-failing part
(instantiated at `L=400`). The map's O1 paragraph is updated on
this branch with entries E31/E32 and a dated progress note,
keeping the previous text. O7 (shared self-check) is unchanged —
this packet neither uses nor advances it. O8/`X5(5)` is unused
here and unchanged. No other leaf changes status. "Closes M2 if
proved?" for O1 is unchanged: at most one of the remaining branch
obligations.

## Ledger

**Question.** Independently audit the unmerged X7' Q-extension
(edge `epsilon=1/20`, leaf O1): quantifiers, decoder correctness
on `H7^Q` for every fixed `Q`, (P-sound)/(P-complete) constants
(incl. exact recomputation of `C_Q(2)`, `C_Q(3)`, `Qmax`),
`O(nL)` work incl. undersampled inputs, scheduling/tag/`G`
claims, the `Psi^sharp` claim, residual examples and census;
small exhaustive break attempts; PASS/repair/FAIL per item.

**Result.** PASS with repairs R1-R5 (all applied). Theorems 3.1
((P-sound) at `52500 C_Q(Q)`), 4.1 ((P-complete) at
`105000 C_Q(Q)` on `H7^Q`), and 5.1 (scheduling via the `c_q`
route, no `G` enlargement, `Qmax=1021` at `C=2^4149`) are correct
modulo the audited imports. `C_Q(2)=626502316`,
`C_Q(3)=22548731222` recompute exactly; `125 c_7(3)` numeral
repaired (R1). Residual is exact inside the home slice as
`Res400` (R3), now instantiated at `L=400` (R4); `not (D)` part
uninstantiated. Census and examples recomputed and confirmed.
O1 remains OPEN; no milestone completion, no lower bound.

**Epistemic class.** Independent audit of analytical proofs
modulo named audited imports; independent exact finite
computations ([A]-[H], 109 checks) as evidence for the finite
claims only. Repairs applied on this branch are covered by the
audit verifier rerun, not re-audited line by line.

**Assumptions.** #506 scope lock; exactly `epsilon=1/20`;
Definition P/V; imports of the note's Sec. 1.3 at audited scopes.

**Evidence.** This note; `verify_506_x7_q3_audit.py` (109 exact
checks, passes); rerun of `verify_506_x7_q3.py` (passes).

**Failed approaches.** The `G`-envelope objection (`C_Q(3) > G`)
— refuted as an obstruction: the audited scheduling proof never
uses `C_Q < G`. The `Psi^sharp` wrapping route — length gate
rejects every home output. Searching for a counterexample to
Lemma 7.1 / the census (3048 strict-ring words, full census)
found none. Counting census fibres over primitive words only
(miscounts; all-words count matches the note).

**Recommended next packet.** A branch for `Res400`: the
`not (D)` truths at `L>=400` and the arms-failing truths
(single intermediate period `L/2 < p < sqrt(LV^L)`, and
`{1,p}`-type sets), e.g. a `B`-scaled separation for `P={p}`;
then integration of the fixed-`Q` branch into the current
optimal selector with all calls counted in `k`.

**Branch and commit.** `research/506-s50-x7q3audit-20261213`,
based on `origin/research/506-s50-x7q3-20261213` at `c3e0f7c9`
(`origin/optimal-noisy` already merged); this note, the audit
verifier, the R1-R5 repairs to `x7-q3-506.md`, and the gap-map
O1 update are committed on it (signed).
