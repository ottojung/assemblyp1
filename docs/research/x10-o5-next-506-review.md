# Independent audit of the O5 next packet: the exact union boundary, the joint-law wrong-shift bound, the located-mass obstruction, and the trace scheme (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit research note, PASS / PASS with repairs per
item; four repairs applied on this branch (R-O5N-1--R-O5N-4, all in
[x10-o5-next-506.md](x10-o5-next-506.md)); no closure is claimed, no general
lower bound is proved, the universal O5 statement stays OPEN, and it is not
Lean-checked.**

Session 50 audit, 2026-12-16 (the audited packet is dated 2026-12-15), branch
`research/506-s50-o5nextaudit-20261215`, based on
`origin/research/506-s50-o5next-20261215` (tip `2731c4cd`) with
`origin/optimal-noisy` merged first. The audited object is the packet
[x10-o5-next-506.md](x10-o5-next-506.md) and its exact verifier
[verify_506_x10_o5_next.py](verify_506_x10_o5_next.py); I wrote neither.
Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2, primitive circular singleton own-length `L`-spectrum fibre
truths, `n` iid uniform-start oriented reads of common length `L`, estimator
given neither `h` nor `B`), at the slice `B = L`, `L >= 400`. No Lean, no
manuscript or slide change.

Independent exact checker:
[verify_506_x10_o5_next_audit.py](verify_506_x10_o5_next_audit.py) (written
from the definitions for this audit; standard library and
`fractions.Fraction` only; no randomness; no floating point in any decision;
375 recorded checks). It shares no code with the packet's verifier. The
one-read hit probability is computed by a telescoping of the literal
inclusion-exclusion (proved here: the intersection of a set of anchor events
forces the observed letter `S[p+i-sigma]` at every covered position, so it
depends only on the smallest and largest anchor index), validated in `[B]`
against the full `2^16`-term literal inclusion-exclusion. The two-origin
joint law is the same cancellation applied twice, validated exhaustively in
`[D]` on scaled models against enumeration of every observed word.
Logarithms are rational `atanh` brackets with an explicit positive
remainder, with `ln 2 = 2 atanh(1/5) + 2 atanh(1/7)` (a different split from
the packet's `2 atanh(1/3)`, cross-checked against it).

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a statement of another note at its audited scope), **open**,
**repaired** (a repair applied on this branch).

## 0. Verdicts

| Item | Claim re-checked | Verdict |
|---|---|---|
| 1 | Theorem 2.2: the certified range `25..46` for every `u >= 3`, `k = 47` exactly for `u >= 21`, `k = 48` impossible for every `u`, `Phi(48) > 0 > Phi(49)`, and `A(46) = 2.35317... > ln 2`, `A(47) = 1.01563... > ln 2`, `A(48) = 0.22081... < ln 2`, from scratch | **PASS** |
| 2 | the joint-law `B_r` bound for general `S in RES'`: `P_d <= f(d) - J(0,d)`, the disjoint-chain product, the vote certificate, and the claim that it certifies only `25..42` on the family | **PASS with repairs** R-O5N-1--R-O5N-2 (the lemmas and the certificate are correct; the computed near joint values, `C`, `Sigma0`, `P_lower`, `B_max(25)` and the `Psi` values are wrong, and the union condition must be imposed at `Psi`: the certified range is `25..40`, not `25..42`) |
| 3 | the located-mass obstruction: `P < 1/10` for `k >= 414`, so the majority route cannot extend there | **PASS with repair** R-O5N-3 (the proposition and the corollary are correct; one parenthetical overstated what is proved) |
| 4 | the exact cyclic trace scheme: the reduction `P_d = trace(M_d^L)/L` over `(AC, offset)`, `208` nodes, the offset classes, and the labelling as not evaluated | **PASS** (with remark R-O5N-4 on the "verified counts" heading) |
| 5 | scope: O5 OPEN, no other leaf upgraded, imports at their audited scopes including the R-O5R-1--R-O5R-4 repairs | **PASS** |
| 6 | the packet verifier: rerun, and whether its 161 checks test the stated claims and are not vacuous | **PASS with remarks** (reruns green; specific checks are defective or vacuous, see Section 7) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5N-1--R-O5N-4 (applied on this review branch); Theorem 2.2, the located-mass obstruction, the trace scheme and the scope pass, the joint-law `B_r` bound is proved but its certified range is repaired from `25..42` to `25..40` (the packet's paired run automaton loses runs across its scan boundary, so `J(0,s)`, `Sigma0`, `P_lower`, `B_max` and the `Psi` values were wrong, and the union condition must be imposed at `Psi`), and the universal O5 statement stays **OPEN**.>>

No counterexample was found to any proved claim of the packet. The packet's
own verifier runs and prints `161 checks, 0 failed` (3m23s); my independent
verifier prints `375 checks, 0 failed` (2m35s).

## 1. Setting and the statements re-used

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`L >= 400`, `u >= 3`. At the slice `B = L` every truth has `h = L`,
`C_506(L) = H_10(L)` is the set of primitive length-`L` words, and one read
has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`.

`SING` is the set of words with some letter of multiplicity `1`; `c*` is the
least singleton letter at position `p`; `W_j = S[p-j..p-j+15]` (`j = 0..15`);
a hit is a pair `(j,t)` with `Y[t..t+15] = W_j` at origin `t+j`; a read is
located if all hits share one origin, at `d` if that origin is `i0 - d`,
`i0 = p - x`. `P_d = P[located at d]`, `P = sum_d P_d`,
`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}`, `B_r = sum_{d in bad(r)} P_d`.
`f(sigma) = P[hit at origin sigma]`, `J(u,v) = P[hit at u and hit at v]`,
`p_loc = f(0)`, `S(k) = sum_{sigma != 0} f(sigma)`,
`Phi(k) = p_loc - S(k) - 1/10`, `A(k) = 2 L Phi(k)^2`.

I use, at their audited scopes: the `ANCHOR`/`SING` definitions
([x10-anchor-506.md](x10-anchor-506.md) Section 2, audit PASS with
R-A1--R-A9); `E1`, `E2`, chain rigidity and the FKG-free vote bounds
([x10-anchor-off-506.md](x10-anchor-off-506.md), audit PASS with
R-AO1--R-AO5); the `Z`-coordinate product law
([x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2, audit PASS with
R-O5M-1--R-O5M-2); the singleton-origin bound and the gate
([x10-o5-vote-506.md](x10-o5-vote-506.md) Lemmas 2.1, 4.2 and Theorem 4.1 as
repaired R-O5V-1, audit PASS with R-O5V-1--R-O5V-3); the `RES` partition
([x10-o5-gen-506.md](x10-o5-gen-506.md) Section 6, audit PASS with R-O5G-1);
and the residual packet ([x10-o5-res-506.md](x10-o5-res-506.md) Lemmas 2.1,
6.2, 6.3 and Theorems 3.1, 5.1, audit PASS with R-O5R-1--R-O5R-4 in
[x10-o5-res-review-506.md](x10-o5-res-review-506.md)). I do not re-audit the
interiors of those notes.

The repaired statements of the residual packet are used correctly: none of
R-O5R-2 (a denominator), R-O5R-3 (the near-value range) or R-O5R-4 (the
`RES''` boundary) is used at all, and the packet's `k = 46` display is
exactly the R-O5R-1-corrected statement. The packet builds on the repaired
notes rather than repeating them.

## 2. Item 1: Theorem 2.2, the exact union boundary (PASS)

**The family and the sums.** My verifier sums `f(sigma)` over **every**
`sigma = 1..L-1` for each `k = 25..65` (no locality assumption), using the
telescoped inclusion-exclusion. It reproduces `S(25) = 214234406872718773040899/637009920000000000000000
= 0.336312512...` and `T = 185748027952789429603/13271040000000000000000 =
0.013996493...` exactly, and `S(k) = S(25) + (k-25) T` at every `k` in
`26..65`. `p_loc = (19/20)^16 (7/4) =
2019089894973348173767/2621440000000000000000 = 0.770221670140...` is
reproduced exactly (also by the literal `2^16`-term expansion at
`sigma = 0`).

**The logarithms.** `ln 2` is bracketed by `2 atanh(1/5) + 2 atanh(1/7)` with
an explicit positive remainder (width below `1e-25`), a different series
from the packet's `2 atanh(1/3)`; the two brackets overlap. `ln(16k)` is
bracketed by binary scaling to `[1,2)` and the `atanh` series, and checked
against `4 ln 2 + ln k`.

**The boundary.** With exact rationals `Phi(k)`, `A(k)` and these brackets:

* for every `k in 25..46`: `A(k) > ln 2` and the union condition holds at
  `u = 3` (certified with upper log bounds), hence for every `u >= 3`;
* `A(46) = 2.353174... > ln 2`, and at `u = 3`
  `2 L (u+2) Phi^2 = 11.765869... >= ln 736 + 6 ln 2 = 10.760113...`;
* `k = 47`: `A(47) = 1.015632... > ln 2`, the condition fails at `u = 20`
  (`22.343915... < 22.565121...`, lower bounds) and holds at `u = 21`
  (`23.359547... >= 23.258269...`, upper bounds); with the monotonicity in
  `u` this is exactly `u >= 21`, and the threshold
  `(ln 752 + 3 ln 2 - 2A)/(A - ln 2)` is `<= 21` (the lower side is the
  failure at `20`);
* `k = 48`: `A(48) = 0.220808... < ln 2` and
  `ln 768 + 3 ln 2 - 2A > 0`, so every `u >= 0` fails (at `u = 0`:
  `0.441616... < 8.723231...`); `Phi(48) > 0`;
* `Phi(49) = -0.002006691... < 0`, and `Phi(k) < 0` for every `k >= 49`
  since `T > 0`.

All the displayed decimals in the note (`2.35317`, `1.01563`, `0.22081`,
`11.765869`, `10.760113`, `22.343915`, `22.565121`, `23.359547`,
`23.258269`, `0.441616`, `8.723231`) are confirmed. Theorem 2.2 is correct
as stated, and the extension from `25..45` to `25..46` (plus `k = 47` at
`u >= 21`) is real.

## 3. Item 2: the joint-law `B_r` bound (PASS with repairs R-O5N-1, R-O5N-2)

**The lemmas and the certificate are correct.** I re-derived them from the
definitions. `{located at d}` with `d != 0` is contained in
`{hit at d, no hit at 0}`, whose probability is `f(d) - J(0,d)`; for disjoint
windows `J(0,d) = p_loc f(d)`, and `P_d <= min(r_d, 1/60)` is (I-SINGLE).
For a set `U` of origins with windows pairwise disjoint and disjoint from
those of `0` and `d`, the hit indicators are mutually independent, so
`P(hit d, no hit 0, no hit U) = f(d)(1-p_loc) prod_{u in U}(1-f(u))`, and
`{located at d}` is contained in that event. The vote bound
`E[G_r] - E[V_r] >= n(P - 2B_r - 1/10)` and Hoeffding give the per-counter
margin. One repair is a quantifier: the theorem's conclusion `(P-sound)`
needs the conditions at **every** counter `r` (the union bound is over all
`L - 31` counters), not at one `r` as the statement literally read
(R-O5N-2).

**The defect: the packet's paired run automaton at wrapped shifts.** The
near joint values `J(0,s)` for `s in L-30..L-1` printed by the packet's
verifier are too small. Its automaton scans one cycle starting at
`min(sigmas) - 15` with the run state initialised to `0`, so a matching run
that straddles the scan boundary is lost: for `s` close to `L` the completing
window ends past the scan end and the flag test `s <= v <= s + 15` never
fires at the wrapped representative. Concretely at `k = 25` (`L = 400`) it
prints `J(0,384) = 0.005947...` and `J(0,392) = 0`, while the exact values
are `0.010776...` and `0.000109...` (the same as `J(0,16)` and `J(0,8)`, by
the symmetry).

That these values are wrong is provable inside the note's own model: the
family satisfies `S[(14-i) mod L] = S[i]` for every `i` (checked exactly at
`k = 2, 3, 25`), so in `Z`-coordinates the truth is even (`Z[-i] = Z[i]`),
the observed product law is reflection invariant, and reflection maps a hit
at origin `s` to a hit at origin `-s`. Hence `J(0,s) = J(0,L-s)` **exactly**.
The packet's values violate this identity for every wrapped `s`; the exact
values satisfy it (checked for all 60 near shifts).

My exact values come from the double telescoping, which agrees with the
packet's automaton at every non-wrapped shift and is validated exhaustively
against enumeration of all observed words on scaled models (`w = 2, 3`,
three truths, every `s`). With them:

```
C = sum0n - p_loc Sn = 0.000357137...      (packet: -0.004690388...)
Sigma0(25) = 0.259392...                   (packet: 0.254345...)
P_lower(25) = 0.510829...                  (packet: 0.515877...)
B_max(25) = 0.068331...                    (packet: 0.073379...)
Psi(25) = 0.274167...                      (packet: 0.269119...)
Psi(42) = 0.020131...                      (packet: 0.002540...)
Psi(43) = 0.004384...                      (packet: -0.013207...)
Psi(44) = -0.008665...
Psi(46) = -0.037231...                     (packet: -0.054823...)
```

`P_lower` moves down by `0.005048...` (the missing mass of the wrapped joints)
and `B_max` down as well by `0.005048...` (the near-`d` bound
`min(f(d) - J(0,d), 1/60)` is smaller with the larger exact `J`), so `Psi`
moves up by `0.005048...`.

**The union condition must use `Psi`, not `Phi`.** The packet's `[C]` scan
advances its range when `Psi > 0` and `union_ok(k, 3)`, but `union_ok` tests
the condition at `Phi(k)`. The joint-law certificate needs
`2 L (u+2) Psi^2 >= ln L + (u+3) ln 2`: at `k = 42`,
`2 L 5 Psi^2 = 2.72... < ln 672 + 6 ln 2 = 10.67...`. With the condition at
`Psi` the certificate holds exactly for `25 <= k <= 40` (`k = 40`:
`15.46... >= 10.62...`; `k = 41`: `7.29... < 10.64...`; `Psi(41) > 0` but the
condition fails, and `Psi(44) < 0`). The scan of the packet covers `k` up to
`59`; for `k >= 65` the margin is negative without any `B_r` bound
(`Psi(k) <= P_lower(k) - 1/10 <= P_lower(65) - 1/10 < 0`, since
`P_lower(65) = 0.0796... < 1/10` and `P_lower` decreases by
`p_loc T = 0.010780...` per unit of `k`), and my scan covers `25..65`
exactly, so `25..40` is the exact range.

The qualitative conclusion of the packet is unchanged and in fact stronger:
the joint-law route does **not** extend the range of Section 2, and it is
further from it than the packet stated.

## 4. Item 3: the located-mass obstruction (PASS with repair R-O5N-3)

**The proposition.** `U = {32t : 1 <= t <= m}`, `m = floor((L-31)/32)`. The
windows are pairwise disjoint (spacing `32 > 30`) and avoid `0`
(`32t >= 32`). For `v in U`, `{only v}` implies `{hit v, no hit 0, no hit
U \ {v}}` of probability `f_0 (1-p_loc)(1-f_0)^{m-1}`; for `v notin U` the
events `{only v}` are disjoint and all contained in `{no hit at U}`, so
their **sum** is at most `(1-f_0)^m` (not `(L-m)` times it - the note's
"S summing gives the bound" is terse but the bound is the correct one). I
re-derived this and independently compute `P_upper(413) >= 1/10 >
P_upper(414) = 0.099978...`, `m(414) = 206 > 74` and `(1-f_0) < 74/75`, so
`P_upper` is decreasing for `m >= 74` and `K0 = 414` is the first index.
`P < 1/10` then gives `P - 2B_r - 1/10 < 0` for every `r` and every
`B_r >= 0`, so the majority certificate cannot be positive there. This is an
obstruction to the route, not a refutation of `(P-sound)`.

**The repair.** The parenthetical "the gate `{P <= 1/3}` becomes available
exactly there" claims more than is proved: `P < 1/10` shows the gate is
available for `k >= 414`, but nothing rules out `P <= 1/3` earlier (the
displayed `P_upper(413) >= 1/10` is far from `1/3`). The repair removes
"exactly there" and says the gate is then available.

## 5. Item 4: the exact cyclic trace scheme (PASS)

**The reduction is correct.** In `Z`-coordinates every hit origin is an
observed `G` (the family's characterisation), and the transfer matrix on
states `(a, o)`, `a` an Aho-Corasick state of the 16 anchor windows and
`o = s - d mod L` the offset of the marked origin `d` at position `s`, with a
transition allowed iff it creates no occurrence whose origin is `!= d`, has
the following trace property. An occurrence completing at `v` with anchor
`j` has origin `v - 15 + j`, so it is allowed iff `o = 15 - j`. A located
word has exactly one active origin, hence no period `< L` (a `d'`-periodic
word has a `d'`-periodic active set, of size a multiple of `L/d'`), so its
`L` rotations are distinct closed walks and the offset component separates
them; a non-located word meets a forbidden occurrence from every start. So
`P_d = trace(M_d^L)/L` and the sums for `P` and `B_r` follow. The offset is
behaviourally relevant exactly for `o in [0,15]` (`o = 15 - j`) plus one
resolved class for `o >= 16`, hence 17 classes and at least `207 x 17 =
3519` product states; the trie of the 16 anchor windows has exactly 208
nodes (independently rebuilt).

**The labelling is correct.** Section 5 opens with "Nothing in this section
is verified finite; it is a scheme with an accounting", the Result section
says "not evaluated", the honesty section lists it as **scheme**, and the
ledger says "reduced and accounted, not evaluated". Nothing in it is used as
a premise. The cost accounting is arithmetically right (`16 x 16 x 207^3 =
2.27e9`, `log_2(60^400)/30 = 78.8` so 79 primes, `79 x 2.27e9 = 1.8e11`,
`3519^2 x 8 = 99.1 MB`). The one remark (R-O5N-4): the heading "Accounting
5.2 (verified counts)" overstated - only the 208-node count is verified; the
17 offset classes are an argument, and the packet verifier's `[E]` checks
`207 x 31 = 6417` instead, which is unrelated to the note's `207 x 17`.

## 6. Item 5: scope (PASS)

* **O5 OPEN.** The Status, Section 0, Section 6, Section 7, Section 9 and
  the Ledger of the note all keep the universal O5 statement **OPEN**, and
  the gap-map paragraph added by the branch keeps the O5 label OPEN. Nothing
  is upgraded: the only proved statements are slice `(P-sound)` on the named
  family and conditional statements.
* **No other leaf.** The branch's two commits touch only
  `docs/research/x10-o5-next-506.md`, `docs/research/verify_506_x10_o5_next.py`
  and the O5 progress entry of `docs/research/m2-gap-map-506.md`. No Lean, no
  manuscript, no other leaf.
* **Imports at their audited scopes.** The Section 1 table cites only
  statements that are PASS-audited at the stated scope (Section 1 above),
  and the repaired statements of R-O5R-1--R-O5R-4 are respected (Section 1).
* **Nothing off the slice.** Everything is at `B = L`, `L >= 400`; the
  delta form uses the standard `u = ceil(log2(1/delta))` conversion with the
  yardstick, `u >= 3` for `delta <= 1/8`.

## 7. Item 6: the packet's verifier (PASS with remarks)

Rerun on this branch: `161 checks, 0 failed` in 3m23s. The block counts are
`[0] 3`, `[A] 26`, `[B] 53`, `[C] 68`, `[D] 6`, `[E] 2`, `[F] 3`. Most checks
are substantive: `[A]` recomputes `p_loc`, the class values and their
locality at different positions; `[B]` checks every `k` of the boundary with
two-sided log brackets; `[D]` checks the minimal `K0` and the monotonicity
inputs; `[C]` checks `J <= f` and far factorisation. The following are
defective or vacuous:

* `[C]` the paired run automaton is wrong at wrapped shifts (Section 3), so
  all 60 `J` checks, `Sigma0`, `P_lower`, `B_max` and the `Psi` values are
  computed from wrong joints; the checks `J <= f` and `Psi(46) < 0` still
  pass, but they no longer test the note's numbers;
* `[C]` `union_ok` is called with `Phi`, not with `Psi` (Section 3), so the
  claimed joint-law range is not tested at all;
* `[C]` the range scan stops at `k = 59` and the "exact boundary" check only
  compares `Psi(K)` and `Psi(K+1)`; the all-`k` claim needs the argument of
  Section 3, which the verifier does not contain;
* `[B]` the threshold check `20 < thr_upper <= 21` is one-sided (`thr_upper`
  is an upper bound); the lower side is supplied by the separate failure
  check at `u = 20`, so the claim is established jointly, but the check
  alone does not test it;
* `[E]` `check(207 * 31 == 6417, "offset-automaton product states 207 x 31")`
  is pure arithmetic and does not test the note's `207 x 17 = 3519`;
* `[F]` are substring checks of the note and the gap map (appropriate for
  documentation integrity, not mathematical checks).

None of this makes the verifier vacuous overall, and its rerun is green;
but the joint-law block could not have caught the errors it was meant to
guard.

## 8. Repairs applied on this branch

| Repair | Where | Change |
|---|---|---|
| R-O5N-1 | [x10-o5-next-506.md](x10-o5-next-506.md) Section 0 (Theorem 3.3 bullet), Corollary 3.4 and the sentence after it, Remark 4.3, Section 8 `[C]`, Ledger | The joint values for wrapped shifts are the exact ones; `C = 0.000357137...`, `Sigma0(25) = 0.259392...`, `P_lower(25) = 0.510829...`, `B_max(25) = 0.068331...`, `Psi(25) = 0.274167...`, `Psi(40) = 0.049164...`, `Psi(41) = 0.033348...`, `Psi(44) = -0.008665...`, `Psi(46) = -0.037231...`; the joint-law certificate (union condition at `Psi`) covers `25..40`, not `25..42`; a dated repair note records the cause |
| R-O5N-2 | Section 3, Theorem 3.3 | "If `Psi(r) := ...`" -> "If, for every counter `r`, `Psi(r) := ...`" (the union bound needs all counters) |
| R-O5N-3 | Section 4, Proposition 4.1 bullet | "the gate `{P <= 1/3}` becomes available exactly there" -> "the gate `{P <= 1/3}` is then available" |
| R-O5N-4 | Section 5, Accounting 5.2 heading | "verified counts" -> "state counts; only the trie node count is verified" |

No theorem statement changes except the quantifier of R-O5N-2; R-O5N-1
corrects the numbers of a route that is explicitly weaker than the plain
certificate, and R-O5N-3/R-O5N-4 narrow displays.

## 9. The independent verifier

`python3 docs/research/verify_506_x10_o5_next_audit.py` (375 exact checks,
`0` failed, 2m35s):

* `[0]` rational `ln` brackets with two independent series for `ln 2` and
  the consistency `ln(16k) = 4 ln 2 + ln k`.
* `[A]` `c* = G` at `p = 7`, the 16 anchor windows distinct with `G` at `j`,
  `C` at `j+8` and `A` elsewhere, the reflection symmetry `S[14-i] = S[i]`,
  the 208-node trie, `207 x 17 = 3519` and the matrix size.
* `[B]` `p_loc = (19/20)^16 (7/4)` exactly, the telescoping against the
  literal `2^16`-term inclusion-exclusion at `sigma = 0, 8, 16`, `S(k)`
  summed over every origin for `k = 25..65`, its exact linearity, the
  imported `S(25)` and `T`, `Phi(48) > 0 > Phi(49)` and the exact `Phi`
  range.
* `[C]` `A(k) > ln 2` and the union condition at `u = 3` for every
  `25 <= k <= 46`, the exact `k = 47` boundary `(20, 21]`, the `k = 48`
  impossibility, and the displayed decimals.
* `[D]` the double telescoping against exhaustive enumeration on scaled
  models, `J <= f`, the reflection symmetry of all 60 near joints, far
  factorisation, `k`-independence, the exact `C`, `Sigma0`, `P_lower`,
  `B_max(25)`, the corrected `25..40` range at the union condition with
  `Psi`, and the all-`k` complement.
* `[E]` the located-mass bound at `413/414`, the minimality of `K0`, the
  monotonicity inputs and far independence.
* `[F]` the offset-class count and note/gap-map text checks.

## 10. Honesty

**Proved here (my own arguments):** the telescoping identity for one origin
and for two origins (with the exhaustive scaled-model validation); the
reflection symmetry `J(0,s) = J(0,L-s)` of the family; the corrected
joint-law range at the union condition; the all-`k` complement via
`P_lower`. **Verified finite (exact, bounded):** `S(k)` for `k = 25..65`,
the log-bracketed boundary values, the near joints and the corrected
`Psi` values, the 208-node trie, `K0 = 414`. **Imported audited:** the
statements of Section 1 at their scopes. **Open:** the universal vote bound
on `RES'`, the exact located and bad-shift masses of the family, the family
beyond the certified range, the gate for the family, `(P-complete)` on
`U \ E_16`, `B > L`, composition into `X10'`. No general lower bound is
claimed and no milestone is completed.

## Ledger

- **Question.** Is the O5 next packet at exactly `eps = 1/20`, slice
  `B = L`, `L >= 400`, correct: the exact union boundary of the
  periodic-defect family (Theorem 2.2, range `25..46` plus `k = 47` at
  `u >= 21`, `k = 48` impossible), the joint-law `B_r` bound for general
  `S in RES'` and its certified family range, the located-mass obstruction,
  the trace scheme and its labelling, the scope, and the 161-check
  verifier?
- **Result.** Yes, with four repairs. Theorem 2.2 is confirmed exactly
  (`A(46) = 2.35317...`, `A(47) = 1.01563...`, `A(48) = 0.22081...`, the
  threshold `21` at `k = 47`, `Phi(49) < 0`). The joint-law lemmas and the
  vote certificate are correct, but the packet's wrapped near joints are
  understated (its scan-boundary run loss), so `C`, `Sigma0`, `P_lower`,
  `B_max` and the `Psi` values are corrected and the certified range at the
  union condition is `25..40`, not `25..42`. The located-mass obstruction is
  correct (`P_upper(414) = 0.099978... < 1/10 <= P_upper(413)`,
  `K0 = 414`), with one parenthetical narrowed. The trace reduction is
  correct and is labelled not evaluated. Scope is respected. O5 stays OPEN.
- **Epistemic class.** Independent audit research note with exact finite
  verification: per-item PASS / PASS with repairs, no closure, no general
  lower bound, no counterexample to the universal statement.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the packet's Section 1 imports at
  their audited scopes.
- **Evidence.** Sections 1-9; `verify_506_x10_o5_next_audit.py` (375 exact
  checks); the packet's own verifier re-run (`161 checks, 0 failed`).
- **Failed approaches.** The packet's paired run automaton over one scan
  cycle, as a way to get wrapped joint values (it loses runs across the
  boundary; the reflection symmetry detects it); the packet's `[C]` union
  check at `Phi` instead of `Psi` (it hides the collapse of the joint-law
  range). My own first cyclic DP attempt had the same boundary defect, which
  is why the delivered verifier uses the double telescoping, validated
  exhaustively.
- **Recommended next packet.** Repair the packet verifier's joint block
  (or drop it in favour of the audit's), and continue with an exact cyclic
  trace of the located mass for the family (modular arithmetic with CRT, or
  directed-rounding interval arithmetic), or a `B_r` bound for general
  `S in RES'` that exploits clustered hits; the universal O5 statement
  stays OPEN.
- **Branch and commit.** `research/506-s50-o5nextaudit-20261215`, based on
  `origin/research/506-s50-o5next-20261215` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`; pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
