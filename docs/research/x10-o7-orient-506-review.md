# Independent audit: x10-o7-orient-506 (O7/E27 reversal boundary, antipodal endpoint obstruction, ZC antisymmetric blindness)

Status: **independent audit note.** Session 50, 2026-12-23. Branch
`research/506-s50-o7orientaudit-20261223`, based on
`origin/research/506-s50-o7orient-20261223` at
`563a819e378699c7533ebf487ab1b1ac9dbe040b`. `origin/optimal-noisy` was at
`54866458` when the target was written and has since moved to `2be85fcb`,
which is merged into this audit branch (clean auto-merge; both sides of the
gap-map entry kept).

Target (read from scratch; I did not write it):
- [x10-o7-orient-506.md](x10-o7-orient-506.md)
- [verify_506_x10_o7_orient.py](verify_506_x10_o7_orient.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`,
worst-case word-RAM `O(nL)` for `n>=1`).

References read (repaired/audited forms, on `origin/optimal-noisy`): the
O7/E27 entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-agg-506.md](x10-o7-agg-506.md) and
[x10-o7-agg-506-review.md](x10-o7-agg-506-review.md) (R-O7AG-1--R-O7AG-5);
[x10-o7-off-506.md](x10-o7-off-506.md) and
[x10-o7-off-506-review.md](x10-o7-off-506-review.md) (R-O7OF-1--R-O7OF-4);
[x10-o7-proj-506.md](x10-o7-proj-506.md) and
[x10-o7-proj-506-review.md](x10-o7-proj-506-review.md) (R-O7PR-1);
[x10-o7-sep-506.md](x10-o7-sep-506.md) and
[x10-o7-sep-506-review.md](x10-o7-sep-506-review.md) (R-O7SEP-1--R-O7SEP-4);
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 (Theorem R, Corollary R1;
audited in [b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md));
[psound-wide-506.md](psound-wide-506.md) (§4.2 pair (J5), Lemma Upoly);
[composition3-promise-506.md](composition3-promise-506.md) and
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition P/V).

Independent audit verifier (new, stdlib only, no shared code with the target
verifier): [verify_506_x10_o7_orient_audit.py](verify_506_x10_o7_orient_audit.py).
It uses integers and `Fraction`s only (no floating point in any decision)
and independently recomputes: `[A]` the antipodal symmetry at even `h`,
`L = h/2+1` (exhaustive at `h = 4, 6` for `n_ab = n_ba` and for the
endpoint-pair multiset of `x` vs `reverse(x)`, the noisy ordered marginal
exhaustively at `h = 4` and on a deterministic sample at `h = 6`, the closed
form and the `L = h/2+2` sensitivity); `[B]` the `L`-window fibre census at
`(h,L) = (6,4), (8,5)`, primitivity, non-rotation of `reverse(x)`, equality
of endpoint marginals against difference of the full read laws, and the
`h = L` rotation-class fibres; `[C]` the ZC tensor form of `D = q_S - q_g`,
its reversal invariance, `sum D = 0`, zero mean of antisymmetrised
features, symmetric endpoint marginals and `P_S = P_g + delta` at
`L = 2, 3, 4`; `[D]` the second-order identity `E_x - E_rev = 2 sum q q f_a`
exactly at `L = 2, 3` for four kernels and three words, blindness of the
collision/Hamming/reverse-pair kernels, and the zero ZC mean difference of an
endpoint-based antisymmetric kernel; `[E]` the pinned collision
second-moment gaps at `L = 2..5`; `[F]` the Proposition 5 chain at
`L = 19362` (exact `P_g(C,C)`, `p`, `a`, `z`, the `10^14` exponent,
`n >= 128 L^5`, `L^5 >= 2287500`, `32*2^-100 = 2^-95`); `[G]` Theorem 1(a) by
exhaustive enumeration of the two-read law at `L = 2` and Theorem 1(b)'s
mean identity for non-invariant features; `[H]` the `W_1(g)` counterexample
of R-O7OR-1. Run: `OK (x10-o7-orient-506 audit, 14970 checks)`, about 3.6 s,
a few tens of MB.

Packet verifier:
- before the repairs: `python3 docs/research/verify_506_x10_o7_orient.py` ->
  `OK (x10-o7-orient-506, 149962 checks)`; `--mutate` ->
  `OK (x10-o7-orient-506, 149967 checks, mutations included)`;
- after the repairs of R-O7OR-5: the same counts (`149962` / `149967`), so
  the note's displayed counts stay accurate.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Main claims (reversal boundary for interactions, antipodal endpoint obstruction, ZC antisymmetric blindness) correctly stated and proved at the stated scope; the reversal-invariant boundary not overclaimed into a closure | **PASS with repairs** (R-O7OR-2, R-O7OR-4, R-O7OR-6) |
| 2 | Uses ZC/agg/off/proj/sep facts within audited scope; not a retry of already ruled-out classes | **PASS with repairs** (R-O7OR-1, R-O7OR-3) |
| 3 | Recommendation (interior coordinates, mixed orientation components) honest; O7/E27 remains OPEN; exactly `epsilon = 1/20`; no new axiom/sorry/admit | **PASS** |
| 4 | Verifier runs, pinned and non-vacuous; independent audit verifier provided | **PASS with repairs** (R-O7OR-5) |

AUDIT-STATUS: <<Independent audit `o7orientaudit-20261223` (2026-12-23), [x10-o7-orient-506-review.md](x10-o7-orient-506-review.md) §0. Verdicts (target verifier after the repairs `OK (x10-o7-orient-506, 149962 checks)` and `--mutate` `OK (x10-o7-orient-506, 149967 checks, mutations included)`, counts unchanged; audit verifier [verify_506_x10_o7_orient_audit.py](verify_506_x10_o7_orient_audit.py), `OK (x10-o7-orient-506 audit, 14970 checks)`, no shared code): overall **PASS with repairs** (R-O7OR-1--R-O7OR-6; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`): item 1 **PASS with repairs** (Theorems 1-4 correct at their stated scopes; R-O7OR-2: Theorem 4(iii)'s expansion display is for `f_s`, not `f`; R-O7OR-4: Corollary 5 reworded and the §6 table row clarified - Theorem 3 obstructs endpoint-based statistics of any orientation; R-O7OR-6: §7's "the full read laws of `x` and `rev(x)` do differ there" is not true in general, exact case `h = 4`, `L = 3`, `x = ACAG` where `rev(x)` is a rotation; the boundary is not claimed as a closure); item 2 **PASS with repairs** (ZC/agg/off/proj/sep facts used at their audited scopes; R-O7OR-1: Remark 4.3 dropped the complement condition of the repaired o7agg Lemma 2 - at `L = 2`, `g = ACG`, `r = 1`, `W_1(g) = Sigma^2 \ {TT}` and the endpoint statistic is a `W_1`-projection; R-O7OR-3: the (ZC) import is narrowed to `C_0 <= 10^12` at `L = 19362`, the audited pin; no retry of `T(g)`/`W_r(g)`-projection, `BTAG`, Lemma SEP, fixed-order or sub-`L/8` classes); item 3 **PASS** (O7/E27 stay OPEN, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`; the recommendation of interior coordinates with mixed orientation is honest); item 4 **PASS with repairs** (R-O7OR-5: two inert checks replaced by a nonzero off-diagonal count pin and a full-read-law-difference check, counts unchanged; the mutation block is semantic, not source mutation)>>

## 1. Item 1: the main claims

**PASS with repairs.**

**Theorem 1 (reversal boundary, arbitrary statistics) - correct.** I
re-derived it: by (R) (`q_{rev x}(y) = q_x(rev y)`, o7agg Lemma 3, audited)
and rotation invariance of `q`, `q_{x'}` is the pushforward of `q_x` under
read reversal, so `rev(Y)` has law `q_x^{(x)n}` when `Y ~ q_{x'}^{(x)n}`;
for `F o rev = F` every bounded test function has equal expectation. Part
(b) is the substitution `sum_y q_{x'}(y) phi(y) = sum_y q_x(y) phi(rev y)`.
My audit verifier checks (a) exhaustively on the two-read sample space at
`L = 2` (`x = AC`, `x' = CA`) and (b) exactly for three features at
`L = 3`. This genuinely contains o7agg Theorem 3 (per-read aggregates of
reversal-invariant features) and extends it to arbitrary
reversal-invariant statistics at any `h >= L`; the remark that a surviving
candidate "must be orientation-sensitive" is a necessary condition, not a
sufficiency claim.

**Theorem 2 (interaction-kernel decomposition) - correct.** Since
`F_f = F_{f_s}`, expanding `q_{x'} = rev_* q_x` gives
`E_x[F] - E_{x'}[F] = C(n,2) sum q_x q_x (f_s - f_s o rev)
= 2 C(n,2) sum q_x q_x f_a`, and `f o rev = f` makes `f_a = 0` (full-law
blindness by Theorem 1(a)). Corollary 3's four kernels are checked:
equality is preserved by reversal, `d(rev y, rev z) = d(y, z)`, the `k`-mer
multiset of `rev y` is the reversed multiset of that of `y`, and
`y = rev z` iff `rev y = z`. My audit verifier recomputes both sides of the
identity from the read law for four kernels and three words at `L = 2, 3`.

**Theorem 3 (antipodal endpoint obstruction) - correct.** (i) is the
bijection `i -> i+d` with `2d = h`: `n_ab = # {i : x_i = a, x_{i+d} = b}
= # {j : x_j = b, x_{j+d} = a} = n_ba`. (ii) is the exact expansion
`h P_x(a,b) = h c^2 + c dm (cnt_a + cnt_b) + dm^2 n_ab` (`K(a|z) =
c + dm 1{z = a}`, `c = 1/60`, `dm = 14/15`), symmetric in `(a,b)` by (i),
and `P_{x'}(a,b) = P_x(b,a)`; the exact condition is `2(L-1) = 0 mod h`,
i.e. `h = 2(L-1)`, which is the family. (iii) is multiset transposition.
The consequence is exact for the endpoint count vector, a sum of `n` iid
draws from `P_x = P_{x'}`. My audit verifier checks (i) and (iii)
exhaustively at `h = 4, 6`, recomputes the noisy marginal from the read law
(exhaustive `h = 4`, sampled `h = 6`) against the closed form and against
`x'`, and confirms the sensitivity at `L = h/2 + 2`. The in-class instances
`(h,L) = (6,4), (8,5)` are verified finite (fibre = rotation class,
primitive, `rev(x)` not a rotation) - and I add that the full read laws
there differ while the endpoint marginals agree, so the obstruction is
endpoint-specific.

**Theorem 4 (antisymmetric mean-blindness at ZC) - correct (proof display
repaired).** (i) From `(ZC-T1)`'s tensor form: the middle factor is a
permutation-invariant product measure and the endpoint factor
`(delta_C-delta_A)(x)(delta_A-delta_C)` is invariant under swapping the two
factors, which is exactly read reversal. (ii) is the substitution
`sum D phi = sum D(rev y) phi(y) = -sum D phi`. (iii) is correct as
argued, but the expansion `E_S[F]-E_g[F] = 2C(n,2) sum D q_g f
+ C(n,2) sum D D f` is an expansion of `F_{f_s}`; the display is repaired
to `f_s` (R-O7OR-2). The statement is unchanged: `f_s` is endpoint-based
when `f` is and is jointly antisymmetric when `f` is. My audit verifier pins
the tensor form of `D`, the reversal invariance, the antisymmetrised zero
means, the symmetric marginals and `P_S = P_g + delta` at `L = 2, 3, 4`.

**Boundary, not closure.** Section 6 is a synthesis of necessary conditions
and Section 7 explicitly disclaims lower bounds and uniformity. I found no
place where a boundary statement is turned into a closure. Two prose
overstatements are repaired: Corollary 5's "survives Theorem 3's family at
the level of means" (R-O7OR-4; Theorem 3 obstructs endpoint-based
statistics of any orientation, and a non-endpoint feature is simply outside
its family) and Section 7's "the full read laws of `x` and `rev(x)` do
differ there" (R-O7OR-6; false at `h = 4, L = 3, x = ACAG`, where
`rev(x) = GACA` is a rotation and the laws coincide).

## 2. Item 2: use of the audited sources

**PASS with repairs.** Each import is used at its audited scope: (R) is
o7agg Lemma 3 (audited) and the b-gt-l-lemmaw2 §0 reflection identity (that
note is audited); (J5) is psound-wide §4.2 (audited); (PV) is the audited
Definition P/V interface; (ZC-T1) is o7agg Theorem 1 (audited); (ZC-T2) is
cited at the pinned instance only, which is exactly the repaired scope
R-O7AG-1. Two points are repaired:

- **R-O7OR-1.** Remark 4.3 said the endpoint aggregate "is not a
  `W_r(g)`-projection when `W_r(g)` is not all of `Sigma^L` (o7agg Lemma 2,
  repaired R-O7AG-3)". The repaired Lemma 2 also needs the complement
  condition; without it the sentence is false: at `L = 2`, `g = ACG`,
  `r = 1`, `W_1(g) = Sigma^2 \ {TT}`, so the `W_1` counts determine every
  read count (the `TT` count is `n` minus the others) and the endpoint
  statistic *is* a `W_1`-projection. My audit verifier checks that the
  `W_1` count vectors separate all 16 reads.
- **R-O7OR-3.** The (ZC) import says "for every integer `C_0 >= 1`, at
  `L = 19362`". The audited o7sep statement is `L = 19362` for
  `C_0 <= 10^12` (Remark ZC-1's exact pin) plus the existence of a
  sufficient `L >= 19362` for every `C_0`; the `10^12` scope is the one the
  merged notes use. (The inequalities are in fact far from failing at
  `L = 19362`: the left sides of (2), (3) are below `10^-403`, `10^-402` of
  their bounds at `C_0 = 1`, so the narrowing is textual, not a
  mathematical limitation of the family.) No theorem of the target note
  uses the budget membership, so nothing else changes.

**Not a retry.** The note does not redo the `T(g)`-projection (o7proj), the
`W_r(g)`-projection (o7off), `BTAG` or Lemma SEP (o7sep), fixed-order or
sub-`L/8` families (foblind/blind), or the reversal-invariant per-read
aggregate boundary (o7agg). The classes it treats are new: arbitrary
reversal-invariant statistics, jointly invariant interaction kernels,
endpoint-based statistics at the antipodal family, and antisymmetric
statistics at ZC. The endpoint aggregate is the candidate *recommended* by
the o7agg audit, and it is obstructed here on a different family
(`h = 2(L-1)`), not retried on the reversal family.

## 3. Item 3: recommendation, O7/E27, epsilon, axioms

**PASS.** The recommendation (interior coordinates, both an orientation-odd
and an orientation-even component, e.g. a mixed ordered `r`-mer aggregate at
the antipodal family) is a direct consequence of the three boundaries and is
stated as a next step, not as a solution. O7 and E27 are stated OPEN in the
status line, Result item 6, Section 7 and the ledger; no leaf or milestone is
upgraded. Exactly `epsilon = 1/20` is used, with no other rate. The note is
not Lean and introduces no `axiom`, `sorry` or `admit`.

## 4. Item 4: the verifiers

**PASS with repairs.** The packet verifier reruns as stated (`149962`
default, `149967` with `--mutate`, about 4 s, a few tens of MB) and is
substantive: `[A]` is exhaustive over all `h`-words at `h = 4, 6` for the
antipodal symmetry and multiset equality, with the noisy marginal closed
form at `h = 4, 6` (exhaustive at `h = 4`, sampled at `h = 8` as the note
says); `[B]` is the exact fibre census; `[C]`, `[D]` are exact rational
identities over every read; `[F]` pins the exact chain at `L = 19362`.

Two checks were inert and are repaired (**R-O7OR-5**): `[A]`'s
`cnt_words == 4**h` (a loop counter) and `[B]`'s `max(3/4, 1/4) >= 1/4` (an
arithmetic fact about the obstruction, independent of the note). They are
replaced one-for-one by (i) the nonzero off-diagonal pin
`n_{A,C} = n_{C,A} = 1` for `x = A^{h-2}CG` at each `h`, so the symmetry is
not `0 == 0`, and (ii) `read_law(x,L) != read_law(rev(x),L)` at `(6,4)` and
`(8,5)`, which is the statement that the obstruction is endpoint-specific.
The counts stay `149962` / `149967`. The `--mutate` block consists of
independent wrong-variant checks (wrong distance, induced marginal
asymmetry, non-invariant kernel, non-antisymmetric kernel, wrong difference
vector), not of mutations of the verifier source; this is the usual pattern
of the 506 verifiers and the checks are genuine. The independent audit
verifier above supplies an implementation written from scratch.

## 5. Repairs (R-O7OR-1--R-O7OR-6)

All are applied on this audit branch, in
[x10-o7-orient-506.md](x10-o7-orient-506.md) except R-O7OR-5, which is in
[verify_506_x10_o7_orient.py](verify_506_x10_o7_orient.py):

- **R-O7OR-1 (Remark 4.3).** Added the complement condition of the repaired
  o7agg Lemma 2 and the counterexample `L = 2`, `g = ACG`, `r = 1`.
- **R-O7OR-2 (Theorem 4(iii) proof).** The expansion display is for `f_s`
  (since `F_f = F_{f_s}`); the theorem is unchanged.
- **R-O7OR-3 (Section 1, (ZC) import).** `L = 19362` is pinned for
  `C_0 <= 10^12`; for every `C_0` a sufficient `L >= 19362` exists.
- **R-O7OR-4 (Corollary 5 and Section 6 table).** "survives Theorem 3's
  family at the level of means" reworded: Theorem 3 obstructs endpoint-based
  statistics of any orientation; a non-endpoint orientation-odd feature is
  outside its family but is still mean-blind at ZC. The table row "order k"
  now says "any function of the endpoint counts" (the higher-order
  `J`-tuple statement of Remark 4.2 is not claimed).
- **R-O7OR-5 (target verifier).** Two inert checks replaced by substantive
  ones (nonzero off-diagonal pin; full read laws differ), counts unchanged.
- **R-O7OR-6 (Section 7).** "the full read laws of `x` and `rev(x)` do
  differ there" narrowed: they are not forced to agree; they differ at
  `(6,4)` and `(8,5)` and coincide at `h = 4`, `L = 3`, `x = ACAG`.

## 6. Gap-map / docs checks

- `python3 docs/research/verify_506_m2_gap_map.py` ->
  `OK: 1685 gap-map checks passed` (`1683` before the `origin/optimal-noisy`
  merge of `2be85fcb`, `1681` before the AUDIT-STATUS was added).
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.

The O7/E27 entry keeps its OPEN label; only an AUDIT-STATUS paragraph is
added.

## 7. Scope / epistemic boundary

The audited results are boundary statements for named statistic families -
arbitrary reversal-invariant statistics and jointly invariant interaction
kernels on the reversal family, endpoint-based statistics on the antipodal
family `h = 2(L-1)`, and antisymmetric statistics at the ZC pair - at
exactly `epsilon = 1/20`. They are not a shared certificate, not a uniform
`B`-scaled separation lemma, not a lower bound, and do not close O7/E27 or
milestone 2; they say nothing about other noise rates. `(O3)`, Lemma W in
general, `(H-cov)`, `(6.1)` for `L >= 601` and the pair form are untouched.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7OR-1--R-O7OR-6: `W_r(g)` complement condition, `f_s` display, (ZC) `C_0` scope, Corollary 5 and §7 wording, two inert verifier checks; no change to any theorem). O7/E27 remain OPEN.**
