# Independent audit of `lemmaw-adaptive-506.md` (#506 milestone 2, leaf O7, `o7adaptaudit` packet)

Status: **independent audit review, no Lean, no milestone completion**. It
audits [lemmaw-adaptive-506.md](lemmaw-adaptive-506.md) (Theorem A: adaptive
identification at general `L`, conditional on a full-family gap; Theorem B:
`L <= 4` DNA both-in-class separation at `10^30 N*` with an `O(nL)` check)
and its companion verifier
[verify_506_lemmaw_adaptive.py](verify_506_lemmaw_adaptive.py) as shipped on
`origin/research/506-s50-o7adapt-20261215` (commits `77cb4443`,
`cda36d2d`, based on `origin/optimal-noisy` at `222baaca`). This branch is
based on that packet branch with `origin/optimal-noisy` merged in. Exactly
`epsilon = 1/20`; the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) applies
unchanged (milestone 2, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither
`h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`).

Audit verifier, written for this review with no code shared with the
packet's verifier:
[`verify_506_lemmaw_adaptive_audit.py`](verify_506_lemmaw_adaptive_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; `999,923` exact checks, about 25 s; blocks
A–J: shape counts and costs, the 5% channel and its contraction, `ln 2`
bounds and `c_B`, gap-lemma instances, Theorem L4D instances over all DNA
words `h <= 8`, the `C_0 = 10^30` chain in the note's and a weakened form,
the exponent algebra as exact linear forms, the Theorem E instance, runtime
arithmetic, and the Theorem A batch-2 bookkeeping).

Labels as in the packet note: **PASS**, **PASS with repairs**, **FAIL**;
**proved**, **imported audited**, **verified finite**, **evidence**,
**open**.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem A: read-dependent selector defeats the extension of the OBS pool counting; probabilities, (A-cond), cost `Theta(n1 L^3)`, not `O(nL)`, not Lemma W | **PASS** |
| 2 | Theorem B: `L in {2,3,4}`, all-DNA both-in-class pairs, `B > L`, `0 < delta <= 1/8`, complete and sound at `10^30 N*`, `O(nL)`; L4D, `1/(BU)`, `(14/15)^L/2^L`, constant chain, the `N*` import, exclusions | **PASS with repairs** (R-A1) |
| 3 | Theorem E (profile-equal pairs) and the open scope: Lemma W, O7 OPEN, E27 label, no other leaf, cross-length factor `L` | **PASS** |
| 4 | The packet verifier: rerun, non-vacuity, exact arithmetic, the 968,981 count, gap-map OK | **PASS** (notes N-A1, N-A2) |

AUDIT-STATUS: <<items 1 **PASS**; item 2 **PASS with repairs** (R-A1: the (B2) batch-2 exponent was `(ti+1) ln 2` with `ti/(ti+1) >= 3/4`; the correct sufficient condition is `(ti+2) ln 2` with `ti/(ti+2) >= 3/5`, weaker than (B1), so the theorem is unaffected); item 3 **PASS**; item 4 **PASS** (968,981 exact checks reproduce; gap-map verifier OK; block [G] checks endpoints only, full linear forms rechecked in the audit verifier, 999,923 exact checks)>>. Lemma W and O7 stay **OPEN**; E27 keeps its label.

## 1. Repairs

**R-A1 (2026-12-15, applied to the note §4, (B2)).** The note displayed
the batch-2 condition as `3 n2 gamma_0^2/160 >= (ti+1) ln 2` with
`ti/(ti+1) >= 3/4`. Since `2 exp(-x) <= 2^{-ti-1}` is equivalent to
`x >= (ti+2) ln 2`, the displayed exponent is one `ln 2` short. The
corrected condition `(ti+2) ln 2` with `ti/(ti+2) >= 3/5` is *weaker* than
(B1)'s `(ti+10) ln 2` requirement (because `3/5 > 3/13`), so the theorem
is unaffected. The repair is applied inline in the note with this date.

No other repair was needed: every other statement I re-derived is correct
as written (the three imprecisions in §6 below are not wrong statements and
are recorded for the reader, not edited).

## 2. Item 1: Theorem A (PASS)

What I re-derived from scratch, independently of the note's verifier:

- **Union bound and (A-cond).** For one coordinate, Bernstein (audited form
  of [lemmaw4-506.md](lemmaw4-506.md) §4.3) at `tau = gamma/4` gives
  `2 exp(-3 n1 gamma^2/160)`. Over `N_tot` coordinates,
  `2 N_tot exp(-3 n1 gamma^2/160) <= 2^{-ti-1}` is exactly
  `3 n1 gamma^2/160 >= (ti+2) ln 2 + ln N_tot`, and
  `(ti+1) ln 2 + ln(2 N_tot)` equals that. So (A-cond) is the correct
  separation-scale condition, including the `ln 2` bookkeeping. The
  coefficient `3/160` is `(3/10)(1/4)^2` (checked exactly, block J).
- **Selector argument.** On the event `|Zhat - E| <= gamma/4` everywhere,
  the argmax coordinate has empirical deviation `>= 3gamma/4`, hence true
  gap `>= 3gamma/4 - gamma/4 = gamma/2`. Correct.
- **Batch-2 term.** The note asserts the batch-2 failure is
  `<= 2^{-ti-1}` without the display. It is true: with `n1 = ceil(n/2)`,
  `n2 = n - n1` one has `n2/n1 >= 1 - 2/(n+1)` and
  `x1 := 3 n1 gamma^2/160 <= 3 n1/160` (`gamma <= 1`), so
  `x2 >= x1 - 3/160 >= (ti+2) ln 2 + ln N_tot - 3/160 >= (ti+2) ln 2`
  because `N_tot >= 20` (`N_tot(2) = 20`, increasing; block J). The note's
  own corollary §3 says "(A-cond) and the batch-2 analogue", so the intent
  is consistent; no repair is needed.
- **Cost.** `N_sh(L) = L(L^2-3L+8)/6` (checked against the binomial sum for
  `L = 2..30`), `N_sh <= 4L^3`, `sum_J |J| <= 4 N_sh` and `>= N_sh`, and
  `N_tot = Theta(L^3)` with `N_tot <= 256 N_sh`. Hence
  `Theta(n1 N_sh) = Theta(n1 L^3)` word operations and `Theta(L^3)`
  aggregate words. The note states this as `Theta`, and explicitly says it
  is *not* an `O(nL)` Lemma W predicate.
- **Framing.** The note says in the Status, the Theorem A header, §5 and the
  ledger that it does not prove Lemma W, does not close O7 and claims no
  milestone completion; the gap-map paragraph says the same. Nothing in the
  note presents Theorem A as `O(nL)`.

The census-range corollary's constant `(14/15)^4/2560` also checks out:
same-length binary moments differ by `>= 2/h >= 1/10` (parity,
`h <= 20`); a moment difference `d` at `J` forces a clean profile
difference `>= d/2^{|J|}`; the noisy gap is
`>= lam^{|J|} ||v||_2/2^{|J|} >= lam^4 d/256 >= lam^4/2560`. My block D
checks the sharper implication `noisy gap >= lam^4 d/256` on every binary
same-length pair with `h <= 8`, `L = 2..4` and a nonzero moment gap.

## 3. Item 2: Theorem B (PASS with repairs)

- **Theorem L4D.** The same-length case is immediate from the singleton
  fibre; the cross-length case is exactly Theorem R(1) of
  [psound-noncentral-506.md](psound-noncentral-506.md) §3 (audited PASS;
  the longer identical-read-law word is never in class). Independent finite
  extension: over all DNA words `h <= 8` (the note checks `h <= 6`) and
  `L = 2,3,4`, grouping by the `D_L` multiset, every fibre that is exactly a
  rotation set of a primitive word has a normalised `D_L` law seen for no
  other such fibre (11,410 class words at `L = 4` alone; block E). No
  collision.
- **Gap and contraction.** `lcm(h,m) <= hm <= BU` and every nonzero
  profile difference is `integer/lcm(h,m)` (exact denominator argument),
  so `||v||_2 >= 1/lcm`. With `K = (14/15) I + (1/60) J`, `K` has
  eigenvalues `1` and `14/15` (multiplicity 3), so `K^{tensor L}` has
  minimum eigenvalue `(14/15)^L`; this is checked exactly from the tensor
  eigenbasis for `L = 1..3` (rank `4^L`, every tensor eigenvector verified,
  minimum eigenvalue product `(14/15)^L`; block B), and the contraction
  inequality `||K^{tensor L} v||_inf^2 >= lam^{2L} ||v||_2^2/4^L` on exact
  instances. Hence `gamma >= (14/15)^L/(2^L BU) >= lam^4/(16 BU) = gamma_0`.
- **Constant chain.** Every inequality of §4 (B0), `n >= 6`, (B1), (B3),
  (B2), `gamma_0 <= 1/4` recomputes exactly with `C_0 = 10^30`, `G = 10^9`,
  `lam = 14/15`, worst case `L = 4`, `c_B = 1/60000`. The margins are large
  (`B1` has ratio about `1.7 x 10^22`). I also checked the chain with
  `c_B = (4/5)^4 c_B^true`: it still passes, so even the worst-case
  `(B-1)^4/B^4` weakening at `B = 5` could not break it.
- **The `N*` import.** `N*(B,L,delta) >= (ln 2)/(684 v_5) B^4 t/L`,
  `v_5 = 45472/855`, is on `origin/optimal-noisy` exactly as cited
  ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7), with `c_B > 1/60000` checked from `ln 2 > 2/3` (block C). The
  independent [nstar-audit-506.md](nstar-audit-506.md) §1b recorded a
  `B` versus `B-1` repair for the KL-bracket route with a `1000L` side
  condition; the note's own `§7` derivation instead uses `g = B-1 >= B/2`
  and `t-2 >= t/3`, which is exactly how
  [lemmaw4-audit-506.md](lemmaw4-audit-506.md) §3 re-derived the `B^4` form
  (`684 = 3*57*4`) with no length side condition. So the import is
  confirmed at `B > L`, and the packet's use is the same as lemmaw4's.
- **Exclusions.** The statement says `B > L` and `g in C_506(L)` explicitly,
  and §6 gives the reasons (`B = L`: the `N*` import needs `B > L`, and the
  `N*(L,L,delta) = Theta(L(t+ln L))` scale is `L` below `B^4 t/L`;
  out-of-class: Theorem E's profile-equal candidate is accepted).
  The `B = L` and out-of-class exclusions are therefore real, not
  cosmetic.

## 4. Item 3: Theorem E and the open scope (PASS)

The `L = 2` instance was re-verified with independent code (block H):
`S = A^3 C^4` (length 7) and `g = A^4 C^3 A^2 C^5` (length 14) are
primitive; `D_2(g) = 2 D_2(S)`; the exact noisy profiles `K^{tensor 2} p_S`
and `K^{tensor 2} p_g` agree, so the read laws are identical; `S`'s
own-length `2`-spectrum fibre over all `4^7` DNA words is exactly its
rotation class; and `S^2` is a non-rotation member of `g`'s fibre, so
`g notin C_506(2)`. This matches Theorem E of
[psound-noncentral-506.md](psound-noncentral-506.md) §3.2
(`t = 3`, `L = 2`) and shows that any profile-based check, Theorem B's
included, accepts such a `g` under `S` with its completeness probability.

The scope statements are all present and correct: Lemma W in general is
OPEN; O7 remains OPEN; E27 keeps its label; no other leaf is upgraded; the
general-`L` cross-length factor-`L` loss is stated honestly (no uniform `C`
claimed, the two-run `4/lcm` attainment and the `lcm = Theta(B^2)` question
are attributed to lemmaw4 §4.4). The note does not claim general lower
bounds or milestone completion.

## 5. Item 4: the packet verifier (PASS, notes)

`python3 docs/research/verify_506_lemmaw_adaptive.py` prints
`OK (968981 exact checks)` (12.7 s here), reproducing the note's count
exactly. `python3 docs/research/verify_506_m2_gap_map.py` prints OK.
`python3 scripts/check-research-docs.py` passes. All arithmetic in the
verifier is integer/`Fraction`; there is no floating point in any decision.
The substantive blocks are not vacuous: [D] and [E] enumerate real pools,
[F] checks the chain, [H] checks a concrete theorem instance.

Notes (no repair needed):

- **N-A1.** Block [G] checks the ratio inequalities `ti/(ti+10) >= 3/13`,
  `ti/(ti+6) >= 1/3` and `ti/(ti+1) >= 3/4` only at the endpoint `ti = 3`
  (`3/13 * 13 >= 3`, `1/3 * 6 >= 2`, `3/4 * 4 >= 3`) without checking that
  the difference has positive slope in `ti`; only the completeness form is
  checked with its slope. The inequalities are true for all `ti >= 3`, and
  the audit verifier checks each as an exact linear form (slope and value
  at 3; block G), so this is a verifier weakness, not an error.
- **N-A2.** Block [A] checks `sum_J (L-maxJ) >= L^4/100` only for
  `L = 5..12`; the note labels it as a finite instance of the `Theta(L^4)`
  claim, and the audit verifier checks the two-sided bound
  `L^4/100 <= sum <= L^4` for `L = 5..20`.

## 6. Imprecisions recorded (no statement changed)

- **N-A3.** In the Theorem A discussion (§0), the bound is cited as
  `N*(B,L,2^{-ti}) >= c_B B^4 ti/L`. The audited import is at the promise
  `delta` with `t = log2(1/delta)`; since `ti = ceil(t)`, one has
  `t >= (2/3) ti` for `ti >= 3`, so the same conclusion holds with `C`
  enlarged by `3/2`. Reading `N*` as the sharp scale `N*(B,L,2^{-ti})` of
  Theorem A's failure probability makes the sentence literal.
- **N-A4.** The constant "profiles lose only a factor <= 128" (Theorem A
  discussion) is loose: the signed-sum step gives at most `2^{|J|} <= 16`
  (the noisy moment is a signed sum over `2^{|J|}` binary patterns), and
  the crude inf-norm step gives `256`. The conclusion "still `c/B`" is
  correct and is what matters.
- **N-A5.** Import (I2) cites Theorem R as audited PASS without repeating
  the `(LA-L)` unique-mer qualifier that
  [lemmaw4-audit-506.md](lemmaw4-audit-506.md) repair R2 required to be
  carried; the scope is the audited one either way.

## 7. Summary

The packet is mathematically sound at its stated scope. Theorem A's
probabilities and separation condition are exact, its cost is honestly
`Theta(n1 L^3)`, and it is not presented as an `O(nL)` result or as Lemma
W. Theorem B's `L <= 4` separation is correct modulo audited imports, with
`B = L` and unrestricted candidates genuinely excluded. The one repair is
an internal exponent in the (B2) proof step, and it does not change any
theorem. Lemma W and O7 remain OPEN; E27 keeps its label.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-A1; no theorem affected)**
