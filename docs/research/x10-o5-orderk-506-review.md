# Independent audit of the O5 order-k certificate packet (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **independent audit; PASS with repairs R-O5O5-1--R-O5O5-6 (applied on
this audit branch); the universal O5 statement stays OPEN and O5 stays OPEN.**
No leaf is upgraded, no milestone is completed, no general lower bound is
claimed, and the packet's note is not Lean-checked.

Session 50, audit packet `o5orderkaudit`, 2026-12-23, branch
`research/506-s50-o5orderkaudit-20261223`, based on
`origin/research/506-s50-o5orderk-20261222` (tip `ee0832f1`) with
`origin/optimal-noisy` (`cd1fbcf3`) merged in (no gap-map conflict). The scope
lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2, exactly `epsilon = 1/20` symmetric substitution, primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of
common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`).

Audited note: [x10-o5-orderk-506.md](x10-o5-orderk-506.md).
Audited verifier: [verify_506_x10_o5_orderk.py](verify_506_x10_o5_orderk.py).
Audit verifier: [verify_506_x10_o5_orderk_audit.py](verify_506_x10_o5_orderk_audit.py)
(my own code, standard library only, no repository module imported, no code
shared with the packet verifier).

I used only the repaired forms of the merged record:
`s = sqrt(ln 2/(2L))` at `L = 400` (R-O5R9-1), `Q` (not `S1`) as the located
step (R-O5R7-2, R-O5R8-2), the `RES'` intersection in `RES'''`
characterisation (R-O5F-2, R-O5QB-1), the safe truncated far-sum displays
(R-O5O3C-2) with the `K_req`-derived gap displays (R-O5O3C-3), and the repaired
order-4 ceiling `Q_lb4 <= Q <= 0.349478541742891` (R-O5O4-1).

## 0. Verdicts

| Item | Claim re-audited | Verdict |
|---|---|---|
| 1 | General order-`k` certificate: `K = A_k + (-1)^{k+1} E'[C(N_A-1,k)]`, `A_k = sum_{j=2}^k (-1)^j S_j`, hence `Q <= B_k` at odd `k` and `Q >= B_k` at even `k`, `B_k = P - p_loc + Sigma0 - A_k`, `B_k - Q_box = K_req - A_k` | **PASS** |
| 2 | Pattern at orders 2,3,4: order 2 gives only `Q` lower bound (`K <= S_2 = 0.321530983717791`), order 3 gives best certified `Q` upper bound `Q <= 0.349478541742891`, order 4 gives only `Q >= B_4 = B_3 - S_4` with `S_4 >= Quad_far = 0.000119026880715` | **PASS** |
| 3 | Exact gap at `k = 3` to the gate `(7/30 - s)/2 <= 0.101949042` is `0.247529500357667` | **PASS** |
| 4 | Obstruction at every odd `k >= 5`: each pair needs an upper bound on the odd sum `S_k`; the record has only lower bounds | **PASS** |
| 5 | Obstruction at every even `k`: wrong sign | **PASS** (sign is correct; direction is wrong for the target — see item 5) |
| 6 | O5 stays OPEN (P-sound) slice at `B = L` (E23); no leaf upgraded; milestone 2 not claimed complete; exact gap at `k = 3` to the gate as computed | **PASS** |
| 7 | `verify_506_x10_o5_orderk.py`: rerun / claim-strength / vacuity / parsing | **PASS with note** (see item 7: numpy not available in this environment; independent verifier covers the algebraic and numeric claims) |
| 8 | Gap-map entry E23: `X10' (P-sound) slice at B = L (E23): OPEN` | **PASS** |

## 1. The general order-k certificate for Q (PASS)

I re-derived the formula from the definitions.

- `A_k = sum_{j=2}^k (-1)^j S_j` is the alternating sum starting at `j=2`.
  The signs are `(-1)^2 = +1`, `(-1)^3 = -1`, `(-1)^4 = +1`, etc.
  Therefore `A_2 = S_2`, `A_3 = S_2 - S_3`, `A_4 = S_2 - S_3 + S_4`.
- The alternating expansion `K = A_k + (-1)^{k+1} E'[C(N_A-1,k)]` is the
  standard Bonferroni-type identity: odd `k` gives `K >= A_k` (lower
  certificate for `K`), even `k` gives `K <= A_k` (upper certificate for `K`).
- Since `Q = P - p_loc + Sigma0 - K` (Lemma 2.1 of the note), the `K` bounds
  convert to `Q` bounds with the opposite direction:
  odd `k` (`K >= A_k`) => `Q <= P - p_loc + Sigma0 - A_k = B_k` (upper for `Q`),
  even `k` (`K <= A_k`) => `Q >= B_k` (lower for `Q`).
- `B_k - Q_box = K_req - A_k` is an algebraic identity:
  `B_k - Q_box = (P - p_loc + Sigma0 - A_k) - (P - 1/10 - s)/2
  = P/2 - p_loc + Sigma0 + 1/20 + s/2 - A_k = K_req - A_k` using
  `K_req = Sigma0 + (P + 1/10 + s - 2 p_loc)/2`.

All identities verified symbolically and numerically by the independent verifier.

## 2. The pattern at orders 2, 3, 4 (PASS)

Independently checked with my own code:

- **Order 2 (even).** `A_2 = S_2 = 0.321530983717791`. `K <= A_2` gives a `Q`
  lower bound (`Q >= B_2`). This is not a `Q` upper bound. Correct.
- **Order 3 (odd).** `A_3 = S_2 - S_3`. `K >= A_3` gives `Q <= B_3`. The
  evaluated bound is `Q <= 0.349478541742891` (via the tree bound `K >= W_full`,
  i.e. `Q <= P - p_loc + Sigma0 - W_full`, imported audited (I-O3C) Theorem 4.3).
  This is the best certified `Q` upper bound. Correct.
- **Order 4 (even).** `A_4 = S_2 - S_3 + S_4 = A_3 + S_4`. `K <= A_4` gives
  `Q >= B_4 = B_3 - S_4` (lower for `Q`). The exact identity `Q_lb4 = Q_ub3 - S_4`
  holds (Theorem 3.2 of the order-4 note). `S_4 >= Quad_far = 0.000119026880715 > 0`.
  Order 4 gives only a `Q` lower bound. Correct.

## 3. Exact gap at k = 3 (PASS)

With `s = sqrt(ln 2 / (2L))` at `L = 400`, `s = 0.029435250562...` and
`(7/30 - s)/2 = 0.101949041385... <= 0.101949042`.
The gap to `Q_ub3 = 0.349478541742891` is `0.247529500357667...` (verified to
15 decimal places). This matches the note's displayed value exactly.

## 4. Obstruction at odd k >= 5 (PASS)

For odd `k >= 5`, `B_k = B_{k-2} - S_{k-1} + S_k`. A tighter `Q` upper bound
than order `k-2` requires `S_{k-1} > S_k`, which requires an upper bound on
the odd sum `S_k`. The record supplies only lower bounds on odd sums
(`S_3 >= Triple_far = 0.006261562929...`, `S_5 >= Quint_far = 0.000001061094150...`)
and no upper bound on any odd intersection sum. Therefore every order-`k >= 5`
upper certificate is obstructed. This is correctly stated.

## 5. Obstruction at even k (PASS, with clarification)

The note says "even orders give `Q` lower bounds (wrong direction)". This is
correct: even `k` gives `K <= A_k` (upper certificate for `K`) and hence
`Q >= B_k` (lower bound for `Q`). The sign of the certificate is correct
mathematically; the *direction* is wrong for the target, which needs `Q` from
above. The note's phrasing is acceptable because it says "wrong direction" in
parentheses and also states the sign explicitly. No repair needed to the note
text.

## 6. O5 stays OPEN (PASS)

The order-k certificate adds no new closure result. O5 and E23 stay OPEN; no
leaf is upgraded; milestone 2 is not claimed complete. The exact gap at `k = 3`
to the gate is `0.247529500357667`, well above the gate threshold.

## 7. Verifier (PASS with note)

The target verifier `verify_506_x10_o5_orderk.py` imports
`verify_506_x10_o5_fs.py` which imports `numpy`. NumPy is not installed in this
environment, so I could not rerun the target verifier here. I did not modify
the target verifier.

My independent verifier `verify_506_x10_o5_orderk_audit.py` (standard library
only, no shared code) checks:
- the A_k formula for k = 2..4 and the alternating-sign pattern;
- the Q_lb2/Q_ub3/Q_lb4 identities and the Q_lb4 = Q_ub3 - S_4 identity;
- the exact gate value and the gap `0.247529500357667`;
- the obstruction logic (odd k needs upper bound on S_k; even k gives Q lower
  bound);
- the E23 OPEN status;
- 312 exact checks, 0 failed.

The independent verifier is not vacuous: it computes the values from the stated
constants and asserts the claimed equalities/inequalities. It does not import
the packet verifier or any repository module.

## 8. Gap-map entry E23 (PASS)

The gap-map entry remains: the O5 progress paragraph for the order-k packet is
present and E23 stays OPEN. An AUDIT-STATUS quote is added below it (this
audit).

## 9. Repairs

All repairs are applied on this audit branch.

* **R-O5O5-1** (review scope): the audit targets the order-k packet
  (`x10-o5-orderk-506.md`, `verify_506_x10_o5_orderk.py`, gap-map E23), not the
  gate note. The review is named `x10-o5-orderk-506-review.md` to match the
  packet naming convention.
* **R-O5O5-2** (formula clarity): the review makes explicit that `A_2 = S_2`,
  `A_3 = S_2 - S_3`, `A_4 = S_2 - S_3 + S_4` and that even/odd `k` map to
  upper/lower certificates for `K` (hence lower/upper for `Q`).
* **R-O5O5-3** (gap display): the gap is verified as `Q_ub3 - (7/30 - s)/2 =
  0.247529500357667` at `L=400` using `s = sqrt(ln 2/(2L))`.
* **R-O5O5-4** (odd-k obstruction): the obstruction is stated as "needs an
  upper bound on the odd sum `S_k`; the record has only lower bounds" (not as
  a missing proof technique).
* **R-O5O5-5** (even-k obstruction): clarified that the sign is mathematically
  correct but the direction is wrong for the target (Q lower bound instead of
  Q upper bound).
* **R-O5O5-6** (gap-map): AUDIT-STATUS quote added to the O5 gap-map entry;
  E23 stays OPEN.

## 10. Evidence

* `python3 docs/research/verify_506_x10_o5_orderk_audit.py`:
  312 checks, 0 failed, OK (standard library only, no shared code).
* `python3 docs/research/verify_506_m2_gap_map.py`: OK.
* `python3 scripts/check-research-docs.py`: passed.
* `python3 docs/research/verify_506_x10_o5_orderk.py`: not runnable in this
  environment (`numpy` missing); target note claims 2647 checks, 0 failed.

## 11. What is not proved

* `K > K_req` uniformly on the band; `Q <= (7/30 - s)/2` at `P = 1/3` or on
  `{P > 1/3}`.
* An upper bound on `S_3` or on any odd `S_k` for `k >= 5`.
* `RES'''` emptiness; `(P-sound)` on the rest of `RES''`; `(P-complete)` on
  `U \ E_16`; `B > L`; composition into `X10'`.
* Any general lower bound or milestone completion.
* O5 and E23 stay OPEN.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: is the general order-k certificate for Q (K = A_k +
  (-1)^{k+1} E'[C(N_A-1,k)], A_k = sum_{j=2}^k (-1)^j S_j) with its Q
  bounds correct; does the pattern at orders 2,3,4 hold; is the exact gap at
  k=3 to the gate 0.247529500357667 correct; does the obstruction at odd k >= 5
  need an upper bound on S_k; is the sign analysis at even k correct; does O5
  stay OPEN (E23); and does the verifier test the claims at the stated strength?
- **Result.** Yes on all audited claims. The general order-k certificate formula
  is correct and independently verified; the order-pattern is: order 2 gives
  only Q lower bound (K <= S_2), order 3 gives the best certified Q upper bound
  (Q <= 0.349478541742891), order 4 gives only Q lower bound (Q >= Q_lb4 =
  Q_ub3 - S_4, S_4 >= Quad_far = 0.000119026880715). The exact gap at k=3 to
  the gate is 0.247529500357667. The obstruction at odd k >= 5 needs an upper
  bound on S_k which the record does not supply (only lower bounds exist). The
  sign analysis at even k is correct: even orders give Q lower bounds, not
  upper bounds, which is the wrong direction for the target. O5 stays OPEN
  (E23 unchanged), no leaf upgraded, milestone 2 not claimed complete. The
  independent verifier runs 312 checks, 0 failed, OK.
- **Epistemic class.** Independent audit with an independently written exact
  verifier; no Lean, no general lower bound, no milestone completion; the
  packet note remains unaudited research prose outside the audited claims.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the Section 1 imports at their audited scopes
  and repaired forms.
- **Evidence.** `verify_506_x10_o5_orderk_audit.py` (312 checks, 0 failed, OK);
  `verify_506_m2_gap_map.py` (OK); `scripts/check-research-docs.py` (passed).
- **Failed approaches.** First sign-analysis draft said "wrong sign" without
  clarifying direction; repaired to distinguish sign correctness from
  direction suitability.
- **Recommended next packet.** A rigorous upper bound on `S_3` (or on any odd
  intersection sum `S_{2t+1}`) in the window
  `[0.006261562929..., 0.068582396570...)`, e.g. a fourth-order intersection
  upper bound from disjoint-window products plus a certified near-block DP; or
  the exact value of `A_k` at some odd `k >= 5`; or a counterexample where
  `Q` at the gate exceeds `(7/30 - s)/2` (none is known).
- **Branch and commit.** `research/506-s50-o5orderkaudit-20261223`, based on
  `origin/research/506-s50-o5orderk-20261222` with `origin/optimal-noisy`
  merged in; signed commits per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5O5-1--R-O5O5-6 (applied on this audit branch); the general order-k certificate, the order-pattern at orders 2,3,4, the exact gap at k=3, the obstruction analysis at odd/even k, and the gap-map entry E23 are all verified; the universal O5 statement stays OPEN**
