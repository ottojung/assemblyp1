# Independent audit: tournament-bl-logsep-506.md (fast contests at `B = L` for log-separated truths, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `tournament-bl-logsep-506.md` (sha256 `4483b153...dc26`) and `verify_506_tournament_bl_logsep.py` (sha256 `e028730a...c10c`), before repairs; base `optimal-noisy` at `c64a3b38`.
**Context read:** [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (`SEPTOUR_L`, Lemmas V1, V2, C, Theorem SEP-TOUR, repairs R-TS-1..7), [tournament-bl-sep-506-review.md](tournament-bl-sep-506-review.md), [tournament-composition-506.md](tournament-composition-506.md) (Theorem TC, Lemma 1, `TOUR_B`), [composition3-promise-506.md](composition3-promise-506.md) §7 (FFT cost of `X10'`).
**Model:** `h = L`; each read is `rot_phi(S)`, `phi` uniform; each base substituted independently with probability `1/20` (`1/60` to each other base).
**Auditor:** a fresh, independent session from a clean read-only clone; the checker [verify_506_tournament_bl_logsep_audit.py](verify_506_tournament_bl_logsep_audit.py) shares no code with the note's verifier. Committed by the coordinating session, which applied the repairs in place afterwards.

## Method

Worked from the model, not the note's wording. Lemma V3: re-derived the per-position law of the mismatch difference and its moment-generating function in `Q(sqrt 57)`; checked both error-event inclusions and tie directions, that the multiset of distances is the same under both hypotheses, and the Markov step and independence given the frame. Lemma S: every inequality and strict step, the triangle step, the symmetric use for `g`, and that `tau_*(L)` dominates the real bound (analytically and on a grid). Theorem SEP\*-TOUR: checked that the repaired proof of Theorem SEP-TOUR uses only the three listed properties of the SEP class plus the per-pair test cost; tried to break it with candidates that are rotations of each other or of `S`, the fixed orientation, and small `L`. Re-ran the verifier, read its code against §6, reproduced both mutation claims.

The independent checker (standard library, `python3 -I`, about 11 s) covers: exact vote errors with integer weights against `beta` for 9474 ordered pairs (`L = 2..6`); the Chernoff step by a closed multinomial sum (`e <= 80`); Lemma S exhaustively over all 268914 unordered rotation-class pairs at `L = 2..6`, on adversarial near-periodic families at `L = 8..64` (periodic backgrounds with defects, near-squares, Fibonacci and Thue–Morse words, partners with a defect moved or healed), and by hill-climbing at `L = 12..32`; the formulas (`tau_*`, `d_0`, `tau_0 >= tau_*`, `d_0 <= d_1`, sample values); the smallest `L` with a `tau_*`-separated word; Lemma C against the exact binomial tail (`m <= 500`); the tournament output rule exhaustively for `k <= 4`; the §5 coset walk against brute force; a seeded Monte Carlo at `L = 96, 128`. Five planted faults each make the checker fail (`tau_* -> 3`: 8964; `beta/3`: 1033; band and `beta` divided by 10: 7; coset-walk update removed: 44; truth allowed to lose: 3693).

## Item verdicts

### 1. Lemma V3: PASS

* Under `g` with frame `phi`, a vote error means some `theta` has `Delta_theta = mm(Y, rot_theta g') - mm(Y, rot_phi g) < 0`, inside `{Delta_theta <= 0}`. Agreeing positions contribute 0; at differing positions `X_j` is `+1`, `-1`, `0` with probabilities `19/20`, `1/60`, `1/30`, independent given `phi`.
* At `e^lambda = sqrt 57`, `E e^{-lambda X} = (sqrt57 + 1)/30 = f` (checked exactly). Markov gives `Pr[Delta_theta <= 0] <= f^e`, ties included.
* Under `g'` the error event is the non-strict one, covered by the same bound.
* The distance multisets under `g` and under `g'` are both the profile, so the union bound gives `beta`. For non-primitive `g` the union over-counts, which is still valid.
* `beta <= L f^d`, and `d >= d_0` gives `L f^d <= 1/8` (only the needed direction of the "iff" holds with `1.255`). `d_0 <= d_1` everywhere checked, so V3 contains V1; it also contains V2 term by term.
* Exact check: vote errors never exceed `beta` (with the lower bracket of `f`); largest error/`beta` ratio is `0.405`; dividing `beta` by 3 makes 1033 checks fail.

### 2. SEP\* and Lemma C: PASS with repairs R-LS-2, R-LS-3

* The accuracy `0.005` and threshold `0.405` give: SEP\* implies `beta <= 0.41`, not SEP\* implies `beta > 0.40`. Lemma C's proof uses only "each vote correct with probability at least `0.59`".
* **R-LS-2.** "below 0.41" should be "at most 0.41", citing Lemma C through that hypothesis.
* **R-LS-3.** State that `beta^` comes from a fixed deterministic procedure in a fixed orientation (e.g. from the sorted profile), so SEP\* depends on the two candidates alone; add a one-line error budget (fixed point with `p >= 2 log2 L + 10` bits, table `f^0..f^L`, sum error at most `L^2 2^-p <= 0.001`).

### 3. Lemma S: PASS with repair R-LS-1

* (1) `0.40 < beta <= L f^d` gives `1.255 d < ln(2.5 L)`, strict.
* (2) `d >= 1` gives `f^d <= f < 0.285`, so the other terms sum to more than `0.115`; one of the `L - 1` terms exceeds `0.115/(L-1)`; the triangle step `D_{g'}(theta - theta*) <= e_theta + d` is valid with `theta - theta* != 0`. The symmetric profile handles `g`.
* `tau_*` dominates the real bound analytically (`ln(L/0.40) = ln(2.5L)`, `(L-1)/0.115 < 8.7L`); smallest `ceil` margin on the grid `7.9 x 10^-4`; sample values `tau_*(64) = 10`, `tau_*(10^6) = 25`, `tau_0(64) = 34`, `tau_0(10^6) = 5922` confirmed.
* **R-LS-1.** Lemma S needs "`g'` is not a rotation of `g`" (it uses `d >= 1`). Counterexample otherwise: `w = AACGCTG` is `tau_*(7) = 6`-separated but `beta(w, w) >= 1`. In the tournament it always holds.
* No counterexample found: exhaustive `L = 2..6` (1146 non-SEP\* pairs, largest separation among them at most 3 against `tau_* = 4..6`); families to `L = 64` (683 of 4382 non-SEP\*); hill-climbing best `max(sep)` 4, 4, 5, 5 at `L = 12, 16, 24, 32` against `tau_*` 7, 7, 8, 8, best `d` 2, 2, 3, 3 against bounds 2.71, 2.94, 3.26, 3.49.

### 4. Theorem SEP\*-TOUR: PASS

* The repaired proof of Theorem SEP-TOUR uses exactly: (i) SEP is decided from the two candidates alone; (ii) each SEP contest is a majority of `m_1` votes each correct with probability at least `0.59` under whichever candidate is the truth; (iii) for item 2, every pair containing the truth is SEP; plus the `O(L^2)` per-pair test cost. SEP\* has (i) by R-LS-3, (ii) by V3 and the Corollary, (iii) by Lemma S with R-LS-1.
* Correctness inherits Theorem TC with the added `2.6 x 10^10 N*` term; `C < 3 x 10^14` unchanged.
* Speed: the class representative of `S` is a rotation of `S`, and self-distance and `beta` are rotation-invariant, so every other candidate's pair with it is SEP\*. Good event probability at least `1 - delta`; cost `O(t L^2) = O(nL)` at `n >= C N*`. Correctly scoped as a high-probability claim. Item 2 is non-vacuous from `L = 7` (smallest `L` with a `tau_*`-separated word, exhaustive); under `tau_0` it was vacuous for `L <= 30`.
* Vote phase worst case `O(k^2 nL)`: correct as worded.
* Rotations cause no issue: `G` keeps one representative per rotation class; primitivity is not needed for V3 or Lemma S.
* Tournament rule re-checked exhaustively for `k <= 4` (531 cases).
* **R-LS-8 (optional).** SEP ⊆ SEP\* (`d_0 <= d_1`, `tau_* <= tau_0`), so `SEPTOUR*_L` never runs more exact contests than `SEPTOUR_L`.

### 5. §4 remark and §5: PASS with repairs R-LS-4, R-LS-5, R-LS-6

* The §4 random-word sentence is marked [judgement]; it is in fact provable by McDiarmid plus a union over shifts, but nothing is claimed from it.
* **R-LS-4.** The plain-words summary should add "with probability at least `1 - delta`, once there are enough reads" and say "a vanishing fraction" instead of "never happens in practice".
* **R-LS-5.** §5 [open] should not say "i.e."; Lemma S gives necessary conditions only.
* **R-LS-6.** The cost `O(L(1+D) + qL)` is correct as worded (checked against brute force in 60 cases), and the per-residue variant is correct under its stated condition. But "at best `O(L ln L)` per read" holds only when `q = O(ln L)` (or `q = O(sqrt(L ln L))` with the per-residue route); for near-squares (`s = q = L/2`) both are `Theta(L^2)`. The conclusion (not closed) is unchanged. The FFT reference is accurate.
* No leaf label changed; milestone 2 not claimed.

### 6. Verifier: PASS with repair R-LS-7

* `python3 -I verify_506_tournament_bl_logsep.py` prints `OK: 23054 checks passed (6942 exact vote pairs; 32439 structure pairs, 645 of them non-SEP*)`; counts match §6; both mutation claims reproduce.
* [B], [C], [F] are exact; [D] uses the upper bracket of `f` (tests a superset); [E] is a rounding check of an analytic bound.
* **R-LS-7.** (a) [C] and [D] docstrings: [D] samples 120 classes at `L = 6`, and the [C] sentence about the brackets is garbled. (b) [G] should check `beta <= 0.40` and a binomial band, or §6 should not say "far below 0.41". (c) [D] is not sharp (`tau_* - 1` passes it); say the bound rests on the analytic step and [E]. (d) [A]'s Lemma C margin check is trivial.
* Independent checker: `OK: 87350 audit checks passed (9474 exact vote pairs; 268914+4382 Lemma S pairs, 1146+683 non-SEP*)`. Monte Carlo (3000 reads per hypothesis), truths near-squares with separation in `[tau_*, tau_0)`, candidates including healed, more periodic partners down to `sep(g') = 2`; every candidate passes the cheap test and the observed errors sit inside the 5-sd band of `beta`:

  | `L` | `sep(S)` | `d` | `sep(g')` | `beta` | err under `S` | err under `g'` |
  |---|---|---|---|---|---|---|
  | 96 | 12 | 1 | 14 | 0.2850 | 0.0137 | 0.0510 |
  | 96 | 12 | 2 | 16 | 0.0812 | 0.0020 | 0.0287 |
  | 96 | 12 | 5 | 2 | 0.0020 | 0.0000 | 0.0007 |
  | 128 | 14 | 1 | 16 | 0.2850 | 0.0183 | 0.0510 |
  | 128 | 14 | 3 | 20 | 0.0231 | 0.0000 | 0.0057 |
  | 128 | 14 | 6 | 2 | 0.0006 | 0.0000 | 0.0000 |

## Repairs

* **R-LS-1.** Lemma S: add "`g'` not a rotation of `g`"; cite the `AACGCTG` counterexample.
* **R-LS-2.** Corollary: "at most 0.41"; cite Lemma C through "each vote correct with probability at least 0.59".
* **R-LS-3.** SEP\*: fixed deterministic procedure in a fixed orientation; one-line error budget.
* **R-LS-4.** Summary: high-probability scope; "a vanishing fraction".
* **R-LS-5.** §5 open: "which by Lemma S satisfy", not "i.e.".
* **R-LS-6.** §5 remark: precise condition for `O(L ln L)`; `Theta(L^2)` for near-squares.
* **R-LS-7.** Verifier docstrings, [G] tightened, [D] described as a sanity check.
* **R-LS-8 (optional).** State SEP ⊆ SEP\*, and that item 2 is non-vacuous from `L = 7`.

## Overall verdict

**PASS with repairs R-LS-1..R-LS-7 (R-LS-8 optional).** Lemma V3 is correct with both tie directions, the exact moment-generating function and the shared profile. Lemma S is correct once its implicit "not a rotation" hypothesis is stated; its constants are right and strict. Theorem SEP\*-TOUR follows from the repaired predecessor proof. The speed claim is correctly scoped and genuinely stronger: from `Theta(sqrt(L ln L))` to `Theta(ln L)` separation, with SEP ⊆ SEP\*. No result in the note is wrong; the repairs are wording, scoping and verifier hygiene.

## Ledger

**Question.** At `B = L` and exactly `epsilon = 1/20`: is every pair's vote error bounded by the computable `beta(g, g')`? Does `beta > 0.40` force both words to be `O(ln L)`-near-periodic and `O(ln L)`-close? Does `SEPTOUR*_L` keep Theorem TC's guarantee and run in `O(nL)` with high probability for every `tau_*(L)`-separated truth?

**Result.** Yes to all, after R-LS-1..R-LS-7. The §5 coset walk is `O(L ln L)` per read only for small `q`, `Theta(L^2)` for near-squares.

**Epistemic class.** Audit of a research note; mathematics re-derived; nothing Lean-checked. Finite checks exact (integer or rational weights) for V3, the Chernoff step and Lemma C; exhaustive for Lemma S at `L <= 6`; seeded families, hill-climbing and Monte Carlo beyond; floating point with stated margins for formula checks. Theorem TC, Lemma C, `SEPTOUR_L` (R-TS-1..7) and `X5(3)` imported at their audited scopes.

**Evidence.** Re-derivations in items 1–5; the target verifier (`OK: 23054`, both mutation claims reproduced); the independent checker (`OK: 87350`, five mutations caught).

**Failed approaches** (attacks that did not succeed): a pair with `beta > 0.40` where either word has separation at least `tau_*`; a pair with `beta > 0.40` and `d` at or above the Lemma S bound; a tie direction or orientation V3 misses; a second property of SEP the predecessor's proof secretly uses; trouble from rotations of `S` among the candidates.

**Recommended next packet.** (1) Apply the repairs in place (done). (2) The exact or two-sided contest for pairs with `beta > 0.40`; hardest for near-squares and other large-`q` near-periods, where the coset walk is `Theta(L^2)` per read; start from a periodic background with `O(ln L)` defects and use that the likelihood changes only through reads that overlap defect positions. (3) Check that the separated generator of [separated-alignment-506.md](separated-alignment-506.md) §1 is raw-complete at threshold `tau_*(L)`.
