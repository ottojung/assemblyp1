# Independent audit of the O5 res6 packet: exact good-set minimum, located bounds and their ceiling, and the eleven-word `RES'''` search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res6-506.md](x10-o5-res6-506.md) at `5c4990b1` (packet commit
`7a2240f6`). Verdicts are per item below; one repair R-O5R6-1 is applied to
the packet note on this audit branch. The universal O5 statement stays
OPEN; O5 stays OPEN; no milestone is completed.**

Session 50, 2026-12-18, branch `research/506-s50-o5res6audit-20261218`, based
on `origin/research/506-s50-o5res6-20261218` with `origin/optimal-noisy`
merged first (it was already an ancestor of the packet tip). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered.

My verifier is [verify_506_x10_o5_res6_audit.py](verify_506_x10_o5_res6_audit.py):
my own Aho-Corasick construction, my own step application, my own
prefix/suffix factorisation, my own CRT, my own prime set (105 primes in
`[6548299, 6549979]`, disjoint from the packet's `[6498343, 6499991]`, from
the res5 set `[7298209, 7299961]`, from the res4 set in
`[6998357, 6999997]` and from every earlier O5 set below `6 x 10^6`), my own
31-window hit DP and my own `F_J` automaton. The delivered run reproduces
all four rows of the packet's table (`W_02`, `W_18`, `W_20`, `W_P`) to every
printed digit; 6411 checks, 0 failed, `OK`.

## 1. Item verdicts

### Item 1 - the exact good-set minimum `Psi = Psi_0 + 2 T_exact`, `T_run <= T_exact`: PASS

Both proofs are checked line by line.

* `M_r = Psi_0 + 2 G'_r` is algebra, not probability: `G'_r + B_r = P - P_0`
  because `good(r)` and `bad(r)` partition `{d != 0}`, so
  `M_r = P - 2B_r - 1/10 = 2P_0 - P - 1/10 + 2G'_r`. Taking the minimum over
  the `L-31` counters `|r| >= 16` gives `Psi = Psi_0 + 2 min_r G'_r =
  Psi_0 + 2 T_exact`.
* Lemma 3.1 in the repaired form R-O5R5-1: with `q = p+r` in a run `[s, e]`,
  `j = q - s`, `len = e-s+1`, for `d in {1..j}` the position `q-d` is in the
  run so `Z[r-d] = Z[r]`; for `d in {1..len-1-j}` the position `q+d` is in the
  run so `Z[r+d] = Z[r]`, i.e. `Z[r-(-d)] = Z[r]`. The two shift sets are
  disjoint (`len-1 <= L-1`) and both lie in `Good(r) = {d != 0 : Z[r-d] =
  Z[r]}`, so `G'_r >= A_j + B_{len-1-j}` pointwise and `T_exact >= T_run`.
* `Psi >= Psi_0 + 2 T_run` then follows from `Psi = Psi_0 + 2 T_exact`
  (res5 Theorem 3.3 is not used as a black box here: the chain is derived
  from the two displays above).

My verifier checks, on three exhaustive toy truths and on all four family
words, `M_r = Psi_0 + 2G'_r` at every counter, the containment in both
directions (left run via `Z[r-d]`, right run via `Z[r+d]`), `G'_r >= A_j +
B_{len-1-j}`, `T_run <= T_exact` and `Psi = Psi_0 + 2T_exact`. No error found.

### Item 2 - the located bounds and the two `P`-threshold consequences: PASS

Each of the five bounds is re-derived:

* `P_0 >= p_loc - Sigma0`: `p_loc = P_0 + P[O_0, N >= 2]` and
  `P[O_0, N >= 2] <= sum_{sigma != 0} P[O_0, hit at sigma] = Sigma0` (the
  union bound over the other hit; this is (I-NEXT-P0) re-derived).
* `P_0 >= P - S1`: `P - P_0 = sum_{sigma != 0} P[N = 1, origin sigma] <=
  sum_{sigma != 0} P[hit at sigma, no hit at 0] = S_sum - Sigma0 = S1`.
* `P <= p_loc + S1`: the previous line plus `P_0 <= p_loc`.
* `2P_0 - P >= p_loc - S_sum`: Theorem 2.1 (`2P_0 - P - 1/10 >= Phi`).
* `0 <= P_0 <= min(P, p_loc)`: `P_0` is a summand of `P` and `located at 0`
  implies `hit at 0`.

Corollary 2.2: `S1 <= 1 - p_loc` gives `Psi_0 >= P - c` for
`c = 2 - 2 p_loc + 1/10`; `c in (0.5595, 0.5596)` is checked with exact
rationals, so `{P > c} subset RED_pos`. For `{P >= 61/100}`:
`Psi >= Psi_0 >= 61/100 - c`, and the `u = 3` union condition at
`L = 400` is `10*400*(61/100-c)^2 > ln 400 + 6 ln 2`, checked with rigorous
rational log brackets (`10.178... > 10.150...`), while
`L -> 10L(61/100-c)^2 - ln L` is increasing (`10(61/100-c)^2 > 1/400`), so
it holds for every `L >= 400`. Both consequences are checked at every toy
in my verifier (the first as `P > c => Psi_0 > 0`); no error found.

*Repair note (2026-12-18, independent audit R-O5R8-2, in
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md)).* The step
`S1 <= 1 - p_loc` written above is **false** on the scope: at `L = 400`,
`S1 = 0.236488... > 0.229778... = 1 - p_loc` on `X6080`, `S1 = 0.272004...`
on `XGEN` and `S1 = 0.262349...` on `V_02_151` (exact, res8 Section 4 and its
independent audit). The conclusion is nevertheless correct, because the
inequality the chain needs is `Q = P - P_0 <= 1 - p_loc`, which is true
(disjointness of the `N = 1` origin events) and gives the same
`Psi_0 >= P - c`. Read the displayed step with `Q` in place of `S1`; the
conclusion `{P > c} subset RED_pos` is unchanged.

### Item 3 - the ceiling tuple: PASS

The tuple `(P, P_0, S_sum, Sigma0) = (2/5, 1/4, 7/10, 11/20)` with
`S1 = 3/20` is reproduced exactly: all five located bounds hold
(`P_0 >= p_loc - Sigma0` strictly, `P_0 = P - S1` with equality,
`P <= p_loc + S1`, `2P_0 - P = 1/10 >= p_loc - S_sum`, and
`0 <= P_0 <= min(P, p_loc) = 2/5`), and `P = 2/5 > 1/3` while
`Psi_0 = 2(1/4) - 2/5 - 1/10 = 0`. The note correctly says the tuple is not
claimed to be realized by a word. The conclusion - no chain of these
inequalities can prove `Psi_0 > 0` on `{P > 1/3}` - is exactly right.

### Item 4 - the exact eleven-word search: PASS

The family is checked as defined: `W_a = A^a C G^150 T^(249-a)` for
`a = 2, 4, ..., 16`, `W_18 = A^77 C G^92 T^230`,
`W_20 = A^47 C G^122 T^230`, `W_P = A^95 C G^135 T^169`, all of length 400
(the eleven-word count is 8 + 2 + 1).

Prime set: recomputing from the packet's stated top `6499999` gives exactly
105 primes with minimum `6498343` and maximum `6499991`, product of 2377
bits against the 2363 needed for `60^400`. It is disjoint from the res4
`[6998357, 6999997]`, the res5 `[7298209, 7299961]` and every earlier O5
verifier's set below `6 x 10^6` (the shipped verifier tops are `5999990`,
`5999993`, `6999997`, `7299997`, `7599989` and the packet's own
`6499999`). The exactness bound `n * p^2 < 2^53` holds for every word
(`n = 178` or `152`).

My independent computation (my own code, primality test, CRT and a disjoint
prime set `[6548299, 6549979]`) reproduces every printed cell:

| word | `P` | `P_0` | `Psi_0` | `Psi` (argmin) | `T_run` | `T_exact` | `u*` | `RES''` | `RED_exact` | `RES'''` |
|---|---|---|---|---|---|---|---|---|---|---|
| `W_02` | `0.336786228991910` | `0.242404706262352` | `+0.048023184` | `+0.048235035` (151) | `0.000106` | `0.000106` | 4 | yes | yes | no |
| `W_18` | `0.333571603143291` | `0.242793067744779` | `+0.052014532` | `+0.134361884` (323) | `0.041174` | `0.041174` | 3 | yes | yes | no |
| `W_20` | `0.333526345076500` | `0.242775323066142` | `+0.052024301` | `+0.100562903` (353) | `0.024269` | `0.024269` | 3 | yes | yes | no |
| `W_P` | `0.214198433334861` | `0.141374975047731` | `-0.031448483` | `+0.028283608` (305) | `0.029866` | `0.029866` | none | no (gate) | no | no |

In particular `W_02`, `W_18`, `W_20` are in `RES'' cap RED_exact` (each has
`P > 1/3`, `Phi < 0`, `Psi > 0`, and an explicit admissible `u*`), and `W_P`
is below the gate (`3N <= 60^400`, `Psi_0 < 0`, and `A = 2L Psi^2 = 0.64 <
ln 2` so no `u` satisfies the union condition). The exact `S_sum`/`Phi` by my
own 31-window DP also reproduce the note's values
(`1.044453934 / 1.074994221 / 1.074994221 / 1.546427519` and
`-0.374232264 / -0.404772551 / -0.404772551 / -0.876205849`), with
`f(0) = p_loc` exactly for each word, `Phi < 0 < Psi_0` on the first three,
and `Psi_0 - Phi > 0.4` in every row.

The search is labelled correctly: `Computed exact` in Section 0(c), `computed
exact (finite instances)` in Section 10, and "a finite statement about
eleven words, which neither proves nor refutes `(DICH)`" in Section 5. It is
not presented as a proof.

### Item 5 - goal 1 status: PASS

Section 0(d), Section 6 and the Ledger state: `RES''' = empty` is neither
proved nor refuted; `2P_0 > P + 1/10` on `{P > 1/3}` is proved only on
`{P > 0.559556...}`; no `P_0`-poor member of `RES''` is known; no member of
`RES'''` is known. The note also keeps `(P-sound)` on the rest of `RES''`,
`(P-complete)` on `U \ E_16`, `B > L` and composition into `X10'` open, and
claims no general lower bound or milestone completion.

### Item 6 - scope: PASS

The note keeps O5 **OPEN** in its Status line, Section 0, Section 6, the
Honesty list and the Ledger; no leaf is upgraded and no milestone is
claimed. It uses the earlier notes only in repaired form (the Section 1
table cites R-O5R5-1 for res5 Lemma 3.1, R-R3-1/R-R3-2/R-R3-3 for res3,
R-O5R4-2 for res4, R-W1/R-W2 for wit, R-A1--R-A6 for res2, R-O5V-1 for the
gate, R-O5G-1, R-O5M-2, R-O5N-1--4, R-O5R-1--4). I found no claim removed by
an earlier audit being reintroduced and no merged theorem contradicted.

### Item 7 - the verifier: PASS (with notes)

Rerun in default mode:
`python3 docs/research/verify_506_x10_o5_res6.py` gives **9419 checks,
0 failed, OK**, with the four table rows printed in agreement with the
note. The uncached run was killed several times by host memory pressure
before completing (the cgroup shows shared OOM kills; my process peaked at a
few hundred MB), so the delivered rerun used the verifier's documented
development cache `O5_RES6_CACHE`: cached residues are reused only after two
primes per word are recomputed and compared, and the cache changes no
decision. My independent computation (item 4) reproduces the same values
with a disjoint prime set, which is the stronger check.

Mutations tried on copies (each run otherwise unchanged, using the cache):

| # | mutation | caught | by |
|---|---|---|---|
| M1 | note text: `W_18` `P` `0.333571603143291` -> `0.333571603143292` | yes | `[E] note displays the exact P of W_18` |
| M2 | `[B]` run-pin expectation with the `A` and `G` run lengths exchanged | yes | `[B] exact cyclic runs` on all four default words |
| M3 | `[C]` `bad(r)` computed with `S[p+r-d] == S[p+r]` (good/bad swapped) | yes | 1486 failures, first `[C] ... M_r = Psi_0 + 2 G'_r` |

Notes and coverage caveats:

* `[0]` checks the constant `p_loc > 77/100` but does not recompute `p_loc`;
  a wrong `p_loc` is caught later by `[D]` (`f(0) = p_loc` exactly), not by
  `[0]`.
* The `[C]` consistency check `sum(res) % p == N % p` is automatic once the
  CRT has used that prime's residues for every origin; it is not an
  independent check of the residues.
* `[E]` is a text pin: it checks that the note displays the values the
  verifier computed, so it is only as strong as `[C]` (which my disjoint-prime
  computation corroborates).

## 2. Repairs applied to [x10-o5-res6-506.md](x10-o5-res6-506.md)

* **R-O5R6-1** (Section 7, last bullet, exactness of the float64 carrier).
  The bullet claimed "`n` up to `208` AC states, so primes below
  `6.5 x 10^6` are required; `6.9 x 10^6` fails the bound at six words (the
  verifier checks the bound for every word)". The AC state count of the
  family is `178` (`W_02..W_16`) or `152` (`W_18`, `W_20`, `W_P`) - my
  construction and the packet's own `setup_word` agree - so
  `178 * (6.9 x 10^6)^2 = 8.47... x 10^15 < 2^53`: `6.9 x 10^6` fails the
  bound on none of the eleven words, and the true threshold is
  `sqrt(2^53/178) = 7.11... x 10^6`. The bullet is narrowed to the checked
  statement (`n * p^2 < 2^53` holds at the primes used); the conclusion
  (the packet's prime choice is safe) is unchanged.

No other change is made to the packet note.

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open,
no `P_0`-poor member of `RES''` is known, and `(P-sound)` on the rest of
`RES''`, `(P-complete)` on `U \ E_16`, `B > L` and composition into `X10'`
remain open. The eleven-word search is a finite statement and not a general
bound.

## Ledger

- **Question.** Independent audit of the O5 res6 packet at `5c4990b1`
  (packet commit `7a2240f6`): the exact good-set minimum and `T_run <=
  T_exact`, the located bounds and the two `P`-threshold consequences, the
  ceiling tuple, the exact eleven-word `RES'''` search, goal-1 status,
  scope, and the verifier.
- **Result.** Items 1-6 PASS, item 7 PASS with notes; one repair R-O5R6-1
  (applied on this audit branch). All four table rows reproduce exactly with
  my own code and a disjoint prime set; the located bounds, the thresholds
  and the ceiling tuple are re-derived and checked exactly. O5 stays OPEN.
- **Epistemic class.** Audit note with independent exact verification: my
  own code, my own prime set, exact rational decisions, one narrowed
  display claim.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; the packet's Section 1 imports at their audited
  scopes.
- **Evidence.** [verify_506_x10_o5_res6_audit.py](verify_506_x10_o5_res6_audit.py)
  (6411 checks, 0 failed, `OK`, 105 primes in `[6548299, 6549979]`, 2378
  bits); the packet verifier's default rerun (9419 checks, 0 failed, `OK`);
  the mutation table above.
- **Failed approaches.** Completing the uncached packet-verifier run: killed
  repeatedly by host memory pressure; the revalidated development cache and
  my independent computation were used instead.
- **Recommended next packet.** A `P_0`-from-the-joint-law bound on
  `{1/3 < P <= 0.559556...}` strong enough to exhibit a `P_0`-poor member of
  `RES''`, or a proof of `2P_0 > P + 1/10` (with `2L(2P_0-P-1/10)^2 > ln 2`)
  on `RES'`.
- **Branch and commit.** `research/506-s50-o5res6audit-20261218`, based on
  `origin/research/506-s50-o5res6-20261218` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R6-1 (applied on this audit branch); every packet item passes after the repair, the eleven-word search is independently reproduced on `W_02`, `W_18`, `W_20` and `W_P` with a disjoint prime set, and the universal O5 statement stays OPEN**
