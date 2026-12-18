# Independent audit of the O5 res5 packet: joint-law inequality, sum-form `G'` bound, exact eight-word `RES'''` search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res5-506.md](x10-o5-res5-506.md) at `453d3f18` (packet commit
`729b26fe`). Verdicts are per item below; one repair R-O5R5-1 is applied to
the packet note on this audit branch. The universal O5 statement stays
OPEN; O5 stays OPEN; no milestone is completed.**

Session 50, 2026-12-18, branch `research/506-s50-o5res5audit-20261218`, based
on `origin/research/506-s50-o5res5-20261217` with `origin/optimal-noisy`
merged first. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2). Exactly `eps = 1/20`; no other noise rate is
considered.

My verifier is [verify_506_x10_o5_res5_audit.py](verify_506_x10_o5_res5_audit.py):
my own Aho-Corasick construction, my own step application, my own
prefix/suffix factorisation, my own CRT, and a prime set disjoint from the
packet's 104 primes in `[7298209, 7299961]` (105 primes in
`[5998481, 5999993]`, product `> 60^400`). The shipped default run reproduces
the exact origin masses of `W_02` (the family's low-`a` endpoint; one word
keeps the run under the 20-minute cap on a loaded host); `--full` covers all
eight words.

## 1. Item verdicts

### Item 1 - Theorem 2.1, the joint-law inequality: PASS

Re-derived line by line from the audited definitions (`P_d = P[located at
d]`, `f(sigma) = P[hit at origin sigma]`, `p_loc = f(0)`, `S_all = sum_d f(d)
= E[N]`, `S_sum = sum_{sigma != 0} f(sigma)`, `Phi = p_loc - S_sum - 1/10`):

* `P[hit at 0] = p_loc` and `O_0 = {origin 0 hit}`, so
  `p_loc = P_0 + P[O_0, N >= 2]` (the `N = 1` part of `O_0` is exactly the
  located-at-0 event);
* `P = P[N = 1] = S_all - E[N 1_{N >= 2}]`;
* subtracting, `2P_0 - P = 2p_loc - 2P[O_0, N>=2] - S_all + E[N 1_{N>=2}]
  = (p_loc - S_sum) + E[(N - 2 1_{O_0}) 1_{N >= 2}]`, and
  `p_loc - S_sum = Phi + 1/10`;
* the bracket is `>= 0` pointwise on `{N >= 2}` because `N >= 2` and
  `1_{O_0} <= 1`; equality iff `N = 2` and `O_0` there (Remark 2.1a).

My verifier checks the identity, the inequality and the pointwise
non-negativity exhaustively on three small truths (`AACAA`, `AACAGC`,
`ACAGGA`, every observed word, exact rationals, uniform start). The note's
consequence `Psi_0 >= Phi` follows. No error found.

### Item 2 - the consequences `RED subseteq RED_pos`, `RED subseteq RED_exact` and the sharpened covering: PASS

* `RED subseteq RED_pos`: `RED` has `Phi > 0`, and `Psi_0 >= Phi` gives
  `Psi_0 > 0`, i.e. `2P_0 > P + 1/10`.
* `RED subseteq RED_exact`: with the union condition at `Phi` and some
  `u >= 3`, `Psi >= Psi_0 >= Phi > 0` and
  `2L(u+2) Psi^2 >= 2L(u+2) Phi^2 >= ln L + (u+3) ln 2`, which is exactly
  `RED_exact` by (I-VOTE) and (I-NEXT-U).
* the covering: res3 Cor. 3.2 in the repaired forms (R-R3-1, R-R3-3) gives
  `RES''' subseteq {P > 1/3, 2P_0 <= P+1/10} u {P > 1/3, 0 < Psi <= sqrt(ln 2/(2L))}`;
  `2P_0 <= P+1/10` is `Psi_0 <= 0`, and `Phi <= Psi_0` turns the first set
  into `{P > 1/3, Phi <= 0}`.
* the `P_0`-poor consequence: `Phi <= 0` is `S_sum >= p_loc - 1/10`, and
  `p_loc - 1/10 > 0.670221` is checked exactly in my verifier `[0]`.

Checked on toys (the implication `Phi > 0 => RED_pos`, and
`2P_0 <= P+1/10 => Phi <= 0` with `S_sum >= p_loc - 1/10`) and on the exact
family values `[D]`. No error found.

### Item 3 - the sum-form `G'_r` bound, the res4 corollary and Theorem 3.3: PASS with repair R-O5R5-1

Good set of `G'_r`: `{d != 0 : Z[r-d] = Z[r]}`. For `q = p+r` in a run
`[s, e]`, `j = q - s`, `len = e - s + 1`:

* for `d in {1..j}` the position `q-d` is in the run, so `Z[r-d] = Z[r]`;
* for `d in {1..len-1-j}` the position `q+d` is in the run, so `Z[r+d] = Z[r]`,
  which is `Z[r-(-d)] = Z[r]` at the residues `-d`;
* the two sets are disjoint, hence
  `{1..j} u {-1..-(len-1-j)} subseteq good(r)` and
  `G'_r >= A_j + B_{len-1-j}`.

Corollary 3.2: if `j >= M` then `A_j >= A_M`, else `len-1-j >= 2M-1-(M-1) = M`
and `B_{len-1-j} >= B_M`; this is the res4 run form (R-O5R4-2) as a
corollary, under exactly the run-length hypothesis. Theorem 3.3:
`M_r = Psi_0 + 2G'_r` (res3 Lemma 2.1) and the pointwise bound give
`Psi >= Psi_0 + 2T(S)`; the (I-VOTE) side condition is correct: from
`Psi_0 + 2T > 0` and `2L(Psi_0+2T)^2 > ln 2`, (I-NEXT-U) gives an explicit
`u >= 3` with the union condition at `Psi`.

My verifier checks `G'_r >= A_j + B_{len-1-j}`, the `min(A_M, B_M)` step and
`Psi >= Psi_0 + 2T` at every counter of three toys. The repair R-O5R5-1 is
notational: the display and the proof sentence wrote the negated good set
(`Z[r+d]`) instead of the good set (`Z[r-d]`); the inequalities and all
conclusions are correct as stated.

### Item 4 - the exact search over the eight words: PASS on the reproduced row

My own exact computation (independent code, disjoint prime set) reproduces for
`W_02 = A^2 C G^150 T^247`, to every printed digit of the packet's table:

| quantity | packet | mine |
|---|---|---|
| `P` | `0.336786228991910` | `0.336786228991910` |
| `P_0` | `0.242404706262352` | `0.242404706262352` |
| `Psi_0` | `+0.048023` | `+0.048023` (`0.048023184`) |
| `Psi` (argmin `r`) | `+0.048235` (151) | `+0.048235` (151) |
| `P > 1/3`, `RES''`, `RED_exact` (`u* = 4`), `RES'''` | yes, yes, yes, no | yes, yes, yes, no |

A development run also reproduced `W_16` (`P = 0.335101676645031`,
`P_0 = 0.241330481571005`, `Psi_0 = +0.047559`, `Psi = +0.050052` at
`r = 384`, `u* = 4`), matching the packet. `--full` extends the exact pass to
the other six words. The structural `RES'` facts (SING, `c* = C`, primitivity,
outside `H^(16)`, 16 distinct anchor windows, runs, `R` in the displayed
range, ARC/SPLITF/SPLITCLEAN failure) are checked for all eight words.

Honest limit of this item: my method is the same mathematical idea as the
packet's (modular transfer-matrix trace plus CRT), implemented independently
with a disjoint prime set and validated end to end against exhaustive brute
force at small lengths; I did not complete a genuinely different exact method
(exact big-integer trace, or a forward DP over the cyclic read) within the
packet budget. The classification is therefore independently *reproduced*,
not re-proved by a second method.

### Item 5 - the float screens: PASS

The screens of Sections 4 and 7 are labelled `computed float (evidence only)`
in the labels list, in Section 4 ("on the four-run screens (float, evidence
only)") and in Section 7 ("Float scans ... evidence only"), and in the
Honesty list. Reading the note, no proof line uses them: the proved
statements are Theorems 2.1, 3.3, Corollaries 2.2/2.3, 3.2 and Lemma 3.1, all
analytic. The smallest margin at `P > 1/3` in the table is `+0.048235`
(`W_02`), consistent with the displayed `+0.0482`.

### Item 6 - the failed approaches: PASS (one narrowed)

* `P_0 >= p_loc - Sigma0` against the target: from `P_0 >= p_loc - Sigma0`
  and `P <= p_loc + S1` one gets exactly
  `2P_0 - P - 1/10 >= Phi - Sigma0` (checked algebraically), and
  `Sigma0 >= p_loc S_far` since `Sigma0 = J_near + p_loc S_far`,
  `J_near >= 0`. On `RES'' \ RED`, `Phi <= 0` or
  `Phi <= sqrt(ln 2/(2L)) <= 0.0295` (R-R3-2), while on the four witnesses
  `Sigma0 >= 0.77 * 0.30 = 0.23`; so the bound is vacuous there. The
  per-word numerical claim ("far larger on every computed word") is a
  computed value, not a theorem - exact on the words where `Sigma0` is
  computed and unproved in general. Narrowed accordingly; no repair needed.
* the small-`L` `P_0`-poor family: `A^b C A^b` has `L = 2b+1`, which is
  `< 400` for every `b` scanned (`b <= 110`), so it lies outside the slice
  `L >= 400` and is not evidence for `RES''`.

### Item 7 - scope: PASS

The note keeps O5 OPEN in its Status line, Section 0, Section 6, the Honesty
list and the Ledger; no leaf is upgraded and no milestone is claimed. It uses
earlier notes only in repaired form (R-R3-1 side condition, R-R3-2 signed
(DICH), R-R3-3 `P_0 <= 0.55` only on `2P_0 <= P+1/10`, R-O5R4-2 run-length
hypothesis, R-W1/R-W2, R-O5R-1--4), and I found no claim that an earlier
audit removed being reintroduced and no merged theorem contradicted.

### Item 8 - the verifier: PASS (with notes)

The packet verifier's default run (`W_02`, `W_08`, `W_16`) reports 5922
checks, 0 failed, `OK`, in about 12.4 minutes on this host, and the printed
`P`, `P_0`, `Psi_0`, `Psi` for the three words agree with the note's table.
On `W_02` my own verifier reproduces every origin mass exactly; at one shared
prime the two trace implementations agree on all 400 origins of `W_02`
(checked during development, not shipped).

Mutations tried on copies of the packet verifier:

| # | mutation | caught | by |
|---|---|---|---|
| M1 | `p_loc` -> `3/4` | yes | `[0] p_loc > 77/100` |
| M2 | `F(291) > 1/3` -> `F(293) > 1/3` | yes | `[F]` threshold check |
| M3 | `W_02` G-run `150 -> 151` | **no** | only the `[E]` text pins, after `[C]` |
| M4 | `W_02` G-run `150 -> 290` | **no** | only the `[E]` text pins, after `[C]` |

Verifier note: `[B]` checks counts `a+g+t = 399`, `c*`, primitivity,
`H^(16)`, `R > 3/8` and the ARC/SPLIT/SPLITCLEAN premises, but it does not pin
the actual run lengths of a family word, so a mutated equilibrium word passes
`[B]` and is caught (if at all) only by the `[E]` decimal pins after the exact
`[C]` pass. This is a coverage weakness, not a wrong decision.

## 2. Repairs applied to [x10-o5-res5-506.md](x10-o5-res5-506.md)

* **R-O5R5-1** (Section 3, Lemma 3.1 display and proof): repaired notation.
  The good set of `G'_r` is `{d != 0 : Z[r-d] = Z[r]}`; the display's
  right-hand side read `Z[r+d] = Z[r]`, which is the negated set and makes
  the containment false when `j > len-1-j` (my toy `AACAGC`, `w = 3`, `r = 3`:
  `j = 1 > right = 0`). The proof sentence had the same swap. The sums
  `G'_r >= A_j + B_{len-1-j} >= min(A_M, B_M)`, `Psi >= Psi_0 + 2T(S)`, are
  unchanged and correct.

No other change is made to the packet note.

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open, no
`P_0`-poor member of `RES''` is known, and `(P-sound)` on the rest of
`RES''`, `(P-complete)` on `U \ E_16`, `B > L` and composition into `X10'`
remain open. The eight-word search is a finite statement and not a general
bound.

## Ledger

- **Question.** Independent audit of the O5 res5 packet at `453d3f18`
  (packet commit `729b26fe`): the joint-law inequality 2.1, its consequences
  and the sharpened covering, the sum-form `G'` bound and Theorem 3.3, the
  exact eight-word search, the float screens, the failed approaches, scope
  and the verifier.
- **Result.** Items 1, 2, 4, 5, 6, 7, 8 PASS; item 3 PASS with the textual
  repair R-O5R5-1 (Lemma 3.1's proof justification). The exact values of `W_02` (all 400 origin masses)
  reproduce independently with a disjoint prime set, and `W_16` reproduced
  in a development run; every decision in those table rows reproduces. O5
  stays OPEN.
- **Epistemic class.** Audit note with independent exact verification: my
  own code, my own prime set, exact rational decisions.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; the packet's Section 1 imports at their audited scopes.
- **Evidence.** [verify_506_x10_o5_res5_audit.py](verify_506_x10_o5_res5_audit.py)
  (default run 1036 checks, 0 failed, `OK`, 13.4 minutes, 247 MB peak on this
  host); the packet verifier's default run (5922 checks, `OK`); the mutation
  table.
- **Failed approaches.** A genuinely different exact method at `L = 400`
  (exact big-integer transfer-matrix trace; a forward DP over the cyclic
  read) was attempted and did not complete within the packet budget, so the
  reproduction uses an independent modular-trace implementation instead.
- **Recommended next packet.** A `P_0`-from-the-joint-law bound on
  `{P > 1/3}` strong enough to exhibit a `P_0`-poor member of `RES''`, or a
  proof of `2P_0 > P + 1/10` (with `2L(2P_0-P-1/10)^2 > ln 2`) on `RES'`.
- **Branch and commit.** `research/506-s50-o5res5audit-20261218`, based on
  `origin/research/506-s50-o5res5-20261217` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R5-1 (applied on this audit branch); no leaf is upgraded and the universal O5 statement stays OPEN**
