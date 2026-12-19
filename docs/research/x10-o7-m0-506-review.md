# X10 O7 M0 audit: the unit-coordinate window bound and `(M1)` on `[40000,46000]`

Status: **independent audit; PASS with repairs R-O7M0-1--R-O7M0-7
(2026-12-19).** Audit of [x10-o7-m0-506.md](x10-o7-m0-506.md) at
`origin/research/506-s50-o7m0-20261219` (`5a9cbf5a`), on branch
`research/506-s50-o7m0audit-20261219` based on that branch with
`origin/optimal-noisy` merged. I did not write the target; every claim below
was re-derived or recomputed from scratch. Exactly `epsilon = 1/20`; no
Lean. O7 stays **OPEN**; E27 keeps its label.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Read first on `origin/optimal-noisy`: the scope lock, the O7 and E27 entries
of [m2-gap-map-506.md](m2-gap-map-506.md), and
[x10-o7-quant-506.md](x10-o7-quant-506.md) (R-O7Q-1--R-O7Q-7),
[x10-o7-w-506.md](x10-o7-w-506.md) (R-O7W-1--R-O7W-7, R-O7WF-1--R-O7WF-3),
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) (R-O7SP-1--R-O7SP-10) and
[x10-o7-anti7-506.md](x10-o7-anti7-506.md) (R-O7A7-1--R-O7A7-14) with their
reviews. Only repaired forms are used below.

## Summary of verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | Lemma M0-1 (unit-coordinate window bound) | **PASS** |
| 2 | `q <= 1/2` from anti7 Lemma 3.1 and log-concavity | **PASS with repairs** (R-O7M0-1) |
| 3 | `N_rem >= n/4` w.h.p. (Cantelli + Chernoff) | **PASS with repairs** (R-O7M0-3) |
| 4 | `lambda_0(w) >= n_L T_L Gmin` | **PASS with repairs** (R-O7M0-1) |
| 5 | `E|Z-Z'| <= (120/L)(103/100) n_L T_L` | **PASS with repairs** (R-O7M0-1) |
| 6 | The exact per-`L` certificate on `[40000,46000]`, failures at `39000/47000` | **PASS with repairs** (R-O7M0-4) |
| 7 | Theorem M0-6: `(M1) => (M0) => not (6.1)`; exact decided range | **PASS with repairs** (R-O7M0-1, R-O7M0-4, R-O7M0-6) |
| 8 | Theorem P redo on the range | **PASS with repairs** (R-O7M0-5) |
| 9 | Scope | **PASS** |
| 10 | The packet verifier | **PASS with repairs** (R-O7M0-7) |
| 11 | The gap-map update | **PASS with repairs** (AUDIT-STATUS added) |

Overall: **PASS with repairs**. The headline survives: with the corrected
`pmax` factor the exact certificate still holds at every one of the `6001`
values of `L` in `[40000,46000]`, and it fails at `39000` and `47000`.
The repairs narrow three universal claims to the one coordinate actually
needed, fix two proof lines, correct the `pmax` constant, and correct two
false sentences about Theorem P.

## 0. Provenance

The packet records that the target continued an earlier unfinished
attempt. The published branch has a single commit on top of `616eecad`
(`git log 616eecad..5a9cbf5a`), a squashed packet commit; no earlier draft
commit is reachable, and the target worktree `/workspace/.../o7m0` has no
uncommitted files. In any case nothing below rests on an unchecked draft:
each salvaged claim is either re-derived by hand in this review or
recomputed in the independent verifier
[verify_506_x10_o7_m0_audit.py](verify_506_x10_o7_m0_audit.py)
(73 exact checks, about 13 s, 15 MB peak, no shared code). The packet
verifier [verify_506_x10_o7_m0.py](verify_506_x10_o7_m0.py) reruns
`OK (30 exact checks)` (23.5 s, 14.5 MB here; the note says about 13 s).

## 1. Item 1: Lemma M0-1 -- PASS

Statement: for nonnegative integer counts `N_j` and
`Z = sum_j (-1)^j 59^{-j} N_j`, if conditionally on `(N_j)_{j>=1}` one has
`N_0 ~ Binomial(N,q)`, then
`Psi_Z(delta) <= (floor(delta)+1) E[pmax(Bin(N,q))]` for every `delta >= 0`.

Checked line by line. The coefficient of `N_0` in `Z` is `(-1)^0 59^0 = 1`,
so conditioning on `(N_j)_{j>=1}` fixes `c = sum_{j>=1} (-1)^j 59^{-j} N_j`
and `Z = c + N_0`. The support `c + {0,...,N}` has `N+1` points spaced by
`1`; a closed window of length `delta >= 0` contains at most
`floor(delta)+1` of them, including when `delta` is an integer (where a
closed window can contain `delta+1` points) and when `delta < 1`
(`floor(delta)+1 = 1`). Each point carries at most `pmax(Bin(N,q))`, so the
conditional window mass is at most `(floor(delta)+1) pmax`, and taking the
expectation over the conditioning gives the statement. No step uses
independence beyond the conditional binomial law. The application in
Theorem M0-6 is legitimate: given the far counts `(N_j)_{j>=1}`, `N_rem`
is determined and, by exchangeability of the iid reads, each remaining read
is at `k = K+1` with the same conditional probability `q`.

## 2. Item 2: `q <= 1/2` -- PASS with repairs (R-O7M0-1)

The argument is correct: `P_d` is log-concave (a product of linear factors
`1-p+pz` with negative roots), anti7 Lemma 3.1 (R-O7A7-3, `L >= 2960`, used
at `k >= K_L`, `d in {0,1,2,3}`) gives `p(K+1)/p(K) <= 27/20`, monotonicity
of the ratios gives `p(K-i) >= (20/27)^i p(K)`, so
`p(k <= K) >= (27/7)p(K) >= (20/7)p(K+1) > p(K+1)` and `q <= 1/2`.

Repair: the note says "for every window `w` of either truth (`d <= 2`)".
At `w_2 = C A^{L-2} C` the audited start profiles are
`(0,4,12,2L-4)/m` (`S`) and `(1,2,13,2L-4)/m` (`g`) (anti7 Lemma 2.1,
R-O7A7-1), so `d = 3` has mass `> 9/10`. The argument itself covers
`d <= 3`, but the statement is narrowed to profiles supported on `d <= 2`
(in particular `w = A^L`) and gets the `L >= 5000` scope explicitly. The
verifier checks the `d = 3` profile by direct start counting at `L = 6`
for both truths and the exact profile at `L = 40000`, and `G_3 < Gmin(d<=2)`
(`0.5188... < 0.6460...` at `L = 40000`), which is why the `d <= 2`
restriction matters for the next item.

## 3. Item 3: `N_rem >= n/4` -- PASS with repairs (R-O7M0-3)

The quantifier is right: for every window coordinate and either truth, with
`n = n_L`, `P(N_rem <= (99/100) E N_rem) <= e^{-n/40000}`, and on the
complement `N_rem >= (99/100)(n/2) > n/4`; at `n >= 7*40000` this is
`>= 1-1/1000`.

Repairs in the proof:
- The mean of `X = k(Y,w)` at Hamming distance `d` is
  `(L-d)/20 + d(59/60) = L/20 + 14d/15`, not `L/20 - d/30` (the mismatching
  positions have mismatch probability `59/60`, not `1/20`).
- The chain `Var/(Var+a^2) <= (L/20)/(L/200)^2 = 2000/L <= 1/2` is false for
  `1067 <= L < 4000` (`2000/1067 > 1/2`). Correct: `Var <= E X`,
  `E X <= a^2` for `L >= 1067` (the difference is increasing for
  `L >= 350` and positive at `1067`), so Cantelli gives at most `1/2`.
The lemma's statement is unchanged and holds from `L = 1067`.

## 4. Item 4: `lambda_0 >= n_L T_L Gmin` -- PASS with repairs (R-O7M0-1)

`Gmin = min_{d in {0,1,2}} G_d`, `G_d = P_d(K+1)/P_0(K+1) = R_d/3^d`; I
re-derived `R_1`, `R_2` from the coefficient definition and checked them
exactly at `L = 100, 1000, 40000, 46000` (and `R_3/27` likewise). At
`w = A^L` the profiles are supported on `d <= 2` for both truths, so
`lambda_0 = n sum_d p_x(d) P_d(K+1) >= n T_L min_{d<=2} G_d`. The note's
`P_{d(w)}` notation suggests a single distance; repaired to the mixture
form. For a window with `d = 3` in its profile (only `w_2` among the four
tested types) the bound with `Gmin(d<=2)` would not follow, which is why
the claim is narrowed to `A^L`.

## 5. Item 5: `E|Z-Z'| <= (120/L)(103/100) n_L T_L` -- PASS with repairs (R-O7M0-1)

Both imports are used at their audited scopes at `w = A^L`:
- Lemma QC (R-O7W-5) with `epsilon = 120/L` from Theorem W (W),
  `|p_g(k)/p_S(k)-1| <= 120/L`, gives
  `E|Z-Z'| <= (120/L) sum_j 59^{-j} lambda_j` with
  `lambda_j = n p_S(K+1+j)`;
- `(JATOM)` (sparse Lemma 2.3, R-O7SP-3/R-O7W-7) at `L >= 5000` for
  profiles supported on `d <= 3` gives, summed over the profile,
  `sum_j 59^{-j} p_S(K+1+j) <= (103/100) p_S(K+1) <= (103/100) T_L`.

`(W)` is proved in x10-o7-w-506.md at `w = A^L` (Theorem W is stated for
`k(Y,A^L)`), so the claim is narrowed to that coordinate; the note's
"every window" is not established by the audited import. Interior `L` in
`[40000,46000]` satisfies `L >= 5000`.

## 6. Item 6: the exact per-`L` certificate -- PASS with repairs (R-O7M0-4)

Independently recomputed exactly (own code, integers and `Fraction`s):
- at the endpoints `40000`, `46000` and interior `41000`, `43000`, `44500`
  (plus `40025`, `40026` just after a `K_L` jump), directly from
  `P_0(K+1) = C(L,K+1)19^{L-K-1}/20^L` and `Gmin`, the smallest grid
  `s = i/1000` with `333 s^2 n_L T_L Gmin >= 212` satisfies the corrected
  final inequality `(1+(120/L)(103/100)n_L T_L)((102/100)s+1/1000) < 3/8`;
- the same holds at every `L in [40000,46000]` (6001 values, incremental
  exact integers, cross-checked at the pinned values above);
- at `L = 39000` and `L = 47000` even the optimal real `s` fails
  (`sqrt(212/(333 lambda_0))`), so the two failures are real.

The repair: the note derived `pmax <= (101/100)s` from
`333 s^2 lambda_0 >= 212`. Correctly,
`sqrt(2/(pi(99/100)lambda_0)) <= sqrt(100/99) s`, and the remaining factor
is `1+2/(3N) <= 101/100`, so `pmax <= (101/100)sqrt(100/99) s < (102/100)s`;
the note's `100/99 < (101/100)^2` covers only the `sqrt` factor. With
`(102/100)s` the certificate still holds on the whole interval (and on the
contiguous grid run `[39253,46023]`), and the two "grid misses" `40003`,
`40026` no longer need the optimal-`s` fallback. The packet verifier checks
the pre-repair constant; the audit verifier checks the repaired one.

## 7. Item 7: Theorem M0-6 chain and exact range -- PASS with repairs

- `(M1) => (M0)`: Theorem Q of x10-o7-quant-506.md §2 (audited, R-O7Q
  in force) plus Lemma 3 of the sparse note (audited, R-O7SP-9/R-O7SP-10)
  at a pair with inert upper box side. The upper side is inert because
  `p_g(w) >= 1/(2L+12)` (every window occurs at least once in the circular
  `g`) and `eta_L = 59^{L-K-1}/56^L`; `eta_L(2L+12)` is maximal at
  `L = 45999` on the interval (increasing within a block, dropping by a
  factor about `56` at a block start) and is `< 1` there (exact), so
  `p_g(w) > eta_L >= |A(w)|` on `[40000,46000]` (R-O7M0-6; the sparse
  review records this as a condition, R-O7SP-9, not a general theorem).
- `(M0) => not (6.1)`: Lemma 3 gives `(6.1)` iff `u_g(7/8) >= v_S(1/8)`
  at such a pair, so `u_g < v_S` is exactly `not (6.1)`.
- The decided range is exactly `L in [40000,46000]` at `n = n_L`: the note
  claims no more (outside it `(M0)` is stated OPEN, even though the
  certificate happens to hold on parts of `[39253,46023]`), and no fewer.
- The one-coordinate reduction of Theorem Q needs only one coordinate of
  the box; `w = A^L` is one (`A^L in T(g)`), which is why R-O7M0-1 is
  harmless for the final decision.

Upstream observation (not a repair to this target): in the displayed proof
of Theorem Q (`x10-o7-quant-506.md` §3.1), the step
`mu_S(J) <= 1/8` for the marginal interval `J` of a box with
`Pr_S[I] <= 1/8` is not justified - a marginal dominates the joint and no
upper bound follows. The import is used here as audited (the packet so
directs), and this does not change the verdict on the target's own
statements, but the argument deserves a separate spot re-audit before
`(M1) => (M0)` is treated as independently certified.

## 8. Item 8: Theorem P redo -- PASS with repairs (R-O7M0-5)

Theorem P is conditional under `s_w >= b_w + t` and is stated only for
`L >= 73000`; the pair window is `L >= 601` minus the decided interval.
Two sentences were wrong:
- "on `[40000,46000]` ... its box hypothesis is empty": a box with `tau`
  large has `Pr_g[I] = 1 >= 7/8`, so the hypothesis is satisfiable, and in
  any case Theorem P is out of scope below `L = 73000`;
- "no box with `Pr_g[I] >= 7/8` exists at all": false for the same reason;
  Corollary M0-7 only excludes boxes that also have `Pr_S[I] <= 1/8`.
The paragraph is narrowed: on the interval the negative decision is
independent of Theorem P, and Theorem P is unchanged elsewhere.

## 9. Item 9: Scope -- PASS

O7 stays **OPEN** (the note says so and claims no universal result); E27
keeps its label and is not touched; no leaf is upgraded; milestone 2 is not
claimed complete; exactly `epsilon = 1/20`; no Lean file is touched and no
`axiom`, `sorry` or `admit` is introduced. No claim removed by an earlier
audit is reintroduced: Theorem P stays conditional (R-O7W-2), the
Toeplitz/circulant claim is not reused (R-O7W-6), `(JATOM)` is used at
`L >= 5000`, `d <= 3` (R-O7SP-3/R-O7W-7), and `(H-cov)` is not used. No
merged statement is contradicted.

## 10. Item 10: the packet verifier -- PASS with repairs (R-O7M0-7)

[Rerun] `python3 docs/research/verify_506_x10_o7_m0.py` gives
`OK (30 exact checks)` in 23.5 s at 14.5 MB (the note says about 13 s; the
count matches). Its checks are real: exact integers/Fractions, no
randomness, no floating point in any decision, every check fatal. It is
self-contained, so there is no substring testing to repair; it pins values
by exact computation. Its built-in five mutations are killed.

[Mutation test] I applied 20 further statement-level mutations to copies of
it (each mutation present exactly once; one pattern was inapplicable). Six
are killed (`R1` dropping `*19`, `R2` `59^2 -> 59`, `ia <= ib+3`,
`Yn` at a `K_L` jump with `j+1`, disabling the `10V -> 9V` mutation, `D = 1`);
**thirteen survive**, including:
`212 -> 211`, `333 -> 334`, `n_L` with `B+2` instead of `B+3`,
dropping the `47000` endpoint, `d` range `2` instead of `3` in `[G]`,
`n_L >= 1`, `floor+2` in `[H]`, `bad <= 20` instead of `10`,
`Rd = 799*Ud`, `>=` to `>` in the `s` search, removing the exact-`s`
fallback, `[A]` at one `L` only, and removing the assertion of a built-in
mutation test. In particular the verifier never validates the
`pmax` factor at all: it still prints OK with `212 -> 211` or `333 -> 334`,
i.e. it certifies the pre-repair chain, not the repaired one. It is
non-vacuous but far from a complete pin; the independent audit verifier
supplies the missing exact checks (including the repaired constant).

## 11. Item 11: the gap-map update -- PASS with repairs

The new O7 paragraph is labelled "unaudited" and upgrades no label; it
states correctly that `(M1)` is proved on the interval and that `(M0)`
outside it stays OPEN. Inaccurate details, corrected by the AUDIT-STATUS
added below it: "`d <= 2`" for every window (only `A^L` is covered), the
"two grid misses `40003, 40026`" (an artifact of the pre-repair constant;
the grid suffices at every `L` with `102/100`), and "Theorem P is subsumed
on the interval (its box hypothesis is empty)" (neither is Theorem P in
scope below `L = 73000`, nor is the hypothesis empty).
`python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 1177 gap-map checks passed` after the update, and
`python3 scripts/check-research-docs.py` passes.

## Repairs (R-O7M0-n)

All applied in [x10-o7-m0-506.md](x10-o7-m0-506.md) §5 on this audit branch.

**R-O7M0-1 (dated 2026-12-19).** Narrow the universal-window claims of
Lemmas M0-3, M0-5 and Theorem M0-6 to `w = A^L` (start profiles supported on
`d <= 2` for both truths), the coordinate used by Theorem Q's
one-coordinate reduction; at `w_2` the profile has `d = 3` mass `> 9/10`
and `G_3 < Gmin(d<=2)`. Add the `L >= 5000` scope (anti7 Lemma 3.1) to
Lemma M0-3.

**R-O7M0-2 (dated 2026-12-19).** Lemma M0-2's proof: `Nq <= m` is false for
a mode; the correct range is `Nq-1 <= m <= Nq+1`, and `m(N-m) >= N^2 q/4`
is re-proved from it. The statement is unchanged; the verifier checks the
bound on exact binomial instances.

**R-O7M0-3 (dated 2026-12-19).** Lemma M0-4's proof: the mean is
`L/20 + 14d/15`, and the Cantelli chain is `Var/(Var+a^2) <= E X/(E X+a^2)
<= 1/2` for `L >= 1067`, replacing the false `2000/L <= 1/2`. The
statement is unchanged.

**R-O7M0-4 (dated 2026-12-19).** Theorem M0-6's proof: the `pmax` factor is
`(101/100) sqrt(100/99) < 102/100`, not `101/100`; the certificate is
rechecked at every `L in [40000,46000]` with `(102/100)s + 1/1000` and
holds (grid run `[39253,46023]`), while `39000` and `47000` fail with the
optimal real `s`. The `40003/40026` fallback is removed.

**R-O7M0-5 (dated 2026-12-19).** Theorem P paragraphs: drop "box hypothesis
is empty" and "no box with `Pr_g[I] >= 7/8` exists at all"; Theorem P is
out of scope on the interval (`L >= 73000`), its hypothesis is satisfiable,
and Corollary M0-7 only excludes boxes with `Pr_S[I] <= 1/8`.

**R-O7M0-6 (dated 2026-12-19).** Prove the inert upper box side used by
(sparse) Lemma 3: `p_g(w) >= 1/(2L+12) > eta_L` on `[40000,46000]`
(exact at `L = 45999`, where `eta_L(2L+12)` is maximal, and monotone as
described).

**R-O7M0-7 (dated 2026-12-19).** Record that 13 of 19 applicable
statement-level mutations of the packet verifier survive (it does not
validate the `pmax` factor, the `n_L` formula, the `d` range in `[G]`, the
`47000` endpoint, the exact-`s` fallback, `[A]`'s second `L`, ...);
the independent audit verifier is the complete exact pin.

## Independent verification

`verify_506_x10_o7_m0_audit.py`: `OK (73 exact checks)`, standard library
only, integers and `Fraction`s only, no randomness, no floating point in
any decision, no code shared with any other 506 verifier, about 13 s at
15 MB (default run; no longer mode needed).
`verify_506_x10_o7_m0.py`: `OK (30 exact checks)`, rerun.
`verify_506_m2_gap_map.py`: `OK: 1177 gap-map checks passed`.
`scripts/check-research-docs.py`: passed.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O7M0-1--R-O7M0-7 (applied on this audit branch); O7 stays **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`.
