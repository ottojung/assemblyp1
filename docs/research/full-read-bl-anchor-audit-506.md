# Independent audit of the `B = L` anchor-alignment note (#506, milestone 2, `X10'` at `L >= 400`)

Status: **independent audit**, not the author's note. Session 49, 2026-12-12,
branch `research/506-s49-anchaudit-20261212`, based on `origin/optimal-noisy`
at `070d02e` (the newest tip). Audited packet: `docs/research/full-read-bl-anchor-506.md`
and `docs/research/verify_506_full_read_bl_anchor.py` at `5e29ba4` of
`origin/research/506-s49-x10anchor-20261212`, read out of the object store.
The audited branch was not edited. Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript or
slide change, no merge, no GitHub post. This audit does not complete
milestone 2, does not discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy` at `070d02e`:
[full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) with
[full-read-bl-decoder-audit-506.md](full-read-bl-decoder-audit-506.md),
[full-read-bl-decoder-fix-506.md](full-read-bl-decoder-fix-506.md) with
[full-read-bl-decoder-fix-audit-506.md](full-read-bl-decoder-fix-audit-506.md),
[full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md) with
[full-read-bl-pairlist-audit-506.md](full-read-bl-pairlist-audit-506.md),
[full-read-bl-repairs2-506.md](full-read-bl-repairs2-506.md) with
[full-read-bl-repairs2-audit-506.md](full-read-bl-repairs2-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
[near-periodic-final-506.md](near-periodic-final-506.md),
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
and [full-read-blocks-506.md](full-read-blocks-506.md), at their accepted
statements.

Companion finite check:
[`verify_506_full_read_bl_anchor_audit.py`](verify_506_full_read_bl_anchor_audit.py)
(standard library only; exact `Fraction`/integer arithmetic; no Monte Carlo;
no floating point in any decision; it does not import the audited verifier).

Labels: **proved** (argument written here or in the source as noted),
**imported** (proved in an audited note named), **verified finite** (exact
bounded computation, evidence only), **open**, **conjecture** (labelled,
unproved).

## 0. Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1a | `A_dag` decoder worst-case `O(nL)` | **PASS** |
| 1b | Anchor found from the noisy 9-mer spectrum without the truth | **PASS** |
| 1c | `N <= C0 N*`, `C0 = 3 x 10^13` (repair from `10^13`, `u = t+45`) | **PASS** (arithmetic valid; `3 x 10^13` is conservative) |
| 1d | Per-read true copy `>= 0.63`, false `<= 1/20` | **PASS** (exact) |
| 1e | Plurality gap `2891/6000` | **PASS** (exact) |
| 1f | Theorem A proof (margins, integer `u`, exact `ln L` compare, slice wording) | **PASS with stated repairs** |
| 2a | Tag 11 is fixed/deterministic, `O(nL)`, and fits the shared `VERIFY_u` | **PASS with a stated repair** |
| 2b | Tag-11 certificate is `(P-sound)` | **FAIL / not proved**: full `(P-sound)` is open and the note says so; a slice version is not written |
| 3a | `A_dag(L)` nonempty for every `400 <= L <= 4^9` | **PASS** |
| 3b | Density `>= 0.7` at `L = 400` | **FAIL as written** (proof gap); the statement is repairable |
| 3c | Explicit `U2(400)` member | **PASS** |
| 3d | `A_dag(L)` empty for `L > 4^9` | **PASS** |
| 4a | Total-1 near-periodic truths routed to folding | **PASS** |
| 4b | Reflection mates routed to the pair list | **PASS** (to a superlinear row) |
| 4c | Formula (O) is the exact remaining open class of `X10'` | **FAIL as stated**; repair below |
| 4d | Nothing open is called proved | **PASS** |
| 5a | Audited verifier runs and is exact | **PASS** |
| 5b | Key numerals | **PASS** (independently rechecked) |
| 5c | Merge safety into the newest `optimal-noisy` | **PASS** |

Summary: Theorem A's statistical and time content is correct; the two
substantive findings are (i) Proposition D's density proof is invalid as
written (a concrete `L = 400` witness below), and (ii) formula (O) is not the
exact `O(nL)`-open class of `X10'`. Theorem V is not `(P-sound)` in the
`B > L` sense, and the note does not claim that it is.

## 1. Theorem A (item 1)

### 1.1 Per-read numbers and the plurality gap

At `eps = 1/20`, `K(a,a) = 19/20` and `K(a,b) = 1/60`. On the spectrum-good
event the anchor `a` is a true unique cyclic 9-mer of `S`, so the true copy in
a read is exact with

```
pT = (19/20)^9 = 322687697779/512000000000 = 0.630249... >= 0.63.
```

For a window `w_j != a` at Hamming distance `d`, the noisy copy equals `a`
with probability `(19/20)^{9-d} (1/60)^d <= 60^{-d}`. The `L` search windows
of `Y+Y` are exactly the `L` mod-`L` classes, so the union bound gives

```
pF = P[some false exact match] <= W(a) <= 1/20
```

on admission. The alignment/discard rule (`discard` unless all matches are
congruent mod `L`; positions `0..L-1` are pairwise distinct mod `L`) means a
read that is not discarded and has no false match is aligned at its true
anchor. Charging every misaligned read to the `pF` event gives, for
`j >= 9` and a fixed wrong letter `ell`,

```
P[vote correct] >= pT*(19/20) - pF >= 1097/2000,
P[vote for ell] <= pF + 1/60        <= 1/15,
gap             = 1097/2000 - 1/15 = 2891/6000.
```

The independence used is that the anchor coordinates `x..x+8` and position
`x+j` are disjoint for `j >= 9`. The Hoeffding step on
`Z_r in {-1,0,1}` with mean `>= gap` is correct:
`P[sum Z_r <= 0] <= exp(-n gap^2/2)`, union over the `3L` pairs. All three
numerals are exact and independently reproduced (`pT`, `1097/2000`, gap).

### 1.2 `O(nL)` and anchor discovery

The anchor is the least unique 9-mer of the estimated cyclic spectrum; `W(a)`
is a sum over the multiset of cyclic 9-windows, so it is computable from the
exact counts alone, with no cyclic order and no truth. The imported spectrum
front end (`linear-time-full-read-decoder-506.md` Theorem A1, audited `A1`:
exact cyclic `min(9,L)`-mer counts in `O(nL)` at `n >= 14000 L(u+ln L)`) is
run at exponent `u+1`; `k_s = 9` for `L >= 400`.

Work: step 1 `O(1)`; front end `O(nL)`; anchor selection `O(L^2)` (actually
`O(L)` for one `W`, but the overestimate is harmless); per-read search `O(L)`;
votes `O(nL)`; output `O(L)`. At the threshold
`n >= 14000 L(u+1+ln L) >= 42000 L` for `L >= 400`, `u >= 3`, so `L^2` is
absorbed. For `n` below threshold the default `A^L` costs `O(L) <= O(nL)`.
**PASS.**

### 1.3 The `C0` arithmetic

With `u = t+45`, `t = log2(1/delta) >= 3`,

```
14000 L(u+1+ln L) = 14000 L(t+46+ln L)
                  <= 14000*17 L(t+ln L)       (t+ln L >= 3)
                  =  2.38 x 10^5 L(t+ln L)
                  <= 3 x 10^5 L(t+ln L)
                  <= 3 x 10^13 N*(L,L,delta)  (N* >= 10^-8 L(t+ln L)),
```

and `2^45 = 35184372088832 >= 3 x 10^13` gives
`2^{-u} = delta 2^{-45} <= delta/(3 x 10^13)`. The displayed inequalities
`2.38 x 10^13 <= 3 x 10^13` and `2^45 >= 3 x 10^13` are exact.

On the "repair from `10^13`": it is **not forced** at `L >= 400`. Since
`e^5 = 148.4 < 400 < 403.4 = e^6`, `ln L > 5` for `L >= 400`, and
`10^13 * 10^-8 * (t+ln L) = 10^5 (t+ln L) >= 14000 (t+46+ln L)` because
`86000 (t+ln L) >= 86000*8 = 688000 >= 644000 = 14000*46`; also
`10^13 <= 2^45`. Thus `10^13` would already work here. The note's `3 x 10^13`
is valid and conservative; the increase is forced only by the cruder
`17(t+ln L)` inequality. No correctness issue, but the packet claim of a
necessary repair is not supported at this range.

### 1.4 Repairs to the proof (none fatal)

- **Margins.** `check_ANCHOR` requires `m_j >= n*gap/2`. The note reuses the
  vote exponent `n gap^2/2`, but a margin of `half` the mean gap needs
  `exp(-n gap^2/8)` per pair (Hoeffding with deviation `gap/2`). At the
  threshold this is still ample (`1750 L(u+1+ln L)` against
  `(u+1)+ln(3L)`), but the calculation should be written. The audited
  verifier's `slope*3 >= 30` check is a weak proxy for the needed union
  bound, not a check of it.
- **Integer exponent.** `t = log2(1/delta)` is real, so `u = t+45` need not
  be an integer. Take `u = ceil(t)+45`; then `2^{-u} <= delta 2^{-45}` and
  `u+1 <= t+47`, still absorbed by the `17` factor. The note's literal
  `u = t+45` conflicts with its earlier "`u >= 3` integer".
- **Exact `ln L` compare.** `ln L` is irrational; "exact integer/rational
  compare" in step 1 is not literally implementable. A rational enclosure
  (e.g. `5 < ln L` from `e^5 < 400`) with the existing slack suffices; this
  should be said.
- **Slice wording.** The default `A^L` is an abstention, not a correct
  output. The theorem should read "a wrong **non-default** output", as the
  proof's parenthetical does. As displayed, "for every primitive truth a
  wrong output has probability `<= 2^-u`" is false for a truth outside
  `A_dag` when `A^L` is wrong.

## 2. Theorem V (item 2)

### 2.1 Tag extension and `O(nL)` fit

`ANCHOR = 11` extends the shared tag set `{0,...,10}` exactly as `SHORT = 10`
did (`shared-verify-composition-506.md` Definition V; `SHORT` precedent
audited in the short-read note). The check is fixed and deterministic: the
`L`-cap and `W` are exact `Fraction` comparisons, and the recompute has no
coins. Work: the shared envelope gives `L <= |g| <= n+L+1` and `n >= L`,
hence `|g| L <= (n+L+1)L <= 3nL`; the core is `O(nL)`; `L`-cap, spectrum
slide and `W` are `O(L)`; the deterministic recompute and the margins are
`O(nL)`. **PASS** on the work/format side, subject to writing the margin
concentration of §1.4.

### 2.2 `(P-sound)`

Under Definition P, `(P-sound)` quantifies over every `S in C_506` with
`|S| <= B`, including `|S| > L`. The note explicitly says that full
`(P-sound)` against `|S| > L` is open, because at `h > L` the read windows
are not the cyclic `L`-spectrum of `S` and the anchor expectation changes.
That is correct and honest: **the tag is not proved `(P-sound)`**, and
acceptance does not imply correctness (Definition V assumes no verifier
soundness; the check only certifies that the deterministic recompute from
`(a, reads)` equals `g` and that the margins are large).

On the slice `|S| = L` with `400 <= L <= 4^9`, a `(P-sound)` statement could
be assembled from Theorem A (the `L`-cap rejects outside; outside `A_dag`
the branch abstains; inside `A_dag` the emitted word is correct except on
the bad event), but the note does not claim it and the argument is not
written. If the packet intended `(P-sound)` as a proved claim, the verdict
is **FAIL**; as an honest status, the note is correct to leave it open.

## 3. Coverage claims (item 3)

### 3.1 Nonemptiness for `400 <= L <= 4^9` (Proposition F) -- PASS

For `S_L = A^9 B` with `B` `A`-free of length `L-9`: `A^9` is the unique
all-`A` window (straddling windows contain a `B` letter; windows in `B` are
`A`-free), and it is the lexicographically least 9-mer, hence the least
unique one. The `16` neighbouring windows have total weight at most
`2 sum_{j>=1} 60^{-j} = 2/59`, and the `L` far windows contribute at most
`L 60^{-9} <= 4^9 60^{-9} < 10^-6`. So `W(A^9) <= 2/59 + 10^-6 < 1/20`.
The `A`-positions form one interval of length `9`, invariant under no
nontrivial rotation, so `S_L` is primitive. Checked exactly at
`L = 400, 401, 4^9` (the last over the whole claimed range's endpoint).

### 3.2 Density at `L = 400` (Proposition D) -- FAIL as written

The Markov part is sound: for a uniform word and each `j != 0`, the
comparison graph `{(i, i+j mod L) : i = 0..8}` is a forest (checked for all
`j` at `L = 400`), so the equality indicators are independent
`Bernoulli(1/4)` and `P[d(w_j,w_0) <= 2] = q3 = 11/8192` exactly;
`P[w_j = w_0] = 4^-9`. Hence `P[#close >= 2] <= L q3/2` and
`P[w_0 not unique] <= L/4^9`, and the displayed
`1 - L q3/2 - L/4^9 = 0.729919... >= 0.7` is correct.

The gap is the sentence "The least-unique-9-mer rule then admits the word."
The argument only controls `W_0`, the window at position `0`. `A_dag` is
defined by the **least unique** 9-mer, and `W` has no monotonicity in the
lexicographic order. A concrete `L = 400` witness, verified exactly in the
companion script:

```
S = GCTGCGTGC (CGT)^59
    A^9 C A^8 C A^8 C A^8 C
    (CGT)^59
```

It is primitive; the window `W_0 = GCTGCGTGC` is unique with
`W(W_0) = 24112078811/5038848000000000 ~ 4.79 x 10^-6 <= 1/20`; the least
unique 9-mer is `A^9` with
`W(A^9) = 1219145003389919/2519424000000000 ~ 0.4839 > 1/20`; so it is
**not** admitted by the stated rule. It has `32` unique 9-mers, the smallest
`W` among them being `781850669/3359232000000000 ~ 2.33 x 10^-7`, so an
existence-based rule would admit it. (The proposition also ignores
primitivity; at `L = 400` the loss is at most `4^-199`, negligible.)

**Repair.** Define `A_dag(L)` by *existence* of a unique 9-mer with
`W <= 1/20`, and let the decoder pick the least such 9-mer (still `O(L^2)`,
still without the truth). Then the displayed Markov argument proves
`P[S in A_dag(400)] >= 0.7299 - 4^-199 >= 0.7`, and Propositions F, U, N,
R, E and Theorem A are unchanged (any unique anchor with `W <= 1/20`
supports the per-read analysis). No counterexample to the numerical density
statement itself is claimed; it is simply unproved as written.

### 3.3 The explicit `U2(400)` member (Proposition U) -- PASS

`S = A^9 C^190 G C^99 G C^100`, `|S| = 400`, is primitive; `A^9` is unique,
lexicographically least, and `W(A^9) <= 1/20`; letter counts are
`A,C,G,T = 9,389,2,0` (no singleton); `R1` fails at `C^8`, which has **three**
non-loop out-edges counted with multiplicity (two `G`, one `A`), not merely
two `G`; and `W_1 = 247588048/660969 ~ 374.58 > 40 = L/10`, so `(H)` fails
(at least `374` starts agree, not just `334`). At `L = 400` the classes
`H_ACAG^bal` (`L >= 1600`) and `NP1-home` (`L >= 2000`) are empty, so the
`T`-count and fold checks in the audited verifier are harmless but
unnecessary; the stated reason "not `H_ACAG^bal` (`T`-count 0)" is not the
definition (a `G`-block of length `>= L/8` is required; here `G`-count is
`2 < 50`). The `U2` membership itself is correct.

### 3.4 Empty for `L > 4^9` (Proposition E) -- PASS

`L` cyclic 9-windows over at most `4^9` types force a repeated window, so no
9-mer is unique.

## 4. Routing and the open class (item 4)

### 4.1 Total-1 near-periodic to folding (Proposition N) -- PASS

For a unique 9-mer `a` of a word that is `q`-periodic off one defect, let
`v_0` be the background 9-mer. At least `M-9` starts (`M = L/q >= 13`)
avoid the defect, each giving a window `v_0` at distance `<= 1` from `a`. If
the defect were outside `a`'s window, `v_0 = a` would occur `M-9 >= 4`
times, contradicting uniqueness; so `v_0 != a` and all these terms count in
`W(a) >= (M-9)/60 >= 4/60 > 1/20`. `NP1-home` is `L >= 2000`, `p | L`,
`p <= H_max = sqrt(L/ln L)`, and selected total defect `1`. A flipped
majority class would by itself contribute at least `M_{h*}/2 >= 61 > 1`
positions to the total, so with total `1` no class flips and
`r = r_{h*} = 1`. Thus `L/p >= L/H_max >= 13` for `L >= 2000`, and the
routing to the imported folding branch is proved.

### 4.2 Reflection mates to the pair list (Proposition R) -- PASS

With three `C` markers at gaps `>= 9`, every 9-window contains at most one
marker: `A^9` occurs `L-27 >= 3` times and each `A^j C A^{8-j}` exactly
three times, so every 9-mer count is `>= 3` and there is no unique 9-mer.
The pair-list row (d) decodes these mates at `C0 = 10^13` in
`O(nL log L + L^9)` (`full-read-bl-repairs2-506.md` §2.4, audited). The
routing is correct but is **not** an `O(nL)` route.

### 4.3 Formula (O) as the exact open class -- FAIL as stated

Formula (O) subtracts `SING`, `C2odd`, `C3neq`, `REFL` (all only
`h`-correct at `O(nL log L)` or worse), `NP1-home` (partial `(P-sound)`),
and `A_dag` (slice certificate only). `X10'` requires `O(nL)` plus the
verified form plus `(P-sound)`; a decoder at `O(nL log L)` does not close
it. So `OPEN(L)` is the residual not covered by *any* proved method, not
the exact remaining open class of `X10'`. **Repair:** either rename it
"uncovered-by-any-proved-decoder residual", or define
`OPEN_{O(nL)}(L)` by subtracting only the `O(nL)` rows with verified
certificates and list the superlinear subclasses (`SING`, `C2odd`, `C3neq`,
`REFL`) separately as `O(nL)`-open. The `(P-sound)` dimension is likewise
still open on every row, as the note itself says.

### 4.4 Nothing open called proved -- PASS

Theorem A is `(P-complete)` on `A_dag` only; Theorem V is a verified-slice
certificate with full `(P-sound)` open; `(H-List)` is labelled a conjecture;
`NP1-home` is marked partial; the near-periodic total `>= 2`, marginal band
and `R2` items stay at their imported open scopes. I found no open item
presented as proved. The only overclaims are the "exact" wording of (O) and
Proposition D's proof, both above.

## 5. Verifier and merge safety (item 5)

### 5.1 Audited verifier

`python3 verify_506_full_read_bl_anchor.py` runs and prints
`OK: all full-read B=L anchor checks passed`. Every decision is exact
`Fraction`/integer; floating point appears only in the printed decimals.
Weak spots: the Hoeffding check `slope*3 >= 30` does not check the needed
union bound; the density block does not test the least-unique admission; the
`H_ACAG`/`NP1` reasons are vacuous at `L = 400`. These are verifier
coverage remarks, not false assertions.

### 5.2 Independent verifier

[`verify_506_full_read_bl_anchor_audit.py`](verify_506_full_read_bl_anchor_audit.py)
re-implements the windows, `W`, the full `R1` multigraph predicate, the `(H)`
statistic and the witness checks without importing the audited script. It
independently confirms: `q3 = 11/8192` by exhaustive `4^9` enumeration; the
`pT`/gap numerals; the `C0` inequalities; the Hoeffding room; the family at
`L = 400, 401, 4^9`; the `U2(400)` member including the three non-loop
out-edges and `W_1 > L/10`; the reflection-mate counts; the envelope; the
`k_a(400) = 6` bracket; and the Proposition D witness above. It prints
`OK: independent anchor audit checks passed`.

### 5.3 Merge safety -- PASS

`origin/research/506-s49-x10anchor-20261212` is one commit (`5e29ba4`) on
`d930849`, which is an ancestor of the newest `origin/optimal-noisy`
(`070d02e`). `git log --merges origin/optimal-noisy..5e29ba4` is empty (no
merge commits; the range has exactly one commit), no `main` commit is in the
range, and `git merge-tree --write-tree origin/optimal-noisy 5e29ba4`
exits `0` with tree `f5f9ff9`: a clean merge. The note's "newest tip" at
`d930849` is stale relative to `070d02e`, but this is harmless for the merge.

## Ledger

- **Question.** Does the B = L anchor-alignment note correctly prove, at
  exactly `eps = 1/20`: an `O(nL)` `(P-complete)` decoder on the
  unique-9-mer class with `W <= 1/20` at `N <= C0 N*`, the per-read and
  plurality numbers, a tag-11 shared-verifier certificate, the coverage
  claims (`400 <= L <= 4^9` nonempty, density at `L = 400`, an explicit
  `U2(400)` member, empty past `4^9`), the near-periodic/reflection routing,
  and an exact open-class formula -- without calling anything open proved,
  and is the branch merge-safe?
- **Result.** Theorem A's core is correct: `O(nL)`, anchor from the
  spectrum, valid `C0 = 3 x 10^13` (conservative; `10^13` already suffices
  at `L >= 400`), exact `pT >= 0.63`, false `<= 1/20`, gap `2891/6000`.
  The nonemptiness family, the `U2(400)` member, the `4^9` cap and the two
  routings are correct. Theorem V's tag-11 work/format fits, but full
  `(P-sound)` is not proved and is correctly left open. Proposition D's
  density proof is invalid: its `L = 400` witness has a unique `W_0` with
  small `W` but the least unique 9-mer has `W > 1/20`; an existence-based
  admission repair makes the argument valid. Formula (O) is not the exact
  `O(nL)`-open class of `X10'`. Merge is clean.
- **Epistemic class.** Independent research audit with exact finite
  verification. Proved here: the per-read/gap numerals, the `C0`
  inequalities and their conservativeness, the density proof-gap witness,
  the `U2(400)` membership details, the routing arguments. Imported
  audited: the spectrum front end, `N*` sandwich, `U2` formula/census,
  pair-list rows, shared verifier. Verified finite: the companion script.
  Open: full `(P-sound)`, `O(nL)` on the residual, `(H-List)`, near-periodic
  total `>= 2`, marginal band, `R2`. No Lean, no milestone completion.
- **Assumptions.** Exactly `eps = 1/20`; the `B = L` slice with the slice
  promise; primitive circular singleton-fibre truths (`h = L`) for Theorem
  A; `n` iid uniform-start oriented reads; imported audited fronts at their
  statements; the audited branch read from the object store without editing
  it.
- **Evidence.** §§1-5; the audited verifier run; the independent verifier
  output; the exact witness; the `git merge-tree` and merge-commit checks.
- **Failed approaches.** Treating the Markov bound on `W_0` as a bound on
  the least unique 9-mer (false; see the witness). Treating
  `VERIFY_u` acceptance as soundness (Definition V assumes none).
  Treating `O(nL log L)` pair-list rows as closing `O(nL)` `X10'`.
  Reusing the vote exponent for the half-gap margin. Writing `u = t+45`
  with non-integer `t`. Comparing against `ln L` exactly in a word-RAM.
  Reading `T`-count as the definition of `H_ACAG^bal`.
- **Recommended next packet.** (i) Adopt the existence-based admission (or
  prove the missing least-unique bound) and re-audit Proposition D. (ii)
  Write the margin concentration with exponent `gap^2/8` and an integer
  `u = ceil(t)+45`. (iii) State slice `(P-sound)` for tag 11, or keep it
  explicitly open. (iv) Replace (O) by a correctly named residual or an
  `O(nL)`-open decomposition. (v) Continue with `(P-sound)` at `|S| > L`
  and `O(nL)` on the residual.
- **Branch and commit.** `research/506-s49-anchaudit-20261212`, based on
  `origin/optimal-noisy` at `070d02e`; this note and its verifier are
  committed on it (signed) and pushed to origin. Not merged. The audited
  branch at `5e29ba4` was not modified.
