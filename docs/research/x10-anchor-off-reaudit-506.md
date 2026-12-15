# Focused re-audit of the anchor-off repairs R-AO1--R-AO5 (#506 milestone 2, exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map leaves O4/O5)

Status: **independent re-audit research note, PASS / FAIL / repair per
item; five residual repairs applied on this branch (three in
[x10-anchor-off-506.md](x10-anchor-off-506.md), two in the O5 entry of
[m2-gap-map-506.md](m2-gap-map-506.md)); no closure is claimed and no
general lower bound is proved; not Lean-checked.**

Session 50, 2026-12-15, branch `research/506-s50-anchoroffreaudit-20261215`,
based on `origin/research/506-s50-anchoroffaudit-20261215` (commit
`821e0f83`). The object of the re-audit is the repair commit
`821e0f83` of [x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md)
applied to the packet [x10-anchor-off-506.md](x10-anchor-off-506.md) and to
its O4/O5 progress entries in [m2-gap-map-506.md](m2-gap-map-506.md)
(the diff `f34584b8..821e0f83`, 96 packet lines and 57 gap-map lines).
Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. No Lean, no manuscript or slide change. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2).

Companion exact checker:
[verify_506_x10_anchor_off_reaudit.py](verify_506_x10_anchor_off_reaudit.py)
(written for this re-audit; standard library and `fractions.Fraction` only;
rational `atanh` log bounds; all decisions exact; no Monte Carlo; 119
recorded checks).

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **open**,
**repaired** (a residual repair applied on this branch).

## 0. Verdicts

The five claims are numbered here differently from the audit note's repair
list: items 1, 2, 4 and 5 have the content of the audit's R-AO5, R-AO1,
R-AO2 and R-AO4 respectively. I keep this note's numbering and quote the
audit label.

| Item | Claim re-checked | Audit label | Verdict |
|---|---|---|---|
| 1 | Lemma 2.2 goes through the read-level indicator; the exponent and the failure probability are correct as written | R-AO5 | **PASS** |
| 2 | the vote lemma no longer uses FKG; the FKG-free bound keeps Theorem 3 at `L >= 400` with the stated constants | R-AO1 | **PASS with repair** (the lemma statement still displayed the FKG form; repaired) |
| 3 | the Hoeffding-union monotonicity is argued by the ratio argument, and that argument is correct | R-AO3 | **PASS** (one cosmetic label correction) |
| 4 | the `S_U` second-word threshold step is no longer claimed in general; only the `L = 600` witness is claimed and it is proved | R-AO2 | **FAIL as repaired, repaired here**: the `L = 600` witness is proved; the packet's Section 0 still claimed `S_U` proved |
| 5 | no `N_A <= 6 x 10^8 N*` claim; the uncovered set is named open; `C_0 <= 6 x 10^8` only on `{S notin SING} u {R(S) <= 1/4}` | R-AO4 | **PASS** |
| 6 | no other sentence in the packet, the audit or the gap map relies on a refuted form | - | **FAIL at `821e0f83`, PASS after the residual repairs** |

The five residuals of item 6 are two Section 0 sentences of item 4 (the
`S_U` abstention called proved, and "the abstentions above are exact"), the
Lemma 3.4 display of item 2, and the gap map's check count (`277` while the
audit checker prints `282`) and unnamed uncovered set. They are listed in
Section 7.

## 1. Setting and what was re-audited

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`alpha = 1/60`, `beta = 14/15`, `L >= 2`, `u >= 3`. At the slice `B = L`
every truth has `h = L`, `C_506(L) = H_10(L)` is the set of primitive
length-`L` words, and a read has law
`q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)` (all imported audited from
[composition3-promise-506.md](composition3-promise-506.md) as in the
packet's Section 1). `ANCHOR` is Definition 2.1 of
[x10-anchor-506.md](x10-anchor-506.md). Definition P has the
`(P-complete)` clause on a home class `H_q` and the `(P-sound)` clause for
every truth, at `n >= N_q` resp. `n >= C_0 N*(B,L,2^-u)`.

Re-audited: only the five repairs and the sentences they touch. Not
re-audited: chain rigidity (Theorem 1), hit spans (Lemma 2.4, Corollary
2.5), the imported `ANCHOR` theorems, and the selector composition. The
exact values `R`, means and counts are recomputed because they are premises
of the repairs.

For a truth `S in SING` with least singleton `c*` at `p`, `W_j` is the
length-16 window starting at `p-j`, and
`R(S) = sum_j (mean_S(W_j) - (19/20)^16)` with
`mean_S(w) = sum_{e in windows(S)} K(e,w)` (Definition 3.1 of the packet).

## 2. Item 1 (audit R-AO5): Lemma 2.2 through the read-level indicator

**The repaired proof.** `count(W_j)` is the number of `(read, cyclic
position)` pairs whose 16-window is `W_j`. It is at least the number of
reads that contain `W_j` at least once. Those indicators are independent
across reads and each has parameter at least `q = (19/20)^16`: the read
window at the true position `p-j` is `W_j` unless one of its 16 positions is
corrupted. Chernoff on this Bernoulli sum, not on the raw position count,
gives the displayed exponent.

**My check.** This is correct.
`count(W_j) = sum_t X_t` with `X_t = # {positions of read t whose window is
W_j} in [0,L]`; each read containing `W_j` contributes at least one
position, so `count(W_j) >= sum_t 1[read t contains W_j]`. The indicators
are functions of disjoint reads, hence independent, and
`P[read contains W_j] >= (19/20)^16`. Then
`q = 288441413567621167681/655360000000000000000 = 0.4401266686... > 43/100`,
`D(1/4 || 43/100) >= 7/100` (exact rational bound, checker `[A]`), and at
`n >= 4L(u+2) >= 68(u+2)` (`L >= 17`)
`7n/100 >= (u+7) ln 2` (boundary `L = 17, u = 3`: `23.8 >= 10 ln 2`).
The union over the 16 windows is `16 exp(-7n/100) <= 16 2^{-(u+7)} =
2^{-(u+3)}`.

**Finite check `[B]`.** At `L = 4`, `k = 2`, `S = AAAC`, over all `256`
DNA reads: the read law is normalised, `count(w) >= 1[read contains w]` for
every read and every anchor window, and `P[read contains W_j] >= (19/20)^k`
exactly. The all-`A` read (positive probability) contributes `L` positions
to `count(AA)`, so the position count is not a Bernoulli indicator; the
binomial Chernoff inequality itself is checked exactly at `n = 10`,
`q = 43/100`.

**Verdict: PASS.** The read-level reduction is valid and the exponent and
failure probability of Lemma 2.2 are correct as written.

## 3. Item 2 (audit R-AO1): the vote lemma

### 3.1 The FKG step is not established

The FKG step is `P[C and not corrupted at r] >= (19/20) P[C]`, which would
follow if `C = {located at i = p-x}` were decreasing in the corruption set.
It is not. Exact toy counterexample (`[C]`; binary alphabet, `Ahat` equal to
the `k` true anchor windows, read of length `L` starting at `x = 0`):
`S = AAAAC`, `p = 4`, `k = 3`, corruption set `T = {1,2}`. The read
`ACCAC` has hits `ACA` at `i = 4` and `CAA` at `i = 4`, so it is located at
`p`; after removing the corruption at position 1 the read `AACAC` has hits
at `i = 2` (`AAC`, `ACA`) and `i = 4` (`ACA`, `CAA`) and is skipped.
Exhaustive search over binary `S`, `L = 4..7`, `k <= 5`, all corruption
sets finds `164` such violations (checker `[C]`).

The FKG *conclusion* itself is not refuted: over binary `S`, `L = 4..8`,
`k <= 5`, all counter positions `r` and the literal corruption model (each
position corrupted with probability `1/20`), the minimum of
`P[not corrupted at r | C]` is `6878/6919 = 0.99407... >= 19/20`. That is
evidence only; it is not a proof, and the monotonicity hypothesis of FKG is
false.

### 3.2 The FKG-free bound is valid and sufficient at `L >= 400`

For a located read aligned at `p-x` (`C`), the vote position is corrupted
with probability `1/20` unconditionally, so
`E[# C reads with a corrupted aligned position] <= n/20` and
`E[G] >= E[C] - n/20` (no conditioning). With
`E[V] <= E[M] + n/20`, `E[C] >= n(p_loc - R)` and
`E[M] <= n(1 - p_loc)` this gives
`E[G] - E[V] >= n(2 p_loc - 1 - R - 1/10)`. At `R = 1/4` the margin is
`249617894973348173767/1310720000000000000000 = 0.1904433402... > 0`
(exact, `[A]`). Hoeffding on the independent `G_t - V_t in [-1,1]` gives
`Pr[majority fails at r] <= exp(-n margin^2/2)`; the union over the `L`
positions is `<= 2^{-(u+3)}` for `L >= 20` by the ratio argument of
Section 4, hence for the packet's `L >= 400`. The FKG-free margin is
positive for every `R < 0.440443...`, still well above `1/4`.

### 3.3 Residual

The lemma's *statement* still displayed `E[G] >= (19/20) E[C]`, the FKG
conclusion, under the label "proved here", while its proof said the step is
not established. Repaired on this branch: the display is now
`E[G] >= E[C] - n/20` with the FKG form marked as not established. A second
presentation point: Theorem 3 is stated for `L >= 17`, while the FKG-free
route proves it for `L >= 20`; the packet's slice is `L >= 400`, where all
these ranges hold, so the theorem statement is unchanged.

**Verdict: PASS with repair.** The FKG-free arithmetic is exact and it does
keep Theorem 3 at `L >= 400` with `C_0 <= 6 x 10^8`.

## 4. Item 3 (audit R-AO3): the Hoeffding-union ratio argument

With `m` the margin and `f(L,u) = L 2^{u+3} exp(-2L(u+2)m^2)` (the union
bound divided by `2^{-(u+3)}`, using `n = 4L(u+2)`):

* `d/dL ln f = 1/L - 2(u+2)m^2 <= 1/17 - 8m^2 < 0`;
* `d/du ln f = ln 2 - 2Lm^2 <= ln 2 - 34m^2 < 0`;
* for the FKG margin `m = 0.214432...`, `f(17,3) < 1` (exact log comparison
  `ln 17 + 6 ln 2 < 170 m^2`), so `f <= 1` for all `L >= 17, u >= 3`;
* for the FKG-free margin `m = 0.190443...`, `f(20,3) < 1`, so `f <= 1` for
  all `L >= 20, u >= 3`; in the range `17 <= L <= 19` it fails exactly on
  `{(17,3), (17,4), (18,3), (19,3)}` (`[D]`), consistent with the audit's
  "needed only for `17 <= L <= 19` at `u = 3,4`".

One cosmetic error: the first derivative is `d/dL`, not `d/d ln L`. The
actual `d/d ln L ln f = 1 - 2L(u+2)m^2` is also negative in range (checked
exactly), so the monotonicity conclusion is unaffected.

**Verdict: PASS.**

## 5. Item 4 (audit R-AO2): the `S_U` second-word step and the `L = 600` witness

### 5.1 The `L = 600` witness is proved

`S = A^300 C G A^298` (`L = 600`), `c* = C` at `p = 300`, and
`W_0 = C G A^14` is a truth window.

* `count(C G A^14) >= Bin(n, (19/20)^16)`; at `n = 2400(u+2)`,
  `2400 D(1/4||43/100) >= ln 2`, so it lies in `Ahat` except with
  probability `2^{-(u+2)}`.
* `mean(C A^15) = 1248931555845572395241/276480000000000000000 =
  4.517258...` exactly, and
  `2400 D(1/2400 || mean/600) = 14.235846... >= 14 ln 2` (exact rational
  bounds, `[F]`), so the `[0,L]` Chernoff bound gives membership in `Ahat`
  except with probability `2^{-(u+2)}`.
* `C A^15 != C G A^14`, and each has `C` exactly once, at offset `0`, so the
  offset map is not injective, the chain check fails and `ANCHOR` abstains,
  except with probability `2^{-(u+1)}`.

Every step is exact (`[E]`, `[F]`).

### 5.2 `S_U` is not proved, and the repair left one sentence

`S_U` (`L = 2000`, `T, C, G` at `0, 100, 300`): `C A^15 = W_0` is a truth
window, so it is in `Ahat` w.h.p. The exact mean of `C G A^14` is
`103408286333690108081/368640000000000000000 = 0.280513... > 1/4`, but the
valid `[0,L]` exponent is
`4L D(1/(4L) || mean/L) = 0.006894... < 5 ln 2 = (u+2) ln 2` at `u = 3`,
so that route does not prove `C G A^14 in Ahat`. The naive
`4L D(1/4 || mean) = 94.4505...` is exactly the invalid step (the position
count is not Bernoulli), which is why it looked proved.

The packet's Sections 4, 5, 8 and the ledger record this as open, but its
Section 0 still said:

> On both, two distinct words ... so the chain check fails and `ANCHOR`
> abstains (proved, with exact means and Chernoff exponents; ...)

i.e. it still claimed the `S_U` abstention as proved. Repaired on this
branch.

**Verdict: FAIL as repaired, repaired here.** The `L = 600` witness is
proved; the `S_U` threshold membership is open and is now claimed nowhere.

## 6. Item 5 (audit R-AO4): the `N_A` claim

`N_A` is the least `n` at which the length-blind `A` has supremum error
`<= delta` over all truths, so a bound needs every truth covered. After the
repairs, `(P-sound)` covers `{S notin SING} u {R(S) <= 1/4}` (Theorem 3)
and `(P-complete)` covers `H_SING16` at `L >= 400` (`[I-ANCHOR-C]`). The
remaining set `{S in SING \ H^(16) : R(S) > 1/4}` is nonempty and has no
wrong-output bound: `S_U` (`R = 241.503...`), the `L = 600` witness
(`5.687...`) and `A^399 C` (`47.473...`) are all `SING`, not in `H^(16)`,
with exact `R > 1/4` (`[E]`). Hence no `N_A <= 6 x 10^8 N*` follows, and
the packet says so ("does not give `N_A <= 6 x 10^8 N*`"; "no bound
`N_A <= 6 x 10^8 N*` follows"). The gap map records that the claim was
rejected, and no affirmative `N_A <= 6 x 10^8` sentence remains in the
packet, the audit or the gap map (`[G]`). The set is named in the packet
(Section 3) and, after a one-clause edit on this branch, in the gap map.

The `(P-sound)` clause with `C_0 <= 6 x 10^8` is claimed only on
`{S notin SING} u {R(S) <= 1/4}`, and the `C_0` arithmetic
(`4L(u+2) <= 6 x 10^8 N*`) is exact: `4(u+2) <= 6(u+ln L)` at the boundary
`u = 3, L = 2` is `20 <= 18 + 6 ln 2` (`[A]`).

**Verdict: PASS.**

## 7. Item 6: residual scan

Sentences in the packet, the audit and the gap map that still relied on a
refuted or unproved form after `821e0f83`:

| Location | Residual | Disposition |
|---|---|---|
| packet Section 0 | `S_U` abstention called proved ("On both ... proved") | **repaired**: `S_U` threshold step marked not proved |
| packet Section 0 | "the abstentions above are exact" (plural, including the unproved `S_U` and the MC `A^399 C`) | **repaired**: "the `L = 600` abstention above is exact" |
| packet Lemma 3.4 | display asserted `E[G] >= (19/20) E[C]` (FKG) as proved | **repaired**: display is the FKG-free bound, FKG form marked not established |
| gap map O5 | "`verify_506_x10_anchor_off_audit.py`, 277 checks" while the checker prints `282` | **repaired**: `282` |
| gap map O5 | the uncovered set not named | **repaired**: named `{S in SING \ H^(16) : R(S) > 1/4}` |
| packet Theorem 3 | stated for `L >= 17`; the FKG-free route gives `L >= 20` | noted, not changed: harmless at the slice `L >= 400` |
| packet Section 5 | margin positivity quoted at `R < 0.4757...` (FKG margin); the FKG-free threshold is `0.4404...` | noted, not changed: both exceed `1/4`, which is the value used |

The first five rows are the residual repairs applied on this branch; the
last two are notes, and they rest on the unproved (not refuted) FKG step
and do not affect any slice statement. No other sentence was found that
relies on a refuted form.

**Verdict: FAIL at `821e0f83`; PASS after the repairs on this branch.**

## 8. Finite verifier

`python3 docs/research/verify_506_x10_anchor_off_reaudit.py` (exact
`Fraction`/integer arithmetic, rational `atanh` log bounds, no floating
point in any decision, no randomness; 119 recorded checks):

* `[A]` channel and KL bounds, `p_loc` by the sentinel sum and by
  inclusion-exclusion at `L = 17, 25`, both margins and their roots, the
  `C_0` arithmetic.
* `[B]` the read-level Bernoulli reduction on a full toy read law.
* `[C]` the FKG monotonicity counterexample, the exhaustive toy search, the
  conditional-probability search, the FKG-free bound.
* `[D]` the ratio argument for both margins, including the exact failure
  set in `17 <= L <= 19`.
* `[E]` every named `R`, mean and count; class memberships; `R` unbounded.
* `[F]` the `L = 600` witness exponents against the `S_U` ones.
* `[G]` the text checks for the `N_A` claim, the named open set and the
  repaired sentences.

## 9. Honesty

**Proved here (my own arguments).** Section 2: the read-level reduction is
valid and the Lemma 2.2 exponent is correct. Section 3: the FKG monotonicity
is false in an exact toy, the FKG-free bound is valid and gives the margin
`0.190443...` and the union at `L >= 20`. Section 4: the ratio argument.
Section 5: the `L = 600` witness chain, and the failure of the valid
exponent on `S_U`. Section 6: the `N_A` verdict.

**Verified finite (exact, bounded; evidence for the displayed instances
only).** The exact values of `R`, means and counts; `p_loc`; the toy
enumerations; the exact failure set of the FKG-free union.

**Open.** The FKG conclusion `P[not corrupted at r | C] >= 19/20` (true in
every toy, unproved); the `S_U` second-word threshold step; the universal
`(P-sound)` on `SING \ H^(16)`; any bound on `R` over the chain-passing
class; `B > L`; composition into `X10'`. No general lower bound is claimed
and no milestone is completed.

**Imported audited.** As in the packet's Section 1 table, at their scopes.

## Ledger

- **Question.** Focused re-audit at exactly `eps = 1/20`, slice `B = L`,
  `L >= 400`, of the five repairs R-AO1--R-AO5 that
  [x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md) made to
  [x10-anchor-off-506.md](x10-anchor-off-506.md) and its gap-map entries:
  are the read-level Lemma 2.2 reduction, the FKG-free vote bound, the
  Hoeffding-union ratio argument, the `S_U`/`L = 600` split and the
  withdrawal of the `N_A` claim correct, and does nothing else still rely
  on a refuted form?
- **Result.** Items 1, 3, 5 PASS. Item 2 PASS with the statement repair
  (the FKG-free margin `0.190443...` keeps Theorem 3 at `L >= 400`). Item 4
  FAIL as repaired: the `L = 600` witness is proved exactly, but Section 0
  still claimed the `S_U` step; repaired. Item 6 FAIL at `821e0f83` on
  five residuals (two Section 0 sentences, the Lemma 3.4 display, the gap
  map's `277` for `282` and its unnamed uncovered set), all repaired here.
- **Epistemic class.** Independent re-audit (exact mathematics + exact
  finite verification); no Lean, no milestone completion, no general lower
  bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`;
  `L >= 400` for the slice statements; Definition P/V; the packet's imports
  at their audited scopes.
- **Evidence.** Sections 2--7; `verify_506_x10_anchor_off_reaudit.py` (119
  exact checks).
- **Failed approaches.** Using the position count as a Bernoulli variable in
  Lemma 2.2 and in the `S_U`/`L = 600` exponents; using the monotonicity of
  `C` for FKG; deriving `N_A` from `(P-complete)` on `H_SING16` plus
  `(P-sound)` on a subclass; reading a checker's recorded count from prose
  instead of running it.
- **Recommended next packet.** A concentration argument for the `S_U`
  16-mer position count (or a bound on the mislocated-read shift mass), a
  proof or a definitive refutation of the conditional `19/20` inequality,
  and the re-audit of the repaired `ANCHOR` Theorem A.
- **Branch and commit.** `research/506-s50-anchoroffreaudit-20261215`,
  based on `origin/research/506-s50-anchoroffaudit-20261215`
  (`821e0f83`); signed commits per `AGENTS.md`, pushed to `origin` by the
  ssh URL.
