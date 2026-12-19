# X10 O7 TQ audit: the marginal step is false and the general implication is refuted, but Theorem Q at the pair is not; the `L = 4` values reproduce and the box counts are repaired

Status: **independent audit; PASS with repairs R-O7TQ-4--R-O7TQ-8,
2026-12-19.** Session 50, 2026-12-19, branch
`research/506-s50-o7tqaudit-20261219`, based on
`origin/research/506-s50-o7tq-20261219` at `50c08377` with
`origin/optimal-noisy` merged in. It audits
[x10-o7-tq-506.md](x10-o7-tq-506.md) (packet verifier
[verify_506_x10_o7_tq.py](verify_506_x10_o7_tq.py), `94` exact checks) at
the scale of its own claims. It does **not** decide `(6.1)` at the pair, does
not close O7 (O7 stays **OPEN**, E27 keeps its label), proves no general
lower bound and claims no milestone completion. Exactly `epsilon = 1/20`;
no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Read first (only repaired forms are used): the scope lock; the O7 and E27
entries of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-quant-506.md](x10-o7-quant-506.md) with its review (R-O7Q-1--7);
[x10-o7-m0-506.md](x10-o7-m0-506.md) with its review (R-O7M0-1--7);
[x10-o7-w-506.md](x10-o7-w-506.md) with its review and the wfix review
(R-O7W-1--7, R-O7WF-1--3);
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) with its review
(R-O7SP-1--10); [x10-o7-anti7-506.md](x10-o7-anti7-506.md) with its review
(R-O7A7-1--14); [lemmaw-llt-506.md](lemmaw-llt-506.md),
[lemmaw-saddle-506.md](lemmaw-saddle-506.md),
[lemmaw-multi-506.md](lemmaw-multi-506.md),
[lemmaw-near-506.md](lemmaw-near-506.md) with their reviews.

The target's own repairs are R-O7TQ-1--3 (in its Section 6). The repairs of
this audit are numbered R-O7TQ-4--R-O7TQ-8 and are applied to the target
note on this branch.

## Summary of verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | The marginal claim: `Pr_S[I] <= 1/8` does not bound `Pr_S[J]` | **PASS** |
| 2 | The exact centred `K = 20` counterexample | **PASS with repairs** (R-O7TQ-7) |
| 3 | The `L = 4` pair values, the interval count and the box counts | **PASS with repairs** (R-O7TQ-4, R-O7TQ-5) |
| 4 | The consequence: M0-7 not established, M0-6 stands, `(M1) => (M0)` not proved | **PASS** |
| 5 | The narrowed Proposition 3.2 and the marginal bounds | **PASS with repairs** (R-O7TQ-8) |
| 6 | Scope | **PASS** |
| 7 | The verifier | **PASS with repairs** (R-O7TQ-4) |
| 8 | The gap-map update | **PASS with repairs** (AUDIT-STATUS) |

## 1. Item 1: the marginal claim -- PASS

The target claims that the step `mu_S(J) <= 1/8` in the displayed proof of
Theorem Q is false, because `J = I_w` is a marginal of the joint box event:
`mu_S(J) = Pr_S[A(w) in J] >= Pr_S[A in I]`, so `Pr_S[I] <= 1/8` gives only a
lower bound on `mu_S(J)`, never an upper bound. This is exactly right, and
`mu_x(J) = F_x(b) - F_x(a^-)` for `J = [a,b]`.

Checked against LLT-1 ([lemmaw-llt-506.md](lemmaw-llt-506.md) §0, imported
audited, R-LLT-1): LLT-1(i) goes from a box to a lower-orthant witness at
`(3/4,1/4)`; LLT-1(ii) goes from a lower-orthant witness at `(7/8,1/8)` to a
box. Neither direction gives an upper bound on a coordinate marginal. Even
in the lower-orthant form the implication is the wrong way:
`{A >= ell} subset {A(w) >= ell_w}`, hence
`mu_S([ell_w, inf)) >= Pr_S[A >= ell]`. The box normal form therefore does
not repair the step. The pair's structure could in principle, and that is the
open pair form (Section 4 of the target), not something LLT-1 supplies.

The audit verifier checks the exact two-endpoint inequality
`|mu_g(J)-mu_S(J)| <= 2 E[Psi]` for every interval at `L = 4`, `n = 1`, and
the `F(a^-)` display; it also records that the displayed `F(a)` form fails
(see item 5).

## 2. Item 2: the exact centred counterexample -- PASS with repairs

Reconstructed independently (audit verifier block [B]):

```
X = i with probability 7/80 for i = 1..10,   X = -77/2 with probability 1/8.
sum = 7/8 + 1/8 = 1,   E X = (7/80)(1+...+10) + (1/8)(-77/2) = 77/16 - 77/16 = 0.
```

Under `g`, the 20 coordinates are `(X,...,X)`; under `S` they are
`(X, X+1, ..., X+19)`; the box is `I = [-10,10]^20`, with `J = [-10,10]` at
coordinate 0. Exact values:

- `Pr_g[I] = Pr[X in [-10,10]] = 7/8` (the atom `-77/2` is outside);
- `Pr_S[I] = Pr[X in [-10,-9]] = 0 <= 1/8`, so `I` is a `(7/8,1/8)` witness;
- `mu_S(J) = Pr[X in [-10,10]] = 7/8 > 1/8` (coordinate 0 of `S` is `X`);
- `E[Psi_Z(|Z-Z'|)] = Psi_Z(0) = max(7/80, 1/8) = 1/8 < 3/8` for the identity
  coupling, and `>= 1/8` for every coupling since `Psi` is nondecreasing;
- for every `M > 1/8`, the same instance has `E[Psi] = 1/8 < M` and the
  witness, so no threshold above `1/8` is valid for general laws.

What the instance does and does not satisfy: it satisfies the numeric
hypothesis `E[Psi_Z(|Z-Z'|)] < 3/8` and the structural hypothesis that
`Z, Z'` are coupled scalar laws with `Psi_Z` the window mass of the first.
It does **not** satisfy the remaining hypothesis of Theorem Q as stated,
that `Z` is the pair's `Z` statistic under the two truths: it is not a pair
(the target says so itself in Section 3.2). So it refutes the general
implication used by the proof, not Theorem Q at the pair. Two further
toy-specific points: the box centre is `E_g[A(w)] = 0`, while at the pair
`(6.1)` centres the box at `p_g(w)` (a positive word probability) and
`E_g[F_w] = phi_g(w) = p_g(w) - near bias` is not `p_g(w)` (LLT-3); and the
toy's `Z` law is not the pair's lattice law. R-O7TQ-7 narrows the wording
accordingly: the general implication is refuted; Theorem Q at the pair is
open.

## 3. Item 3: the `L = 4` pair values and the box counts -- PASS with repairs

All pins were recomputed exactly by the audit verifier (no shared code):

| Quantity | Packet value | Recomputed |
|---|---|---|
| `Psi(0) = pmax` | `768569/1440000` | same (`> 3/8`, so `E[Psi] > 3/8` for every coupling) |
| monotone `E|Z-Z'|` | `6932161271/92420550000` | same, and equal to the CDF integral `int |F-G|`, so the monotone coupling is optimal for `|.|` |
| monotone `E[Psi]`, `n = 1` | `1944124937837/3456000000000` | same |
| `sup_t |F_g-F_S|` | `931/12500` | same (`<= E[Psi]`) |
| monotone `E[Psi]`, `n = 2` | `971101150945441993343819/2239488000000000000000000` | same (`0.4336...`) |
| monotone `E[Psi]`, `n = 3` | `54367600071328151834529491914900981/143327232000000000000000000000000000` | same (`0.3793...`) |
| min `mu_S` over intervals with `mu_g >= 7/8` | `2252471/2400000` | same, over `3` distinct interval events |

Two counts are wrong as stated.

- **Interval count (R-O7TQ-5).** The note says "8 intervals". The packet
  verifier uses `ext = [min-1] + atoms + [max+1]`; the eight endpoint pairs
  represent only `3` distinct interval events (the sentinels duplicate the
  extreme intervals). The minimum `2252471/2400000` is unaffected.
- **Box counts (R-O7TQ-4).** The packet verifier's `[C]` did not enumerate
  the `(6.1)` family. Its coordinate list `windows(g, L)` contained the
  whole genome `g` as a seventh coordinate, and `hamming` truncates it to
  `A^L`, so it duplicates `A^L`. Its candidate intervals were centred at
  `phi_g(w) = E_g[F_w]` instead of `p_g(w) = D_w(g)/|g|`, so it counted
  intervals whose upper side lies below `p_g`, which cannot occur in
  `[p_g(w)-tau_w, p_g(w)+tau_w]` with `tau_w >= 0` (the upper side is inert
  since `A <= eta_L < 1/m <= p_g(w)`). Over the actual family (six distinct
  coordinates, all lower orthants) the exact exhaustive counts are `2`
  boxes at `n = 1` and `5` at `n = 2`, with minima
  `4390259/5400000 = 0.813...` and
  `12697791279209/14580000000000 = 0.870...`; the earlier `9`, `389` and
  `2252471/2400000`, `6992651881303/8640000000000` are the phi-centred
  seven-coordinate numbers. The conclusion "no box witness at `n = 1, 2`"
  is unchanged, in the stronger correct family. The joint support sizes
  `81`, `2965` are unaffected (the duplicate coordinate is determined by the
  others).

At `n = 2` the count uses the exact monotone pruning (`Pr_g` of a box is at
most the partial `Pr_g`); at `n = 1` the audit verifier also cross-checks the
pruned count against an unpruned enumeration.

## 4. Item 4: the consequence -- PASS

- **Corollary M0-7 is not established.** Its proof
  ([x10-o7-m0-506.md](x10-o7-m0-506.md) line 276) is Theorem M0-6 plus
  Theorem Q plus Lemma 3 (sparse). Theorem Q at the pair is not established,
  so the corollary is not. The target labels it "not established", and adds
  that `(6.1)` on `[40000,46000]` is open, not refuted. Correct.
- **Theorem M0-6's computation stands.** It is an exact certificate
  `E[Psi] < 3/8` at `w = A^L` for every `L in [40000,46000]` from Lemma QC,
  `(JATOM)` and Lemmas M0-1--M0-5; it does not use Theorem Q. The m0 audit's
  R-O7M0-4 constant repair is in force. Correct.
- **`(M1) => (M0)` is not proved.** `(M0)` is `(6.1)` false at an inert-upper
  pair (Lemma 3); the only merged route from `(M1) = E[Psi] < 3/8` is
  Theorem Q. Correct.
- **The m0 audit's caveat is resolved consistently.** That audit
  ([x10-o7-m0-506-review.md](x10-o7-m0-506-review.md) lines 193-200) already
  said the marginal step "deserves a separate spot re-audit before
  `(M1) => (M0)` is treated as independently certified"; this packet is that
  re-audit. The m0 note itself still asserts the decision (Section 0,
  Corollary M0-7, Section 4, ledger), and the `o7m0` gap-map paragraph still
  displays it; the target note and the new AUDIT-STATUS are the withdrawal.
  A follow-up repair of the m0 note is recommended.

## 5. Item 5: the narrowed Proposition 3.2 and the marginal bounds -- PASS with repairs

- **Proposition 3.1** is correct: from `Pr_g[I] >= 7/8`,
  `mu_g(J_w) >= 7/8`; and steps 5--7 give
  `|mu_g(J_w)-mu_S(J_w)| <= 2q`, hence `mu_S(J_w) >= 7/8 - 2q`. No upper
  bound on `mu_S(J_w)` follows, and the note says so. The audit verifier
  checks both inequalities for every interval at `L = 4`, `n = 1`.
- **Step 5's display (R-O7TQ-6).** The row
  `|mu_g(J)-mu_S(J)| <= |F_g(a)-F_S(a)| + |F_g(b)-F_S(b)|` is exact with
  `F_x(a^-)`; with `F_x(a)` it fails at the single-point interval `[1,1]` at
  `L = 4`, `n = 1` (audit verifier [A]). The final bound with
  `2 sup_t |F_g-F_S|` is exact for every interval. The target now records
  the `F(a^-)` form.
- **Proposition 3.2 (R-O7TQ-8).** The previous wording ("there is a
  coordinate `w` of a box `I` with `mu_S(I_w) <= 1/8`") did not say that `I`
  is the box excluded in the conclusion. On the literal reading it is false,
  already in the Section 3.2 toy: a box has both probabilities while another
  coordinate interval has `mu_S = 0`. The repaired statement excludes only
  the same box with some coordinate `mu_S <= 1/8`, which is exactly what
  steps 1, 2, 4--7 prove, and it is explicitly not usable at the pair.

## 6. Item 6: scope -- PASS

- O7 stays **OPEN**, E27 keeps its label, no leaf is upgraded, milestone 2
  is not claimed complete (stated in the target's Status, Section 4 and
  ledger).
- Exactly `epsilon = 1/20` throughout; no other noise rate is considered.
- No new axiom, `sorry` or `admit` (the packet is a Markdown note plus a
  Python verifier; no Lean file is touched).
- No merged statement is silently changed: the target names Theorem Q of
  the quant note and Corollary M0-7 of the m0 note, and says which is
  refuted (the general implication) and which is withdrawn (M0-7).
- No claim removed by an earlier audit is reintroduced: Theorem P stays
  conditional (R-O7W-2), the circulant reduction stays withdrawn
  (R-O7W-6), `(JATOM)` is used at its audited scope (R-O7SP-3/R-O7W-7),
  `(H-cov)` is not used, and the exact range `[4,464] u [466,600]` and the
  failure at `465` are untouched.

## 7. Item 7: the verifier -- PASS with repairs

[Rerun] `python3 docs/research/verify_506_x10_o7_tq.py` gives
`OK (94 exact checks)` in about 2.5 s, and the same under
`ulimit -v 150000` (so also under the packet's 1.5 GB limit). Its checks are
exact `Fraction`/integer computations, fatal, deterministic, with no
floating point in any decision and no substring tests.

[Defects repaired, R-O7TQ-4] The `[C]` family was wrong (item 3), the `[B]`
docstring described a different toy (`mu_S = 1/2`, `E[Psi] = 5/16`,
two coordinates) than the code (`7/8`, `1/8`, `K = 20`), and the `[B]`
marginals were read off `TOY_X` instead of the two joint laws. All three are
repaired in place; the check count stays `94`.

[Mutation test] I tried 19 further mutations of copies of it, each present
exactly once, beyond its built-in seven. Killed (`12`): adding the
whole-genome coordinate back; the centre back to `phi_g`; halving the box
pruning threshold; the half-open `Psi` convention; swapping the
monotone-coupling marginals; `19/20 -> 18/20`; `1/60 -> 1/59`; the far
truncation `k <= K -> k < K`; the `Z` exponent `k-K-1 -> k-K`; the `n`-fold
convolution sum -> max; the `[D]` M5 threshold `1/2 -> 3/4`; box membership
interval -> upper bound only. Survived (`7`), all weakened pins with slack,
not wrong code: `pmax > 3/8 -> > 1/2` (the value is `0.5337...`),
`E == 1/8 -> <= 1/4`, `l1 > 1/8 -> > 1/4` (the value is `0.813...`),
`N1 == 81 -> >= 81`, `mu_g == 7/8 -> >= 3/4`, the CDF-gap pin weakened, and
the `E|Z-Z'|` pin weakened to `>= 0`. So the verifier is non-vacuous on its
code and pins, but individual pins have margins; the exact values are
pinned by exact arithmetic, and the independent audit verifier re-derives
them.

[Independent verifier] `verify_506_x10_o7_tq_audit.py`: `OK (124 exact
checks)`, standard library only, integers and `Fraction`s only, no
randomness, no floating point in any decision, no code shared with any other
506 verifier, about 14 s, and it runs under `ulimit -v 150000`.

## 8. Item 8: the gap-map update -- PASS with repairs

The `o7tq` paragraph is labelled "unaudited" and upgrades no label; it
states correctly that the marginal step is decided negatively, that the
pair form stays OPEN, that Corollary M0-7 is not established, and that O7
stays OPEN with E27 keeping its label. Its counts `9`, `389` are the wrong
family (item 3, repaired by the AUDIT-STATUS), and "Theorem Q is false as a
general statement" is the wording narrowed by R-O7TQ-7. The AUDIT-STATUS
added below it records the verdict and the withdrawal of the
`[40000,46000]` decision.

## Repairs (R-O7TQ-n)

The target's own repairs are R-O7TQ-1--3 (target Section 6); the repairs of
this audit are the following, applied to the target note on this branch.

**R-O7TQ-4 (dated 2026-12-19, audit).** Block `[C]` of
[verify_506_x10_o7_tq.py](verify_506_x10_o7_tq.py) did not enumerate the
`(6.1)` family: `windows(g, L)` included the whole genome as an extra
coordinate (a duplicate of `A^L` under `hamming`), and the intervals were
centred at `phi_g(w) = E_g[F_w]` instead of `p_g(w) = D_w(g)/|g|`, admitting
two-sided intervals whose upper side is below `p_g`. Repaired in the
verifier (distinct windows, centre `p_g`, unbounded upper side generated),
with the pins recounted to `2`, `5` boxes and minima `4390259/5400000`,
`12697791279209/14580000000000`. The no-witness conclusion is unchanged.

**R-O7TQ-5 (dated 2026-12-19, audit).** The `n = 1` count `8` is the number
of endpoint pairs in the verifier's extended convention, not of distinct
interval events (`3`); the minimum is unchanged.

**R-O7TQ-6 (dated 2026-12-19, audit).** In the proof table of Theorem Q,
step 5 uses `F_x(a^-)`; the displayed `F_x(a)` form fails at `[1,1]` at
`L = 4`, `n = 1`. The final `2 sup_t |F_g-F_S|` bound is exact.

**R-O7TQ-7 (dated 2026-12-19, audit).** "Theorem Q is false as a general
statement" is narrowed to "the general implication for arbitrary coupled
scalar laws `Z, Z'` with `E[Psi_Z(|Z-Z'|)] < 3/8` is false". The toy is not
a pair (its centre is `E_g[A(w)] = 0`, not the `(6.1)` centre `p_g(w)`, and
its law is not the pair's lattice law), so Theorem Q at the pair is not
refuted and stays open. The m0 note is a second downstream document; it
still displays Corollary M0-7 and is corrected only by the target note and
the gap-map AUDIT-STATUS until a follow-up packet repairs it.

**R-O7TQ-8 (dated 2026-12-19, audit).** Proposition 3.2 is restated so that
the box with `mu_S(I_w) <= 1/8` is the same box excluded in the conclusion.
The previous wording was ambiguous and, on the literal reading, false in the
toy instance.

## Independent verification

- `python3 docs/research/verify_506_x10_o7_tq_audit.py`:
  `OK (124 exact checks)`, about 14 s, under `ulimit -v 150000`.
- `python3 docs/research/verify_506_x10_o7_tq.py`:
  `OK (94 exact checks)`, about 2.5 s, under `ulimit -v 150000`.
- `python3 docs/research/verify_506_m2_gap_map.py`: OK after the AUDIT-STATUS.
- `python3 scripts/check-research-docs.py`: passes.

## Scope

Exactly `epsilon = 1/20` throughout. No new axiom, `sorry` or `admit`. No
claim removed by an earlier audit is reintroduced. O7 stays **OPEN**; E27
keeps its label; no leaf upgraded; milestone 2 not claimed complete.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O7TQ-4--R-O7TQ-8** (applied on this audit branch); every packet item passes after the repairs; O7 stays **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`.
