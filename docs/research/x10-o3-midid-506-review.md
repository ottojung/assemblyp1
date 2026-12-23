# Independent audit of x10-o3-midid-506.md (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-23, PASS with repairs R-O3MI-1 to
R-O3MI-4.** The audited target is [x10-o3-midid-506.md](x10-o3-midid-506.md)
and [verify_506_x10_o3_midid.py](verify_506_x10_o3_midid.py) on branch
`origin/research/506-s50-o3midid-20261223` at
`b47332af95356d86497579a38f2aa447ef55bbae` (the note content is commit
`078d8586`; `b47332af` merges `origin/optimal-noisy` into it). This audit is
carried on `research/506-s50-o3mididaudit-20261223`. I did not write the
target packet. I checked it from scratch: the algebraic re-derivations, the
verdicts and the audit verifier below are my own.

Documents read before starting, in their repaired/audited forms: the scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
O3/E16 entry of [m2-gap-map-506.md](m2-gap-map-506.md) (with its
AUDIT-STATUS lines); [x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md)
and [x10-o3-frontperiod-506-review.md](x10-o3-frontperiod-506-review.md)
(R-O3FP-1..2); [x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) and
[x10-o3-kuniform-506-review.md](x10-o3-kuniform-506-review.md)
(R-O3KU-1..3); [x10-o3-middle-506.md](x10-o3-middle-506.md) and
[x10-o3-middle-506-review.md](x10-o3-middle-506-review.md) (R-O3MD-1..3);
[x10-o3-period-506.md](x10-o3-period-506.md) and
[x10-o3-period-506-review.md](x10-o3-period-506-review.md) (R-O3PR-1..4,
R-O3PD-1..2). I also read the target note and verifier in full.

Scope lock (recalled): #506 milestone 2, exactly `eps = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`.

## Commands run

- `python3 docs/research/verify_506_x10_o3_midid.py` -> `OK 165985 checks`,
  `4.1`-`5.6` s, peak `11.7`-`12.3` MB.
- `python3 docs/research/verify_506_x10_o3_midid.py --mutate` -> `mutations
  caught 8/8`.
- `python3 docs/research/verify_506_x10_o3_midid_audit.py` -> `OK 521899
  checks in 8.6 s, peak 12.0 MB` (my independent audit verifier, written from
  scratch, no code shared with the packet verifier; own bit-rotation pair
  counter cross-checked against a naive loop, own exact span solver over Q).
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1755 gap-map
  checks passed`.
- `python3 scripts/check-research-docs.py` -> `research documentation
  integrity checks passed`.
- `git merge-tree --write-tree origin/optimal-noisy HEAD` -> the tree of
  `HEAD`, exit `0` (clean; `origin/optimal-noisy` is an ancestor of the
  branch, so this would be a fast-forward). No merge into `optimal-noisy` is
  performed.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem MID-ID: the middle-range identity for `E_s`, `s in [k-q,k-1]`, at the `E-ID-BAND` boundary (the case split `G-s-q in [A-q+1,A]` and the partial-correlation display of `M_j`) | **PASS** (re-derived line by line; no repair) |
| 2 | The claimed bound `S0 <= k-q+g_2-2` or `S0 <= k-1` is correctly proved, or the partial result is honestly stated with exactly what is missing | **PASS with repairs R-O3MI-1, R-O3MI-2, R-O3MI-3** (both bounds are stated OPEN; only implications are claimed; the conjecture ranges and two expository sentences are repaired) |
| 3 | No `c = 2` closure claimed; no `c = 3` started; no refuted claim retried | **PASS** |
| 4 | O3/E16 remains OPEN; exactly `epsilon = 1/20`; no new axiom/sorry/admit | **PASS** |
| 5 | Verifier: pinned/non-vacuous checks confirmed; a small independent audit verifier provided | **PASS with repair R-O3MI-4** (all pins reproduced; the latent `None` filtering in the lag maximum is made fatal) |

## 1. Item 1: Theorem MID-ID re-derived

Setting of the target: `d = q`, `m = G+q`, `G = rho (mod q)`, `p` binary
`q`-periodic, `A = G-k`, `e_x = z_x - P_x` on `[0,G)` with `e_x = f_x` for
`x < A` and `e_x = h_x` for `A <= x < G` (Lemma E-FIX instance reading,
audited), and the audited Lemma E-ID-BAND (R-O3PD)

```
E_s = B_s + C2_s + C3_s,
B_s = sum_{x<G-s-q} e_x e_{x+s+q} - sum_{x<G-s} e_x e_{x+s},
C2_s = sum_{j<q} Delta_j e_{s+j},
C3_s = -sum_{j<q} Delta_j e_{G-s-q+j}.
```

Take `s = k-r`, `1 <= r <= q`, so `s+q+k = 2k+q-r <= G-1` in the stated
regime `G >= 2k+q`: `E_s = L_s` and E-ID-BAND applies (`0 <= s <= G-q`).
The boundary index is `G-s-q = A+r-q`, i.e. `A+r-q in [A-q+1, A]`.

I re-did every step of Sec. 2.2:

- (a) `S1 = sum_{x<A+r-q} e_x e_{x+k-r+q}`. The first factor is `f_x`
  (`x < A+r-q <= A`). The second index `y = x+k-r+q` is `< A` exactly for
  `x < A-k+r-q = G-2k+r-q >= 0` (this is where `G >= 2k+q` is used) and
  `>= A` after that, so
  `S1 = sum_{x<A-k+r-q} f_x f_{x+k-r+q} + sum_{x=A-k+r-q}^{A+r-q-1} f_x h_{x+k-r+q}`,
  the second range of length `k` and with `y <= A+k-1 = G-1`.
- (b) `S2 = sum_{x<A+r} e_x e_{x+k-r}` splits at `x = A` (first factor) and
  at `x = A-k+r` (second factor):
  `S2 = sum_{x<A-k+r} f_x f_{x+k-r} + sum_{x=A-k+r}^{A-1} f_x h_{x+k-r} + sum_{x=A}^{A+r-1} h_x h_{x+k-r}`.
- (c) the `f f` difference is `-sum_{x=A-k+r-q}^{A-k+r-1} f_x f_{x+k-r}`,
  a full `q`-window of a `q`-periodic summand, i.e. `-Phi(k-r)`.
- (d) shifting the `f h` sum of (a) by `x' = x+q` gives
  `sum_{x'=A-k+r}^{A+r-1} f_{x'} h_{x'+k-r}`, so `S1 - S2` contributes
  `sum_{x=A}^{A+r-1} f_x h_{x+k-r}`.
- (e) the `h h` contribution is `-sum_{x=A}^{A+r-1} h_x h_{x+k-r}`.
- (f) `h_x - f_x = -(p_{x+k} - p_{x+k-rho}) = -Delta_{x+k-rho}`, hence
  `B_s = -Phi(k-r) + sum_{x=A}^{A+r-1} Delta_{x+k-rho} h_{x+k-r}`; with
  `x = A+u` and `G = rho (mod q)` the indices are `Delta_u` and
  `h_{rho-r+u}`.
- (g) `s+j = k-r+j <= k-1 < A`, so `C2_s = C(k-r)`.
- (h) in `C3_s`, `A+r-q+j < A` for `j < q-r` (where `e = f`) and lies in
  `[A, A+r)` for `j >= q-r` (where `e = h`); modulo `q`,
  `A+r-q+j = rho+r+j-k`.

This is exactly the displayed identity of Theorem MID-ID. The derivations of
Corollary BLOCK-SUM also check term by term: `sum_r Phi(k-r) = sum_t Phi(t)
= (sum_c f_c)^2 = 0` and `sum_r C(k-r) = (sum_c Delta_c)(sum_c f_c) = 0`;
`sum_{r=u+1}^q h_{rho-r+u} = -H_u` because the two index sets
`{rho-1,...,rho-q+u}` and `{rho,...,rho+u-1}` are complementary full periods;
`sum_{t=1}^{q-j-1} f_{rho-k-t} = -Pf_{j+1}`; and
`sum_{j>=q-r} h_{rho+r+j-k}` with `u = r+j-q` gives
`sum_u h_{rho-k+u} (-Pd_u)`, whose sign flips back in the final formula.

Independent verification (my own engine, not the packet's): Theorem MID-ID
holds at the packet family `126000` checks (`73164` with `E_s != 0`), at a
wider family `q <= 8`, `k <= 4q`, all `p`, all `r`, `G >= 2k+2q`
(`582216` checks, `356676` nontrivial), and at the exact boundary hypothesis
`G >= 2k+q` for `q <= 8` (`336456` checks, `206436` nontrivial). No failure.
No repair is needed for this item.

## 2. Item 2: the `S0` bounds and what is missing

The note does **not** claim `S0 <= k-q+g_2-2` or `S0 <= k-1`: both are listed
OPEN (verdict rows 11-12), and `S0 <= k-1` is claimed only as the implication
from MID-HALF (Proposition MID-HALF-S0) or from MID-LOCUS (Proposition
MID-LOCUS-S0). I re-derived both implications: a non-union primitive word
has a nonzero front form in `[1,q]` by FRONT-ZERO (`k >= 2q+1`); a union word
has `cut_k != 0` (for `p in U` and `q ∤ k`, `cut_k = 0` would force
`minperiod(p) | gcd(q,k) < q`), so a nonzero `M_j`, `j <= q-1`, follows from
MID-HALF or MID-LOCUS. Both proofs are correct.

The `rho = 0` mechanism is honestly recorded as vacuous: Proposition
RHO0-LAG is sound (Phi is `g_2`-periodic and one period sums to zero, so a
run of `g_2-1` zeros forces `Phi = 0`, contradicting `Phi(0) = cut_k != 0`),
and Lemma RHO0-UNION proves that no primitive union word exists at `rho = 0`
when `q ∤ k`. So it proves no instance of the general bound. The exact data
(`q = 12`: census `100` span words, `24` primitive, per pair; the block sum
`cut_k/2` on the span at `400` words; first-nonzero lag maximum
`g_2-2 = (2,4,4,2)`) are labelled COMPUTED exact, not theorems, and I
reproduced all of them with my own span solver. MID-HALF itself I checked on
the span for `q <= 7`, every `rho`, `k in [2q+1,3q]` (`3098` span tests, no
failure) and MID-LOCUS at `q <= 6`, every `k in [q,3q]` (`200` cases, `2336`
zero words, no counterexample) and at `q = 7` in a scratch scan (`18432`
cases together with `q = 6`, no counterexample); these are finite evidence
only.

Three defects of statement hygiene are repaired:

- **R-O3MI-1.** Conjectures MID-HALF and MID-LOCUS were quantified over
  `k >= 1`, but `M_j = L_{k-q+j}` has a negative lag for `j < q-k+1` when
  `k < q`, so the block is not defined there. Both are now stated for
  `k >= 2q+1` (the range used by both propositions and covered by Blocks
  D/E); the same restriction is recorded in the proof of MID-HALF-S0 ("for
  all `q, rho` and `k >= 2q+1`"). No mathematical claim is changed, and the
  extended MID-LOCUS scan found no counterexample already for every
  `k >= q` at `q <= 6`, so the restriction is conservative.
- **R-O3MI-2.** In Sec. 4.2, `sum_{t<g_2} Phi(t) = (sum_{c<g_2} f_c)^2 = 0`
  is not the correct identity: `sum_{t<g} Phi(t) = (q/g)(sum_{c<g} f_c)^2`
  for `g`-periodic `f` (the packet's formula is right only at `g = q`). The
  conclusion `= 0` is unchanged, because `sum_c f_c = 0` forces the period
  sum `sum_{c<g_2} f_c` to vanish; the display is corrected and the audit
  verifier checks the general formula on synthetic `g`-periodic sequences
  (`8348` checks).
- **R-O3MI-3.** The Sec. 5.1 remark "`Delta` is not `g_1`-periodic: `x^rho-1`
  does not vanish on `H_2`" and the Sec. 6.2.4 "`Delta` is not periodic on
  the span" are overstatements: at `(q,k) = (12,30)`, `64` of the `100`
  span words have `Delta` `g_1`-periodic and `16` have it `g_2`-periodic
  (pinned in the audit verifier). Both sentences now say `Delta` need not be
  periodic on the span, with the `p in V_{g_2}` example. No label changes.

The sharper target `S0 <= k-q+g_2-2` stays OPEN with exactly the stated
missing input: a proof that a `g_2-1` zero run inside the middle block forces
the whole block to vanish (MID-HALF plus a zero-window step), which the note
does not have. The plain block sum is not always nonzero as a form (it is
identically zero at `rho = 0`), so the span hypothesis is essential; the
note says this.

## 3. Item 3: no closure, no `c = 3`, no retried claim

The note states "`c = 2` not closed here; `c = 3` NOT STARTED" in the header
and keeps the middle window `(G-2q+1)/2 < k < (G+2q-1)/2` OPEN. The refuted
routes are recorded and unused: `LIMIT-FORCE(1)` (false, R-O3RZ-1),
unrestricted periodicity (only the restricted PERIOD `s >= k` is used),
rotation closure (refuted at `q = 6`) and the `q-1` route (R-O3KU); `LIMIT-Z`
is not assumed. The new failed routes (`F_2` union test, plain block sum,
`W`-only route, `rho = 0` extension) are recorded. The note does not retry
any of them.

## 4. Item 4: scope and labels

`O3` stays **OPEN** and `E16` stays **OPEN** in the note's header, verdict
table, Sec. 7 and ledger; no leaf is upgraded and milestone 2 is not claimed
complete. Only `epsilon = 1/20` appears. The branch adds only two research
documents, one gap-map NOTE and one standard-library Python verifier (the
diff against `origin/optimal-noisy` is exactly those three files): no Lean
file, no `axiom`, `sorry` or `admit`, no general lower bound, no other noise
rate.

## 5. Item 5: the verifiers

Packet verifier rerun: default `OK 165985 checks` in `4.1`-`5.6` s, `11.7`-
`12.3` MB peak; `--mutate` `8/8`. Every published pin is compared through
`check` (a failure raises and exits nonzero): `A 126000`, `B 19440`,
`C 19440`, `D_census`, `D_ident 400`, `D_maxlag`, `E (30,66)`,
`D_offspan (-1,6)`; the `F_2` union mutation, the `cut_k` mutation, the lag
and locus mutations are all caught, so the blocks are non-vacuous. I also
cross-checked the packet's big-integer pair counter against its own naive
loop on `870` random words (no mismatch), and every pin against my own
engine (Secs. 1-2 above and the audit verifier).

**R-O3MI-4.** In Block D, `worst = max(l for l in lags if l is not None)`
silently dropped a primitive span word whose middle block vanished
completely. It cannot happen at the pinned pairs (MID-HALF gives a nonzero
block sum, as `cut_k != 0`), but the filter hides exactly the case the lag
pin is meant to exclude. It is now `max(lags)`, which is fatal on a `None`;
the pin and the check count are unchanged.

The independent audit verifier `verify_506_x10_o3_midid_audit.py` (stdlib
only, exact integers, no randomness, no floating point, no code shared with
the packet verifier; own bit-rotation/popcount pair counter cross-checked
against a naive loop on all `8188` binary words of length `2..12`, own exact
span solver) prints `OK 521899 checks in 8.6 s, peak 12.0 MB` and pins:
`A 126000` (`73164` nontrivial), `B 336456` (`206436` nontrivial, boundary
`G >= 2k+q`), `C 19440` (`9508` nontrivial) and `C_rho0 19440`,
`D_census ((2,30,100,24),...)`, `D_ident 400`, `D_lag (2,4,4,2)`,
`D_none 0`, `D_delta ((64,16),(16,64),(16,64),(64,16))`,
`D_offspan (-1,6)`, `D_wshare (-2,-1)` (the `W`-only witness), `F 1782`
and `F_alg 8348` (the repaired period-sum identity), `G (30,66)` (the
packet's zero-set family) and `G_ext (200,2336)` (the same zero set at every
`k in [q,3q]`, both orbit cases included). It runs in about `9` s at about
`12` MB, far inside the `20` min and `1.5` GB limits. Deliberate mutations of
the `Delta h` sign, the `f`/`h` swap, the dropped `h Pd` term, the `Phi`
shift, the lag pin, the period factor and the locus `g_2` are all caught.

## 6. Repairs made

- **R-O3MI-1 (2026-12-23, statement precision,
  [x10-o3-midid-506.md](x10-o3-midid-506.md) Secs. 5.2-5.3):** Conjectures
  MID-HALF and MID-LOCUS and the hypothesis of MID-HALF-S0 are restricted to
  `k >= 2q+1`, the range where every `M_j = L_{k-q+j}` is defined and the
  range in which they are used and tested. No claim changed.
- **R-O3MI-2 (2026-12-23, expository,
  [x10-o3-midid-506.md](x10-o3-midid-506.md) Sec. 4.2):** the period-sum
  display is corrected to `(q/g_2)(sum_{c<g_2} f_c)^2`; it still vanishes.
- **R-O3MI-3 (2026-12-23, expository,
  [x10-o3-midid-506.md](x10-o3-midid-506.md) Secs. 5.1 and 6.2.4):**
  "`Delta` is not periodic on the span" is weakened to "need not be", with
  the exact `q = 12` census.
- **R-O3MI-4 (2026-12-23, verifier,
  [verify_506_x10_o3_midid.py](verify_506_x10_o3_midid.py) Block D):** the
  `if l is not None` filter is removed from the lag maximum, so a vanished
  primitive middle block is fatal instead of silently ignored. Pin and check
  count unchanged.

## 7. Residual risk / not claimed

- MID-HALF and MID-LOCUS remain CONJECTURES; `S0 <= k-q+g_2-2` and
  `S0 <= k-1` remain OPEN. Nothing here closes the middle window, `E-FORCE`,
  `ROT-CLS-(1)` or `c = 2`, and `c = 3` is not started.
- The exact data are complete only for their stated ranges; they are not
  proofs. My wider scans are finite evidence only.
- `LIMIT-Z` is not used by the target (its status is not reopened here).
- O3/E16 remain OPEN. No leaf upgraded. Milestone 2 is not complete.
- No Lean, no axiom/sorry/admit, no general lower bound, no other noise
  rate.

## 8. Ledger

**Question.** Audit the O3/E16 packet `x10-o3-midid-506.md`: the middle-range
identity for `E_s` at the `E-ID-BAND` boundary, the block sum, the `rho = 0`
mechanism and the span conjectures that would give `S0 <= k-1`.

**Result.** PASS with repairs R-O3MI-1..4. Theorem MID-ID, Corollary
BLOCK-SUM, Proposition RHO0-MID, Lemma ZERO-WINDOW, Proposition RHO0-LAG,
Lemma RHO0-UNION, Lemma SPAN-STRUCT and the two implications are correct;
MID-HALF/MID-LOCUS stay CONJECTURES; both `S0` bounds stay OPEN.

**Epistemic class.** Analytical audit of proofs, exact finite computations,
and an independent exact verifier. Not a proof of any open statement.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `d = q`; binary
alphabet; `G = rho (mod q)`; `G >= 2k+q` for MID-ID; exact arithmetic.

**Evidence.** This review's re-derivation; the packet verifier (`165985`
checks, `8/8`); the independent audit verifier (`521899` checks, `12.0` MB);
the wider MID-ID families (`582216` and `336456` checks); the MID-LOCUS
extension (`200` cases in the verifier, `18432` in a scratch scan).

**Failed approaches.** None retried; the note's recorded failures are
unchanged and unused.

**Recommended next packet.** A proof of MID-HALF on the span (equivalently,
non-vanishing of `sum_{u<q} Delta_u (Pf_{u+1} - H_u) + sum_{u<q}
h_{rho-k+u} Pd_u - cut_k/2` for `p in V_{g_1}+V_{g_2}`), or a proof that a
`g_2-1` zero run forces the whole block to vanish; only then revisit the
middle window.

**Branch and commit.** `research/506-s50-o3mididaudit-20261223`, based on
`origin/research/506-s50-o3midid-20261223` (which contains
`origin/optimal-noisy`); the review, the audit verifier and the repairs are
committed there; see the branch tip.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3MI-1..4 (MID-ID, BLOCK-SUM, RHO0-MID and the conditional S0 implications independently re-derived and reproduced; conjectures restricted to their defined range; period-sum display corrected; Delta remark weakened; lag-maximum filter made fatal; O3/E16 remain OPEN).**
