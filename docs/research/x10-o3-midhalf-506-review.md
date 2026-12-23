# Independent audit: x10-o3-midhalf-506 (O3 `c = 2` at `d = q`: MID-HALF on the union span, `S0 <= k-1`)

Status: **independent audit, 2026-12-23, PASS with repairs R-O3MH-1 to
R-O3MH-3.** The audited target is [x10-o3-midhalf-506.md](x10-o3-midhalf-506.md)
and [verify_506_x10_o3_midhalf.py](verify_506_x10_o3_midhalf.py) on branch
`origin/research/506-s50-o3midhalf-20261223` at
`4096ad44b414396bd15c38f08d3ecbbf3ceb7f3d`. This audit is carried on
`research/506-s50-o3midhalfaudit-20261223`, based on the target branch with
`origin/optimal-noisy` merged in (already an ancestor of the target tip). I
did not write the target; I checked it from scratch. The scope lock is
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): #506
milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on `R1`, gap-map
`E16`), estimator knowing neither `h` nor `B`, `N_A <= C N*` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case `O(nL)`.

Documents read first, in their repaired/audited forms: the scope lock; the
`E16` entry of [m2-gap-map-506.md](m2-gap-map-506.md) and its `O3` section;
[x10-o3-midid-506.md](x10-o3-midid-506.md) and
[x10-o3-midid-506-review.md](x10-o3-midid-506-review.md) (R-O3MI-1..4);
[x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md) and
[x10-o3-frontperiod-506-review.md](x10-o3-frontperiod-506-review.md)
(R-O3FP-1..2); [x10-o3-period-506.md](x10-o3-period-506.md) and
[x10-o3-period-506-review.md](x10-o3-period-506-review.md) (R-O3PD-1..2).

Commands run (all in the audit worktree):

- `python3 docs/research/verify_506_x10_o3_midhalf.py` -> `OK 1334 checks in
  3.0 s, peak 13.7 MB` after R-O3MH-2 (`OK 896` before it);
- `python3 docs/research/verify_506_x10_o3_midhalf.py --mutate` ->
  `mutations caught 6/6`;
- `python3 docs/research/verify_506_x10_o3_midhalf_audit.py` (written for
  this audit) -> `OK 111115 checks in 1.6 s, peak 14.3 MB`;
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1759 gap-map
  checks passed`;
- `python3 scripts/check-research-docs.py` -> `research documentation
  integrity checks passed`.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | MID-HALF on the span is correctly stated and proved (`sum_u Delta_u (Pf_{u+1} - H_u) + sum_u h_{rho-k+u} Pd_u = cut_k/2` for `p in V_{g_1}+V_{g_2}`, with `h` `g_1`-periodic and `f` `g_2`-periodic), each term and the periodicity uses checked | **PASS with repairs R-O3MH-1, R-O3MH-3** (the theorem and every proof step re-derive; the `t = 0` term of the symbol display and the `S` notation are repaired) |
| 2 | The sharpening (`g_2-1` zero run forces `Phi = 0`, the observed `g_2-2` pattern) is correctly proved or honestly reported as partial | **PASS** (honestly OPEN; one ambiguous route count, not pinned, is recorded as non-blocking) |
| 3 | No `c = 2` closure claimed; no `c = 3` started; no refuted claim retried | **PASS** |
| 4 | `O3`/`E16` remains OPEN; exactly `eps = 1/20`; no new axiom/`sorry`/`admit` | **PASS** |
| 5 | Verifier: run it, confirm pinned/non-vacuous checks, provide an independent audit verifier | **PASS with repair R-O3MH-2** (Block B was vacuous: the block-sum matrix was computed but never checked circulant; the check is added, `896 -> 1334`; the independent audit verifier is included) |

AUDIT-STATUS: <<Independent audit `o3midhalfaudit-20261223` (2026-12-23), [x10-o3-midhalf-506-review.md](x10-o3-midhalf-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_midhalf_audit.py](verify_506_x10_o3_midhalf_audit.py), no code reuse, standard library only, `OK` `111115` checks in `1.6` s, `14` MB peak): item 1 **PASS with repairs** R-O3MH-1, R-O3MH-3 (Theorem MID-HALF re-derived: BLOCK-SUM each term, HALF-G1 by summation by parts with `Pd` `g_1`-periodic, HALF-G2 with `h = 0`, `Delta`/`f` `g_2`-periodic and `k = rho (mod g_2)`, then the Fourier symbol argument on the span with `Ahat(1) = 0`; independently reproduced at `q <= 7` exhaustively and at the four `q = 12` pairs, plus an extension scan of `100896` `q = 12` span cases over every `k in [q+1,2q+1]`); item 2 **PASS** (the sharpening stays OPEN and is honestly reported; the fourth route row is ambiguous and unpinned, recorded as non-blocking); item 3 **PASS** (no `c = 2` closure, `c = 3` NOT STARTED, no refuted route retried); item 4 **PASS** (`O3`/`E16` stay OPEN, exactly `eps = 1/20`, no axiom/`sorry`/`admit`); item 5 **PASS with repair** R-O3MH-2 (packet verifier `OK 1334` checks, `6/6` mutations; Block B was vacuous and is now checked; the independent audit verifier reproduces the census `100/24`, the lag maximum `(2,4,4,2)`, `96` primitive union words, the refuted-route witnesses and the cover counts `8803/2300/2432/1078`); O3 stays **OPEN**, E16 stays **OPEN**.>>

## 1. Item 1: MID-HALF on the span re-derived

**Statement audited.** For `q >= 2`, `rho in [0,q)`, `k >= q+1` and every
`p in U = V_{g_1}+V_{g_2}` over `R`:
`sum_{j<q} M_j = Q(p) = cut_k(p)/2 = W_0 - W_k`, where
`M_j = L_{k-q+j}` and `Q` is the audited Corollary BLOCK-SUM
`sum_{u<q} Delta_u (Pf_{u+1} - H_u) + sum_{u<q} h_{rho-k+u} Pd_u`.

**The imported block identity.** I re-derived Corollary BLOCK-SUM from the
MID-ID statement of [x10-o3-midid-506.md](x10-o3-midid-506.md) §3: summing
`E_{k-r} = -Phi(k-r) + C(k-r) + sum_{u<r} Delta_u h_{rho-r+u}
+ sum_{j<q-r} Delta_j f_{rho+r+j-k} - sum_{j>=q-r} Delta_j h_{rho+r+j-k}`
over `r = 1..q` gives the four terms of the corollary:
`sum_r Phi(k-r) = sum_t Phi(t) = (sum_c f_c)^2 = 0`;
`sum_r C(k-r) = 0` because `sum_c f_c = 0`;
`sum_u Delta_u sum_{v=1}^{q-u} h_{rho-v} = -sum_u Delta_u H_u`
(the full period sum of `h` vanishes);
`sum_j Delta_j sum_{t=1}^{q-j-1} f_{rho-k-t} = -sum_j Delta_j Pf_{j+1}`
(`sum_{t=1}^{q-j-1} f_{x-t} = -sum_{t=0}^{j} f_{x+t}`, `x = rho-k`);
`sum_u h_{rho-k+u} Pd_u` with `u = r+j-q`. Each term is a product of two
linear functions of `p`, so `Q` is a homogeneous quadratic form. I checked
the identity independently against the definitional `sum_j E_{k-q+j}` on
every binary word at `q <= 5`, every `rho`, `k in [q+1,2q]`, on all basis
sums `e_u+e_v` and on integer scans (AU2, `2069` instances).

**Lemma MID-INV.** `Q` is unchanged by `p_c -> p_{c+1}`: every sequence in
the BLOCK-SUM display (`f`, `h`, `Delta`, `Pf`, `H`, `Pd`) is a fixed shift
or partial sum of `p`, so each summand `X_u Y_u` shifts to `X_{u+1}
Y_{u+1}` and the sum is unchanged by reindexing. Hence `Q(p) = sum_{u,v}
M_{uv} p_u p_v` with `M_{uv} = A_{v-u}`, `A_r = A_{-r}`. I checked the
definitional invariance at `(12,2,30)` on `50` random integer words and the
circulant property of the exact matrix in AU5 (and, after R-O3MH-2, in the
packet's Block B).

**Lemma HALF-G1.** For `p in V_{g_1}`: `f = (x^k-1)p = 0`, so `Pf = 0`; and
`h`, `Delta`, `Pd` are `g_1`-periodic (`Pd` because `Delta` is
`g_1`-periodic and `sum_c Delta_c = 0`). The first term vanishes. In the
second, `sum_{u>v} Delta_u = -Pd_{v+1}`, so
`-sum_u Delta_u H_u = +sum_v h_{rho+v} Pd_{v+1}`; in the third,
`w = u-k` gives `Pd_{w+k} = Pd_w` since `g_1 | k`. Hence
`Q = sum_w h_{rho+w}(2Pd_w + Delta_w)`, and
`h_{rho+w} = p_{w+k}-p_{w+rho} = p_w-p_{w+rho} = -Delta_w`. With
`sum_w Delta_w Pd_w = -sum Delta^2/2` this gives `Q = 0`, and
`cut_k = sum f^2 = 0`. Every step checks; the periodicity of `Pd` is the
only place the zero period sum is needed, and it is used.

**Lemma HALF-G2.** For `p in V_{g_2}`: `h = (x^{k-rho}-1)p = 0`, so `H = 0`
and the third term vanishes. In the first,
`sum_{u>=v} Delta_u = -Pd_v`, so `Q = -sum_v f_{rho-k+v} Pd_v`; with
`w = rho-k+v` and `Pd_{w+k-rho} = Pd_w` (`Delta` `g_2`-periodic, `g_2 |
k-rho`), `Q = -sum_w f_w Pd_w`. Since `k = rho (mod g_2)`,
`f_w = p_{w+k}-p_w = p_{w+rho}-p_w = Delta_w`, so
`Q = -sum_w Delta_w Pd_w = sum Delta^2/2 = cut_k/2`. Correct.

**The symbol argument.** `F = Q - cut_k/2` is a translation-invariant
quadratic form (both summands are), and `F = 0` on both loci by the two
lemmas. With `c_t` the Fourier coefficients and `Ahat(X) = sum_r A_r X^r`,
expanding `p_u p_v` gives `F(p) = (1/q) sum_t c_t c_{-t} Ahat(X_t)` for
every `q`-th root `X_t = omega^t`. For real `p`, `c_{-t} = conj(c_t)` and
`Ahat(X_{-t}) = conj(Ahat(X_t))`, so pairing `{t,-t}` gives the claimed
display, with the `t = 0` term `c_0^2 Ahat(1)` (R-O3MH-1). In this
application `F` vanishes at the constant word, so `Ahat(1) = 0`, and the
pair display is exact. Lemma SYMBOL-SPAN is then valid: if `F` vanishes on
`V_g`, every real `p` supported on `H_g` gives `sum_{pairs} |c_t|^2
Re Ahat(X_t) = 0` with `|c_t|^2 >= 0` arbitrary, so `Re Ahat = 0` on `H_g`.
Applying it to `g_1` and `g_2` and then to `U`, whose Fourier support is
exactly `H_{g_1} u H_{g_2}`, gives `F = 0` on `U`.

**Range and extension.** The proof uses only `k >= q+1` (so that
`s = k-q+j >= 1` and BLOCK-SUM is in range) and never `k >= 2q+1`, so the
claim that it settles R-O3MI-1's repaired range and extends it to every
`k >= q+1` is correct. The verifier checks `q <= 8` exhaustively, and I
reproduced it independently at `q <= 7` exhaustively and on the four
`q = 12` pairs (AU4, `3404 + 400` cases), plus an extension scan with the
packet engine of all `100896` `q = 12` span cases over every
`k in [q+1,2q+1]` and every `rho` (`0` failures), and `216` rational span
vectors `a+b` at `q in [6,8,10,12]`.

**The packet's suggested route.** The packet phrases item 1 as a direct
term-by-term proof on the span using Lemma SPAN-STRUCT. The note does not
take that route (and SPAN-STRUCT ends up unused by the proof): on the span
`h` is `g_1`-periodic and `f` is `g_2`-periodic, but `Delta` is neither in
general (R-O3MI-3; I reproduce `64` `g_1`-periodic and `16` `g_2`-periodic
of the `100` span words at `(12,2,30)`), so a direct summation by parts
does not close. The Fourier route through the two loci is a legitimate
(and stronger) proof of the same identity; I verified the identity itself
definitionally, so this is a remark, not a defect.

## 2. Item 2: the sharpening

The note claims no theorem for `S0 <= k-q+g_2-2`: Sec. 6.3 labels it OPEN,
explains that a `g_2-1` zero run would have to force `Phi = 0` (which
contradicts `Phi(0) = cut_k != 0`), and records that at `rho = 0` the
mechanism is vacuous because no primitive union word exists (RHO0-UNION).
That is an honest partial report, and the lag maximum `(2,4,4,2) = g_2-2`
is exact data only: AU6 reproduces it over the `96` primitive union words.

The four refuted routes are checked at the witness `p = 000110010011`,
`(q,rho,k) = (12,2,30)`: aligned block sums `(2,1,0)`, `M_4-M_0 = -2`,
twisted sum `-15` (all three pinned in AU7 and in the packet's Block G).
The fourth row, "partial sums invariant on `U` (`t = 2`) | `20` of `100`
span words", is not pinned by the packet verifier and I could not reproduce
the count: under the natural readings (`S_{j+2} = S_j` for all `j`, i.e.
`M_{j+2} = M_j`, or `M_{j+1} = -M_j`, or the alternating sum zero) I get
`64` of `100` in each case. The route is refuted at the witness regardless
(`S_{j+2} != S_j` for some `j`, checked in AU7), and no verdict or other
claim depends on the row. I did not change it; it is recorded as
non-blocking.

## 3. Item 3: no closure, no `c = 3`, no retried claim

- **No `c = 2` closure.** The middle window stays OPEN (Sec. 6.2 covers only
  `2k <= G-q+1`), `S0 <= k-q+g_2-2` stays OPEN, and `E-FORCE` for
  `rho != 0` in general / `ROT-CLS-(1)` for `h >= 2d` are unchanged. The
  header, verdict table and ledger say so.
- **No `c = 3`.** Verdict row 12: NOT STARTED; nothing in the note or the
  verifier concerns `c = 3`.
- **No retried claim.** I checked each recorded failure: `LIMIT-FORCE(1)`
  is not used (only `LIMIT-FORCE(q,rho,k,k-1)` through the definition of
  `S0`); unrestricted periodicity is not used (no PERIOD theorem enters
  MID-HALF; PERIOD is not invoked in the corollaries either); rotation
  closure is not asserted (EFORCE-ROTCLS is the audited implication, used
  only after `E-FORCE` is proved); the `q-1` route is not used; the `F_2`
  union test is only *refuted* as a mutation; the `W`-only route is not
  used; `LIMIT-Z` is not used. The new refutations (block equality, twisted
  sums, `g_2`-periodicity, partial-sum invariance) are new, not retries.

## 4. Item 4: scope, labels, axioms

`O3` and `E16` stay OPEN in the note, the verdict table and the ledger; no
leaf is upgraded and milestone 2 is not claimed complete. The scope is
exactly `eps = 1/20` (header and ledger), no other noise rate appears, and
the target branch changes only `docs/research/m2-gap-map-506.md` (a NOTE),
the note and one standard-library verifier -- no Lean file. Neither the note
nor the verifier introduces an `axiom`, `sorry` or `admit`; the note's new
statements are proved or explicitly labelled OPEN/COMPUTED exact.

## 5. Item 5: the verifiers

### 5.1 Packet verifier rerun

Before R-O3MH-2: `OK 896` checks in `3.2` s, `13.6` MB peak; after:
`OK 1334` checks in `3.0` s, `13.7` MB peak; `--mutate` `6/6` both times.
Every block value is compared with `PINS`, a failure raises `CheckError`
and `main` returns nonzero, all decisions are exact integer/Fraction
equalities, the argument test is `"--mutate" in argv`, and the `--mutate`
path fails when a mutation survives. The checks are non-vacuous: Block C/D
run genuine loci, Block E runs the `100` span words at each of the four
`q = 12` pairs, Block G attains its lag maximum and Block H its counts.

### 5.2 Repair R-O3MH-2 (Block B was vacuous)

Block B as delivered computed `form_matrix` for `438` `(q,rho,k)` but never
asserted anything about the matrix: no `is_circulant` check, only the case
count was pinned. The circulant property happened to be checked in Block F
(inside `difference_symbol`, for the same parameter range), so the verifier
as a whole was not blind to MID-INV, but Block B's stated purpose was not
executed. I added the check (`check(is_circulant(M), ...)`); the total is
now `1334` checks (`896 + 438`), and the note header, Sec. 7, the ledger and
the gap-map NOTE are updated. No mathematical claim changes.

### 5.3 Independent audit verifier

[verify_506_x10_o3_midhalf_audit.py](verify_506_x10_o3_midhalf_audit.py) is
written from scratch for this audit: no code is shared with the packet
verifier, standard library only, exact integers and `Fraction`s, no
randomness (a fixed LCG scan), no floating point in any decision. Its
engine is my own rotation-plus-popcount `#11` counter for 0/1 words and a
sparse product histogram for general integer vectors, both cross-checked
against a direct double loop. It independently checks:

- AU1: both pair-count engines against the direct double loop (`1050`
  words, including integer vectors);
- AU2: the BLOCK-SUM formula against the definitional middle block
  (`2069` instances, every binary word at `q <= 5`, all basis sums
  `e_u+e_v` and integer scans);
- AU3: HALF-G1 and HALF-G2 on every binary `g`-periodic word at `q <= 9`,
  every `rho`, `k in [q+1,2q+1]`, plus rational vectors on both loci
  (`19262` cases);
- AU4: MID-HALF on the span at `q <= 7` exhaustively (`3404`), the four
  `q = 12` pairs (`400`) and rational span vectors (`216`);
- AU5: the exact matrix of `Q` and of `cut_k/2` is circulant, and the
  symmetrized symbol of `F = Q-cut_k/2` is divisible by `x^{g_1}-1` and
  `x^{g_2}-1` (`328` cases, `205` nonzero symbols);
- AU6: the `q = 12` census `100/24` per pair, lag maximum `(2,4,4,2)`,
  `96` primitive union words with a nonzero middle entry, `cut_k != 0`;
- AU7: the refuted-route witnesses of Sec. 6.3 (block sums `(2,1,0)`,
  `-2`, `-15`) and the failure of `S_{j+2} = S_j`;
- AU8: the pinned-sample cover counts `(8803, 2300, 2432, 1078)`;
- AU9: SPAN-STRUCT on every span word at `q <= 10` (`h` `g_1`-periodic,
  `f` `g_2`-periodic) and the `Delta` counts `64/16` at `(12,2,30)`;
- AU10: non-vacuity -- `cut_k != 0` at primitive union words, the merged
  counterexample `(6,1,15)`, `000111` (`-1` against `3`), `Q = 0`
  identically at `rho = 0`, and a span word outside both loci.

Peak memory is about `14` MB (one run reported an allocator high-water of
`285` MB; both are far below `1.5` GB) and the default runtime is under `2`
s.

### 5.4 Mutations

The packet's `6/6` mutations are caught. The mutations are semantic
(wrong BLOCK-SUM, `cut_k` for `cut_k/2`, swapped loci, the `F_2` union
test, the lag off by one, the tail period `g_1`), not merely removed
checks; each detector returns True only after an exact discrepancy is
found. The delivered verifier does not, however, mutate Block B; with
R-O3MH-2 in place a removal of the new circulant check would now be a
survivor, as usual for check removals.

## 6. Repairs made

- **R-O3MH-1 (2026-12-23, expository,
  [x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) §2).** Lemma
  SYMBOL-DECOMP's second display omitted the `t = 0` term `c_0^2 Ahat(1)`
  (the `{0}` pair is its own negative and cannot be paired with a factor
  `2`). The display is now stated for the nonzero pairs under the explicit
  hypothesis `Ahat(1) = 0`, the MID-HALF proof observes that
  `F(1,...,1) = 0` at the constant word, and the converse direction of
  Lemma SYMBOL-SPAN obtains `Ahat(1) = 0` from the constant word when
  `0 in T`. No formula or conclusion changes.
- **R-O3MH-2 (2026-12-23, verification,
  [verify_506_x10_o3_midhalf.py](verify_506_x10_o3_midhalf.py) Block B and
  the counts in the note and gap map).** Block B computed the block-sum
  matrix but never checked it is circulant; the check is added (`438` more
  checks, total `896 -> 1334`). No mathematical claim changes.
- **R-O3MH-3 (2026-12-23, expository,
  [x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) §1).** The inherited
  display `S = P v z` is corrected to `S = w + v + z`: `P = w[:G]` has
  length `G`, so `P v z` is not the `2m` circle, and the verifier (like the
  rest of the chain) builds `S = w + v + z` with `z = rot_k(P)`. No
  formula or count changes.

## 7. Non-blocking (audit)

- The fourth sharpening route in Sec. 6.3 ("partial sums invariant on `U`
  (`t = 2`)", `20` of `100`) is imprecisely stated and its count is not
  reproduced under the natural readings (I get `64` of `100` for
  `S_{j+2} = S_j`, equivalently `M_{j+2} = M_j`, and for the alternating
  sum). It is not pinned by the packet verifier. The route is refuted at
  the pinned witness anyway and nothing depends on it.
- The note's header timing (`about 2.5 s`) is machine-dependent; I measure
  `3.0`-`3.2` s on this host. Not a repair.

## 8. Residual risk and what is not claimed

The main judgement is the extension "in fact for every `k >= q+1`": the
proof never uses `k >= 2q+1`, and I verified the identity definitionally at
`q = 12` for all `100896` span cases over every `k in [q+1,2q+1]`, so the
extension is supported both by the proof and by exact data. The middle
window is still OPEN, `E-FORCE` for `rho != 0` in general and
`ROT-CLS-(1)` for `h >= 2d` are still OPEN, `c = 3` is NOT STARTED, and no
leaf, lower bound or milestone completion is claimed. `O3` and `E16`
remain OPEN. No Lean, no axiom/`sorry`/`admit`, no other noise rate, no
general lower bound.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3MH-1..3 (Theorem MID-HALF, its lemmas and the two corollaries independently re-derived and reproduced -- `q <= 7` exhaustively, the four `q = 12` pairs, and `100896` extended `q = 12` span cases; the `t = 0` symbol term and the `S` notation repaired; Block B was vacuous and now checks the circulant property, `896 -> 1334`; the sharpening stays honestly OPEN; O3/E16 remain OPEN).**
