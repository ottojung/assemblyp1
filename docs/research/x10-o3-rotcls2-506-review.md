# Independent audit of `x10-o3-rotcls2-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-17, PASS with repairs R-O3RC2-1 to
R-O3RC2-5.** The audited packet is [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md)
(branch `research/506-s50-o3rotcls2-20261217`, tip `dfa3f453`), with its
verifier [verify_506_x10_o3_rotcls2.py](verify_506_x10_o3_rotcls2.py) and the
O3 gap-map entry. This review was written on branch
`research/506-s50-o3rotcls2audit-20261217`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_rotcls2_audit.py](verify_506_x10_o3_rotcls2_audit.py),
written from scratch for this audit with no code shared with the packet
verifier: tuples of `0/1` and plain pair loops for the exact small-instance
blocks, the signed defect kept as two bitmasks `b+`/`b-` with popcounts of
masked rotations for the big scan, polynomial parts extracted by exact
finite differences on unit vectors for Q-BLOCK, and an independent
`Fraction` elimination for the rank. Standard library only, exact integers,
no randomness, no floating point in any decision. The default run is
`60057` checks in about `4` s; `--all-u-m 72 --e-m 30` gives `413709`
checks in about `2m22s`. Peak memory is about `15` MB (measured), far below
`2 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Lemma E-ID, labelled COMPUTED for every `u`, `m <= 16` | **PASS**: reproduced exactly (`6258`); no hand proof (precise reason in §2) |
| 2 | Corollary E-SYSTEM, labelled PROVED from E-ID | **PASS with repair** R-O3RC2-1: the proof is correct but uses only lag-validity, so the corollary is unconditional |
| 3 | Lemma Q-BLOCK and the no-kernel elimination | **PASS with repairs** R-O3RC2-2, R-O3RC2-3 |
| 4 | The cone search for a negative semidefinite lag combination | **PASS with caveat**: correctly a search, not an impossibility proof; not reproducible from the packet |
| 5 | Single-lag observations and the E-system exclusion | **PASS** (reproduced; R-O3RC2-4 narrows one formula's range) |
| 6 | The all-`u` exact scan to `m = 72` and the `s = L-1` counterexample | **PASS**: `97200` instances, `401416` lag-valid rotations reproduced |
| 7 | Scope | **PASS** |
| 8 | The verifier | **PASS with caveats**: `59590`/`413242` checks reproduced, `9/12` mutations caught |

AUDIT-STATUS: <<item 1 **PASS** (E-ID reproduced exactly with independent code: `6258` checks, every `u`, every `k`, every `0 <= s <= G-q`, `m <= 16`; no hand proof: the identity is not a polynomial identity in the gap difference `e` - it fails for a non-binary `e in {-1,0,1}^G` with `sum e_t = 0` at `m = 13, L = 11, d = 2, u = 10` - so a proof must use that `z` is a binary anagram of `P`, and none is attempted); item 2 **PASS with repair** R-O3RC2-1 (the proof is correct but uses only lag-validity: `D_s = D_{s+q} = 0` for `1 <= s <= L-q-1`; E-ID is not used, so the corollary is unconditional, not conditional on the computed E-ID); item 3 **PASS with repairs** R-O3RC2-2, R-O3RC2-3 (Q-BLOCK reproduced by exact finite differences for every `u`, every `a0 in [1, L-q]`, `m <= 16`; the `e·e` part is exactly the band and there is no `e_t^2`; the no-kernel elimination has rank `q` at `a0 = 1` but the kernel is one-dimensional at `a0 = 7` of the same instance, so the claim is narrowed to `a0 = 1`; the uniform `p·e` coefficient is `2` at every `(t,c)`, i.e. `2 (sum_c p_c) sum_t e_t`, not `2|u|_1 sum_t e_t`); item 4 **PASS with caveat** (correctly a documented search and explicitly not an impossibility proof; not reproducible from the packet - no code is committed and the constraint set on `e` is not specified; it is not used as evidence); item 5 **PASS** (reproduced with independent code: `s = G-d` is nonzero off the orbit for every `u`, `m <= 26`; `-D_{G-d}` is a Laplacian with nonnegative integer doubled weights, connected off the orbit, `m <= 17`; `s = L-1` separates for `h >= 2d`, `m <= 32`; the pinned `(8,10,6)` and the formula `((G-4)/3, (G-1)/3, (G-7)/3)` at `G = 16, 19, 22` (R-O3RC2-4); the `s = L-1` failure at `m = 28, L = 24, d = 4, u = 1000, k = 18`); item 6 **PASS** (the all-`u` scan reproduces exactly `97200` instances and `401416` lag-valid rotations at `m <= 72`, `5592`/`49774` at `m <= 48`, and the E-system exclusion `2472` at `m <= 30`, with no counterexample; the instance count also equals `sum_m sum_L sum_d 2^d` computed directly); item 7 **PASS** (`ROT-CLS-(1)` for `q ∤ m` stays OPEN, `(S-spectrum)`/`(BAD-FIBRE)` and `K = 1` are not started, `O3` stays OPEN, no leaf upgraded, no repaired claim of the earlier audits is reintroduced, and `ROT-CLS-ZERO`/`ZERO-LAG` are not contradicted); item 8 **PASS with caveats** (packet verifier rerun: `59590` checks `OK`, `413242` checks with `--all-u-m 72 --e-m 30`, `OK`; per-block counts `102/6258/1375/49774/1605/462/10/4`; `9` of `12` mutations caught, not caught: a reduced `k` range in Block A, a reduced `s` range in Block B and a reduced `a0` range in Block C, all because the per-block counts are printed but never asserted, and Block H contains one `ck(True)`); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of the gap map, the scope
  lock, the notes it builds on
  ([x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md) and its review
  [x10-o3-rotcls1-506-review.md](x10-o3-rotcls1-506-review.md), repairs
  R-RC1-1..6) and the imported statements at their audited scope
  (`TWO-ARC-CLASS` ([x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) §2.1),
  `C2-FORM`/`C2-DEFECT` ([x10-o3-c2-506.md](x10-o3-c2-506.md) §1.1-1.2),
  Lemma D-D and Theorem ROT-CLS-ZERO
  ([x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md) §2.1-2.2)).
- Re-derived the statements by hand where possible (E-ID in the `b`-form,
  E-SYSTEM, Q-BLOCK's `p`-only cancellation, the Laplacian sign convention)
  and wrote the independent verifier with its own conventions.
- Ran the packet verifier unchanged at both bounds and mutation-tested it on
  copies in `/tmp` (the committed file was never modified).
- Checked every row of the packet's 11-row verdict table against my own
  computations.

## 2. Item 1: Lemma E-ID (PASS)

**Statement checked.** In the normal form, for every `0 <= s <= G-q`,

```
D_{s+q} - D_s = sum_{t<G-s-q} e_t e_{t+s+q} - sum_{t<G-s} e_t e_{t+s}
              + sum_{j<q} Delta_j (e_{s+j} - e_{G-s-q+j}).
```

**Reproduced exactly.** My Block B uses `defect_true` (the `n_11` difference
on the length-`2m` circular words) and the stated right-hand side, for
every `(m,L,d,u)` of the normal form with `m <= 16`, every `k in [0,G)`,
every `s in [0,G-q]`: `6258` checks, all exact, matching the packet's count.

**No hand proof; why it is only computed.** I tried to prove it. The linear
part of `D_{s+q} - D_s` cancels identically because `p` is `q`-periodic
(`p_{j-s-q} = p_{j-s}`, `p_{j+s+q} = p_{j+s}`), so the identity is exactly a
quadratic statement about the band sums plus a `Delta` boundary; I confirmed
this decomposition term by term. The remaining algebraic identity in
`(p, e)` is **not** a polynomial identity in the gap difference `e`: with
`m = 13`, `L = 11`, `d = 2`, `u = 10` and `e = (1,0,0,-1,0,...)` (so
`sum e_t = 0`, but `z = P + e` is not binary) the two sides differ. It also
holds for *every binary anagram* `z` of `P` in my tests (all `462` anagrams
at that instance, `4620` checks; `29764` anagram checks for `m <= 14` with
`G <= 12`), so a proof must use that `z` is a binary anagram (or a rotation)
of `P`, not merely `sum e_t = 0`; the note attempts no such proof. The
COMPUTED label is therefore honest, and the check is complete for the
stated range only.

## 3. Item 2: Corollary E-SYSTEM (PASS with repair R-O3RC2-1)

**Statement.** If `rot_k(P)` is lag-valid and `L-q-1 >= 1`, then
`E_s := D_{s+q} - D_s = 0` for every `1 <= s <= L-q-1`.

**The proof is correct**: for `s` in that range, `1 <= s` and
`s+q <= L-1`, so lag-validity gives `D_s = D_{s+q} = 0`.

**But it does not use E-ID.** The packet's instruction anticipated that a
computed E-ID would make the corollary conditional; it does not, because the
proof never invokes the E-ID identity. The corollary is unconditional (and
trivial). The verdict table and the §2.2 heading said "proved from E-ID";
R-O3RC2-1 corrects the attribution. No narrowing is needed - the label
PROVED stands at full strength.

## 4. Item 3: Q-BLOCK and the no-kernel elimination (PASS with repairs R-O3RC2-2, R-O3RC2-3)

**Q-BLOCK reproduced.** I extracted the polynomial parts of the `q`-block
sum `sum_{a=a0}^{a0+q-1} D_a` by exact finite differences on unit vectors
(integer values, no symbolic table), for every `(m,L,d,u)` with `m <= 16`
and every `a0 in [1,L-q]` (`918` checks, `2` per pair plus the two eliminations):
the `p`-only part is identically zero and the `e`-linear part vanishes.
I also confirmed the two descriptive claims exactly (the `e·e` band on
`(19,16,3,100)` for `a0 = 1, 7` and on `(13,11,2,10)`, the `p·e` structure on
those and on `(25,21,4,1010)` and `(28,24,4,1000)`):

- the `e·e` part is exactly the band `sum_{a=a0}^{a0+q-1} sum_{t<G-a} e_t e_{t+a}`
  (coefficient `1` on each unordered pair with `a0 <= j-i <= a0+q-1` and
  `i < G-(j-i)`, `0` on the diagonal) - `0` mismatches;
- the uniform part of the `p·e` coefficients is `2` at every `(t,c)` in
  every instance I checked, i.e. `2 (sum_c p_c) sum_t e_t`, and the
  correction is supported at `t in {a0, a0+1, G-a0-2, G-a0-1}` in the two
  `a0` values I checked (the note says "near `t = a0` and `t = G-a0`", which
  is right). **Repair R-O3RC2-3**: the note attributed
  `2|u|_1 sum_t e_t`; that is only right when `q = d` (at `q = 2`, `d = 4`,
  `u = 1010` one has `|u|_1 = 2` but one `1` per period, and the uniform
  coefficient is still `2`).

**No-kernel elimination.** At `m = 19`, `d = 3`, `u = 100`, `a0 = 1` the
constraint matrix (rows `(t,c) - (0,c)`, `t != 0`, modulo `sum_t e_t = 0`)
has rank `q = 3`: kernel `{0}`. **Repair R-O3RC2-2**: this is false for
other `a0`. At `a0 = 7` the kernel is one-dimensional: the weight
`alpha = (-4, 0, 4)` makes the `p·e` part vanish identically, and also the
`p`-only and `e`-linear parts; only an `e·e` band survives (16 nonzero
entries). So the exact obstruction is `a0`-specific, and the verdict row
"on the `m = 19` family" overstated it; it is narrowed to `a0 = 1`.

## 5. Item 4: the cone search (PASS with caveat)

The note describes it as a search: "search the cone
`{alpha : M(alpha)` negative semidefinite`}`, perceptron-style, `4000`
iterations on three instances, no feasible `alpha` found", and says "This is
**not** a proof that the cone is empty; it is recorded as a failed
approach". The verdict table says "NOT FOUND (documented cone search; not a
proof of impossibility)". That is exactly the right epistemic status, and
it is not used as evidence anywhere.

Caveat: it is not reproducible from the packet (no code is committed, and
the constraint set on `e` is not specified). A literal reading
(`p` fixed, `e in R^G`) would make the search uninformative: the `e`-quadratic
part of any lag combination is a band matrix with zero diagonal, and a
negative semidefinite symmetric matrix with zero diagonal is zero, so only
`alpha = 0` would be feasible. I could not determine whether the search was
over a restricted `e`-space; since the result is a failed approach either
way, this does not affect any verdict.

## 6. Item 5: single-lag observations and the E-system exclusion (PASS, R-O3RC2-4)

Reproduced with independent code (my Block E, every `u`):

- `s = G-d` is nonzero for every non-orbit `k` whenever `1 <= G-d < L`,
  `m <= 26` (`m_single = 26`).
- Substituting `e = e(k)` exactly, `-D_{G-d}` is a Laplacian with
  nonnegative weights (doubled weights are nonnegative integers, extracted by
  finite differences) for every instance with `m <= 17`, and `{w > 0}` is
  connected for non-orbit `k`. The sign convention in the note
  (`D_{G-d} = -sum w_{ij}(p_i-p_j)^2`) is right: the extracted matrix has
  row sums `0` and nonnegative off-diagonal entries.
- `s = L-1` separates every non-orbit `k` in the complementary range
  `h >= 2d`, `m <= 32`.
- The pinned weights at `m = 19`, `d = 3`, `u = 100`, `k = 2` are
  `(w01, w02, w12) = (4, 5, 3)` (doubled `8, 10, 6`), and the formula
  `((G-4)/3, (G-1)/3, (G-7)/3)` reproduces them at `G = 16, 19, 22`.
  **Repair R-O3RC2-4**: the formula is stated for `rho = 1`
  (`G ≡ 1 mod 3`); in the regime with `q = d = 3` one has `m > 6d`, hence
  `G >= 16`, so "positive for `G >= 8`" is narrowed to "positive at every
  relevant `G ≡ 1 mod 3` (`G >= 16`)".
- The `s = L-1` counterexample `m = 28`, `L = 24`, `d = 4`, `u = 1000`,
  `k = 18` is exact: `D_{23} = 0`, `k` is off the `q = 4` orbit
  (`q ∤ k`, `q ∤ (G-k)`), `h = 4 < 2d = 8`, and the vanishing lags are the
  twelve odd ones `1, 3, ..., 23`.
- The E-system alone excludes every non-orbit `k` for `m <= 30`: my Block F
  reproduces the packet's `2472` checks at `m = 30` (`462` at the default
  `m <= 24`), i.e. for each non-orbit `k` some `E_s`, `1 <= s <= L-q-1`, is
  nonzero.

## 7. Item 6: the all-`u` scan and the `s = L-1` counterexample (PASS)

My Block D scans **every** `u` (no rotation quotient), every `(m,L,d)` with
`G >= L` and `5m < 6L`, every `k in [0,G)`, using the two-mask signed
defect. At `m <= 72`: **`97200` instances, `401416` lag-valid rotations**,
no lag-valid rotation outside the `q`-orbit (`q | k` or `q | (G-k)`); at
`m <= 48`: `5592` instances and `49774` lag-valid rotations. Both pairs match
the packet exactly (and the instance count also equals
`sum_m sum_L sum_d 2^d` computed directly, which gives the same
`5592`/`97200`). The `m <= 72` figures also agree with the
independent all-`u` scan of the rotcls1 audit (R-RC1-2), the only cross-check
the note itself can cite. The `s = L-1` counterexample at `m = 28`,
`L = 24`, `d = 4`, `u = 1000`, `k = 18` is confirmed (see §6).

## 8. Item 7: scope (PASS)

- `ROT-CLS-(1)` for `q ∤ m` stays **OPEN** in the verdict table, §2, §2.6
  and the ledger; no proof is claimed.
- `(S-spectrum)`/`(BAD-FIBRE)` and the `K = 1` equation of `HIGH-ID` are
  marked NOT STARTED, as the packet requires after an open Q1.
- `O3` stays **OPEN**, no leaf is upgraded, milestone 2 is not declared
  complete.
- No claim removed by earlier audits is reintroduced: `w = u^{floor(m/d)} u[:r]`
  (R-RC1-1) is used, the scan is over every `u` (R-RC1-2), and no junction
  detail is asserted beyond the audited ones.
- No merged theorem is contradicted: the note's `q | m` remark ("no slip")
  is the `rho = 0` case of `ROT-CLS-ZERO`, and `ZERO-LAG` is not applied
  outside its hypothesis.

## 9. Item 8: the packet verifier (PASS with caveats)

**Rerun.** `python3 docs/research/verify_506_x10_o3_rotcls2.py`:
`59590` checks, `OK` (about `3`-`6` s). With `--all-u-m 72 --e-m 30`:
`413242` checks, `OK`, `2m06s`. Per-block counts at the default bounds:
`A 102`, `B 6258`, `C 1375`, `D 49774`, `E 1605`, `F 462`, `G 10`, `H 4`;
at the extended bounds `D 401416` and `F 2472`.

**Do the checks test the stated claims?** Yes in content: B checks the E-ID
identity with the true `n_11` difference; C checks Q-BLOCK symbolically and
the rank; D scans every `u` and asserts the orbit condition on every
lag-valid rotation; E checks the single-lag and Laplacian claims; F checks
the E-system exclusion. Block D is non-vacuous (`49774`/`401416` lag-valid
rotations are found and asserted).

**Mutation tests** (edited copies in `/tmp`, the committed file was never
modified):

| mutation | caught? |
|---|---|
| Block A: `k` range drops `k = 0` | **no** (count printed, not asserted) |
| Block B: `Delta` sign flipped | yes |
| Block B: `s` range drops `s = G-q` | **no** (count printed, not asserted) |
| Block C: `a0` range reduced to `{1}` | **no** (count printed, not asserted) |
| Block C: `rank == q` weakened to `q-1` | yes |
| Block D: orbit condition weakened to `q | k` | yes |
| Block D: lag range drops `s = L-1` | yes (via the pinned counts) |
| Block E: `s = G-d` shifted to `G-d+1` | yes |
| Block E: connectivity checked only for orbit `k` | yes |
| Block F: `any` weakened to `all` | yes |
| main: pinned `5592` changed to `5591` | yes |
| Block H: mutation-2 range `14 -> 8` | yes |

The three non-catches are the known weakness that per-block counts are
printed but never asserted (the pinned `D` counts are the exception); they
are range reductions, not wrong mathematics. Block H also contains one
`ck(True)` - a documented non-check, not a test (R-O3RC2-5). The packet
verifier also has an unused, half-written `defect_mask` helper (never
called); it does not affect any result.

## 10. The packet's 11-row verdict table

| row | claim | audit |
|---|---|---|
| 1 | E-ID COMPUTED, every `u`, `m <= 16` | correct (reproduced `6258`) |
| 2 | E-SYSTEM PROVED | correct, but unconditional (R-O3RC2-1) |
| 3 | Q-BLOCK COMPUTED | correct (reproduced) |
| 4 | no `q`-periodic weight removes `p·e` | only at `a0 = 1` (R-O3RC2-2) |
| 5 | cone search NOT FOUND, not impossibility | correct |
| 6 | `ROT-CLS-(1)` for `q ∤ m` OPEN, no counterexample `m <= 72` | correct |
| 7 | single lag `s = G-d` COMPUTED; Laplacian COMPUTED | correct (reproduced) |
| 8 | E-system excludes every non-orbit `k`, `m <= 30` | correct (reproduced `2472`) |
| 9 | `(S-spectrum)`/`(BAD-FIBRE)` NOT STARTED | correct |
| 10 | `K = 1` NOT STARTED | correct |
| 11 | O3 UNCHANGED, O3 OPEN, no leaf upgraded | correct |

## 11. Repairs applied

All repairs are in [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md), with a
dated repair note at the top:

- **R-O3RC2-1**: E-SYSTEM is proved from lag-validity alone, not from E-ID;
  the corollary is unconditional.
- **R-O3RC2-2**: the no-kernel claim is narrowed to `a0 = 1` (kernel
  one-dimensional at `a0 = 7`).
- **R-O3RC2-3**: the uniform `p·e` coefficient is `2 (sum_c p_c) sum_t e_t`,
  not `2|u|_1 sum_t e_t`.
- **R-O3RC2-4**: the weight formula's range is narrowed to the relevant
  `G >= 16`, `G ≡ 1 mod 3` (`rho = 1`).
- **R-O3RC2-5**: Block H has `3` mutation tests plus one documented
  non-check.

No theorem, proof step or finite count is changed by any repair.

## 12. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`, case
`c = 2`: audit [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) from
scratch - E-ID, E-SYSTEM, Q-BLOCK, the no-kernel elimination, the cone
search, the single-lag observations, the all-`u` scan, the scope and the
packet verifier.

**Result.** All eight items pass with repairs R-O3RC2-1 to R-O3RC2-5:
E-ID is reproduced exactly but unproved (and is not an identity in `e`);
E-SYSTEM is unconditional; Q-BLOCK is reproduced (the `e·e` band and the
`p·e` structure exactly), while the no-kernel obstruction is `a0`-specific
and the `2|u|_1` description is corrected; the cone search is correctly
labelled as a failed search; the single-lag observations and the E-system
exclusion are reproduced; the all-`u` scan reproduces `97200` instances and
`401416` lag-valid rotations at `m <= 72`; the scope is correct; the packet
verifier's `59590`/`413242` checks are reproduced with `9` of `12`
mutations caught. **O3 stays OPEN; no leaf upgraded; milestone 2 not
complete.**

**Epistemic class.** Exact finite computations for E-ID, Q-BLOCK, the
eliminations, the single-lag observations and the scan (complete for the
stated ranges and not proof beyond them); one trivial proof (E-SYSTEM); no
Lean, no general lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`;
`G >= L`; binary alphabet in the defect and finite sections; exact
arithmetic; the all-words fibre convention only where `C_506` is invoked.

**Evidence.** Secs. 2-9 and
[verify_506_x10_o3_rotcls2_audit.py](verify_506_x10_o3_rotcls2_audit.py)
(`60057` checks, `OK`, about `4` s at the default bounds, no code shared with
the packet verifier; `--all-u-m 72 --e-m 30` for the note's larger ranges,
`413709` checks).

**Failed approaches.** My attempt to prove E-ID by algebra: the linear part
does cancel, but the remainder is not an identity in `e` (counterexample at
`m = 13`), so the proof needs the binary-anagram structure, which I did not
work out. The cone-search reproduction: the formulation is underspecified.
The packet's own failed approaches (single fixed lag, `q`-periodic weights,
negative semidefinite combination, E-system sufficiency) are correctly
recorded.

**Recommended next packet.** (i) Prove the weight formula of `-D_{G-d}` as a
Laplacian, or prove E-ID for binary anagrams and then the E-system implies
the `q`-orbit; (ii) only then the junction census; (iii) `K = 1`; (iv)
`c = 3` not started.

**Branch and commit.** `research/506-s50-o3rotcls2audit-20261217`, based on
`origin/research/506-s50-o3rotcls2-20261217` (`dfa3f453`) with
`origin/optimal-noisy` merged; this review, the independent verifier, the
repairs and the gap-map AUDIT-STATUS are committed on it (signed commit,
`Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3RC2-1 to R-O3RC2-5** (applied on this audit branch); the packet's structure, scan and scope are correct, with the no-kernel claim and three descriptive statements narrowed.
