# Long-read branches through the shared check: `X7'`, `X8'`, `X9'` at `L >= 400` (#506, milestone 2)

Status: **research note, new fits proved here conditional on the audited imports
named below; audited PASS (long-read-branches-shared-verify-audit-506.md, ca49154), with one display repair: the Section 3.4 numeral should be 59637760/3, and C_Q = 2^25 still holds.** Session 49, 2026-12-12, branch
`research/506-s49-x789cert-20261212`, based on `origin/optimal-noisy` at
`aae3480` (newest tip pulled at start, including the R2-residual audit
integration). Exactly `epsilon = 1/20` symmetric substitution; no other noise
rate; no Lean; no manuscript change. Milestone 2 is **not** claimed:
`X7'` on the full `R3`, `X8'` on `R2_open`, `X9'` on `R1 \ W_R1`, and `X10'`
at `L >= 400` remain open (Sec. 5.3).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite check:
[`verify_506_long_read_branches_shared_verify.py`](verify_506_long_read_branches_shared_verify.py)
(standard library only; exact integers and `Fraction`s; no floating point).
It checks the finite claims listed in Sec. 6; it does not check any
analytical proof.

## 0. Verdicts

| # | Item (packet order) | Verdict |
|---|---|---|
| 1 | `X8'` on `W_band` (`L >= 400`, `6L/5 <= h < K`, `WinSep`): certificate, (P-complete), `c_8` | **FIT already supplied** by branch `B*` under shared tag 2 (Sec. 2): both (P-complete) and (P-sound) audited, `c_8 = 215040000`; also covered by tag 5. No new tag needed. |
| 2 | `X7'` on `(D)+(A)-(E)`: certificate, (P-complete) | **FITTED here** (Sec. 3) with the existing STRUCT tag 0 and an abstain discipline: both (P-complete) on the subclass and (P-sound) for every truth, at the `Q = 1` design constant, `C_Q = 2^25`, `c_7 = C_{0,7} = 2^26 * 52500`. General fixed `Q` formula stated. |
| 3a | `X9'`: bounded ambiguity `Q <= 6` | **(P-complete) only** under tag 0 (Sec. 4.2, transfer lemma); (P-sound) **OPEN** with the exact aliasing/generator obstruction stated. Not scheduled. |
| 3b | `X9'`: separated | **(P-complete) only** under tag 0 (Sec. 4.3); (P-sound) **OPEN** with the exact obstruction stated. Not scheduled. |
| 3c | `X9'`: gap-elimination markers | **(P-complete) only** under tag 0 (Sec. 4.4); (P-sound) **OPEN** with the exact aliasing obstruction stated. Not scheduled. |
| 3d | `X9'`: partial rotation ambiguity | **Does not fit** as a single-output branch (Sec. 4.5): candidate list with no proved selector; (P-complete) not proved. Filtered-spectrum skipped (unaudited), per packet. |
| 4 | Restated composition, final constant, remaining open list | **PROVED here** (Sec. 5) on the enlarged unconditional set, with the unchanged final constant `C = 2^4149`; exact remaining list in Sec. 5.3. |
| 5 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

Reading note on item 3: (P-complete) alone never makes a branch
promise-certified. Definition P requires (P-complete) **and** (P-sound)
([composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2,
audited). The X9' subclasses of Sec. 4 therefore do **not** enlarge the
unconditional composition; only Secs. 2-3 do. A failed (P-sound)
construction below is an exact obstruction to the stated proof route,
not an impossibility proof; no lower bound is claimed anywhere.

## 1. Setting, the shared verifier, and imports

### 1.1 Benchmark (source facts)

As in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and
[composition3-promise-506.md](composition3-promise-506.md) Secs. 0-1:
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`; `C_506 = C_506(L)` the primitive circular DNA words of
length `h >= L >= 2` with singleton own-length `L`-spectrum fibre; reads
`n` iid uniform-start oriented length-`L` windows with per-coordinate
substitution, `q_S(y) = (1/h) sum_r prod_i K(S_{i+r}, y_i)`; the estimator
receives `n, L, delta` and the reads, never `h` or `B`.
`N*(B,L,delta)` is the minimax requirement whose comparator knows `B`
but not `h` ([composition3-promise-506.md](composition3-promise-506.md)
Sec. 1.2). Regimes `R0`-`R4` and thresholds `K`, `K4`, `V = 3307/3136`,
`D = 4^L` are as in [composition3-promise-506.md](composition3-promise-506.md)
Sec. 0.3 and Sec. 4 (`X4`, audited): `R0 = {h = L}`,
`R1 = {L < h < 6L/5}`, `R2 = {6L/5 <= h < K}`, `R3 = {K <= h < K4}`,
`R4 = {h >= K4}`.

Yardstick facts used (audited, [composition3-promise-506.md](composition3-promise-506.md)
`X5`): `X5(2)` `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L` with
`c_B = 1/52500`; `X5(3)` `N*(L,L,2^-u) >= 10^-8 L(u + ln L)`;
`X2'(c)` `N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)`. Also `N* >= 1`
(audited in [dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md)
repairs; two rotation classes `A^{L-1}C`, `A^{L-1}G`).

### 1.2 Definition P/V and the shared `VERIFY_u` (source facts)

Definition V and Definition P are quoted in
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) Sec. 1.2
(from [composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2;
audited PASS in [composition3-audit-506.md](composition3-audit-506.md) and
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)).
The shared verifier of [shared-verify-composition-506.md](shared-verify-composition-506.md)
Sec. 2 (audited Theorem 2.2: fixed, deterministic, worst-case `O(nL)` on
every input) is:

1. **Envelope** (saturated, before any payload read): reject unless
   `L >= 2`, `n >= L`, `C = (tag, g, c, payload)` with `tag` in the tag
   set, `g` circular with `L <= |g| <= n+L+1`, `c` sparse with support
   at most `|g|`, every encoded length/count field at most `n+L+1`.
2. **Shared core** (`STRUCT`, Lemma 2.1 there): accept iff `c` is the
   length-`L` window multiset of `g`, in `O(|g| L)`.
3. **Dispatch** to `check_tag` (per-tag audited checks; tag 0 has none
   beyond the core). Accept iff the tag check accepts.

No soundness is assumed of `VERIFY_u`. The transfer facts used below are
Theorem 3.1 and Corollary 3.2 there (audited): a branch that always tags
its certificate `tag_q` and whose own check is `check_{tag_q}` keeps the
same `(H_q, N_q, c_q)` and the same output/acceptance events under the
shared verifier; in particular (P-complete) transfers verbatim, and any
(P-sound) proof for the branch's own tag transfers to the shared tag.
The `SHORT` tag 10 of [short-read-shared-verify-506.md](short-read-shared-verify-506.md)
Sec. 2 (audited PASS in [short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md),
with the two local caveats recorded there: the `B = L` line and block-C
envelope label) extends the ten-tag set to `{0,...,10}` and is not used
again here except through the inherited composition of Sec. 5.

### 1.3 Sources read on `origin/optimal-noisy` at `aae3480`

[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Sec. 6.4 statuses
of `X7'`, `X8'`, `X9'`; coverage map
[coverage-map-506.md](coverage-map-506.md));
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md);
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) with
[short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md)
(the `SHORT`-tag fitting pattern followed in Sec. 3: one fixed tag,
absolute work constant on the home regime, (P-sound) re-derived for every
truth, (P-complete) on the home class);
[dense-long-read-sound-506.md](dense-long-read-sound-506.md) with
[dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md)
(`G*`, tag 0, `C_0 = 2^42`);
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
(`X7'` subclass `(D)+(A)-(E)`, two independent audits PASS within scope);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust` on
`W_band`);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md) (`LenCert`;
length only);
[r2-length-composite-506.md](r2-length-composite-506.md) with audit
(`B*` on `W_band`);
[r2-low-distance-506.md](r2-low-distance-506.md),
[r2-low-distance-next-506.md](r2-low-distance-next-506.md),
[r2-low-distance-final-506.md](r2-low-distance-final-506.md) and audits
(`B_gamma2`, `B_gamma3`, `H_gamma3`, `(LOW-D)` family);
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
[separated-length-certificate-506.md](separated-length-certificate-506.md),
[gap-elimination-markers-506.md](gap-elimination-markers-506.md),
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
and their audits (all session-45/46 reviews recorded in those notes).
Where a note and its audit disagree, the audit's corrected statement is
used. The filtered-spectrum note is **unaudited** and is skipped, per the
packet, except for this sentence.

### 1.4 Home classes named below (source facts, quoted)

```
W_band     = {S in C_506 : L >= 400, 6L/5 <= |S| < K, WinSep(2/5-1/L)}
H_gamma3   = {S in R2 : (400<=L<1000 and dmin >= 8L/25-1)
                     or (1000<=L<4000 and dmin >= 29L/100-1)
                     or (L>=4000 and dmin >= 13L/50-1)}
R2_open    = R2 \ H_gamma3 at L >= 400
W_R1       = {S in C_506 : L >= 400, L < |S| < 6L/5, Hamming >= 2L/5-1}
```

`WinSep(rho)` is pairwise window Hamming distance `>= rho L`;
`dmin(S)` is the minimum pairwise window Hamming distance.
`H_gamma3` is the tiered home class of `B_gamma3`
([r2-low-distance-next-506.md](r2-low-distance-next-506.md) Sec. 3.1,
audited PASS with display repairs applied there; the `L >= 410`
tier-B improvement of [r2-low-distance-final-506.md](r2-low-distance-final-506.md)
Thm. 3.4 is recorded as a remark in Sec. 5.3 and was outside this note's
original tag-5 home class).
The [subsequent tag-5 retune](r2-tier-b-shared-retune-506.md) transfers that
improvement to this selector and gives the updated home class and residual.

## 2. `X8'` on `W_band`: already fitted by `B*` (tag 2)

**Theorem 2.1 (fit; source facts + transfer).** The branch `B*` of
[r2-length-composite-506.md](r2-length-composite-506.md) Sec. 7
(audited: promise-certified on `W_band` after its Sec. 6 repairs) fits
the shared `VERIFY_u` under tag 2 (`R2-A`), with home class exactly
`W_band`, read count `N_8(B,L,u) = ceil(1536 B^4 (u+1)/L)`, constants
`C_{0,8} = 10^8` and `c_8 = 215040000`, and worst-case `O(nL)` work.
Both (P-complete) on `W_band` and (P-sound) for every truth are
therefore available under the shared verifier, and the composition of
Sec. 5 is unconditional on `W_band` with this `c_8`.

*Proof.* `B*` is within the audited branch table of
[shared-verify-composition-506.md](shared-verify-composition-506.md)
Sec. 3.1 (tag 2, `N_q`, `C_0`, `c_q` as quoted there from
[r2-length-composite-506.md](r2-length-composite-506.md) Thm. 7.1). Its
certificate is `(tag 2, g, c, payload)` with `c` the sparse spectrum of
`g` and the payload the audited block data; `check_2` is the audited
block/purity test with `Bcap` constant 1000 and the `WinSep` final
separation check. By the audited transfer (Theorem 3.1/Corollary 3.2
there, quoted in Sec. 1.2 above), (P-complete) and (P-sound) transfer
verbatim. The constant recomputes exactly: `ceil(x) <= 2x` for `x >= 1`,
`(u+1) <= 4u/3` for `u >= 3`, and `X5(2)` give
`N_8 <= 2 * 1536 * (4/3) * 52500 * N* = 215040000 * N*`
(verifier block A). `[]`

Remarks (exact scopes, not new claims).

1. The raw two-pass clustering `Clust` of
   [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
   Thm. 6.1 (audited PASS with repairs in
   [middle-band3-audit-506.md](middle-band3-audit-506.md)) is only
   `h`-correct: it emits no certificate. `B*` is `Clust` plus the
   deterministic guards and the purity certificate, and it is `B*` —
   not `Clust` alone — that fits tag 2. The composition3 status
   "`h`-correct on `W_band`; verified form OPEN" predates
   [r2-length-composite-506.md](r2-length-composite-506.md) and the
   shared-verifier note; at the current tip the verified form is the
   audited `B*`.
2. `W_band` is also covered by `B_gamma3` (tag 5), since
   `dmin >= 2L/5 - 1` implies every tier threshold
   (`13/50 < 29/100 < 8/25 < 7/20 < 2/5`; verifier block A). Tag 5 is
   scheduled in Sec. 5 for the strictly larger class `H_gamma3`;
   tag 2 is retained because `B*` has the smaller constants
   (`c = 215040000` versus `1.4 x 10^13`) and the exact home class.
3. The `(C1)` length-narrowing of
   [middle-band4-c1-length-506.md](middle-band4-c1-length-506.md)
   (audited; length only, `L >= 2^40`, `h <= L^2`) is **not** needed
   for `W_band` word recovery: `B*` recovers the word (hence the
   length) directly. `(C1)` alone certifies no word and is not used
   as a branch here.
4. `X8'` on the residual `R2_open` remains open (Sec. 5.3). Nothing in
   this section touches it.

## 3. `X7'` on `(D)+(A)-(E)`: fitted here under tag 0

This section follows the `SHORT`-tag pattern of
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) Sec. 2:
one fixed existing tag, an explicit abstain discipline, (P-sound)
re-derived for every truth, (P-complete) on the home subclass, all
constants absolute numerals. The tag needs no extension: the shared
core (tag 0, `STRUCT`) already accepts `(g, spectrum(g))`, and the
branch below emits exactly that. What is new here is the emission
discipline plus the (P-sound) assembly, which the source note does not
state (it is `h`-correct only, with `A^L` fallbacks).

### 3.1 The subclass and the branch definition

Fix the design constant `Q = 1` (general fixed `Q` in Sec. 3.5). Let
`P(S)` be the set of lengths of simple directed cycles of heavy edges
(edges of multiplicity at least two) of the length-`L` spectrum graph,
as in [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
Sec. 1, and define

```
(D)   h^4 >= L D  and  h^2 >= L^2 V^L        (D = 4^L, V = 3307/3136)
(A)   P(S) is empty
(B)   all elements of P(S) divide some integer p <= floor(L/2)
(C1)  |P(S)| <= 1 and every p in P(S) satisfies 4p+2 <= L
(E)   every p in P(S) satisfies p^2 >= L V^L
H7^0  = {S in C_506 : L >= 400, K <= |S| < K4, (D) holds, and
         at least one of (A), (B), (C1), (E) holds}
```

(`(D)` second clause is `h >= K` exactly, since `h >= ceil(x)` iff
`h >= x` for integer `h, x > 0`; verifier block B checks the integer
form. With `Q = 1`, clause `(C)` of the source note is `(C1)` here.)

**Branch `out_7`.** Run the deterministic estimator of
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Secs. 2-6
at confidence exponent `u` (in place of its `t`), with `C_Q = 2^25`
(Sec. 3.4), **with three changes, each only replacing an output by
abstention**:

1. every return of the fallback word `A^L` (guard failures in Sec. 2,
   empty/oversized eligible list, `m < 1`, pattern-construction
   failure, no majority, non-unique reciprocal) becomes `ABSTAIN`
   (no certificate emitted);
2. the explicit group-size guard `m >= 2^14 K_Q U^4 / L` (with
   `K_Q = 130` at `Q = 1`) is added before either fine method runs;
   if it fails, `ABSTAIN`;
3. on success (singleton eligible length, or large-gap majority, or
   short-pattern majority), emit `(g, C)` with `C = (0, g, c, ())`,
   `c` the sparse spectrum of `g` (tag 0; payload empty).

The branch uses only `(n, L, u)` and the reads. Its work is the source
note's `O_Q(nL + L)` accounting (Sec. 7 there; audited) with `Q = 1`
fixed, the two added guards are `O(1)` saturated comparisons, and
computing `c` costs `O(|g| L) = O(nL)`; hence worst-case `O(nL)` with
an absolute (Q=1) constant on every input. The envelope holds on every
emission: `|g| = H* <= U <= n+L+1` (`U` is searched over
`[0, n+L+1]`; on the guard-passing path `U >= L`, so `U <= n`), and
`support(c) <= |g|` by construction. `VERIFY_u` therefore accepts
every emitted pair by the shared core (Lemma 2.1 of the shared note);
tag 0 adds nothing.

Let `E` be the training event of the source note Sec. 2 (all
`|z_w - p(w)| < u0 = 1/(64U)`), `u` in place of `t`. The source proof
gives `Pr[E^c] <= 2^{-u-7}` whenever the training guard
`n1 >= 16384 U^2 V^L a` (`a = u + 2L + 8`) passes; `out_7` abstains
when it fails, so off-`E` emission is charged to this budget. On `E`
the source chain (audited) gives: `A` is the exact support, `h` is
eligible with true spectrum, every eligible spectrum differs from the
true one by nonnegative integer laps on disjoint heavy cycles, and
the varying-cycle lengths are a subset of `P(S)`.

### 3.2 (P-sound) for every truth

**Theorem 3.1 ((P-sound); proved here).** With
`C_{0,7} = 2^25 * 52500`, for every `L >= 2`, `B >= L`,
`S in C_506` with `|S| <= B`, every integer `u >= 3` and every
`n >= C_{0,7} N*(B,L,2^-u)`,

```
Pr[ out_7 returns a tag-0-verified (g,C) with g not a rotation of S ]
    <= 2^-u.
```

*Proof.* If any guard fails (including `n < 4`, `u > n`, `D > n/4`,
`U < L`, the training guard, the group-size guard, pattern
construction, or majority failure) the branch abstains, contributing
probability `0`. Assume all guards pass. Then `U >= h`: for `B > L`,
`nL >= C_{0,7} c_B B^4 u = C_Q B^4 u` (since
`C_{0,7} c_B = 2^25 = C_Q`), so `B` is feasible for `U` and
`U >= B >= h`; for `B = L`, `h = L <= U` by the `U >= L` guard. The
training event therefore has `Pr[E^c] <= 2^{-u-7}` (source Sec. 2
Bernstein chain; the guard `n1 >= 16384 U^2 V^L a` is exactly its
hypothesis, with `u0 = 1/(64U) <= 1/64` so
`2(V^L + 2V^L u0/3) <= 3V^L` and
`n1 u0^2/(3V^L) >= 16384 a/(3*4096) = 4a/3 > a` — verifier block B
checks the displayed constants).

Condition on `E` and the training block. The truth `h` is eligible.
Exactly one fine method can fire, in the branch's order, and each is
sound **for every truth** conditional on `E` and its own guard:

* *Singleton.* If the eligible list has one element, it is `h` on `E`
  (source Sec. 3), and its Euler spelling spells the true spectrum,
  hence is a rotation of `S` by the singleton-fibre promise.
* *Large-gap.* If the minimum consecutive eligible gap `Delta`
  satisfies `Delta^2 >= L V^L` (checked from training data), source
  Sec. 6 applies verbatim: the count-one word `w0` (existence from
  the kernel-checked singleton-spectrum guarantee cited there, valid
  for every `S in C_506`) has group means with variance `<= V^L`,
  separation `>= Delta/U^2` between reciprocal candidates, and the
  group-size guard gives per-group failure `<= 1/64`
  (`16 V^L U^4/(m Delta^2) <= 16 U^4/(mL) <= 1/64` since
  `m >= 2^14 K_Q U^4/L >= 1024 U^4/L`); majority over `g = u+4`
  groups fails with probability `<= 2^{-2g} <= 2^{-u-4}`.
* *Short-pattern.* If the pattern construction of source Sec. 4
  returns a pattern `P` (all its checks pass: lcm `<= L/2`, or
  `J <= Q` with `4p_i+2 <= L` and the fixed-placement annihilation
  scan), then on `E` the invariant `d_H = d` (source Sec. 4) holds,
  `d >= 1` is the true occurrence count of `P` in `S` (the
  constructing support word occurs in `S`), and source Sec. 5 gives
  `Var(Z) <= K_Q d^2/L` and majority failure `<= 2^{-u-4}` under the
  group-size guard (Chebyshev at `d/(16U^2)`: failure
  `<= 256 K_Q U^4/(mL) <= 1/64` per group). Soundness uses only that
  the returned `P` annihilates the varying cycles (verified by the
  scan) and `E`; it does not use `(A)-(E)`.

In all cases the emitted length `H*` equals `h` except with
conditional probability `<= 2^{-u-4}`, and then `g` is a rotation of
`S`. Total:

```
Pr[wrong verified output] <= 2^{-u-7} + 2^{-u-4}
                           = 2^-u (1/128 + 1/16) < 2^-u.   []
```

The two added guards (abstain on fallback, group-size guard) only
shrink the emission event. This is the point the source note does not
state: its `A^L` fallbacks, if certified, would break soundness;
with abstention they cannot. No hypothesis `(A)-(E)` or `(D)` is used
above; they enter only completeness (Sec. 3.3).

### 3.3 (P-complete) on `H7^0`

**Theorem 3.2 ((P-complete); proved here from the audited source).**
With `N_7(B,L,u) = ceil(C_Q B^4 u / L)`, `C_Q = 2^25`, and
`c_7 = 2 * C_Q * 52500 = 2^26 * 52500 < 1.4 x 10^13`, for every
`S in H7^0`, `B >= |S|`, `u >= 3` and `n >= N_7(B,L,u)` (so
`N_7 <= c_7 N*(B,L,2^-u)`), `out_7` returns a tag-0-verified rotation
of `S` with probability at least `1 - 2^-u`.

*Proof.* On `H7^0`, `B >= h > L`, so `X5(2)` gives
`N_7 <= 2 C_Q B^4 u/L <= 2 C_Q * 52500 * N* = c_7 N*` (ceil factor 2;
verifier block B). At `n >= N_7`: `U >= B >= h` (as in Sec. 3.2);
`D <= h^4/L <= n/(C_Q u) <= n/4` by `(D)` and `C_Q u >= 4`; all
dense guards of source Sec. 2 pass for `C_Q = 2^25` (the audited
chain needs `C_Q/9 >= 16384`, i.e. `C_Q >= 147456`, and
`a <= 3Lu`; block B); the group-size guard passes since
`m >= n/(2g) - 1` with `n >= C_Q U^4 u/L` and `C_Q` as in Sec. 3.4
(block B). On `E` (failure `<= 2^{-u-7}`) at least one fine method
fires and is correct except with probability `<= 2^{-u-4}`:

* `(A)`: `P(S)` empty, so the difference circulation is zero and the
  eligible list is the singleton `{h}`.
* `(E)`: every nonzero eligible difference contains a lap on a cycle
  of length `>= sqrt(L V^L)`, so every consecutive gap passes the
  large-gap guard and that method fires (source Sec. 6).
* `(B)`: the lcm of the varying periods divides the witnessing
  `p <= L/2`, so the lcm pattern construction succeeds (source Sec. 4).
* `(C1)`: `J <= 1` and `4p+2 <= L`, so the scan construction finds
  its pattern (source Sec. 4 existence proof, via primitivity).

The branch order (singleton, large-gap, pattern) is safe: whichever
method fires first is correct on `E` by Sec. 3.2, and the subclass
guarantees at least one fires. Emitted `(g, spectrum(g))` passes the
shared core; `|g| = h <= U <= n+L+1`. Total failure
`<= 2^{-u-7} + 2^{-u-4} < 2^-u`. `[]`

Together Theorems 3.1-3.2 say `out_7` is promise-certified under
Definition P on home class `H7^0` (at `L >= 400`; the same proof gives
`L >= 2`, but `L < 400` is already covered by `SHORT` in Sec. 5) with
`C_{0,7} = 2^25 * 52500`, `c_7 = 2^26 * 52500`, under the existing
tag 0. No new tag is introduced. This discharges the verified form of
`X7'` **on the subclass** `(D)+(A)/(B)/(C1)/(E)`; `X7'` on all of
`R3` remains open (Sec. 5.3).

### 3.4 The constant `C_Q = 2^25` at `Q = 1` (exact)

Conditions on `C_Q` from the proof above (all checked in verifier
block B): (i) `C_Q/9 >= 16384`; (ii) `m >= 2^14 K_Q U^4/L` from
`n >= C_Q U^4 u/L`, `m >= n/(2(u+4)) - 1`, `u/(u+4) >= 3/7`, with the
`-1` absorbed since `2^14 K_Q U^4/L >= 2` for `U >= L >= 2` — the
displayed sufficient condition is `C_Q >= 2^14 K_Q * 28/3` with
`K_Q = 130`, i.e. `C_Q >= 19899904` as a real; `2^25 = 33554432`
satisfies it with margin; (iii) `C_Q < 10^9` (dispatch envelope of
Sec. 5). `K_Q = 8Q^2R^2 + 2` with `R = 2^{2Q} = 4` gives `130`.

### 3.5 General fixed `Q`

For any fixed design constant `Q >= 1`, the same fit works on
`(D)+(A)-(E)` with `(C)` at that `Q`, with
`R = 2^{2Q}`, `K_Q = 8Q^2R^2 + 2`,
`C_Q(Q) = 2^25` replaced by any integer `>= max(9*16384,
ceil(2^14 K_Q * 28/3))`, `C_{0,7}(Q) = C_Q * 52500`,
`c_7(Q) = 2 C_Q * 52500`. Only the `Q = 1` numerals are used in the
composition of Sec. 5 (the home class is correspondingly the
`(C1)` subclass). Claiming the numerals for general `Q` would require
rechecking (ii) at that `Q`; the formula above is the exact sufficient
condition displayed, not a proved numeral for `Q >= 2`.

## 4. `X9'` subclasses: (P-complete) transfers, (P-sound) does not

### 4.1 The transfer lemma (proved here)

**Lemma 4.1.** Let `E` be a deterministic (or randomized with fixed
coins) length-blind estimator, worst-case `O(nL)` work, that on a home
class `H0 subset C_506` outputs a rotation of `S` with probability
`>= 1 - 2^-u` whenever `n >= N_E(B,L,u) <= c_E N*(B,L,2^-u)`
(`B >= |S|`, integer `u >= 3`), and emits a distinguished fallback
token exactly on its guard-failure paths (paths the source proof
shows are not taken on the good event). Define `out_q` to run `E`
(at exponent `u`, resp. `u+1` where the source error is `delta/2`)
and: emit `(g, (0, g, spectrum(g), ()))` iff `E` completes on its
main path; otherwise `ABSTAIN`. Then `out_q` satisfies (P-complete)
on `H0` under the shared verifier (tag 0) with
`N_q = N_E` (resp. the `u+1` scale, absorbed in `c_E` by `X2'(c)`
factors `<= 5`). No (P-sound) conclusion follows from this lemma.

*Proof.* On the good event (probability `>= 1 - 2^-u` by hypothesis,
after absorbing the source's `delta/2` into the exponent shift),
`E` completes on its main path and outputs a rotation `g` of `S`;
`out_q` emits its spectrum-certified pair, accepted by tag 0, with
`|g| <= n+L+1` by the source work guards (each source estimator
bounds its output length by its ceiling `U`/`Bcap`). Work is `E`'s
plus `O(|g|L)`. `[]`

Each subclass below is audited `h`-correct with explicit main-path/
fallback structure, so Lemma 4.1 applies. In each case (P-sound) for
the resulting `out_q` is **open**, for the exact reason stated; the
source estimators' fallback paths, if certified, would violate
(P-sound) outright, which is why the lemma replaces them by
abstention. What remains uncontrolled is the main path itself on
truths outside the home subclass: none of these estimators has a
candidate-only gap lemma (contrast `B*` Sec. 5, `B_gamma3` Sec. 3.3,
`G*` Sec. 4, where the purity/prefix certificate is proved for every
rival truth). All three homes below lie in `R1` (`L < h < 6L/5`), so
`B > L` on the home class and `X5(2)` pays every `O(L^3 u)` scale
(`B^4/L >= L^3`); sample constants below are generous numerals
dominating the source displays, each `<< 2^4140` (verifier block C).

### 4.2 Bounded ambiguity `Q0 <= 6`: (P-complete) only

Source: [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
(audited; premise `(A)`: subgroup `H0 <= Z_h` of order `<= Q0` with
`D_s >= 2k + 12(Q0+1) a_h` outside `H0`, `5h < 6L`, `1 <= Q0 <= 6`).
The estimator is parameterized by the design bound `Q0`: its
threshold grid and separation coefficient `12(Q0+1)lambda^2 - lambda
> 8Q0 + 7` (verifier block C) are proved at that `Q0`, and a truth
satisfying `(A)` only at a smaller `Q0'` with its weaker separation
need not satisfy the `Q0`-grid analysis. The fit is therefore a
**family of six sub-branches** `out_{9,Q0}`, `Q0 = 1..6`, each with
home class `(A_{Q0})` in `R1`. By Lemma 4.1 each is (P-complete)
under tag 0 at `N_q <= 2^38 L^3 u` (generous: length-certification
`(m+1)g` with `m = 2^28 (Q0+1)^2 L^3 <= 49 * 2^28 L^3` dominates;
block C), hence `c_q <= 2^38 * 52500 << 2^4140`.

(P-sound) obstruction (exact). The anchor mass estimates `#close/h`
for the (random) anchor; on the home class the stable-threshold step
identifies the pair `(c_j, h)` with `c_j <= Q0`, using that band
rationals `c/h` (`c <= 6`) are separated by `> 1/(4L^2)` (source
Sec. 4). Off the home class the close-set size `c_a` is uncontrolled:
e.g. mass `7/h_true` aliases **exactly** to `6/hhat` with
`hhat = 6 h_true/7`, and `hhat` lies in the band whenever
`h_true in [7L/6, 6L/5)` (exact arithmetic, verifier block D;
`L = 1000`, `h_true = 1190`, `hhat = 1020`). The second-half generator
then runs at the wrong length with no off-premise guarantee, and
tag 0 cannot detect it. Whether a primitive singleton-fibre truth
realizes the alias with majority anchors is **open**; the aliasing is
proved, the witness is not. (P-sound): **OPEN**. Not scheduled.

### 4.3 Separated: (P-complete) only

Source: [separated-length-certificate-506.md](separated-length-certificate-506.md)
(audited; premise `(A)`: `D(S) >= 2k + 5 a_h`, `5h < 6L`). Lemma 4.1
applies (main path: length certificate on the first half, then the
#533 single-proposed-length generator on the second half; fallback
full-length generator replaced by abstention). (P-complete) under
tag 0 at `N_q <= 2^21 L^3 u` (generous domination of
`(m+1)g`, `m = 2^18 L^3`; block C).

(P-sound) obstruction (exact). Off `(A)`, the anchor success
probability is `m_a/h` with `m_a` the anchor's close-set size. For
`m_a >= 2` in the band, `h/m_a < 3L/5 < L`, so group outputs fall
back to `L` (arithmetic, block D) — with abstention discipline this
is sound but useless; for `m_a = 1` anchors the length is right but
the #533 generator's alignment proof needs `(A)` itself, and no
candidate-only separation is proved for it. The source estimator's
certified fallback (full-length generator at `h = L` on guard
failure) would emit wrong verified words on every `h > L` truth, so
abstention is necessary, and the remaining gap is exactly the
generator's off-premise behaviour. (P-sound): **OPEN**. Not scheduled.

### 4.4 Gap-elimination markers: (P-complete) only

Source: [gap-elimination-markers-506.md](gap-elimination-markers-506.md)
(audited; premise: `3h < 4L` and some labelled pattern on `r <= 3`
offsets occurs exactly once). Lemma 4.1 applies (main path:
elimination discovery, denominator certification, letter recovery;
all fallbacks replaced by abstention). (P-complete) under tag 0 at
`N_q <= 2^30 L^3 u` (generous domination of the three stages:
selection `32768 L^2 (u+j+8)` per round, certification
`2^14 * 5860 L^3` per group, recovery `131072 L^2 (u + log)`; block C,
using `(ceil log2 L)^2 <= 8L`).

(P-sound) obstruction (exact). Inside the premise band
`h < 4L/3`, a selected pattern of count `c >= 2` is rejected a.s. by
the denominator round (`h/c < 2L/3 < L`, outside the accepted band;
block D) — this part of the argument is general. But (P-sound)
quantifies over **all** truths `|S| <= B`, including `h >= 4L/3`:
there `c = 2` with `h = 2L` gives `h/c = L`, inside the accepted
band, and letter recovery at the wrong length `L` emits a certified
wrong word. The discovery survivor off-premise (no count-one marker)
is uncontrolled by the halving lemma, whose hypothesis is a
nonempty good arm set. A concrete primitive singleton-fibre witness
with `h = 2L`, no unique `r <= 3` pattern, and a `c = 2` survivor is
**not exhibited**; the aliasing arithmetic is proved, the witness
is open. (P-sound): **OPEN**. Not scheduled.

### 4.5 Partial rotation ambiguity: does not fit

Source: [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
(audited; `Q <= 31`, premise `(A)` with separation
`>= 2k + 5 a_h` outside an order-`<= Q` subgroup, `5h < 6L`). The
source output is a **candidate list**, one word per proposed length,
with correct inclusion at the true length and **no selector** (its
Secs. 1, 5: "candidate inclusion only"). Lemma 4.1 does not apply:
there is no single-output main path. Any single-output reduction
must select one list entry from the reads alone; wrong-length
entries are never rotations of the truth (lengths differ), and no
`O(nL)` selection rule with a proved error bound is known — the
likelihood selector is exactly the open `(LOW-ML'-ALG)` /
`(LOW-D)` problem of [r2-low-distance-next-506.md](r2-low-distance-next-506.md)
Sec. 5 (audited OPEN; enumeration ML is superlinear and conditional
on `(LOW-D)`). Verdict: **(P-complete) not proved; exact reason:
candidate inclusion without a proved selector**. This is not an
impossibility claim. Not scheduled. (Filtered-spectrum `(C)` is
unaudited and skipped per packet.)

## 5. Restated composition

### 5.1 Family, dispatch, constants

The selector is that of [shared-verify-composition-506.md](shared-verify-composition-506.md)
Sec. 4.1 as restated in [short-read-shared-verify-506.md](short-read-shared-verify-506.md)
Sec. 5.1 (independent gates, first verified certificate in fixed
order, else `A^L`; design `s = 4`, `u = ti + 4`), with the shared
verifier (tags `0`-`5`, `10`) and dispatch constants `G = 10^9`,
`G_= = 10^5`. The **unconditional** family scheduled at `L >= 400` is

```
G* (tag 0, R4),  B_R1* (tag 1, W_R1),  B* (tag 2, W_band),
B_gamma3 (tag 5, H_gamma3),  out_7 (tag 0, H7^0)
```

(`k = 5`; at `L < 400`: `G*`, `SHORT`, `k = 2`). `out_7` is gated by
`U >= K` (the `R3` gate); on `H7^0` at the promise scale `U >= B >= h
>= K` by Sec. 3.2, and its scale coefficient `C_Q = 2^25 < 10^9 = G`
(block B) keeps it inside the dispatch envelope. The X9' branches of
Sec. 4 are **not scheduled**: lacking (P-sound), scheduling them
would void the union bound. Constants
(`C_0`, `c_q`): `G*` `2^42`, `2^42`; `B_R1*` `10^8`, `215040000`;
`B*` `10^8`, `215040000`; `B_gamma3` `10^13`, `1.4 x 10^13`;
`out_7` `2^25 * 52500`, `2^26 * 52500`; `SHORT` `2^4096`, `2^4140`.

**Lemma 5.1 (bookkeeping; exact).** `C_0^comp = 2^4148` dominates
`125 C_{0,q}` and `125 c_q` for every scheduled branch, `(4/3)G/c_B =
7 x 10^13`, and `4 G_= / c_= = 4 x 10^13` (verifier block E; the
binding term is `SHORT`: `125 * 2^4140 < 2^4147 < 2^4148`).

### 5.2 Unconditional composition

**Theorem 5.2 (unconditional on `U_aud''`).** Let

```
U_aud'' = {L < 400}  union  R4  union  W_R1  union  H_gamma3
           union  W_band  union  H7^0.
```

For every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every
`S in C_506` with `|S| <= B` and `S in U_aud''`, and every
`n >= 2^4148 N*(B,L,delta)`, the selector of Sec. 5.1 returns a
rotation of `S` with probability at least `1 - delta`, in worst-case
`O(nL)` word-RAM work. Hence the least integer read count with error
`<= delta` satisfies `N_A <= ceil(2^4148 N*) <= 2^4149 N*`, and the
final absolute constant is **`C = 2^4149`** (unchanged from
[short-read-shared-verify-506.md](short-read-shared-verify-506.md)).

*Proof.* Repeat the proof of Theorem 5.2 of the short-read note
(audited) with two additions. (i) At `L >= 400`, `W_band subset
H_gamma3` is already covered; `B*` (tag 2) is redundant there but
harmless (`k = 5 <= 15`, so `(k+1) 2^{-ti-4} <= 2^{-ti}` still
holds). (ii) On `H7^0 subset R3`, `out_7` is scheduled (`U >= K`
gate, Sec. 5.1) and affordable:
`N_7 <= c_7 N*(B,L,2^-u) <= 125 c_7 N*(B,L,t) <= 2^4148 N* <= n`
by Lemma 5.1 and `X2'(c)`; its (P-complete) is Theorem 3.2 and its
(P-sound) at the true `(S,B,n,u)` is Theorem 3.1 (the threshold
`C_{0,7} N* <= 125 C_{0,7} N*(B,L,t) <= n` likewise). Every other
scheduled branch is unchanged, with (P-complete)/(P-sound) as in the
audited composition. The selector error is at most
`(k+1) 2^-u <= 16 * 2^{-ti-4} = 2^{-ti} <= delta`; work is `k`
branch calls plus `k` verifications, `O(nL)` by the audited
Theorem 2.2 (tags 0-5, 10) and Sec. 3.1 here. The `+1` ceiling step
is as in Sec. 4.1 of the short-read note (`N* >= 1`). `[]`

**Corollary 5.2'.** At `L >= 400` the unconditional set strictly
grows by `H7^0` relative to `U_aud'` of the short-read note, and by
nothing else: the X9' (P-complete)-only branches of Sec. 4 add no
truths to the unconditional set.

### 5.3 Exact conditional completion and remaining opens

**Theorem 5.3 (conditional).** Assume at every `L >= 400` the
following are supplied by branches fitting the shared verifier with
constants in the envelope of Lemma 5.1: `X7'` on `R3 \ H7^0`;
`X8'` on `R2_open`; `X9'` on `R1 \ W_R1`; `X10'` on `R0`. Then the
selector achieves `N_A <= 2^4149 N*` for every truth, as in Theorem
5.3 of the short-read note (proof unchanged; `R0`-`R4` partition,
`G*`/`B_R1*`/`B_gamma3`/`out_7` covering their classes). No part of
the assumption is proved here.

Remaining open list (exact; nothing is hidden in "etc."):

* **`X7'` residual:** `R3 \ H7^0` at `L >= 400` — truths violating
  `(D)`, or violating all of `(A)`, `(B)`, `(C1)`, `(E)` (including
  `(C)` with `|P(S)| >= 2` at `Q = 1`, intermediate periods outside
  `(B)`/`(C1)`/`(E)`). General fixed-`Q` `(C)` fits by Sec. 3.5 with
  `Q`-dependent constants; covering all `Q` uniformly is open.
* **`X8'` residual:** `R2_open = {400<=L<1000, dmin < 8L/25-1} union
  {1000<=L<4000, dmin < 29L/100-1} union {L>=4000, dmin < 13L/50-1}`,
  containing `F_L` (`dmin = 2`) and the low-separation `(C1)` family.
  Remark: tier B at `29/100` is proved from `L >= 410` in
  [r2-low-distance-final-506.md](r2-low-distance-final-506.md)
  (audited), but the shipped tag 5 uses `1000`; closing
  `410 <= L < 1000` in the shared tag is a retune, not done here.
  `(LOW-D)`, `(LOW-D-C1)`, `(LOW-ML'-ALG)` remain open there.
* **`X9'`:** `(P-sound)` for bounded-ambiguity `(A_{Q0})`, separated,
  and gap-marker subclasses (Sec. 4 obstructions); a proved selector
  for partial-rotation candidate lists; filtered-spectrum (skipped,
  unaudited); and in all cases a branch covering all of
  `R1 \ W_R1` (none exists).
* **`X10'` at `L >= 400` (`R0`):** unchanged — only slices
  (`H_V`, balanced ACAG at `B = L`) are audited in the shared
  composition; no `O(nL)` decoder for all primitive length-`L` words.
* **Near-periodic route** (`H_q^NP cap R0`): marginal band,
  high-frequency total `>= 2`, `R2` concentration/bias control, full
  (P-sound) — unchanged, inside `R0`.
* **The shared verifier is not sound by itself** (tag 0 accepts every
  spectrum-consistent word); each branch keeps its own (P-sound).
* **Lean / manuscript / audit of this note:** nothing formalized or
  changed; this note is unaudited.

## 6. Finite verifier

`python3 docs/research/verify_506_long_read_branches_shared_verify.py`
(5153 exact checks; runs in seconds) checks:

* **A** `X8'` constants: `c_8 = 215040000` recomputation, tier chain
  `13/50 < 29/100 < 8/25 < 7/20 < 2/5`, `B_gamma3`/`B_gamma2`
  `C_0` ratios `40/21`, `400/63`.
* **B** `X7'` at `Q = 1`: `K_Q = 130`, `C_Q = 2^25` conditions
  (`C_Q >= 9*16384`; `C_Q >= 2^14 K_Q * 28/3`; `C_Q < 10^9`),
  failure sum `1/128 + 1/16 < 1`, `c_7`/`C_{0,7}` values and envelope,
  Bernstein constants, `g <= 7u/3`, and `(D)`-second-clause
  `h >= K` equivalence for `L = 2..20`.
* **C** `X9'` scales: separated ratio, gap-marker stage constants
  (`2^14*5860`, `32768`, `131072`) and `(ceil log2 L)^2 <= 8L` grid,
  bounded-ambiguity `C_Q` worst case and separation/Chebyshev
  constants for `Q0 = 1..6` including the `Q = 7` collision.
* **D** Aliasing arithmetic: separated `h/2 < L`; bounded-ambiguity
  `7/1190 = 6/1020` in band at `L = 1000`; gap-marker
  `(4L/3)/2 < L` versus `h/c = L` at `h = 2L, c = 2`.
* **E** Composition: `16 >= k+1` for `k = 2, 5`; `125 * c_q <
  2^4148` for every scheduled branch; ceiling `2^4148 + 1 <= 2^4149`;
  dispatch terms; exact `K >= 6L/5` (`L = 2..30, 400..405, 1000`) and
  `K < K4` spot checks.

The script checks finite arithmetic and small instances; the
analytical steps are the proofs above and the audited branch theorems.

## Ledger

* **Question.** For each audited `h`-correct subclass at `L >= 400`,
  either prove (P-complete) under Definition P/V with the shared
  `VERIFY_u` (existing tag or one new tag, `O(nL)`, absolute
  constants) so the composition becomes unconditional there with an
  explicit constant, or give the exact reason it fails; restate the
  composition (unconditional set, final constant, remaining opens).
* **Result.** `X8'` on `W_band`: already fitted by `B*` (tag 2),
  `c_8 = 215040000`, both halves audited (Sec. 2). `X7'` on
  `(D)+(A)-(E)`: fitted here under existing tag 0 with abstain
  discipline at `Q = 1` — (P-complete) on `H7^0` and (P-sound) for
  every truth, `C_Q = 2^25`, `c_7 = C_{0,7}` numerals in Sec. 3;
  the composition is unconditional on `H7^0`. `X9'`: bounded
  ambiguity `Q0 = 1..6`, separated, and gap-marker subclasses get
  (P-complete) only under tag 0 (Lemma 4.1); their (P-sound) is open
  with exact aliasing/generator obstructions (Sec. 4, block D
  arithmetic); partial rotation ambiguity does not fit (candidate
  list, no selector). Composition restated: unconditional on
  `{L<400} union R4 union W_R1 union H_gamma3 union W_band union
  H7^0` with unchanged `C = 2^4149`; remaining opens listed exactly
  in Sec. 5.3. Filtered-spectrum skipped (unaudited). No milestone
  completion, no lower bound, no Lean, no manuscript change.
* **Epistemic class.** New analytical fits (Sec. 3 both halves;
  Sec. 4 (P-complete) transfers) conditional on audited imports at
  their scopes; source-fact citations (Sec. 2); exact finite
  computations (companion script); explicitly labelled opens
  (Sec. 4 (P-sound)s, Sec. 5.3). Not an audit, not a Lean result.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*`
  comparator knows `B` not `h`; `t, u >= 3`; Definition P/V; audited
  branch statements at corrected scopes; `s = 4` design exponent.
* **Evidence.** Proofs in Secs. 2-5; audited notes of Sec. 1.3;
  `verify_506_long_read_branches_shared_verify.py` (5153 checks).
* **Failed approaches.** Certifying source fallbacks (the `A^L` /
  full-length-generator fallbacks emit wrong verified words; fixed
  by abstention, Sec. 3.1). Treating `Clust` alone or `LenCert`
  alone as certified branches (no certificate / length only).
  Treating (P-complete) as promise-certification (Sec. 4 branches
  remain unscheduled). Scheduling (P-complete)-only branches.
  Reading the `8/25 @ 400` tier as covering `R2_open`. Claiming
  `Q >= 2` numerals for Sec. 3 without rechecking.
* **Recommended next packet.** (i) Independent audit of this note,
  especially Sec. 3.2's fine-method soundness assembly and Sec. 5's
  constants. (ii) A candidate-only gap lemma for one X9' subclass
  (separated or gap-marker), or a concrete aliasing witness
  (Sec. 4.2/4.4). (iii) Tier-B retune to `L >= 410` in tag 5.
  (iv) `X7'` residual beyond `(C1)` (fixed `Q >= 2` numerals).
* **Branch and commit.** `research/506-s49-x789cert-20261212`, based
  on `origin/optimal-noisy` at `aae3480`; this note and its verifier
  are committed on the branch (signed).
