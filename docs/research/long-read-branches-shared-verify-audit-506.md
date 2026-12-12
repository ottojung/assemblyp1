# Independent audit of the long-read shared-verify note (`X7'`, `X8'`, `X9'` at `L >= 400`) (#506, milestone 2)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-x789audit-20261212`, based on `origin/optimal-noisy` at
`aae3480`. The audited packet is
`docs/research/long-read-branches-shared-verify-506.md` (759 lines) together
with `docs/research/verify_506_long_read_branches_shared_verify.py`
(233 lines), fetched from `origin/research/506-s49-x789cert-20261212` at
`ba726b9`; the audited branch was not edited. I did not write the audited
note. Exactly `epsilon = 1/20`; no Lean; no manuscript change; no milestone
completion is claimed here (the audited note claims none either).

Context read on `origin/optimal-noisy` (newest tip pulled: `aae3480`):
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) with
[short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md),
[dense-long-read-sound-506.md](dense-long-read-sound-506.md) with
[dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md), and
the branch notes the audited note cites with their audits:
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md),
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md),
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md),
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
[separated-length-certificate-506.md](separated-length-certificate-506.md),
[gap-elimination-markers-506.md](gap-elimination-markers-506.md),
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md),
[r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md),
[r1-length-composite-506.md](r1-length-composite-506.md) with
[r1-length-composite-audit-506.md](r1-length-composite-audit-506.md),
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) with
[r2-low-distance-next-audit-506.md](r2-low-distance-next-audit-506.md), and
[filtered-spectrum-506.md](filtered-spectrum-506.md) (status only). The scope
lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon = 1/20`, unknown `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented common-length reads,
estimator gets neither `h` nor `B`, target `N_A <= C N*` uniformly in
`B >= L`, `0 < delta <= 1/8`, worst-case `O(nL)` word-RAM).

Companion finite check:
[`verify_506_long_read_branches_shared_verify_audit.py`](verify_506_long_read_branches_shared_verify_audit.py)
(standard library only, exact integers and `Fraction`s, no floating point, no
randomness, no import of the audited verifier or of any shipped verifier). It
prints `OK: 14978 long-read-branches-shared-verify audit checks passed`.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | `X8'` on `W_band`: `B*` under tag 2 supplies both halves with audited statements; `c_8 = 215040000` | **PASS** (Sec. 1) |
| 2 | `X7'` on `(D)+(A)-(E)` under tag 0 with abstain discipline at `Q = 1`: `(P-complete)` on `H7^0`, `(P-sound)` for every truth, `C_Q = 2^25`, no hidden `L`/`B`/`h` dependence | **PASS with one display repair** (Sec. 2; the numeral `19899904` in Sec. 3.4 of the note is not `2^14 K_Q 28/3 = 59637760/3`; the checked inequality uses the correct fraction and `C_Q = 2^25` satisfies it) |
| 3a | `X9'` bounded ambiguity `Q0 <= 6`: `(P-complete)` only, `(P-sound)` open, aliasing obstruction not impossibility | **PASS** (Sec. 3.2) |
| 3b | `X9'` separated: `(P-complete)` only, `(P-sound)` open, generator obstruction | **PASS** (Sec. 3.3) |
| 3c | `X9'` gap-elimination markers: `(P-complete)` only, `(P-sound)` open, aliasing obstruction | **PASS** (Sec. 3.4) |
| 3d | `X9'` partial rotation does not fit; filtered-spectrum skipped | **PASS** (Sec. 3.5) |
| 4 | Restated composition unconditional on `{L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^0`, `C = 2^4149` unchanged; remaining open list complete | **PASS** (Sec. 4) |
| 5 | Verifier runs and is exact; merge safety | **PASS with one minor note**: it runs (5153 checks) and every load-bearing check is exact, but one redundant `float` comparison remains in an "exact" block (Sec. 5.1); merge safety **PASS** (clean `merge-tree` into `aae3480`, no merge commits in `origin/optimal-noisy..ba726b9`, two files added) (Sec. 5.2) |

No fatal error was found. The single repair and the single note are local and
change no conclusion.

## 1. `X8'` on `W_band`: already fitted by `B*` (tag 2)

The audited note's Theorem 2.1 says `B*` of
[r2-length-composite-506.md](r2-length-composite-506.md) Sec. 7 fits the
shared verifier under tag 2 with home class exactly `W_band`,
`N_8(B,L,u) = ceil(1536 B^4 (u+1)/L)`, `C_{0,8} = 10^8` and
`c_8 = 215040000`.

* **Both halves are audited.** Theorem 7.1 of the source states promise
  certification on `W_band` with exactly those constants. The independent
  [r2-length-composite-audit-506.md](r2-length-composite-audit-506.md) gives
  verdict 4a **PASS with stated repairs** for `(P-complete)` and 4b **PASS in
  the Definition P scope** for `(P-sound)`, and its headline is that
  "the promise-certified branch `B*` on `W_band` stands after the repairs".
  The audit was of `932b3f8`; I checked that the copy on
  `origin/optimal-noisy` differs from that commit only in its status line
  (`git diff` shows one hunk at the top of the file). The shared table
  [shared-verify-composition-506.md](shared-verify-composition-506.md)
  Sec. 3.1 quotes the same row (tag 2, `Bcap` 1000, `WinSep`), and its
  Theorem 3.1/Corollary 3.2 transfer is itself audited.
* **The constant recomputes exactly.** `ceil(x) <= 2x` for `x >= 1`,
  `u+1 <= 4u/3` for `u >= 3`, and `X5(2)` `N* >= B^4 u/(52500 L)` give
  `N_8 <= 2 * 1536 * (4/3) * 52500 N* = 4096 * 52500 N* = 215040000 N*`
  (my verifier block A1 checks `4096*52500 = 215040000` and the equivalent
  `2*1536*4*52500 = 3*215040000`).
* **The `H_gamma3` inclusion is correct.** `W_band` is
  `WinSep(2/5 - 1/L)`, i.e. pairwise window Hamming `>= 2L/5 - 1`; each
  `H_gamma3` tier threshold is at most `2/5`
  (`13/50 < 29/100 < 8/25 < 7/20 < 2/5`), so `W_band subset H_gamma3`.
  `B*` is redundant for coverage (tag 5 covers it) but harmless and has the
  smaller constant; the note says exactly this.
* **The two remarks about `Clust` and `LenCert` are accurate.** The
  `Clust` theorem is `h`-correct on `WinSep` and emits no certificate
  ([middle-band3-audit-506.md](middle-band3-audit-506.md) passes the (O0)
  clustering theorem with repairs), and `LenCert` is length-only at
  `L >= 2^40`, `h <= L^2`
  ([middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) Theorem
  2.1, audited in [middle-band4-audit-506.md](middle-band4-audit-506.md)).

## 2. `X7'` on `(D)+(A)-(E)`: new fit under tag 0 at `Q = 1`

### 2.1 Branch definition and the abstain discipline

`out_7` runs the deterministic estimator of
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) at
exponent `u` with `C_Q = 2^25`, replaces every `A^L` fallback by
`ABSTAIN`, adds the group-size guard `m >= 2^14 K_Q U^4/L`, and on success
emits `(0, g, spectrum(g), ())`. That is a legitimate tag-0 certificate: the
shared core accepts `(g, spectrum(g))` and tag 0 adds nothing.

I checked the fallback inventory of the source against the replacement
list: guard failures in Sec. 2, the difference-graph failure in Sec. 3,
pattern construction in Sec. 4, `m < 1`/`z <= 0`/ineligible rounding in
Sec. 5, no majority or non-unique reciprocal in Sec. 6, and the final
"return `A^L` if no branch is applicable". The `H_- = H_+` Euler spelling is
a success path, not a fallback; off the training event `E` it can be wrong,
which is charged to `E` in Sec. 2.2. I found no fallback path left
uncertified.

### 2.2 `(P-sound)` for every truth (Section 3.2 assembly)

I re-derived the assembly.

* Every guard failure abstains, contributing probability `0`.
* Assume the guards pass. `U` is the branch-internal ceiling
  `max{u0 : C_Q u0^4 u <= nL}`. For `B > L`,
  `nL >= C_{0,7} c_B B^4 u = C_Q B^4 u`, so `U >= B >= h`; for `B = L`,
  `U >= L = h` by the `U >= L` guard. (`C_{0,7} c_B = 2^25` exactly.)
* Training event: the guard `n1 >= 16384 U^2 V^L a`, `a = u+2L+8`, is
  exactly Bernstein's hypothesis; `u0 = 1/(64U) <= 1/64` gives
  `2(V^L + 2V^L u0/3) <= 3V^L`, and
  `n1 u0^2/(3V^L) >= 16384 a/(3*4096) = 4a/3 > a`. Hence
  `Pr[E^c] <= 2^{-u-7}`.
* On `E`, the truth `h` is eligible, `A` is the true support, the monotone
  chain confines every eligible spectrum to laps on disjoint heavy cycles,
  and the varying cycle lengths lie in `P(S)`. The three fine methods:
  * singleton: the single eligible length is `h`, and the Euler spelling of
    the true spectrum is a rotation of `S` by the singleton-fibre promise;
  * large gap: `Delta^2 >= L V^L` gives separation `>= Delta/U^2` for the
    reciprocals, `Var <= V^L/m`, and Chebyshev at `Delta/(4U^2)` gives
    per-group failure `16 V^L U^4/(m Delta^2) <= 16 U^4/(mL) <= 1/64`;
  * short pattern: `Var(Z) <= K_Q d^2/L`, Chebyshev at `d/(16U^2)` gives
    `256 K_Q U^4/(mL) <= 1/64` per group.
  A majority over `g = u+4` groups fails with probability at most
  `2^g (1/64)^{g/2} = 2^{-2g} <= 2^{-u-4}`.
* Total `2^{-u-7} + 2^{-u-4} = 2^-u (1/128 + 1/16) < 2^-u`.

The proof uses neither `(D)` nor `(A)-(E)`; those enter only completeness.
One wording point: the group mean's variance is `V^L/m`, not `V^L` (the
note's phrase "group means with variance `<= V^L`"), but the displayed
failure bound uses the correct `m`-scaled form. Not a defect.

### 2.3 `(P-complete)` on `H7^0`

`H7^0` is `{S in C_506 : L >= 400, K <= |S| < K4, (D), and at least one of
(A),(B),(C1),(E)}`; it is a subclass of `R3`, so `B >= h > K > L`. With
`N_7 = ceil(C_Q B^4 u/L)`:

* `N_7 <= 2 C_Q B^4 u/L <= 2 C_Q 52500 N* = c_7 N*`, and
  `c_7 = 2^26 * 52500 = 3523215360000 < 1.4 x 10^13`.
* At `n >= N_7`: `U >= B >= h`; `D <= h^4/L <= U^4/L <= n/(C_Q u) <= n/4`
  by `(D)` and `C_Q u >= 4`; the training guard follows from
  `C_Q/9 >= 16384` and `a <= 3Lu`; the group-size guard from
  `C_Q >= (14/3) 2^14 K_Q` (the `-1` is absorbed since `U >= L >= 2`).
* On `E`, each of `(A)`, `(E)`, `(B)`, `(C1)` forces one fine method to
  fire: `(A)` empties `P(S)` so the eligible list is `{h}`; `(E)` makes each
  gap contain a lap of length `>= sqrt(L V^L)`; `(B)` gives an lcm
  `<= floor(L/2)`; `(C1)` is `J <= 1` with `4p+2 <= L`, so the scan
  construction applies (the `W-1 >= 2p` arithmetic is `4p+2 <= L`).
* Failure `< 2^{-u-7} + 2^{-u-4} < 2^-u`.

### 2.4 Constants and hidden dependence

`C_Q = 2^25 = 33554432` (verifier block B): condition (i)
`C_Q >= 9*16384 = 147456`; condition (ii)
`C_Q >= 2^14 K_Q 28/3 = 59637760/3 ~= 19879253.33`; condition (iii)
`C_Q < G = 10^9`. `K_Q = 8Q^2 R^2 + 2 = 130` at `Q = 1`, `R = 2^{2Q} = 4`.
`C_{0,7} = 2^25*52500 = 1761607680000` and
`c_7 = 2^26*52500 = 3523215360000`.

Every constant is absolute. The only `L`, `B`, `h` occurrences are the
allowed interface ones: the home class, `h <= B`, and `N*(B,L,2^-u)`.
I also checked that `C_Q u <= G ti` for `ti >= 3`
(`2^25 * 7/3 ~= 7.8 x 10^7 < 10^9`), so the branch-internal ceiling is at
least the dispatch ceiling; in the composition both are at least `B` anyway
(`X1'(3)` for the dispatch one).

### 2.5 Display repair

Sec. 3.4 of the note says the condition is `C_Q >= 19899904` as a real. The
correct value of `2^14 K_Q 28/3` is `59637760/3 ~= 19879253.33` (my
verifier block B3 checks both the correct fraction and that it differs from
`19899904`). The audited verifier checks the correct fraction, so nothing in
the proof or in the finite checks depends on the wrong numeral;
`C_Q = 2^25` exceeds either value.

## 3. `X9'` subclasses

### 3.1 The transfer lemma

Lemma 4.1 is correct as stated: on the good event the source estimator
completes on its main path and outputs a rotation; `out_q` emits
`(g, spectrum(g))`, which tag 0 accepts by the shared core (Lemma 2.1 of
[shared-verify-composition-506.md](shared-verify-composition-506.md)); the
output length is bounded by the source's ceiling, hence `<= n+L+1`; work is
`O(nL)`. It explicitly concludes no `(P-sound)`. The note's reading remark
that `(P-complete)` alone does not make a branch promise-certified is
exactly Definition P ([composition3-promise-506.md](composition3-promise-506.md)
Sec. 3.2), and the three X9' branches are correctly **not scheduled**.

### 3.2 Bounded ambiguity `Q0 <= 6`

The source premise `(A)` in
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
is `D_s >= 2k + 12(Q+1)a_h` outside an order-`<= Q` subgroup with
`5h < 6L`, `1 <= Q <= 6`; the note quotes it correctly. Its length
certificate uses `m = 2^28 (Q+1)^2 L^3` and `g = t+2` groups, so at exponent
`u` the audited scale `N_q <= 2^38 L^3 u` is generous: the worst case is
`2(49*2^28 L^3 + 1)(u+2) <= 2^38 L^3 u` (my verifier checks the sufficient
ratio `(49*2^28+1)*5/3 <= 2^37`), and `c_q <= 2^38*52500 << 2^4140`.

The `(P-sound)` obstruction is exact arithmetic and correctly labelled: a
close-set mass `7/h` aliases exactly to `6/hhat` with `hhat = 6h/7`
(`7/1190 = 6/1020` at `L = 1000`, both lengths in the band), while the
home-class uniqueness is only for numerators `c <= Q0`. Whether a primitive
singleton-fibre truth realizes the alias with majority anchors is stated as
**open**; the note does not claim impossibility.

### 3.3 Separated

The source premise `D(S) >= 2k + 5a_h`, `5h < 6L`, and `m = 2^18 L^3`,
`g = t+2` are quoted correctly
([separated-length-certificate-506.md](separated-length-certificate-506.md)
Sec. 1). `N_q <= 2^21 L^3 u` is generous
(`2(2^18+1)(u+2) <= 2^21 u`; my verifier checks the ratio for several `u`),
and `c_q <= 2^21*52500 << 2^4140`.

The `(P-sound)` obstruction is also exact: if the anchor's close-set size is
`m_a >= 2`, then `h/m_a < 3L/5 < L` and the group falls back to `L`; for
`m_a = 1` the generator still needs premise `(A)`, and no candidate-only
separation is proved. The source's certified full-length fallback would emit
wrong verified words for `h > L`, so abstention is necessary. `(P-sound)` is
correctly **OPEN**, as an obstruction to the construction, not a lower
bound.

### 3.4 Gap-elimination markers

The source premise (`3h < 4L`, a unique labelled pattern on `r <= 3`
offsets) is quoted correctly
([gap-elimination-markers-506.md](gap-elimination-markers-506.md) Sec. 1).
The scale `N_q <= 2^30 L^3 u` is generous: `g*m = (u+4) 2^14 5860 L^3`
already satisfies `(u+4) 2^14 5860 <= 2^30 u` for `u >= 3` (my verifier
checks several `u`), the selection block is `32768 L^2 (t+j+8)` per round,
and the recovery block is `131072 L^2 (u+log(8L)+8)`; the
`(ceil log2 L)^2 <= 8L` grid check is exact for `L = 2..5000`.

The `(P-sound)` obstruction: in the premise band `h < 4L/3`, a count
`c >= 2` gives `h/c < 2L/3 < L` (rejected); outside it, `h = 2L`, `c = 2`
gives `h/c = L`, inside the accepted band, and recovery at the wrong length
would emit a certified wrong word. A concrete witness is explicitly **not
exhibited**; `(P-sound)` is **OPEN**. Correctly labelled.

### 3.5 Partial rotation; filtered spectrum

The source
([partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md))
indeed outputs a guarded **candidate list**, one per proposed `h`, with
"candidate inclusion only" and no selector (`Q <= 31`). Lemma 4.1 does not
apply because there is no single-output main path, and the note's verdict
`(P-complete)` not proved, exact reason "candidate inclusion without a
proved selector", explicitly not an impossibility claim, is correct. The
likelihood-selector remark points to the open `(LOW-ML'-ALG)`/`(LOW-D)`
problem of [r2-low-distance-next-506.md](r2-low-distance-next-506.md)
Sec. 5.

The filtered-spectrum note is correctly skipped: its status is
"unreviewed analytical proof candidate" (I checked the status line), so it
is unaudited context, and the audited note uses it nowhere.

## 4. Restated composition

### 4.1 The unconditional set

The short-read note's Theorem 5.2 (audited PASS) is unconditional on
`U_aud' = {L < 400} u R4 u W_R1 u H_gamma3` at `n >= 2^4148 N*`, with
`N_A <= 2^4149 N*`. The audited note's Theorem 5.2 restates it for
`U_aud'' = U_aud' u W_band u H7^0`. The two additions are exactly the ones
audited above: `W_band subset H_gamma3` (Sec. 1, redundant) and `H7^0`
(Sec. 2, both halves). The proof repeats the audited one; the union bound is
`(k+1)2^-u = 6 * 2^{-ti-4} <= 2^{-ti} <= delta` for `k = 5`, `s = 4`
(`2^4 = 16 >= 6`), and the dispatch gate for `out_7` (`U >= K`) holds on
`H7^0` because `U >= B >= h >= K`.

### 4.2 Constants

Lemma 5.1 is correct. The binding term is `SHORT`:
`125 * 2^4140 < 2^4147 < 2^4148`. The new branches are far inside:
`125 * c_7 = 125 * 2^26 * 52500 ~= 4.4 x 10^14 < 2^49`,
`125 * C_{0,7} ~= 2.2 x 10^14`, `125 * 215040000 ~= 2.7 x 10^10`,
`125 * 1.4 x 10^13 = 1.75 x 10^15 < 2^51`. The dispatch terms are
`(4/3)G/c_B = 7 x 10^13` and `4G_=/c_= = 4 x 10^13`. The final constant is
unchanged: `ceil(2^4148 N*) <= (2^4148+1) N* <= 2^4149 N*` since `N* >= 1`
(audited in [dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md)
Sec. 1).

### 4.3 Remaining open list

I compared Sec. 5.3 with Sec. 5.5 of
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) and with
the current statuses: `X7'` residual (`R3 \ H7^0`), `X8'` residual
(`R2_open`, with `(LOW-D)`, `(LOW-D-C1)`, `(LOW-ML'-ALG)` and the `L >= 410`
retune remark), `X9'` (`(P-sound)` for the three subclasses, a selector for
partial rotation, filtered spectrum, and a branch for all of
`R1 \ W_R1`), `X10'` on `R0`, the near-periodic pieces, the fact that the
shared verifier is not sound by itself, and Lean/manuscript/audit. Nothing
is missing and nothing is claimed proved. One wording point: the displayed
`R2_open` tiers are the `L >= 400` residual (as in their source); at
`L < 400` the `SHORT` branch covers `R2`, so this is not a gap in the list.

### 4.4 Strict growth (Corollary 5.2')

`H7^0 subset R3` at `L >= 400` is disjoint from `U_aud'` (whose parts lie in
`{L<400}`, `R4`, `R1` and `R2`), so the set grows iff `H7^0` is nonempty.
It is: at `L = 400` the exact integer check (my verifier block E6) gives
`K <= h < K4` and `h^4 >= L 4^L`, `h^2 >= L^2 V^L` for
`h = ceil((L 4^L)^{1/4})` (203 bits), and `S = A^{h-1}C` is in `C_506`
(Lemma 3.3 of the short-read note, audited) with only heavy edge the loop
`A^L`, so `P(S)` is empty or `{1}` and `(A)` or `(B)` holds. Hence
`S in H7^0 \ U_aud'` and the growth is strict at `L = 400`; the same
construction works for every sufficiently large `L`.

## 5. Verifier and merge safety

### 5.1 The audited verifier

`python3 docs/research/verify_506_long_read_branches_shared_verify.py`
prints `OK: 5153 long-read-branches-shared-verify checks passed` in about
0.06 s, matching the note's count. It uses exact integers and `Fraction`s
throughout, `math.isqrt` and `int.bit_length` are exact, and there is no
randomness. One deviation from the docstring "no floating point": line 106
is `ok(float(c7) < 1.4e13, ...)`. It is immediately superseded by the exact
integer check on line 107 (`c7 < 14*10**12`), so no conclusion depends on
it; it should be deleted. I treat this as a minor note, not a failure: every
load-bearing comparison in the script is exact.

### 5.2 Merge safety

At `origin/optimal-noisy = aae3480` (the newest tip, also the audited
branch's base): `git merge-base --is-ancestor` confirms the base is an
ancestor; `git merge-tree --write-tree origin/optimal-noisy ba726b9` exits
`0` (clean); `git rev-list --merges origin/optimal-noisy..ba726b9` is empty
(no merge commits); the range is two signed commits adding exactly the two
audited files (`992` lines), and nothing else. The audited branch was not
edited by this audit.

## 6. Finite verifier

`python3 docs/research/verify_506_long_read_branches_shared_verify_audit.py`
(14978 exact checks, standard library only, no floating point, no
randomness, no import of a shipped verifier) checks the finite claims of
this audit:

* **A** `X8'`: `c_8 = 4096*52500 = 215040000`, the equivalent
  `2*1536*4*52500 = 3*c_8`, the tier chain and `W_band => H_gamma3`
  thresholds, and the `B_gamma3`/`B_gamma2` interface constants;
* **B** `X7'`: `K_Q = 130`, `C_Q = 2^25`, the three conditions including
  the correct `2^14 K_Q 28/3 = 59637760/3` (and that it is not `19899904`),
  `C_Q u <= G ti`, the failure budget, `C_{0,7}`, `c_7`, the Bernstein
  constants, `g <= 7u/3`, the `(D)` second-clause equivalence `h >= K`
  (exact, `L` up to 59 and spot `400, 401, 1000`), and the group guard `>= 2`;
* **C** `X9'`: the bounded-ambiguity `C_Q` worst case and scale, the
  separation/Chebyshev constants for `Q0 = 1..6`, the `Q = 7` collision, the
  separated ratio, the gap-marker component constants, `g*m <= 2^30 L^3 u`,
  and `(ceil log2 L)^2 <= 8L` for `L = 2..5000`;
* **D** the aliasing arithmetic: `(6L/5)/2 < L`, `(4L/3)/2 < L`,
  `7/1190 = 6/1020` with both lengths in the band, pairwise distinctness of
  `c/h` for `c <= 6` in the band (finite `L` grid), and `h = 2L, c = 2`;
* **E** composition: `125 C_0, 125 c_q < 2^4148` for every scheduled
  branch, `SHORT` binding, `(k+1) <= 16`, `2^4148+1 <= 2^4149`, the dispatch
  terms, `K >= 6L/5`, `K < K4`, and the nonemptiness witness for `H7^0` at
  `L = 400`.

The script checks finite arithmetic and small exact instances only; the
analytical steps are the re-derivations above and the audited source
theorems.

## Ledger

* **Question.** Independent audit of the long-read shared-verify note
  (#506 milestone 2, `X7'`, `X8'`, `X9'` at `L >= 400`): does `B*` under tag
  2 supply both halves on `W_band` with `c_8 = 215040000`; does `out_7` under
  tag 0 at `Q = 1` have `(P-complete)` on `H7^0` and `(P-sound)` for every
  truth with `C_Q = 2^25` and no hidden dependence; are the `X9'` subclass
  verdicts `(P-complete)`-only with correctly labelled `(P-sound)`
  obstructions, partial rotation non-fitting and filtered spectrum skipped;
  is the restated composition unconditional on the stated set with
  `C = 2^4149` and a complete open list; does the verifier run and is it
  exact; does the branch merge cleanly?
* **Result.** Yes to all five, with one display repair and one minor note.
  Item 1 PASS; item 2 PASS with the Sec. 3.4 numeral `19899904` corrected to
  `59637760/3` (the checked inequality and `C_Q = 2^25` are unaffected);
  items 3a-3d PASS; item 4 PASS (`U_aud'' = {L<400} u R4 u W_R1 u H_gamma3 u
  W_band u H7^0`, `C = 2^4149` unchanged, open list complete); item 5 PASS
  with one redundant `float` comparison in the audited verifier, and merge
  safety PASS. No fatal error.
* **Epistemic class.** Independent audit: re-derived analytical steps,
  exact finite checks, documentary cross-checks against audited sources.
  No new estimator, no lower bound, no Lean, no milestone completion.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`;
  oriented uniform-start common-length reads; primitive circular truths
  with singleton own-length spectrum fibre; `N*` with a comparator that
  knows `B` but not `h`; Definition P with Definition V; the audited branch
  statements at their corrected scopes.
* **Evidence.** The audited note and verifier at `ba726b9`; the context
  notes and audits at `origin/optimal-noisy = aae3480`; the re-derivations
  of Secs. 1-4; `verify_506_long_read_branches_shared_verify_audit.py`
  (14978 exact checks); the merge-tree and merge-commit checks of Sec. 5.2.
* **Failed approaches.** Reading `(P-complete)` alone as promise
  certification (Definition P needs both halves). Treating the `H_- = H_+`
  spelling as a fallback (it is a success path; off `E` it is charged to
  `E`). Reading the X9' aliasing arithmetic as an impossibility proof (the
  witness is not exhibited). Using the filtered-spectrum note as audited.
  Taking the Sec. 3.4 numeral `19899904` as `2^14 K_Q 28/3`.
* **Recommended next packet.** (i) Remove the redundant `float` check in
  the audited verifier and correct the Sec. 3.4 numeral. (ii) `(P-sound)`
  for one X9' subclass (separated or gap-marker), or a concrete aliasing
  witness. (iii) `X7'` residual `R3 \ H7^0` at fixed `Q >= 2` numerals
  (recheck `C_Q < G`). (iv) Tier-B retune to `L >= 410` in tag 5.
* **Branch and commit.** `research/506-s49-x789audit-20261212`, based on
  `origin/optimal-noisy` at `aae3480`; this note and its verifier are
  committed on the branch (signed).
