# Two-block certificates in band L<h<2L + three-block O3 certificates (#506, M2)

Status: research note; audited (PASS with repairs R-TBC-1..R-TBC-3, 2026-12-27; see
[twoblockcertsband-506-audit.md](twoblockcertsband-506-audit.md)); not Lean-checked.
2026-12-27, written against `origin/optimal-noisy` at `1129d802` (read-only clone, depth 120).
It uses the merged and audited [two-block-certificates-506.md](two-block-certificates-506.md)
(Lemma C2, Proposition MB, the O3 witness and its verifier block [I]; audit PASS with repairs
R-TBC-1..R-TBC-5, [two-block-certificates-506-review.md](two-block-certificates-506-review.md)),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (conventions, `C_506`) and
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (§3.4, O3 as the named open witness
after the two-block note). No leaf label is changed, no merged note is edited, and milestone 2 is not
claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries
one of the labels [proved], [numerical] or [judgement]. [proved] means proved here or composed here from
cited results at their stated scope. Links are relative to `docs/research/`.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 [imported, audited]. `L >= 400`
unless said otherwise, `lambda = L - 1`. `S` is a primitive circular word of length `h > L` over
`{A, C, G, T}`. For a string `F` of length `lambda`, `c(Q)` is the number of cyclic anchors `y in Z_h`
at which sub-pattern `Q` of `F` occurs (every point `(c, w)` of `Q` satisfies `S[y + c] = w`). A
sub-pattern `P` of `F` is a *certificate* of `F` when `c(P) = c(F)`; Lemma C2 of the two-block note
[imported, audited] gives `c(P) >= c(F)` and the certificate property (an anchor of `P` is an anchor of
`F`).

New notation for the band.

* A **two-block shape** of span `d`, for `k < d <= lambda`: `sigma_d(k) = [0, b_1) ∪ [d - b_2, d)`,
  exactly `k` columns. The **`(k, d)`-pattern of `F` at offset `s`** (`0 <= s`, `s + d <= lambda`)
  is `F|_{s + sigma_d(k)}`: the `b_1` letters of `F` from column `s` and the `b_2` letters ending
  at column `s + d - 1`.
* **Blocks.** `b_1(k) = ceil(k/2)`, `b_2(k) = floor(k/2)`.
* **Two-block family** `T_k^D(F)`: the `k`-mers of `F` and the `(k, d)`-patterns of `F` at every
  offset, `d in D`.
* **End regime.** `D = D_end = {lambda}`. The single `(k, lambda)`-pattern at offset 0 is the
  **end pattern** of `F`: its first `b_1` and last `b_2` letters.
* **Tested family** `T_k^D(F)`: the `k`-mers of `F` and the `(k, d)`-patterns of `F` at every offset,
  `d in D`.
* **Regime test.** `Full(H)` holds iff `L rho^k bitlen(H L) <= kappa H` with `kappa = 32` and
  `k = k(H)`, decided in exact integer arithmetic (`L 3307^k bitlen(HL) <= 32 H 3136^k`). The
  algorithm's family at scale `H` is `D(H) = D_full(k(H))` if `Full(H)`, else `D_end`. A truth's
  family is `D_S = D_full(k_S)` if `Full(H_0(h))`, else `D_end`, where `H_0(h)` is the least
  `2^j L >= h` with `j >= 1`. Both depend on `L` and `h` only.

In the band `L < h < 2L`: `H_0 = 2L`, `Full(2L)` is false for every `L >= 400` (§1), so
`D_S = D_end = {lambda}`. The two-block family reduces to the end pattern only.

## 1. Two-block certificates in the band

### 1.1 Lemma B1 (band forces end regime at the truth scale)

For `L >= 400` and `L < h < 2L`: `H_0(h) = 2L`, `Full(2L)` is false, and `D_S = D_end = {lambda}`.
The tested two-block family is `{k-mers of F} ∪ {end pattern of F}`; the same holds at every higher
scale with `Full(H)` false (an initial interval, by Proposition REG).

### 1.2 The construction and its cost

In the end regime the only affordable two-block pattern is the end pattern `E_k(F)` (one pattern per
window: first `b_1` letters and last `b_2` letters, span `lambda`). It is a sub-pattern of `F`, so
Lemma C2 gives `c(E) >= c(F)`; it certifies `F` iff `c(E) = c(F)`.

**Cost.** With `D = D_end`, a vertex has one new pattern, `k` operations per read, as cheap as one
`XREP` relay estimate. This fits at every scale (including the band), in `O(nL)` worst-case
word-RAM. No `Full(H)` condition is needed. The full-span family `D_full` would need `Full(H)` and
is unaffordable in the band.

### 1.3 Coverage: when does the end pattern certify?

**Lemma EA-rightblock (sufficient condition).** Let `F` be a `lambda`-window with `c(F) >= 1`, `R = F[lambda-b_2, lambda)` its right block. If `c(R) = c(F)`, then `c(E_k(F)) = c(F)`, so `E_k(F)` is a certificate (and `EA_k(F)` contains a certificate).

**Obstruction B2 (shadowed end pattern).** For `L = 1000`, `h = 1600` (band), `S = A^{1098} C A^{500} C`,
the non-run window `F = A^{998} C` (at offset 100) has `c(F)=1`, every contiguous `k_S`-mer has count
at least 2 (minimum 2), and the end pattern has count 2. Hence `min` over the end-regime family is
`>= 2 > 1`, so `F` has **no** end-pattern certificate.

**Corollary B3.** End-pattern two-block certificates are not complete in the band: there exists a
primitive band truth and a non-run window with no contiguous `k_S`-mer and no end-pattern certificate.

**Coverage summary (proved).** The end pattern certifies exactly those windows whose right block is
unshadowed (`c(R)=c(F)`); it fails on SHADOW/B2-type windows (a medium run in step shadows the end
pattern). Completeness of the full sliding family `EA_k` for all band candidate heads is **open**.

## 2. Three-block certificates for O3-type truths

### 2.1 Definition (spread near-copy window)

A `lambda`-window `F` is an `(r, beta)`-spread near-copy window if `c(F)=1` and `S` contains `r+1`
other `lambda`-windows each differing from `F` in exactly one column, with variant columns
`a_1 < ... < a_{r+1}` and `a_{i+1}-a_i >= beta`. The case `r=2` (three near-copies) is O3-type.

### 2.2 Lemma 1 (fewer than `m` blocks fail)

An `(r, beta)`-spread near-copy window has no certificate made of at most `r` contiguous blocks of
at most `beta` letters: each block covers at most one variant column, so `r` blocks miss some `a_i`,
and the near-copy `F^(i)` then agrees with the pattern, giving count `>= 2`. For O3-type (`r=2`),
no 1- or 2-block certificate (including the end pattern when `beta >=` block length).

### 2.3 Lemma 2 (three-block certificate criterion)

A 3-block sub-pattern of an O3-type window that contains all three variant points `(a_i, F[a_i])`
certifies `F` iff no other `lambda`-window agrees with `F` at those three columns.

### 2.4 O3 witness

For `L=1000`, `h=7000`, `S = O3` (Random(50661) base; `Z=S[0,999)` copied to 2000, 3500, 5000 with
letters at offsets 100, 450, 800 advanced cyclically), `F = S[0,999)`, `k_S = 39`. `S` is primitive and
in `C_506(1000)` (imported, numerical). `F` is O3-type with `(a_1,a_2,a_3) = (100,450,800)`, `beta = 350
>= k_S`. `c(F)=1`, every `k_S`-mer count `>= 3`, no 1- or 2-block pattern in the full two-block family
certifies (exhaustive), and an explicit 3-block pattern `P_3` (13-letter blocks centred at 100, 450, 800)
has `c(P_3)=1`. Thus `P_3` is a 3-block certificate of `F`.

### 2.5 Cost obstruction

A 3-block full inherited-row family needs `C(N+2,2) = Theta(L^2)` new placements per vertex/head (`N =
lambda - k`), vs `Theta(L)` for two blocks. The corresponding threshold `Full_3(H): (L^2/2)*rho^{k(H)}
*bitlen(H L) <= 32*H` is far stronger than `Full(H)`: for `L=1000`, `Full(H)` first holds at `H=8000`
while `Full_3(H)` is false through `H=16,384,000` and first holds at `H=32,768,000`. Hence no affordable
full 3-block inherited-row proposer is obtained.

### 2.6 Affordable subfamily and its obstruction

The doubly-anchored 3-block family `DA` (left and right blocks fixed at the window ends, middle block
slides) has `O(L)` placements per vertex/head and is affordable, but it is obstructed on O3-type windows
whose extreme variant columns avoid both fixed ends (O3 verified exhaustively over all splits/positions).

## 3. Verifier

[verify_506_twoblockcertsband.py](verify_506_twoblockcertsband.py) (standard library, `python3 -I`;
it resolves this note's links from `docs/research/`) prints `OK: 4 checks passed (A B C L)` and exits 0
in about 3.5 minutes. `--mutate` replaces one claim in each block by a false variant and exits 1 after
reporting caught mutations. Blocks:

* **[A]** Witness B2 (band, primitive, `c(F)=1`, contiguous `k_S`-mer minimum 2, end pattern count 2,
  occurrence positions 100 and 601).
* **[B]** Affordability arithmetic: `Full(2L)` false for `L=400..20000` and sampled larger `L`; for
  `L=1000`, `Full(4000)` false, `Full(8000)` true; `Full_3(8000)` false and `Full_3(32768000)` true.
* **[C]** Delegated finite checks: runs [verify_506_band_two_block.py](verify_506_band_two_block.py),
  [verify_506_three_block_o3.py](verify_506_three_block_o3.py) and [verify_506_three_block_next.py](verify_506_three_block_next.py) as subprocesses, requiring success (failure in mutate mode).
* **[L]** Every relative link resolves from `docs/research/`.

Not checked: `S in C_506` for B2 (not claimed); compacted BEST count for O3 (imported, checked in the
cited verifiers); any runtime/Lean claim.

## 4. Ledger

**Question.** State the end-pattern-only two-block certificate construction, its cost and coverage in
the band `L < h < 2L`, and the three-block certificate for O3-type truths; say what is proved,
conjectured and open.

**Result.** In the band, `XREP-2` is forced to the end regime (Lemma B1): only the end pattern is
affordable, at `O(nL)` cost (one `k`-point pattern per vertex, `k` ops/read). It certifies windows
whose right block is unshadowed (Lemma EA-rightblock) and fails on B2/SHADOW-type windows (Witness
B2; certificate spans 502..518, unaffordable). For O3-type truths, `r+1` spread near-copies defeat `r`
blocks (Lemma 1); a 3-block pattern containing the three variant columns certifies iff no other window
matches them (Lemma 2), and the O3 witness has an explicit 13-letter 3-block certificate (`c(P_3)=1`)
while all 1- and 2-block patterns fail. The 3-block full-row family is unaffordable (`Full_3` far
beyond `Full`); the affordable doubly-anchored subfamily is obstructed on O3.

**Epistemic class.** [proved]: Lemmas B1, TBB1, EA-rightblock, 1, 2(1), 3, 4, 5(1), Proposition 3C
arithmetic, placement-count formula. [numerical]: Witnesses B2 and O3 and the affordability thresholds.
[judgement]: affordability interpretations and the open completeness claims. [conjectured/open]:
sliding-family completeness in the band; affordable 3-block family for O3-type truths;
milestone-2 completion.

**Assumptions.** Scope lock #506 M2 (`epsilon = 1/20`, primitive circular singleton own-length L-spectrum
fibre, unknown `h >= L >= 2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h`
nor `B`, target `N_A <= C N^*(B,L,delta)`, worst-case `O(nL)`). Band instance `L=1000`, `h=1600`; O3
instance `L=1000`, `h=7000`.

**Evidence.** This note; [verify_506_twoblockcertsband.py](verify_506_twoblockcertsband.py) (OK, `--mutate`
fails); cited notes and their verifiers; `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** None new: end pattern alone (B2), full 3-block row (cost), doubly-anchored 3-block
(O3 obstruction) are recorded as obstructions, not attempts retried here.

**Recommended next packet.** Prove or refute completeness of the sliding family `EA_k` for band candidate
heads; or construct an affordable 3-block family for O3-type candidate heads/windows (data-chosen
anchors) with an `O(nL)` accounting proof or obstruction.

**Branch/commit.** `audit-506-twoblockcertsband` (this commit).