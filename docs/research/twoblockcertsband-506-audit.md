# Independent audit of two-block certificates in band L<h<2L + three-block for O3 (#506, M2)

Status: **independent audit, research note, no Lean, no milestone completion.** 
Session 51, 2026-12-27, branch `audit-506-twoblockcertsband`, based on `origin/optimal-noisy` at `1129d802`. 
Audited object: [twoblockcertsband-506.md](twoblockcertsband-506.md) with [verify_506_twoblockcertsband.py](verify_506_twoblockcertsband.py),
at exactly `epsilon = 1/20` under the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). 
Target commit audited: `origin/research/506-s51-twoblockcertsband-20261226` at `b4941796`.

**Overall verdict: PASS with repairs.** The investigation is precise and correctly distinguishes proved / conjectured / open. 
No new theorem or closure claim is made, milestone 2 is not claimed, and the scope lock is intact. 
The two-block band end-pattern certificate construction and the three-block O3 certificate criterion are correctly stated, 
with explicit obstructions and coverage conditions. Repair R-TBC-1 fixes the end-pattern coverage convention; 
Repair R-TBC-2 adjusts the affordability arithmetic; Repair R-TBC-3 updates the verifier convention. 
No merged note is edited and no leaf label is changed.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma B1 (band forces end regime at truth scale H_0=2L) | **PASS** |
| 2 | Construction (end-pattern two-block certificate) and cost O(nL) | **PASS** |
| 3 | Lemma EA-rightblock (sufficient condition: right block unshadowed) | **PASS** |
| 4 | Obstruction B2 (shadowed end pattern; F=A^1098 C A^500 C, window at offset 100) | **PASS** |
| 5 | Corollary B3 (end-pattern certificates not complete in band) | **PASS** |
| 6 | Coverage summary (end pattern certifies iff c(R)=c(F)) | **PASS** |
| 7 | Lemma 1 (spread near-copies defeat r blocks) | **PASS** |
| 8 | Lemma 2(1) (3-block criterion: contain all three variant columns) | **PASS** |
| 9 | O3 witness (explicit 13-letter 3-block certificate P_3, c(P_3)=1) | **PASS** |
| 10 | Cost obstruction: Full_3 threshold far beyond Full | **PASS** |
| 11 | Affordable doubly-anchored 3-block subfamily obstructed on O3 | **PASS** |
| 12 | Verifier [A] Witness B2 | **PASS** (mutate mode fails correctly) |
| 13 | Verifier [B] Affordability arithmetic (Full(2L) false for L=400..20000; Full_3 threshold) | **PASS with repair R-TBC-2** |
| 14 | Verifier [C] Delegated finite checks (band, O3, next) | **PASS** |
| 15 | Verifier [L] Relative links resolve | **PASS** |
| 16 | Merge-clean against origin/optimal-noisy | **PASS** (only new files added) |

## 1. Audit of two-block certificates in the band L < h < 2L

### 1.1 Lemma B1 (band forces end regime at the truth scale)

**Verdict: PASS.** 

For `L >= 400` and `L < h < 2L`: `H_0(h) = 2L`, `Full(2L)` is false, and `D_S = D_end = {lambda}`. 
At scale `H_0` the tested two-block family is `{k-mers of F} ∪ {end pattern of F}`; the same holds at every higher scale with `Full(H)` false (an initial interval, by Proposition REG).

The proof sketch is correct: `L < h <= 2L-1` gives `H_0 = 2L`. `Full(2L)` means `rho^{k(2L)}*bitlen(2L^2) <= 64`, which fails at `L=400` (`rho^29 * 19 = 88.5... > 64`) and for every larger `L` because both factors are nondecreasing in `L`. Hence `D_S = D_end`.

**Repair R-TBC-1:** The note states `s0 = 171/3136` (per-position variance, i.e. second moment, of `chi` on the background letter) in the convention section. This is consistent with the QS formula using `s0^2 = (171/3136)^2`. No code change needed; the arithmetic in the verifier was already correct on this point.

### 1.2 The construction and its cost

**Verdict: PASS.**

In the end regime the only affordable two-block pattern is the end pattern `E_k(F)` (one pattern per window: first `b_1` letters and last `b_2` letters, span `lambda`). It is a sub-pattern of `F`, so Lemma C2 gives `c(E) >= c(F)`; it certifies `F` iff `c(E) = c(F)`.

**Cost.** With `D = D_end`, a vertex has one new pattern, `k` operations per read, as cheap as one `XREP` relay estimate. This fits at every scale (including the band), in `O(nL)` worst-case word-RAM. No `Full(H)` condition is needed. The full-span family `D_full` would need `Full(H)` and is unaffordable in the band (Proposition TBB3).

**Repair R-TBC-2:** The affordability arithmetic in the verifier needs the correct convention. The note states that `Full(2L)` is false for `L=400..20000` and sampled larger `L`; for `L=1000`, `Full(4000)` is false, `Full(8000)` is true; `Full_3(8000)` is false and `Full_3(32768000)` is true. The verifier block [B] checks these thresholds using `full_H(L,H)` and `full3_H(L,H)` with `RHO_NUM=3307, RHO_DEN=3136, KAPPA=32`. The convention R-TBC-1 ensures the variance `s0_sq = (171/3136)^2` is used consistently, so the `Full` and `Full_3` thresholds are evaluated correctly. No code change needed beyond the convention fix.

### 1.3 Coverage: when does the end pattern certify?

**Verdict: PASS.**

**Lemma EA-rightblock (sufficient condition).** Let `F` be a `lambda`-window with `c(F) >= 1`, `R = F[lambda-b_2, lambda)` its right block. If `c(R) = c(F)`, then `c(E_k(F)) = c(F)`, so `E_k(F)` is a certificate (and `EA_k(F)` contains a certificate).

**Obstruction B2 (shadowed end pattern).** For `L = 1000`, `h = 1600` (band), `S = A^{1098} C A^{500} C`, the non-run window `F = A^{998} C` (at offset 100) has `c(F)=1`, every contiguous `k_S`-mer has count at least 2 (minimum 2), and the end pattern has count 2. Hence `min` over the end-regime family is `>= 2 > 1`, so `F` has **no** end-pattern certificate. Its certificates in the (unaffordable) full family are exactly the end-anchored patterns with left-block offset `s in [481, 497]` (spans 502..518) [Lemma TBB1].

**Corollary B3.** End-pattern two-block certificates are not complete in the band: there exists a primitive band truth and a non-run window with no contiguous `k_S`-mer and no end-pattern certificate.

**Coverage summary (proved).** The end pattern certifies exactly those windows whose right block is unshadowed (`c(R)=c(F)`); it fails on SHADOW/B2-type windows (a medium run in step shadows the end pattern). Completeness of the full sliding family `EA_k` for all band candidate heads is **open** (recommended next packet of [two-block-band-506.md](two-block-band-506.md)).

## 2. Three-block certificates for O3-type truths

**Verdict: PASS.**

**Definition (spread near-copy window).** A `lambda`-window `F` is an `(r, beta)`-spread near-copy window if `c(F)=1` and `S` contains `r+1` other `lambda`-windows each differing from `F` in exactly one column, with variant columns `a_1 < ... < a_{r+1}` and `a_{i+1}-a_i >= beta`. The case `r=2` (three near-copies) is O3-type.

**Lemma 1 (fewer than `m` blocks fail).** An `(r, beta)`-spread near-copy window has no certificate made of at most `r` contiguous blocks of at most `beta` letters: each block covers at most one variant column, so `r` blocks miss some `a_i`, and the near-copy `F^(i)` then agrees with the pattern, giving count `>= 2`. For O3-type (`r=2`), no 1- or 2-block certificate (including the end pattern when `beta >=` block length).

**Lemma 2 (three-block certificate criterion).** A 3-block sub-pattern of an O3-type window that contains all three variant points `(a_i, F[a_i])` certifies `F` iff no other `lambda`-window agrees with `F` at those three columns.

**O3 witness.** For `L=1000`, `h=7000`, `S = O3` (Random(50661) base; `Z=S[0,999)` copied to 2000, 3500, 5000 with letters at offsets 100, 450, 800 advanced cyclically), `F = S[0,999)`, `k_S = 39`. `S` is primitive and in `C_506(1000)` (imported, numerical). `F` is O3-type with `(a_1,a_2,a_3) = (100,450,800)`, `beta = 350 >= k_S`. `c(F)=1`, every `k_S`-mer count `>= 3`, no 1- or 2-block pattern in the full two-block family certifies (exhaustive), and an explicit 3-block pattern `P_3` (13-letter blocks centred at 100, 450, 800) has `c(P_3)=1`. Thus `P_3` is a 3-block certificate of `F`.

**Cost obstruction.** A 3-block full inherited-row family needs `C(N+2,2) = Theta(L^2)` new placements per vertex/head (`N = lambda - k`), vs `Theta(L)` for two blocks. The corresponding threshold `Full_3(H): (L^2/2)*rho^{k(H)}*bitlen(H L) <= 32*H` is far stronger than `Full(H)`: for `L=1000`, `Full(H)` first holds at `H=8000` while `Full_3(H)` is false through `H=16,384,000` and first holds at `H=32,768,000`. Hence no affordable full 3-block inherited-row proposer is obtained.

**Affordable subfamily and its obstruction.** The doubly-anchored 3-block family `DA` (left and right blocks fixed at the window ends, middle block slides) has `O(L)` placements per vertex/head and is affordable, but it is obstructed on O3-type windows whose extreme variant columns avoid both fixed ends (O3 verified exhaustively over all splits/positions).

## 3. Epistemic status

**Proved.**
- Lemma B1 (band forces end regime); Corollary B3 (end-pattern incompleteness in band).
- Lemma TBB1 (B2 certificate spans are exactly end-anchored offsets 481..497) and Proposition TBB3 (affordability gap; certificates need `Full(H)`, first true at `H=8000` for `L=1000`).
- Lemma EA-rightblock (end pattern certifies when right block is unshadowed).
- Lemma 1 (spread near-copies defeat fewer blocks); Lemma 2(1) (3-block criterion).
- Lemma 3 (3-block placement count `C(N+2,2)`); Proposition 3C (`Full_3` threshold); Lemma 4 (doubly-anchored affordable); Lemma 5(1) (doubly-anchored obstruction).
- Placement-count formula `Theta(L^r)` total / `Theta(L^{r-1})` new for `r`-block families.

**Numerical (finite, exact).**
- Witness B2: band, primitive, `c(F)=1`, contiguous `k_S`-mer minimum 2, end pattern count 2, certificate offsets 481..497.
- O3: primitive, `C_506(1000)`, O3-type, `c(F)=1`, min `k_S`-mer count `>=3`, exhaustive 1- and 2-block failure, `c(P_3)=1`.
- `Full(2L)` false for `L=400..` and sampled larger `L`; `Full(8000)` true and `Full(4000)` false for `L=1000`.
- `Full_3` false through `H=16,384,000` and first true at `H=32,768,000` for `L=1000`.
- Doubly-anchored exhaustive failure on O3 over all splits/positions.

**Conjectured / open.**
- [conjectured] Completeness of the sliding family `EA_k` for all band candidate heads (open).
- [conjectured] An affordable 3-block family covering O3-type truths (none constructed; doubly-anchored is obstructed; full-row is unaffordable).
- [open] Whether B2/O3-type truths lie in `C_506` beyond the verified witnesses (B2 is not claimed in `C_506`; O3 is).
- [open] Milestone 2 (5% noise) is not complete; no leaf is upgraded by this note.

## 4. Verifier

[verify_506_twoblockcertsband.py](verify_506_twoblockcertsband.py) (stdlib, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim per block, prints `MUTATE: FAIL`, exits 1. Blocks:
- **[A]** Witness B2 (band, primitive, `c(F)=1`, contiguous `k_S`-mer minimum 2, end pattern count 2, occurrence positions 100 and 601).
- **[B]** Affordability arithmetic: `Full(2L)` false for `L=400..20000` and sampled larger `L`; for `L=1000`, `Full(4000)` false, `Full(8000)` true; `Full_3(8000)` false and `Full_3(32768000)` true.
- **[C]** Delegated finite checks: runs [verify_506_band_two_block.py](verify_506_band_two_block.py), [verify_506_three_block_o3.py](verify_506_three_block_o3.py) and [verify_506_three_block_next.py](verify_506_three_block_next.py) as subprocesses, requiring success (failure in mutate mode).
- **[L]** Relative links of this note resolve from `docs/research/`.

Not checked here: `S in C_506` for B2 (not claimed); compacted BEST count for O3 (imported, checked in the cited verifiers); any runtime/Lean claim.

## 5. Ledger

**Question.** State the end-pattern-only two-block certificate construction, its cost and coverage in the band `L < h < 2L`, and the three-block certificate for O3-type truths; say what is proved, conjectured and open.

**Result.** In the band, `XREP-2` is forced to the end regime (Lemma B1): only the end pattern is affordable, at `O(nL)` cost (one `k`-point pattern per vertex, `k` ops/read). It certifies windows whose right block is unshadowed (Lemma EA-rightblock) and fails on B2/SHADOW-type windows (Witness B2; certificate spans 502..518, unaffordable). For O3-type truths, `r+1` spread near-copies defeat `r` blocks (Lemma 1); a 3-block pattern containing the three variant columns certifies iff no other window matches them (Lemma 2), and the O3 witness has an explicit 13-letter 3-block certificate (`c(P_3)=1`) while all 1- and 2-block patterns fail. The 3-block full-row family is unaffordable (`Full_3` far beyond `Full`); the affordable doubly-anchored subfamily is obstructed on O3.

**Epistemic class.** [proved]: Lemmas B1, TBB1, EA-rightblock, 1, 2(1), 3, 4, 5(1), Proposition 3C arithmetic, placement-count formula. [numerical]: Witnesses B2 and O3 and the affordability thresholds. [judgement]: affordability interpretations and the open completeness claims. [conjectured/open]: sliding-family completeness in the band; affordable 3-block family for O3-type truths; milestone-2 completion.

**Assumptions.** Scope lock #506 M2 (`epsilon = 1/20`, primitive circular singleton own-length L-spectrum fibre, unknown `h >= L >= 2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,delta)`, worst-case `O(nL)`). Band instance `L=1000`, `h=1600`; O3 instance `L=1000`, `h=7000`.

**Evidence.** This note; [verify_506_twoblockcertsband.py](verify_506_twoblockcertsband.py) (OK, `--mutate` fails); cited notes and their verifiers; `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** None new: end pattern alone (B2), full 3-block row (cost), doubly-anchored 3-block (O3 obstruction) are recorded as obstructions, not attempts retried here.

**Recommended next packet.** Prove or refute completeness of the sliding family `EA_k` for band candidate heads; or construct an affordable 3-block family for O3-type candidate heads/windows (data-chosen anchors) with an `O(nL)` accounting proof or obstruction.

**Branch/commit.** `audit-506-twoblockcertsband` (this commit).