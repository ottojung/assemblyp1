# Two-block certificates in the band `L < h < 2L`: certificate spans of the B2 witness and the end-regime affordability gap (#506, exactly `epsilon = 1/20`)

Status: small exact note; independently audited (PASS with repairs R-TBB-1..R-TBB-3; see [two-block-band-506-review.md](two-block-band-506-review.md)); not Lean-checked. 2026-12-25, written against `origin/optimal-noisy`. It uses [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2, Corollary B3), [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Lemma MONO2, Proposition REG, Proposition COST, (KR2mu), `D_end`, `D_full`), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

In the band `L < h < 2L` the two-block family is forced into the end regime at the truth scale `H_0(h)=2L` (Lemma B1 of [band-two-block-506.md](band-two-block-506.md)): only the end pattern (span `lambda`, offset 0) is affordable, and Witness B2 shows that end pattern fails. The question here is: where, in the full (unaffordable) two-block family, do certificates for B2 actually live, and what is the cheapest one? This is a partial sufficiency/obstruction statement: it locates the affordability gap precisely, complementing the end-regime obstruction note. No closure claim.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 [imported, audited]. `L >= 400`, `lambda = L - 1`. `S` primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x+lambda)`. `c(Q)` cyclic count. `k = k_S(h) = min(klog(h), floor(L/2))`. Blocks `b_1(k)=ceil(k/2)`, `b_2(k)=floor(k/2)`. `D_full(k) = {k+1,...,lambda}` and `D_end = {lambda}`. A `(k,d)`-pattern of `F` at offset `s` (with `s+d <= lambda`) is `F|_{s + [0,b_1) ∪ [d-b_2,d)}` (after shifting to start at `s`); equivalently offsets `s..s+b_1-1` and `s+d-b_2..s+d-1` of `F`. The end pattern is the `(k,lambda)`-pattern at offset 0. `Full(H)` as in the two-block note §0. `H_0(h)` is the least `2^j L >= h`, `j >= 1`.

Witness B2 (imported, audited): `L=1000`, `lambda=999`, `h=1600`, `S = A^{1098} C A^{500} C`, `F = S[100,100+lambda) = A^{998} C`, `k_S = 33`, `b_1=17`, `b_2=16`, `c(F)=1`, contiguous `k_S`-mer minimum count 2, end-pattern count 2.

## 1. Certificate spans of B2

**Lemma TBB1 (B2 certificates are exactly end-anchored with offset 481..497).** [proved; finite check in verifier [B]] For Witness B2 with `k = k_S = 33`, a two-block pattern `(k,d)` at offset `s` has cyclic count 1 iff `s + d = lambda` (end-anchored) and `481 <= s <= 497`. Equivalently the certifying spans are `d ∈ {502, 503, ..., 518}`. In particular:

1. The fixed end pattern (`s=0`, `d=lambda=999`) has count 2, not 1 (Witness B2).
2. No pattern with `s + d < lambda` (a non-end-anchored span) has count 1: then `s+d-1 <= lambda-2 = 997`, so offset 998 of `F` (the unique `C`) is not among the pattern's columns and every required letter is `A`. The first `A`-run of `S` has length 1098, which exceeds the largest possible column 997, so `y = 0,1,2` (indeed every `y` with `y + (s+d-1) <= 1097`) are occurrences; in particular the count is at least 3. (The positions 100 and 601 belong to the end-anchored shadow argument, not to this case.)
3. Among the end-anchored patterns, the shadow at position 601 matches iff the left block `A^{17}` lies entirely in one of the two `A`-runs of `S` as seen from 601, i.e. iff `s <= 480` (first run) or `s >= 498` (second run). For `481 <= s <= 497` the left block straddles the separator `C` at position 1098, so the shadow fails and the only occurrence is position 100.

*Proof.* (2) If `s + d <= lambda - 1` then `s + d - 1 <= 997`, so offset 998 (the `C`) is not among the pattern's columns `s..s+b_1-1` and `s+d-b_2..s+d-1` (all `<= 997`). Hence every required letter is `A`. The first `A`-run of `S` has length 1098, larger than the largest possible column `s+d-1 <= 997`, so `y = 0, 1, 2` (indeed every `y` with `y + (s+d-1) <= 1097`) are occurrences; in particular the count is at least 3. (Positions 100 and 601 are the anchors of the end-anchored shadow case (3), not of this all-`A` case.) (3) An end-anchored pattern (`s+d=lambda=999`) has right block at offsets `983..998` of `F`, i.e. `A^{15} C`. Its anchors are exactly the two positions `y` with `S[y+998]=C`, namely `y=100` and `y=601` (as in Witness B2). The left block `A^{17}` at offsets `s..s+16` matches at `y=601` iff `S[601+s .. 601+s+16]` is all `A`. The first `A`-run of `S` ends at 1097, so this holds for `601+s+16 <= 1097`, i.e. `s <= 480`. The second `A`-run starts at 1099, so it holds for `601+s >= 1099`, i.e. `s >= 498`. Otherwise (`481 <= s <= 497`) the interval contains position 1098 = `C`, the shadow fails, and only `y=100` remains. (1) is Witness B2. The counts are verified exhaustively in [verify_506_two_block_band.py](verify_506_two_block_band.py) block [B]. ∎

**Corollary TBB2 (end-regime obstruction restated at span level).** [proved] In the end regime the only affordable two-block pattern is the end pattern (`s=0`, `d=lambda`), which has count 2 (Lemma TBB1(1)). Every actual certificate of `F` requires `s >= 481`, i.e. a left block that starts at least 481 positions into the window, equivalently a span `d <= 518` and at least `502`. None of these is affordable in the end regime, where the family is `{k-mers} ∪ {end pattern}`. Hence `XREP-2`'s end-regime branch cannot certify `F`, consistent with Corollary B3 of [band-two-block-506.md](band-two-block-506.md).

*Proof.* Immediate from Lemma TBB1 and the definition of the end regime (`D_end = {lambda}`), i.e. only `d = lambda` with `s = 0`. ∎

## 2. Affordability gap

**Proposition TBB3 (certificates become affordable only after Full(H) holds).** [proved arithmetic; verifier [A],[C]] For `L = 1000`:

- `H_0(h) = 2000` (band), `Full(2000)` is false, `k(2000) = 34`.
- `Full(4000)` is false, `k(4000) = 36`.
- `Full(8000)` is true, `k(8000) = 39` (the first full scale; `j = 3`).

The cheapest certificate of `F` has span 502, which is about `15 * k_S` (`502 > 10 * 33 = 330`). Lemma C2(1) (monotonicity under adding points) gives the containment step used by Lemma MONO2: a `(k_S,d)`-pattern with count 1 extends to a `(k(H),d)`-pattern with count 1 for every `k(H) >= k_S`, irrespective of `D_S`. Hence these count-1 sub-patterns exist at every scale `H >= H_0` as mathematical certificates. Whether they belong to the tested family `T_{k(H)}^{D(H)}(F)` is separate: with `d in {502,...,518}` this requires `d in D(H)=D_full(k(H))`, which holds exactly when `Full(H)` holds (otherwise `D(H)=D_end`). Thus the full span family `D_full(k(H))` (which contains spans `502..518`) is affordable only when `Full(H)` holds. In the band and at `H = 4000` only `D_end` is affordable, so the certificates are not usable there. At `H = 8000` the full family becomes affordable and the end-anchored certificates (spans `502..518`) are available.

*Proof.* The `Full(H)` values are the standard test `L rho^{k(H)} bitlen(H L) <= 32 H` with `rho = 3307/3136`, using `k(H)` as in the two-block note (first full scale `j=3` at `L=1000` is stated there and reproduced in verifier [C]). Lemma C2(1) gives the persistence of the count-1 sub-patterns to `k(H)` (the same containment step underlying Lemma MONO2, without requiring `D_S` membership); Proposition COST (imported, audited) states that `D_full` is affordable iff `Full(H)`. The span magnitude is from Lemma TBB1. ∎

[judgement] This does not imply that the certificates are usable by `XREP-2` at `H = 8000` in a way that closes the band: `XREP-2`'s end-regime branch is selected at the truth scale `H_0 = 2000`, and the algorithm does not revisit the family choice at higher scales for the purpose of listing `F` by a certificate already missed at `H_0` (the end pattern at `H_0` failed). A band-safe mechanism would need either a data-chosen affordable test at `H_0` (such as the end-anchored family of [band-end-anchor-506.md](band-end-anchor-506.md), which contains these same certificates) or a different proposer row. This note makes no such claim.

## 3. Scope and non-claims

[proved] This note establishes only the span location of B2's certificates and the affordability gap. It does **not** claim:

- that B2 lies in `C_506(1000)` (BEST/fibre membership not checked here);
- that no other merged proposer row lists B2;
- that the end-anchored family of [band-end-anchor-506.md](band-end-anchor-506.md) is complete for all band candidate heads (it contains B2's certificates but general completeness is open);
- any lower bound for the #506 milestone-2 family, any closure of the band, or milestone-2 completion.

## 4. Verifier

[verify_506_two_block_band.py](verify_506_two_block_band.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim, prints `MUTATE: FAIL`, and exits 1.

Blocks:
- **[A]** Band/regime arithmetic: `L < h < 2L` for B2; `Full(2000)`, `Full(4000)` false and `Full(8000)` true for `L=1000`; `Full(800)`-scale anchor `Full(2L)` false at `L=400`.
- **[B]** B2 certificate spans: end pattern count 2; certificates exactly `s ∈ [481,497]` (spans `502..518`); no non-end-anchored pair has count 1 (exhaustive over all `s,d`).
- **[C]** Affordability gap: first full scale at `H=8000`; minimal span `502 > 10*k`.
- **[L]** Every relative link in this note resolves from `docs/research/`.

## Ledger

**Question.** For the band obstruction Witness B2, where in the full two-block family do certificates live, and what is the cheapest one? Relate to end-regime affordability.

**Result.** Lemma TBB1 [proved, finite check]: B2's two-block certificates are exactly the end-anchored patterns with offset `s ∈ [481,497]`, spans `502..518`; the fixed end pattern (`s=0`) has count 2; no non-end-anchored pattern certifies. Corollary TBB2: end regime (only end pattern affordable) fails. Proposition TBB3: certificates require `Full(H)`, first true at `H=8000` for `L=1000`, so they are unusable at the truth scale `H_0=2000`.

**Epistemic class.** [proved] arithmetic/combinatorial lemma with exhaustive finite verification of the span set; no closure or completion claim.

**Assumptions.** Scope lock #506, exactly `epsilon=1/20`; `L=1000` band instance; definitions/imports from [two-block-certificates-506.md](two-block-certificates-506.md) and [band-two-block-506.md](band-two-block-506.md).

**Evidence.** [verify_506_two_block_band.py](verify_506_two_block_band.py) (`OK`, `--mutate` fails).

**Failed approaches.** A naive expectation that some interior (non-end-anchored) span certifies B2 is ruled out by Lemma TBB1(2): such patterns omit the unique `C` and match at least two `A`-runs.

**Recommended next packet.** Prove or refute that the end-anchored family is complete for all band candidate heads (analogous to B2 but against `EA_k`), or find a band candidate head with no end-anchored certificate/refutation; either requires a separate audited note.

**Branch/commit.** `research/506-s51-twoblockband-20261225` (to be filled after commit).
