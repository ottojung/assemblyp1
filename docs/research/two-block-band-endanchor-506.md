# Two-block certificates in the band `L < h < 2L`: end-anchored sufficiency partial lemma (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `fe033c59` (this branch is based on it). It uses the merged/audited two-block note [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Lemma MONO2, Proposition REG, Proposition COST, end regime / `D_end`) and the band obstruction note [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2, Corollary B3), plus the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

In the band `L < h < 2L` (so `H_0(h)=2L`, end regime at the truth scale by Lemma B1 of [band-two-block-506.md](band-two-block-506.md)), the two-block proposer `XREP-2` tests only the end pattern at those scales. The end-anchored family `EA_k` (data-chosen span, right block fixed at the window end) is an affordable candidate repair (Lemma `EA-cost` of [band-end-anchor-506.md](band-end-anchor-506.md)). This note states one precise sufficiency partial lemma for that family: **when does the end pattern alone certify a window?** It complements the obstruction note [band-two-block-506.md](band-two-block-506.md), which shows the end pattern fails on Witness B2. No closure claim is made.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 [imported, audited]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A, C, G, T}`. `F` is a `lambda`-window of `S`; `c(Q)` counts cyclic occurrences. `k = k(H) = min(klog(H), floor(L/2))` for a scale `H = 2^j L`. `b_1 = ceil(k/2)`, `b_2 = floor(k/2)`. The **end pattern** of `F` is `E_k(F) = F|_{[0,b_1) ∪ [lambda - b_2, lambda)}` (span `lambda`, `k` points): the first `b_1` letters and the last `b_2` letters of `F`. The **right block** of the end pattern is `R_k(F) = F[lambda - b_2, lambda)` (length `b_2`). The **end-anchored family** is `EA_k(F) = { F|_{[s, s + b_1) ∪ [lambda - b_2, lambda)} : 0 <= s <= lambda - k }` (right block fixed, left block slides); the member `s = 0` is the end pattern.

## 1. Sufficiency partial lemma

**Lemma EA-rightblock (end pattern certifies when its right block is not shadowed).** [proved] Let `F` be a `lambda`-window of `S` with `c(F) >= 1`, and let `k >= 2` with `b_1 + b_2 = k <= lambda`. Let `R = R_k(F)` be the right block of the end pattern. If

`c(R) = c(F)`,

then the end pattern `E = E_k(F)` satisfies `c(E) = c(F)`. Hence `E` is a certificate for `F` (Lemma C2(2)-(3) of [two-block-certificates-506.md](two-block-certificates-506.md)), and consequently `EA_k(F)` contains a certificate.

*Proof.* `E` is a sub-pattern of `F` (its points are points of `F`), so Lemma C2(1) gives `c(E) >= c(F)`. `R` is a sub-pattern of `E` (the right block is contained in the end pattern), so Lemma C2(1) gives `c(E) <= c(R)` (adding the left-block points of `E` can only lower or keep the count). Under the hypothesis `c(R) = c(F)`, we get `c(F) <= c(E) <= c(F)`, hence `c(E) = c(F)`. Lemma C2(2) then makes `E` a certificate, and since `E` is the `s = 0` member of `EA_k(F)`, the family contains a certificate. ∎

**Corollary EA-rightblock-fail (shadow obstruction, restated).** [proved] If `c(R) > c(F)` (the right block is shadowed), the end pattern may or may not certify `F`: the inequality `c(F) <= c(E) <= c(R)` leaves `c(E)` anywhere in `[c(F), c(R)]`. Witness B2 of [band-two-block-506.md](band-two-block-506.md) is the case `c(F)=1`, `c(R)=2`, `c(E)=2` (end pattern not a certificate), while the sliding offsets `s = 481..497` in `EA_k` do certify. Thus Lemma EA-rightblock is a strict partial result: it gives a sufficient condition for the end pattern alone, not a completeness theorem for `EA_k`.

## 2. Finite verification

### 2.1 Clean instance (sufficiency holds)

Fix `L = 1000`, `H = 2L = 2000`, `k = k(H) = 34`, `b_1 = b_2 = 17`, and the primitive band word

`S_clean = A^{1000} C` (length `h = 1001`, `L < h < 2L`).

Let `F = S_clean[2, 2 + 999) = A^{998} C` (a `lambda`-window ending at the single `C`). Then `c(F) = 1` (only one `C`), `R = A^{16} C` has `c(R) = 1`, and the end pattern `E = A^{17} ... A^{16} C` has `c(E) = 1`. Lemma EA-rightblock applies: `c(R) = c(F) = 1` implies `c(E) = 1`, so `E` certifies `F` and `EA_k(F)` contains a certificate. (This word is already listed by `XREP`'s contiguous certificate `A^{29} C` (`k_S(h=1001)=30`); it is used only to verify the lemma's arithmetic, not as a new `C_506` member.)

### 2.2 Shadow instance (B2, sufficiency hypothesis fails)

Witness B2 of [band-two-block-506.md](band-two-block-506.md): `L = 1000`, `h = 1600`, `S = A^{1098} C A^{500} C`, `F = S[100, 100 + 999) = A^{998} C`, `k = k(2L) = 34`, `b_1 = b_2 = 17`. There `c(F) = 1`, but the right block `R = A^{16} C` occurs at both `C` positions, so `c(R) = 2 > 1 = c(F)`. Lemma EA-rightblock does not apply; indeed `c(E) = 2` (the end pattern is shadowed). The sliding members `s = 481..497` of `EA_k(F)` have count 1 and certify `F` (verified in [band-two-block-506.md](band-two-block-506.md) and [band-end-anchor-506.md](band-end-anchor-506.md)). Thus the hypothesis `c(R) = c(F)` is genuinely necessary for the end pattern alone, and its failure is exactly the B2 obstruction.

### 2.3 What this does not settle

Lemma EA-rightblock is a sufficient condition for the *end pattern alone*. It does not show that `EA_k` is complete for band candidate heads (a head may have `c(R) > c(F)` yet some sliding `s` certifies, as in B2, or may have no sliding certificate at all). It does not prove or disprove that the end-anchored family is a certificate family for every band truth, and it makes no `C_506` / BEST-membership, row-membership, lower-bound, or milestone-2 completion claim. It also does not re-audit the cost/soundness lemmas of [band-end-anchor-506.md](band-end-anchor-506.md).

## 3. Scope and non-claims

[proved] This note establishes only Lemma EA-rightblock and its two finite instances. It does **not** claim:
- completeness of `EA_k` for band candidate heads;
- that every band truth has a right block with `c(R) = c(F)` (B2 shows otherwise);
- any lower bound for the #506 milestone-2 family, any closure of the band, or milestone-2 completion;
- `C_506` membership for either instance.

[judgement] The lemma isolates the exact reason the end pattern succeeds (its right block is unshadowed) and fails (its right block is shadowed, as in B2). A band-safe proposer must either restrict to windows whose right block is unshadowed, or use the sliding offsets of `EA_k` (affordable by Lemma `EA-cost`), or a different mechanism.

## 4. Verifier

[verify_506_two_block_band_endanchor.py](verify_506_two_block_band_endanchor.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim, prints `MUTATE: FAIL`, and exits 1.

Blocks:
- **[A]** Band/regime arithmetic: `L=1000`, `h=1001` and `h=1600` in band; `Full(2L)` false; `k(2L)=34`, `b_1=b_2=17`.
- **[B]** Clean instance: `c(F)=1`, `c(R)=1`, `c(E)=1`, monotonicity `c(F) <= c(E) <= c(R)`, end pattern certifies.
- **[C]** Shadow instance (B2): `c(F)=1`, `c(R)=2`, `c(E)=2`, end pattern not a certificate; sliding offsets `481..497` certify (count 1); monotonicity.
- **[D]** Lemma inequality sanity on both instances.
- **[L]** Every relative link in this note resolves from `docs/research/`.

## Ledger

**Question.** Give one precisely stated partial lemma or obstruction for end-anchored two-block certificates in the band `L < h < 2L`, complementing the existing end-regime obstruction note.

**Result.** Lemma EA-rightblock [proved]: if the right block `R` of the end pattern has `c(R) = c(F)`, then `c(E_k(F)) = c(F)`, so the end pattern (and hence `EA_k`) certifies `F`. Clean instance `S = A^{1000} C` verifies `c(F)=c(R)=c(E)=1`. Shadow instance B2 has `c(F)=1`, `c(R)=c(E)=2`, so the hypothesis fails and the end pattern does not certify (sliding offsets `481..497` do).

**Epistemic class.** Lemma [proved] from Lemma C2 (imported, audited). Finite instances [proved by explicit counting in the verifier]. No completeness, lower bound, `C_506` membership, row membership, or milestone-2 completion claim.

**Assumptions.** Scope lock #506, exactly `epsilon=1/20`; `L >= 400`; definitions/imports from [two-block-certificates-506.md](two-block-certificates-506.md) and [band-two-block-506.md](band-two-block-506.md) as cited.

**Evidence.** [verify_506_two_block_band_endanchor.py](verify_506_two_block_band_endanchor.py) (`OK`, `--mutate` fails).

**Failed approaches.** None (small direct partial lemma). The hypothesis `c(R)=c(F)` is not necessary for `EA_k` completeness (B2 certifies via sliding offsets), so a right-block-only test is insufficient as a complete band mechanism.

**Recommended next packet.** Prove or refute completeness of the full sliding family `EA_k` for band candidate heads (find a band candidate head with no end-anchored certificate, analogous to B2 but against all of `EA_k`), or integrate Lemma EA-rightblock into the end-anchored cost/soundness note.

**Branch/commit.** See final ledger.
