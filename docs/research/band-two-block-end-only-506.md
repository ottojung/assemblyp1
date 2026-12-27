# Band `L < h < 2L`: only end-pattern placements are affordable for two-block certificates (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-26, written against `origin/optimal-noisy` at `bea80ec2` (this branch is based on it). It uses [two-block-certificates-506.md](two-block-certificates-506.md) (definitions of `sigma_d(k)`, `(k,d)`-pattern, `D_full`, `D_end`, `Full(H)`, `D(H)`, `H_0`, Proposition REG, the band remark) and [band-two-block-506.md](band-two-block-506.md) (Lemma B1: band forces end regime). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

In the band `L < h < 2L`, formalize the "only end patterns affordable" constraint for two-block certificates: a window/placement can touch at most end blocks in this band. The goal is a precise placement-level statement with a finite verifier, not a closure claim.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 [imported, audited]. `L >= 400`, `lambda = L - 1`. `H_0(h)` is the least `2^j L >= h` with `j >= 1`. For a scale `H = 2^j L`, `k = k(H) = min(klog(H), floor(L/2))`, `b_1 = ceil(k/2)`, `b_2 = floor(k/2)`. A two-block placement in a `lambda`-window is given by an offset `s` and span `d` with `0 <= s`, `k < d <= lambda`, `s + d <= lambda`; its point set is `s + sigma_d(k) = [s, s+b_1) ∪ [s+d-b_2, s+d)`. The placement touches the left end of the window if `s = 0`; it touches the right end if `s + d = lambda`. `D_full(k) = {k+1,...,lambda}`, `D_end = {lambda}`, and `D(H) = D_full(k(H))` if `Full(H)` else `D_end`.

## 1. Placement constraint

**Lemma EO (end-only placement in the band).** [proved] Assume `L >= 400` and `L < h < 2L` (the band).

1. `H_0(h) = 2L` and `Full(H_0(h))` is false; therefore `D(H_0(h)) = D_end = {lambda}`. (Imported from Lemma B1 of [band-two-block-506.md](band-two-block-506.md).)
2. At any scale `H >= H_0(h)` with `Full(H)` false, `D(H) = D_end = {lambda}`. (Imported from Proposition REG / Lemma B1 of [band-two-block-506.md](band-two-block-506.md); such scales form an initial interval.)
3. For fixed `k`, a two-block placement `(s,d)` lies in the end-regime tested family `D_end` iff `d = lambda` and `s = 0`. In that case its point set is `[0,b_1) ∪ [lambda-b_2, lambda)`, so the left block touches the left end of the window and the right block touches the right end of the window.
4. Conversely, every two-block placement with `s > 0` or `d < lambda` is outside `D_end`. Such a placement is in the tested family only at a scale where `Full(H)` holds (so `D(H)=D_full(k(H))` and `d in D_full(k(H))`).

*Proof.* (1)-(2) are Lemma B1 / Proposition REG as cited. (3) Membership in the end-regime tested family means `d in D_end = {lambda}` and `s+d <= lambda`, hence `d=lambda` and `s=0`. The point set is then `[0,b_1) ∪ [lambda-b_2,lambda)`, which touches both ends. (4) is the contrapositive of (3) together with the definition of `D(H)`. ∎

**Corollary EO-band (only end blocks in the band).** [proved] In the band `L < h < 2L`, at the truth scale `H_0(h)=2L` (and at every higher scale before `Full(H)` becomes true), the only affordable two-block placement for a `lambda`-window is the end pattern: left block `[0,b_1)` and right block `[lambda-b_2,lambda)`. No interior offset and no shorter span is affordable in that regime; a window/placement can touch only the two end blocks.

*Proof.* Immediate from Lemma EO(1)-(3). ∎

## 2. Finite check

[proved by finite enumeration; verifier [B],[C]] The verifier exhaustively enumerates all placements `(s,d)` for representative band parameters and checks:

- for `L=1000, h=1600, H_0=2000`: `Full(2000)` is false, `D(H_0)=D_end`, and among all valid `(s,d)` with `k=k(2000)=34` exactly one has `d in D_end`, namely `(s,d)=(0,999)`; its blocks are `[0,17)` and `[983,999)`.
- for `L=1000, h=1001, H_0=2000`: same end-only placement.
- for a non-band/non-full sanity case where `Full(H)` is true (`L=1000, H=8000`), `D(H)=D_full` and many placements are in the tested family.
- for every `L` in `400..2000` and sampled larger `L`, `Full(2L)` is false (imported check, same arithmetic as Lemma B1 / verifier [A] of band-two-block-506).

## 3. Scope and non-claims

[proved] This note states only the placement-level form of the end-regime affordability constraint. It does **not** claim:
- that the end pattern certifies every band window (Witness B2 of [band-two-block-506.md](band-two-block-506.md) is a counterexample);
- completeness or incompleteness of any end-anchored or other band-safe family beyond what is cited;
- any lower bound, closure of the band, or milestone-2 completion.

## 4. Verifier

[verify_506_band_two_block_end_only.py](verify_506_band_two_block_end_only.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim, prints `MUTATE: FAIL`, and exits 1.

Blocks:
- **[A]** Band/regime arithmetic: `Full(2L)` fails for `L=400..2000` and sampled larger `L`; `H_0=2L` in band.
- **[B]** Placement enumeration for band instances: only `(0,lambda)` is in `D_end`; its blocks touch both ends.
- **[C]** Non-full/full contrast: at `Full(8000)` true the full family contains many spans; at band scales only end span remains.
- **[L]** Every relative link in this note resolves from `docs/research/`.

## Ledger

**Question.** Formalize the "only end patterns affordable" constraint for two-block certificates in the band `L < h < 2L`, at placement level.

**Result.** Lemma EO / Corollary EO-band [proved]: in the band, `H_0=2L` and `Full(H_0)` is false (imported Lemma B1), so `D(H_0)=D_end={lambda}`; the only affordable two-block placement is `(s,d)=(0,lambda)`, whose left block touches the left window end and whose right block touches the right window end. Any placement with `s>0` or `d<lambda` is outside the end-regime family.

**Epistemic class.** [proved] logical/arithmetical consequence of imported Lemma B1 / Proposition REG and the two-block family definitions; finite enumeration sanity check. No closure or completion claim.

**Assumptions.** Scope lock #506, exactly `epsilon=1/20`; `L>=400`; definitions/imports from [two-block-certificates-506.md](two-block-certificates-506.md) and [band-two-block-506.md](band-two-block-506.md).

**Evidence.** [verify_506_band_two_block_end_only.py](verify_506_band_two_block_end_only.py) (`OK`, `--mutate` fails).

**Failed approaches.** None (direct formalization).

**Recommended next packet.** A band-safe data-chosen span/end-anchor test for candidate heads (affordable by [band-end-anchor-506.md](band-end-anchor-506.md) cost lemma) or an obstruction against end-anchored completeness for band candidate heads; separate audited note.

**Branch/commit.** `research/506-s51-m2twoblockband-20261226` (see final ledger).
