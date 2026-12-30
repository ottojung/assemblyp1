# Band `L < h < 2L`: end-pattern certificate on a right-unique subclass and a parameterized obstruction class (#506, exactly `epsilon = 1/20`)

**Status:** small exact note; independently audited (PASS with repairs R-1..R-4, 2026-12-30, see [bl-balanced-band-endpattern-506-audit2.md](bl-balanced-band-endpattern-506-audit2.md)); not Lean-checked. 2026-12-30, written against `origin/optimal-noisy`. No merged note is edited, no leaf label is changed, and milestone 2 is not claimed.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (here in the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Imports from `origin/optimal-noisy`: [bl-twoblock-bandL-506.md](bl-twoblock-bandL-506.md) (Lemma B1 band end-regime, Witness B2 obstruction), [twoblockcertsband-506.md](twoblockcertsband-506.md) (end-pattern definition, Lemma EA-rightblock, Corollary B3), [band-end-anchor-506.md](band-end-anchor-506.md) (EA-cost/EA-select, candidate-head setting), [band-end-anchor-next-506.md](band-end-anchor-next-506.md) (BEA-OBS, imported obstruction, not rechecked), [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, RF, XREP-2 cost conventions), and [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (band row). Labels: `[proved]`, `[finite check]`, `[imported]`, `[numerical]`, `[open]`.

## 1. Question and result

In the band `L < h < 2L`, Lemma B1 of [bl-twoblock-bandL-506.md](bl-twoblock-bandL-506.md) gives `H_0(h)=2L`, `Full(2L)` false for `L >= 400`, and `D_S = D_end = {lambda}` at the truth scale; therefore the only affordable fixed two-block shape at truth scale is the end pattern (`lambda = L-1`). The fixed end pattern is not complete (Witness B2 / Corollary B3). This note gives one precise checkable result in that setting:

- **Constructive side (stated subclass).** For a band candidate head/window `F` of length `lambda`, let `R_k(F) = F|_{[lambda-b_2(k),lambda)}` be its right block and `E_k(F)` its end pattern. If `c(R_k(F)) = c(F)` (the *right-unique* condition), then `E_k(F)` certifies `F`. Testing only `E_k` is an `O(nL)` worst-case word-RAM certificate/proposer test for this subclass (one pattern per candidate head, after the standard prefix-sum setup). `[proved; imported cost envelope]`
- **Obstruction side (named witness class).** The parameterized band family `B2(L,a,b) : S = A^a C A^b C`, with `L < a+1+b+1 < 2L` and window `F = A^{L-2}C` at offset `a-(L-2)`, has `c(F)=1` but `c(R_k(F)) >= 2` and `c(E_k(F)) >= 2` on the verified finite grid (and in particular for the B2 witness `L=1000,a=1098,b=500`). Thus the fixed end pattern fails on this named witness class, for the structural reason that the right block is shadowed by the second `C` boundary. `[finite check]`

This is not a closure of the band, not a completeness theorem for `EA_k`, and not a milestone-2 completion claim.

## 2. Setup

Fix `L >= 400`, `lambda=L-1`, `L < h < 2L`, `H_0=2L`, `k=k(H_0)=min(klog(H_0), floor(L/2))`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`. For a string `F` of length `lambda`, `c(Q)` is the cyclic count of subpattern `Q` in `S` (Lemma C2 conventions, imported). The end pattern and right block are

```
E_k(F) = F|_{[0,b_1) union [lambda-b_2,lambda)},
R_k(F) = F|_{[lambda-b_2,lambda)}.
```

By Lemma B1 (`[imported, proved in bl-twoblock-bandL-506.md]`), `Full(2L)` is false and the truth-scale family is end-regime only. The fixed end pattern is affordable (one pattern); full `EA_k` sliding is affordable for candidate heads by Lemma EA-cost (`[imported]`) but is not known complete (BEA-OBS, `[imported]`).

## 3. Right-unique end-pattern certificate

**Lemma RU (right-unique end-pattern certificate).** `[proved]` Let `F` be a `lambda`-window with `c(F) >= 1`. If `c(R_k(F)) = c(F)`, then `c(E_k(F)) = c(F)`.

*Proof.* `E_k(F)` is a subpattern of `F`, and `R_k(F)` is a subpattern of `E_k(F)`. By Lemma C2(1) (containment), `c(F) <= c(E_k(F)) <= c(R_k(F))`. The hypothesis gives equality at the ends, hence `c(E_k(F)) = c(F)`. `q.e.d.`

**Proposition RU-proposer (stated subclass, O(nL)).** `[proved scope + imported cost envelope]` Define the *right-unique band subclass* `RU_k` (at scale `H_0=2L`) as the set of candidate heads/windows `F` in the band setting for which `c(R_k(F)) = c(F)`. The end-pattern certificate test

```
use the singleton end-pattern family {E_k(F)} for F
```

is sound on `RU_k`: by Lemma RU, `c(E_k(F)) = c(F)`, so `E_k(F)` is a true certificate for `F`. On the uniform event used by the fixed-family Bernstein bound, the singleton-family EA-select count-separation argument applies (`E_k(F)` is a subfamily of `EA_k(F)`): the observed mean of `E_k(F)` is within `e_2` of `c(F)/h`, and any selected pattern with mean within `e_2` of that value has true count `c(F)`. `[imported proof shape: band-end-anchor-506.md, Lemma EA-select]`

*Cost.* One end-pattern test uses one `k`-point pattern per candidate head. Per read this is `O(1)` work per head after the same `O(L)` prefix-sum setup used by Proposition COST / EA-cost (two block differences and one increment per pattern). Over at most `3V = 6H_0 = 12L` candidate heads this is at most `3V(3L+3)` operations per read, which is within the `36H_0 L` per-read EA-cost envelope and within the `O(nL)` worst-case word-RAM budget. Using the imported XREP-2 sample size `m_2 = 3.7096628 x 10^{10}` for the band instance `L=1000, H_0=2000, h=1600, u=3` gives `m_2 * 3V * (3L+3) = 1.33681 x 10^{18} <= 5.61737 x 10^{19}` (budget share `0.02380`). `[numerical; finite arithmetic]`

*Non-claim.* This does not decide membership in `RU_k` from data without the count test, does not cover windows outside `RU_k`, and does not handle false-pass refutation completeness except through the same count-separation mechanism when a count-0 end pattern is observed. It is not a full band proposer.

## 4. Parameterized obstruction class

**Definition (B2 family).** For integers `L>=400`, `a,b>=0` with `h=a+1+b+1` and `L < h < 2L`, define

```
S_{L,a,b} = A^a C A^b C,    h = a+b+2,
F_{L,a,b} = A^{L-2} C        (a length-lambda window at offset s0 = a-(L-2)).
```

The offset is valid when `a >= L-2`, so that `F_{L,a,b}` is the run-exit window ending at the first `C`.

**Proposition B2-OBS (fixed end pattern fails on the verified B2 grid).** `[finite check]` Fix `L=1000`, `H_0=2000`, `k=34`. For the explicit witness `S_{1000,1098,500}` (`h=1600`) and for every grid point in

```
a in {1030,1040,...,1120},  b in {350,375,...,550},  L < a+b+2 < 2L,
```

for which the window `F_{L,a,b}` is valid and has `c(F_{L,a,b})=1`, the verifier finds

```
c(F_{L,a,b}) = 1,   c(R_k(F_{L,a,b})) >= 2,   c(E_k(F_{L,a,b})) >= 2.
```

In particular the end pattern is not a certificate on any verified member of this class. The B2 witness of [bl-twoblock-bandL-506.md](bl-twoblock-bandL-506.md) is the point `a=1098,b=500`.

*Structural reason.* The right block ends with `C` at the first separator. The second `C` creates another window boundary where the same right-end `A^{b_2-1}C` block occurs; on the verified grid this makes `R_k(F)` shadowed, and the end pattern inherits that shadow. This is the same right-block-shadow mechanism as Witness B2, stated as a parameterized family rather than a single point. `[finite check for the grid; structural explanation is judgement-level]`

**Positive control (G2 family).** The same grid with right separator changed from `C` to `G`,

```
G2(L,a,b): S = A^a C A^b G,
```

has `c(R_k(F)) = c(F) = 1` and `c(E_k(F)) = 1` on the verified grid points where the window is valid. This confirms the RU implication on a concrete positive subclass and shows the failure in B2 is caused by the shadowing right separator, not by the band regime alone. `[finite check]`

## 5. Verifier

[verify_506_bl_balanced_band_endpattern.py](verify_506_bl_balanced_band_endpattern.py) (`python3 -I`, standard library) prints `OK` and exits 0. `--mutate` flips one checked claim per block, reports each caught block, prints `MUTATE: caught 4/4 blocks`, and exits 1 when all mutations are caught (exit 2 if any mutation escapes).

Blocks:
- **[A]** Band/regime arithmetic: `H_0=2L`, `Full(2L)` false on `L=400..1200` and sampled large `L`, `k(2000)=34`.
- **[B]** B2 obstruction class: explicit B2 witness and parameterized `B2(L,a,b)` grid, checking primitivity/band/`c(F)=1`/`c(R)>=2`/`c(E)>=2`.
- **[C]** Right-unique positive class: G2 control and parameterized grid, checking `c(F)=c(R)=c(E)=1` and the containment inequality `c(F)<=c(E)<=c(R)`.
- **[D]** Cost arithmetic: one-end-pattern-per-head `O(nL)` envelope, imported `m_2`, and comparison to EA-cost and the `c_X2*c_B*h^4*u` budget.
- **[L]** Relative markdown links resolve.

## 6. Scope and non-claims

- No closure of the band `L < h < 2L`, no closure of `C_506`, no milestone-2 completion claim.
- No claim that `B2/G2` members lie in `C_506(L)` (singleton `L`-spectrum fibre is not checked here); they are explicit primitive band witnesses for the end-pattern mechanism.
- No claim that RU covers all band candidate heads; BEA-OBS remains an imported obstruction to EA completeness.
- No claim that the fixed end pattern is the right general mechanism; it is sufficient only on the stated right-unique subclass and fails on the named B2 obstruction class.
- No other noise rate, no lower bound.

## 7. Ledger

- **Question.** In the band `L < h < 2L` (end-regime only, `Full(2L)` false), give one precise checkable end-pattern certificate/proposer result for a stated subclass, or an explicit finite obstruction showing fixed/affordable end-pattern families fail on a named witness class.
- **Result.** Lemma RU gives a sound end-pattern certificate on the right-unique subclass `RU_k` (`c(R_k(F))=c(F) => c(E_k(F))=c(F)`), with an `O(nL)` one-pattern-per-head cost envelope. The parameterized band family `B2(L,a,b)=A^a C A^b C` is a named obstruction class on the verified grid: `c(F)=1` but the right block and end pattern are shadowed (`>=2`). The G2 control (`A^a C A^b G`) lies in the positive subclass on the verified grid.
- **Epistemic class.** `[proved]` Lemma RU and the cost/count-separation argument shape (imported). `[imported]` Lemma B1/C2/EA-cost/EA-select/BEA-OBS and XREP-2 parameters. `[finite check]` B2/G2 parameterized grids, containment, and budget arithmetic in the verifier. `[open]` any complete affordable band mechanism.
- **Assumptions.** Scope lock #506 M2, exactly `epsilon=1/20`, band `L<h<2L`, `L>=400`, primitive circular truth, XREP-2 conventions as imported.
- **Evidence.** `python3 -I docs/research/verify_506_bl_balanced_band_endpattern.py` (`OK`) and `--mutate` (four blocks caught); `python3 scripts/check-research-docs.py`.
- **Failed approaches.** Fixed end pattern as a general band certificate (fails on B2 and on the whole B2 grid). EA_k completeness is not available as a fallback (BEA-OBS, imported).
- **Recommended next packet.** Either prove a checkable sufficient condition that enlarges `RU_k` (e.g. a data-chosen end-anchored offset with a right-unique/right-minimal certificate condition) while keeping `O(nL)` cost, or give a stronger structural obstruction class for all fixed affordable end-pattern families (not just the fixed end pattern) inside the band residual.
- **Branch/commit.** `research/506-s51-bl-balanced-band-endpattern-20261230` / (see git log).
