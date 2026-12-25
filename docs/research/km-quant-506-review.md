# Audit: km-quant-506 (K_M quantification for Guard M / LC-K chain) (#506)

Status: **independent audit note** (not Lean-checked). Session 51, 2026-12-25.
Auditor branch: `research/506-s51-kmquantaudit-20261225`, based on
`origin/research/506-s51-kmquant-20261225` at `1e81f3f` with
`origin/optimal-noisy` (`fd8cba66`) merged in.

Audit target: `docs/research/km-quant-506.md` and
`docs/research/verify_506_km_quant.py` at `1e81f3f` (Otto Jung /
OpenCode iceman-free co-author). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2,
epsilon = 1/20 only). This audit does not change the goal and does not claim
milestone 2 completion.

## Files inspected

- `docs/research/km-quant-506.md` (target)
- `docs/research/verify_506_km_quant.py` (target)
- `docs/research/tournament-bgl-506.md` (Lemma M / Guard M / Theorem TOUR2 source)
- `docs/research/tournament-bgl-506-review.md` (R-BG-1 context)
- `docs/research/list-completeness-map-v2-506.md` (R-V2-5 / C_LO / M2-C usage)
- `docs/research/lc-k-family-size-506-review.md` (LC-K guard/constant review;
  the cited `lc-k-family-size-506.md` note is not present in the target/optimal-noisy tree)
- `docs/research/tournament-composition-506.md` (chain context)

## Item 1 — Trace exact definition/use of K_M in LC-K/LO-F/M2-C chain; bound/condition proved/sufficient

**Verdict: PASS (with narrowing repairs R-KMQ-1, R-KMQ-2).**

Definition trace is faithful. `tournament-bgl-506.md` Lemma M defines `K_M` as
the absolute constant for the exact deterministic CRT membership test
"`g in C_506(L)`": primitivity O(h), de Bruijn multigraph build by sorting
cyclic (L-1)-windows O(hL log h) <= O(h^3), CRT over primes p <= X(h) up to
`sum_{p <= X} floor(log2 p) >= need(h)`, `need(h)=2h+h*ceil(log2 h)+1`, BEST
residue test by Laplacian-minor determinant mod p. This matches the note.

Use trace is faithful. Guard M in bgl uses `nL < K_M k B^4` and (for the
fixed k<=16 theorem) `C >= 16 K_M/(3 c_B)`. The note correctly gives the
general-k guard condition `C >= K_M k/(3 c_B)` and specializes to k<=16.
Theorem TOUR2 cites `C >= 16 K_M/(3 c_B)` and `K_M <= 10^9` placeholder;
map-v2/LC-K review use `C >= 17500 k K_M` with `1/(3 c_B) < 17500` and
`C_LO(k)` including `17500*k*K_M` and `R_3b(k)` (review R-LK-3 shape). The
map-v2 states the R-V2-5 equality caveat `K_M > 2^4123`; the note's
`64 <= 2^4123` consequence is arithmetically sufficient for that caveat.

Arithmetic/proof check:
- `1/(3*c_B) = 228*v5/ln 2 = 10367616/(855*ln 2) = 17493.928... < 17500`. Correct.
- Q1 stopping-rule algebra: `need(h) <= A(h)+h+1 <= 2*A(h)` and
  `sum_{p<=x} floor(log2 p) >= theta(x)/ln2 - pi(x) > x*(0.72135 - 1.25506/ln x)
  >= 0.38*x` for `x>=41` (since `ln 41 = 3.7136 >= 3.6767`). Correct.
  `X0(h)=8*A(h)+64 >= 112 > 41`, so the RS branch applies; the "+64" text is
  only a loose explicit constant, not a small-x RS exception.
- Q1 prime-count asymptotic: for h>=16, `A(h)>=6h`, `X0(h) < 8.67*A(h)`,
  `ln(X0(h)) >= ln(h)+3.46`, and `(1.4427*ln(h)+2)/(ln(h)+3.46) <= 1.4427`;
  hence `P(h)=pi(X0(h)) < 1.25506*8.67*1.4427*h < 15.7*h <= 16*h`. Correct.
- Q2 Gaussian elimination count: `sum (2*j^2-j) = m*(m+1)*(4*m-1)/6 = 2*m^3/3 + m^2/2 - m/6 <= 4*m^3/3` (valid upper bound; loose by factor ~2). Correct as an upper bound.
- Q3: `X0(h) <= 20*h^2` for h>=4 follows from `log2(h) <= h` (`8*h^2+16*h+64 <= 20*h^2` at h>=4). Correct. Small-h `X0 <= 784` checked.
- Proposition K_M: conservative `64*h^4` bound is sufficient (actual verifier
  worst ratio is 46.0 with the stated tight formula / 41.69 with actual primes
  up to 20000). The consequence `17500*128*64 = 143,360,000 < 1.44e8` is
  correct.

Repairs applied (narrowing, not strengthening):
- **R-KMQ-1 (note, arithmetic statement).** The note stated
  "For 2 <= h <= 15, direct computation gives `P(h) <= 53 <= 16*h`" but defined
  `P(h) := pi(X0(h))`; actual values are `P(2)=29, ..., P(15)=136` (max 136).
  Replaced by the correct value `P(h)=pi(X0(h)) <= 136`, hence `<= 16*h`, with
  worst ratio `P(2)/2=14.5`. The bound `P(h) <= 16*h` was and remains true.
- **R-KMQ-2 (note, wording).** "number of primes used is `P(h) := pi(X0(h))`"
  was ambiguous (could read as equality). Narrowed to "number of primes up to
  `X0(h)` is `P(h) := pi(X0(h)) <= 16*h` (so the stopping rule uses at most
  `P(h)` primes)".

## Item 2 — Arithmetic, prime-count bounds, and model-dependency honestly stated

**Verdict: PASS.**

The arithmetic is explicit and reproducible. Prime-count bound is stated as a
proved upper bound from Rosser-Schoenfeld plus finite small-h check. The note is
honest that K_M is model-dependent through word size (`C_arith(w,X0(h))`,
R-BG-1 condition), that quoting `K_M=10^9` is a legacy weaker placeholder, and
that the result does not change theorem truth / does not close milestone 2.
It also separates "one-word modular arithmetic" unit from general word-RAM.

Minor observation (no repair required): bgl states `pi(x) < 1.26 x/ln x` while
the note uses the sharper RS constant `1.25506`; both are valid upper bounds and
the note's choice is conservative in the right direction. The bgl Guard M text
hardcodes `k=16` in the consequence (`C >= 16 K_M/(3 c_B)`) though the guard
formula contains `k`; the note's general-k restatement is the right
generalization and is labelled as such.

## Item 3 — Rerun verifier; check it tests the claimed inequalities

**Verdict: PASS with repair R-KMQ-3.**

Reran in this worktree:

- `python3 -I docs/research/verify_506_km_quant.py` -> `OK: km-quant-506 checks passed`.
  Reported: `[P] worst P(h)/h = 14.5000 at h=2` (h<=20000); `[A] asymptotic constant = 15.69855 < 15.7`; `[X] X0(h) <= 20*h^2` and bit bound h<=100000; `[G/T] gauss formula checked h<=200000; worst 16*h*ops/h^4 = 46.0000 at h=2`; `[T] actual-prime total ratio h<=20000 worst = 41.6875 at h=2`; `[C] 1/(3*c_B)=17493.928 < 17500; guard(k=128)=143360000; C_LO/guard >= 1.56e+07`.
- `python3 -I docs/research/verify_506_km_quant.py --mutate P/G/T/A/C` -> all
  caught (exit 1) with concrete failing witnesses.

Coverage assessment:
- Tests `P(h)=pi(X0(h)) <= 16*h` directly (h<=20000) and asymptotic constants.
- Tests Gaussian-elimination closed form identity and per-prime/total ratio.
- Tests `X0(h)<=20*h^2`, bit bound, `1/(3*c_B)<17500`, guard arithmetic,
  domination over `C_LO(k)`, and `64 <= 2^4123`.
- **Gap repaired (R-KMQ-3):** the verifier did not check the actual
  stopping-rule inequality `sum_{p <= X0(h)} floor(log2 p) >= need(h)`, although
  Lemma Q1 claims it and `prime_count_for_h` was dead code. Added a prefix-sum
  stopping-rule check inside `[P]` for `h<=20000`. After repair the verifier
  still passes.

Residual caveat (not a merge blocker): the mutations are synthetic/wrapper-level
(force a wrong constant/formula) rather than semantic perturbations of the
mathematical argument; they confirm the harness fails on obvious wrong bounds
but do not certify proof completeness. The h<=20000/100000/200000 ranges are
finite checks supporting, not replacing, the asymptotic proof.

## Item 4 — Scope/labels honest; no milestone 2 claim; merge line

**Verdict: PASS.**

The note is clearly labelled "research note, proved here (explicit arithmetic
bound...), checked by a small verifier; not Lean-checked" and states "This note
only quantifies the existing `K_M` constant; it does not change the goal and
does not claim milestone 2 completion." The ledger repeats "does not close
milestone 2" and "model-dependency explicit (R-BG-1)". No Lean build, no new
axiom/sorry/admit, no other-noise-rate claims. Epistemic labels (`[proved]`,
`[imported]`, finite verification) are used consistently.

The target note did not include an "Overall for merge..." line (this review
supplies it). The cited `lc-k-family-size-506.md` file is absent from the tree;
the note's load-bearing LC-K references go through the existing review/map-v2
and the guard formula is independently checkable, so this is not a mathematical
blocker but should be cleaned up if/when that note is merged.

## Repairs applied on this audit branch

- R-KMQ-1: corrected false `P(h) <= 53` small-h value to `P(h)=pi(X0(h)) <= 136` (h<=15), preserving the true `P(h) <= 16*h` bound.
- R-KMQ-2: narrowed "number of primes used is P(h)" to "number of primes up to X0(h) is P(h)...".
- R-KMQ-3: added explicit stopping-rule sum check (`sum_{p<=X0(h)} floor(log2 p) >= need(h)`) to `verify_506_km_quant.py`.

## Required merge check

`git merge-tree $(git merge-base origin/optimal-noisy HEAD) origin/optimal-noisy HEAD`
produced no conflict/change-in-both markers for the audited files (clean).

## Scope / non-claims

This audit does not claim milestone 2 completion, does not promote the bound to
a Lean theorem, does not generalize beyond epsilon=1/20, and does not alter the
tournament/LC-K theorem statements beyond the cited K_M arithmetic bound.

Overall for merge into `optimal-noisy`: **PASS after R-KMQ-1..R-KMQ-3 repairs (applied on this audit branch).** The K_M definition/use trace is faithful, the 17500*k*K_M / 1.44e8 / 2^4123 consequences are arithmetically sound under the stated R-BG-1 one-word modular condition, and the verifier now checks the stopping-rule sum it previously omitted; remaining caveats are explicit (model-dependent C_arith, finite-check range, synthetic mutations) and non-blocking.
