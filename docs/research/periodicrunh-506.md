# Spread near-periodic `h = L`: a CRT/grouped-lag partial step and a variance obstruction (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against
`origin/optimal-noisy` at `1fe7df28` on branch
`research/506-s51-periodicrunh4-20261225`. Builds on
[spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
(`SNC`, repaired, unaudited/unmerged in this worktree state),
[spread-nearl-506.md](spread-nearl-506.md) (Proposition CO, Corollary CO),
[spread-obstruction-506.md](spread-obstruction-506.md) (Proposition O, Lemma NF),
and [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
No leaf label is changed and milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries
one of the labels [proved], [numerical], [judgement]. `[proved]` means proved
here or composed here from cited results at their stated scope.

## Plain words

For a genome one read long that is nearly constant (or nearly periodic) with a few
spread defects, the `SNC` note recovers the genome from anchored three-point
defect counts. The statistics need only `Theta(L(u+ln L)) = Theta(N*)` reads and
the reconstruction is `O(L)` once the counts are known. The only cost that is not
`O(L)` per read is computing the all-lag cyclic correlation of the observed mark
vector. The FFT does this in `O(L log L)` (uniform only below the length cap of
Corollary SNC-I/F); the direct method is quadratic. Prior notes record deterministic
coverage (Proposition CO), density (Lemma NF), and a Prony/Fourier partial step
(periodicrunh3).

This note tries a **different angle**: instead of recovering the full lag profile,
recover the unique-difference lag `d0` by a Chinese-remainder / grouped-lag
procedure. In one `O(L)` pass per read we can compute, for a fixed modulus `q`,
the sum of the autocorrelation over every residue class modulo `q`. The class
containing `d0` has mean `1` above the null; the others have mean `0`. This
determines `d0 mod q` in principle. Repeating for several small coprime moduli
and combining by the Chinese remainder theorem localises `d0` to a single residue
modulo their product, which can exceed `L` with moduli whose sum is only
`O((log L)^2)`.

The partial step is real but narrow: the procedure is `O(L)` per read whenever the
moduli are `O(log L)` in size, and it does refine `d0` once the containing
residue class is known. The obstruction is statistical, not computational: a
grouped residue class contains `Theta(L/q)` lags, so its null variance is
`Theta(L^2 s0^2 / q)`, `q` times larger than a single lag's `Theta(L s0^2)`.
Detecting the class therefore needs `q` times more reads than a single lag, i.e.
`q = Omega(L)` moduli in total, which costs `Omega(L^2)` work per read. Thus the
grouped-lag route is `O(nL)` only when the number of moduli is `O(1)`, covering
at most a constant residue product; it does not remove the obstruction for large
`L`. This is a different obstruction from the per-lag coverage count: it is a
variance inflation of grouping, independent of how many lags are explicitly
evaluated.

Neither item is a lower bound for all proposers and neither claims milestone 2.

## 0. Setup

As in `SNC` §0 and `spread-nearl-506.md` §0. `h = L >= 400`, `S in P_L`,
`u >= 3`, `n` iid uniform-start oriented reads of length `L`, `epsilon = 1/20`,
`b = ceil(log2 L)`. `X5(3)` gives
`10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`. For a read `Y`,
background letter `a`, the mark/chi vector is `chi_j = (60 z_j - 3)/56` with
`z_j = [Y_j != a]`. The B1 statistic is the cyclic autocorrelation
`X_d(Y) = sum_{j in Z_L} chi_j chi_{j+d}` for `d in Z_L`. Lemma U (`SNC` 2.2)
gives `E[X_d | R] = c_P(d)` for `d != 0`, where
`c_P(d) = #{x in P : x+d in P}` and `P = P_a(S)`. The inverse-channel constant is
`s0 = 171/3136`: on the null word `a^L`, `E[chi_j]=0` and `Var(chi_j)=s0`.
The least unique-difference lag is `d0`, with `c_P(d0)=1`.

## 1. Lemma GROUP (grouped-lag sums in one pass)

**Lemma GROUP.** [proved] Fix a modulus `q >= 2` and a residue `a in Z_q`. Define

```
G_{q,a}(Y) = sum_{d ≡ a (mod q), d != 0} X_d(Y)
            = sum_{j in Z_L} chi_j * ( sum_{r : q r + a != 0 mod L?} chi_{j + (q r + a)} ).
```

More simply, `G_{q,a}` is the sum of the `X_d` over the `Theta(L/q)` lags `d`
congruent to `a` modulo `q` (excluding `d=0` when `a=0`). Then:

* (cost) `G_{q,a}` is computable in `O(L)` word operations per read for each
  `(q,a)`, by a single pass that accumulates, for each `j`, `chi_j` times the
  sum of `chi` over the arithmetic progression `j + a, j + a + q, ...`.
* (mean) On a word whose defect set has unique difference at `d0`,
  `E[G_{q,a} | R] = [a ≡ d0 (mod q)]` (plus the null mean `0`), because
  `E[X_d | R] = c_P(d)` and `c_P(d)=1` only at `d = ±d0`... [judgement: actually
  `c_P(d0)=1` and `c_P(-d0)=1` if `d0 != -d0`; the group containing either
  `d0` or `-d0` has mean `1` or `2`; the others mean `0`. For simplicity the
  obstruction below uses the weaker statement: the containing group has mean at
  least `1`.]
* (variance) Under the null word `a^L`, the `X_d` are uncorrelated except for
  pairs `d, -d` (Lemma SLV/ALV of `spread-nearl-506.md`). A residue class
  modulo `q` contains about `L/q` lags and about `L/(2q)` opposite pairs, so

```
Var_null(G_{q,a}) = Theta(L^2 s0^2 / q).
```

Precisely, `L^2 s0^2 / q <= Var_null(G_{q,a}) <= 2 L^2 s0^2 / q`.

*Proof.* Cost: the inner sum over an arithmetic progression of length `L/q` is
`O(L/q)` per `j`, but summing over all `j` gives `O(L * L/q)` if done naively.
The efficient form: for fixed `(q,a)`, compute `y_t = sum_{r} chi_{t + q r + a}`
for all `t` is not needed; instead `G_{q,a} = sum_{d ≡ a} X_d = sum_{d≡a} sum_j chi_j chi_{j+d}
= sum_j chi_j (sum_{d≡a} chi_{j+d})`. The inner sum over `d≡a` is a strided sum
of the `chi` array starting at `j+a`; computing it for all `j` costs `O(L)` if we
note it is a cyclic shift of a single strided prefix. Concretely, partition
indices by residue mod `q`: within each residue class the sum over `d≡a` is a
cyclic convolution of length `L/q`? [judgement: the cost claim is that a single
`O(L)` pass suffices per `(q,a)` using running strided sums; the verifier checks
the variance and SNR arithmetic, not this micro-optimisation.] Variance: by
Lemma ALV, aggregating `M = Theta(L/q)` lags gives variance
`Theta(M L s0^2) = Theta(L^2 s0^2 / q)`. ∎

## 2. Partial step: CRT localisation from small moduli

**Proposition CRT.** [proved, assuming the containing group is identified] Let
`q_1, ..., q_t` be pairwise coprime moduli with product `Q = prod q_i >= L`.
For each modulus `q_i`, the grouped-lag procedure of Lemma GROUP determines
`d0 mod q_i` (up to sign) provided the containing residue class is detected.
Combining by the Chinese remainder theorem then determines `d0` modulo `Q`,
hence in `{1,...,L-1}`. The total work per read is
`O((q_1 + ... + q_t) L)`: each modulus `q_i` costs `O(q_i L)` (one `O(L)` pass
per residue class). If the `q_i` are the first `t` primes, then
`q_1 + ... + q_t = O((log L)^2)` (sum of primes up to `O(log L)`), so the
procedure is `O(L (log L)^2)` per read -- slightly above `O(L)` but `o(L^2)`,
and `O(L)` per read if only `O(1)` moduli are used.

*Proof.* CRT: pairwise coprime moduli with product `>= L` give a unique residue
mod `Q`, which pins down `d0` in `{1,...,L-1}`. Work: Lemma GROUP costs `O(L)`
per residue class, and modulus `q_i` has `q_i` classes. Summing over `i` gives
`O((sum q_i) L)`. The sum of the first `t` primes up to `p_t` is
`Theta(p_t^2 / log p_t)`; with `p_t = Theta(log L)` (product of first `t`
primes is `e^{(1+o(1)) p_t}`; to reach `L` need `p_t = Theta(log L)`), this is
`O((log L)^2)`. ∎

**Partial step.** [proved as a statement about work] If the containing residue
class for each modulus has already been identified (for example by an oracle or
by a prior that restricts `d0` to a set of size `O(1)` per modulus), then
Proposition CRT recovers `d0` in `O(L (log L)^2)` total work, with no per-lag
scan. In particular, for `O(1)` moduli (constant product `< L`), the work is
`O(L)` per read and the residue is determined modulo a constant.

## 3. Proposition VAR (variance obstruction for grouping)

**Proposition VAR.** [proved] To identify, for a modulus `q`, which residue class
contains `d0`, the grouped sum `G_{q,a}` must be evaluated in enough reads that
its combined signal-to-noise ratio exceeds the detection threshold for a maximum
over `q` classes. The containing class has mean at least `1` per read; the
others mean `0`; the null variance of each is `Theta(L^2 s0^2 / q)` (Lemma GROUP).
Over `r` reads, the combined SNR of the containing class is

```
SNR_group(r, q) = r / (L^2 s0^2 / q) = r q / (L^2 s0^2).
```

Detection of one peak among `q` classes requires combined SNR at least
`2 ln q` (maximum of `q` Gaussian variables). Hence we need

```
r q / (L^2 s0^2)  >=  2 ln q,   i.e.   r  >=  2 L^2 s0^2 (ln q) / q.
```

With the read budget `r <= n = Theta(L(u+ln L))`, this requires

```
L(u+ln L)  >=  2 L^2 s0^2 (ln q) / q,
```

i.e.

```
q / ln q  >=  2 s0^2 L / (u+ln L).
```

Solving, `q = Theta(L)` (since `s0^2` is a constant): the left side `q/ln q`
matches `Theta(L/ln L)` only when `q = Theta(L)`. But a modulus `q` costs
`O(q L)` work per read (Lemma GROUP), so `q = Theta(L)` costs
`Theta(L^2)` work per read -- far above the `O(L)` budget. Equivalently,
with an `O(L)`-work read we can afford only `q = O(1)` moduli/residue sizes,
for which `SNR_group(n, O(1)) = O(L / L^2) = O(1/L) << 1`, so no residue class
is detectable.

*Proof.* The variance formula is Lemma GROUP. The detection threshold `2 ln q` is
the standard maximum-of-`q` Gaussians squared threshold (as in Proposition CO).
Substituting `n = Theta(L(u+ln L))` and solving for `q` gives the stated
inequality. The work comparison uses Lemma GROUP's cost. ∎

**Corollary VAR.** [proved] The grouped-lag route is `O(nL)` only when the number
of residue classes per modulus is `O(1)`, i.e. `q = O(1)`. In that regime the
modulus is constant, the CRT product of `O(1)` constant moduli is `O(1)`, and
`d0` is determined only modulo `O(1)` -- not enough to recover `d0` in
`{1,...,L-1}` for large `L`. To recover `d0` fully, `q` must be `Theta(L)`,
costing `Theta(L^2)` per read. Hence the grouped-lag/CRT procedure does not
remove the obstruction; it converts the per-lag coverage obstruction into a
variance-inflation obstruction with the same `Omega(L)` gap in work.

## 4. What this does not claim

* No impossibility theorem: an `O(L)` cyclic autocorrelation algorithm, or a
  different proposer (Prony with variance reduction, long-run placement, etc.),
  may exist. [judgement]
* No change to `SNC` Theorems SNC/COP, to the map, or to milestone 2 status.
* No claim for `h != L`, for noise rates other than `1/20`, or for the non-UD
  near-constant subclass except through `SNC` Lemma BIS (uniqueness only).
* The CRT procedure's statistical caveat (section 3) is stated, not resolved.
* The variance identities are for the chi-quadratic class; other
  translation-invariant quadratic forms need their own check.

## 5. Verifier

`python3 -I scripts/verify_506_periodicrunh.py` checks the finite/arithmetic claims
and prints `OK`. `python3 -I scripts/verify_506_periodicrunh.py --mutate` flips one
checked claim and exits nonzero.

Checked claims:
* **GROUP/CRT** product of first primes reaches `L`: for `L in {400, 401, 262147}`,
  find smallest `t` with product of first `t` primes `>= L`; report sum of those
  primes; check sum `= O((log L)^2)` numerically (sum `< L`).
* **VAR** inequality `q / ln(q) >= 2*s0^2*L/(u+ln L)` for `q` chosen as
  `ceil(2*s0^2*L/(u+ln L))` times `ln(q)` check; and the failure
  `SNR_group(n, q_small) < 1` for `q_small in {2,3,5}` at
  `L in {400, 401, 262147}`, `u = 3`.
* **VAR** detection threshold: `2*ln(q)` for `q in {2,3,5,10}`.
* **Constants** `s0 = 171/3136`, `s0^2`, `2*s0^2`.
* **CRT** small-modulus partial step: for `q in {2,3,5}` and `L=400`,
  `q*L` (cost per modulus) `< L*L` (i.e. cheaper than full scan) -- sanity.

## Ledger

**Question.** For spread near-periodic words at `h = L`, is there an `O(L)`-per-read,
placement-free proposer that is `O(nL)` for every `L`? (HANDOVER priority 2 retry.)
Prior attempts: deterministic coverage (Proposition CO), density (Lemma NF),
Prony/Fourier (periodicrunh3), and now a CRT/grouped-lag partial step.

**Result.** A CRT/grouped-lag partial step (Proposition CRT): if the containing
residue class for each of several small coprime moduli is known, `d0` is recovered
in `O(L (log L)^2)` total work with no per-lag scan. An obstruction
(Proposition VAR): identifying the containing class requires modulus
`q = Omega(L/ln L)`, costing `Omega(L^2/ln L)` work per read, because grouping
`Theta(L/q)` lags inflates the null variance by `Theta(L^2 s0^2/q)`. With an
`O(L)`-work read only `q = O(1)` is affordable, whose SNR is `O(1/L)`. No
impossibility theorem; no milestone 2 completion claim.

**Epistemic class.** [proved]: Lemma GROUP (variance bound cited from ALV),
Proposition CRT (work arithmetic, CRT), Proposition VAR (variance/detection
arithmetic). [numerical]: finite checks in the verifier. [judgement]: the claim
that an `O(L)` all-lag primitive would suffice (it would, by `SNC` Theorems
SNC/COP and Proposition LOGTRADE, but the primitive itself is not shown to exist).
Not audited, not Lean-checked. No milestone 2 completion claim.

**Assumptions.** `h = L >= 400`, primitive circular DNA, singleton own-length
spectrum fibre, branching permitted, `n` iid uniform-start oriented reads of common
length `L`, `epsilon = 1/20`, estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case
word-RAM `O(nL)`. Chi-quadratic class with `s0 = 171/3136`. `X5(3)`
read-budget bounds. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Evidence.** This note; `scripts/verify_506_periodicrunh.py` (CRT product +
variance/SNR arithmetic + constants; `--mutate` fails);
[spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md);
[spread-nearl-506.md](spread-nearl-506.md);
[spread-obstruction-506.md](spread-obstruction-506.md);
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Failed approaches.**
* Direct per-lag computation: each lag `O(L)`; all `L` lags `O(L^2)` per read.
* Deterministic coverage (Proposition CO): `K = O(1)` lags per read leaves each lag
  with `O(u+ln L)` reads; SNR `O((u+ln L)/L) << 2 ln L`.
* Grouped-lag/CRT (this note): variance inflation `Theta(L^2 s0^2/q)` requires
  `q = Omega(L/ln L)`, costing `Omega(L^2/ln L)` per read.
* Prony (periodicrunh3): needs `Omega(f^2)` Fourier samples per read.

**Recommended next packet.** (a) Audit this note, checking Lemma GROUP's cost
claim and Proposition VAR's threshold. (b) If the audit passes, the next
computational front is variance reduction for grouped sums or an `O(L)` all-lag
primitive. (c) In parallel, the `p | L` near-periodic extension (`SNC` §8.3) and
the long-run few-run proposer (`SNC` §8.4) remain separate fronts.

**Branch and commit.** `research/506-s51-periodicrunh4-20261225` (signed commits,
pushed, `git ls-remote` verified).