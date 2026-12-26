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
containing `d0` carries the `c_P(d0)=1` excess, but other lags may also contribute
(UD does not force `c_P(d)=0` for `d != ±d0`), so class means can collide; the
route is therefore a variance/SNR test for an `O(1)` excess, not a clean
unique-mean fingerprint. Repeating for several small coprime moduli and combining
by the Chinese remainder theorem would localise `d0` modulo their product, which
can exceed `L` with moduli whose sum is only `O((log L)^2)`, provided the
containing class is identified.

The partial step is real but narrow: the procedure is `O(L)` per read per residue
class (hence `O(qL)` per modulus) by a strided sliding-window sum, and it would
refine `d0` once the containing residue class is known. The obstruction is
statistical, not computational: a grouped residue class contains `M = L/q + O(1)`
lags, so its null variance is `Var_null(G_{q,a}) = L*s0^2*(M+delta+2p(D)) =
Theta(L^2 s0^2 / q)`, about `q` times larger than a single lag's `Theta(L s0^2)`.
Detecting an `O(1)` mean excess over this variance at the `X5(3)` read budget
forces `q / ln q = Omega(L/(u+ln L))` (hence `q = Omega(L ln ln L/(u+ln L))`),
which costs `Omega(L^2 ln ln L/(u+ln L))` work per read. Thus the grouped-lag
route is `O(nL)` only when `q = O(1)`, covering at most a constant residue
product; it does not remove the obstruction for large `L`. This is a different
obstruction from the per-lag coverage count: it is a variance inflation of
grouping, independent of how many lags are explicitly evaluated.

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

**Lemma GROUP.** [proved, variance/mean; cost algorithm given] Fix a modulus `q >= 2` and a residue `a in Z_q`. Write
`D_{q,a} := {d in {1,...,L-1} : d ≡ a (mod q)}` and define

```
G_{q,a}(Y) = sum_{d in D_{q,a}} X_d(Y)
           = sum_{j in Z_L} chi_j * S_{q,a}(j),
    where S_{q,a}(j) := sum_{d in D_{q,a}} chi_{j+d}.
```

`G_{q,a}` is the sum of the `X_d` over the `M = |D_{q,a}| = L/q + O(1)` lags in
the residue class `a (mod q)` (excluding `d=0` when `a ≡ 0`). Then:

* (cost) [proved] For fixed `(q,a)`, `G_{q,a}` is computable in `O(L)` word
  operations per read. Precompute `S_{q,a}(j)` for all `j in Z_L` by one strided
  pass: partition `Z_L` by the residue of `j+a mod q`; within each residue class
  the indices `j+a+r*q` form an arithmetic progression of length `L/q+O(1)`, so
  a cyclic sliding window computes `S_{q,a}(j)` over that class in `O(L/q)` work,
  and the `q` classes give `O(L)` total. (When `a ≡ 0 (mod q)`, subtract the
  `d=0` term, i.e. exclude `r` with `j+a+r*q ≡ j (mod L)`, in the same pass.)
  Then evaluate `G_{q,a}=sum_j chi_j*S_{q,a}(j)` in one `O(L)` pass. Total
  `O(L)` per `(q,a)`, hence `O(qL)` per modulus.
* (mean) [proved] For `d != 0`, Lemma U (`SNC` 2.2) gives
  `E[X_d | R] = c_P(d)`, where `c_P(d)=#{x in P : x+d in P}` and `P=P_a(S)`.
  Therefore

```
E[G_{q,a} | R] = sum_{d in D_{q,a}} c_P(d),    E_null[G_{q,a}] = 0.
```

  A UD defect set gives `c_P(d0)=c_P(-d0)=1` for the unique-difference lag `d0`,
  but it does **not** force `c_P(d)=0` for other lags; other lags may also have
  `c_P(d)=1` (or larger). Consequently residue-class means can collide across
  `a` (finite example: `P={0,1,3}`, `L=11`, `q=3` gives class sums `2,2,2`).
  The obstruction below therefore uses only that a class containing a constant
  positive excess has total excess `Delta_{q,a} := E[G_{q,a}|R]-E[G_{q,a}|null] >= 1`
  in the favourable case, not a unique-mean fingerprint.
* (variance) [proved] Under the null word `a^L`, the `chi_j` are independent mean
  `0`, variance `s0=171/3136`. For `d,d' != 0`,
  `E[X_d X_{d'}] = L*s0^2*([d'==d] + [d'==-d mod L])`, with the two indicators
  coinciding only when `d == L/2 (mod L)`. Let `D=D_{q,a}`, `M=|D|`,
  `delta = 1` if `L` is even and `L/2 in D`, else `0`, and
  `p(D)=|{{d,-d} subset D : d != -d mod L}|` (unordered opposite pairs). Then

```
Var_null(G_{q,a}) = L*s0^2*(M + delta + 2*p(D)).
```

  Since `0 <= delta + 2*p(D) <= M`, this gives
  `M*L*s0^2 <= Var_null(G_{q,a}) <= 2*M*L*s0^2`.  With `M = L/q + O(1)`,
  `Var_null(G_{q,a}) = Theta(L^2*s0^2/q)`.

*Proof.* Cost: the displayed sliding-window precomputation computes the strided
sum `S_{q,a}(j)=sum_{r} chi_{j+a+r*q}` over one mod-`q` index class in `O(L/q)`
operations and there are `q` such classes, so `S_{q,a}(j)` is known for all `j`
in `O(L)` work; the final dot product is another `O(L)`. Mean: linearity of
expectation and Lemma U give `E[G_{q,a}|R]=sum_{d in D} c_P(d)`, and on the null
word every `chi_j` has mean `0` so `E_null[G_{q,a}]=0`. Variance: expand
`G_{q,a}=sum_{d in D} sum_j chi_j chi_{j+d}` and use independence/mean-zero of
`chi_j`; the only nonzero terms are pairings `{j,j+d}={k,k+d'}` as multisets,
which occur exactly when `k=j,d'=d` or `k=j+d,d'=-d`. This yields
`E[X_d X_{d'}]=L*s0^2*([d'==d]+[d'==-d])` (with the self-paired case `d==L/2`
counted once via `delta`), and summing over `d,d' in D` gives the formula. ∎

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

**Proposition VAR.** [proved arithmetic; detection threshold standard] To
identify, for a modulus `q`, which residue class contains the favourable
`d0`-excess, the grouped sums `G_{q,a}` must be separated at a read budget
where their null fluctuation is controlled. Fix a class `a` whose mean excess
is `Delta_{q,a} := E[G_{q,a}|R]-E[G_{q,a}|null] > 0` (in the favourable UD case
`Delta_{q,a} >= c_P(d0)=1`, but see Lemma GROUP: other lags may add further
excess, and classes may collide). By Lemma GROUP,
`Var_null(G_{q,a}) = L*s0^2*(M + delta + 2p(D_{q,a}))`, with
`M=|D_{q,a}| = L/q + O(1)`, hence

```
L*M*s0^2 <= Var_null(G_{q,a}) <= 2*L*M*s0^2,
M = L/q + O(1).
```

Over `r` independent reads, the averaged statistic has null variance
`Var_null(G_{q,a})/r` and excess `Delta_{q,a}`, so the squared
signal-to-noise ratio is

```
SNR_group(r,q,a) = r * Delta_{q,a}^2 / Var_null(G_{q,a}).
```

For an `O(1)` excess `0 < Delta_{q,a} <= C_0` (in particular `Delta_{q,a}=1` for
a class containing `d0` and no other positive-correlation lag), this gives

```
r / (2*L*M*s0^2) <= SNR_group(r,q,a) <= r * C_0^2 / (L*M*s0^2).
```

A standard max-of-`q` Gaussian comparison threshold (heuristic/lemma-needed for a
formal union bound; not derived here) requires `SNR_group(r,q,a) >= c * ln q`
for a constant `c>0`. Combined with the `X5(3)` read budget
`r <= n <= C_1 * L*(u+ln L)` (and the matching lower scale
`r >= c_1 * L*(u+ln L)` when `n` is taken at the minimax scale), this yields

```
q / ln q  >=  c_2 * L / (u+ln L)
```

for a constant `c_2>0` depending on `s0, C_1, C_0, c`. Therefore any modulus
that makes a single class detectable at this SNR scale must satisfy

```
q  =  Omega(L * ln ln L / (u+ln L))    (in particular q >> 1 as L -> ∞).
```

But a modulus `q` costs `O(qL)` work per read (Lemma GROUP, one `O(L)` pass per
class), so such a modulus costs `Omega(L^2 * ln ln L / (u+ln L))` per read,
far above the `O(L)` budget. Conversely, an `O(L)`-work budget per read allows
only `q = O(1)` classes/modulus, for which `M = Theta(L)` and

```
SNR_group(n, O(1), a) = O(L*(u+ln L) / (L^2*s0^2)) = O((u+ln L)/L) = o(1),
```

so no residue class is detectable at the minimax read scale by this
variance/SNR test.

*Proof.* The variance identity and bounds are Lemma GROUP (exact ALV pairing
formula). The SNR display is the ratio of squared mean excess to averaged null
variance. Substituting `M = L/q + O(1)` and `r = Theta(L(u+ln L))` gives the
`q/ln q` inequality; solving `q/ln q >= A` gives `q = Omega(A ln A)`. The work
comparison uses Lemma GROUP's `O(qL)` per-modulus cost. The max-of-`q` Gaussian
threshold is standard and is not re-proved here. ∎

**Corollary VAR.** [proved, conditional on the standard max-Gaussian threshold]
The grouped-lag route is `O(nL)` only when the number of residue classes per
modulus is `O(1)`, i.e. `q = O(1)`. In that regime the modulus is constant, the
CRT product of `O(1)` constant moduli is `O(1)`, and `d0` is determined only
modulo `O(1)` -- not enough to recover `d0` in `{1,...,L-1}` for large `L`.
Detecting an `O(1)` excess in a class large enough to localise `d0` requires
`q = Omega(L * ln ln L / (u+ln L))`, costing `Omega(L^2 * ln ln L / (u+ln L))`
per read. Hence the grouped-lag/CRT procedure does not remove the obstruction;
it converts the per-lag coverage obstruction into a variance-inflation
obstruction with the same large-`L` work gap. Mean collisions among residue
classes (Lemma GROUP) only make identification harder and do not repair this
route.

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
`python3 -I scripts/verify_506_periodicrunh_audit.py` independently rechecks the
ALV/old-bound/mean-collision/CRT/SNR arithmetic claims; `--mutate` flips one
checked claim and exits nonzero.

Checked claims:
* **GROUP/ALV** exact null-variance formula on small `(L,q,a)` cases:
  `Var_null(G_{q,a}) = L*s0^2*(M + delta + 2p(D))`, with `M,delta,p` computed
  directly from `D_{q,a}`.
* **R-PH-1 counterexample** the old precise lower bound
  `L^2*s0^2/q <= Var_null(G_{q,a})` is false for `(L,q,a)=(10,3,0)` (actual
  `30*s0^2` vs old lower bound `100*s0^2/3`), while the correct ALV bounds
  `M*L*s0^2 <= Var <= 2*M*L*s0^2` hold.
* **R-PH-2 counterexample** UD does not force unique class means:
  `P={0,1,3}`, `L=11` has `c_P` values `1` at lags `{1,2,3,8,9,10}` and grouped
  class sums `2,2,2` mod `q=3`.
* **GROUP/CRT** product of first primes reaches `L`: for `L in {400, 401, 262147}`,
  find smallest product of first primes `>= L`; check sum of those primes `< L`.
* **VAR** SNR obstruction arithmetic with correct variance scale
  `Var_null >= L*M*s0^2`, `M >= floor(L/q)`: for `L in {400,401,262147}`,
  `u=3`, `n = 10^-8*L*(u+ln L)` (X5(3) lower scale, conservative for obstruction),
  the smallest `q` with `q/ln q >= 2*s0^2*L/(u+ln L)` is large; for small
  `q in {2,3,5}` and large `L`, `SNR_group = n*q/(L^2*s0^2) < 2*ln q`.
* **Threshold/cost sanity** `2*ln(q)` for `q in {2,3,5,10}`; grouped cost
  `q*L < L^2` for small `q`.
* **Constants** `s0 = 171/3136`.

## Ledger

**Question.** For spread near-periodic words at `h = L`, is there an `O(L)`-per-read,
placement-free proposer that is `O(nL)` for every `L`? (HANDOVER priority 2 retry.)
Prior attempts: deterministic coverage (Proposition CO), density (Lemma NF),
Prony/Fourier (periodicrunh3), and now a CRT/grouped-lag partial step.

**Result.** A CRT/grouped-lag partial step (Proposition CRT): if the containing
residue class for each of several small coprime moduli is known, `d0` is recovered
in `O(L (log L)^2)` total work with no per-lag scan. An obstruction
(Proposition VAR): detecting an `O(1)` grouped mean excess at the `X5(3)` read
scale requires `q / ln q = Omega(L/(u+ln L))` (hence
`q = Omega(L ln ln L/(u+ln L))`), costing `Omega(L^2 ln ln L/(u+ln L))` work per
read, because grouping `M=L/q+O(1)` lags gives exact null variance
`Var_null(G_{q,a}) = L*s0^2*(M+delta+2p(D_{q,a})) = Theta(L^2*s0^2/q)`. With an
`O(L)`-work read only `q = O(1)` is affordable, whose SNR is
`O((u+ln L)/L)=o(1)`. UD mean collisions can make class identification harder
but do not repair the route. No impossibility theorem; no milestone 2
completion claim.

**Epistemic class.** [proved]: Lemma GROUP mean/variance identity (ALV pairing
formula) and the explicit strided-sliding-window cost algorithm; Proposition CRT
(work arithmetic, CRT, conditional on class identification); Proposition VAR
(variance/SNR arithmetic, conditional on a standard max-Gaussian threshold).
[numerical]: finite checks in the verifier. [judgement]: max-of-`q` Gaussian
detection threshold as used; the claim that an `O(L)` all-lag primitive would
suffice (it would, by `SNC` Theorems SNC/COP and Proposition LOGTRADE, but the
primitive itself is not shown to exist). Not audited, not Lean-checked. No
milestone 2 completion claim.

**Assumptions.** `h = L >= 400`, primitive circular DNA, singleton own-length
spectrum fibre, branching permitted, `n` iid uniform-start oriented reads of common
length `L`, `epsilon = 1/20`, estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case
word-RAM `O(nL)`. Chi-quadratic class with `s0 = 171/3136`. `X5(3)`
read-budget bounds. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Evidence.** This note; `scripts/verify_506_periodicrunh.py` and
`scripts/verify_506_periodicrunh_audit.py` (exact ALV variance formula,
old-bound/mean-collision counterexamples, CRT/SNR arithmetic, constants;
`--mutate` fails on both); independent audit (review note at `be497972` on
`research/506-s51-periodicrunhaudit-20261226`; repair-audit note at `e83df342`
on `research/506-s51-periodicrunhrepairaudit-20261226`) and repairs R-PH-1..R-PH-5
applied; [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md);
[spread-nearl-506.md](spread-nearl-506.md);
[spread-obstruction-506.md](spread-obstruction-506.md);
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Failed approaches.**
* Direct per-lag computation: each lag `O(L)`; all `L` lags `O(L^2)` per read.
* Deterministic coverage (Proposition CO): `K = O(1)` lags per read leaves each lag
  with `O(u+ln L)` reads; SNR `O((u+ln L)/L) << 2 ln L`.
* Grouped-lag/CRT (this note): exact ALV variance
  `L*s0^2*(M+delta+2p(D)) = Theta(L^2*s0^2/q)` requires
  `q = Omega(L ln ln L/(u+ln L))` for an `O(1)`-excess SNR test, costing
  `Omega(L^2 ln ln L/(u+ln L))` per read; `q=O(1)` gives SNR `O((u+ln L)/L)`.
* Prony (periodicrunh3): needs `Omega(f^2)` Fourier samples per read.

**Recommended next packet.** (a) Independent audit of this repaired note
(R-PH-1..R-PH-5 applied; check ALV formula, mean-collision handling, cost
algorithm, and SNR/threshold statement). (b) If the audit passes, the next
computational front is variance reduction for grouped sums or an `O(L)` all-lag
primitive. (c) In parallel, the `p | L` near-periodic extension (`SNC` §8.3) and
the long-run few-run proposer (`SNC` §8.4) remain separate fronts.

**Branch and commit.** `research/506-s51-periodicrunhrepairmeta-20261226` (this metadata repair);
original note `34123e23` on `research/506-s51-periodicrunh4-20261225`, R-PH-1..R-PH-5 repair
`92b019a7` on `research/506-s51-periodicrunhrepair-20261226`.