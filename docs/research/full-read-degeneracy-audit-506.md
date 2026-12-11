# Independent audit of the session-49 full-read (`h=L`) note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-flaudit-20261211`. The audited packet is
`docs/research/full-read-degeneracy-sharp-rate-506.md` with
`docs/research/verify_506_s49_fulllength.py` at commit `0099a40` of
`origin/research/506-s49-fulllength-20261211`. The audited branch was not
edited. This is an audit of a research note: it settles no milestone, makes
no Lean claim and changes no goal.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly 5% symmetric substitution).

Companion verifier: [`verify_506_s49_flaudit.py`](verify_506_s49_flaudit.py)
(standard library only; exact `Fraction`/Gaussian-rational arithmetic except
where a check is explicitly labelled numeric). Recorded output is in §9.

## 0. Summary

The audit re-derived every requested claim with the auditor's own code. It
did not import or trust the audited verifier; the audited verifier was run
only afterwards as a consistency check (it reproduces its recorded output).

| Claim | Verdict |
|---|---|
| 1. Defect A, inverse-channel constant | **PASS** |
| 2. Defect B, bispectrum bias | **PASS** |
| 3. Cyclotomic zero set and benchmark examples | **PASS** (one clarification) |
| 4. Theorem 4.1, exact pair counts | **PASS for `h=L`; FAIL as stated for `h>L`** |
| 5. Deterministic `h=L` versus `h>L` test | geometric identity **PASS**; claimed test **FAIL / not established**; no actual conflict with the selector note |
| 6. Binary `L=6` pair-statistics collision | **PASS** |

The two failures are overclaims in the `h>L` direction. The `h=L` content,
which is the packet's boundary, is sound: the two session-48 defects are
real, the degeneracy characterization is correct, and the pair-count
concentration argument works at `h=L`. The length test is not an
observable test, and the pair theorem's `h>L` clause is not implementable
by an estimator that does not know `h`.

## 1. Method

- Fetched `origin/research/506-s49-fulllength-20261211` and read the note
  and verifier at `0099a40`.
- Read the criticised session-48 report
  `/workspace/assemblyp1-session48-20261211/likelihood-positive-report.md`
  (external to the repository, cited by the audited note).
- Read `docs/research/selector-composition-506.md` at `6aa137d` on
  `origin/research/506-s49-selector-20261211` (other branch; not linked
  here because it is not on this branch).
- Re-derived the mathematics by hand and wrote fresh code for the finite
  checks. Labels below: **exact arithmetic**, **proof**, **finite
  computation**, **conjecture/open**.

## 2. Claim 1: Defect A (inverse-channel constant) -- PASS

The session-48 report writes (its line 118)
`z_i = (59 g(Y_i) - 10)/56` "since `sum_a g(a) = 10`". The inverse channel is
`M(a,a)=59/56`, `M(a,b)=-1/56` (`a!=b`), so

```
z_i = (59/56) g(Y_i) - (1/56) sum_{a != Y_i} g(a)
    = (59/56) g(Y_i) - (1/56) (10 - g(Y_i))
    = (60 g(Y_i) - 10)/56.
```

This is exact arithmetic, independently checked. Consequently, with
`g=(1,2,3,4)`:

```
E[z_correct  | clean c] = g(c)                    for every c,
E[z_reported | clean c] = (59/60) g(c) - 1/336    for every c.
```

The note's claim is correct: the report's statistic is mis-normalised, and
the offset `-1/336` affects only the `k=0` Fourier coefficient, so for
`k!=0` the reported transform is `59/60` times the correct one. The defect
is exactly as described. **Verdict: PASS.**

## 3. Claim 2: Defect B (bispectrum bias) -- PASS

The session-48 identity `E[u(k1)u(k2)conj(u(k1+k2))] = B(k1,k2)` is false.
Expanding the triple sum over read coordinates gives, with
`mu_i=g(S_i)`, `V_i=E[z_i^2]-mu_i^2`, `U_i=E[z_i^3]-3 mu_i E[z_i^2]+2 mu_i^3`,
`Vhat(k)=sum_i V_i w^(ki)`:

```
E[u(k1)u(k2)conj(u(k3))] - B(k1,k2)
  = sum_i U_i + Vhat(k3) conj(F(k3)) + Vhat(-k2) F(k2) + Vhat(-k1) F(k1),
k3 = k1+k2 mod L.
```

Re-derived independently: the all-distinct terms give `B`; the triple
coincidence gives `sum(U_i + 3 mu_i V_i)`; the three double coincidences give
`Vhat(k3)conj(F(k3)) - sum V_i mu_i`, `Vhat(-k2)F(k2) - sum V_i mu_i`,
`Vhat(-k1)F(k1) - sum V_i mu_i`, and the `-3 sum V_i mu_i` cancels the
`3 sum mu_i V_i`. The formula is correct.

Exact check in `Z[i]` (`L=4`, `S=(0,1,0,2)`, `g=(1,2,3,4)`, corrected
statistic): the closed-form bias equals `E-B` exactly for
`(k1,k2) in {(1,0),(1,2),(2,0),(3,1)}`. At `(1,0)`:

```
B(1,0) = 7,          E = 13.4872448979...,     E-B = 6.4872448979...,
reported statistic: E = 12.8040323686...
```

so the note's `13.49` versus `7` (and `12.80` for the reported statistic)
are correct roundings. A numeric check in `Q(zeta_5)` for `L=5` also matches
the formula to `1e-9`. **Verdict: PASS.**

## 4. Claim 3: cyclotomic zero set -- PASS

- Proposition 3.1 (`F(k)=0` iff `Phi_q | P` componentwise, `q=L/gcd(k,L)`)
  is the minimal-polynomial criterion for the primitive `q`-th root `w^k`;
  correct as a proof.
- Proposition 3.2 (containment in every scalar encoding's zero set) is
  correct because `g.c_r` is a linear combination of the components of
  `c_r`.
- Proposition 3.3 (prime `L`: only constant words) is correct: the quotient
  of `P` by the monic `Phi_L` has degree at most zero, so all letters are
  equal.
- Proposition 3.4 (`|F_a(k)| >= L^{-(phi(q)-1)}`) is correct: a nonzero
  algebraic integer has nonzero integer norm, and every conjugate is a value
  of the same form, bounded by `L` in modulus.
- Finite checks (auditor's own `Phi_q` via a Mobius product, exhaustive
  4-letter words `L=2..6`, all 4-letter words for prime `L=7`): the exact
  criterion matches the numeric zero set on every case; no nonconstant word
  has a zero for prime `L`; the two-defect words with even `L=6..14` and odd
  spacing are primitive and have all order-2 zeros; `(0,1,0,1)` at `L=4`,
  `k=1`, has `F(1)=0`.

Clarification (not a defect): the note's `L=4` example `(0,1,0,1)` is not
primitive. For a primitive truth a zero at `gcd(k,L)=1` is impossible by the
same argument as Proposition 3.3, so zeros only occur at `q<L`. The
benchmark statement is separately correct: the two-defect word is primitive
because its defect set `{0,d}` is invariant only under shifts `p` with
`p in {0,d}` and `2d = 0 mod L`, which fails for `d<L/2`. **Verdict: PASS.**

## 5. Claim 4: Theorem 4.1 -- PASS for `h=L`, FAIL as stated for `h>L`

### 5.1 Concentration and union bound (correct)

Per read, `X_delta(a,b) = sum_x M(a,Y_x) M(b,Y_{x+delta})` is a sum of at
most `L` terms `T_x`, each bounded by `alpha^2=(59/56)^2`; `T_x` and `T_{x'}`
are independent unless the coordinate sets overlap, i.e. unless
`|x-x'| in {0,delta}`, so at most three ordered partners per `x`. Hence
`Var X <= 5 L alpha^4` (the note writes `O(L alpha^4)`; a crude bound
from `|T_x| <= alpha^2` is `5L alpha^4`, and exact `L=3` values are below
`0.2`, consistent with it).
Bernstein with `eps=1/2`, `b=L alpha^2`, `v=5L alpha^4` and a union over
`16L` entries gives `n = O(L(t+log L))` reads for failure `2^-t`; the
absolute constant is unspecified in the note. The audited verifier's
variance proxy `4L` is not a derived bound; with the crude bound above,
its `n = 64 L (t+log2(2L)+1)` is not justified for small `L` at `t=3`
(the exponent becomes `1.26(t+log2(2L)+1)` against the needed
`t+log2(32L)`), while `n = 160 L (t+log2(2L))` is. The true variance is
much smaller than the crude bound, so this is a bookkeeping gap in the
verifier, not in the theorem. The union-bound accounting is correct.

### 5.2 Word-RAM cost (plausible, one detail missing)

`O(nL log L)` word operations with `O(log(nL))`-bit words is plausible: the
per-read correlations are exact integer convolutions in units of `56^-2`,
computable by NTT/CRT (or a rounding-safe FFT) in `O(L log L)` per read.
The note says "FFT" without fixing an exact arithmetic model; a floating
FFT is not exact, so the implementation should be specified (NTT modulo a
prime larger than `2L 59^2`, or equivalent). Output size `16L` rationals of
`O(log(nL))` bits is covered by `O(nL log L)` for `n>=1`. This is a proof
detail, not a mathematical error.

### 5.3 The `h>L` clause fails as stated (observability)

`Q_delta` is defined using `m_delta = L-delta+max(0,delta-(h-L))`, the
number of in-window pairs, which depends on `h`. The algorithm receives
neither `h` nor the window starts, so it cannot select the `m_delta` pairs
to sum over.

- Circular indexing (`x in Z_L`, `x+delta mod L`) is correct exactly at
  `h=L`, where all pairs are in-window. For `h>L` it over-counts wrapped
  pairs that are not adjacent in the genome. Exact counterexample:
  `S=(0,1,2)`, `h=3`, `L=2`, `delta=1`, `(a,b)=(1,0)` gives circular
  expectation `1/3` while `Q_delta=0`.
- Linear indexing (`x=0..L-1-delta`) is correct for `h>=2L-1` (then
  `m_delta=L-delta`), but is wrong at `h=L` (it misses the `delta` wrapped
  pairs) and in the middle band `L<h<2L-1`. Exact counterexample:
  `S=(0,1,2,0)`, `h=4`, `L=3`, `delta=2`, `(a,b)=(0,2)` gives linear
  expectation `1/4` while `Q_delta=1/2`.

Moreover for `h>L`, `Q_delta=(m_delta/h) R_delta` is not integer-valued in
general, so "the rounded values are exactly the clean pair counts" holds
only at `h=L` (where `Q_delta=R_delta`). This is consistent with the
accepted cross-length pair-collision family
([pair-length-collision-506.md](pair-length-collision-506.md)): normalized
pair signatures can agree for genomes of different lengths, so pair data
alone cannot determine `h`.

**Repair.** State Theorem 4.1 for `h=L` (the packet's boundary), or split it:
`h=L` with circular statistics, `h>=2L-1` with linear statistics, and the
middle band left open. The note's ledger claim that "the pair theorem is
uniform in `h>=L`" is not established. **Verdict: PASS for `h=L`; FAIL as
stated for the uniform `h>=L` claim.**

## 6. Claim 5: the `h=L` versus `h>L` test -- identity PASS, claimed test FAIL, no conflict with the selector note

### 6.1 The geometry is correct

For a window of length `L` on a circle of length `h>=L`, the number of
`x` in the window with `x+delta` also in the window is
`m_delta(h) = L-delta+max(0,delta-(h-L))`; in particular `m_1 = L` iff
`h=L` and `m_1 = L-1` for every `h>L`. Independently brute-forced for
`h<=24`. This is a true statement about the truth `(S,h)`.

### 6.2 It is not an observable test

The estimator sees only the reads. The per-read totals are

```
sum_{a,b} X_delta = L        (circular summation),
sum_{a,b} X_delta = L-delta  (linear summation),
```

because `sum_a M(a,y) = 1` for every `y`. These totals are the same for
every `h`: they carry no information about `h`. The `h`-dependent quantity
is `m_delta(h)`, the number of in-window pairs, which is a property of the
unobserved window geometry. Hence the claim that the branch "can test a
necessary condition for `h=L` deterministically (without noise or
estimation)" is not established: there is no read statistic described in
the note whose value is `m_delta(h)`.

A probabilistic test could in principle be built from estimated statistics
(for example by comparing circular and linear estimates, whose difference
probes correlations at lag `h-L+delta`), but the note does not do this and
the error needed is of order `1/h`, which is not obviously `O(L(t+b))`.
That is an open direction, not a result.

### 6.3 Relation to the selector note

The selector note's §3.4 says, with exact quantifiers: for the count-one
start-mass estimator `z` with `Var(z) <= 2/(hm)`, separating `1/L` from
`1/(L+1)` needs error below `1/(2L(L+1))`, hence `m >= 8L(L+1)^2 >= 8L^3`
by Chebyshev; it then says explicitly that this "is an accounting
obstruction to that estimator, not a lower bound", and that "whether some
other `O(L(t+b))`-sample test exists is open and is not decided here".

So the two notes **do not actually conflict**: they concern different
statistics (count-one mass versus pair counts), and the selector note does
not assert that no pair-based test exists. The selector note's statements
remain correct. The session-49 note's test claim, if it were correct, would
answer the selector note's open question positively; as shown in §6.2 it
does not. **Verdict: geometry PASS; claimed deterministic test FAIL.**

## 7. Claim 6: binary `L=6` pair-statistics collision -- PASS

The words `(0,0,1,1,0,1)` and `(0,0,1,0,1,1)` have identical labelled pair
counts at every lag, are both primitive, and lie in distinct rotation
classes: exact check. An independent exhaustive search over binary words
with the fixed label set `{0,1}` finds no collision for `L=2..5` and the
first collision at `L=6`, so the example is shortest; this also extends the
note's "through `L=12`" claim to `L=14`. **Verdict: PASS.**

## 8. Other claims spot-audited

- §2.1: the inverse identity, the phase lemma, the conditioning identity
  `||A phi||^2 = 3L||phi||^2 - 2|sum phi|^2` and the uniqueness argument
  under `gamma>0` are correct; the exact extremal constants are `L` and
  `3L`, as the note says.
- §2.4: the magnitude bias
  `E[W(k,0)] = F0 |F(k)|^2 + [sum U_i + 2 Re(Vhat(k) conj F(k)) + Vtot F(0)]`
  re-derived correctly.
- §2.5: the criticism of the report's `gamma = Omega(sqrt L)` claim is
  correct. `F(k)` is a sum of `L` iid lattice variables; a local limit
  argument gives `P(|F| <= c sqrt L) = Theta(c^2)`, not `2^{-Omega(L)}` for
  fixed `c`. This is a heuristic/standard-CLT statement, labelled as such;
  the exact exponential concentration is not established.
- Propositions 3.1--3.4: see §4.
- §4.3--4.5: the two-defect readout is correct (the `(a,a)` pairs at lags
  `{d,L-d}`); the `L=6` collision is correct; the parity-deinterleaving
  observation is a structural reduction, correctly labelled as such. The
  `Omega(L log L)` lower bound is imported from the archived Fano argument
  and was not re-derived here.
- §5: the degree trade-off is qualitative. One statement is loose: the
  variance `O(1/L)` per read per moment would give `n = O(log Q / L)`
  reads, so the note's `n = O(L log Q)` is a valid but non-sharp upper
  bound. This does not affect the conclusions of the section.

## 9. Finite checks

`python3 docs/research/verify_506_s49_flaudit.py` (auditor's own code;
standard library only). Recorded output 2026-12-11:

```
[ok] K M = I
[ok] sum_a M(a,y) = 1 (the per-read pair total identity)
[ok] E[z_correct | clean c] = g(c) for all c
[ok] E[z_reported | clean c] = (59/60) g(c) - 1/336 for all c
[ok] the report's normalisation differs from the inverse-channel expansion
[ok] L=4 exact: E[u1 u2 conj u3] - B(k1,k2) equals the closed-form contraction bias
[ok] L=4 (k1,k2)=(1,0): B = 7
[ok] L=4 (k1,k2)=(1,0): E - B = 6.4872... (the note's 13.49 versus 7)
[ok] L=4 (k1,k2)=(1,0): the reported statistic gives 12.8040...
[ok] L=5 numeric: the closed-form bias matches brute force
[ok] cyclotomic criterion matches numeric F(k)=0, all 4-letter words L=2..6: zeros=600
[ok] prime L in {2,3,5,7}: no nonconstant word has F(k)=0
[ok] two-defect words, even L=6..14 and odd spacing: primitive and order-2 zeros
[ok] composite L=4: F(1)=0 for (0,1,0,1)
[ok] L=6 binary: (0,0,1,1,0,1) and (0,0,1,0,1,1) have equal labelled pair counts
[ok] L=6 binary: the two words are primitive and in distinct rotation classes
[ok] binary exhaustive L=2..14: the first pair-statistics collision is at L=6
[ok] in-window pair mass m_delta(h) = L-delta+max(0,delta-(h-L)), h<=24
[ok] lag-1 mass: m_1 = L iff h=L, else L-1
[ok] h=L: the circular pair statistic is unbiased for Q_delta
[ok] h>L counterexample: S=(0,1,2), h=3, L=2, delta=1, (a,b)=(1,0): circular E=1/3 but Q=0: circ=1/3 lin=0 Q=0
[ok] h >= 2L-1: the linear pair statistic is unbiased for Q_delta
[ok] middle band counterexample: h=4, L=3, delta=2, (a,b)=(0,2): linear E != Q_delta: linear=1/4 Q=1/2
[ok] sum_(a,b) M(a,y) M(b,y') = 1 for all y,y' (hence the per-read totals)
[ok] Bernstein with v=5L alpha^4, b=L alpha^2: n = 160 L (t+log2(2L)) suffices
OK: all auditor checks passed
```

These are finite checks, not proofs. The exact `L=4` bispectrum check and
the algebraic identities are exact; the `L=5` bispectrum check and the
Fourier zero tests are numeric.

## 10. Ledger

- **Question.** Are the two session-48 defects real, is the spectral
  degeneracy characterized exactly, and do the sharp-rate pair statistics,
  the length test and the `L=6` collision hold as stated at `h=L`?
- **Result.** Defect A, Defect B, the cyclotomic zero set and the `L=6`
  collision are confirmed. Theorem 4.1 is confirmed at `h=L` (modulo
  specifying exact FFT arithmetic); its `h>L` clause is not implementable
  without `h`. The geometric `h=L` versus `h>L` identity is correct, but
  the claimed deterministic test is not observable; the selector note's
  open question remains open.
- **Epistemic class.** Audit note: exact arithmetic facts, finite
  computations, and two negative findings (observability) proved for the
  statistics described; a full impossibility of an `O(L(t+b))` length test
  is not proved. The `h>L` middle band remains open.
- **Assumptions.** Exactly 5% symmetric substitution; common read length
  `L`; estimator receives neither `h` nor `B`; primitive circular truth for
  benchmark statements.
- **Evidence.** `verify_506_s49_flaudit.py` output in §9; the exact `Z[i]`
  bispectrum computation; the independent exhaustive zero-set and
  pair-collision searches; the exact `h>L` counterexamples.
- **Failed approaches.** The audited note's `h>L` uniform pair theorem and
  its deterministic length test; both fail on observability, not on
  concentration.
- **Recommended next packet.** (i) Restate the pair theorem for `h=L` and
  prove the middle band separately or leave it open; (ii) decide whether a
  circular-versus-linear comparison can identify `h` at `O(L(t+b))` with a
  proof or an accounting lower bound; (iii) specify exact convolution
  arithmetic for the `O(nL log L)` word-RAM claim.
- **Branch and commit.** `research/506-s49-flaudit-20261211`; see the
  commit containing this note.
