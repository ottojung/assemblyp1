# h=L spread near-periodic: residue/defect all-lag mismatch-count routine (O(L log L)) (#506 M2)

Status: research note; not audited; not Lean-checked. 2026-12-31, written
against `origin/optimal-noisy` (packet branch
`research-506-m2-spread-nearperiodic-hL2`). It is a small follow-up to
[spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md),
[spread-nearperiodic-alllag-followup-506.md](spread-nearperiodic-alllag-followup-506.md),
[spread-nearperiodic-fft-alllag-506.md](spread-nearperiodic-fft-alllag-506.md),
and [spread-alllag-hL-506.md](spread-alllag-hL-506.md). No merged note is
edited, no leaf label is changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (exact arithmetic on stated instances), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL2.py](verify_506_spread_nearperiodic_hL2.py)
(stdlib only; `python3 -I`; exact integer comparisons; FFT used as the
O(L log L) computation route and checked against exact direct mismatch counts).

## Question (packet)

Certify an explicit `O(L log L)` per-read all-lag mismatch-count routine for a
near-periodic pair with `D <= tau_*(L)` defects (residue+defect decomposition /
bit-sliced counters as in pilot-directives 24a), giving exact complexity and a
stdlib verifier on small explicit examples, OR give a fail-closed obstruction
showing why that route cannot be made `O(L)` per read within this packet's
scope. No closure claim.

`tau_*(L)` is the packet's defect-bound parameter (named by the packet;
HANDOVER.md was not present in this checkout). The routine and complexity below
are stated with explicit dependence on `D = |P|` and `L`; the `D <= tau_*(L)`
hypothesis is only a bound on the sparse defect term.

## Setup

Fix alphabet `Sigma`, `|Sigma| = q` (DNA `q = 4`). Let `S,Y in Sigma^L` be
circular strings indexed by `Z_L`.

`S` is near-constant (near-periodic, period 1) with background letter `a`:
`P := {j in Z_L : S_j != a}`, `D := |P|`, and for `j in P` write
`b_j := S_j in Sigma \ {a}`. The pair `(S,Y)` is a near-periodic pair with `D`
defects (relative to the background of `S`); the packet assumes
`D <= tau_*(L)`.

All-lag circular mismatch and match counts are

```
M(d) := sum_{j in Z_L} [S_j != Y_{j+d}],      d in Z_L,
m(d) := sum_{j in Z_L} [S_j == Y_{j+d}] = L - M(d).
```

Here `Y` is the per-read string (a read); `S` is the candidate/template string.
Computing `M(d)` for all `d` is the all-lag mismatch-count problem.

## 1. Residue/defect decomposition (proved)

**Lemma 1 (residue/defect mismatch identity).** [proved]

Let `n_a(Y) := |{k in Z_L : Y_k == a}|` and `W(Y) := L - n_a(Y)`. Then for
every lag `d in Z_L`,

```
m(d) = n_a(Y) + sum_{j in P} ( [Y_{j+d} == b_j] - [Y_{j+d} == a] ),
M(d) = W(Y)   + sum_{j in P} ( [Y_{j+d} != b_j] - [Y_{j+d} != a] ).
```

*Proof.* Split indices into background `j notin P` and defects `j in P`. For
`j notin P`, `S_j=a`, so the contribution to `m(d)` is `[Y_{j+d}==a]`. For
`j in P`, `S_j=b_j`, contribution `[Y_{j+d}==b_j]`. Therefore
`m(d) = sum_{j notin P}[Y_{j+d}==a] + sum_{j in P}[Y_{j+d}==b_j]
      = sum_{j in Z_L}[Y_{j+d}==a] - sum_{j in P}[Y_{j+d}==a] + sum_{j in P}[Y_{j+d}==b_j]`.
The first sum is `n_a(Y)` (shift-invariant). The mismatch identity is
`M(d)=L-m(d)` with the same split. QED. [proved algebra; verifier
`check_decomposition_identity_symbolic_cases`, `check_identity_small`.]

**Interpretation.** The background contributes the residue/global term `n_a(Y)`
(or `W(Y)`), independent of `d`. Each defect `j in P` contributes a local
correction depending only on the read symbol at the shifted position `j+d` and
the pair `(a,b_j)`. This is the residue+defect decomposition.

## 2. Direct sparse all-lag routine (exact, O(DL))

**Routine D (direct defect correction).** [proved correct]
1. Compute `n_a(Y)` (or `W(Y)`) by one pass over `Y`: `O(L)`.
2. For each lag `d = 0,...,L-1`, evaluate the defect sum over `j in P`: `O(D)`.
3. Return `M(d)` (or `m(d)`) for all `d`.

Correctness is Lemma 1. Complexity: `O(L + D*L) = O(DL)` per read, `O(1)` extra
words beyond the input/defect list/output (word-RAM O(log L)-bit model). For
`D <= tau_*(L)` this is `O(tau_*(L) * L)`. It is `O(L)` per read only when
`D = O(1)`. [proved counting; verifier `check_complexity_certificate` uses the
explicit model `L + D*L`.]

## 3. FFT all-lag routine (exact identity, O(q L log L) = O(L log L))

**Lemma 2 (alphabet-indicator circular-correlation identity).** [proved]

Let `I^S_c(j) := [S_j==c]`, `J^Y_c(k) := [Y_k==c]` for `c in Sigma`. Then

```
m(d) = sum_{c in Sigma} sum_{j in Z_L} I^S_c(j) * J^Y_c(j+d),   d in Z_L.
```

Moreover, with DFT `hat f(r) = sum_{j=0}^{L-1} f(j) * omega_L^{jr}`,
`omega_L = exp(-2*pi*i/L)`,

```
hat m(r) = sum_{c in Sigma} conj(hat I^S_c(r)) * hat J^Y_c(r),
m = IFFT(hat m).
```

*Proof.* For fixed `j,d`, `sum_c [S_j==c][Y_{j+d}==c] = [S_j==Y_{j+d}]` because
the alphabet indicators partition positions. Summing over `j` gives `m(d)`. The
DFT identity is the standard circular cross-correlation theorem:
`sum_j I(j)J(j+d)` has DFT `conj(hat I)*hat J`. QED. [proved algebra; verifier
`check_identity_small` and `check_random_agreement` compare FFT output to exact
direct counts on small explicit examples.]

**Routine F (FFT all-lag mismatch count).** [proved correct as identity; standard
FFT cost]
1. Build indicator arrays `I^S_c, J^Y_c` for `c in Sigma` (`2q*L` values).
2. DFT all `2q` indicator arrays: `2q` length-`L` FFTs.
3. Pointwise multiply/accumulate `hat m(r) = sum_c conj(hat I^S_c(r))*hat J^Y_c(r)`: `O(qL)`.
4. Inverse DFT: `1` length-`L` FFT.
5. Round to nearest integers (exact in exact arithmetic; floating FFT is
   certified by integer rounding on the tested instances) and return
   `M(d)=L-m(d)`.

Total: `(2q+1)` length-`L` FFTs + `O(qL)` pointwise work = `O(q L log L)`
arithmetic operations per read. For DNA `q=4`, this is `9` FFTs = `O(L log L)`.
[proved by the FFT identity and standard Cooley-Tukey/Bluestein FFT cost;
verifier `check_complexity_certificate` gives an explicit `C*q*L*ceil(log2 L+2)`
envelope for the padded-transform model.]

**Residue/defect decomposition of the S-side spectra (proved).** Since
`I^S_a = 1_{Z_L} - 1_P` and `I^S_c = 1_{P_c}` (`P_c := {j in P: b_j==c}`),
we have `hat I^S_a = L*e_0 - hat 1_P` and `hat I^S_c = hat 1_{P_c}` for
`c!=a`. Thus the candidate-side spectra are determined by the `D` defect
positions (a residue/background term plus sparse defect indicators). The
read-side spectra `hat J^Y_c` still require an `O(L)` pass/FFT per read.

## 4. Complexity / O(L) boundary (fail-closed)

**Certified (this packet).** [proved]
- Routine D: exact all-lag mismatch counts, `O(DL)` per read; `O(L)` only when
  `D=O(1)`.
- Routine F: exact all-lag mismatch counts by the DFT identity, `O(q L log L)`
  per read (`q` fixed, DNA `q=4`), i.e. `O(L log L)` per read.

**Not certified / obstruction for the O(L) goal.** [proved counting + open]
- Routine D is not `O(L)` unless `D` is `O(1)`: every lag evaluates `D` defect
  corrections, total `D*L`.
- Routine F is not `O(L)`: it performs length-`L` FFTs (or equivalent global
  convolution) and is `O(L log L)`.
- A bit-sliced/word-RAM packing of the defect correction gives `O(D*ceil(L/w))`
  machine words per lag in the direct form (word size `w`), hence still
  `O(DL*ceil(L/w)/?)` = `O(DL^2/w)` total in the naive all-lag bitset form, or
  `O(DL)` scalar-equivalent work; it does not remove the all-lag factor.
- Therefore this residue+defect decomposition certifies an explicit `O(L log L)`
  per-read all-lag mismatch-count routine (Routine F), and it gives a
  fail-closed boundary for `O(L)` within this packet's scope: no `O(L)` per-read
  all-lag mismatch-count routine is obtained here; obtaining `O(L)` would require
  a genuinely sub-`L log L` all-lag convolution/certification mechanism or a
  different statistic, which is open. [open]

This is a route boundary only, not a word-RAM lower bound and not a milestone-2
closure/obstruction proof.

## 5. Finite explicit examples (verifier)

The verifier checks:
- `L=11, P={0,3}, D=2` (two-defect unique-lag representative): direct ==
  residue/defect == FFT match/mismatch profiles; `D=2`.
- `L=8, D=1` and `L=7, D=4` and `D=0, L=9` constant case (`m(d)=n_a(Y)` for all
  `d`).
- random small cases `L in {5,7,8,11,13,16,17,31}`, several `D` values: direct
  == residue/defect == FFT.
- algebraic decomposition identity over random small cases.
- complexity envelope: `D*L` direct model and `(2q+1)*m*log2(m)` FFT padded
  model under an explicit `C*q*L*ceil(log2 L+2)` bound.

## Status / next step

- [proved] residue/defect mismatch identity (Lemma 1).
- [proved] direct sparse all-lag routine, exact, `O(DL)` per read.
- [proved identity] FFT all-lag mismatch-count routine (Lemma 2), `O(L log L)`
  per read for fixed alphabet.
- [proved counting] this route does not yield `O(L)` per read within this
  packet's scope (needs `D=O(1)` for direct, or sub-`L log L` convolution for
  FFT).
- [open] any `O(L)` per-read all-lag certifier/statistic for the M2 h=L
  near-periodic class; any finite-sample certificate under the #506 budget;
  milestone 2.

No closure claim.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL2.py` (prints
  `verify_506_spread_nearperiodic_hL2: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-alllag-followup-506.md](spread-nearperiodic-alllag-followup-506.md)
- [spread-nearperiodic-fft-alllag-506.md](spread-nearperiodic-fft-alllag-506.md)
- [spread-alllag-hL-506.md](spread-alllag-hL-506.md)
- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
