# B=L log-close E2 one-mutation contest residual: alignment-free composition-difference certificate (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (one proved certificate subclass covering the full one-mutation E2 subclass, with explicit witness); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31, branch `research/506-s51-blogclose-contest-residual-followup-20261231`, based on `origin/optimal-noisy`. It follows up the B=L log-close rivals contest residual (HANDOVER priority 6 / [bl-contest-residual-506.md](bl-contest-residual-506.md), [bl-balanced-logclose-contest-residual-506.md](bl-balanced-logclose-contest-residual-506.md), [bl-e2-onemutation-contest-certificate-506.md](bl-e2-onemutation-contest-certificate-506.md)). No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`).

## 1. Setting (imported)

As in [bl-balanced-logclose-contest-residual-506.md](bl-balanced-logclose-contest-residual-506.md) and [bl-e2-onemutation-contest-certificate-506.md](bl-e2-onemutation-contest-certificate-506.md): `L>=2`, `S,g in P_L` are primitive circular length-`L` words, not rotations. `mm` is Hamming distance, `rot_rho` cyclic rotation, `e_rho := mm(rot_rho g, S)`, `e_(1) <= ... <= e_(L)` the sorted alignment profile, `d(g,S)=e_(1)`, `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`. The residual obstruction class is `E_2(L) := {(g,S): e_(1)<d_log(L), e_(2)<d2_log(L)}` [imported]. The one-mutation subclass is
`E_2^1(L) := { (g,S) in E_2(L) : e_(1) = d(g,S) = 1 }` [imported: bl-e2-onemutation-contest-certificate-506.md].

The channel is the exact `epsilon=1/20` symmetric substitution channel on oriented cyclic `L`-windows with uniform start [imported: scope lock]. The estimator receives neither `G` nor `B`.

## 2. Alignment-free composition-difference contest on E_2^1(L)

Fix `(g,S) in E_2^1(L)` and choose a best alignment `rho0` with `e_{rho0}=1` (exists by definition). Let `p` be the unique index with `x := S_p != y := (rot_{rho0} g)_p`, and `S_q = (rot_{rho0} g)_q` for `q!=p`. Write `n_x(S) := |{q : S_q==x}|` and `n_y(S) := |{q : S_q==y}|` (counts in the word `S`; `n_x(S) >= 1`, `n_y(S) >= 0`).

For a read `Y in {A,C,G,T}^L`, define the **composition-difference statistic**
`D(Y) := #{j : Y_j == x} - #{j : Y_j == y} in {-L,...,L}`.
This is alignment-free (no rotation search) and uses only the two candidate letters `x,y` and the observed read.

Let `m0(S,g) := (14/15) * (n_x(S) - n_y(S) - 1)`. Define the per-read vote
`V(Y) := S` if `D(Y) > m0(S,g)`, `V(Y) := g` if `D(Y) < m0(S,g)`, and `V(Y) := S` on tie (arbitrary; ties are counted as errors in the bound below).

**Proposition (alignment-free composition-difference certificate, E_2^1(L)).** [proved here; finite witnesses] Let `(g,S) in E_2^1(L)` be as above.

(a) (*Rotation-invariant mean gap.*) Under truth `S`, `E[D(Y) | S] = (14/15) * (n_x(S) - n_y(S))`. Under truth `g`, `E[D(Y) | g] = (14/15) * (n_x(S) - n_y(S) - 2)`. In particular the gap is `E[D(Y)|S] - E[D(Y)|g] = 28/15`, independent of `L`, of the rotation, and of the word composition beyond the two mutation letters.

(b) (*Per-read Hoeffding certificate.*) `P_S(V(Y) != S) <= exp(-98/(225*L))` and `P_g(V(Y) != g) <= exp(-98/(225*L))`.

(c) (*Multi-read certified contest.*) For `m` independent reads, the majority/threshold decision `V_m := S` iff `(1/m) sum_{i=1}^m D(Y^i) > m0(S,g)` (tie -> `S`) satisfies
`P_S(V_m != S) <= exp(-98*m/(225*L))` and `P_g(V_m != g) <= exp(-98*m/(225*L))`.
Consequently `P(error) <= delta/(4k)` whenever
`m >= m_comp(L,delta,k) := ceil(225*L*ln(4*k/delta) / 98)`.
The contest is alignment-free: `O(L)` per read, `O(m*L + L^2)` total including the one-time best-alignment/mutation-position identification (the `L^2` term is only to locate a best alignment; the statistic itself needs no rotation search).

(d) (*Explicit witnesses, including W2 obstruction repair.*) W2 (`S="CCTCCCCC"`, `g="CCACCCCC"`, `L=8`, `x=T`, `y=A`) has `m0=0`, per-read gap `28/15`, and is certified by (c) at `m >= ceil(18.37*ln(4*k/delta))` reads, even though the V2-beta certificate and the D1 S-side alignment-ID certificate fail on W2 [imported obstruction: bl-e2-onemutation-contest-certificate-506.md, Prop. 2(d), 3(c)]. W1 (`S="GGATGCATGCAT"`, `g="GAATGCATGCAT"`, `L=12`, `x=G`, `y=A`) is likewise certified at `m >= ceil(27.55*ln(4*k/delta))` reads.

*Proof.* (a) Work in the best alignment `rho0=0` (rotation-invariance is explicit below). For a read `Y` from truth `S` at rotation `phi`, let `q=(p-phi) mod L` be the read index corresponding to mutation position `p`. Then `Z_j := 1[Y_j==x]-1[Y_j==y] in {-1,0,1}` and `D(Y)=sum_j Z_j`. By the `epsilon=1/20` symmetric substitution law, `E[Z_q | S,phi] = 19/20 - 1/60 = 14/15`. For `j!=q`, writing `a=S_{phi+j mod L}=g_{phi+j mod L}` gives `E[Z_j | S,phi] = 14/15` if `a==x`, `-14/15` if `a==y`, and `0` otherwise. The number of `j!=q` with `a==x` is `n_x(S)-1`, and with `a==y` is `n_y(S)`; therefore `E[D(Y)|S,phi] = (14/15)(1 + (n_x(S)-1) - n_y(S)) = (14/15)(n_x(S)-n_y(S))`, independent of `phi`. Under truth `g`, the same calculation gives `E[Z_q|g,phi] = 1/60-19/20 = -14/15` and the same off-diagonal counts `n_x(S)-1, n_y(S)` (since `g` agrees with `S` away from `p`), hence `E[D(Y)|g,phi] = (14/15)(-1 + (n_x(S)-1) - n_y(S)) = (14/15)(n_x(S)-n_y(S)-2)`.

(b) Conditioned on source and rotation, the `Z_j` are independent with range in `[-1,1]` (length 2). The error event under `S` is `D(Y)-E[D|S] <= m0-E[D|S] = -14/15`. Hoeffding's inequality gives
`P_S(D(Y) <= m0 | phi) <= exp(-2*(14/15)^2 / (L*4)) = exp(-98/(225*L))`.
The `g`-side is identical with margin `+14/15`. Averaging over `phi` preserves the bound.

(c) For `m` independent reads (independent rotations/noise), `D_m := sum_{i=1}^m D(Y^i)` is a sum of `m*L` independent variables in `[-1,1]` with mean gap `m*28/15` and midpoint `m*m0`. Hoeffding gives
`P_S(D_m <= m*m0) <= exp(-2*(m*14/15)^2/(4*m*L)) = exp(-98*m/(225*L)) <= delta/(4k)`
for `m >= 225*L*ln(4*k/delta)/98`; the `g`-side is symmetric. The cost is `O(L)` per read to count the two letters and `O(L^2)` once to locate a best alignment / mutation position from the candidates.

(d) Direct substitution: W2 has `L=8, n_x(S)=1, n_y(S)=0`, so `m0=0`, `E[D|S]=14/15`, `E[D|g]=-14/15`, threshold `ceil(225*8*ln(4k/delta)/98)=ceil(18.367...*ln(4k/delta))`. W1 has `L=12, n_x(S)=4, n_y(S)=3` (`S="GGATGCATGCAT"` has four G's and three A's), so `m0=14/15*0=0` and threshold `ceil(225*12*ln(4k/delta)/98)=ceil(27.551...*ln(4k/delta))`. The W2 obstruction status is imported from [bl-e2-onemutation-contest-certificate-506.md](bl-e2-onemutation-contest-certificate-506.md). QED.

## 3. What this gives (and does not give)

- Gives a **proved certified contest for the whole one-mutation subclass** `E_2^1(L)` of the B=L log-close residual: the alignment-free composition-difference vote certifies every pair in `E_2^1(L)` with explicit sample/time bounds (Proposition 2).
- This covers the W2 obstruction witness, where the V2-beta and D1 alignment-ID certificates fail [imported].
- The sample bound is `O(L log(k/delta))` reads. This is explicit and alignment-free, but it is **not** claimed to be within the `C*N*(B,L,delta)` budget and is not a universal M2 sample-complexity claim.
- Does **not** cover `E_2(L)` pairs with `e_(1) >= 2` (the remaining one-mutation-excluded log-close residual).
- Does **not** close `U_BL`, does **not** prove any general lower bound, and does **not** claim milestone 2 completion.

## 4. Evidence / verifier

Verifier: [verify_506_blogclose_contest_residual_followup.py](verify_506_blogclose_contest_residual_followup.py).

Checks: [A] constants/formulas (`14/15`, `28/15`, `98/225`, threshold formula); [B] algebraic mean-gap identity on exhaustive/sampled one-mutation pairs (exact expectation, no Monte Carlo); [C] W1/W2 witness values and certification thresholds; [D] Hoeffding exponent arithmetic and the per-read/multi-read bound form; [E] empirical alignment-free contest sanity on W1/W2 (Monte Carlo, sanity only). Mutation mode flips the gap/threshold/witness identities and must fail.

Run: `python3 -I docs/research/verify_506_blogclose_contest_residual_followup.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_blogclose_contest_residual_followup.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [bl-balanced-logclose-contest-residual-506.md](bl-balanced-logclose-contest-residual-506.md)
- [bl-e2-onemutation-contest-certificate-506.md](bl-e2-onemutation-contest-certificate-506.md)
- [tournament-bl-sep-506.md](tournament-bl-sep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one precise, checkable statement about the B=L log-close rivals contest residual beyond C/R(k): either a certified cheap contest for a concrete subclass, or an exact obstruction/witness showing why the existing cheap contest does not cover it.

**Result:** For the full one-mutation subclass `E_2^1(L) := {E_2(L) : e_(1)=1}`, the alignment-free composition-difference statistic `D(Y)=#(x in Y)-#(y in Y)` (where `x,y` are the two mutation letters at a best alignment) has rotation-invariant mean gap `28/15` between truth `S` and truth `g` (proved). Hoeffding gives a certified two-sided contest with error <= `delta/(4k)` at `m >= ceil(225*L*ln(4k/delta)/98)` reads, `O(L)` per read, no alignment search. This certifies W2 (where V2-beta/D1 certificates fail) as well as W1 and every other pair in `E_2^1(L)`. The remaining log-close residual is `E_2(L) \\ E_2^1(L)` (`e_(1) >= 2`).

**Epistemic class:** proved (elementary expectation + Hoeffding concentration) plus finite witness computation/Monte Carlo sanity; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `L>=2`; B=L; primitive non-rotation pairs; best-alignment one-mutation witness exists by definition of `E_2^1(L)`.

**Evidence:** [verify_506_blogclose_contest_residual_followup.py](verify_506_blogclose_contest_residual_followup.py) (`OK`); `--mutate` fails.

**Failed approaches:** alignment-free per-read decision is too weak for large `L` (per-read Hoeffding error exp(-98/(225L)) is not <1/2 for `L>=1`); the multi-read average is the certified form.

**Recommended next packet:** handle the remaining `E_2(L) \\ E_2^1(L)` case (`e_(1) >= 2`, two-close-alignment but not one-mutation) by either (i) a multi-mismatch composition/likelihood statistic with an explicit gap bound, or (ii) an obstruction witness showing the composition-difference gap can vanish when the best-alignment mismatch set has size >=2.

**Branch:** `research/506-s51-blogclose-contest-residual-followup-20261231`
**Commit:** (this commit)
