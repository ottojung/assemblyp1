# Budget dispatch and the selector interface for the 5% branches (#506)

Status: **analytical note, independently audited**
(`coverage-selector-audit-506.md`, commit `9b879db`: the dispatch core
`U < L` implies `B = L` is sound and needs neither `C` nor the lower-bound
constant; Theorem 3.2(1) is overbroad for dense `C N*` branches and Theorem 4.2
needs its scale at exponent `t+s`, as repaired in the audit; Corollary 3.3 and
Theorem 4.3 pass), 2026-12-11. It proves a budget-dispatch
lemma that resolves the `B=L` versus `B>L` guard conflict of the coverage
map, a union-bound selector theorem under an explicit *certified-branch*
interface, and a black-box impossibility showing that hypothesis
correctness alone does not compose. It proves no new estimator, no lower
bound for hypothesis testing, and completes no milestone. It is not a Lean
result. The finite checks in §7 are exact computations, not proofs.

## 0. Scope and evidence labels

The benchmark is the controlling one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly
`epsilon=1/20`, primitive oriented circular DNA truths of unknown length
`h>=L>=2` with singleton own-length `L`-spectrum fibre, `n` iid oriented
uniform-start reads of common length `L`, and an estimator that receives
neither `h` nor a length ceiling `B`. The target is
`N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, with
worst-case word-RAM work `O(nL)` including guards and output.

Throughout `t = ceil(log2(1/delta)) >= 3`, `b = ceil(log2 L)`,
`V = 3307/3136`, `D = 4^L`, and `K = ceil(L sqrt(V^L))` as in the dense
notes. Evidence labels follow the coverage map: **proved here** means a
complete argument in this note; **imported** means a result of another
note cited at its stated scope; **conditional** means a theorem whose
hypothesis is an interface not currently supplied by any branch.

## 1. The two imported sample scales

**Definition 1.1** (minimax requirement). `N*(B,L,t)` is the requirement
of the benchmark recalled in §0 at confidence `delta=2^-t`, minimised over
all estimators and maximised over all truths of length at most `B`.

`N*` is nondecreasing in `B`, because the class of truths of length at most
`B` grows with `B`. Two lower bounds are imported:

    (L1)  N*(B,L,t) >= c_B B^4 t / L            for B > L,
    (L2)  N*(L,L,t) >= c_= L (t + b),

with absolute constants `c_B, c_= > 0` (the adjacent one-C bound of
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
§7, and the full-read two-defect bound reviewed through
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md),
as collected in the coverage map). The matching `B=L` upper bound is an
archived analytical candidate and is not used here; only (L2) is used.
No lower bound for hypothesis testing is imported or proved.

## 2. Branches and two interfaces

**Definition 2.1** (branch). A branch is a tuple `q = (H_q, N_q, out_q)`
where `H_q` is a set of benchmark truths, `N_q(B,L,t)` is a sample scale
nondecreasing in `B` and `O(t)` uniformly, and `out_q` is a randomised
algorithm that on `n` reads uses `O(nL)` worst-case bounded-word work and
outputs either `ABSTAIN` or a circular word.

**Definition 2.2** (`h`-correct). `q` is `h`-correct if for every truth
`S in H_q`, every `B >= |S|`, every `t >= 3` and every
`n >= N_q(B,L,t)`,

    Pr[out_q = S up to rotation] >= 1 - 2^-t.

This is the interface every 5% positive result on `main` states. It says
nothing about the behaviour of `out_q` on truths outside `H_q`.

**Definition 2.3** (certified). `q` is certified if `out_q` either
abstains or returns `(g, C)` where `C` is checkable in `O(nL)` and
*sound*: whenever `C` verifies, `g` equals the truth up to rotation
except on an event of probability at most `2^-t`; and `q` is complete on
`H_q` at `N_q`: for `S in H_q` and `n >= N_q` it returns a verified
certificate with probability at least `1-2^-t`.

Certification is the selector interface. It is strictly stronger than
`h`-correctness because it constrains all inputs, not only those in
`H_q`.

## 3. The `B=L` versus `B>L` guard conflict

### 3.1 The two regimes are disjoint in truth space

**Lemma 3.1** (proved here). For every `L>=2`:

    K >= 6L/5 > L.

Hence a dense truth `h>=K` has `h>L` and `B>L`, and no truth is both
dense and in the near-full band `5h<6L` or at `h=L`.

*Proof.* `sqrt(V^L) = V^{L/2} >= V > 1` for `L>=2`, so `K >= L+1 > L`.
For `K >= 6L/5`: the inequality `5K >= 6L` is checked exactly for
`2<=L<=200` in §7; for larger `L`, `V^{L/2} >= V^100 > 6/5`, hence
`L sqrt(V^L) > 6L/5` and `K >= 6L/5`. The band and `h=L` claims
follow from `h>=K>=6L/5` against `h<6L/5` and `h=L<6L/5`. ∎

### 3.2 Dispatch on the sample count

Let `G >= 1` be a constant such that every `B>L` branch satisfies

    N_q(B,L,t) <= G B^4 t / L        for all B > L,        (N1)

and let `G_=` be a constant such that every `B=L` branch satisfies

    N_q(L,L,t) <= G_= L (t+b).                              (N2)

These are exactly the scales tabulated in the coverage map: bounded
defect and sparse lag are `O(h^4 t/L)<=O(B^4 t/L)`, the near-full and
marker `B>L` budgets are `O(L^3 t)<=O(B^4 t/L)` because `B>L` implies
`B^4/L>L^3`, the dense budgets are `C N*` and (L1) pays them, and the
`B=L` budgets are `O(L(t+b))`.

**Theorem 3.2** (budget dispatch; proved here). Define the ceiling

    U = max{ u : G u^4 t <= nL },   saturated at n+L+1,

with `U=0` if no positive `u` qualifies. Run the `B>L` branches only when
`U >= L`, and always run the `B=L` branches. Suppose

    n >= C N*(B,L,t),    C c_B >= G,    C c_= >= G_=.       (C)

Then:

1. if `B > L`, then `U >= B >= h`, and every `B>L` branch satisfies
   `N_q(U,L,t) <= n`;
2. if `U < L`, then `B = L` and therefore `h = L`;
3. every `B=L` branch satisfies `N_q(L,L,t) <= n`.

*Proof.* (1) From (C) and (L1), `n >= C c_B B^4 t/L >= G B^4 t/L`, hence
`G B^4 t <= nL` and `U >= B` by maximality. Then `N_q(U,L,t) <=
G U^4 t/L <= n` by (N1) and the definition of `U`.

(2) If `B>L` then `n >= G B^4 t/L > G L^4 t` because `B>L` gives
`B^4>L^4`, so `G L^4 t <= nL` and `U>=L`, a contradiction. Hence `B=L`,
and the benchmark with ceiling `L` has `h<=L` and `h>=L`, so `h=L`.

(3) From (C) and (L2), `n >= C c_= L(t+b) >= G_= L(t+b) >= N_q(L,L,t)`.
The same holds at `B>L` because `N*(B,L,t) >= N*(L,L,t)` by monotonicity.
∎

**Corollary 3.3** (no `h=L` versus `h>L` test is needed; proved here).
Under the promise (C), the single predicate `U < L` soundly certifies
`B=L` and `h=L`. When `U >= L` no decision between the two families is
needed: both the `B>L` branches (with ceiling `U`) and the `B=L` branches
are affordable by Theorem 3.2. Thus a length-blind, `B`-blind procedure
that branches only on `U < L` never omits an affordable branch in the
regime where its guarantee is claimed.

This is the explicit resolution of the conflict recorded in the coverage
map. The conflict was that the `B>L` guards `Theta(L^3 t)` exceed the
`B=L` benchmark `Theta(L(t+b))`, so the two families cannot both run at
the sharp `B=L` budget. They do not need to: by (L1), `B>L` forces
`n >= c_B B^4 t/L > c_B L^4 t`, which is already above the `B>L` guards.
At `B=L` the `B>L` family is simply not required.

### 3.4 What a certified `h=L` versus `h>L` test at the `B=L` scale would require

Corollary 3.3 makes the test unnecessary for dispatch. It is still worth
recording why no such test is presently available.

The only present length certificates estimate `h` from the count-one
start mass `p`, whose mean is `1/h` under their separation premises
([separated-length-certificate-506.md](separated-length-certificate-506.md)
§2--3, [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
§3). With `m` reads, the frequency estimator `z` has `Var(z)<=2/(hm)`.
Separating `1/L` from `1/(L+1)` needs an error below half their gap,
`1/(2L(L+1))`; since `h>=L`, Chebyshev requires
`m >= 8L(L+1)^2 >= 8L^3`. This is an accounting
obstruction to that estimator, not a lower bound: it is why the notes
cost `L^3 t` when `B` is unknown, and why at `B=L` they instead run the
full-length generator, using `h=L` from the ceiling. Whether some other
`O(L(t+b))`-sample test exists is open and is not decided here. Even a
perfect such test would only identify the regime; it would not identify
which hypothesis `H_q` holds inside a regime, so it would not repair the
selector conflict of §4.

## 4. Union bound and the selector theorem

**Lemma 4.1** (confidence sharing; proved here). If `k` branches run at
exponent `t+s` with `2^s >= k`, their union failure is at most `2^-t`.
The scale overhead is `(t+s)/t <= 7/3` for `t>=3` and `k<=16`.

*Proof.* `k 2^-(t+s) <= 2^-t`. The overhead follows from `s<=4` and
`t>=3`: `(t+s)/t <= 1+4/t <= 7/3`. ∎

**Theorem 4.2** (selector; proved here). Let `F` be a finite family of
certified branches. Run every `q in F` at exponent `t+s`, `2^s >= |F|`,
on the same reads (disjoint groups are not needed). If some branch
returns a verified certificate, output the genome of the first one in a
fixed order; otherwise output a fixed default. Then the error is at most
`2^-t` on `union_{q in F} H_q` whenever the true branch satisfies
`n >= N_q`, and the work is `O(|F| n L) = O(nL)`.

*Proof.* The union of the bad events of the branches has probability at
most `2^-t` by Lemma 4.1, since each branch's soundness bounds its own
event unconditionally. Outside that union every verified certificate is
correct, and completeness supplies one for the true branch. Work is a
constant number of `O(nL)` branches. ∎

**Theorem 4.3** (no selector from `h`-correct branches alone; proved
here). There are two `h`-correct branches `q_1,q_2` and two truths
`S_1 in H_1 \ H_2`, `S_2 in H_2 \ H_1` such that no deterministic
selector of their outputs is correct on both.

*Proof.* `h`-correctness constrains `q_1` only on `H_1` and `q_2` only on
`H_2`. Set `q_1` to output `S_1` on both truths and `q_2` to output
`S_2` on both truths. These are `h`-correct (on `H_1`, `q_1` outputs the
truth; on `H_2`, `q_2` does), and the pair of outputs is `(S_1,S_2)` for
both truths. A selector seeing `(S_1,S_2)` must return the same genome
on both, so it errs on one. ∎

Theorem 4.3 is why Definition 2.3 is the right interface: hypothesis
correctness, which is all the present notes state, does not compose.

## 5. Instantiation: what composes now

| Branch | Regime | Scale | Interface on `main` |
|---|---|---|---|
| bounded defect P3 | `B>L`, `h>=L` | `C_Q h^4 t/L` | `h`-correct |
| sparse lag P4 | `B>L` | `C_{P,Q} h^4 t/L` | `h`-correct |
| bounded rotation P5 | `B=L` | `(C_Q+1)L(t+b)` | `h`-correct |
| two-defect P2 | `B=L` | `64L(t+b)`, work `O(nL log L)` | `h`-correct, not `O(nL)` |
| separated full P7 | `B=L` | `32L(t+b)` | `h`-correct |
| separated length P9 | both | `C_1L(t+b)` / `C_2L^3 t` | `h`-correct |
| bounded-ambiguity length P10 | both | `O_Q(L(t+b))` / `O_Q(L^3 t)` | `h`-correct |
| filtered spectrum P12 | both | `O_Q(L(t+b))` / `O_Q(L^3 t)` | `h`-correct (unaudited) |
| marker P14 | `B>L`, `3h<4L` | `CL^3 t` | `h`-correct |
| dense P15--P17 | `B>L`, dense | `C_Q h^4 t/L` / `C N*` | `h`-correct; P16/P17 carry a prefix certificate |

**Theorem 5.1** (strongest present composition; proved from the table
and §3--4).

1. *Unconditional single-branch selector.* The dense rows are the only
   ones carrying a checkable certificate; under the dense hypothesis it
   is sound and complete, so they act as certified on the dense subclass
   and give `N_A <= C N*` there for `B>L`.
2. *Unconditional union of guarantees.* Every row is `h`-correct on its
   own subclass at its own scale, and the dispatch of Theorem 3.2 keeps
   all of them affordable in their regimes. But no multi-branch selector
   is certified: by Theorem 4.3 the `h`-correct rows cannot be combined
   without the interface of Definition 2.3, and none of the non-dense
   rows supplies it.
3. *Conditional three-regime composition.* If the near-full and `B=L`
   rows were certified, then Theorems 3.2 and 4.2 would give
   `N_A <= C N*` on dense `union` near-full `union` `{h=L}`: at `B=L`
   with `U<L` only the `B=L` rows run at `O(L(t+b))`; at `B>L`, and at
   `B=L` with `U>=L`, both families are affordable, so running them
   together costs nothing. The two families never have to share the
   `B=L` budget in the case where that budget is tight.

Part 3 is exactly the "dense plus near-full plus `B=L`" composition named
in the packet. It is conditional on certification; part 2 is what holds
unconditionally.

## 6. Interface conditions for the missing pieces

A branch joins the selector of Theorem 4.2 exactly when it satisfies
Definition 2.3 and `N_q <= c N*` on its regime. The missing pieces and
their exact requirements are:

| Missing piece | Hypothesis needed | Scale needed | Interface condition |
|---|---|---|---|
| `B=L` high-ambiguity core | all primitive singleton truths with `h=L` | `O(L(t+b))` | a certified `B=L` branch: a sound length-and-rotation certificate, not merely an estimator under a separation premise |
| middle band | `6L/5 <= h < K` outside the sparse classes | `O(B^4 t/L)` | any `h`-correct branch, plus certification |
| near-full / `B=L` selector | the `(A)`-class | `O(L^3 t)` / `O(L(t+b))` | replace the `(A)` premise by a sound test of `(A)`, or add a genome certificate at the certified length |
| dense versus the rest | `h>=K` | `O(N*)` | a two-sided `h`-certificate at `B>L`; `U<64K` already excludes dense |

The first row is the `B=L` boundary problem of the plan. The second is
the middle-band gap. The third is the selector gap inside the near-full
band. The fourth is the only place where the dense certificate exists
today.

## 7. Verifier

`python3 docs/research/verify_506_selector.py` checks, with exact integer
and rational arithmetic:

1. `K >= 6L/5` and `K > L` for `L=2..200`, and hence the disjointness of
   the dense, near-full and `B=L` regimes;
2. the scale orderings `L^3 t >= L(t+b)` and `B^4 t/L >= L^3 t` for
   `B>L`, over `L=2..200`, `t=3..64`;
3. the dispatch implications of Theorem 3.2 with normalised constants:
   if `n < L^3 t` then no `B>L` satisfies `n >= B^4 t/L`, and if
   `n >= B^4 t/L` for some `B>L` then `n >= L^3 t`;
4. the union arithmetic `k 2^-(t+ceil(log2 k)) <= 2^-t` for
   `k=1..16`, `t=3..64`, and the overhead bound `(t+s)/t <= 7/3`;
5. the Chebyshev accounting `m >= 8L(L+1)^2 >= 8L^3` for separating
   `1/L` from `1/(L+1)` at half the gap;
6. explicit examples of the conflict, e.g. `L=64`, `t=3`, where the
   `B=L` scale is `576` and `L^3 t = 786432`.

It does not check the analytical proofs, the imported lower bounds, or
the certification status of any branch.

## 8. Ledger

**Question.** Do the 5% branches compose into one length-blind selector,
and can the `B=L` versus `B>L` guard conflict be resolved by a cheap
`h=L` versus `h>L` test?

**Result.** The guard conflict is fully resolved without any `h`-test:
in the competitive regime the predicate `U<L` (equivalently
`n < G L^3 t`) soundly certifies `B=L` and `h=L`, and when `U>=L` both
families are affordable by the adjacent-length lower bound (Theorems
3.2, Corollary 3.3). The selector conflict is not resolved: `h`-correct
branches do not compose (Theorem 4.3), and only the dense branches carry
a certificate. The strongest unconditional statements are the dense
single-branch selector and the union of per-branch guarantees; the
three-regime composition (dense, near-full, `B=L`) holds conditionally on
certifying the near-full and `B=L` rows (Theorem 5.1).

**Epistemic class.** Proved here: Lemmas 3.1, 4.1, Theorems 3.2, 4.2,
4.3, 5.1 and Corollary 3.3. Imported: the two minimax lower bounds and
the branch results of the table. Conditional: the three-regime
composition. The finite checks are exact computations, not proofs.

**Assumptions.** The #506 benchmark and scope lock; exactly 5%
substitutions; `t>=3`; the branch hypotheses and design constants of each
cited note; (L1), (L2).

**Evidence.** The notes cited in §1, §3.4 and §5; the coverage map at
`origin/research/506-s49-coverage-20261211`; the dense notes at
`origin/optimal-noisy`; `verify_506_selector.py`.

**Failed approaches.** Treating the union of `h`-correct branches as a
selector fails by Theorem 4.3. Deriving an `O(L(t+b))` `h=L` versus
`h>L` test from the count-one mass fails the `Omega(L^3)` accounting of
§3.4. Running both families at the `B=L` budget fails because the `B>L`
guards are `Theta(L^3 t)`.

**Recommended next packet.** Either a certified `B=L` branch for the
high-ambiguity core at `O(L(t+b))`, or a rigorous testing lower bound
that would justify the owner's superlinear fallback; in parallel, a
middle-band branch at `O(B^4 t/L)` and a genome certificate lifting the
near-full length certificate.

**Branch and commit.**
`research/506-s49-selector-20261211`, note and verifier committed on
that branch.
