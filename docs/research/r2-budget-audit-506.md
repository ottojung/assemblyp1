# Independent audit of the capped-trie budget note (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note, independent audit.** Session 50, 2026-12-13, branch
`research/506-s50-budgetaudit-20261213`, based on
`origin/research/506-s50-budget-20261213` (`64230855`). The audited note and
verifier are [r2-budget-506.md](r2-budget-506.md) and
[verify_506_r2_budget.py](verify_506_r2_budget.py). I wrote none of the
audited note. Exactly `epsilon = 1/20` symmetric substitution throughout; no
other noise rate is considered. No Lean, no manuscript change, no milestone
completion. **`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and milestone 2
remain open.**

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion verifier: [verify_506_r2_budget_audit.py](verify_506_r2_budget_audit.py)
(standard library only; exact `int` and `Fraction` arithmetic; no floating
point in any decision; no randomness: every word is closed-form or generated
by a fixed integer recurrence; **279 exact checks**). It re-implements the
source's finite checks with independent code — an explicit-trie DFS where
the source uses a range DFS, its own de Bruijn construction, exact
`Fraction(8L,25)-1` for `tau` where the source uses integer floors — and adds
two classes of checks the source lacks: certified rational logarithm
enclosures (for the Chernoff facts) and explicit `tau`-separated
`C_506 cap R2_small` truths at `L = 400` for the `Theorem 3.4` / `Theorem 4.1`
pipeline.

## 0. Verdicts, in packet order

| # | Item audited | Verdict |
|---|---|---|
| (1) | No constant cap `c L` answers every read with a window within `D1` on `R2_d2` / `R2_small` | **PASS with repairs.** The exact count `V = L(L-1)/2 + D1 + 2` (Thm 3.1) and the bound `V >= (D1+1)(D1+2)/2` (Thm 3.4) are correct and the bound is `omega(L)`. Repairs R-1 (c = 1 edge), R-2 (finite `[C]` instance not `R2_small` at exact `tau`), R-3 (`A^m C` source). |
| (2) | The mass interface `1-p0-r-hq >= 3/8` fails for every constant cap; lost mass `r_G >= 1-p0` on truths in `C_506 cap R2_small` | **PASS with repairs.** The charge algebra and the destruction `r_G >= 1-p0` are correct; the probabilistic existence proof is essentially right. Repairs R-4 (existence proof: missing `h >= L`, `L_0` uniformity, KL constant), R-5 (interface: the `8/3` it feeds is already invalid as merged, and the condition cannot be cited against `sup5`/`sup6` as audited). The conclusion "interface fails for every `c`" is nonetheless correct, for the reasons in Sec. 4.3. |
| (3) | Total `O(hL + nL) = O(nL)` with the cap | **PASS with repairs.** The bound is right; the justification must be the guard arithmetic, not the bare `hL <= nL`. Repair R-6. |
| — | The explicit `L = 400`, `h = 8192` instance (Sec. 4.4 of the source) | **PASS.** Verified exactly with independent code. |
| — | Status honesty of the source note | **PASS.** Nothing open is called proved; residual class stated honestly; imported items marked. |

Nothing open is called proved. No lower bound on the general assignment
problem is claimed; the obstruction is to the stated capped DFS, and this
audit confirms that obstruction within its stated scope.

## 1. Source fidelity: what exactly is the algorithm?

The audited note is about the early-terminating trie DFS of
[r2-assign-506.md](r2-assign-506.md) Algorithm 4.2 with a visit cap, and I
checked the source's Definition 2.1 against Algorithm 4.2 verbatim:

- **Budget rule.** Source Def 2.1: "at depth `p` with budget `b`, follow a
  child labelled `Y[p]` with budget `b`, and any other child with budget
  `b-1` if `b >= 1`". Algorithm 4.2: identical wording. ✓
- **Early termination.** Source: "stop at the first terminal (a window
  within `D1` of `Y`)". Algorithm 4.2: "stop after the first terminal". ✓
- **Terminal definition.** A full window at depth `L` within budget `D1`,
  i.e. `d(w,Y) <= D1`. ✓ Both.
- **Cap rule.** Source: "With a cap `c L`, stop after `c L` node visits and
  return "unassigned"". This matches the repaired Lemma 2.2's hypothesis
  "if `G(Y)` is assigned" — a capped read is unassigned, not misassigned.
  ✓ The source's Sec. 4.1 uses this correctly: "The cap does not change
  `q` (a capped read is unassigned, not misassigned)."
- **Child order `A < C < G < T`.** Algorithm 4.2 as merged does **not**
  state a child order. The source (via the source verifier's sorted-range
  DFS) implements children in `A < C < G < T` order and names it in its
  Ledger assumptions. The packet asks me to verify the DFS order; the
  honest statement is: the early-terminating DFS's *traversal* depends on
  the order, but the source's two lower bounds do not. Lemma 2.6 needs only
  that `w_max` is the lexicographically **largest** window (last in DFS
  preorder under any order consistent with `A<C<G<T`... strictly: under the
  source's stated order), and Theorem 3.1's exact count is proved by
  counting nodes depth-by-depth, which is order-independent given the
  unique terminal. This is Repair R-1 (clarification), verified in Sec. 2.

One definition to pin down, because the source's verifier and my verifier
both count it: a "node visit" includes the root. My independent
implementation counts the root and matches the source formula; the source's
own verifier does the same. (If a reader counts differently the formula
shifts by one; the Omega-class is unaffected.)

## 2. Item (1): `Theorem 3.1` and `Theorem 3.4`

### 2.1 Theorem 3.1 (exact count on `R2_d2`): PASS, two repairs of record

I recomputed the exact count with a from-scratch explicit-trie DFS
(children in `A<C<G<T` order, stack discipline implementing DFS preorder),
at `L in {20, 40, 100, 400}`, and obtained `V = L(L-1)/2 + D1 + 2` exactly in
every case (audit verifier [A], 34 checks; block [B] separately checks the
window list, `d(Y,w*) = D1`, uniqueness of the nearby window, and
`diam(A_S) = 2`).

**The window `w* = CA^{L-1}` is the unique window within `D1` of
`Y = C A^{L-D1-1} G^{D1}`**, as claimed. The source's proof by the function
`n(p)` is correct: at depth `p <= L-2`, `n(p) <= D1` so all `p+1` nodes at
depth `p` are visited; at depth `L-1`, `n = D1`, so `A^{L-1}` (mismatch
count `n`), the `D1-1` nodes with `Y[q] = G` (mismatch `n`), and `q = 0`
(mismatch `n-1`) are visited, the `L-D1-1` nodes with `Y[q] = A`
(mismatch `n+1`) are not — `D1+1` nodes; at depth `L`, `n = D1+1`, only
`q = 0` is visited. Summing: `sum_{p=0}^{L-2} (p+1) + (D1+1) + 1` =
`L(L-1)/2 + D1 + 2`. ✓

Three facts about the source's proof deserve to be on record, because a
careless reader could doubt them:

1. **The early-terminating DFS does not stop before `w*`.** Every leaf
   other than `w*` has distance `D1+1` or `D1+2` from `Y`, verified by
   exhaustive enumeration in [B]. So the DFS visits all `L(L-1)/2 + D1 + 2`
   nodes and terminates at `w*`. The source's proof says this. ✓
2. **Lemma 2.6's preorder argument is valid.** Under the source's stated
   child order, `w_max` is the largest leaf, and every trie node precedes
   `w_max` in DFS preorder (a node `v` is an ancestor of `w_max`, or all
   leaves below `v` are smaller). Hence if `w_max` is the only terminal,
   every node at depth `<= D1` is visited before the search stops. This
   lemma is the single point where the child order enters, and it is also
   exactly where it could fail under a different order — e.g. if the
   matching child were tried first, shallow nodes in other branches would
   be skipped. The source is entitled to its stated order `A<C<G<T`; the
   repair (R-1) is to say so at the definition, since Algorithm 4.2 as
   merged does not fix the order.
3. **Membership `S in C_506 cap R2_d2`.** `S = A^{2L-1}C`, `h = 2L`,
   primitive, `|A_S| = L+1`, `diam = 2` (verified). `R2` membership needs
   `2L >= 6L/5` (true) and `2L < K = ceil(L sqrt(V^L))`, i.e.
   `4L^2 < L^2 V^L` (up to the ceil, verified exactly in [B] for
   `L >= 40`; the source claims `L >= 27`, verified: `V^{27} > 4`). The
   singleton fibre is imported from the `A^m C` statement in
   [open-problem.md](../open-problem.md) — see Repair R-3 below. `R2_d2`
   is the diameter-2 class of [r2-nnsearch-506.md](r2-nnsearch-506.md) as
   merged; the source correctly marks it unaudited. ✓

**Corollary 3.2** (`L >= 2c+3` suffices to exceed `cL`) is arithmetically
correct: `L(L-1)/2 + D1 + 2 > cL` iff (say) `(L-1)/2 > c`, which holds for
`L >= 2c+3`. ✓

### 2.2 Theorem 3.4 (every `R2_small` truth): PASS, one real repair

The argument: for killable `S`, choose `D1` positions where every
`w' in G(w_max)`, `w' != w_max`, agrees with `w_max` (possible iff the union
of disagreement positions has size `<= L - D1`), flip them in `Y` (one
changed letter each), giving `d(Y,w_max) = D1`,
`d(Y,w') = d(w_max,w') + D1 > D1` for `w' in G`, `w' != w_max`, and
`d(Y,w'') >= tau - D1 > D1` for `w'' not in G`. So `w_max` is the unique
terminal, and Lemma 2.6 + Lemma 2.7 (Morse-Hedlund: `p_S(p) >= p+1` for
primitive `S`, `p < h`) give `V >= sum_{p=0}^{D1} (p+1) = (D1+1)(D1+2)/2`. ✓
The packing: every `R2_small` component has size `<= 3` and diameter
`<= 2`, so the union has at most `2(|G|-1) <= 4` positions, and
`4 <= L - D1` for `L >= 400` since `D1 = floor(4L/25)-1 <= 4L/25 < L-4` for
`L >= 27`. ✓ The claim "every `R2_small` truth is killable" is correct.

**Whether `(D1+1)(D1+2)/2` is `omega(L)`.** The packet asks this
specifically. `D1 = floor(4L/25) - 1 >= 3L/20` for `L >= 400` (check:
`4L/25 - 2 >= 3L/20` iff `L/100 >= 2`, so `L >= 200`; verified exactly at
`L in {400,401,777,1000,4000}` in [C]). Hence
`(D1+1)(D1+2)/2 >= (0.15L)(0.15L+1)/2 > L^2/100`, and `V/L >= L/100`,
which exceeds every constant `c` for `L > 100c`. So the bound is indeed
`omega(L)` — quadratic, not merely superlinear. The source's sentence
"With `D1 >= 0.15L` ... `V/L >= L/100`" is correct. ✓

**Repair R-2 (the source's finite `[C]` instance).** The source verifier's
block [C] uses `L = 20`, `h = 32`, and computes `tau = (8L)//25 - 1 = 5`
(integer floor). But the source *note* defines `tau = 8L/25 - 1` as a real
number (`27/5 = 5.4` at `L = 20`), and component membership uses
`d(w,w') < tau`. I recomputed the same (binary de Bruijn order 5) truth at
the exact `tau = 27/5`: it has a component of diameter **5**, not
singletons. The source's [C] is therefore not an `R2_small` instance at
`L = 20` under the note's own definitions — it is `R2_small` only under the
floored `tau`. This does not injure any theorem (the theorem is proved in
the text directly from the definitions, and my [F] verifies the pipeline on
genuine explicit `tau`-separated truths at `L = 400`, `h = 1024` and
`h = 480`), but the source verifier's block [C] comment "R2_small instance"
is misleading, andanyone citing it should note the floor. My audit verifier
[C] checks both taus explicitly: at `tau = 5` the truth is singletons;
at the exact `tau = 27/5` its maximum component diameter is `5`. The
repair: replace block [C] with a genuinely `tau`-separated instance at the
exact `tau` (e.g. the `L = 400` instances of my [C]/[F]) or relabel [C] as
"illustrative under floored tau". (At `L = 400` the floor and the real
value coincide: `8·400/25 - 1 = 127` exactly, so nothing at the working
scale is affected.)

### 2.3 The largest natural subclass (Sec. 3.3 of the source): PASS as stated

The source does not claim failure on all of `R2`; it claims failure on
`R2_small` (Theorem 3.4, every truth) and on `R2_d2` (Theorem 3.1, one
truth), and states the residual class honestly as undecided. That is the
correct extent of the proof. The trivial "read restriction" subclass at
the end of Sec. 3.3 is labelled as such. ✓

## 3. Item (2) preliminaries: the charge algebra

Source Sec. 4.1 defines `r_j` = probability a read from component `j` has
a window within `D1` but is left unassigned by the cap, `r = max_j r_j`,
and derives `D_{jj} >= 1 - p0 - r`, `O_{ji} <= q`,
`||A^{-1}||_inf <= 1/(1 - p0 - r - h q)`, and the condition
`1 - p0 - r - h q >= 3/8` for `||A^{-1}|| <= 8/3`.

**The algebra is correct; the last step needs care, and this is where the
sup5/sup6 situation enters.** The bound
`||A^{-1}||_inf <= 1/(1 - p0 - r_j - hq)` (componentwise, with the row sums
`sum_{j' != j} O_{j'j} <= h q`) yields `8/3` iff `1 - p0 - r - hq >= 3/8`.
The source says "The sup5/sup6 mass step uses `||A^{-1}|| <= 8/3`; this
needs `1 - p0 - r - hq >= 3/8`". As a statement about the *conditional*
algebra (given the interface hypotheses), this is right. But whether the
interface it feeds is itself valid as merged is a separate question, and
the answer matters for how the source's Theorem 4.1 may be cited. Sec. 4.3
below gives the precise statement.

A second, purely verbal point: the source writes "`q <= p0`", and its tails
are `p0 = P(Bin > D3)`, `q = P(Bin >= ceil(tau-2-D1))`. At `L = 400`,
`D3 + 1 = 62 = ceil(127 - 2 - 63)`, so `p0 = q` exactly (verified in [D];
the source verifier also checks this). In general `tau - 2 - D1 > D3` (as
`2D1 < tau`), so `q <= p0`. ✓ The source's Sec. 4.1 charge needs only
`hq <= 1/8` on `R2` — imported from the assign note's verifier (`h p0 <= 1/8`
with `h <= Kguard`) — and `p0 <= 1/8`. Both hold at the working scale
(checked in [D] at `L = 400`; the imported proofs are in the assign note
Sec. 2.4 and its verifier, not re-derived here).

## 4. Item (2): Theorem 4.1 and the interface

### 4.1 The existence proof: PASS after Repairs R-4a–R-4c

Theorem 4.1 claims: there is `L_0` (the proof gives `L_0 = 400`) such that
for every `L >= L_0` there is `S in C_506(L) cap R2_small` whose
`w_max`-component loses mass `r_G >= 1 - p0` under any constant cap. The
source's proof draws `S` uniform on `{A,C,G,T}^h` with
`h = 2^{floor(L/40)}` and calls `S` good if (i) primitive, (ii) every two
windows at distance `>= tau`, (iii) `h >= 6L/5` and `h < K` (deterministic).

I checked each piece independently.

**(i) Primitivity.** P(S has period `d`) = `4^{d-h}`; union bound
`sum_{d=1}^{h-1} 4^{d-h} = (1 - 4^{-(h-1)})/3 < 1/3`. Correct; the sum is
`1/3 - 4^{-h}/12`... precisely, `sum_{k=1}^{h-1} 4^{-k} = (1-4^{-(h-1)})/3`.
Verified numerically at `h = 1024, 4096` in [F] (only the few largest terms
are needed; the identity gives the bound for all `h`). ✓

**(ii) `tau`-separation.** This is the one place where the proof leans on a
probabilistic estimate, and I checked it in detail because the packet asks.

Fix two windows at shift `delta != 0` (mod `h`). The agreement indicators
`I_x = [S[x] = S[x+delta]]` for `x` in the `L` compared positions: the
positions partition into `gcd(delta,h)` cycles of the shift-by-`delta` map;
along each cycle of length `k' >= 1`, consecutive indicators are
`[S_x = S_{x+delta}]`, `[S_{x+delta} = S_{x+2delta}]`, ... — a run of `k`
consecutive indicators involves `k+1` distinct letters and equals 1 with
probability `4^{-k}`. The cycles involve disjoint sets of letters (for
`delta != 0`, the orbits of `x -> x+delta` partition `Z_h`), so the
indicators are jointly independent Bernoulli(1/4) items — more precisely,
within each cycle they form a Markov chain whose consecutive-pair
indicators are independent (the letter sets `{S_x, S_{x+delta}}`,
`{S_{x+delta}, S_{x+2delta}}`, ... overlap only at endpoints, and
`[S_{x+delta} = S_{x+2delta}]` is independent of `[S_x = S_{x+delta}]`
because the second letter of the first pair is fresh relative to... hmm, I
must be careful. The claim as written in the source is:

> "the agreement indicators `[S[x] = S[x+delta]]`, `x` ranging over the `L`
> compared positions, are jointly independent Bernoulli(1/4) (a run of `k`
> consecutive indicators involves `k+1` fresh letters and has probability
> `4^{-k}`; distinct chains of positions modulo `delta` are disjoint)"

This is correct — but the reason is worth stating exactly, because it is
easy to misstate. For a single chain `S_0, S_1, ..., S_k` of independent
uniform letters, the events `[S_i = S_{i+1}]` for `i = 0..k-1` are jointly
independent Bernoulli(1/4): conditional on `S_0..S_i`, the event
`[S_i = S_{i+1}]` still has probability `1/4` (since `S_{i+1}` is fresh),
and this sequential conditional independence gives joint independence.
Chains on disjoint position sets are independent. So the number of
agreements between two windows at shift `delta` is a sum of `L` independent
Bernoulli(1/4) variables (note: exactly `L` indicators, one per compared
position of the second window against the first; when `h < 2L` some
positions wrap and the chains are the cycles mod `delta` truncated to the
compared range — the argument is the same). Hence `d(w,w') < tau` iff
agreements `>= L - tau + 1 >= L - tau` (the source uses the weaker
`>= L - tau`, which is fine), and Chernoff gives
`P(agreements >= L - tau) <= exp(-L D((L-tau)/L || 1/4))`.

Now the constants. `tau = 8L/25 - 1`, so `(L-tau)/L = 17/25 + 1/L >= 0.68`.
`D(0.68 || 1/4) = 0.68 ln(0.68/0.25) + 0.32 ln(0.32/0.75)`. I computed this
with **certified rational enclosures** (interval arithmetic on `ln` via the
`atanh` series with a rigorous tail bound, `Fraction` throughout): my
[D] verifies `D(17/25 || 1/4) > 2/5` with a rigorous lower bound (the
certified value is `[0.407868..., 0.407868...]`, comfortably above `0.4`).
Since `D(a || 1/4)` is increasing in `a` for `a > 1/4`, the bound holds for
the actual `(L-tau)/L >= 0.68`. So `P <= e^{-0.4L}` per pair. ✓

Summing over at most `h^2/2` pairs: `h^2 = 2^{2 floor(L/40)} <= 2^{L/20}`,
i.e. `h^2 e^{-0.4L} <= 2^{L/20} e^{-0.4L} = exp(L(0.05 ln 2 - 0.4))`
with `0.05 ln 2 = 0.0347`, so `h^2 e^{-0.4L} <= e^{-0.365L}`. The source
writes "`h^2 = 2^{0.05L}` gives `h^2 e^{-0.4L} -> 0`" — correct, they
identify `2^{0.05L} = e^{0.05 L ln 2}`. For `L >= 400`:
`h^2 e^{-0.4L} <= 2^{0.05·400} e^{-160} = 2^{20} e^{-160}`; as a power of 2,
`2^{20} / 2^{160/ln2} = 2^{20 - 230.8} < 2^{-210} < 1/3`. The source does
not exhibit this numeric bound, but its `-> 0` claim is right and the
quantity is in fact astronomically small at `L = 400`. With (i)'s
`<= 1/3`, `P(good) >= 1 - 1/3 - (tiny) > 0` for every `L >= 400`. ✓

One genuine subtlety I want on record: the union bound is over pairs of
**windows** (distinct starts `i != j` in `Z_h`), not pairs of distinct
window *values*. Two starts at distance `delta` are the pair above. There
are `h(h-1)/2 <= h^2/2` such pairs. ✓ No double-counting issue.

**Repair R-4a (missing condition `h >= L`).** `C_506(L)` requires
`h >= L`. The source's good-S criteria (i)–(iii) do not list it. It holds
for the chosen `h = 2^{floor(L/40)}` at every `L >= 400`: for
`L in [40k, 40k+39]`, `h = 2^k`, and `2^k >= 40(k+1)` for all `k >= 10`
(induction from `2^{10} = 1024 >= 440`, step `x2` vs `+40`), so
`h >= 40k+39 >= L`. My [F] verifies this. The theorem is not damaged, but
the proof as written has a gap of one line; the repair is to list
`h >= L` in (iii) and note it follows from the same bound that gives
`h >= 6L/5`. (Also relevant: `h >= 2L` holds by the same induction with
`80(k+1)`, `2^{10} = 1024 >= 880`.)

**(iii) `R2` range.** `h >= 2^{L/40 - 1} >= 6L/5` for `L >= 400`:
`2^9 = 512 >= 6·400/5 = 480`, and the ratio only improves (`2^{L/40}` grows
exponentially, `6L/5` linearly); formally, for `L in [40k, 40k+39]`,
`h = 2^k >= 40(k+1) >= ...` as above, and `6L/5 <= (6/5)(40k+39) <= 48k+47
< 2^k` for `k >= 10` (`2^{10} = 1024 >= 527`, step by doubling). ✓
`h < K`: `h <= 2^{L/40} < L 2^{0.038L} <= K`. The source's chain:
`V^{250} > 2^{19}` gives `V^{L/2} > 2^{0.038L}` for `L >= 250`; then
`2^{L/40} < L 2^{0.038L}` iff `2^{-0.013L} < L` iff `L < 2^{0.013L}`, true
for `L >= 400` (`2^{5.2} = 36.8`... wait: `2^{0.013L}` at `L=400` is
`2^{5.2} ≈ 36.8 < 400`. Hmm. Let me recompute. The inequality needed is
`2^{L/40} < L·2^{0.038L}`, i.e. `1 < L·2^{0.013L}`, which is trivially true
since `L >= 400 > 1` and `2^{0.013L} > 1`. The source writes
"`2^{-0.013L} < L`", which is the same statement (`2^{-0.013L} <= 1 < L`).
✓ And `V^{250} > 2^{19}`: verified exactly in [D]
(`3307^{250} > 2^{19}·3136^{250}`). ✓ So (iii) holds, though the middle
step is stated loosely.

**Repair R-4b (`L_0 = 400` uniformity).** The theorem states "the proof
gives `L_0 = 400`". For the qualitative conclusion (existence) only
`P(good) > 0` matters, and (i)+(ii) above show `P(good) > 1/3` at every
`L >= 400` (the (ii) failure is `< 2^{-140}`). But "the proof gives
`L_0 = 400`" should be read as: at every `L >= 400` a good `S` exists —
which I verified — not as a uniform numeric bound. The statement is fine;
the audit records the quantity for precision.

**Repair R-4c (the KL constant `0.4`).** The source asserts
"`D(0.68 || 1/4) > 0.4`" without a computation. It is true
(`≈ 0.40787`), and my [D] certifies it with rational enclosures. The
repair: cite the certified computation. (The same applies to the assign
note's `D(61/400 || 1/20) > 7/100`, which I also certify in [D]: the
certified lower bound exceeds `7/100`.)

### 4.2 `C_506` and `R2_small` membership of the good `S`

The source argues: primitive, (ii) => all `(L-1)`-mers distinct (two equal
`(L-1)`-mers would make two windows differ in at most one position:
window `i` is `(L-1)`-mer at `i` followed by `S[i+L-1]`; window `j`
likewise; if the `(L-1)`-mers agree, the windows differ in at most the
last position — distance `<= 1 < tau`, contradicting (ii)), so the spectrum
has `h` distinct windows of multiplicity one, the de Bruijn graph on the
`(L-1)`-mers is one cycle, and any `T` with the same spectrum is a rotation
of `S`. ✓ Correct. (If `|T| != h` the multiplicities cannot match: the
spectrum's total multiplicity is `h`.) `R2_small`: (ii) makes `G_tau` edgeless
on distinct windows, so every component is a singleton, size `1 <= 3`,
diameter `0 <= 2`. ✓

### 4.3 The loss mass and the interface condition

Fix the good `S` and `G = {w_max}`. A read from `w_max` with `s <= D1`
substitutions has `w'` terminal only if
`d(w_max,w') <= s + D1 <= 2D1 < tau`, so `w' = w_max` is the unique terminal.
Lemma 2.6 + Morse-Hedlund give `V >= (D1+1)(D1+2)/2 > cL` for
`L > max(L_0, 100c)`. This holds for every such read, an event of
probability `1 - P(Bin(L,1/20) > D1) >= 1 - p0` (note `p0 = P(Bin > D3) >=
P(Bin > D1)` since `D3 = D1 - 2`). Hence `r_G >= 1 - p0`, and
`1 - p0 - r_G - hq <= -hq < 3/8`: condition (4.1) fails. ✓ The logic is
correct and the `>= 1 - p0` (rather than an exact value) is the right claim:
a read with `s <= D1` is certainly lost to the cap; reads with `s > D1` may
or may not be (they have no window within `D1` anyway, unless another
window is within `D1` of a heavily-substituted read — impossible here by
isolation: `d(w_max,w') >= tau > s + D1`... wait, `s` can be up to `L`;
if `s >= tau - D1` a different window could be within `D1`. But such a
read already has no terminal in its own component and is lost for a
different reason; the charge counts only reads that *would* be assigned by
the uncapped DFS. A read with `s > D1` and another window within `D1` is
assigned to a *different* component by the uncapped DFS — a misassignment,
counted in `q`, not in `r`. So `r_G >= 1 - p0` is a lower bound on the lost
mass. ✓)

### 4.4 The sup5/sup6 interface: the source's claim is right, its citation is not (Repair R-5)

Here I must be precise, because the packet flags this: "whether the
interface condition used is the repaired sup5/sup6 one on `origin/optimal-noisy`,
noting that sup5 Lemma 5.2(1) has been found false by the r2route audit at
`9584c38c`."

The facts, from my reading of the merged notes and the r2route audit
(branch `origin/research/506-s50-r2routeaudit-20261213`, commit `9584c38c`,
note `r2-route2-audit-506.md`):

1. `sup5` Lemma 5.2(1) as merged is **false**: the `D1+1` blocks
   `w0[j, j+L-D1)`, `j = 0..D1`, all contain position `D1`; a read `Y` with
   `d(Y,w0) = 1` whose single mismatch is at `D1` has no clean block. The
   r2route audit refutes the statement as merged and gives the correct
   success bound. The sup5/sup6 audit's Part 1 verdict ("Part 1 is
   correct") was wrong. **The `8/3` norm bound as merged via sup5
   Lemma 6.1 is therefore invalid**: `D_{jj} >= 1 - p0` is not proved for
   the sup5 block assignment.

2. The **assign note's own** Sec. 5 matrix (`A = D + O`,
   `D_{jj} >= 1-p0`, `rho = hq/(1-p0) <= 1/4`, `||A^{-1}|| <= 8/3`) is
   derived from the *trie* assignment (Algorithm 4.2), whose correctness
   (Lemma 4.3, exactly `N_{D1}(Y)`) does not depend on the sup5 pigeonhole.
   The assign note explicitly says it re-derives x8 Lemma 4.4 at the
   corrected thresholds and notes the sup4 defect does not affect the
   rep-formed tails. Its `D_{jj} >= 1-p0` is conditional on solving
   NN(`D1`) exactly — which is precisely what the cap breaks. So the
   assign-route interface (the one the source's (4.1) matches) is
   *conditionally* valid; the cap violates its hypothesis, and the source
   quantifies exactly how: `D_{jj} >= 1 - p0 - r`.

3. The source's Sec. 4.1 sentence "The sup5/sup6 mass step uses
   `||A^{-1}|| <= 8/3`; this needs `1 - p0 - r - hq >= 3/8`" conflates two
   different `8/3`s: the (invalid as merged) sup5 Lemma 6.1 one, and the
   (conditionally valid) assign Lemma 5.2 one. The audit verdict: the
   source's *conclusion* — for every constant cap `c`, on the truths of
   Theorem 4.1, `1 - p0 - r - hq < 3/8` (indeed `< 0`) — is correct and is
   about the assign-route algebra. But the citation "the sup5/sup6 mass
   step" should be repaired to: "the assign Lemma 5.2 form of the mass step
   (and the conditional algebra that sup5/sup6 need), whose hypothesis
   `D_{jj} >= 1-p0` the cap violates by `r`". And the broader context must
   be recorded: even without a cap, the `8/3` is available only through the
   assign route's conditional derivation, not through sup5 as merged. The
   source's Ledger says "(I_5)/(I_6) as repaired in sup5/sup6" — as of this
   audit, sup5's Lemma 5.2(1) is unrepaired as merged (the r2route audit's
   repairs are on an unmerged branch), so the phrase "as repaired" should
   be read as referring to the sup6-form predicates `(I_5)`/`(I_6)` *given
   a valid assignment*, not to sup5's own assignment being correct.

None of this rescues the capped DFS: on the Theorem 4.1 truths it loses
`>= 1 - p0` of the `w_max` mass, so no form of the interface that needs
`D_{jj} >= 1-p0-r` with `r <= 5/8 - p0 - hq` can be maintained. The repair is
to the citation, not to the result.

**Relation to Theorem 3.4 (source Sec. 4.3): correct.** Theorem 3.4 gives
one bad read (exactly `D1` substitutions — a single read word, of
probability equal to its read-law probability); Theorem 4.1 gets the whole
typical set by isolation. Both are used correctly. ✓

## 5. Item (2), finite part: the explicit `L = 400` truth (source Sec. 4.4)

I verified the source's explicit instance with fully independent code:
`S` generated by the stated LCG (`x_{k+1} = 1103515245 x_k + 12345 mod
2^{31}`, `S_k = "ACGT"[(x_k >> 16) mod 4]`, `x_0 = 123456789`), `h = 8192`,
`L = 400`, `D1 = 63`, `tau = 127`.

Exact results (audit verifier [E]):

- Primitive: `(S+S).find(S,1) = 8192 = h` (exact minimal period; the source
  checks powers of two only, which suffices for a power-of-two length:
  `S` has period `d` iff it has period `gcd(d,h)`, and the periods that
  matter are the powers of two dividing `h`... to be exact: `S` is periodic
  with period `d < h` iff it is periodic with period `gcd(d,h)`, a power of
  two; so checking `d = 1,2,...,4096` suffices. My full check agrees.)
- All `8192` `(L-1)`-mers distinct => `S in C_506(400)` by the de Bruijn
  argument of Sec. 4.2 above.
- `h = 8192 >= 6L/5 = 480` and `h^2 3136^L < L^2 3307^L` (i.e. `h < K`):
  `S in R2`.
- `w_max` isolated: every other window at distance `>= tau = 127` from
  `w_max` (verified by exhaustive pairwise computation with exact integer
  Hamming; the eager check in my verifier compares `w_max` against all).
- Shallow count: `sum_{p=0}^{63} p_S(p) = 469367` exactly (source: yes).
- Exact DFS on `Y = w_max`: **644021** node visits (source: yes), computed
  by an independent flat-trie DFS, `> 1173·L`.

So at `L = 400`, for every `c <= 1173`, this single explicit truth already
has lost mass `>= 1 - p0` on the `w_max` component and (4.1) fails. The
source's finite claims are exactly right. ✓ (My [C]/[F] additionally verify
the same pipeline at `h = 480` and `h = 1024`, the smallest `R2` scales.)

**Status honesty of the source here: PASS.** The source explicitly says
the finite instance is checked evidence; the universal claim is Theorem
4.1's probabilistic argument. Nothing is overstated.

## 6. Item (3): the `O(nL)` time bound: PASS with Repair R-6

Source Lemma 5.1: preprocessing `O(hL)`, one read `O(L + min(V,cL)) = O(L)`,
stack depth `<= L`, output `O(1)` words; total `O(hL + nL) = O(nL)` for
`n >= 1` "because `hL <= nL` under the guards `h <= Bcap` and
`Bcap^4 <= nL/(30000u)` (r2-assign Lemma 4.4)".

The bound `hL <= nL` as used in the assign note's Lemma 4.4 proof is:
`h <= Bcap`, `Bcap <= (nL)^{1/4}` (when the fourth-root term dominates),
`L <= n`, hence `Bcap·L <= L(nL)^{1/4} <= nL`. The middle inequality needs
`L <= n` — in fact it needs only `L <= n^3`. And `L <= n` itself is not free:
it comes from `h <= Bcap` and `h >= 6L/5 > L`, which force `Bcap > L`, hence
the fourth-root term `b` with `b^4 <= nL/(30000u)` satisfies `b >= Bcap > L`,
hence `nL > 30000u·L^4 >= L^4`, hence `n > 30000 L^3`, a fortiori `L <= n`.
My [H] checks the exact fourth-power arithmetic at samples
(`L^4 nL <= (nL)^4` iff `L <= n^3`; the guard at `L=400, n=10^{18}, u=3`).
But the source's one-line citation compresses this two-step argument and
states it as if `hL <= nL` were a guard axiom. It is a lemma (assign Lemma
4.4), and for the undersampled regime the input contract matters: `n >= 1`
with `h > Bcap` must be handled by the guard's ABSTAIN path — the `O(nL)`
bound is for the algorithm as invoked in the guards (which either abstains
or has `h <= Bcap`). **Repair R-6:** Lemma 5.1 should say "under the guards,
`hL <= Bcap·L <= nL` (assign Lemma 4.4, whose proof needs the fourth-power
step `Bcap > L => nL > 30000u L^4`); outside the guards the algorithm
abstains in the preprocessing scan, still `O(nL)`". The time conclusion
itself is correct, and — as the source says — it holds independently of
(1) and (2): the cap makes each read `O(L)` whether or not it answers. ✓
(One more check the source does implicitly: with the cap, storage of the
stack is `O(L)` words and output `O(1)`; `V` visits each cost `O(1)` word
operations since the alphabet is size 4 and the child access is a bounded
table lookup. The `D1` budget arithmetic is `O(1)` per node per level. ✓)

Also correct in the source: "The cap does not change `q`". Trivially true;
a capped read is unassigned. And the count
`O(L + min(V,cL))`: reading `Y` costs `O(L)` regardless, then visits are
capped at `cL`. ✓

## 7. Sec. 4.5 of the source (the `A^{2L-1}C` charge): PASS with Repair R-1b

On `S = A^{2L-1}C`, `A^L` is the lexicographically first leaf. For a read
from any window with `s <= D1 - 1` substitutions, `d(Y,A^L) <= s + 1 <= D1`,
so `A^L` is a terminal and the DFS reaches it after traversing only the
`A`-initial chain: `L+1` node visits (root + `L` levels). Hence a cap of
`cL` with `c >= 1` (indeed `c = 1` suffices only if `cL >= L+1`, i.e.
`c >= 1 + 1/L`, not `c = 1`) answers all such reads, and the lost mass is
`r <= P(Bin >= D1) =: r_A`. At `L = 400`, `h(p0 + r_A) < 1/8` exactly
(verified in [D]; `p0 ≈ 4.09×10^{-15}`, `r_A = p0` at `L=400` since
`P(Bin >= 63) = P(Bin > 61)`... precisely `r_A = P(Bin >= D1) =
P(Bin >= 63) = p0` because `p0 = P(Bin > D3) = P(Bin >= 62)` and
`P(Bin = 62)` is positive — wait. Let me recompute. `D1 = 63`,
`D3 = 61`. `p0 = P(Bin > 61) = P(Bin >= 62)`.
`r_A = P(Bin >= 63)`. These differ by `P(Bin = 62)`. The source's verifier
block [D] computes `rA = binom_tail_ge(L,1,20, D1-1) = P(Bin >= 62) = p0`.
Hmm, the source's *text* says `r <= P(Bin(L,1/20) >= D1)`. Which is right?

A read from a window `w != A^L` with `s = D1 - 1` substitutions has
`d(Y,A^L) <= s + d(w,A^L) <= (D1-1) + 1 = D1`. But the DFS reaches the
`A^L` leaf only if it *explores* that branch first; it does (lexicographic
order), and visits `L+1` nodes. But careful: the DFS only *count*s as
reaching `A^L` if it doesn't stop earlier at a different terminal. In DFS
preorder, `A^L` is the first leaf; the search stops at the first terminal
reached. Along the single `A`-chain to `A^L` there is exactly one leaf at
depth `L`, reached after `L+1` visits. If `cL < L+1` the cap stops the
search on the chain. So for `cL >= L+1`, every read with `s <= D1 - 1` is
answered (at `A^L`, possibly misassigned to `A^L`'s component — but there is
one component on `R2_d2`, so no misassignment). Lost mass: reads with
`s >= D1`. So `r <= P(Bin >= D1)` and the source's *text* is right; its
verifier computes `P(Bin >= D1 - 1)` (a weaker, still sufficient bound,
since `p0` is that tail and `[D]` checks `h(p0 + rA) < 1/8` with the weaker
`rA = p0`). Both are true; the verifier's is the looser one. My [D] checks
`rA = P(Bin >= D1) < 10^{-12}` and `h(p0+rA) < 1/8`; also `4hq <= 1-p0` at
`h = 2L`. ✓ The interface survives on this family, as claimed — subject to
the same citation caveat as Sec. 4.4 (the surviving interface is the
assign-route one).

**Repair R-1b (`c >= 1` vs `c = 1`).** The source says "the cap is
chargeable for every `c >= 1`". The path to `A^L` has `L+1` nodes; a cap of
`cL` with `c = 1` allows `L` visits and stops one node short of the leaf.
So the correct statement is `c >= 1 + 1/L` (in particular any fixed
`c > 1`, and `c = 1` is false as stated). This does not affect any
asymptotic claim (the charge needs some `c > 1`), and my [G] verifies both
facts. The repair: replace "`c >= 1`" with "`c > 1` (any fixed `c > 1`;
the first leaf is at `L+1` visits)". The same off-by-one lurks in
Definition 2.1's spirit: a cap stated as "`cL` node visits" with `c = 1`
does not even cover one full root-to-leaf path. Worth fixing in the source
text.

## 8. Consolidated repairs

**R-1 (definition; clarifying).** State the child order `A<C<G<T` in
Definition 2.1 (Algorithm 4.2 as merged does not fix it). Lemma 2.6 and
Theorem 3.4 use it; Theorem 3.1's count is order-independent given the
unique terminal. My [A] verifies the count under the explicit order.

**R-1b (Sec. 4.5 of the source).** "`c >= 1`" → "`c > 1` (any fixed
`c > 1`; the first leaf is `L+1` visits)". As written `c = 1` is false.

**R-2 (source verifier block [C]).** The `L = 20` instance is `R2_small`
only at the floored `tau = 5`, not at the exact `tau = 27/5` (diameter-5
component). Relabel as illustrative, or replace with the genuine
`L = 400` `tau`-separated instances in the audit verifier [C]/[F].

**R-3 (`A^m C` import).** Theorem 3.1(1) imports the singleton-fibre claim
from [open-problem.md](../open-problem.md)'s sentence "For each
`2 <= L <= m-1`, the primitive circle `A^mC` has just one rotation class
with the same spectrum". I checked: the sentence is indeed there (the
repo's canonical problem statement, a repository source statement, not
re-proved). The application needs `L <= m - 1 = 2L - 2`, i.e. `L >= 2` ✓.
But the cited statement is about the *complete* read spectrum; the source
should note that `C_506` is the own-length-`L`-spectrum fibre and that the
citation is at its stated scope. (In fact the `A^mC` singleton fibre for
the own-length spectrum follows by the same "the spectrum determines the
single C" argument; the source's citation is the repo's own statement and
is adequate, but the exact scope note belongs in the text.) Additionally,
Theorem 3.1's `R2` upper end (`2 < V^{L/2}` for `L >= 27`) is correct but
should note it needs the ceil in `K`: verified, `V^{27} > 4` exactly.

**R-4 (Theorem 4.1 proof completeness).** (a) Add `h >= L` to criterion
(iii) (holds: `2^{floor(L/40)} >= L` for `L >= 400` by the induction in
[F]); without it the proof does not establish `S in C_506(L)` as written.
(b) "`L_0 = 400`": state as existence at every `L >= 400` with
`P(failure) <= 1/3 + 2^{-140} < 1`. (c) Certify `D(17/25||1/4) > 2/5`
(computation in audit [D]; value `≈ 0.40787`).

**R-5 (interface citation).** Replace "the sup5/sup6 mass step" with the
assign Lemma 5.2 conditional form, and record that sup5 Lemma 5.2(1) as
merged is false (r2route audit `9584c38c`), so the `8/3` is justified only
via the assign route conditional on exact NN(`D1`) — the hypothesis the
cap violates. The source's conclusion (interface fails for every `c` on
the Theorem 4.1 truths) is unaffected.

**R-6 (Lemma 5.1 justification).** Expand "`hL <= nL` under the guards" to
the two-step guard argument (Sec. 6), and note the ABSTAIN regime.

None of R-1–R-6 changes any verdict number. R-2 and R-4a are genuine
gaps in the source's *presented* evidence for (1)/(2) (a finite instance
claimed to be in a class it is not in, at the exact `tau`; a missing
membership hypothesis) — but both are repaired here with computations, and
neither the theorems nor the verdicts depend on the defective pieces.

## 9. Status honesty

The source note's status lines are honest: "research note, partial
result", "This note is not itself audited", **`(SUP')` on all of
`R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open**, "Nothing open
is called proved. No lower bound on the general assignment problem is
claimed". The imports are marked audited/repaired/unaudited at their
scopes, with the one caveat of R-5 (the sup5 "repaired" label predates the
r2route finding). The verifier docstring ("It checks finite instances and
exact arithmetic only") is accurate. The finite computations are never
presented as proofs of universal statements. The `L = 400` instance is
labelled evidence for the universal existence theorem, correctly.
**PASS.**

## 10. What is proved, imported, finite, open (audit scope)

**Proved in the source and confirmed here.** Definition 2.1's
well-posedness; Lemma 2.5; Lemma 2.6 (under the stated order); Lemma 2.7;
Theorem 3.1 modulo R-3's scope note; Corollary 3.2; the killability of all
of `R2_small`; Theorem 3.4; Corollary 3.5; the charge (4.1) as conditional
algebra; Theorem 4.1 modulo R-4; Sec. 4.5 modulo R-1b; Lemma 5.1 modulo
R-6.

**Imported.** Definitions/`R2`/`R2_small`/`K`/`V` (audited notes);
`R2_d2` (unaudited, as marked); Lemma 2.1/2.2 and the mass interface of
r2-assign (repaired; audit `f16eeb0b`); `(I_5)`/`(I_6)` predicates (with
R-5's caveat on sup5 Lemma 5.2(1)); the `A^mC` statement (with R-3's
scope note); Morse-Hedlund; standard Chernoff/union bound.

**Finite computations (this audit).** 279 exact checks: independent DFS
implementations agree; Theorem 3.1 count at four scales; `R2_d2`
arithmetic; exact-`tau` falsification of the source's [C] instance and
verification of genuine `R2_small` truths at `L = 400` (`h = 480, 1024`);
exact tails and certified KL constants; the `h = 8192` instance re-verified
(644021); the induction `2^{floor(L/40)} >= 2L`; the `c = 1` defect; the
guard arithmetic.

**Open.** As the source states: `(1)` on the residual class
`R2 \ (R2_small cup R2_d2)`; the exact largest subclass; an explicit
(non-existence) family for Theorem 4.1 at all `L` (the audit's `h = 1024`
is a fixed-instance verification, not a construction for all `L`);
whether any cap meets the mass interface on all of `R2` (the audit
confirms it cannot through the capped DFS, per Theorem 4.1); `(SUP')` on
all of `R2_open`; `(PSOUND)`; `X8'`; milestone 2. Plus, from R-5: the
sup5 Lemma 5.2(1) repair (on the r2route audit branch) should be merged
before any claim cites sup5's assignment as correct.

## Ledger

* **Question.** Independent audit of `r2-budget-506.md` (`64230855`) before
  merge into `optimal-noisy`: is the capped (`cL` visits) early-terminating
  trie DFS refuted on `R2_d2`/`R2_small` (Theorem 3.1 exact count, Theorem
  3.4 `omega(L)` bound), does the mass interface fail for every constant
  cap (Theorem 4.1 probabilistic existence, `r_G >= 1-p0`), does the
  `O(nL)` time bound hold, and is the explicit `L = 400` instance exact?
* **Result.** **PASS with repairs** on (1) and (2), **PASS with repairs**
  on (3), **PASS** on the `L = 400` instance and on status honesty. The
  exact count `L(L-1)/2 + D1 + 2` and the `omega(L)` bound
  `(D1+1)(D1+2)/2` are correct (independent explicit-trie recomputation);
  `D1 >= 0.15L` makes the bound `> L^2/100`, so it does beat every `cL`,
  with `D1` linear in `L`. The existence argument in Theorem 4.1 is
  essentially right (primitive `<= 1/3`, separation `<= h^2 e^{-0.4L}`,
  `D(17/25||1/4) ≈ 0.40787 > 2/5` certified here); repairs: add
  `h >= L`, certify the KL constant, and restate the interface citation
  (the `8/3` as merged via sup5 is invalid — sup5 Lemma 5.2(1) is false,
  r2route audit `9584c38c` — but the assign-route conditional algebra
  stands, and the cap breaks it by `r_G >= 1-p0`, so the failure
  conclusion is unaffected). The `O(nL)` bound holds via the guard
  arithmetic (R-6). The source's finite `[C]` instance is not `R2_small`
  at the exact `tau` (R-2); genuine explicit instances are supplied here.
  Sec. 4.5 needs "`c > 1`", not "`c >= 1`" (R-1b).
* **Epistemic class.** Independent audit: proved analytic confirmation of
  the source's arguments in the text, plus exact finite computations in
  the companion verifier (279 checks); imports at their audited/repaired
  scopes as marked, with the R-5 caveat. No Lean, no general lower bound,
  no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; the word-RAM model; the trie of distinct windows `A_S` with
  the child order `A < C < G < T` (stated here per R-1); reads may be
  arbitrary length-`L` words; for the mass part, the read law and the
  conditional assign-route interface.
* **Evidence.** The audited note; [verify_506_r2_budget_audit.py](verify_506_r2_budget_audit.py)
  (279 exact checks); [r2-trie-506.md](r2-trie-506.md) (merged, repairs
  applied),
  [r2-assign-506.md](r2-assign-506.md) (repaired),
  [r2-nnsearch-506.md](r2-nnsearch-506.md) (merged),
  [r2-sup5-506.md](r2-sup5-506.md) / [r2-sup6-506.md](r2-sup6-506.md)
  (merged, with the R-5 caveat),
  `r2-route2-audit-506.md` at `9584c38c`
  (`origin/research/506-s50-r2routeaudit-20261213`, not merged).
* **Failed approaches.** None of the source's claims failed on
  recomputation. The audit's own first formulations of the `c = 1` charge
  and of the guard inequality needed care (the `L`-node path argument and
  the fourth-power `L <= n^3` form); both are recorded in Secs. 6–7. The
  one place the audit tried to reuse the source's evidence as-is — its
  block [C] — failed the exact-`tau` check; see R-2.
* **Recommended next packet.** Merge the source note with repairs R-1,
  R-1b, R-2, R-3, R-4, R-5, R-6 applied (text-only; no verdict changes);
  merge the r2route sup5-Lemma-5.2 repair before citing sup5's assignment;
  decide (1) on the residual `R2 \ (R2_small cup R2_d2)`; find an explicit
  (non-existence) family for Theorem 4.1 at all `L`; decide whether any cap
  meets the mass interface on all of `R2`; `(SUP')`, `(PSOUND)`, `X8'`.
* **Branch and commit.** `research/506-s50-budgetaudit-20261213`, based on
  `origin/research/506-s50-budget-20261213` (`64230855`); this note and
  `verify_506_r2_budget_audit.py` are committed on the branch (signed),
  not merged.
