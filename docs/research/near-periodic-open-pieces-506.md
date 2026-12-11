# Near-periodic $B = L$ open pieces: all-range promise completeness, the quotient ambiguity, and long periods (#506)

Status: **research note, session 49, 2026-12-11**, branch
`research/506-s49-npopen-20261211`, base `origin/optimal-noisy` at `6f9405f3`.
Independently audited in `near-periodic-open-pieces-audit-506.md` (`a3df080`):
(P-complete) by amplification PASS with repairs (take `u_0 = min(u, 15L-2)`;
the `m` convention is inconsistent); Lemma 3.1 PASS; Lemma 3.2 FAILS as stated
(needs `a != V_c` and conditioning on `V_c`); Proposition 3.2 PASS with exponent
`49/450`; the flat-score family FAILS as an (ALIGN) counterexample (its
reference has period 1); the quotient/lag and long-period obstructions PASS;
(ALIGN) and (NOBIAS) stay open, so `X10'` stays open.
Prepared by SubQ Savant 1.4 Free (managed agent identity, Subquadratic). No Lean,
no merge, no manuscript or slide change. This note works only on the $B=L$
branch ($h=L$) at exactly $\varepsilon=1/20$. It does not solve milestone 2,
does not discharge $X10'$ of the promise composition, and claims no general
lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly $\varepsilon=1/20$ symmetric substitution; primitive
circular singleton own-length $L$-spectrum fibre truths of unknown length
$h\ge L\ge2$; branching allowed; $n$ iid uniform-start oriented reads of
common length $L$; the estimator gets neither $h$ nor $B$; target
$N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$, $0<\delta\le1/8$; worst-case
word-RAM $O(nL)$ for $n\ge1$, including preprocessing and output).

Sources read and used, at their audited statements:
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md) (the
corrected Theorem F, Theorem B given $h^*$, Theorem C on $H_q$, and the
Definition-P verdicts);
[near-periodic-repair-506.md](near-periodic-repair-506.md) with
[near-periodic-repair-audit-506.md](near-periodic-repair-audit-506.md);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) with
[near-periodic-full-read-audit-506.md](near-periodic-full-read-audit-506.md)
(the residual identity and the quotient as cyclic correlation);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P and
Definition V; $X5$ items 1-4; the full-home-class condition);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (an example of a
proved $(P$-sound$)$ slice at $|S|=L$ for a different branch);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(only consulted; truths longer than $L$ are outside this packet);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (the sharp $B=L$
scale $10^{-8}L(t+\ln L)\le N^*(L,L,\delta)\le15000L(t+\ln L)$).

Companion bounded verifier:
[`verify_506_near_periodic_open_pieces.py`](verify_506_near_periodic_open_pieces.py)
(standard library only; exact integer and `Fraction` arithmetic except where a
line is labelled numeric). Recorded output is in section 6.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point, evidence only),
**imported** (proved in an accepted note), **open** (no proof), **conjecture**
(labelled, one-way).

## 0. Result and confirmation of the open list

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`M_ch = K^-1`, `t = log_2(1/delta)`, `u = ceil(max(3,t))` in Definition P,
`s = u + ln L`, `S` is a primitive circular DNA word of length `h = L`,
indices are in `Z_L`, and for `h | L` the folded word at `h` is the majority
word `V in Sigma^h` with defect multiplicities `r_{c,a}` (residue `c`, letter
`a`). `H_max = sqrt(L/ln L)`, `M_h = L/h`, and `H_q` is the existential home
class of the final audit §5.2: `S` admits a representation
`S_x = V_{x mod q}` off exactly one position, with `V` of minimal cyclic period
`q`, `q | L`, `2q <= L`, `q <= H_max`, `L >= 2000`.

**Confirmation of the list.** The three items are open exactly as stated in
the packet, with these corrections from the audits:

| Item | Status in [near-periodic-final-audit-506.md](near-periodic-final-audit-506.md) | Correction / addition |
|---|---|---|
| (i) quotient $\ge2$ over the true period | open; the branch declines when the selected total is $\ge2$ | The known work is $O(nL\log L)$ for exact all-lag pair counts; the *statistical* correctness of that route at $C=350$ is also unproved (§3 of the audit). $O(nL)$ is open. |
| (ii) long periods $p>H_{\max}$ | open; no exact seed reference, defect anchoring heuristic only | The seed-template failure is not merely a union-bound constant: for $p>H_{\max}$ the folded period $M_p = L/p$ is below $\sqrt{L\ln L}$, so the per-bin error of a seed template is constant order. |
| (iii) $(P$-complete$)$ as a Definition-P statement | **FAIL as stated**: proved only for $s\le16L-3$ | It is a valid Definition-P clause only after restricting the $u$ range, and after the $H_q$ definitional repair of the audit §5.2. This note closes the $u$ restriction (§2). |
| (iii) $(P$-sound$)$ outside $H_q$ for $|S|=L$ | open | Also missing: a specified $\mathrm{VERIFY}_u$ interface (audit §5.3). This note gives a reduction and proves the residual statement under an alignment condition (§3). |

The $L<2000$ and extreme-$s$ remainders of the final note are unchanged; $L<2000$
is not covered by the near-periodic branch.

**What this note proves.**

- **(P-complete) is closed for every integer $u\ge3$ on $H_q$** (with
  $L\ge2000$), by independent repetition and majority voting over rotation
  classes: $N_q = 3150\,L(u+\ln L)$ and $c_q = 3.15\times10^{11}$
  (Theorem 2.1). This removes the range restriction $s\le16L-3$; it does not
  extend the home class.
- **(P-sound) on $|S|=L$ is reduced** to two explicit statements, (ALIGN) and
  (NOBIAS), and proved under them (Proposition 3.2, with fixed congruent
  shifts). The residual statements are stated exactly; the family
  $S=A^{L-2}CG$ is shown to have a maximally flat expected score with no
  margin for (ALIGN) (Proposition 3.3).
- **The quotient ambiguity is an information-theoretic obstruction** for any
  decoder that sees only the folded profile: two distinct primitive truths with
  the same profile at a multiple $h^*=kp$, $k\ge2$ (Proposition 4.1), plus a
  lag-query lower bound for the natural query model (Proposition 4.3).
- **Long periods defeat the folding front end on an explicit family**: for
  $L=2000$, $p=500$, $r=1$, every $h\in H_{\rm div}$ gives folded total $5$, so
  the branch declines (Proposition 5.1).

Nothing here closes (i) or (ii) in $O(nL)$, and no general lower bound is
claimed.

## 1. Setting and notation

The read law is `Y_x = S_{x+R}` for uniform latent `R in Z_L`, then each
coordinate independently through `K`; `q_S(y) = (1/L) sum_r prod_i
K(S_{i+r}, y_i)`. At `h = L` every read is a full noisy rotation of the whole
circular truth. A word is *primitive* if it is not a power of a shorter word;
outputs are rotation classes `[S]`.

For a word `S in Sigma^L` and `h | L`, define the *fold* at `h`:
for each residue `c in Z_h`, the multiset `{S_{c+jh} : 0 <= j < M_h}`;
`V_c` is its majority letter (ties broken by a fixed letter order) and
`n_{c,a} = #{j : S_{c+jh} = a}`. The defect multiplicities are
`r_{c,a} = n_{c,a}` for `a != V_c` (and `r_{c,V_c} = 0` by this convention);
`r_c = sum_{a != V_c} r_{c,a}` and the *total* is `sum_{c,a} r_{c,a}`.

**Definition P and V** are as in
[composition3-promise-506.md](composition3-promise-506.md) §3.2. A
`VERIFY_u` used below is the *structural* verifier: it accepts
`C = (g, h^*, V, c_0, a)` iff `g` has length `L`, `h^* | L`, `h^* <= H_max`,
`V` has length `h^*` and minimal cyclic period exactly `h^*`, `c_0 < h^*`,
`a` is a letter, and `g_x = V_{x mod h^*}` for all `x` except `x = c_0`, where
`g_{c_0} = a != V_{c_0}`. It runs in `O(L) <= O(nL)` and accepts exactly the
one-defect certificates that `out_q` emits. Acceptance implies nothing about
the truth (Definition V assumes no soundness); soundness is the branch's
(P-sound) clause.

## 2. (P-complete) for every $u\ge3$ by amplification

### 2.1 Base branch

By [near-periodic-final-506.md](near-periodic-final-506.md) Theorem C (with
the repairs of its audit §§2, 4.4, 5.2), on `H_q` with `L >= 2000`, every
`B >= L`, and every integer `u >= 3` with `u + ln L <= 16L - 3`, the branch
`out_q` runs in `O(nL)` and returns a verified one-defect certificate for a
rotation of `S` with probability `>= 1 - 2^{-u}` at

```
N_base(u) = 350 L (u + ln L) <= c_base N*(B,L,2^{-u}),
c_base = 3.5 x 10^10,
```

using `N*(B,L,delta) >= N*(L,L,delta) >= 10^{-8} L(t + ln L)` (the sharp
`B=L` lower bound, imported) and monotonicity in `B`.

### 2.2 Amplification

Let `u >= 3`, put `u_0 = min(u, 16L - 3)` and `m = 3 ceil(u/u_0)`. Split the
first `m N_base(u_0)` reads into `m` disjoint blocks. Run the base branch on
each block, canonicalise each output to its lexicographically minimal rotation
(`O(L)` per block), and return the majority class; if no class has more than
`m/2` votes, return `ABSTAIN`. The branch knows `L` and `u`, hence `m`, and
uses only the reads.

### 2.3 Reads and work

**Lemma 2.1 (proved).** `m N_base(u_0) <= 3150 L (u + ln L)`.

*Proof.* If `u <= u_0` then `m = 1` and the claim is `350 <= 3150`. Else
`u > u_0 = 16L - 3`, so `u_0 <= u` and `ln L <= L <= u_0/16` (as `u_0 >= 16L-3`).
Then

```
m N_base(u_0) = 3 ceil(u/u_0) 350 L (u_0 + ln L)
             <= 1050 L (u/u_0 + 1)(u_0 + ln L)
              = 1050 L (u + u ln L/u_0 + u_0 + ln L)
             <= 1050 L (u + u/16 + u + u/16)
             <= 1050 L (3u) <= 3150 L (u + ln L).
```

∎

Work: `m` base runs cost `sum_i O(N_base(u_0) L) = O(m N_base(u_0) L) = O(nL)`
for `n >= m N_base(u_0)`; canonicalisation is `m O(L) = O(nL)`.

### 2.4 Error

Each run succeeds with probability at least `1 - 2^{-u_0}` (on `H_q`), and on
success returns `[S]`. The amplified branch errs only if more than `m/2` runs
fail, so with `eps = 2^{-u_0}` the error is at most
`Pr[Bin(m, eps) >= m/2] <= exp(-m D(1/2 || eps))`.

**Lemma 2.2 (proved).** `m D(1/2 || 2^{-u_0}) >= (u + 1) ln 2`.

*Proof.* `D(1/2 || eps) = (1/2) ln(1/(4 eps(1-eps))) >= (1/2) ln(1/(4 eps))`
for `eps <= 1/4`. With `eps = 2^{-u_0}`, this is `(u_0 - 2) ln 2 / 2`. Since
`m = 3 ceil(u/u_0) >= 3u/u_0` and `u_0 >= 16L - 3 >= 317`,
`m (u_0 - 2)/2 >= (3u/2)(1 - 2/u_0) >= 1.49 u >= u + 1` for `u >= 3`. ∎

Hence the error is at most `2^{-(u+1)} <= 2^{-u}`.

### 2.5 Theorem

**Theorem 2.1 (proved).** Let `L >= 2000`. On `H_q`, for every `B >= L`, every
integer `u >= 3` and every
`n >= N_q(u) = 3150 L (u + ln L)`, the amplified branch returns a
`VERIFY_u`-accepted certificate for a rotation of `S` with probability
`>= 1 - 2^{-u}`, in worst-case `O(nL)` word-RAM work. Since
`N_q(u) <= c_q N*(B,L,2^{-u})` with `c_q = 3150/10^{-8} = 3.15 x 10^{11}`,
this is exactly the (P-complete) clause of Definition P on `H_q`, for every
integer `u >= 3`.

*Proof.* Lemmas 2.1, 2.2, §2.3, and §2.1. ∎

**What is not closed.** The home class remains `H_q` with `L >= 2000`,
`q | L`, `2q <= L`, `q <= H_max`. The base branch for `L < 2000` is not
covered by this argument (the final note has no such branch), and the
statistical correctness of the base branch for extreme parameters is the
imported Theorem C range, now amplified. The interface `VERIFY_u` is the
structural verifier of §1; making it sound is item (P-sound), below.

## 3. (P-sound) on $|S| = L$

### 3.1 Alignment binning

Fix `h = h^* | L`, `h < L`, a reference `T in Sigma^h` of minimal cyclic period
`h`, and a truth `S in Sigma^L`. A consensus read is `Y = rotate(S, -r)` plus
noise for some `r in Z_L`; alignment chooses `s in Z_h` maximising
`score(s) = sum_x 1[Y_x = T_{x+s}]` (indices of `T` mod `h`). Write
`u = r + s`, `g_K(u) = sum_y K(S_y, T_{y+u})`, and
`n_{c,a}(u) = #{j : S_{c-u+jh} = a}`.

**Lemma 3.1 (proved).** `E[score(s)] = g_K(r+s)`, and `g_K(u+h) = g_K(u)`.
Hence the *expected* score maximisers form a union of classes modulo `h`,
independent of the read; the *empirical* maximiser `u_i = r_i + s_i` can
fluctuate around them with the read's noise. If all empirical maximisers of
the `N` consensus reads are congruent modulo `h` (event (ALIGN)), the bin of
the true position `y` in read `i` is `y + u_i mod h` with `u_i` one fixed
class.

*Proof.* Substitute `y = x - r`: `E 1[Y_x = T_{x+s}] = K(S_{x-r}, T_{x+s})`.
The period of `T` gives the second identity. ∎

### 3.2 Rounding and the conclusion under fixed, congruent shifts

For bin `c` and letter `a`, the algorithm forms
`X_{c,a} = C[c][a] - N M_h K(V_c,a)` where `C[c][a]` is the aligned count over
`N = 16 L s` reads and `V_c` is the majority letter (the algorithm's `V`).

**Lemma 3.2 (proved; fixed shifts).** If the shifts `u_1..u_N` are fixed in
advance (not selected using the same read letters), then for every `S`, `c`,
`a`,

```
E X_{c,a} = (14/15) N * (1/N) sum_i n_{c,a}(u_i).
```

*Proof.* For a fixed shift `u`, bin `c` contains the positions
`y = c - u + jh`. For each read and position `E 1[Y = a] = K(S_y,a)`, and
`K(S_y,a) = K(V_c,a) + (14/15) 1[S_y = a]` for `a != V_c`; summing gives
`M_h K(V_c,a) + (14/15) n_{c,a}(u)`. ∎

**Proposition 3.2 (proved; oracle shifts).** Let the shifts be fixed in
advance and suppose `u_i ≡ u^*` mod `h` for all `i`. Then with probability
`>= 1 - 2^{-u}` (for `L >= 2000`, `h <= H_max`, `s <= 16L`) the rounded total
equals `#{x : S_x != V_{x mod h}}`. If the total is `1`, then `S` is
`h`-periodic off exactly one position with `V` of minimal period `h`, so
`S in H_q` and the output is a rotation of `S`.

*Proof.* Lemma 3.2 with `n_{c,a}(u_i) = n_{c,a}` independent of `i`. Each
summand of `X_{c,a}` lies in `[-1, 1]`; there are `N M_h` independent
summands with variance at most `1`, and the threshold `(14/15)N/2` gives
Bernstein exponent at least
`(14/15)^2 N^2 / (8(N M_h + N/3)) >= 0.11 N/M_h = 1.76 h s`, exceeding
`u ln 2 + ln(12h)` (checked on the grid in section 6; numeric margins). The
rest is the definition of `H_q`. ∎

### 3.3 The two residual gaps and a family without (ALIGN)

The actual `out_q` selects `s_i` from the same read letters, so Proposition
3.2 does not apply directly. Two statements are missing:

**(ALIGN).** For every `L >= 2000`, primitive `S in Sigma^L`, `h | L`,
`h <= H_max`, reference `T` of minimal period `h`, and `N = 16 L s` consensus
reads, with probability `>= 1 - 2^{-u}` all empirical score maximisers
`u_i = r_i + s_i` are congruent modulo `h`.

**(NOBIAS).** The selection of `s_i` by `argmax` does not tilt the conditional
letter law by more than the `2^{-u}` error budget, i.e. the conditional
expectation of `X_{c,a}` given the selected shifts is within the Bernstein
threshold of the fixed-shift value of Lemma 3.2.

Theorem B of [near-periodic-final-506.md](near-periodic-final-506.md)
establishes both for near-periodic `S` (its alignment-fraction event). Outside
the near-periodic class neither is proved, and this is exactly what (P-sound)
on `|S| = L` needs.

**Proposition 3.3 (proved; failure of (ALIGN)).** Let `h | L`, `h >= 4`,
`M_h >= 8`, `S = A^{L-2} C G` with the `C` and `G` in two distinct residues
modulo `h`, and `T = A^h`. Then `T` has minimal period `h`, and
`g_K(u) = (L-2)(19/20) + 2/60` is independent of `u in Z_h`: every shift is an
expected-score maximiser, so (ALIGN) has no margin at all.

*Proof.* `T_{y+u} = A` for all `y`, and exactly two positions of `S` are not
`A`. ∎

Proposition 3.3 is the exact reason (ALIGN) is not automatic: a reference
that is blind to the rare letters gives a flat score. For `T = A^h` and
`S = A^{L-2}CG`, if the tie-breaking spreads the shifts uniformly, the
expected total before rounding is `2` (each rare letter contributes `1`), so
this family declines rather than mis-decodes; but the proof of (P-sound)
cannot use Lemma 3.1 on it. No wrong verified output is exhibited for `out_q`;
(P-sound) outside `H_q` remains **open**, not refuted.

## 4. (i) The quotient ambiguity

### 4.1 Indistinguishability

**Proposition 4.1 (proved).** Let `p | L`, `h^* = k p` with `k >= 2` and
`h^* | L`. Let `S` be `p`-periodic off a defect set `E` (letters arbitrary
different from the background), and let `S'` be obtained by moving one defect
`y in E` to `y + h^*` (same letter; `E' = (E \ {y}) union {y+h^*}`). Then the
fold of `S` at `h^*` and the fold of `S'` at `h^*` have the same `V` and the
same multiplicities `r_{c,a}`. If `|E| >= 2`, `S'` is generically not a
rotation of `S`.

*Proof.* `y` and `y+h^*` are congruent modulo `h^*`, so every residue class of
the fold has the same multiset of letters. For `|E| >= 2`, a rotation mapping
`S` to `S'` would have to preserve the circular difference multiset of `E`,
which changes when one point moves. ∎

**Explicit family (verified finite).** `L = 2000`, `p = 1`, `W = A`,
`E = {0, 500}` with letters `C` at `0` and `G` at `500`; `h^* = 2`. Then
`S` is `A` except `C` at `0` and `G` at `500`, and `S'` is `A` except `C` at
`2` and `G` at `500`. Both are primitive, both have `r = 2 <= M/4 = 500`, and
both have the same fold at `2`: `V = AA`, `r_{0,C} = r_{0,G} = 1`. The circular
distance multisets are `{500, 1500}` and `{498, 1502}`, so `[S] != [S']`. Any
decoder that sees only `(V, r_{c,a})` returns the same answer for both, hence
errs on one of them.

### 4.2 The lag-query obstruction

**Proposition 4.3 (proved; restricted model).** In the family above with
`h^* = 2` and defects `{0, d}`, `d` even, `2 <= d <= L-2`, all instances have
the same folded profile. A decoder that is allowed `q` exact lag queries
`Q_g(a,b) = #{x : S_x = a, S_{x+g} = b}` (adaptively chosen) succeeds on at
most `2q` of the `L/2 - 1` values of `d`; hence it fails on a uniform instance
with probability at least `1 - 2q/(L/2-1)`.

*Proof.* A lag query at `g` reveals only whether `d in {g, L-g}` (through the
pairs `(C,G)` and `(G,C)`); for every other `d` the answer vector is identical
(the verifier checks the exact partition). Adaptive queries also reveal only
whether the unknown `d` lies in the queried two-element set. ∎

An `O(nL)` algorithm can afford `O(1)` exact lag queries (each costs `Theta(nL)`
from the reads), so this rules out the lag-query route, not every conceivable
`O(nL)` algorithm. The all-lag route (exact convolution) costs
`O(nL log L)` and is the known upper bound.

**Exact open statement (Q).** For `L >= 2000`, `p | L`, `h^* = kp | L`,
`k >= 2`, and `S` primitive `p`-periodic off `r >= 2` defects with
`r <= M_p/4`, decode `[S]` from the reads in worst-case `O(nL)` word-RAM work
at `n >= C N*(L,L,delta)`. Known: `O(nL log L)` by all-lag convolution;
`O(nL)` open; the profile-only route is refuted by Proposition 4.1 and the
lag-query route by Proposition 4.3.

## 5. (ii) Long periods $p > H_{\max}$

**Proposition 5.1 (proved; explicit family).** `L = 2000`, `p = 500`,
`W = A^{499}C` (minimal period `500`), `S = W^4` with the letter at position
`0` changed to `G` (a defect; `r = 1 <= M/4 = 1`). Then `S` is primitive and
`p = 500 > H_max = sqrt(2000/ln 2000) = 16.22...`. For every `h | L`,
`h < L`, `h <= H_max` (i.e. `h in {1,2,4,5,8,10,16}`), the fold of `S` at `h`
has `V = A^h` and total `5`: the four `C`'s and the `G` are each in a bin whose
majority is `A`. Hence `out_q` declines at every candidate `h in H_div`, and no
`h` in the selection range is a multiple of `p`.

*Proof.* The four `C` positions are `499 + 500j`, and `M_h = 2000/h >= 125`;
each bin contains at most four of the five exceptional positions, so the
majority is `A`. Primitivity: a period `q | 2000` would need `q | 500` from the
`C` positions and `q ∤ 500` from `S_0 = G != A = S_500`, and `q | 2000`,
`q ∤ 500` forces `8 | q`, but `S_0 = G != A = S_8`; contradiction. ∎

The seed-template bound is also vacuous here: `M_p = 4`, so the per-bin error
of a folded seed is constant order (`1 - 1/gcd(p,h)`), not `e^{-c M_p}`.
The exact open statement is:

**Exact open statement (P).** For `L >= 2000`, `p | L`, `p > H_max`,
`r <= M_p/4`, decode `[S]` in worst-case `O(nL)` word-RAM work at
`n >= C N*(L,L,delta)`. Known: no method; the folding front end only tests
`h <= H_max`, and `p` is not a multiple of any such `h`.

## 6. Finite verifier

`python3 docs/research/verify_506_near_periodic_open_pieces.py` (standard
library only; exact integer and `Fraction` arithmetic except lines labelled
numeric). It checks the amplification read bound and the Chernoff inequality
on a grid of `L >= 2000` and `u` (including `u` below, at and far above
`16L-3`); the quotient family (`L = 2000`, identical folds, different rotation
classes, primitive); the lag-query partition on a small exact instance; the
long-period family (primitivity, `p > H_max`, folded total `5` at every
`h in H_div`); the alignment-score flatness of Proposition 3.3 on an exact
small word; the Bernstein exponent of Proposition 3.2; and the rounding
identity of Lemma 3.2 on exact words. Recorded output:

```
[ok] amplification: c_q = 3150/10^-8 = 3.15e11 exact: 315000000000
[ok] amplification: reads m*N_base(u0) <= 3150 L(u+ln L) and m(u0-2) >= 2(u+1) on the grid (numeric margins): largest reads ratio 0.6667
[ok] amplification: D(1/2||eps) >= (1/2)ln(1/(4eps)) at eps=2^-u0 (numeric; margin -ln(1-eps)/2 grows with u0)
[ok] quotient family: L=2000, S and S' primitive
[ok] quotient family: identical fold at h*=2 (V=AA, C=1, G=1)
[ok] quotient family: [S] != [S']
[ok] quotient family: difference supports disjoint
[ok] lag query at g separates exactly d in {g, L-g} and nothing else (g != 0); nothing at g=0, exact instance
[ok] long period: p=500 > H_max=sqrt(L/ln L) (numeric): H_max=16.221
[ok] long period: S primitive
[ok] long period: H_div = {1,2,4,5,8,10,16}: [1, 2, 4, 5, 8, 10, 16]
[ok] long period: folded total is 5 at every h in H_div: [5, 5, 5, 5, 5, 5, 5]
[ok] long period: r=1 <= M/4=1
[ok] flat score: g(u)=L-2 for every u (Proposition 3.3): [30, 30, 30, 30]
[ok] flat score: h>=4 and M_h>=8
[ok] (P-sound): Bernstein exponent 1.76 h s >= u ln2 + ln(12h) on the grid (numeric)
[ok] rounding: K(u,a)-K(V,a) = 14/15 on u=a, 0 else (a != V)
[ok] rounding: total = # positions differing from V (binary L=12, h=4, exhaustive)
[ok] rounding: total 1 implies exactly one differing position
OK: all near-periodic open-pieces checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the arguments above.

## 7. Limitations

- Only (P-complete) is closed, and only on `H_q` with `L >= 2000`.
- (P-sound) is proved only under (ALIGN); no wrong verified output is
  exhibited, so the general clause is open, not refuted.
- The quotient and long-period results are obstructions and exact open
  statements, not lower bounds on general word-RAM algorithms.
- Constants are explicit but crude (`c_q = 3.15 x 10^{11}`); small `L` and
  extreme `s` are outside the imported base range.
- No length selector, no `B > L` statement, no milestone completion, no Lean.

## 8. Ledger

- **Question.** For `|S| = L` at exactly `eps = 1/20`, close as many of
  (i) the quotient `>= 2` step, (ii) long periods `p > H_max`, (iii)
  (P-complete) as a Definition-P statement and (P-sound) outside the home
  class, in `O(nL)` at `n >= C_0 N*(L,L,delta)` with explicit constants, or
  give the explicit family defeating the method and the exact open statement.
- **Result.** (iii-a) closed: (P-complete) for all `u >= 3` on `H_q` by
  amplification, `N_q = 3150 L(u+ln L)`, `c_q = 3.15 x 10^{11}` (Theorem 2.1).
  (iii-b) reduced to (ALIGN) and (NOBIAS), with Proposition 3.2 proved under
  fixed congruent shifts; (ALIGN) has no margin for the flat-score family of
  Proposition 3.3, and (P-sound) stays open.
  (i) not closed: profile indistinguishability (Proposition 4.1), explicit
  family, lag-query obstruction (Proposition 4.3), exact open statement (Q).
  (ii) not closed: explicit `L=2000`, `p=500`, `r=1` family with folded total
  `5` at every `h in H_div` (Proposition 5.1), exact open statement (P).
- **Epistemic class.** Analytical research note with exact finite
  verification. Theorem 2.1, Proposition 3.2, Lemmas 2.1, 2.2, 3.1, 3.2 and
  Propositions 3.3, 4.1, 4.3, 5.1 are proved here; the sharp lower bound and
  the base branch are imported from audited notes; the examples are verified
  finite computations.
- **Assumptions.** Exactly `eps = 1/20` symmetric substitution; primitive
  circular truth; `h = B = L`; common read length `L`; `n` iid uniform-start
  oriented reads; word-RAM with `Omega(log n)`-bit words; `L >= 2000` for the
  near-periodic branch; `p | L`, `2p <= L`, `r <= M/4`, `p <= H_max` for
  `H_q`.
- **Evidence.** Proofs in sections 2-5; verifier output in section 6.
- **Failed approaches.** A direct extension of the base branch beyond
  `s = 16L-3` without amplification (the `K^2 <= N_fold` work bound fails);
  decoding the quotient from the folded profile alone (refuted by
  Proposition 4.1); a seed-based reference for `p > H_max` (Proposition 5.1);
  proving (ALIGN) from the top-frequency gate (Proposition 3.3 is a flat-score
  obstruction).
- **Recommended next packet.** (i) prove or refute (ALIGN) for `out_q` on
  `|S| = L`, or exhibit a wrong verified output at a scaled-down `L`; (ii) an
  `O(nL)` quotient step or a word-RAM lower bound for all-lag correlation;
  (iii) a non-seed reference method for `p > H_max`.
- **Branch and commit.** `research/506-s49-npopen-20261211`; the commit
  containing this note and the verifier is shown by `git log -1` on the
  branch.
