# LO-P over finite read spaces: Markov + union bound (#506, milestone 3 support)

Status: research note (small exact lemma packet, HANDOVER priority 7). Not a
milestone-2/3 completion claim. Written against `origin/optimal-noisy`. Scope
lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

This note states one theorem: the length-ordered tournament's LO-P error
bound, lifted to **finite read spaces**, obtained by combining two already
kernel-checked Lean pieces

- the Markov likelihood-ratio lemma `AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi`
  ([lean-506-lr-markov-506.md](lean-506-lr-markov-506.md)), and
- the finite union-bound shell `AssemblyP1.LengthOrderedErrorBound.error_le_sum`
  ([lean-506-lo-error-bound-506.md](lean-506-lo-error-bound-506.md)),

with the Chernoff/completeness side (Lemma 2(b),(c) of
[length-ordered-tournament-506.md](length-ordered-tournament-506.md)) supplying the
per-rival completeness masses. The constants are the ones of Theorem LO-P
there; nothing here changes them. Epistemic class: [proved] at note level from
the cited audited lemmas; the finite instantiation is a statement to be
kernel-checked in a later packet, not a completed Lean proof.

## 1. Finite read-space setting

Let `Omega` be a finite set (the single-read outcome space). A read law is a
function `q : Omega -> R` with `q(omega) >= 0` and `sum_omega q(omega) <= 1`
(exactly `1` for a true law). For a genome (word) `g` we write `q_g` for its
read law and `|g|` for its length.

Fix `delta in (0, 1/8]`, `t = log2(1/delta) >= 3`, `s = ceil(t)`,
`Q = 2^(s+10)`. Fix `m >= 1` second-half reads. Let the truth be `S` with read
law `p = q_S` (a pmf, `sum p = 1`). Let `G` be the finite candidate set
produced from the first half, with `S in G`, one representative per rotation
class, and at most `k` candidates in total (`k <= 16`), including `S`'s
class, hence at most `k - 1` candidates other than `S`'s class. Lengths are
`len : G -> Nat`.

For a sample `y = (Y_1,...,Y_m) in Omega^m`, define the relation
`g' -> g` ("`g'` strongly beats `g`") for `|g'| >= |g|`, `g' != g` by

```
prod_{r=1}^m q_{g'}(Y_r)  >=  Q * prod_{r=1}^m q_g(Y_r).
```

This is exactly the exact-likelihood contest of `LOTOUR` step 3 with
threshold `Q`. The rule outputs the shortest `g in G` with no `g' -> g`.

Define the Bhattacharyya coefficient and distance between two laws:

```
BC(p, q) = sum_omega sqrt(p(omega) q(omega)),    D_B(p,q) = -ln BC(p,q).
```

## 2. The two per-rival mass bounds (finite form)

**Soundness (Markov).** For every rival `g' in G` with `|g'| >= |S|` and
`g'` not rotation-equivalent to `S`,

```
Pr_{Y ~ p^m}[ g' -> S ]  <=  1 / Q.                                    (M)
```

*Proof (finite).* Apply the finite Markov inequality to the product space
`Omega^m`: take `p = q_S^m` (mass `1`) and `q = q_{g'}^m` (mass
`(sum q_{g'})^m <= 1`). The set `{Y : Q prod p(Y_r) <= prod q_{g'}(Y_r)}`
has `p^m`-mass at most `1/Q`, because `sum q_{g'} <= 1`. This is the
single-read bound `lr_markov` (`AssemblyP1.LikelihoodRatioMarkov`) lifted to
`m` reads; the kernel-checked `lr_markov_pi` assumes `sum q = 1`, so the
instantiation packet must bridge the sub-pmf case (repair R-MU-2). This
holds for a rival of any length, including non-members and multiples; no
class membership is needed. ∎

Since `s = ceil(t)`, `1/Q = 2^{-(s+10)} <= 2^{-(t+10)} = delta/1024`. Hence
`(M) <= delta/1024` per rival.

**Completeness (Chernoff).** For every rival `g in G` with `|g| <= |S|` and
`g` not rotation-equivalent to `S`,

```
Pr_{Y ~ p^m}[ not (S -> g) ]  <=  sqrt(Q) * BC(p, q_g)^m
                              =  exp( (ln Q)/2 - m D_B(p, q_g) ).        (C)
```

*Proof (finite).* `not (S -> g)` means `prod q_S(Y_r) < Q prod q_g(Y_r)`,
i.e. `Lambda_m(S,g) < ln Q` where `Lambda_m = sum_r ln(q_S/q_g)(Y_r)`.
Lemma 2(b) of [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
gives `Pr[Lambda_m <= a] <= e^{a/2} BC^m` with `a = ln Q`. ∎

## 3. The union bound (finite form)

The bad event for the second half is

```
B = { Y : (exists g' long, g' -> S)  or  (exists g short non-equiv, not S -> g) }.
```

`error_le_sum` (finite, nonnegative weights `w` on `Omega^m`) gives

```
w(B)  <=  sum_{g' : |g'|>=|S|, g' not equiv S}  w({g' -> S})
       +  sum_{g : |g|<=|S|, g not equiv S}      w({not S -> g}).       (U)
```

Taking `w = p^m` (total mass 1) and applying (M),(C) to each term:

```
Pr_{Y ~ p^m}[B]  <=  (k-1)/Q  +  sum_{g short} sqrt(Q) BC(p,q_g)^m.   (UB)
```

## 4. Theorem LO-P (finite read spaces)

**Theorem.** Let `delta in (0,1/8]`, `t = log2(1/delta) >= 3`,
`s = ceil(t)`, `Q = 2^(s+10)`. Let `S in C_506(L)` with `h = |S| >= L`,
`B >= h`, and assume the first-half raw-completeness event `E = {S in G}`
holds with probability at least `1 - delta/2` (this is the standard first-half
argument of Theorem LO-P, unchanged; it needs `n_1 >= c_{q*} N*(h,L,2^-u)`).

Let `m = n_2 = n - n_1`. Assume for every short rival `g` (i.e. `g in G`,
`|g| <= h`, not a rotation of `S`) that

```
sqrt(Q) * BC(q_S, q_g)^m  <=  delta / (8 k).                         (Hc)
```

Then, conditional on `E`,

```
Pr_{Y ~ q_S^m}[ B ]  <=  (k-1) delta / 1024  +  (k-1) delta / (8 k)
                      <  delta / 4.                                   (LO-P-fin)
```

Consequently `LOTOUR` (exact phase included) outputs a rotation of `S` with
probability at least `1 - delta`, provided

```
n >= max( 18 c N*(B, L, delta) + 1,  72 N*(B, L, delta) ),           (N)
```

where `c = max_q c_q` over the raw-complete branches, and the `72` comes
from `m >= n/2 >= 36 N*(B,L,delta)` together with (Hc) and Lemma 2(c) of
[length-ordered-tournament-506.md](length-ordered-tournament-506.md)
(`N*(h,L,delta) <= N*(B,L,delta)` and the `D_B` lower bound), whose
arithmetic is checked by the verifier (block [E]/[F]).

*Proof idea.* (i) First half: raw completeness at `B := h` (no `B`-filter
needed) gives `S in G` with probability `>= 1 - delta/2`. (ii) Second half:
define `B` as above. By (U) its mass is bounded by the sum of per-rival
masses. Soundness terms are (M) `<= delta/1024` each; completeness terms are
(C) and are `<= delta/(8k)` each by (Hc). With at most `k-1` rivals on each
side, the total is `< delta/4` (block [D]/[G] of the verifier). (iii) On `E`
and the complement of `B`, Lemma 1 of
[length-ordered-tournament-506.md](length-ordered-tournament-506.md) gives that
the shortest unbeaten candidate is a rotation of `S`. First-half and
second-half failures add to at most `3 delta / 4 < delta`. ∎

The sufficient condition (Hc) is the concrete inequality

```
(s+10) (ln 2)/2  +  ln(8k)  +  t (ln 2)  <=  m D_B(q_S, q_g),        (Hc')
```

with `m >= 36 N*(B,L,delta)` and, via Lemma 2(c), `m D_B >= 72 (t-2)(ln 2)/4`
when `n` satisfies (N). The verifier checks the resulting constant inequality
`4*((ceil(t)+10)/2 + log2(8k) + t)/(t-2) <= 72` (claimed supremum `68.0` as
`t -> 3+`, value `66.0` at `t = 3`).

## 5. What this note does not claim

- It is not a Lean proof and does not modify any Lean module. The instantiation
  of `lr_markov_pi` and `error_le_sum` with the noisy read model
  (`tupleLikelihood`, `IsPmf`) is a later packet (see the recommended next
  packet of [lean-506-lr-markov-506.md](lean-506-lr-markov-506.md)).
- It does not claim milestone 2 or milestone 3 completion. Theorem LO-P at
  note level was already proved in
  [length-ordered-tournament-506.md](length-ordered-tournament-506.md); this
  note only restates its Markov+union core in finite read-space vocabulary so
  that the two kernel-checked pieces can be connected.
- It does not claim the fast (`O(nL)`) version; that is Theorem LO-F in the
  cited note, with its residual and admissibility conditions unchanged.
- No `axiom`, `sorry` or `admit` is introduced (none is touched).

## 6. Verifier

[verify_506_lo_p_markov_union.py](verify_506_lo_p_markov_union.py)
(standard library, `python3`, about 1 s) prints `OK: 1673 checks passed`:

- **[A]** Finite Markov inequality (single-read and 2-read product form) on
  random finite `Omega`, `p`, `q` with `sum q <= 1`, for several `Q`.
- **[B]** Finite union bound on random weights and events.
- **[C]** `1/Q <= delta/1024` for `t in [3, 60)`.
- **[D]** Second-half budget `(k-1)(1/1024 + 1/(8k)) < 1/4` for `k <= 16`.
- **[E]** Exact-phase constant, including the claimed supremum `68.0` at
  `t -> 3+` and value `66.0` at `t = 3`.
- **[F]** Completeness inequality for `t in [3, 60)`.
- **[G]** Combined second-half failure `< delta/4` for `t = 3..10`, `k = 16`.

`--mutate` replaces seven claims by false stronger variants (Markov
`1/(2Q)`; union bound halved; `delta/2048`; budget `1/8`; constant `60`;
completeness with `16(t-2)`; combined `delta/8`) and fails in every block.

## Ledger

- **Question:** State the LO-P theorem over finite read spaces as the
  combination of the Markov likelihood-ratio lemma (`lr_markov_pi`) with the
  finite union bound (`error_le_sum`), plus the Chernoff completeness side,
  with exact constants, as a milestone-3 support packet.
- **Result:** Theorem LO-P (finite) in §4, with per-rival bounds (M),(C),
  union bound (U),(UB), constants `Q = 2^(ceil(t)+10)`, soundness
  `<= delta/1024`, completeness target `delta/(8k)`, second-half budget
  `< delta/4`, and sample size (N). No Lean module changed; no milestone
  completion claimed.
- **Epistemic class:** [proved] at note level from the cited audited lemmas
  (Lemma 2(a),(b),(c), Lemma 1, Theorem LO-P of
  [length-ordered-tournament-506.md](length-ordered-tournament-506.md));
  [numerical] the constant checks in the verifier; the finite instantiation as
  a kernel-checked Lean theorem remains future work.
- **Assumptions:** finite sample space; read laws nonnegative with mass `<= 1`
  (true law mass `1`); `delta in (0,1/8]`; `k <= 16`; first-half
  raw-completeness as in Theorem LO-P; (Hc) for each short rival.
- **Evidence:** [verify_506_lo_p_markov_union.py](verify_506_lo_p_markov_union.py)
  (`OK: 1673 checks passed`; `--mutate` fails); cited notes and their
  verifiers; `python3 scripts/check-research-docs.py` passes.
- **Failed approaches:** None new; this packet only restates. (The proposal's
  naive Markov step for fast contests is already recorded as failed in
  [length-ordered-tournament-506.md](length-ordered-tournament-506.md).)
- **Recommended next packet:** Instantiate `lr_markov_pi` and `error_le_sum`
  with the project read-law types (`tupleLikelihood`/`IsPmf` and the noisy
  read law) to obtain a kernel-checked `LO-P` finite theorem; then Lemma PC
  (periodic window counts) as a combinatorics-on-words lemma.
- **Branch/commit:** `research/506-s51-markovunion-20261225`.