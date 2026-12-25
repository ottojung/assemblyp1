# `B > L` near-twin contest residual (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-25, branch `research/506-s51-blgtcontest-20261225`, based on `origin/optimal-noisy` at `6b6c2dfa`. It records, in one place, the remaining `B > L` near-twin contest residual of the length-ordered / `B`-known tournament route, as scope-lock priority 6 asks for "B > L near-twin residual (lowest priority): precise statement and obstruction". No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

`B > L >= 2` is known; truths are `S in C_B` (primitive circular words of length `|S|` between `L` and `B` with singleton own-length `L`-spectrum fibre, i.e. members of `C_506(L)`). Reads are independent uniform-start cyclic `L`-windows seen through the exact `1/20` symmetric substitution channel; `q_g` is the read law of `g`. `N*(B, L, delta)` is the unrestricted minimax sample requirement over the class with length at most `B` (comparator may know `B`); `t = log2(1/delta) >= 3`; `k <= 16` raw-complete branches. `D_B` is the Bhattacharyya distance, `BC` the Bhattacharyya coefficient, `TV` total variation, `lambda = 14/15`. `C c_B = 5.716 x 10^9` at `C = 3 x 10^14` (`c_B = ln 2/(684 v5)`, `v5 = 45472/855`, [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §X5 / [tournament-bgl-506.md](tournament-bgl-506.md) §1). A near-twin of `S` is a word `g in C_B`, not a rotation of `S`, with `D_B(q_S, q_g) < kappa L/B^3`, `kappa = 18.08/(C c_B)` (`3.163 x 10^-9` at `C = 3 x 10^14`) [imported: tournament-bgl-506.md, Definition (near-twin)].

For a cross-length pair `S, g` with lengths `h, h' <= B`, write `g0 = gcd(h, h')`, `a = h/g0`, `b = h'/g0`, `lcm = lcm(h, h') = a b g0`; `p_w^{(n)}` is the level-`n` cyclic-window law of `w`; `k(S,g)` is the first differing level (least `n` with `p_S^{(n)} != p_g^{(n)}`); `J` is Lemma J's inclusion-minimal separating set, `m = |J|`, `d = diam(J)`, `N = L-d`; `f_* = lcm D_J`; `Gamma(S,g) = D_B(q_S,q_g) lcm^2`; and `beta(f_*)` is the background spread of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) §1. `G0 = 0.0111 C` (`3.33 x 10^12` at `C = 3 x 10^14`).

## 2. Settled part (imported)

### 2.1 Cheap phase settles every non-near-twin truth (`TOUR2_B`)

[imported: tournament-bgl-506.md, Theorem TOUR2; near-twin-narrow-506.md, Corollary 1] Under the promise `n >= C N*(B,L,delta)` (with the theorem's guard constant), `TOUR2_B` is correct with probability at least `1-delta` for every `S in C_B`. If `S` has no near-twin, then with probability at least `1-delta$ the cheap phase outputs `S` and the exact phase is not run; the whole run costs $O(k^2 nL)$ word operations. Same-length competitors are never near-twins: if $|g|=|S|=h<=B$ then $D_B(q_S,q_g) >= (98/225)/h^2 >= (98/225)/B^2 > kappa L/B^3$ (Lemma S / Corollary 1 of near-twin-narrow). Therefore the cheap phase settles every contest involving a truth that has no cross-length near-twin.

### 2.2 Time-capped worst-case form

[imported: near-twin-narrow-506.md, Corollary 3] `TOUR2'_B` (cheap phase plus exact phase aborted after $K nL$ word operations, else output $A^L$) costs $O(nL)$ in the worst case. For a truth without a near-twin it is correct with probability at least $1-delta$.

### 2.3 Short-read table route

[imported: near-twin-narrow-506.md, Theorem T] Under Guard T, $4^L (B+1) <= n$, $TOUR3_B$ is correct for every truth $S in C_B$ with probability at least $1-delta$ (at $n >= C N*$) and costs $O(nL)$ in the worst case. Under the promise with $C=3 x 10^14$, Guard T holds whenever $4^L L <= (9/4) C c_B B^3$, in particular for $L <= min(3000, 1.5 log2 B + 11)$.

## 3. The residual (precise obstruction)

Write $U_{B>L}(n,delta;B,L)$ for the $B>L$ near-twin contest residual: truths $S in C_B$ that are not resolved at sample size $n >= C N*(B,L,delta)$ and confidence $delta$ by the sufficient conditions recorded in §2 together with the fast menu of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) / [near-twin-residual-506.md](near-twin-residual-506.md) (cheap phase, $TOUR3_B$, Theorem G, and the aggregated/menu certificates of $TOUR5_B$).

**Proposition (B>L near-twin residual boundary).** [proved here by composition of imported audited statements] Fix $B > L >= 2$, $0 < delta <= 1/8$, $k <= 16$, and $n >= C N*(B,L,delta)$ in the $TOUR2_B$/$TOUR5_B$ regime. For every $S in C_B$:

(a) $S notin U_{B>L}(n,delta;B,L)$ if $S$ has no near-twin (cheap phase / $TOUR2'_B$).

(b) $S notin U_{B>L}(n,delta;B,L)$ if Guard T holds ($4^L (B+1) <= n$), in particular if $L <= min(3000, 1.5 log2 B + 11)$ under the promise at $C=3 x 10^14$ ($TOUR3_B$).

(c) Consequently, a necessary condition for $S in U_{B>L}(n,delta;B,L)$ is the conjunction
* $S$ has a cross-length near-twin $g in C_B$, $|g| != |S|$, $D_B(q_S,q_g) < kappa L/B^3$;
* $B L > (98/225)/kappa > 1.377 x 10^8$ and $lcm(|S|,|g|) > sqrt(98 B^3/(225 kappa L))$ (same-length exclusion and the $lcm$ lower bound);
* Guard T fails; under the promise this forces $4^L L > 1.286 x 10^10 B^3$, i.e. $L > 1.5 log2 B + 16.8 - 0.5 log2 L$;
* the pair $(S,g)$ is in the $TOUR5_B$ residual class (R1)-(R3): $Gamma(S,g) > G0 = 0.0111 C$ ($3.33 x 10^12$ at $C=3 x 10^{14}$), $L*lcm^2/B^4 > 5.5 x 10^8$, and every aggregated menu item fails its certificate (for $f_*$ this means $(1+beta(f_*))(L/N)(lcm/B^2)^2 > 2.1 x 10^7$ and $(1+beta(f_*))Gamma/N > 1.26 x 10^{11}$).

(d) (**Narrowed obstruction, imported from Theorem R of near-twin-residual-506.md.**) For every such residual pair $(S,g)$,
* $g0 = gcd(|S|,|g|) < sqrt(L/5.5 x 10^8)$, so $g0 = 1$ whenever $L < 2.2 x 10^9$;
* both length quotients $a=|S|/g0$, $b=|g|/g0$ exceed $sqrt(5.5 x 10^8 L) > 5.5 x 10^8$;
* the first differing level satisfies $k(S,g) <= g0$ (in particular different letter compositions when $g0=1$);
* Lemma J's separating set has diameter $k-1$ and $N = L-k+1 > L(1-2 x 10^{-9})$, so the "spanning separating set" branch of (R3) is impossible and the remaining obstruction is spread: $beta(f_*) > 2.1 x 10^7 g0^2 (1-2 x 10^{-9}) - 1 >= 2.09 x 10^7$ (and every product contrast also fails its certificate);
* all but at most $g0$ distinct $L$-windows of $S$ (and of $g$) carry $D != 0$.

(e) (**Route closed.**) No pair with equal level-$(L-1)$ window laws lies in this residual ($g0 >= L$ would contradict (R2), Corollary N1 of near-twin-residual-506.md). The explicit equal-$(L-1)$-law family $A^a (A^{L-2}C)^a$ vs $A^{a+1}(A^{L-2}C)^{a+1}$ is a genuine near-twin for large $a$ but has $Gamma <= 8.07 x 10^4 < G0$ for every $L$, hence is resolved (Proposition E / Corollary N1).

*Proof.* (a) is §2.1-2.2. (b) is §2.3. (c) collects §2.1, Corollary 2 / Theorem T / Guard-T condition of [near-twin-narrow-506.md](near-twin-narrow-506.md), and Theorem 5 / residual class (R1)-(R3) of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (with the combined dispatch of Theorem 5, repair R-UN-5). The $B L$ threshold uses $kappa = 18.08/(C c_B)=3.163 x 10^{-9}$ at $C=3 x 10^{14}$. (d) is Theorem R of [near-twin-residual-506.md](near-twin-residual-506.md), which uses Lemmas GCD/MH/K/GJ/DV and Corollary A of the uniform note. (e) is Corollary N1 and Proposition E of [near-twin-residual-506.md](near-twin-residual-506.md). QED.

## 4. Quantified boundary

The boundary is explicit (at $C=3 x 10^{14}$ unless stated):

- near-twin distance threshold: $D_B(q_S,q_g) < kappa L/B^3$, $\kappa = 3.163 x 10^{-9}$.
- same-length exclusion: $D_B >= (98/225)/B^2$ for $|g|=|S|<=B$ (never near-twin).
- existence/geometry threshold: $B L > (98/225)/kappa > 1.377 x 10^8$ and $lcm > sqrt(98 B^3/(225 kappa L))$.
- short-read settled region (Guard T): $L <= min(3000, 1.5 log2 B + 11)$ (and always testable by $4^L(B+1) <= n$).
- gain threshold (R1): $Gamma > G0 = 3.33 x 10^{12}$, hence $B L > G0/\kappa = 1.053 x 10^{21}$.
- $B^4/lcm$ threshold (R2): $L*lcm^2/B^4 > 5.5 x 10^8$.
- common-divisor / first-difference obstruction: $g0 < sqrt(L/5.5 x 10^8)$, $k(S,g) <= g0$.
- shift/spread obstruction: $N > L(1-2 x 10^{-9})$, $beta(f_*) > 2.1 x 10^7 g0^2 (1-2 x 10^{-9}) - 1$.

No residual pair is known. Known families (one-$C$ pairs; de Bruijn/Theorem P pairs; the explicit equal-$(L-1)$-law family) are resolved as pairs [imported: Corollary F' and Proposition E of near-twin-residual-506.md; Proposition F of uniform-near-twin-contest-506.md].

## 5. What this does not claim

- No claim that $U_{B>L}$ is empty, nor that any near-twin truth fails the full tournament.
- No closure of milestone 2 (list completeness on $C_506(L)$ remains open; B=L contest residual is separate).
- No claim about $B=L$ (see [bl-contest-residual-506.md](bl-contest-residual-506.md)).
- No new probabilistic/combinatorial closure argument; (c)-(e) are composition/contrapositive of imported audited statements plus arithmetic.
- The $O(n B L)$ cost of the exact fallback in $TOUR2_B$ and the open problem of an $O(nL)$ exact contest against a residual near-twin remain open (tournament-bgl-506.md §5; near-twin-narrow-506.md §4).

## 6. Evidence / verifier

The finite verifier [verify_506_blgt_contest_residual.py](verify_506_blgt_contest_residual.py) checks the arithmetic/finite claims used in the boundary:

- [A] constants $c_B$, $C c_B$, $\kappa$, $(98/225)/\kappa$, $G0$, $G0/\kappa$, and the $B L > 1.377 x 10^8$ / $1.053 x 10^{21}$ thresholds.
- [B] Guard-T arithmetic: $4^L L <= (9/4) C c_B B^3$ under $L <= min(3000, 1.5 log2 B + 11)$, and the failure form $L > 1.5 log2 B + 16.8 - 0.5 log2 L$.
- [C] Theorem R arithmetic: $g0 < sqrt(L/5.5e8)$ implies $g0=1$ for $L<2.2e9$; $N/L > 1-2e-9$; $beta(f_*)$ lower bound $2.1e7*g0^2(1-2e-9)-1 >= 2.09e7$; quotient lower bound $>5.5e8$.
- [D] Composition sanity: same-length $D_B$ lower bound vs near-twin threshold on small primitive words; cross-length $lcm$/gcd arithmetic on sampled length pairs.

Run: `python3 -I docs/research/verify_506_blgt_contest_residual.py` (prints `OK`). Mutation: `python3 -I docs/research/verify_506_blgt_contest_residual.py --mutate` (prints `MUTATION FAIL` and exits nonzero).

## References

- [tournament-bgl-506.md](tournament-bgl-506.md) (TOUR2_B, near-twin definition, Lemma M/R)
- [near-twin-narrow-506.md](near-twin-narrow-506.md) (same-length exclusion, Guard T / TOUR3_B, Corollaries 2-3)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (TOUR5_B, Theorem G, Corollary A, residual class R1-R3)
- [near-twin-residual-506.md](near-twin-residual-506.md) (Theorem R, Corollary N1, Proposition E)
- [cross-length-near-twin-506.md](cross-length-near-twin-506.md) (Lemma J, cross-length setup)
- [bl-contest-residual-506.md](bl-contest-residual-506.md) (B=L contest residual, analogous form)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock)
