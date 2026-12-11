# Pinning the letter law at the honest scale B^4 t/L (#506)

Status: **partial analytical result, independently audited** in
`session49-decoder-pinning-audit-506.md` (covariance identity, block variance
and block pair-window pinning at `O(B^4 t/L)` pass; the Cramer-Rao floor for
arbitrary letter-only estimators and the survivor converse fail as printed,
see the audit's section 6), session 49, branch
`research/506-s49-pinning-20261211`. This note starts from the session-49
N* notes and their independent audit (branches
`research/506-s49-nstar2-20261211` at `ceeb21a` and
`research/506-s49-nsaudit-20261211` at `855561a`, not on `main`), and from
the accepted notes on `main` listed below. It contains no Lean
formalization, no manuscript claim, and no claim that milestone 2 is
complete. The scope is the lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly
epsilon = 1/20 symmetric substitution, primitive circular singleton
own-length L-spectrum fibre truths of unknown length h with
L <= h <= B, branching allowed, n iid uniform-start oriented reads of
common length L, the estimator receives neither h nor B, target
N_A <= C N*(B,L,delta) uniformly in B >= L and 0 < delta <= 1/8, with
worst-case word-RAM O(nL) for n >= 1 including preprocessing and output.
No other noise rate is considered.

The question of this packet: can the frequency pre-filter of the N* notes
pin pi = c/h, or the candidate length set, from O(B^4 t/L) reads and
O(nL) work, or does the audit's L-loss survive? The result below is a
split answer: the letter-frequency route is confirmed to lose a factor
sqrt(L), but the block-word family that witnesses that loss admits a
window/pair estimator that pins the length and pi exactly at B^4 t/L.
Hence the block family is **not** an impossibility witness for general
estimators, and the uniform structural pinning remains open.

## 1. Setting and notation

Let S : Z_h -> DNA be the truth, h in [L,B], pi_a = c_a/h the letter
law, and q_S = K^{tensor L} p_S the read law, where p_S(w) is the
uniform-start L-window distribution and K is the 5% channel
K(a,a) = 19/20, K(a,b) = 1/60 for a != b. Write lambda = 14/15, so
K = lambda I + (1/60) 1 1^T, and M = K^{-1} has diagonal 59/56 and
off-diagonal -1/56, with l_inf operator norm ||M||_{inf->inf} = 62/56.

A read at start x has letters Y_j = noisy S_{x+j}, j = 0..L-1. Put

    g_a(x) = (1/L) sum_{j=0}^{L-1} 1[S_{x+j} = a],      (clean per-read frequency)
    f_a(Y) = (1/L) sum_{j=0}^{L-1} 1[Y_j = a].           (noisy per-read frequency)

Then E_x g_a(x) = pi_a and E f_a = (K pi)_a. The letter-frequency
estimator of the notes is pi_hat = M f_bar with f_bar the average of f
over the n reads. Its error is what the audit measured.

## 2. The exact per-read covariance and the autocorrelation budget

For a circular word S of length h define the circular autocovariance of
letter indicators

    gamma_ab(d) = (1/h) sum_{x in Z_h} (1[S_x=a]-pi_a)(1[S_{x+d}=b]-pi_b),
    d in Z_h.

### Lemma 2.1 (per-read covariance)

For every circular S, every L <= h and all letters a,b,

    Cov_x(g_a(x), g_b(x))
      = (1/L^2) sum_{d=-(L-1)}^{L-1} (L-|d|) gamma_ab(d)  =:  Gamma_ab(S)/L.

**Proof.** Expand E_x[g_a g_b] = (1/L^2) sum_{j,k} (1/h) sum_x
1[S_{x+j}=a] 1[S_{x+k}=b]. With d = k-j,
(1/h) sum_x 1[S_x=a]1[S_{x+d}=b] = pi_a pi_b + gamma_ab(d), and exactly
L-|d| pairs (j,k) have k-j = d. Subtract pi_a pi_b. []

Write V_S = max_a Gamma_aa(S)/L for the largest per-read letter variance.
By Lemma 2.1, V_S = (1/L) max_a sum_d (1-|d|/L) gamma_aa(d).

### Lemma 2.2 (the autocorrelation changes sign)

For every S and a, sum_{d in Z_h} gamma_aa(d) = 0.

**Proof.** sum_d gamma_aa(d) = (1/h) sum_x (1[S_x=a]-pi_a) sum_d
(1[S_{x+d}=a]-pi_a) = (1/h) sum_x (1[S_x=a]-pi_a)(h pi_a - h pi_a) = 0.
[]

So the windowed sum defining V_S is a difference between positive
short-lag mass and negative long-lag mass; it is not controlled by
gamma(0) alone. It is at most 1/4 (each |gamma| <= 1/4), so
Lambda(S) = V_S L <= L/4.

### Lemma 2.3 (noisy per-read covariance)

At exactly 5% noise, with Sigma_K = diag(K pi) - (K pi)(K pi)^T,

    Cov(f_a, f_b) = lambda^2 Cov(g_a, g_b)
                    + (1/L) ( Sigma_K(a,b) - lambda^2 gamma_ab(0) ).

**Proof.** Expand Cov(f_a,f_b) = (1/L^2) sum_{j,k} Cov(1[Y_j=a],1[Y_k=b]).
For j != k the noise coordinates are independent given the start, and
E[1[Y_j=a] | x] = (K pi)_a + lambda (1[S_{x+j}=a]-pi_a), so the covariance
is lambda^2 gamma_ab(k-j). For j = k it is
delta_ab (K pi)_a - E_x[K(a|S_x)K(b|S_x)] = Sigma_K(a,b) - lambda^2 gamma_ab(0).
There are L diagonal pairs. []

### Corollary 2.4 (letter route)

With n reads, probability at least 1-2^-t, and u = sqrt((t+5) ln2/(2n)),

    |pi_hat - pi|_inf <= (62/56) u.

At n = C B^4 t/L this is

    (62/56) sqrt( ((t+5)/t) ln2 L/(2C) ) / B^2.

The integer step of the pre-filter needs |pi_hat - pi|_inf < 1/(2B^2)
(this is what forces c' h = c h'; the constant 1/100 in the notes is
slack). The bound is below 1/(2B^2) whenever
L <= 0.59 C t/(t+5); in particular for L <= 0.2 C, independent of t
(with C = 16, L <= 3 at t = 3 and L <= 9 for large t). It fails for
large L because of the sqrt(L) factor; the worst case is attained on
block words (Section 3).

Using the variance of Lemma 2.3 instead of Hoeffding (Bernstein) replaces
L in the threshold by the autocorrelation budget: the bound is below
1/(2B^2) whenever Lambda(S) := V_S L is at most an absolute constant
times C. In particular every truth with summable autocorrelation
(sum_d |gamma_aa(d)| <= G, so V_S <= G/L) is pinned at the target scale
for an absolute C depending on G.

**Proof.** f_bar is an average of n iid [0,1]-valued vectors, so
Hoeffding gives P(|f_bar_a - (K pi)_a| >= u) <= 2 e^{-2nu^2}; a union
over four letters with u as above gives failure at most 2^-t. Then apply
M. The Bernstein refinement uses the per-read variance
Cov(f)_{aa} <= lambda^2 V_S + 0.08/L from Lemma 2.3. []

Corollary 2.4 is a *sufficient* condition for the pre-filter's exact
proportionality. It is not a lower bound, and Section 3 shows that a
block truth violates it for L large while still being pinnable by other
means.

## 3. Block words: the letter route loses sqrt(L), a window route pins

Fix 2 <= L <= a, h-a, and let S = A^a C^{h-a} on the circle of length h
(letters A, C, blocks of length a and h-a).

### Lemma 3.1 (exact window law)

The clean length-L window distribution of S is

    p(A^L) = (a-L+1)/h,        p(C^L) = (h-a-L+1)/h,
    p(A^j C^{L-j}) = p(C^j A^{L-j}) = 1/h,   1 <= j <= L-1.

**Proof.** Count starts. A^L occurs iff the start lies in the first
a-L+1 positions of the A block; A^j C^{L-j} (j < L) occurs at exactly
the start j positions before the A|C boundary; symmetric for C. The
total is a-L+1 + h-a-L+1 + 2(L-1) = h. []

### Proposition 3.2 (the letter route on block words)

For a = h/2 and L <= h/2,

    Gamma_AA(S) = L^2 ( 1/4 - (L^2-1)/(3Lh) ),   hence V_S = 1/4 - (L^2-1)/(3Lh),

which is at least 1/6 for h >= 4L. At n = B^4 t/L the letter-frequency
error is therefore Theta(sqrt(L)/(B^2 sqrt t)): its ratio to 1/(2B^2) is
about 0.9 sqrt(L/t) and its ratio to 1/(100 B^2) about 44 sqrt(L/t), so
it misses both for L large compared with t.

Moreover, for any estimator of pi that is a function only of the n iid
per-read frequency vectors f^(1),...,f^(n), the Cramer-Rao bound is

    Cov(pi_hat) >= (1/n) M Cov(f) M^T,

and [M Cov(f) M^T]_AA/n exceeds 1/(4B^4) from L = 4 onward at t = 3,
growing like L/B^4 (finite exact computation, Section 6).

**Proof.** gamma_AA(d) = max(h/2-|d|,0)/h - 1/4 = 1/4 - |d|/h for
|d| <= L-1 <= h/2. Sum with the triangular weights:
(1/L^2) sum_d (L-|d|)(1/4-|d|/h)
= 1/4 - (2/h)(1/L^2) sum_{d=1}^{L-1}(L-d)d
= 1/4 - (L^2-1)/(3Lh).
The CR bound is the usual one for a smooth function K pi of the
parameter pi with iid observations f. []

So the block word is exactly the family in which the audit's L-loss
appears, and it is a promised truth (primitive, singleton own-length
L-spectrum fibre for a,h-a >= L: the spectrum determines the two block
lengths from the all-A/all-C multiplicities and the boundary windows).

### Theorem 3.3 (a pair-window estimator pins block words at B^4 t/L)

There is an absolute constant C (C = 16 suffices) with the following
property. Let L >= 2, B >= L, t >= 3, h <= B, a >= L, h-a >= L, and
n >= C B^4 t/L. From n reads, the estimator that counts

    N_AC = #{i : (Y^i_0, Y^i_{L-1}) = (A,C)},
    N_AA = #{i : (Y^i_0, Y^i_{L-1}) = (A,A)}

and outputs

    h_hat = round( c1 (L-1) / (N_AC/n - gamma) ),
    a_hat = round( h_hat/(alpha-beta) * [ N_AA/n - beta - (L-1)(2gamma-alpha-beta)/h_hat ] ),

where alpha = (19/20)^2, beta = (1/60)^2, gamma = (19/20)(1/60),
c1 = alpha+beta-2gamma = 0.8711..., satisfies

    P( (h_hat, a_hat) = (h,a) ) >= 1 - 2^-t.

Consequently pi = (a/h, 0, (h-a)/h, 0) is pinned exactly at the target
scale, with O(nL) work.

**Proof.** Put d = L-1 and let q_AC(d), q_AA(d) be the observed pair
probabilities. From Lemma 3.1 (both boundaries), the clean pair
probabilities at offset d are p_AA = (a-d)/h, p_CC = (h-a-d)/h,
p_AC = p_CA = d/h. Summing over the clean pair through K x K,

    q_AC(d) = gamma + c1 d/h,
    q_AA(d) = beta + (alpha-beta) a/h + d(2gamma-alpha-beta)/h.

Both were checked exactly on small cases (Section 6). Hoeffding for the
two Bernoulli indicators, with u = sqrt((t+2) ln2 / (2n)), gives
simultaneous errors at most u with probability at least 1-2^-t. On that
event

    |h_hat - h| <= h u / (D - u) < 1/2,   D = c1 (L-1)/h,
    |a_hat - a| <= h u/(alpha-beta) <= B u/(alpha-beta) < 1/2,

using n >= 16 B^4 t/L, u < D/2 and L <= B; the numerical constants are
checked for 2 <= L <= 2000, 3 <= t <= 40 and several B in Section 6
(worst values 0.36 and 0.15). Rounding gives (h_hat,a_hat) = (h,a). []

### Consequence: the block family is not an impossibility witness

The audit's block-word computation correctly refutes the letter-frequency
estimator, and Proposition 3.2 extends it to every estimator that only
sees per-read letter frequencies. But Theorem 3.3 pins the same block
truths exactly at n = O(B^4 t/L) using pairs of positions inside a read.
Hence no impossibility statement of the form "(b): pinning fails on an
explicit block-word family" can hold for general estimators. The L-loss
is a property of the letter route, not of the problem.

## 4. What holds uniformly at B^4 t/L

### 4.1 The exact survivor set of the integer step

Let e be any l_inf error bound for pi_hat and put K = 2 e B^2. For a
truth with composition c and h = |c|, define

    z(h') = min { ||c' h - c h'||_inf : c' in Z^4, sum c' = h' }
          = z(h' mod h).

Also z(h') >= h * dist(h' c/h, Z^4)_inf; the two differ only by the
integrality constraint sum c' = h'. Writing h' = q h + r shows
z(h') = z(r), because c' h - c h' = h(c' - q c) - c r.

**Proposition 4.1 (the weaker filter).**

1. Every h' consistent with pi_hat satisfies z(h') <= K; conversely a
   candidate with z(h') <= K is consistent whenever h h' >= 2 B^2.
2. z(h') = 0 iff d = h/gcd(c) divides h'. In particular all multiples of
   d survive, and if K < 1 the survivors are exactly the multiples of d.
3. If z(h') > 0 then gcd(h',h) <= z(h') <= K.

**Proof.** (1) is the triangle inequality times h h'. (2): z(h') = 0 iff
h | h' c_a for all a; dividing by g = gcd(c) and using gcd(c/g) = 1
(Gauss) gives h/g = d divides h'. (3): for r = h' mod h, the coordinates
of r c/h have denominator dividing h/gcd(r,h), so each error is a
multiple of gcd(r,h)/h; if one is nonzero then z(r) is a positive
multiple of gcd(r,h). []

At the target with Corollary 2.4, K = O(sqrt(L/C)) (the t-dependent
form is K = 2 (62/56) sqrt((t+5) ln2/(2C)) sqrt(L/t), with
(t+5)/t <= 8/3 for t >= 3). So:

* for Lambda(S) = O(C) (in particular all L with V_S = O(1/L), and block
  words with L = O(C)) the pre-filter's conclusion (survivors are
  multiples of d) holds at B^4 t/L;
* for larger Lambda(S) the bound K is a positive power of L and the
  survivor set can contain non-proportional lengths. The gcd condition
  (3) is a necessary condition only; it does not reduce the candidate
  count by itself, since most h' are coprime to h.

The block family shows that the survivor set can nevertheless be reduced
to one length by other statistics (Theorem 3.3), but no uniform procedure
is proved here.

### 4.2 Constants: 1/100 versus 1/(2B^2)

The integer step needs only e < 1/(2B^2), and Corollary 2.4 reaches it
whenever Lambda(S) = O(C). The constant 1/100 in the notes is much
stronger. For
perspective, if the nL observed letters were independent samples of
K pi, the deconvolved error would be about
sqrt(pi(1-pi))/(B^2 sqrt(Ct)) >= 1/(2 B^2 sqrt(Ct)), which is above
1/(100 B^2) unless t >= 2500/C. This is an illustrative computation, not
a lower bound against general estimators: block words beat the letter
count by using the window structure, and the audited adjacent one-C pair
has n KL = v5 t/2 (1+o(1)) ~ 26.6 t at h = B, so the target scale itself
is not information-theoretically impossible. The correct conclusion is
that 1/(2B^2) is the natural threshold of the integer step, and that the
constant-factor question at that threshold is open for general
estimators.

## 5. What this means for the survivor route of the N* notes

The survivor route of `nstar-scale-506.md` Sec. 4.4 and
`nstar2-separation-506.md` Sec. 6 was:

1. pin pi at B^4 t/L so that every admissible length has exactly
   proportional composition (integer lemma);
2. then Delta = 0 for every surviving pair, the degree-one chi-square
   vanishes, and Theorem B (KL >= 2 lambda^{2k*}/h'^2) plus a parametric
   estimate of the multiplier m in h = m d finishes.

The audit showed step 1 invalid at the target for the letter estimator.
This note adds:

* Step 1 is *true* at the target whenever Lambda(S) = O(C) (Corollary 2.4
  and Proposition 4.1), in particular on the explicit block family
  (Theorem 3.3), but not uniformly: Lambda(S) can be Theta(L).
* Step 1 is *not* implied at the target in general: for block words the
  letter route has error Theta(sqrt(L)/(B^2 sqrt t)), and the survivors
  of the integer step are only characterized by z(h') <= O(sqrt L),
  which does not force proportionality.
* Therefore the conditional part of the route (step 2, Theorem B) is
  intact but its input is unproved uniformly. The route is not refuted;
  it is blocked by the same uniform structural pinning that this note
  only solves on a subclass.
* The block example indicates what a uniform pinning would have to do:
  when the autocorrelation budget V_S L is large, per-read letter counts
  are inefficient, but long-range pairs inside a read (offset L-1) carry
  the block structure. A uniform estimator would have to blend the two
  statistics adaptively, and the promise (primitive singleton-fibre)
  would have to supply the bridge. No such estimator is given here.

## 6. Evidence

Finite verifier, independent of the other session-49 verifiers:

    python3 docs/research/verify_506_pinning.py

It checks, with exact rational arithmetic where feasible:

* Lemma 2.1 exactly for all binary words of length h <= 8 and all
  L <= h (6152 cases), and Lemma 2.2 exactly (504 cases);
* Lemma 2.3 exactly on the four-letter channel for h <= 5, L <= 3
  (232 cases);
* Lemma 3.1 exactly for L <= 5 and h <= 12 (94 cases), and the pair
  formulas q_AC, q_AA for d < L (925 cases);
* Gamma_AA = L^2(1/4 - (L^2-1)/(3Lh)) exactly for h = 10L, L = 2..8,
  and V_S >= 1/6 for h >= 4L (287 cases);
* the block estimator's constants with C = 16: h error <= 0.36 and
  a error <= 0.15 for 2 <= L <= 2000, t in (3,4,8,20,40) and several B;
* the CR floor: [M Cov(f) M^T]_AA/n exceeds 1/4 B^4 from L = 4 at t = 3
  and grows with L;
* the integer step: over 1,078,924 cases with K < 1 every survivor is a
  multiple of d, plus exact constrained checks for h <= 8; for h = 100,
  c = (33,33,17,17) the best non-multiple is h' = 6 at z = 2;
* the letter route at L = 10, h = B = 100, t = 3: error bound 7.9e-5
  against 5.0e-5 = 1/(2B^2) and 1.0e-6 = 1/(100B^2).

These are finite exact checks and constant bounds, not proofs of the
all-parameter statements; the latter rest on the analytic arguments in
Sections 2-4.

## 7. Failed approaches and limitations

* **Proving (b) on block words.** It is false: Theorem 3.3 pins the block
  family exactly at the target. The audit's counterexample is specific to
  letter-frequency estimation.
* **Bounding the letter variance on block words through the
  autocorrelation.** V_S = 1/4 - (L^2-1)/(3Lh) is Theta(1) there; the
  autocorrelation identity is exact but cannot beat the block structure.
* **A general impossibility at 1/(100 B^2).** The iid-letter arithmetic
  suggests it, but it is not a lower bound: the window structure of the
  submodel carries more information than the marginal, and block words
  demonstrate this. No lower bound against unrestricted estimators at
  either 1/(2B^2) or 1/(100B^2) is proved here.
* **A uniform structural pinning.** Not obtained. The pair estimator of
  Theorem 3.3 uses the two-block structure explicitly; a general truth
  has up to h distinct windows.
* **A complete lattice count for the survivor set.** Only the necessary
  gcd condition of Proposition 4.1(3) is proved; the exact count of
  residues with z(r) <= K is not bounded rigorously.

## 8. Session ledger

* **Question:** pin the letter law, or the candidate length, at the
  honest sample scale B^4 t/L, uniformly over promised truths.
* **Result:** the letter-frequency route is exactly characterized by the
  autocorrelation identity: it pins whenever Lambda(S) = V_S L = O(C), but
  loses a factor sqrt(L) on block words, where
  V_S = 1/4 - (L^2-1)/(3Lh) >= 1/6. On the
  same block family a pair-window estimator pins (h,a), hence pi,
  exactly at n = O(B^4 t/L) with O(nL) work. Hence block words do not
  witness impossibility for general estimators. At the target the
  integer step leaves {h' : z(h') <= O(sqrt L)} in general, and exactly
  the multiples of d when Lambda(S) = O(C). The uniform pinning remains
  open.
* **Epistemic class:** analytical partial result with exact finite
  verification; one explicit family theorem, one exact variance
  characterization, one restricted (letter-based) lower bound. No
  general lower bound and no milestone completion.
* **Assumptions:** the #506 benchmark at epsilon = 1/20, primitive
  circular singleton-fibre truths, L <= h <= B, L >= 2, t >= 3; the
  block theorem assumes a,h-a >= L.
* **Evidence:** `verify_506_pinning.py` (ends OK); the audited notes
  cited in Section 1 were used as input, not re-proved.
* **Failed approaches:** block-word impossibility, autocorrelation-only
  variance control, a rigorous 1/100-B^2 lower bound, a uniform
  structural estimator, a full lattice count.
* **Recommended next packet:** either (i) prove a uniform structural
  pinning by combining the letter statistic with long-range within-read
  pair statistics adaptively (the block theorem is the model case), or
  (ii) find a promised family on which every O(nL)-time estimator (not
  only letter-based) fails at B^4 t/L while the survivor separation
  Theorem B still holds, which would refute the survivor route rather
  than just leave it conditional.
* **Branch:** `research/506-s49-pinning-20261211`; commit recorded in
  the branch history (this note and its verifier).
