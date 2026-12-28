# Quantified `K_M` for Lemma M (tournament BGL membership test) (#506, M2)

Status: small explicit-constant note (no math/closure claim). 2026-12-28,
written against `origin/optimal-noisy`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2
only, exactly `epsilon = 1/20`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.

## Question

Lemma M of [tournament-bgl-506.md](tournament-bgl-506.md) states "There is an
absolute `K_M` such that ..." for the deterministic/exact membership test
"`g in C_506(L)`" (primitivity + de Bruijn multigraph + CRT/BEST determinant
test mod primes). The statement does not write the constant. This note gives an
explicit quantified bound.

## Source (unchanged)

From Lemma M / [tournament-bgl-506.md](tournament-bgl-506.md) (audited PASS,
repairs R-BG-1..R-BG-10): for a circular word `g` of length `h >= L >= 2`,

1. Primitivity test: `O(h)`.
2. Build de Bruijn multigraph `G_g` (`V <= h` vertices, `h` edges) by sorting
   cyclic `L`-windows: `O(hL log h) <= O(h^3)`.
3. Let `need(h) = 2h + h*ceil(log2 h) + 1`. Sieve primes up to `X`, doubling
   `X` until `S(X) := sum_{p <= X} floor(log2 p) >= need(h)`.
4. For each prime `p <= X`, compute mod `p`: the Laplacian-minor determinant
   `t_w(G_g)` (Gaussian elimination on `(V-1)x(V-1)`, `V<=h`), and the
   factorial/products `prod_v (deg^+(v)-1)!`, `prod_x m_x!`; compare
   `t_w * prod_v (deg^+(v)-1)!` with `prod_x m_x!` mod `p`. Accept iff all
   primes agree.

Correctness (unchanged): `Delta := ec - prod_x m_x!` has
`0 <= Delta < 4^h h! < 2^need(h)` and vanishes iff the fibre is one rotation
class (primitive `g`), by BEST + the Lemma-2 fibre identity.

Word-model caveat (R-BG-1, unchanged): residues are below `X^2 <= poly(nL)`
under Guard M, so each residue uses `O(1/c0)` words in the
`c0*log2(nL+2)`-bit word-RAM model. The count below is in mod-`p`
residue-arithmetic operations (`+,-,*,inverse mod p`, `p <= X`); word
operations are this count times a model factor `C_word(c0) >= 1`.

## Derivation chain (explicit)

### D1. Need / bit budget

`need(h) = 2h + h*ceil(log2 h) + 1 = 2h + h*max(1, bitlen(h-1)) + 1`.
Since `h! <= h^h <= 2^(h*ceil(log2 h))` and `4^h = 2^(2h)`,
`4^h*h! < 2^need(h)` for `h >= 2`. [proved: elementary]

### D2. Prime threshold `X(h)`

`X(h)` is the least prime with `S(X(h)) >= need(h)`, where
`S(X)=sum_{p<=X}(bitlen(p)-1) >= theta(X)/ln 2 - pi(X)`.
Finite explicit bound (checked): `X(h) <= 8*(h*log2(h) + 2*h) + 64` for
`2 <= h <= 20000` (verifier). Asymptotic form: same shape as the Rosser-
Schoenfeld consequence cited in Lemma M (`theta(x) > x/2` for `x>=41`,
`pi(x) < 1.26*x/ln x` for `x>1`); the cited/audited envelope used below is
`X(h) <= h*(8*log2(h)+17)` for `h >= 20000`. [proved: finite; imported:
asymptotic RS envelope]

### D3. Prime count `P(h)=pi(X(h))`

Finite explicit bound (checked): `P(h) <= 3*h + 20` for `2 <= h <= 20000`
(verifier, max `P/h` attained in-range). Asymptotic envelope: using imported
RS (3.6) `pi(x) < 1.25506*x/ln(x)` (`x>1`) and RS (3.15)
`theta(x) < 1.01624*x` (`x>0`), plus the sound lower bound
`X(h) >= max(X(20000), 0.682*h*(log2(h)+2))` (from `S(X) <= theta(X)/ln 2`
and `need(h) >= h*(log2(h)+2)`), we get
`P(h)/h < 1.25506*(8*log2(h)+17) / ln(max(X(20000), 0.682*h*(log2(h)+2)))`.
This is checked on a grid to `10^9` and has analytic limit
`1.25506*8/ln(2) = 14.4849... < 15`. Hence `P(h) <= 15*h` for all
`h >= 20000` (and `<=3*h+20 <= 15*h` also holds for all `h>=2` in the checked
finite range). [proved: finite + arithmetic envelope check; imported: RS]

### D4. Per-prime and total residue-operation count

Sieve (conservative): `<= X(h)*bitlen(X(h))`.
Per prime `p`: Gaussian elimination determinant on an `m x m` matrix,
`m = V-1 <= h-1`, costs `<= h^3` residue operations (conservative cubic
bound); plus degree/factorial products and comparisons `<= 3*h^2 + 4*h`.
Total per prime `<= h^3 + 3*h^2 + 4*h`.
Primitivity/graph overhead `<= h^2 + h`.

Therefore
`K_M^{res}(h) <= X(h)*bitlen(X(h)) + P(h)*(h^3 + 3*h^2 + 4*h) + h^2 + h`.

Finite check: for `2 <= h <= 20000`, `K_M^{res}(h) <= 20*h^4` (max ratio
`T/h^4 = 11.875` at `h=2`; ratio decreases thereafter). [proved: verifier]
Asymptotic check: using `P(h) <= 15*h` and `X(h) <= h*(8*log2(h)+17)`, the
same formula gives `T/h^4 <= 16 < 20` at representative large `h` (including
`20000,10^5,10^6,10^9`), with the `P(h)*h^3` term dominating. [proved:
arithmetic; imported: RS envelope for X,P]

## Explicit quantified K_M (deliverable)

**Bound (explicit, sufficient, not claimed optimal).** For all `h >= 2`,

`K_M^{res}(h) <= 20 * h^4`

mod-`p` residue-arithmetic operations, where one residue operation is one
`+,-,*,inverse mod p` with `p <= X(h)`.

Equivalently, in the `c0*log2(nL+2)`-bit word-RAM model (R-BG-1),

`K_M_word(h) <= 20 * C_word(c0) * h^4`,

so one may take the absolute-in-`h` constant (for fixed `c0`) as

`K_M := 20 * C_word(c0)`,  and in residue-op normalization `K_M^{res} := 20`.

This is polynomial in `h` (much smaller than the placeholder `10^9` used in
some map prose and far below `2^4123`); it does not change Lemma M's
correctness, Guard M's logical role, or any milestone-2 closure claim.

## Evidence

- Finite+asymptotic arithmetic verifier: `python3 -I docs/research/verify_506_km_quantified.py` (exit 0).
- Mutation check: `python3 -I docs/research/verify_506_km_quantified.py --mutate` (fails as expected).
- Existing related hygiene note/verifier (same bound): `506-proof-hygiene-km-lemma-m-506.md`,
  `verify_506_proof_hygiene_km_lemma_m.py`.
- Lemma M correctness source: `tournament-bgl-506.md` / `tournament-bgl-506-review.md`
  and their verifiers (`verify_506_tournament_bgl.py`, `verify_506_tournament_bgl_audit.py`).

## Epistemic class

- [proved]: counting formula; finite checks for `h <= 20000`; arithmetic
  implication from the stated RS/envelope bounds.
- [imported/cited]: Rosser-Schoenfeld (3.6),(3.15) asymptotic shape as cited by
  Lemma M/audit; no re-proof of those analytic inequalities here.
- No new theorem, no milestone-2 closure claim.
