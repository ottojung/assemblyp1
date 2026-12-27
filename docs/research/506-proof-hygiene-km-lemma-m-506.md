# #506 M2 proof hygiene: explicit quantified `K_M` for Lemma M (tournament-bgl)

Status: small hygiene note (no math changes). 2026-12-26, written against
`origin/optimal-noisy`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2
only, exactly `epsilon = 1/20`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.
No mathematical claim is changed by this note.

## Purpose

[tournament-bgl-506.md](tournament-bgl-506.md) Lemma M states "There is an
absolute `K_M` such that ..." but does not quantify `K_M`. The v2
list-completeness map records this as unquantified
([list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §5:
"`K_M` is not quantified; `C_LO(k)` is quoted at `K_M = 10^9`"; repair
R-V2-5 also carries `K_M <= 2^4123` as an equality caveat). This note makes
`K_M` explicit as a quantified bound with a finite verifier/check. It does
not change Lemma M, its algorithm, or its correctness proof.

## Source (Lemma M, unchanged)

From [tournament-bgl-506.md](tournament-bgl-506.md) §2 (independently audited,
PASS with repairs R-BG-1..R-BG-10): for a circular word `g` of length `h >= L >= 2`,
test "`g in C_506(L)`" by (i) primitivity `O(h)`, (ii) build the de Bruijn
multigraph `G_g` (`V <= h` vertices, `h` edges) by sorting cyclic `L`-windows,
(iii) sieve primes up to `X` with doubling until
`sum_{p <= X} floor(log2 p) >= need`, `need = 2h + h*ceil(log2 h) + 1`,
(iv) for each prime `p <= X` compute mod `p` the Laplacian-minor determinant
`t_w(G_g)`, `prod_v (deg^+(v)-1)!`, `prod_x m_x!`, and compare. Accept iff
all primes agree. Correctness: `Delta := ec - prod_x m_x!` has
`0 <= Delta < 4^h h! < 2^need` and vanishes iff the fibre is one rotation
class (primitive `g`).

R-BG-1 (audit): residues are below `X^2 <= poly(nL)` under Guard M, so each
residue uses `O(1/c0)` words in the `c0*log2(nL+2)`-bit word-RAM model; the
word-operation constant depends on `c0`. The bound below is stated as a count
of mod-`p` residue-arithmetic operations (`+,-,*,inverse mod p`, `p <= X`); the
word-operation constant is this count times a model factor `C_word(c0)`.

## Explicit quantified bound

Let `K_M^{res}(h)` be the number of mod-`p` residue-arithmetic operations used
by Lemma M on an input of length `h >= 2` (one mod-`p` addition/subtraction/
multiplication/inverse counts as one operation). Then:

| Quantity | Explicit bound | Status / evidence |
| --- | --- | --- |
| `need(h)` | `2h + h*ceil(log2 h) + 1 = 2h + h*max(1, bitlen(h-1)) + 1` | definition (Lemma M) |
| `X(h)` | smallest prime threshold with `sum_{p<=X} floor(log2 p) >= need(h)`; `X(h) <= 8*(h*log2(h) + 2*h) + 64` | [proved: finite] for `2 <= h <= 20000` (verifier); [imported: cited asymptotic] Rosser-Schoenfeld as in Lemma M / audit [P] |
| `P(h) = pi(X(h))` | `P(h) <= 3*h + 20` for `2 <= h <= 20000`; `P(h) <= 15*h` for all `h >= 20000` (hence for all `h >= 2`) | [proved: finite] first bound (verifier); [proved: asymptotic envelope, imported RS (3.6),(3.15)] using `pi(x) < 1.25506*x/ln(x)` (`x>1`), `theta(x) < 1.01624*x` (`x>0`), and the cited envelope `X(h) <= h*(8*log2(h)+17)` (`h>=20000`): `theta` gives `X(h) >= max(X(20000), 0.682*h*(log2(h)+2))`, so `P(h)/h < 1.25506*(8*log2(h)+17)/ln(max(X(20000), 0.682*h*(log2(h)+2))) <= 15` on a checked grid to `10^9`, with analytic limit `1.25506*8/ln(2) ~ 14.485 < 15` (verifier) |
| sieve | `<= X(h) * bitlen(X(h))` residue-comparable operations (conservative) | [proved: counting] |
| per prime | `<= h^3 + 3*h^2 + 4*h` mod-`p` operations (Gaussian elimination on `(V-1)x(V-1)`, `V<=h`, plus graph/factorial products) | [proved: counting] conservative; determinant is `O(m^3)` with `m<=h-1` |
| total `K_M^{res}(h)` | `<= X(h)*bitlen(X(h)) + P(h)*(h^3 + 3*h^2 + 4*h) + h^2 + h` | [proved: counting] |
| explicit `K_M` | `K_M^{res}(h) <= 20*h^4` for all `h >= 2` | [proved] finite check for `2 <= h <= 20000` (max ratio `11.875` at `h=2`); asymptotic arithmetic implication for `h >= 20000` gives total `<= 16*h^4 < 20*h^4` using the imported RS envelope `X(h) <= h*(8*log2(h)+17)` and `P(h)/h <= 15` (grid+limit, verifier) |

**Explicit quantified constant.** One may take

`K_M := 20 * C_word(c0)`

as an absolute-in-`h` constant (for fixed word-model constant `c0`) such that
Lemma M's membership test uses at most `K_M * h^4` word operations. In the
residue-operation normalization (`C_word(c0)=1`, the natural one for the
CRT/Laplacian-mod-p implementation), `K_M^{res} = 20` suffices.

This is an explicit sufficient bound, not a claimed optimum. It is far below
the placeholder `K_M = 10^9` quoted in the v2 map and makes the
`K_M <= 2^4123` equality caveat vacuous (the actual bound is polynomial in
`h` inside the algorithm, hence dominated by the family constant already
present).

## Caveats (kept explicit)

- The bound counts mod-`p` residue operations; the word-RAM cost depends on
  `c0` as stated by R-BG-1. This note does not change that model assumption.
- The per-prime determinant bound uses a conservative `h^3` Gaussian-elimination
  count (sufficient; Bareiss/fraction-free variants are not needed here).
- The `X(h) <= 8*(h*log2(h)+2*h)+64` inequality is checked finitely to
  `h <= 20000` (as in the note/audit) and is the same asymptotic consequence of
  Rosser-Schoenfeld used by Lemma M; this note does not re-prove that asymptotic
  inequality from first principles.
- No change to Theorem TOUR2, Guard M's logical role, or any milestone-2
  closure claim.

## Evidence / verifier

Finite verifier:
`python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py`
(prints `OK`). Mutation: `python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py --mutate`
(prints finite and asymptotic `MUTATION FAIL...` lines, exit 1).

The verifier checks, for `h = 2..20000`: the `need(h)` formula, `X(h)` by the
prime-sum stopping rule, the `X` bound, the `P(h)` bound, and the explicit
`20*h^4` total bound. It also checks an asymptotic arithmetic implication for
`h >= 20000` under the imported RS (3.6),(3.15) bounds and the cited
`X(h) <= h*(8*log2(h)+17)` envelope: a sound `X(h)` lower bound gives
`P(h)/h <= 15` on a grid to `10^9` plus the analytic limit
`1.25506*8/ln(2) ~ 14.485`, and representative large-`h` totals are
`<= 16*h^4 < 20*h^4`. The `--mutate` mode covers both the finite and
asymptotic paths. It does not re-prove Lemma M correctness (that is
covered by `verify_506_tournament_bgl.py` / `verify_506_tournament_bgl_audit.py`).

## Ledger

**Question.** HANDOVER priority 5 proof hygiene: make the unquantified `K_M`
of Lemma M (tournament-bgl-506.md) explicit/quantified with a finite
verifier/check (no new theorem/closure claim).

**Result.** Added an explicit quantified bound: `K_M^{res}(h) <= 20*h^4`
mod-`p` residue-arithmetic operations for all `h >= 2` (finite check up to
`20000`, asymptotic RS-bound implication checked arithmetically), with the
`c0` word-model dependence kept explicit (R-BG-1).

**Epistemic class.** [proved]: the counting formula and the finite/asymptotic
inequality checks in the verifier. [imported/cited]: Rosser-Schoenfeld (3.6)
as used by Lemma M and its audit for the asymptotic prime-count shape; the
`X` bound's asymptotic form as already cited in Lemma M. No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); Lemma M's
algorithm and correctness as audited in
[tournament-bgl-506.md](tournament-bgl-506.md) /
[tournament-bgl-506-review.md](tournament-bgl-506-review.md); R-BG-1 word-size
caveat.

**Evidence.** `verify_506_proof_hygiene_km_lemma_m.py` (`OK`, `--mutate` fails);
`python3 scripts/check-research-docs.py` passes.

**Failed approaches.** None attempted; this is a hygiene-only packet.

**Recommended next packet.** Apply the same explicit-constant treatment to one
remaining session-44/45/46 row constant (rows 17–24 in the v2 map) where the
source note gives a formula but the map still records "absolute/judgement", or
add a note tying `K_M^{res} <= 20` back into the v2 map's `K_M <= 2^4123`
caveat (map-facing hygiene only, no math change).

**Branch and commit.** `research/506-s51-m2proofhygiene5-20261226`, based on
`origin/optimal-noisy`.
