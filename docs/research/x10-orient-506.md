# An orientation-sensitive slice verifier for `U \ E_16` at `B = L`: ordered pair counts at candidate-derived lags, reversal rejection, and exact obstructions (#506 milestone 2, gap-map leaves O4/O5, exactly `eps = 1/20`)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; no general lower bound is claimed,
no milestone completion is claimed, and it is not Lean-checked.**
Session 50, 2026-12-15, branch `research/506-s50-x10orient-20261215`, based on
`origin/optimal-noisy` at `d7d7dae8`. This packet takes up gap-map leaves O4/O5
([m2-gap-map-506.md](m2-gap-map-506.md) §O4, §O5) on the piece `U \ E_16` and
delivers: an orientation-sensitive `O(nL)` candidate verifier based on ordered
pair counts at lags derived from the candidate's singleton letters; its exact
mean law from the literal read law, reversal-transpose law, and concentration
budget; `(P-complete)` of the wrapped `ANCHOR` branch on `H_SING16` (hence on
`U ∩ H_SING16 ∩ E_16^c`, nonempty at `L = 435, 441`) at the slice `B = L` with
explicit constant `C = 2 x 10^10`; rejection of the reversal rival under an
explicit asymmetry-gap condition, verified on `S_U`, `W33` and both big
witnesses and their reversals; `(P-sound)`-side rejection for every non-`SING`
slice truth; and exact obstruction pairs showing what this verifier cannot do.
The full `(P-sound)` clause for every truth and any `(P-complete)` clause on
`U ∩ (H^(16))^c` are **not** proved; the exact remaining pieces are stated in
Section 7.

Exactly `eps = 1/20` symmetric substitution; no other noise rate is considered.
No merged note is edited except the gap-map progress entries of Section 7.
No Lean, no manuscript or slide change.

Companion exact verifier:
[`verify_506_x10_orient.py`](verify_506_x10_orient.py) (standard library and
`fractions.Fraction` only; no randomness except the labelled seeded Monte
Carlo block [I], evidence only; no floating point in any exact block).
Recorded output is in Section 8.

Labels: **proved here** (argument from the labelled audited imports),
**imported audited** (proved in a named note with an independent audit PASS at
that scope), **verified finite** (exact bounded computation; evidence only),
**open**, **conjecture** (labelled; none is used).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `L >= 2`,
`u >= 3` an integer, and `C_506`, `H_10`, `N*`, Definition P, Definition V are
as in [composition3-promise-506.md](composition3-promise-506.md) §§1, 1.2, 3.2
(imported audited). At the slice `B = L` every truth has `h = L`, so
`C_506(L) = H_10(L)` is the set of primitive length-`L` words ([I-SPEC],
Section 1), and a read is a full noisy rotation, `q_S` its law (Lemma 2.1).
`[S]` is the rotation class; the target is rotation-only, while the read law
satisfies `q_{rev S}(y) = q_S(rev y)` and the ordered-pair mean law is
reversal-transpose (Lemma 2.3), so `[rev S] != [S]` is a distinct rival
whenever the reversal is not a rotation (repair R-O8: the read law itself is
not reversal-invariant; `q_{ACG} != q_{AGC}` as distributions on oriented
reads, while `q_{ACG} = q_{CGA}` because `CGA` is a rotation of `ACG`; re-audit
correction of the example).

**Derived lag set.** For a candidate word `g` of length `L` let `SingPos(g)`
be the positions `x` with `m_{g_x}(g) = 1` (at most four such positions, one
per letter), and

```
Lambda(g) = {1}
  u { (y-x) mod L : x, y in SingPos(g), x != y }
  u { d(x,b), -e(x,b) : x in SingPos(g), b present in g, b != g_x },
```

where `d(x,b)` is the smallest `d >= 1` with `g_{x+d} = b` and `e(x,b)` is the
smallest `e >= 1` with `g_{x-e} = b` (cyclically), so the two are the forward
lags of the nearest occurrence of `b` after and before `x` (repair R-O1: the
previously printed `{ d(x,b), -d(x,b) }` omitted the backward direction and is
not what the companion verifier computes; the recorded `Lambda` values in
Section 8 are the repaired set). `Lambda(g)` depends only on `[g]`, and for
`S in SING` it is reversal-antisymmetric: `Lambda(rev g) = {L-p : p in
Lambda(g)}` (Lemma 2.3), and `|Lambda(g)| <= 1 + 12 + 24 = 37`. For lag `p` and letters `a, c` let
`F_p(a,c) = (1/(nL)) #{(read, i) : y_i = a, y_{i+p} = c}` (cyclic `i`), an
orientation-sensitive statistic: `F_p` of reversed reads is the transpose
matrix, unlike every break rate.

**The verifier `VERIFY_ORIENT` (deterministic, length-blind).** Write
`alpha = 1/60`, `beta = 14/15`, `m_b(g)` for letter counts of `g`,
`mu_p(g)(a,c) = (1/L)[alpha^2 L + alpha beta (m_a(g)+m_c(g)) + beta^2 N_p(g)(a,c)]`
with `N_p(g)(a,c) = #{x : g_x = a, g_{x+p} = c}`, and tolerance
`tau_L = 196/(675 L)`.

1. *Structural:* `g` has length `L` over `{A,C,G,T}`. (`O(L)`.)
2. *Force-`SING`:* for some letter `b`,
   `|C_b/n - (14/15 + L/60)| <= 1/4`, where `C_b` counts letter `b` over all
   read positions. (`O(nL)`.)
3. *Letter counts:* for every `b`, `|C_b/n - ((14/15) m_b(g) + L/60)| <= 1/4`.
   (`O(nL)`, same pass.)
4. *Ordered pairs:* for every `p in Lambda(g)` and letters `a, c`,
   `|F_p(a,c) - mu_p(g)(a,c)| <= tau_L`. (`O(nL)`: at most 37 lags.)

Steps 2–4 are the branch's own ABSTAIN filter before any shared-tag
certificate is emitted (Definition V is unchanged), exactly as in
[x10-pe16-506.md](x10-pe16-506.md).

**The branch.** Run the imported `ANCHOR` estimator
([x10-anchor-506.md](x10-anchor-506.md) Theorem A) at internal exponent
`u' = u + 2`; if it returns no certificate, ABSTAIN; if it returns `g`, return
`(g, C)` only if `VERIFY_ORIENT` accepts `g`, else ABSTAIN.

**Theorem COMP ((P-complete) on `H_SING16`; proved here modulo [I-ANCHOR-C]).**
For every `L >= 400`, every `S in H_SING16`, every integer `u >= 3` and every
`n >= 200 L (u+2)`, the branch returns a verified rotation of `S` with
probability at least `1 - 2^-u`, in worst-case `O(nL)` word-RAM, and
`200 L (u+2) <= 2 x 10^10 N*(L,L,2^-u)`. In particular the branch is
`(P-complete)` on the piece `U ∩ H_SING16 ∩ E_16^c` at the slice `B = L`
(nonempty at `L = 435, 441` by [I-BIG]).

**Theorem REV (reversal rejection; proved here).** Let
`Gamma(S) = max_{p in Lambda(S)} max_{a,c} |N_p(S)(a,c) - N_p(S)(c,a)|`.
If `Gamma(S) >= 1`, `L >= 400`, `u >= 3` and `n >= 200 L (u+2)`, then under
truth `S` the verifier rejects the reversal candidate `[rev S]` with
probability at least `1 - 2^-(u+2)` (step 4). Verified finite with
`Gamma >= 1` (exact integers): `S_U` at lag 100 (`Gamma = 1`),
`W33` at lag 16 (`Gamma = 1`), the `L = 435` witness at lag 1 (`Gamma = 8`),
the `L = 441` witness at lag 1 (`Gamma = 8`), each with `[S] != [rev S]`
(blocks [D], [E] of the verifier).

**Theorem SOUND-PART (proved here).** At the slice `B = L`, `L >= 400`,
`n >= 200 L (u+2)`: (a) if `S notin SING` then step 2 rejects every candidate
except with probability at most `2^-(u+2)`; (b) if `Gamma(S) >= 1` the
reversal rival `[rev S]` is rejected except with probability at most
`2^-(u+2)` (Theorem REV). Together with the imported slice `(P-sound)` of
`ANCHOR` on `H^(16)` truths ([I-ANCHOR-S], absolute but undisplayed constant
`C_0`; the wrapper only abstains more, so at the same read count it cannot
increase the wrong-output probability there), the `(P-sound)` gap for this
branch at the slice, at the import's read scale `C_0 N*`, is the truths in
`SING \ H^(16)` (with a wrong candidate that is either non-reversal or a
reversal rival with `Gamma(S) = 0`), plus all of `B > L`. The `H^(16)` part is at the read scale `C_0 N*` of that import and is
not proved at `n = 200 L (u+2)`: the displayed comparison
`200 L (u+2) <= 2 x 10^10 N*` is only the completeness one against the lower
yardstick, so unless `C_0 <= 2 x 10^10` is displayed the statement at the
branch's `n` is method-level (repair R-O3). Full `(P-sound)` for every truth
is **not** proved (Section 6 gives the exact obstruction pair for steps
2–4; the audit adds the `SING` witness `AACACGC A^393` at `L = 400` with
`Gamma = 0` and `[S] != [rev S]`, so even the reversal sub-case of the
residual `SING \ H^(16)` is nonempty).

## 1. Imports

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P, Definition V, `C_506`, `H_10`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) §§1, 1.2, 3.2 + audit | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive words | composition3 §1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 X5(3) | imported audited |
| (I-ANCHOR-C) | `ANCHOR` `(P-complete)` on `H_SING16`, `L >= 400` (the range certified by the independent audit; the source note states `L >= 17`, and the audit's later repair appendix also claims it but records that its re-audit is still open), `N_q = 4L(u+2) <= 6x10^8 N*`, `O(nL)`, error `<= 2^-u` | [x10-anchor-506.md](x10-anchor-506.md) Theorem A + [audit](x10-anchor-audit-506.md) | imported audited |
| (I-ANCHOR-S) | `ANCHOR` slice `(P-sound)` on `H^(16)`, absolute undisplayed `C_0` | [x10-anchor-506.md](x10-anchor-506.md) Theorem A' | imported audited (constant not displayed) |
| (I-BIG) | `L = 435` and `L = 441` words in `U ∩ H_SING16 ∩ E_16^c` outside `A_dag` | [x10-big-e16-506.md](x10-big-e16-506.md) Theorem 2 + [audit](x10-big-e16-audit-506.md) PASS | imported audited |
| (I-PU) | `S_U`, `S_U'` distinct classes in `U \ E_16`, equal `D_16` | [x10-pu-remainder-506.md](x10-pu-remainder-506.md) Theorem B + audit | imported audited |
| (I-PE16) | letter-count concentration `Pr[|C_b/n - mhat_b(S)| > 1/4] <= 2 exp(-3n/(32L))` | [x10-pe16-506.md](x10-pe16-506.md) Lemma 4.2 | imported audited |

No unaudited statement is used as a premise. The reversal law (Lemma 2.3) is
reproved here from Lemma 2.1 rather than imported from the unmerged
`x10-ue16` branch note.

## 2. Exact mean law and reversal transpose

**Lemma 2.1 (literal law at `h = L`).** *For a truth `S` of length `L` and a
read `y` of length `L`,*

```
q_S(y) = (1/L) sum_{r in Z_L} prod_{i in Z_L} K(S_{i+r}, y_i).
```

*Proof.* The start is uniform in `Z_L`; conditional on the start the
coordinates are independent through `K`. `[]`

**Lemma 2.2 (ordered-pair mean; proved here).** *For every lag `p` and
letters `a, c`, with `m_a = m_a(S)` and `N_p(S)(a,c)` as above,*

```
E[F_p(a,c)] = mu_p(S)(a,c)
  = (1/L) [ alpha^2 L + alpha beta (m_a + m_c) + beta^2 N_p(S)(a,c) ],
```

*and `E[C_b/n] = (14/15) m_b(S) + L/60`.*

*Proof.* By Lemma 2.1 and linearity over the `nL` read pairs,
`E[F_p(a,c)] = (1/(nL)) * n * sum_i (1/L) sum_r K(S_{i+r},a) K(S_{i+r+p},c)`.
Reindexing `x = i+r` (each `x` occurs once per `r`) gives
`(1/L) sum_x K(S_x,a) K(S_{x+p},c)`. Writing `K(u,v) = alpha + beta 1[u=v]`
(`alpha + beta = 19/20`, `alpha = 1/60` off-diagonal) and expanding:
`sum_x K(S_x,a) K(S_{x+p},c) = alpha^2 L + alpha beta (m_a + m_c) + beta^2 N_p(S)(a,c)`,
since `sum_x 1[S_x = a] = m_a`, `sum_x 1[S_{x+p} = c] = m_c`. The letter mean
is the same expansion summed over the second coordinate (equivalently
[x10-pe16-506.md](x10-pe16-506.md) Lemma 4.2's mean). `[]`

Both `m_a` and `N_p(a,c)` are rotation-invariant, so `mu_p` depends only on
`[S]`: the candidate centre `mu_p(g)` is well defined. The gap arithmetic is
exact: `beta^2 = 196/225`, and an asymmetry of `k >= 1` pairs at lag `p`
changes `mu_p` by `(196/225)(k/L) = 3k * tau_L` (verifier block [A]).

**Lemma 2.3 (reversal transpose; proved here).** *Let
`rev(w)_i = w_{-i mod L}`. Then for every `p, a, c`,*

```
N_p(rev S)(a,c) = N_p(S)(c,a),   mu_p(rev S)(a,c) = (1/L)[alpha^2 L + alpha beta(m_a+m_c) + beta^2 N_p(S)(c,a)].
```

*If moreover `S in SING`, then `Lambda(rev g) = {L-p : p in Lambda(g)}`, and
`Gamma(rev S) = Gamma(S)`.* (Without `SING`, `Lambda = {1}` can fail the
negation identity: `AAA` at `L = 3` has `Lambda = {1}` but `-Lambda = {2}`;
that case is irrelevant to Theorem REV because step 2 rejects both `S` and
`rev S`. Repair R-O1.)

*Proof.* `N_p(rev S)(a,c) = #{x : S_{-x} = a, S_{-x-p} = c}`; substituting
`y = -x-p` gives `#{y : S_y = c, S_{y+p} = a} = N_p(S)(c,a)`. Singleton
positions negate (`x -> -x`); next-letter distances in `rev g` are
prev-letter distances in `g` and conversely, and singleton-pair distances
negate. A forward lag to an occurrence of `b` in `g` becomes, in `rev g`, the
forward lag to the same occurrence read from the other side, so the set of
forward lags to the nearest occurrence in each direction negates; if `S` has
a singleton at `x`, the predecessor of `x` is a different letter, so `L-1`
is in `Lambda` and the base element `1` also negates. Asymmetry at lag `L-p`
has the same absolute value as at lag `p` (reindex `x -> x-p`), so `Gamma`
is preserved. `[]`

**Lemma 2.4 (binary scope; proved here).** *If `S` uses only two letters,
`N_p(S)(a,c) = N_p(S)(c,a)` for every `p` and every pair `(a,c)`.*

*Proof.* With the other letter `b` and `m_a + m_b = L`:
`N_p(a,b) = m_a - N_p(a,a)` and `N_p(b,a) = m_a - N_p(a,a)` by counting first
coordinates equal to `a` (resp. second coordinates equal to `a`). `[]`

So ordered pairs detect reversal only through at least three letters — the
named witnesses all use three or four.

## 3. Work bound

`VERIFY_ORIENT` costs: step 1 `O(L)`; steps 2–3 one pass `O(nL)`; step 4 at
most 37 lags, each one `O(nL)` pass, plus computing `Lambda(g)` and all
`N_p(g)` from `g` in `O(L)` (at most 4 singleton positions, each distance by
one cyclic scan). Total with the imported `O(nL)` `ANCHOR` estimator:
worst-case `O(nL)` word-RAM for `n >= 1`, length-blind (uses only the reads,
`L`, `n`, `u`). `[]`

## 4. Concentration

**Lemma 4.1 (pair concentration; proved here).** *For every lag `p` and
letters `a, c`,*

```
Pr[ |F_p(a,c) - mu_p(S)(a,c)| > tau_L ] <= 2 exp(-tau_L^2 n L / 2),
```

*and the union over `p in Lambda(g)` (`<= 37` lags) and 16 letter pairs is at
most `1184 exp(-tau_L^2 n L / 2)`.*

*Proof.* Condition on the vector of the `n` read rotations; the `nL`
channel coordinates are then independent, and the pair count is a function of
them. Changing one coordinate of one read changes at most the two lag-`p`
pair indicators starting at `i-p` and `i`, so each bounded difference is `2`
in count units. McDiarmid at deviation `t = tau_L n L` gives
`2 exp(-2 t^2/(4 nL)) = 2 exp(-tau_L^2 n L/2)`, uniformly in the rotation
vector, hence unconditionally. The lag set `Lambda(g)` is data-dependent; the
bound `1184 exp(-tau_L^2 n L/2)` is uniform over every set of at most `37`
lags, so conditioning on the value of `g` (a function of the reads) gives the
same bound for the random set. The union factor is `2 * 37 * 16 = 1184` (the
leading 2 from McDiarmid). `[]`

**Lemma 4.2 (counts; imported [I-PE16]).** *For every letter `b`,
`Pr[|C_b/n - mhat_b(S)| > 1/4] <= 2 exp(-3n/(32L))`; union over four letters
`8 exp(-3n/(32L))`.*

**Budget.** At `n = 200 L (u+2)`, `tau_L^2 n L/2 = (196/675)^2 * 100 (u+2)`,
which is `>= (7/10)(u+2) + 8` for `u = 3..59` using `ln 2 <= 7/10` and
`ln 1184 <= 8` (from `(27/10)^8 > 1184`, `e > 27/10`): the pairs union is at
most `2^-(u+2)`. The counts exponent is `75(u+2)/4 >= (7/10)(u+2) + 21/10`:
the counts union is at most `2^-(u+2)`. Both are checked exactly in verifier
block [B] for `u = 3..59` (the inequalities are linear in `u` with larger
slope on the left, so the range check plus monotonicity covers all `u >= 3`
as in the predecessor notes). The yardstick comparison
`200 L (u+2) <= 2 x 10^10 N*(L,L,2^-u)` for `L >= 400` uses [I-YARD] and
`ln L > 2` (block [C]).

## 5. Theorems

*Proof of Theorem COMP.* Run `ANCHOR` at `u' = u + 2`: by [I-ANCHOR-C] it
returns a verified rotation `g` of `S` with probability `>= 1 - 2^-(u+2)`
(`n >= 200L(u+2) >= 4L(u+4)`). For such `g = [S]`: step 2 passes on the counts
event (some `b` has `m_b(S) = 1`, and its centre `(14/15 + L/60)` equals
`mhat_b(S)`); step 3 passes on the counts event (`mhat(g) = mhat(S)`); step 4
passes on the pairs event (`mu_p(g) = mu_p(S)` by Lemma 2.2). Failure is at
most `3 * 2^-(u+2) < 2^-u`. Work by Section 3. `[]`

*Proof of Theorem REV.* If `S notin SING` then `rev S notin SING`, and step 2
rejects `g = [rev S]` on the counts event, whose failure probability is at
most `2^-(u+2)` (Lemma 4.2 budget). Let `S in SING`. Let `g = [rev S]`. By
Lemma 2.3, `mu_p(g)(a,c) - mu_p(S)(a,c) = (beta^2/L)(N_p(S)(c,a) - N_p(S)(a,c))`.
At the witnessing lag `p0 in Lambda(S)` of `Gamma(S) >= 1`, the lag
`p = L-p0` lies in `Lambda(rev S) = Lambda(g)` by Lemma 2.3, and the
asymmetry at `p` equals that at `p0` (reindexing), so the centre gap is at
least `(196/225)(1/L) = 3 tau_L`. On the pairs event
`|F_p - mu_p(S)| <= tau_L` for all `p in Lambda(g)`, step 4 rejects `g`
because `|F_p - mu_p(g)| >= 3 tau_L - tau_L = 2 tau_L > tau_L`. The pairs
event fails with probability at most `2^-(u+2)` (Lemma 4.1 budget). `[]`

*Proof of Theorem SOUND-PART(a).* Step 2 acceptance plus the counts event
(`|C_b/n - mhat_b(S)| <= 1/4` for all `b`, failure `<= 2^-(u+2)`) gives
`|mhat_b(S) - (14/15 + L/60)| <= 1/2` for some `b`, i.e.
`(14/15)|m_b(S) - 1| <= 1/2`. Since `14/15 > 1/2`, this forces `m_b(S) = 1`
(the cases `m_b = 0` and `m_b >= 2` give `14/15 > 1/2`). Contrapositively, if
`S notin SING` step 2 rejects every `g` except on the counts-event failure.
Part (b) is Theorem REV. The `H^(16)` statement is [I-ANCHOR-S] plus the
wrapper only abstaining (`Pr[wrapper wrong] <= Pr[ANCHOR wrong]` on those
truths, as the wrapper's outputs are a subset of `ANCHOR`'s verified outputs).
`[]`

## 6. Exact obstructions (scoped to the named checks)

**Obstruction A (steps 2–4 cannot prove (P-sound) on `SING \ H^(16)`).**
The words (`L = 33`, counts both `A^28 G^4 T^1`, both primitive, distinct
classes, `[S*] != [g*]`)

```
S* = GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA
g* = GAAAAAATAAAAGAAAAGAAAAAGAAAAAAAAA
```

satisfy: `S* in SING \ H^(16)` (31 distinct cyclic 16-windows), and
`Lambda(g*) = [1, 5, 26, 32]` with `N_p(S*)(a,c) = N_p(g*)(a,c)` at every
`p in Lambda(g*)` — hence identical centres `mu_p` (verifier block [J], exact
integers). On truth `S*` the verifier therefore accepts the wrong candidate `g*` with
probability `>= 1 - 2^-(u+2) - 2^-(u+2)`: the counts and the centres at
`Lambda(g*)` are identical under the two truths, so the same concentration
bounds apply under `S*` as under `g*` (repair R-O5: the original "whenever it
accepts it under truth `g*`" is not a valid coupling; the probability bound is
what is used): **no proof using only steps 2–4 can reject `g*` under `S*`**. Soundness on `SING \ H^(16)`
must come from elsewhere (estimator analysis off its home class, or a
stronger statistic: ordered triples at lags `(1,5)` already separate this
pair, verified finite in block [J] — a labelled remark for a next packet, not
a theorem here).

**Obstruction B (pairs at every lag cannot separate some reversals).**
The primitive word `CW = GACAGAAAAAGAAAGAACAA` (`L = 20`) has
`[CW] != [rev CW]` yet `N_p(CW)(a,c) = N_p(CW)(c,a)` at *every* lag `p` and
letters `a, c` (block [G]); steps 3–4 (counts and pairs at any lag set) have
identical centres for `CW` and `rev CW`. An exhaustive census over
`{A,C,G}` words of length `8..10` finds 288 such primitive words using all
three letters (evidence, block [G]). `CW notin SING`, so step 2 does reject
it — the obstruction is scoped to pair/count checks. For `SING` the all-lag
version cannot happen: if `b` is the singleton at `x`, symmetry at lag `p`
for the pair `(b, S_{x+p})` forces `S_{x+p} = S_{x-p}`, so `S` is invariant
under the reflection about `x` and `[S] = [rev S]` (repair R-O2; this replaces
an unrecorded seeded-search remark). The `Lambda`-restricted version does
happen: the audit verifier records the `L = 400` witness `S = AACACGC A^393`,
primitive and `SING` with `[S] != [rev S]` but `Gamma(S) = 0` on
`Lambda(S) = {1,2,398,399}` (block [K] of
[verify_506_x10_orient_audit.py](verify_506_x10_orient_audit.py)), so
Theorem REV's hypothesis is genuinely needed.

**Single-lag insufficiency, multi-lag sufficiency on the named pair.**
`S_U` and `S_U'` (markers `T,C,G` at `0,100,300` resp. `0,100,500`, `L = 2000`,
[I-PU]) have equal lag-100 pair matrices (`N_100(T,C) = 1` in both), so any
single-structure-lag choice `p = 100` cannot separate them; but
`400 in Lambda(S_U')` and `N_400(C,G)` is `1` for `S_U'`, `0` for `S_U`
(mean gap `(196/225)/2000 = 3 tau_2000`), so the candidate-derived lag set
strictly extends the single-lag method (block [F]).

## 7. Piece status and what remains (gap map O4/O5)

At the slice `B = L`, `L >= 400`:

| Piece | (P-complete) | (P-sound) for every slice truth |
|---|---|---|
| `U ∩ H_SING16 ∩ E_16^c` | **proved here** (Theorem COMP via [I-ANCHOR-C] + verifier completeness; in particular at `L = 435, 441` [I-BIG]) | reversal rivals rejected under `Gamma >= 1` (Theorem REV, verified on named witnesses); general wrong candidates only via imported [I-ANCHOR-S] on `H^(16)` truths — **open** in general (Obstruction A) |
| `U ∩ (H^(16))^c` | **open** — no `O(nL)` estimator known (`ANCHOR` needs `H^(16)`); the statistic separates the named pairs `S_U`/`rev S_U` (lag 100) and `S_U`/`S_U'` (lag 400) but is a verifier, not a decoder | **open** |
| `SING \ H^(16)` truths (any piece) | — | non-`SING`-force does not apply; exact obstruction pair (Obstruction A) |

So O4/O5 stay **OPEN**. The progress recorded here: (i) the first
orientation-sensitive `O(nL)` verifier with exact mean/gap/concentration at
candidate-derived lags; (ii) `(P-complete)` of the wrapped branch on all of
`H_SING16` with displayed constant `C = 2 x 10^10` (the unwrapped `ANCHOR`
already had `(P-complete)`; the new content is verifier completeness plus
reversal rejection plus non-`SING` rejection); (iii) exact method
obstructions delimiting pair statistics (Obstructions A, B, single-lag).
Remaining: a decoder for `U ∩ (H^(16))^c`; `(P-sound)` on `SING \ H^(16)`
(e.g. ordered triples at derived lags — separated the obstruction pair at
`(1,5)` finitely — or off-home `ANCHOR` analysis); `B > L`; composition into
the `X10'` selector. No milestone completion is claimed.

*Gap-map update made by this packet:* progress paragraphs under O4 and O5 in
[m2-gap-map-506.md](m2-gap-map-506.md), labelled unaudited (this packet);
O4/O5 labels unchanged (OPEN).

## 8. Finite verifier

`python3 docs/research/verify_506_x10_orient.py` (58 recorded checks) blocks:
[A] channel/gap arithmetic; [B] concentration budgets `u = 3..59`;
[C] yardstick `C = 2 x 10^10`; [D] `W33`, `S_U` (counts, distinct reversal,
`Gamma >= 1`, exact mean gaps `196/7425` at `L = 33` and `49/112500` at
`L = 2000`); [E] `L = 435` (`Lambda = [1,6,9,429,432,434]`, `Gamma = 8` at
lag 1, `(A,C)`: 22 vs 30) and `L = 441` (`Lambda = [1,6,9,435,438,440]`,
`Gamma = 8`, 23 vs 31); [F] `S_U`/`S_U'` lag-100 equality and lag-400
separation; [G] ternary census (288 three-letter hits) and the `L = 20`
census word; [H] literal-`q_S` enumeration equals `mu_p` in 3376 exact cases;
[J] obstruction pair (`Lambda(g*) = [1,5,26,32]`, 31 distinct 16-windows,
triples at `(1,5)` separate); [I] seeded Monte Carlo on `W33` (evidence
only): empirical `F_16(C,G) = 0.027644` vs exact mean `0.027618` within
`6` empirical standard deviations. Recorded terminal line:
`all checks passed (58 recorded checks)`.

## 9. Honesty

**Proved here (from labelled audited imports and Lemma 2.1):** Lemmas
2.1–2.4, 4.1; Theorems COMP, REV, SOUND-PART; the `O(nL)` count; the
completeness constant `C = 2 x 10^10` at the slice (the soundness side has
the undisplayed imported `C_0`; see Theorem SOUND-PART).

**Verified finite (exact, bounded):** witness gaps and memberships of
Section 0/6, the 3376-case mean enumeration, the ternary census, the
obstruction pairs. Evidence for the displayed instances only.

**Monte Carlo (evidence only):** block [I].

**Open:** `(P-sound)` for every truth (residual exactly `SING \ H^(16)`
wrong non-reversal candidates, plus `B > L`); any decoder for
`U ∩ (H^(16))^c`; existence of a `SING` all-lag-symmetric distinct-reversal
word; composition into `X10'`. No general lower bound is claimed anywhere:
Obstructions A/B are about the named verifier steps / pair statistics only.

## Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, leaves O4/O5 at
  `h = L` (`B = L`): is there an orientation-sensitive `O(nL)` statistic
  separating `S` from `rev S` and from every wrong candidate on
  `U ∩ (H^(16))^c` and `U ∩ H_SING16 ∩ E_16^c` at `L >= L_0`, with exact mean,
  gap, concentration budget, slice `(P-sound)` for every truth,
  `(P-complete)` on the target pieces, `N_A <= C N*`, worst-case `O(nL)`?
- **Result.** Partial, exact. Proved: ordered-pair mean law
  `mu_p = (1/L)[alpha^2 L + alpha beta(m_a+m_c) + beta^2 N_p]` from the
  literal read law, reversal-transpose law, McDiarmid budget (union 1184) and
  counts budget at `n = 200L(u+2)`; a 37-lag candidate-derived verifier with
  `(P-complete)` on `H_SING16` (hence on `U ∩ H_SING16 ∩ E_16^c`, nonempty at
  `L = 435, 441`) at `C = 2 x 10^10`, `O(nL)`; reversal rejection under
  `Gamma(S) >= 1`, verified on `S_U` (lag 100), `W33` (lag 16), `L = 435` and
  `L = 441` (lag 1, `Gamma = 8`) and their reversals; rejection of every
  candidate under non-`SING` truths. Not proved: full `(P-sound)` and any
  decoder on `U ∩ (H^(16))^c`; exact obstruction pairs given for both gaps.
- **Epistemic class.** Analytical research note with exact finite
  verification and a labelled Monte Carlo check: partial positive theorems
  modulo audited imports plus method obstructions; not Lean-checked, not
  independently audited, no milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; imports of Section 1 at their stated scopes.
- **Evidence.** Sections 2–6; `verify_506_x10_orient.py` (58 checks).
- **Failed approaches.** Single structure-derived lag (lag-100 equality for
  `S_U`/`S_U'`); pair statistics at all lags for reversal separation
  (all-lag-symmetric census word); steps 2–4 as a standalone `(P-sound)`
  proof (the `L = 33` obstruction pair). Ordered triples separate that pair
  finitely — untried as a theorem.
- **Recommended next packet.** Independent audit of this note; ordered-triple
  statistic at candidate-derived lags for the `SING \ H^(16)` `(P-sound)`
  residual (exact mean/gap/budget as here); a decoder meeting
  `U ∩ (H^(16))^c` (any `O(nL)` estimator whose candidates the present
  verifier can certify).
- **Branch and commit.** `research/506-s50-x10orient-20261215`, based on
  `origin/optimal-noisy` at `d7d7dae8`; signed commits per `AGENTS.md`,
  pushed to `origin` (ssh URL).
