# Independent audit of the short-read branch note (`short-read-branch-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-slaudit-20261211`. The auditor wrote neither the audited
note nor its verifier. The audited objects are
`docs/research/short-read-branch-506.md` and
`docs/research/verify_506_short_read.py`, fetched from
`origin/research/506-s49-smallL-20261211` at `2d0ac25` (base
`origin/optimal-noisy` at `0e88b676`); the audited branch was not edited.
Context was read on `origin/optimal-noisy` at `af7cfcb`:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, the regime partition `X4`, `X5(2)`, `X5(3)`),
[r2-residual-band-506.md](r2-residual-band-506.md) with
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md) (the `F_L`
family and the `(G<400)` statement), the same-length note
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with
its [audit](nstar6-audit-506.md), the cross-length notes
[nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
and [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md)
with their audits, [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
§7 (`X5(2)`), [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(`X5(3)`), [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P/V), and the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit
settles no milestone, supplies no estimator, proves no general lower bound,
and makes no Lean claim.

Companion finite verifier:
[`verify_506_short_read_audit.py`](verify_506_short_read_audit.py)
(standard library only; exact integers and `Fraction`s; independent code that
imports neither the audited verifier nor any shipped verifier; 7493 checks).

## 0. Verdicts

Verdicts are per claim: **PASS**, **PASS with stated repairs**, or **FAIL**
(as stated). "PASS with stated repairs" means the mathematical conclusion
survives after the repair written here; the audited text does not contain
that repair.

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | `q_S = K^{tensor L} theta_S`; `K^{tensor L}` invertible; `S -> theta_S` injective on `C_506` up to rotation (Lemma 1.1) | **PASS** |
| 2 | `H(L) = {S in C_506 : \|S\| < K4}` is finite and equals `R0 ∪ R1 ∪ R2 ∪ R3` at fixed `L` (Lemma 2.1) | **PASS** |
| 3 | Per-pair separation `KL >= c_L/(h^2 h_g^2)` for home `g` (Lemma 4.1) | **PASS with a stated presentation repair**: the cross-length sources are stated for the shorter word first, but their final bounds are symmetric; the displayed numerical comparison is garbled (the inequality is true) |
| 4 | `(P-complete)` on `H(L)` (Theorem 5.1) | **PASS with stated repairs**: the written ML argument is invalid (the decoder is not ML, and the likelihood-ratio Chernoff inequality is false); the certificate itself gives a correct proof at the same scale |
| 5 | `(P-sound)` for every truth `\|S\| <= B`, including `R4`, at `n >= C0 N*` (Theorem 6.1) | **PASS** |
| 6 | `C0 = c_q = 2^4096` | **FAIL as stated**: `C0 = 2^4096` is the soundness constant; the completeness comparison constant is `c_q' <= 2^4140` |
| 7 | `C0` works "in fact every `L >= 2`" | **FAIL as stated / not proved**: only `L < 400` is checked; the fixed numeral cannot work for unbounded `L` |
| 8 | `O(nL)` word-RAM with constants depending only on `L` (hence absolute for `L < 400`) | **PASS** at fixed `L`; absolute on the finite range `L < 400` |
| 9 | `K4(399) = 16356417`-scale is `64K` (Sec. 8.3) | **FAIL as stated**: `K4(399) = 2^207.6`-scale; `16356417` is `K(400)` |
| 10 | Settles `X8'`/`X9'` for `L < 400`, leaves `R4 = {h >= K4}` | **PASS with qualifications**: in the Definition-P sense for each fixed `L < 400`, not uniformly in `L`; `R4` is disjoint from `X8'`/`X9'` and is the open `X6'` |
| 11 | `(G<400)` is bypassed, not proved | **PASS** (honest statement) |
| 12 | The verifier's 7796 checks test the claims they name | **PASS with qualifications**: V1-V5 do; V6 is small-instance only and contains one vacuous check; V1 is unused |

Headline: **the mathematical skeleton of the note is correct.** The fixed-`L`
window reduction, the injectivity of `theta_S`, the finiteness of the home
class, the separation assembly and the `(P-sound)` proof re-derive. The
`(P-complete)` proof as written is not valid, but the same certificate that
drives the soundness proof proves it at the stated scale; the repair is given
in Sec. 3.2. The remaining defects are constant labels (`c_q` versus `C0`)
and one magnitude remark. None of them touches the `L < 400` conclusions of
the note.

## 1. Fixed-`L` reduction and injectivity (packet item 1)

### 1.1 `q_S = K^{tensor L} theta_S` and invertibility

Re-derived. With `theta_S(w) = n_S(w)/h` the normalized count of length-`L`
windows of `S`,

    q_S(y) = (1/h) sum_{r in Z_h} prod_i K(S_{i+r}, y_i)
           = sum_w theta_S(w) prod_i K(w_i, y_i)
           = (K^{tensor L} theta_S)(y).

The channel is `K = lambda I + (1-lambda) Pi`, `lambda = 14/15`,
`Pi = 11^T/4`, so `K` is symmetric with eigenvalue `1` on the constants and
`lambda` on the orthogonal complement; `K^{tensor L}` has eigenvalues
`lambda^|J|` on tensor coordinates, all positive, hence is invertible with
smallest singular value `lambda^L`. My block B checks
`K = lambda I + (1-lambda) Pi` entrywise, the eigenvalue equation on
`(3,-1,-1,-1)`, and `lambda^2 = 196/225` exactly. **PASS.**

### 1.2 `S -> theta_S` injective on `C_506` up to rotation

Re-derived from the audited proof. Suppose `S, T in C_506`, `theta_S = theta_T`,
`h = |S|`, `h' = |T|`. Then `h' c_S = h c_T` for the integer window counts.
Write `d = gcd(h,h')`, `h = d a`, `h' = d b`, `gcd(a,b) = 1`. Integrality of
`c_T = (b/a) c_S` gives `a | c_S`, so `c_S = a c_0`, `c_T = b c_0`,
`sum c_0 = d`.

The support graph of `c_S` is connected because `S` is an Eulerian closed walk
through every edge type of its support; dividing multiplicities by `a` does
not change the support, so `c_0` is connected and Eulerian. Let `S_0` be an
Eulerian circuit of `c_0`; it is a closed walk of length `d`, possibly with
`d < L` (the edge sequence still defines `d` consecutive `L`-mers by overlap,
so `S_0^a` is a word of length `h` whose `L`-spectrum is `a c_0 = c_S`).
Likewise `S_0^b` has spectrum `c_T`. Since the own-length fibres of `c_S` and
`c_T` are singletons, `S` is a rotation of `S_0^a` and `T` of `S_0^b`. Both are
primitive, so `a = b = 1`, hence `d = h = h'` and `T` is a rotation of `S`.

The only delicate point is the `d < L` case above; it is harmless because the
fibre property is invoked for the words `S_0^a`, `S_0^b` of lengths `h, h'`,
both at least `L`. My block F re-checks the conclusion on all `C_506` classes
at `L = 2`, `h <= 6` (`640` classes, `q` injective). **PASS.**

Note the statement is injectivity *up to rotation*, exactly as written;
literal injectivity on words is false because rotations share `theta`.

## 2. The home class (packet item 2)

`K = ceil(L sqrt(V^L))` with `V = 3307/3136`, `D = 4^L`,
`K4 = max(64K, ceil((D K L)^{1/4}))`, as in `X4`. Re-derived:
`K >= 6L/5 > L` (audited `X4`), `K4 >= 64K > K`. Therefore
`{h : L <= h < K4} = [L, K4-1]` is exactly `R0 ∪ R1 ∪ R2 ∪ R3`, so
`H(L) = {S in C_506 : |S| < K4}` is finite, and its set `[H]` of rotation
classes satisfies

    |[H]| <= sum_{h=L}^{K4-1} 4^h < 4^{K4}.

My block A checks the interval identity on every boundary for `L = 2..399`
without materializing ranges, and checks `K4 <= 2^209`, `D <= 2^798`,
`K4(2) = 192`.

**Magnitude correction (Sec. 8.3 of the audited note).** The remark
"`K4(399) = 16356417`-scale is `64K`" is false. Exact values:

    K(399)  = 15888102,          64 K(399) = 1016838528 = 2^29.9...,
    K4(399) = 320623509629545999792775654243054157665604151991907843473521464
            = 3.206... x 10^62 = 2^207.6...,
    K(400)  = 16356417.

The fourth-root term `(D K L)^{1/4}` dominates `64K` already at `L = 399`;
`16356417` is `K(400)`, not `K4(399)`. The audited verifier's own final line
prints `max K4 = 3.206... x 10^62`, so the claim is contradicted by its own
evidence. This is a parenthetical magnitude remark, not a load-bearing step:
the correction makes the hidden constant larger, not smaller. **PASS with
this correction.**

## 3. The branch (packet item 3)

### 3.1 Separation assembly (Lemma 4.1)

The proof splits by the first differing window order `k*`:

* **Same length** (`h = h_g`): [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md),
  audited with no FAIL, gives `KL >= (1/2)(4 lambda^2)^m/h^2` with `m >= 1`,
  hence `KL >= 2 lambda^2/h^2 >= c_L/(h^2 h_g^2)`, using `h = h_g` and
  `c_L <= 2 lambda^2`. Correct.
* **Different length, `k* = 1`** (necessarily non-proportional compositions):
  [nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
  Proposition 4.1, audited PASS by the exact `k* = 1` marginal argument,
  gives `KL >= 2 lambda^2/(h^2 h_g^2) >= c_L/(h^2 h_g^2)`. Correct.
* **Different length, `k* >= 2`** (then the compositions are proportional,
  because the order-1 marginals are `c_1(S)/h` and `c_1(g)/h_g`):
  [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md)
  Theorem 1, audited PASS, gives
  `KL >= 8 lambda^4 (28/31)^{2k*-4} g_0^2/(h^2 h_g^2)` with `g_0 = gcd(h,h_g)`.
  Using `k* <= L` and `g_0 >= 1` this is at least
  `8 lambda^4 (28/31)^{2L-4}/(h^2 h_g^2) >= c_L/(h^2 h_g^2)` because
  `4 lambda^2 (31/28)^4 = 923521/176400 = 5.2353... > 1`.

Two presentation points. First, nstar5 Proposition 4.1 and nstar7 Theorem 1
are stated with the shorter word first (`h < h'`). The proofs bound
`KL` below by a quantity that is symmetric under swapping the two words
(`D -> -D`), so the same bound holds for `KL(q_S||q_g)` whichever of `h, h_g`
is larger; the `h < h'` hypothesis is only used in the final `B^{-4}`
normalization. The audited note does not say this, but it uses the bound in
both orders. Second, the displayed numeric line in the audited note
(`4 * 1.2116... / 1.1025... > 4 > 1`) is garbled; the exact value is
`923521/176400 > 1` as above. **PASS with these presentation repairs.**

### 3.2 `(P-complete)`: the written proof is invalid; the certificate repairs it

**The written proof.** The decoder in Sec. 3.1 is

    g* = argmin_{g in [H]} R_g,
    R_g = max_y ( |N_y - n q_g(y)| - A sqrt(n q_g(y)) ),

with `A^2 = 2^13(u+K4+L+1)`. The proof of Theorem 5.1, however, argues about the
maximum-likelihood word: for each rival `g` it bounds
`P_S[log q_g(Y) >= log q_S(Y)]` and concludes
`P[the ML word is not a rotation of S] <= 2^-u/e`. Two defects:

1. **The decoder is not ML.** `argmin R_g` is not `argmax sum_y N_y log q_g(y)`;
   no argument in the note relates the two.
2. **The likelihood-ratio Chernoff inequality is false.** The note uses
   `P_S[log q_g(Y) >= log q_S(Y)] <= exp(-n KL(q_S||q_g))`. Exact
   counterexample (my block C): `p = (1/2,1/2)`, `q = (3/4,1/4)`, `n = 20`.
   Here `KL(p||q) = (1/2) ln(4/3)`, so `exp(-n KL) = (3/4)^10 = 59049/1048576`.
   The event `q(Y) >= p(Y)` is `3^k >= 2^20` for `k` successes, i.e.
   `k >= 13`, and its exact probability is
   `sum_{k>=13} C(20,k)/2^20 = 137980/1048576 = 34495/262144`.
   Since `137980 > 59049`, the claimed bound fails. (It happens to hold at
   `n = 10`, so this is a large-`n` failure, as expected: the true exponent is
   a Chernoff/Rényi rate, not `KL`.)

The counterexample pair is not claimed to be a pair of read laws; the point
is that the displayed inequality is a general assertion about distributions
and is false, so the proof step is invalid regardless of any special
structure of `q_S, q_g`.

**Repair (complete, at the same scale).** Keep the decoder and
`N_q = c_q B^4 u/L` with `c_q = 2^4096`. For `g in [H]` not a rotation of
`S`, let `E_g` be the event that `g` satisfies the coordinate certificate of
`VERIFY_u` (equivalently `R_g <= A^2`). On `E_g`, the entire calculation of
Theorem 6.1 applies verbatim, with `n = N_q` instead of `n >= C0 N*`: it uses
only `h <= B`, `h_g < K4`, `h >= L`, and

    n KL(q_S||q_g) >= c_q c_L B^2 u/(L K4^2)
                    >= c_q c_L L u/K4^2
                    >= 2^3549 u  >=  2^14 A^2 D,

where `A^2 D <= 2^1022 u` (the note's own bound, checked in my block E).
The case analysis then gives, for every wrong home `g`,

    P[E_g] <= 2 exp(-6A^2) <= 2^{-u-1}/4^{K4},

the last step with enormous margin because
`6A^2 = 6 * 2^13 (u+K4+L+1)` dwarfs `(u+2) ln 2 + K4 ln 4`. The union over
at most `4^{K4}` home words gives `P[some wrong g in E] <= 2^{-u-1}`.
Independently, the Bernstein union bound already in the note gives
`P[S's certificate fails] <= 2D exp(-A^2/2) <= 2^{-u-1}`. On the complement,
`R_S <= A^2` and `R_{g*} <= R_S`, so `g*` satisfies its certificate; if `g*`
were wrong it would be one of the `E_g`, a contradiction. Hence `g*` is a
rotation of `S`, and the returned `(h_{g*}, n_{g*}(.))` passes `VERIFY_u`
(the home word reconstructs and the certificate is step 3). Failure
probability `<= 2^{-u}`.

The same inequalities are exactly what the audited verifier's V5a/V5b check
(in the weaker `C0 c_B` and `C0 10^{-8}` forms, which imply the `c_q` forms
used here). **PASS with this stated repair.**

### 3.3 The constant `c_q` is not `C0`

Definition P has two independent constants: `C_0` for `(P-sound)` and `c_q`
for `N_q <= c_q N*`. The note sets `N_q = 2^4096 B^4 u/L` and proves

    N_q <= c_q' N*,   c_q' = 2^4096 max(52500, 10^8 * 400^2)
                                = 2^4096 * 16000000000000
                                <= 2^4140 = 2^4096 * 2^44.

For `B > L`, `N* >= c_B B^4 u/L` with `c_B = 1/52500`; for `B = L`,
`N* >= 10^-8 L(u+ln L)`. So `(P-complete)` holds with `c_q = c_q'` (or any
larger constant), not with `c_q = 2^4096`. The statement `C0 = c_q = 2^4096`
in the summary and in Theorem 7.1 is therefore wrong as a label; the correct
pair is `C0 = 2^4096`, `c_q <= 2^4140`. Both are absolute and independent of
`B, delta, h`, so this does not affect the target `N_A <= C N*`; it matters
only because the two roles are different.

### 3.4 `(P-sound)` for all truths, including `R4`

Re-derived. Fix `S in C_506` with `h = |S| <= B` (any `h`, including
`h >= K4`), a home `g` not a rotation of `S`, `p = q_S`, `q = q_g`,
`K0 = KL(p||q) >= c_L/(h^2 h_g^2)`. Choose `y` maximizing
`(p_y-q_y)^2/q_y`; then `(p_y-q_y)^2/q_y >= K0/D`. With
`s = sqrt(n q_y)`, `X = n|p_y-q_y|`,

    X >= s sqrt(n K0/D).

If `VERIFY_u` accepts `g`, then `|N_y - n q_y| <= A s + A^2`, so
`|N_y - n p_y| >= X - A s - A^2`. If `X >= 2(As+A^2)`, Bernstein gives

    P[accept g] <= 2 exp(-X^2/(8 n p_y + (4/3)X)).

Using `n p_y <= s^2 + X` and `X >= 128 A s` (from `n K0 >= 2^14 A^2 D`),
the exponent is at least `6A^2` in both cases `s^2 <= X` and `s^2 > X`
(the note's `3X/56` should be `3X/52`, immaterial). If
`X < 2(As+A^2) <= 4As` (using `s >= A`), this contradicts `X >= 128As`.
Finally `6A^2 >= (u+1) ln 2 + K4 ln 4`, and the union over at most `4^{K4}`
home words gives `2^-u`. The chain `n K0 >= 2^3532 u >= 2^14 A^2 D` uses
`n >= C0 N*`, `C0 = 2^4096`, `X5(2)`/`X5(3)`, `c_L >= 2^-130`,
`K4 <= 2^209`; the `B = L` case actually has the factor `10^-8` rather than
`c_B`, and V5b checks that form (see Sec. 6). Nothing uses `h < K4` for the
truth, only `h_g < K4` for the output and `h <= B`; therefore truths in `R4`
are covered by `(P-sound)` exactly as all other truths are. **PASS.**

## 4. Running time (packet item 4)

Re-derived. Histogram: `O(nL)`. Home list: at most `4^{K4}` words, each
checked in `h^O(1) 4^{O(L)}` time, i.e. `4^{O(K4)}` preprocessing independent
of `n`. Scan: `|[H]| * D <= 4^{K4} * 4^L = 2^{O(K4(L))}` word operations.
Verifier: `O(nL) + 2^{O(K4)}`. Comparisons of
`|N_y - n q_g(y)| <= A sqrt(n q_g(y)) + A^2` are exact integer comparisons
after squaring (both sides rational), using `O(log n + L)`-bit numbers, i.e.
`O(1)` words at fixed `L`.

For each fixed `L` this is `O(nL)` with a constant `2^{O(K4(L))}` depending
only on `L`. For `L < 400` the maximum over the finite range is an absolute
constant, so the finite-range statement is `O(nL)` with an absolute
(astronomically large) constant. **PASS.** The note is right that this is a
theoretical existence proof, not an implementable algorithm; `K4(399)` alone
is `2^207.6`, so the scan constant is `2^{2^{207.6}}-scale`.

## 5. What it discharges (packet item 5)

* **`X8'` (`R2`) and `X9'` (`R1`).** For each fixed `L < 400` the branch has
  home class `H(L) ⊇ R1, R2` and is promise-certified on it (after the Sec. 3
  repairs), with `C0 = 2^4096`, `c_q <= 2^4140` and `O(nL)` work whose constant
  is `L`-only. So it discharges the Definition-P obligations `X8'`, `X9'`
  (and `X7'`, `X10'`) at each fixed `L < 400`, in the sense of a branch with
  those constants. It does **not** give a single algorithm with `L`-uniform
  `O(nL)` constant: the hidden constant depends on `L`, and only the finiteness
  of `L < 400` makes it absolute. The milestone target treats `L` as a
  complexity parameter, so this is an intermediate fixed-`L` result, not
  milestone progress; the note says as much ("`L` is a constant", no
  milestone).
* **`R4`.** The gap is exactly `R4 = {h >= K4}`, i.e. the complement of
  `H(L)` in `C_506`. `X6'` (`R4`) remains open: `(P-complete)` on `H_6` is
  from P17, `(P-sound)` is open in the source notes. The note's union-bound
  discussion is a method obstruction, not a lower bound, and the note says
  so.
* **`(G<400)`.** It is bypassed, not proved. `(G<400)` asks for an `O(nL)`
  certificate statistic with mean gap `>= c*L/|S|` over residual candidates
  `L < 400` and rivals `|S| <= B <= Bcap`. The short-read note instead proves
  the Definition-P statement on `R0 ∪ R1 ∪ R2 ∪ R3` at each fixed `L < 400`.
  That is stronger in coverage (all residual candidates of `R2`, and all of
  `R1`, `R3`, `R0`) but with astronomical constants, and it is a different
  statistic. The note states this explicitly in Sec. 8.1 and in the ledger.
  **Honest, and correctly not claimed as `(G<400)`.**

## 6. The finite verifier (packet item 6)

I ran `python3 verify_506_short_read.py` read-only: `short-read checks passed
(7796 checks)` in about 1.1 s. Mapping the blocks to the claims they name:

* **V1** (`ln 2` bracket by `2 atanh(1/3)` with a geometric tail): rigorous.
  The note itself says the bracket is not used in any check, so V1 is valid
  but not load-bearing.
* **V2** (`K`, `D`, `K4` for `L = 2..399`; ordering; `K4 <= 2^209`;
  `D <= 2^798`; `2L < K4`): supports `X4`, Lemma 2.1 and the constant
  bounds. Correct. Its printed `max K4` contradicts the Sec. 8.3 remark
  (Sec. 2 above).
* **V3** (`c_L >= 2^-130`, exact integer form): supports Secs. 5-6.
* **V4** (`60^L <= 2^{6L}`, `s >= A` at `u = 3` in the `c_B` form): supports
  Sec. 6. The `B = L` case uses `10^-8` instead of `c_B`; that form is also
  true (my block E checks it), but V4 checks only the stronger `c_B` form.
* **V5** (the four constant inequalities at `u = 3`): supports Secs. 5-6.
  V5a uses `C0 c_B` and V5b `C0 10^-8`; both imply the repaired completeness
  inequalities used in Sec. 3.2. V5c/V5d are the ML/verifier exponent checks.
* **V6** (`L = 2`, `h <= 7`): checks that spectrum groups are unions of
  rotation classes, that singleton groups are the `C_506` classes, and that
  `q` is injective on them. This is a small-instance illustration of
  Lemma 1.1(iii), not a test of its general proof. One check is vacuous:
  `ok(any(not primitive(c) for c in amb) or True, ...)` always passes.

The verifier does not test the ML Chernoff step, the `c_q` label, or the
`K4(399)` magnitude. Within that scope, all 7796 checks pass and V1-V5 test
what they name. **PASS with these qualifications.**

## 7. Corrected statements (summary)

1. **Constants.** `C0 = 2^4096` (soundness). The completeness comparison
   constant is `c_q = c_q' = 2^4096 max(52500, 10^8 * 400^2) <= 2^4140`, not
   `2^4096`. Both are absolute.
2. **`(P-complete)` proof.** Replace the ML argument by the certificate
   union bound of Sec. 3.2. The claimed likelihood-ratio Chernoff inequality
   is false; exact counterexample at `p = (1/2,1/2)`, `q = (3/4,1/4)`,
   `n = 20`.
3. **`K4(399)`.** `K4(399) = 3.206... x 10^62 = 2^207.6...`, not `64K`
   (`64K(399) = 1016838528`); `16356417 = K(400)`. `K4(2) = 192`.
4. **Uniformity range.** `C0 = 2^4096` is verified for `L < 400`. It is not
   proved for all `L >= 2`: `c_L` decays like `(28/31)^{2L}` while
   `K4 >= 64K` grows exponentially, so `c_L L/K4^2 -> 0` and the fixed
   numeral eventually fails. The note's "in fact every `L >= 2`" should be
   removed or restricted.
5. **Lemma 4.1 numeric line.** `4 lambda^2 (31/28)^4 = 923521/176400 =
   5.2353... > 1`; the displayed `1.2116/1.1025` arithmetic is garbled.
6. **Decoder description.** The branch is `argmin R_g` with a coordinate
   certificate, not "brute-force ML"; the proof should not switch to ML.

## 8. Finite verifier of this audit

`python3 docs/research/verify_506_short_read_audit.py` checks independently,
with exact integer/`Fraction` arithmetic and importing neither the audited
verifier nor any shipped verifier:

* **A** `K`, `K4` for `L = 2..399` by exact integer square/fourth roots; the
  ordering; the regime interval identity; `K4 <= 2^209`, `D <= 2^798`;
  `K4(2) = 192`; `K4` maximal at `L = 399`; `K4(399) > 2^200 > 64K(399)`;
  `K(400) = 16356417`; and the `L = 2` home-class count bound;
* **B** the channel identity `K = lambda I + (1-lambda) Pi`, the eigenvector,
  `lambda^2 = 196/225`, the three separation-case constant comparisons
  (`2 lambda^2 >= c_L`, `8 lambda^4 (28/31)^{2L-4} >= c_L`,
  `4 lambda^2 (31/28)^4 > 1`) and `c_L >= 2^-130` for `L = 2..399`;
* **C** the exact counterexample to the ML Chernoff step at `n = 20`
  (`34495/262144 > 59049/1048576`), plus the control at `n = 10`;
* **D** `C0 = 2^4096 < c_q' <= 2^4140`;
* **E** the repaired completeness inequality
  `c_q c_L L/K4^2 >= 2^14 A^2 D` at `u = 3` for `L = 2..399`, the bound
  `A^2 D <= 2^1022 u`, and the `B = L` and `c_B` forms of `s >= A`;
* **F** at `L = 2`, `h <= 6`: spectrum groups are unions of rotation classes,
  ambiguous groups are outside `C_506`, and `q` is injective on the `640`
  `C_506` classes.

Recorded output (2026-12-11):

```
A: max K4 = 320623509629545999792775654243054157665604151991907843473521464 (2^207 scale), K4(399) bit length 208
B: min c_L ~ 2^-117.0
C: at n = 20, P[tail] = 0.131588 > exp(-n KL) = 0.056314
D: C0 = 2^4096, c_q <= 2^4140 = 2^4096 * 2^44
E: repaired completeness constants hold for L = 2..399
F: L = 2, h <= 6: 640 C_506 rotation classes, q injective
OK: 7493 short-read-audit checks passed
```

The computations are evidence for the finite instances only; the unbounded
statements are the re-derivations in Secs. 1-5.

## Ledger

* **Question.** Independent audit of the short-read branch note at `2d0ac25`:
  the fixed-`L` window reduction and injectivity; the finite home class and
  `K4`; whether the ML-plus-certificate branch is `(P-complete)` on the home
  class and `(P-sound)` for every truth of length `<= B` (including `R4`) at
  `n >= C0 N*` with `C0 = c_q = 2^4096` independent of `B, delta, h`; the
  separation assembly; the `O(nL)` work; what it discharges of `X8'`/`X9'`
  and `R4`; the honesty of the `(G<400)` bypass; and whether the 7796
  verifier checks test their claims.
* **Result.** The window reduction, invertibility, injectivity up to
  rotation, home-class finiteness, separation assembly and `(P-sound)` with
  `C0 = 2^4096` all re-derive. `(P-complete)` is true at `N_q` with
  `c_q <= 2^4140`, but the written ML proof is invalid: the decoder is
  `argmin R_g`, and the likelihood-ratio Chernoff inequality is false (exact
  `n = 20` counterexample). The certificate itself supplies a valid
  completeness proof at the same scale. `C0 = c_q = 2^4096` is wrong as a
  label (only `C0 = 2^4096`); the `K4(399)` magnitude remark is wrong
  (`2^207.6`, not `64K`); the `C0` claim for all `L >= 2` is unproved and
  eventually false. For fixed `L < 400` these repairs give a
  promise-certified branch on `R0 ∪ R1 ∪ R2 ∪ R3` with absolute sample
  constants and an `L`-only (hence finite-range absolute) work constant;
  `R4 = {h >= K4}` remains open; `(G<400)` is bypassed, not proved.
* **Epistemic class.** Independent audit: re-derived proofs, exact finite
  arithmetic, and source-scope reconciliation. Imported audited facts
  (`X4`, `X5(2)`, `X5(3)`, nstar5/6/7, Definition P/V) are used at their
  audited scopes. One invalid proof step is repaired here. No new estimator,
  no Lean, no general lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; oriented
  uniform-start reads of common length `L`; `N*` with a comparator that knows
  `B` but not `h`; Definition P/V of composition3; the audited context notes
  at `af7cfcb`.
* **Evidence.** `short-read-branch-506.md` and `verify_506_short_read.py` at
  `2d0ac25` (audited verifier run: 7796 checks pass); context notes and
  audits on `origin/optimal-noisy` at `af7cfcb`; the re-derivations in
  Secs. 1-5; `verify_506_short_read_audit.py` (7493 exact checks).
* **Failed approaches.** Proving `(P-complete)` by an ML argument for a
  decoder that is not ML. Using the likelihood-ratio Chernoff bound
  `P[L_g >= L_S] <= exp(-n KL)` (false; Chernoff/Rényi rate instead).
  Reading `C0` and `c_q` as the same constant. Reading `K4(399)` as `64K`
  scale. Claiming the fixed `C0` for every `L`. Treating the fixed-`L`
  branch as a uniform-in-`L` `O(nL)` algorithm. Treating the union-bound
  `R4` obstruction as a lower bound.
* **Recommended next packet.** (i) Apply the four repairs to the audited
  note (`c_q` label, certificate completeness proof, `K4` magnitude,
  `L < 400` restriction). (ii) `R4` at fixed `L`: either a finitary
  `(P-sound)` argument for the dense branch or a proof that no `O(nL)`
  branch can be `(P-sound)` there; the union-bound obstruction is not a
  lower bound. (iii) A `d_g`-form certificate with smaller constants to
  reconnect with `(G<400)`. (iv) Seek a genuinely `L`-uniform work bound, or
  state the fixed-`L` result as an intermediate only.
* **Branch and commit.** `research/506-s49-slaudit-20261211`; this note and
  `verify_506_short_read_audit.py` are committed on that branch. The audited
  branch `research/506-s49-smallL-20261211` at `2d0ac25` was not edited.
