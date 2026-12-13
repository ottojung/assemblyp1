# Independent audit of `x10-decoder-half-506.md`: the `H_inv = H^(14)` converse, the order-16 inversion branch, and the exact remainder at the slice (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit note.** Session 50, 2026-12-13, branch
`research/506-s50-x10decaudit-20261213`, based on
`origin/research/506-s50-x10dec-20261213` at `c44b4284`. I wrote none of the
audited work. Audited objects:
[x10-decoder-half-506.md](x10-decoder-half-506.md) and
[verify_506_x10_decoder_half.py](verify_506_x10_decoder_half.py) at
`c44b4284` (declared unaudited by their author). Cross-checked sources:
[X10K14Inversion.lean](../../AssemblyP1/X10K14Inversion.lean) and
[X10K14Sample.lean](../../AssemblyP1/X10K14Sample.lean) (byte-identical to the
merged record at `59dd9363`),
[x10-k14-506.md](x10-k14-506.md),
[x10-k14-audit-506.md](x10-k14-audit-506.md),
[lean-506-k14-inversion.md](lean-506-k14-inversion.md),
[lean-506-k14-inversion-audit-506.md](lean-506-k14-inversion-audit-506.md),
[lean-506-k14-sample.md](lean-506-k14-sample.md),
[lean-506-k14-sample-audit-506.md](lean-506-k14-sample-audit-506.md),
[x10-k16-506.md](x10-k16-506.md),
[x10-k16-audit-506.md](x10-k16-audit-506.md),
[x10-decoder-506.md](x10-decoder-506.md),
[x10-np1-506.md](x10-np1-506.md),
[composition3-promise-506.md](composition3-promise-506.md),
[composition3-audit-506.md](composition3-audit-506.md),
[x10-euler-506.md](x10-euler-506.md),
[x10-euler-audit-506.md](x10-euler-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md), and
`docs/research/m2-gap-map-506.md` read from `origin/optimal-noisy` at
`afe84e14` (it is not on this branch, so it is named here without a link).
Exactly `eps = 1/20`; no other noise rate is considered. This audit adds no
decoder, no constant and no milestone completion. No GitHub post, no
manuscript change, no Lean change.

Companion finite verifier:
[verify_506_x10_decoder_half_audit.py](verify_506_x10_decoder_half_audit.py)
(standard library and `fractions.Fraction` only; exact integer/`Fraction`
arithmetic; no floating point anywhere, not even a printed value; no
randomness; about a minute and a half). Recorded output is in Section 8.

Labels: **PASS**, **PASS WITH REPAIR**, **FAIL** for verdicts; **proved**
(argument in the audited note), **kernel-checked** (Lean 4, Mathlib),
**imported audited**, **verified finite** (exact bounded computation;
evidence only), **open**, **reading** (an interpretation, not a definition).

## 0. Verdicts

| Item | Verdict |
|---|---|
| Theorem H14 converse `WindowsDistinct(14) -> H_inv`, step by step | **PASS** |
| H14 agrees with the Lean-checked relation `HInv <-> H10 and WindowsDistinct 15 and Forced`, and with `H10 and Forced <-> WindowsDistinct 14` (Lean: one direction; the note: the other) | **PASS** |
| Theorem I16: order-16 channel inversion at exactly `1/20` | **PASS** |
| Theorem I16: sample bound, gate and `C_0 = 10^18` against `N*` | **PASS** |
| Theorem I16: worst-case `O(nL)` accounting of the `4^16` coordinates | **PASS WITH REPAIR** (word-size and below-gate verifier remarks, Section 3.3) |
| Theorem I16: mathematics of `check_inv16` and slice `(P-sound)` at `B = L` | **PASS WITH REPAIR** (cycle start convention, shared core, Section 3.4) |
| Theorem I16: certificate tag registration | **FAIL as written**; exact repair: use tag `19`, not tag `18` (Section 3.4) |
| The cover `VC'` as a set identity | **PASS** |
| The cover called a *disjoint* union | **FAIL as written** (not proved, not checked); exact repair in Section 4.2 |
| Census labels and the recorded census table | **PASS** |
| Selector constant `C_slice = 2.5 x 10^19` | **PASS WITH REPAIR** (the displayed formula drops `c_q`; the value is right, Section 5) |
| Status honesty and relation to the merged record / gap map | **PASS WITH REPAIR** (wording, Section 6) |
| The note's own finite verifier | **PASS WITH REPAIR** (weak or tautological checks, Section 7.2) |

Summary: the new mathematics is correct in the parts I could check exactly:
the `H_inv = H^(14)` converse, the order-16 inversion at `1/20`, its
Bernstein gate, the `N*` comparison, the `O(nL)` scale, the soundness
argument, the boolean cover identity and the selector arithmetic. The defects
are specifications and documentation: a shared-verifier **tag collision**
(tag `18` is already the Euler branch's), an unproved **disjointness** word,
an incomplete selector formula, an unspecified cycle start, a missing
`(I-ENV)` import row, and several weak checks in the companion verifier.

## 1. What this audit did and did not do

- I re-read the audited note and its verifier in full, and the merged notes
  and audits listed above at the cited scopes.
- I read both Lean modules in full (definitions, `HInv`, the proved direction,
  `HInv_iff`, `HInv_iff_kStar`, `forced_singleCycle`, `window14_injective`,
  the decoder core, and the `r = 15` sample module) and matched every
  endpoint the audited note or the merged record attributes to them. I then
  forced a rebuild of both modules in this worktree with the Mathlib cache
  present: `lake build AssemblyP1.X10K14Inversion AssemblyP1.X10K14Sample`
  succeeded (19 s and 20 s after the two `.olean`s were removed, no `sorry`,
  no new axiom; the build reports only `propext`, `Classical.choice`,
  `Quot.sound` for the endpoints).
- I wrote a separate exact verifier (Section 8). It does not import the
  audited verifier. It uses `Fraction` and integers only.
- I did **not** re-prove the imported branch theorems of the merged record
  (`V`, `ACAG`, `ANCHOR`, `out12`, `out13`, `out14`, `out16`, `out_inv`,
  `SHORT`, `NP1-home`, `E_15`); I checked their use, their constants and
  their stated scopes against the merged notes. I read the gap map and
  cross-checked its `X10'` nodes, and I ran its verifier from a read-only
  archive of `origin/optimal-noisy` at `afe84e14`:
  `verify_506_m2_gap_map.py` reports `OK: 408 gap-map checks passed`.
- Every related verifier on this branch passes when run here:
  `verify_506_composition3(_audit)`, `verify_506_x10_k14(_audit)`,
  `verify_506_x10_k16(_audit)`, `verify_506_lean_k14_inversion(_audit)`,
  `verify_506_lean_k14_sample(_audit)` and `verify_506_x10_decoder_half`.
  A verifier pass is evidence about the finite checks it contains, not a
  proof of the notes' mathematical statements.
- No general lower bound, no milestone completion, and no other noise rate
  is claimed or considered.

## 2. The `H_inv = H^(14)` converse

### 2.1 The statement and the merged record

`H_inv` is the k14 branch's home class: `S in H_10`, the `14 -> 15`
successor map is forced, and it is a single `L`-cycle
([x10-k14-506.md](x10-k14-506.md) Section 0). `H^(k)` is the level class
`{S in H_10 : the L cyclic k-windows are pairwise distinct}`, and
`k* = min{k >= 9 : S in H^(k)}`. The merged record refutes
`H_inv = H_10 cap {k* <= 15}` (kernel-checked `0^15 1` at `L = 16`,
[lean-506-k14-inversion-audit-506.md](lean-506-k14-inversion-audit-506.md))
and proves
`H_inv = (H_10 cap {k* <= 15}) cap Forced` (`HInv_iff_kStar`). The audited
note sharpens this to `H_inv = H^(14)`.

### 2.2 Step by step

The audited proof of the converse (`<-`) is short; I checked each step.

1. **Support.** If the `L` cyclic `14`-windows are pairwise distinct, the
   window map `r : Fin L -> Fin 14 -> DNA` is injective, so its image has `L`
   elements. Every occurring `14`-mer is a window (an occurrence is a start
   position), so the support of `D_14(S)` is exactly the image: `L` elements,
   each occurring exactly once. Correct.
2. **Forcedness.** For an occurring `e`, take its unique occurrence at `i`.
   The successor letter `S_{i+14}` is positive, so `succSet(e)` is nonempty.
   If `z in succSet(e)`, then `D_15(e z) > 0`, so some occurrence of `e` is
   followed by `z`; there is only one occurrence, so `z = S_{i+14}`. Hence
   `|succSet(e)| = 1`. Correct.
3. **Single cycle.** The forced successor of the window at `i` is the
   window at `i+1` (step 2). Starting at `0`, the `L` iterates are the `L`
   distinct windows, and the next one is the window at `0` again; the map is
   therefore a single `L`-cycle on the whole support. Correct.
4. **`H_10`.** If `S` had a period `d` with `0 < d < L`, then the `14`-window
   at `i` equals the one at `i+d` (cyclic indices, `i+d != i mod L`), against
   distinctness. So `S` is primitive. Correct.

No step uses anything not stated. The proof is correct for every `L >= 1`,
not only `L >= 14`; the note states it for `L >= 14`, which is its scope.

### 2.3 Agreement with the Lean-checked relation

The Lean module proves (names from
[X10K14Inversion.lean](../../AssemblyP1/X10K14Inversion.lean)):

- `hInv_imp_windows14Distinct : HInv -> WindowsDistinct 14`;
- `windowsDistinct_mono : WindowsDistinct k -> WindowsDistinct k'` for
  `k <= k'`;
- `window14_injective : H10 -> Forced -> WindowsDistinct 14` (the nontrivial
  direction: repeated `14`-windows propagate to a period);
- `forced_singleCycle : H10 -> Forced -> SingleCycle`;
- `HInv_iff : HInv <-> H10 and WindowsDistinct 15 and Forced`;
- `HInv_iff_kStar : 15 <= L -> HInv <-> H10 and kStar <= 15 and Forced`.

The `WindowsDistinct 15` conjunct of `HInv_iff` is **redundant**: the reverse
direction of the Lean proof is `rintro ⟨h10, -, hF⟩` and uses only
`forced_singleCycle`, so `HInv <-> H10 and Forced` is kernel-checked. With
`window14_injective` this gives the kernel-checked chain

```
HInv  <->  H10 and Forced   ->  WindowsDistinct 14
```

and `hInv_imp_windows14Distinct` gives `HInv -> WindowsDistinct 14`. The only
implications not already in Lean are the two easy ones
`WindowsDistinct 14 -> H10` and `WindowsDistinct 14 -> Forced`, which the
audited note proves in Section 3 (steps above). So the Lean-checked relation
and the audited `H_inv = H^(14)` are the same statement; in particular
`Forced` and `WindowsDistinct 15` with `H10` do reduce to
`WindowsDistinct 14`, because the `WindowsDistinct 15` conjunct is not
needed.

Exhaustive confirmation in my verifier ([B]): on every binary word of length
`1..12` and every 4-letter word of length `1..7` (30034 words), all of

```
HInv == WindowsDistinct(14)
WindowsDistinct(14) == H10 and WindowsDistinct(15) and Forced
WindowsDistinct(14) == H10 and Forced
WindowsDistinct(14) -> WindowsDistinct(15)
WindowsDistinct(14) -> Forced
WindowsDistinct(14) -> H10
```

hold, with `HInv` computed from the literal definition
`primitive and forced and single-cycle`, independently of the Lean code.
The counterexample `0^15 1` at `L = 16` is primitive, has distinct
`15`-windows, fails forcedness, is not `HInv`, and has `k* = 15`; it is
checked literally in [G].

The level consequences are also checked independently ([C]) on every
primitive binary word of length `14..17` and every primitive 4-letter word
of length `9`: `HInv cap {k* >= 14} = {k* = 14}`,
`H^(15) \ HInv = {k* = 15}`, and `HInv cap {k* >= 16} = empty`.

**Verdict: PASS.** One wording point: at the note's scope `L >= 14`,
`H_inv = H^(14) = {k* <= 14}` exactly
(the note proves the pieces but phrases it as "sharpening to `k* <= 14`"), so
the later sentence "`H_inv subset {k* <= 15}` stands but is not sharp" should
say the sharper statement is an equality at level `14`.

## 3. Theorem I16: the order-16 inversion branch

### 3.1 The channel at exactly `1/20`

The `4 x 4` channel is `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`). Writing
`J` for the all-ones matrix, `K = (J + 56 I)/60` and

```
M = K^{-1} = (15/14) I - (1/56) J,
M(a,a) = 59/56,  M(a,b) = -1/56 (a != b),  56 M = 59 I - (J - I).
```

My verifier checks `K M = M K = I` exactly over `Fraction`, that the rows of
`K` sum to `1`, that `K` is symmetric, that `56 M` is integral with diagonal
`59` and off-diagonal `-1`, and that `alpha = max |M(a,b)| = 59/56`. This
re-derives the `k = 16` channel instance independently of the imported
general-`k` statement (I-FE). The tensor inverse is
`M^{tensor 16} = (56 M)^{tensor 16} / 56^16`, which is the branch's integer
transform followed by division by `56^16 n`.

**Verdict: PASS.**

### 3.2 The sample bound, the gate, and `C_0 = 10^18` against `N*`

For one read and a `16`-mer `c`, `T_c = (1/L) sum_x prod_{i<16} M(c_i, Y_{x+i})`.
The audited proof re-derives (correctly, from the general-`k` argument of
I-FE):

```
E[T_c] = D_16(S)_c / L,   |T_c| <= alpha^16,   Var(T_c) <= V_16 / L,
V_16 = 16^2 alpha^32.
```

One detail in the variance derivation deserves to be explicit: for each `x`
there are at most `2k-1 = 31` positions `x'` whose coordinate interval meets
`{x,...,x+15}`, and `31 <= 16^2`, so the number of ordered pairs is at most
`L * 16^2`, not `16^2`; the conclusion
`Var <= L^{-2} * L * 16^2 * alpha^32 = V_16/L` is correct. The Bernstein
step with `b = 2 alpha^16` (since `|T_c - E T_c| <= alpha^16 + 1 <= 2 alpha^16`)
and `t = 1/(2L)` gives exactly

```
Pr[|Dhat_c - D_16(S)_c| >= 1/2] <= 2 exp(-n/(C_B L)),
C_B = 8 V_16 + (8/3) alpha^16.
```

The rounding step is valid: if `round(x) != m` for an integer `m`, then
`|x - m| >= 1/2`. The union bound over `4^16` coordinates needs
`n >= C_B L (ln(2 * 4^16) + u ln 2) = C_B L ln 2 (u + 33)`; with
`ln 2 < 7/10`, `(u+33) <= (19/6)(u+24)` for `u >= 3` (the difference is the
increasing linear `(13u+258)/6`), and `30000 >= (133/60) C_B` exactly, the
gate `n >= 30000 L(u+24)` suffices. My verifier checks all three ingredients
exactly, and reproduces the recorded exact values

```
alpha^16 = 21559177407076402401757871041/9354238358105289311446368256,
C_B      = 1395182163613562295951991853856487841896634130842632099459
           /128176428603879402532689167928577701605642970486276096.
```

The merged Lean record covers the `k = 15` analogue only:
`X10K14Sample` has `C15 = 8 V15 + (8/3) B15` with `V15 = 225 alpha^30`,
`B15 = alpha^15`, `C15_le : C15 <= 8628`, and `gate15_of_Tinv` at
`n >= 9000 L (u+22)` ([lean-506-k14-sample-audit-506.md](lean-506-k14-sample-audit-506.md) PASS).
There is no kernel-checked `k = 16` analogue, so the `k = 16` constants
`V16`, `C_B` and the gate `30000 L(u+24)` are checked here only by exact
arithmetic, not by Lean.

The scale to `N*` is correct: `N*(B,L,delta) >= N*(L,L,delta)` by monotonicity
in `B` (`X5(1)`), and `N*(L,L,delta) >= 10^-8 L(t+ln L)` (`X5(3)`). Then

```
30000 L(u+24) <= 270000 L(u+ln L) <= 2.7 x 10^13 N* <= 10^18 N*,
3 x 10^11 / L <= 10^18 * 5 x 10^-8 L <= 10^18 N*  (L >= 16),
```

using `u+24 <= 9(u+ln L)` (`u >= 3`, `ln L >= 2`), `u+ln L >= 5`, and
`L^2 >= 6`. The direction of the constants is the right one for Definition P:
`T16 <= c_q N*` is the `(P-complete)` scale, and `n >= C_0 N*` implies
`n >= T16`, so the branch is above its gate in the `(P-sound)` regime. I
checked both directions explicitly.

**Verdict: PASS.**

### 3.3 The `O(nL)` accounting

At the gate `n >= T16 >= 3 x 10^11 / L`, so `nL >= 3 x 10^11`. The inversion
cost is `16 passes * 4^15 lines * 4 outputs * 4 inputs = 2^38 = 274877906944
<= 3 x 10^11 <= nL`; the `4^16` table initialisation and the `4^16` rounding
pass are also `<= nL`; the read counting is `nL`; the sparse support and cycle
are `O(L) <= nL`. So the branch is `O(nL)` at the gate, and `O(1)` below it.

The integers in the transform are bounded by `56^16 nL` (each coordinate pass
has sup-norm factor at most `56`), and `56^16 * 3 x 10^11 < 2^132`; at the
gate the word size is `Theta(log(nL))` with `log2(nL) > 38`, so each integer
is at most `4` words and each arithmetic operation is `O(1)` word operations.
This is the missing sentence in the note's "integer operations on `O(1)`
words" claim; the claim itself is correct.

One repair for `check_inv16`: unlike the branch, the verifier has no gate and
always performs the inversion. Its work is `O(nL + 2^38)`, and `2^38 <= 2^34 nL`
because `nL >= 16`, so it is still `O(nL)` with a universal constant. The
note's parenthetical "abstaining in `O(1)` below the gate" applies to the
branch only; the verifier sentence should say that instead.

**Verdict: PASS WITH REPAIR** (state the word-size bound and the verifier's
below-gate constant; no mathematical change).

### 3.4 The certificate `check_inv16` and the slice `(P-sound)` at `B = L`

**The soundness argument is correct.** Under the good event `E` (all `4^16`
rounded coordinates equal `D_16(S)`), if the verifier accepts `(g,C)` then
`D_16(g) = D_16(S)` and the branch's forcedness/single-cycle checks pass on
`Dhat_15 = D_15(S)`. Hence every `15`-mer of `S` occurs once, and both `S`
and `g` are cycle words of the same single edge cycle, so `g` is a rotation
of `S`. A wrong verified output implies `E^c`, of probability `<= 2^-u` at
`n >= C_0 N*(L,L,2^-u)`. The `(P-complete)` direction is also correct: on
`H^(15)` every `15`-mer occurs once, so on `E` the forced cycle is the cyclic
order of `S`, and the branch's certificate is `D_16(S)`.

**Finding 3.4a (FAIL as written; tag collision).** The certificate is stated
as `C = (tag 18, sparse list of (16-mer, Dhat))`. Tag `18` is **already
registered** to the Euler branch: [x10-euler-506.md](x10-euler-506.md)
Section 6 emits `C = (tag 18, sparse list of (15-mer, Dhat) with Dhat > 0,
p, r, bases)`, and its verifier step 1 says "Tag `18` is registered as an
extension of the shared envelope (I-ENV), following the tag-`17` pattern of
the k14 note"; [x10-euler-audit-506.md](x10-euler-audit-506.md) R4 records
the registration. The shared verifier dispatches by tag
([shared-verify-composition-506.md](shared-verify-composition-506.md)
Section 2.1: "the tag names a fixed check"), so two different payloads
(`15`-mer vs `16`-mer sparse cores) cannot both be tag `18`. As written,
`(P-complete)` would fail because the shared verifier would run the Euler
check on the `16`-mer certificate. **Exact repair:** use tag `19` (free as
far as the merged record shows; tags `0-9` are shared, `10` SHORT, `11`
ANCHOR, `12` out12, `13` out13, `14` out14, `16` out16, `17` out_inv, `18`
out_eu), and record the registration in the note and in the shared-verifier
tag table. My verifier [I] records the registry and the collision.

**Finding 3.4b (repair).** The cycle start is unspecified in both branch
step 5 and verifier step 4. "`g` is the resulting cycle word" must mean the
same deterministic traversal in both, otherwise the branch can emit a
rotation of the verifier's word and be rejected, breaking `(P-complete)`.
**Exact repair:** fix a canonical start (for example the lexicographically
smallest `15`-mer in the support) in both.

**Finding 3.4c (repair).** The certificate interface of Definition V is
`C = (tag, g, c, payload)` with `c` the `L`-window multiset of `g`; the note
lists only the `16`-mer payload. **Exact repair:** state
`C = (tag 19, g, c = D_L(g), payload = sparse (16-mer, Dhat))`.

**Finding 3.4d (repair).** `(I-ENV)` is used in the verifier sentence but is
missing from the import table of Section 1.1 (the k14 note lists it).
**Exact repair:** add the row `(I-ENV) shared envelope ...` with the same
source as the k14 note.

**Verdict: PASS WITH REPAIR for the mathematics of `check_inv16` and slice
`(P-sound)`; FAIL as written for the certificate tag, repaired by `19`.**

## 4. The cover `VC'` and the census labels

### 4.1 The set identity

With `VC' = H_V u H_ACAG^bal u A_dag u H_R1 u H^(15)`, the identity

```
H_10 \ VC' = T_16
            u ({k* >= 16} cap (NP1-home \ [(H_V u H_ACAG^bal) u A_dag u H_R1]))
            u ({k* >= 16} cap (SUPERLIN \ [(H_V u H_ACAG^bal) u A_dag u H_R1]))
```

holds. My verifier checks it on every admissible boolean assignment of
`(V, ACAG, NP1, ADAG, SUPER, R1, H15, R16)` with exactly one of
`H15, R16`, independently of the audited verifier, and also checks the old
three-piece identity. Both are exact boolean identities:
`H_10 \ VC' = R16 and not(V or ACAG or ADAG or R1)`, and with
`RES = not(V or ACAG or NP1 or SUPER or ADAG)` the three right-hand terms
are the cases `RES`, `NP1`, `SUPER`. The census at `L = 17` is consistent:
reading the out-of-scope classes `H_V`, `A_dag`, `H_ACAG^bal` as empty at
`L = 17`, `238` primitive words are outside `VC' = H_R1 u H^(15)`, and
exactly `34` of the `272` words with `k* >= 16` lie in `H_R1` (checked in
[C]). That is a consistency check of the census, not a witness at the
decoder's `L >= 400` scope.

### 4.2 The disjointness word

**Finding 4.1 (FAIL as written).** The note says "(a disjoint union ...)".
The boolean identity does not check disjointness, and the second and third
pieces can both hold: with `NP1-home` and `SUPERLIN` both true (and
`V = ACAG = ADAG = R1 = false`, `R16 = true`) both remainder terms are true.
No merged note proves `NP1-home ∩ SUPERLIN = ∅`: `NP1-home` is defined by a
near-periodic total-defect-1 structure, while `C2odd`, `C3neq`, `REFL` are
recorded *readings* of `SUPERLIN`, not proved disjoint from it
([x10-res-audit-506.md](x10-res-audit-506.md) F11). The anchor note only
records that `A_dag` and `SUPERLIN` are not disjoint from `COVER_anchor`, so
no disjointness of these classes is available by default. The
audited verifier's [E] tests equality only. **Exact repair (one of):**
(i) prove `NP1-home ∩ SUPERLIN = ∅`; or (ii) make the pieces disjoint by
construction, e.g. intersect the `SUPERLIN` term with `NP1-home^c` (or the
`NP1-home` term with `SUPERLIN^c`) and add the disjointness check to [E]. The
union identity is unchanged either way. The old three-piece decomposition was
disjoint by construction because `COVER_anchor` contains `NP1-home`; the new
display dropped that `NP1` subtraction from the `SUPERLIN` term.

### 4.3 The census labels and the table

My independent census ([C], rolling base-`q` codes, exact integers)
reproduces the note's table exactly:

```
  L  prim  k<=13  k=14  k=15  k>=16  lvl15  lvl15-Hinv  HInv  R1  HInv&R1
 14 16254  16254      0      0      0  16254          0 16254 14574   14574
 15 32730  32610    120      0      0  32730          0 32730 28320   28320
 16 65280  64928    224    128      0  65280        128 65152 55840   55808
 17 131070 130118    442    238    272 130798        238 130560 107270  107202
```

The primitive counts also match `sum_{d|L} mu(L/d) 2^d` (an independent
formula), and the `L = 16` value `lvl15 - HInv = 128` matches the merged
record's counterexample count at `L = 16` (one of them, `0^15 1`, is
kernel-checked). The 4-letter census at `L = 9` confirms the same three
level consequences. **Verdict: PASS.**

### 4.4 The length-54 witness

The witness `AGCCCTCTAAGAGTTGGTGCGAAGAGTTGGTGTAAGAGTTGGTGCTGCCCGTTC` has
`L = 54`, is primitive, has `k* = 14`, lies in `HInv`, fails `R1mult`, has
exactly `41` unique `9`-mers, every one with anchor weight `W <= 1/20`, and
the exact maximum is `13437022464161/403107840000000` ([F]). One wording
repair: `RES` and `A_dag` are defined only for `L >= 400`, so at `L = 54`
the witness has neither; it satisfies `A_dag`'s *defining property*. The
sentence "hence it would lie in `A_dag` wherever `A_dag` is defined
(L >= 400)" should be replaced by "it satisfies the defining property of
`A_dag`; `RES` is not defined at `L = 54`, so its `RES` membership is not
meaningful" (the k14 audit's reason).

## 5. The selector constant

Proposition X3' ([composition3-promise-506.md](composition3-promise-506.md)
Section 3.3) needs `n >= N_{q*}(B,L,u)` and
`n >= C_0 N*(B,L,2^-u)` for every branch, with `C_0 = max_q C_{0,q}`. With
`k = 5`, `s = ceil(log2 6) = 3`, `u = t+3`, `X2'(c)` costs
`5^{ceil(3/2)} = 25`, so the selector's constant is

```
C_slice = 5^{ceil(s/2)} * max( max_q c_q, max_q C_{0,q} ).
```

For the five branches `{V, ACAG, ANCHOR, out12, out_inv16}` the constants are
`(c_q, C_{0,q}) = (2.4e12, 2.4e12)`, `(2.4e12, 2.4e12)`, `(3e12, 3e13)`,
`(3e12, 3e12)`, `(1e18, 1e18)`, so `max c_q = max C_{0,q} = 10^18` and
`C_slice = 25 * 10^18 = 2.5 * 10^19`. The error is
`(k+1) 2^-u = 6 * 2^{-(t+3)} = (3/4) 2^-t <= 2^-t`, and the work is
`O(k nL) = O(nL)`.

**Verdict: PASS WITH REPAIR.** The note's displayed formula
`C_slice = 5^{ceil(s/2)} max_q C_{0,q}` drops `max_q c_q`. The numerical value
is right only because `out_inv16` has `c_q = C_{0,q} = 10^18`; if some branch
had `c_q > C_{0,q}`, the displayed formula would be insufficient. **Exact repair:** display the
two-maximum formula. My verifier [E] checks both the completed formula and
that the note's formula coincides here.

One scope remark: the `N*` shift `X2'(c)` is an upper bound on `N*` at the
larger confidence, so the selector constant is sufficient (not necessary);
the direction is used correctly.

## 6. Status honesty and the relation to the merged record

### 6.1 The note's corrections of the record

I checked the three corrections of Section 7.2:

- [x10-k14-506.md](x10-k14-506.md) still carries the refuted equality in its
  header correction, Remark 4.3, Lemma 4.2 (with an `AUDIT MARK`), the
  "Equivalently" clause of Theorem I, and the ledger. The corrective marks
  are present, but the equality is still quoted, as the note says.
- [x10-euler-506.md](x10-euler-506.md) cites it in the `(I-K14)` import row
  and in Section 0 ("the level-15 home class `H_10 cap {k* <= 15}`"); later
  uses (Section 7) cite k14 Lemma 4.2 only for the implication. The note's
  statement is accurate for the import row and Section 0; the exact section
  list "0, 5.3, 7, 8" should be narrowed to the places that quote the
  equality rather than the implication.
- The sentence in
  [lean-506-k14-inversion-audit-506.md](lean-506-k14-inversion-audit-506.md)
  that "the euler note does not cite `H_inv` (checked by grep)" is stale
  against the merged Euler note, which does cite it.

### 6.2 The note's own labels

The note is honest about the main things: it says unaudited, not Lean-checked,
no full decoder, no milestone, no general lower bound; it labels the census as
evidence; it counts `E_15` as conditional only. Repairs:

- "slice-verified cover" in Section 0.3: the `H^(15)` row is proved here but
  **unaudited**, so this should read "slice-sound cover, modulo the
  unaudited `out_inv16`" (the word "verified" suggests an independent check).
- Status line "not Lean-checked": the new results are not Lean-checked, but
  the `HInv -> WindowsDistinct 14` direction is kernel-checked
  (`hInv_imp_windows14Distinct`) and the module was rebuilt; say "the new
  results are not Lean-checked".
- "not tight" for the repaired `H_inv` relation: `HInv_iff_kStar` is an exact
  equality. Say "equivalent, but less informative than `HInv = H^(14)`".
- Remark 3.2 ("at `L = 14` or `15`, `H_inv = H_10`") is true but unproved in
  the note; the census checks only binary words. Add the one-line argument
  (a repeated `14`-window gives a partial period whose graph on `Z_L` has at
  most two components per residue class, so it forces a full period and
  contradicts primitivity) or mark it verified finite.
- Section 0 defines `k* = min{k >= 9 : ...}` and says "the minimum exists
  because the `L`-windows of a primitive word are its rotations"; that
  argument only applies at `k = L >= 9`. All uses are at `L >= 14`, but the
  definition should say "for `L >= 9`" (Lean's `kStar` is total with value
  `0` when absent).

### 6.3 The m2 gap map

At `origin/optimal-noisy` `afe84e14`, the gap map's `X10'` nodes are:
`H_R1` slice branch PROVED-AUDITED (E19), `H_R1` slice `(P-sound)`
PROVED-AUDITED (E29), guard half `Psi_long` PROVED-AUDITED (E20), `Psi_U`
guard route REFUTED (E21), decoder remainder OPEN (E22), slice
`(P-sound)` at `B = L` OPEN (E23), `E_15` CONDITIONAL (E25) on `(H_conn)`
OPEN (E24). The audited note does not contradict any of these: it is
unaudited, and if accepted it would at most move the `k* <= 15` part of
`RES \ H_R1` and the slice `(P-sound)` of the five-branch cover to
PROVED-UNAUDITED. `T_16`, the `NP1-home` remainder and the `SUPERLIN`
remainder keep E22 open, and no `(P-sound)` is supplied for them, so E23
stays OPEN. The gap map's labels remain accurate. Its mechanical verifier
reports `OK: 408 gap-map checks passed` on `origin/optimal-noisy` at
`afe84e14` (citation, section-existence and label checks only; it does not
check the mathematics of the cited notes).

**Verdict: PASS WITH REPAIR** (the wording items above; no status claim is
false in the strong sense).

## 7. The note's finite verifier

### 7.1 What it does right

I ran `python3 docs/research/verify_506_x10_decoder_half.py`; it exits `0` in
79 s and reproduces the recorded output of the note exactly (including the
census table, the `128` count, the exact `alpha^16` and `C_B` fractions, and
the exact maximum anchor weight). The census labels are computed from the
literal definitions (`HInv` = primitive + forced + single-cycle at
`14 -> 15`), and the `[C]` check `HInv == WindowsDistinct(14)` is a genuine
independent finite check of the H14 statement on binary words `L = 14..17`.
The `ln 2` bracket is exact (the `atanh(1/3)` series with a geometric tail),
and no check uses floating point.

### 7.2 Weak or tautological checks (repairs)

- `[F] selector constant 25 * 10^18 = 2.5 * 10^19` checks
  `25 * 10 ** 18 == 25 * 10 ** 18`, a tautology. Check the arithmetic against
  the branch table instead.
- `[F] max branch C_0 = 10^18 (out_inv16), others <= 3*10^13` checks only
  `10**18 >= 3*10**13`; it does not compute the maximum over the five rows.
- `[B]` checks the linear inequalities `u+33 <= (19/6)(u+24)` and
  `u+24 <= 9(u+ln L)` only for a finite range of `u`; both are linear, so
  state the exact endpoint/slope check (my verifier does).
- `[B]` does not check the `k = 16` channel inverse `K M = I` or the
  integrality of `56 M`, although the whole branch rests on them (my [A]
  does).
- `[G]` does not check the claimed `41` unique `9`-mers (my [F] does).
- `[E]` checks the set equality but not the disjointness the note asserts
  (Section 4.2).

**Verdict: PASS WITH REPAIR** (the verifier is exact and reproduces its
recorded output; the listed checks should be strengthened).

## 8. Recorded output of the audit verifier

`python3 docs/research/verify_506_x10_decoder_half_audit.py`:

```
[ok] [A] K M = M K = I exactly (5% channel inverse)
[ok] [A] K rows sum to 1 and K is symmetric
[ok] [A] 56 M has integer entries 59 on the diagonal and -1 off it
[ok] [A] alpha = max |M(a,b)| = 59/56
[ok] [A] V_16 = 16^2 alpha^32 and C_B = 8 V_16 + (8/3) alpha^16
[ok] [A] 30000 >= (133/60) C_B exactly: C_B = 1395182163613562295951991853856487841896634130842632099459/128176428603879402532689167928577701605642970486276096 <= 1800000/133
[ok] [A] (u+33) <= (19/6)(u+24) for every u >= 3 (linear, exact at u = 3)
[ok] [A] ln 2 < 7/10 exactly
[ok] [A] 4 ln 2 > 2, so ln L >= 2 for L >= 16
[ok] [A] u+24 <= 9(u+ln L) for u >= 3 and ln L >= 2 (exact at the corners)
[ok] [A] 30000*9 = 270000 and 270000*10^8 = 2.7*10^13 <= 10^18
[ok] [A] 3*10^11/L <= 10^18 * 5*10^-8 L for L >= 16 (L^2 >= 6)
[ok] [A] u+ln L >= 5 for u >= 3 and L >= 16, so N* >= 5*10^-8 L
[ok] [A] 16*4*4^16 = 2^38 <= 3*10^11 (inversion work at the gate): 16*4*4^16 = 274877906944
[ok] [A] 4^16 <= 2^38 <= 3*10^11 (dense table inside the gate's nL)
[ok] [A] 56^16 nL < 2^133 and 2^38 < 2^39, so < 4 words at the gate: 56^16*3*10^11 < 2^132
[ok] [A] alpha^16 < 59/25: alpha^16 = 21559177407076402401757871041/9354238358105289311446368256
[ok] [B] HInv == WindowsDistinct(14) on every binary word L<=12 and 4-letter word L<=7: 30034 words
[ok] [B] WindowsDistinct(14) == H10 and WindowsDistinct(15) and Forced
[ok] [B] Lean direction H10 and Forced -> WindowsDistinct(14) (window14_injective)
[ok] [B] WindowsDistinct(14) -> WindowsDistinct(15) (monotonicity)
[ok] [B] WindowsDistinct(14) -> Forced
[ok] [B] WindowsDistinct(14) -> H10 (primitivity)

[C] independent binary census of primitive words, L = 14..17
  14 16254  16254      0      0      0  16254          0 16254 14574   14574
  15 32730  32610    120      0      0  32730          0 32730 28320   28320
  16 65280  64928    224    128      0  65280        128 65152 55840   55808
  17 131070 130118    442    238    272 130798        238 130560 107270  107202
[ok] [C] at L=17, where H_V = A_dag = H_ACAG^bal = empty, the census has 238 words outside VC' = H_R1 u H^(15): 238
[ok] [C] at L=17 exactly 34 of the 272 words with k* >= 16 lie in H_R1: 34
[ok] [C] the note's census table is reproduced exactly
[ok] [C] primitive binary counts match sum_{d|L} mu(L/d) 2^d
[ok] [C] HInv cap {k* >= 14} == {k* = 14}
[ok] [C] level-15 but not HInv == {k* = 15}
[ok] [C] {k* >= 16} is disjoint from HInv
[ok] [C] every level-15 word has a forced single 16-successor cycle

[C] independent 4-letter census, L = 9 (primitive words)
[ok] [C] 4-letter L=9: HInv cap {k* >= 14} == {k* = 14}: 262080 primitive
[ok] [C] 4-letter L=9: level-15 but not HInv == {k* = 15}
[ok] [C] 4-letter L=9: {k* >= 16} is disjoint from HInv
[ok] [D] H_10 \ VC' = T_16 u (NP1-home remainder) u (SUPERLIN remainder) on every admissible boolean assignment
[ok] [D] the old three-piece identity on every admissible assignment
[ok] [D] the note's three pieces are NOT disjoint as written: NP1-home and SUPERLIN can both hold (the [E] check tests equality only): 1 assignments with both remainder pieces true
[ok] [E] 2^s >= k+1 for k = 5, s = 3
[ok] [E] 5^ceil(s/2) = 25
[ok] [E] max_q c_q = max_q C_0,q = 10^18 for the five branches
[ok] [E] completed selector constant 5^ceil(s/2) max(c_q, C_0,q) = 2.5*10^19
[ok] [E] the note's displayed formula 5^ceil(s/2) max C_0,q gives the same number here
[ok] [E] the displayed formula is incomplete in general (it misses c_q)
[ok] [E] (k+1) 2^-(t+3) <= 2^-t for t >= 3
[ok] [F] length-54 witness is primitive: L = 54
[ok] [F] length-54 witness: k* = 14 (13-windows repeat, 14 distinct)
[ok] [F] length-54 witness: in HInv
[ok] [F] length-54 witness: R1mult fails
[ok] [F] length-54 witness: exactly 41 unique 9-mers: 41
[ok] [F] length-54 witness: every unique 9-mer has W <= 1/20: max W = 13437022464161/403107840000000
[ok] [F] length-54 witness: recorded max W is exact
[ok] [G] 0^15 1 at L=16 is primitive
[ok] [G] 0^15 1: WindowsDistinct(15) holds
[ok] [G] 0^15 1: WindowsDistinct(14) fails
[ok] [G] 0^15 1: Forced fails
[ok] [G] 0^15 1: HInv fails and k* = 15
[ok] [G] recorded alpha^16 is exact: alpha^16 = 21559177407076402401757871041/9354238358105289311446368256
[ok] [G] recorded C_B is exact: C_B = 1395182163613562295951991853856487841896634130842632099459/128176428603879402532689167928577701605642970486276096
[ok] [H] four-marker word m=182: primitive: L = 2002
[ok] [H] four-marker word m=182: k* >= 16 (no distinct windows at k=9..16)
[ok] [H] four-marker word m=182: cyclic C-gaps are (m,3m,6m,m): [182, 546, 1092, 182]
[ok] [I] tag 18 is registered to the euler branch out_eu, so out_inv16 cannot use tag 18
[ok] [I] tag 19 is free (the out_inv16 tag repair)

all checks passed
```

## 9. Limitations, failed approaches, open points

- I did not re-prove the imported branch theorems or the selector
  Proposition X3'; I checked their use, their constants and their scopes
  against the merged notes. My audit of Theorem I16 is a re-derivation from
  the same read model, not a new formalisation.
- I did not formalise the H14 converse in Lean. The Lean module already
  kernel-checks `HInv <-> H10 and Forced` and `H10 and Forced ->
  WindowsDistinct 14`; the remaining `WindowsDistinct 14 -> Forced` is the
  audited note's proof, confirmed exhaustively on small words.
- The tag registry is a documentation fact (there is no machine-readable
  registry in the repository); my [I] check records the table I read from the
  merged notes.
- `NP1-home ∩ SUPERLIN` is not settled by this audit; the repair is to make
  the pieces disjoint or prove the intersection empty.
- Open, unchanged: `T_16` decoding, `NP1-home` slice soundness, `SUPERLIN`
  at `O(nL)`, `(H_conn)`, full `B > L` soundness, and nonemptiness of
  `H_inv ∩ R_{>=14}` at `L >= 400`.
- Failed approaches: my first reading of the census `272` words at `L = 17`
  as if all were outside `VC'` (34 of them are in `H_R1`; the exact outside
  count is `238`, reading out-of-scope classes as empty - a consistency
  check, not a witness at the `L >= 400` scope); treating tag `18` as free
  (it is the Euler branch's); treating
  the `WindowsDistinct 15` conjunct of the Lean relation as needed (it is
  redundant); treating the `[E]` equality check as a disjointness check (it
  is not).

## 10. Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, is the
  decoder-half note `x10-decoder-half-506.md` correct: the converse of
  `H_inv = H^(14)`, its agreement with the Lean relation, Theorem I16 (the
  order-16 inversion branch, sample bound, `C_0 = 10^18`, `O(nL)`,
  certificate and slice `(P-sound)`), the cover `VC'`, the census labels and
  the selector constant?
- **Result.** Yes for the mathematics I could check exactly: H14 is correct
  and agrees with the kernel-checked relation (`HInv <-> H10 and Forced`, and
  `WindowsDistinct 15` is redundant); I16's channel inverse, Bernstein
  constant, gate, `N*` scale, `2^38 <= nL` work bound and soundness argument
  are correct; the cover identity, census table and selector value are
  correct. Two specification claims are **FAIL as written** and repairable:
  the certificate must not use tag `18` (use `19`), and the cover is not
  proved disjoint. Further repairs: the
  "disjoint union" needs a proof of `NP1-home ∩ SUPERLIN = empty` or a
  disjointness-preserving rewrite; the selector formula should include
  `max c_q`; the cycle start, the shared core `c = D_L(g)` and the
  `(I-ENV)` import row should be stated; several verifier checks and wording
  items should be strengthened. No full decoder on `H_10` is proved.
- **Epistemic class.** Independent audit of an unaudited analytical note;
  the H14 and I16 mathematics is proved in the note under audit and
  re-checked exactly here on finite instances; the Lean facts are kernel-checked and
  were rebuilt; the census is verified finite evidence, not proof; the tag
  registry and the disjointness question are documentation/definitional
  facts.
- **Assumptions.** Exactly `eps = 1/20`; the #506 read model and scope lock;
  the slice `h = L` for soundness; the merged record's imports at their
  audited scopes; the recorded `REFL` and `NP1-home` readings.
- **Evidence.** Sections 2-6; my exact verifier output in Section 8; the
  rebuild of `X10K14Inversion` and `X10K14Sample`; the reread merged notes
  and audits.
- **Failed approaches.** See Section 9.
- **Recommended next packet.** (a) Register `out_inv16` under tag `19` and
  add the tag table row; (b) decide `NP1-home ∩ SUPERLIN` or make the
  remainder pieces disjoint; (c) Lean-formalise the H14 converse
  (`HInv <-> WindowsDistinct 14`) and the `k = 16` analogue of
  `X10K14Sample` (the `C16` Bernstein gate); (d) attack `T_16 \ E_15` or the
  `NP1-home` slice certificate.
- **Branch and commit.** `research/506-s50-x10decaudit-20261213`, based on
  `origin/research/506-s50-x10dec-20261213` at `c44b4284`; this note and
  `verify_506_x10_decoder_half_audit.py` are committed on it (signed), and
  `git merge-tree --write-tree origin/optimal-noisy HEAD` is checked clean
  before the branch is pushed.
