# Independent audit of the O3 rotation-defect packet (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit; PASS with repairs R-O3ROT-1 to R-O3ROT-3.**
Audited packet: [x10-o3-rot-506.md](x10-o3-rot-506.md) and
[verify_506_x10_o3_rot.py](verify_506_x10_o3_rot.py) on
`origin/research/506-s50-o3rot-20261216` (tip `e9d9b31e`, a merge of
`origin/optimal-noisy`). Audit branch `research/506-s50-o3rotaudit-20261216`.
Independent verifier: [verify_506_x10_o3_rot_audit.py](verify_506_x10_o3_rot_audit.py),
written from scratch (no code shared with the packet verifier; words are
tuples, ints in the heavy block with bit `i` = letter `i`; standard library
only; exact integer arithmetic; no randomness; no floating point in any
decision; 9,342,748 checks, `OK`, about 3 minutes).

The audit uses the imported results at their audited scopes: WORDS-INT,
WORDS-ARC and WORDS-BAL of [x10-o3-words-506.md](x10-o3-words-506.md),
Theorem TWO-ARC-CLASS with repairs R-TWOARC-1..5 of
[x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) (audit
[x10-o3-twoarc-506-review.md](x10-o3-twoarc-506-review.md)), and C2-FORM,
C2-DEFECT with repairs R-O3C2-1..7 of [x10-o3-c2-506.md](x10-o3-c2-506.md)
(audit [x10-o3-c2-506-review.md](x10-o3-c2-506-review.md)). The scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is
unchanged; `eps = 1/20` exactly, all-words fibre convention, `5m < 6L`,
binary alphabet in the defect sections.

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | Lemmas ROT-BQ, LIN, ROT-SHIFT, SLOT and MATCH: statements, hypotheses (`5m < 6L`; `d <= h`, `m > 6d` in `G >= L`; all-words fibre convention) and proofs | **PASS** |
| 2 | Theorem END-LAG, Theorem END-SPEC, the census and the `p`-identity, and the `m = 19` explanation as the vacuous-TOP boundary `h = 2d-1` | **PASS** |
| 3 | Theorem C2-PREF-STRONG: `D_G(z) = -ham(z, P)`, hence the single lag `s = G` forces `z = P` | **PASS with repair** R-O3ROT-1 |
| 4 | Finite evidence: C2-ROT at `m <= 24` (`150` instances, `156` valid gaps, multiple valid gaps exactly at `m = 19, 21, 23`), reproduced independently | **PASS with repairs** R-O3ROT-2, R-O3ROT-3 |
| 5 | Scope: arbitrary-`z` C2-ROT, the `G < L` multiset identity and `c >= 3` labelled open; WORDS-LAG stays OPEN for `c = 2`; O3 stays OPEN; no leaf upgraded | **PASS** |
| 6 | Packet verifier: rerun; the `98527` checks test the stated claims and are not vacuous | **PASS with repair** R-O3ROT-1 |

AUDIT-STATUS: <<item 1 **PASS** (ROT-BQ, LIN, ROT-SHIFT, SLOT and MATCH re-derived; all identities rerun over every `u`, not only necklaces: 296 end-swap instances at `m <= 26`, 1044 nonzero slot defect vectors, 4688 window-equality cases; no repair); item 2 **PASS** (END-LAG and END-SPEC re-derived; the census `U`/`V`/`Zp` forms and the `p`-identity checked over every `u` at `m <= 26`; 216 TOP instances with proportional spectra, 128 of them vacuous; the three `m = 19` words are exactly `P`, `rot_{+2}(P)`, `rot_{-2}(P)` with `h = 2d-1`); item 3 **PASS with repair** R-O3ROT-1 (the identity `D_G = -ham` is verified exhaustively for every `u` and gap word at `m <= 16`, including the `m < 2d` range, and on fixed families at `m = 17..20`; the proof uses `m >= 2d`, so the theorem statement is narrowed to `m >= 2d` and `G < d` is marked open); item 4 **PASS with repairs** R-O3ROT-2, R-O3ROT-3 (C2-ROT reproduced: 150 necklace instances, 156 valid words, multi-solutions exactly at `m = 19, 21, 23`; over every `u`: 192 instances, 204 valid words, all `P`/`rot_{+d}`/`rot_{-d}` and spectrum-proportional; the counting convention is stated and the `m <= 28` scratch claims are narrowed to `m <= 24`); item 5 **PASS** (arbitrary-`z` C2-ROT, the `G < L` multiset identity, `G < d` and `c >= 3` stay OPEN, WORDS-LAG stays OPEN for `c = 2`, `O3` stays OPEN, no leaf upgraded); item 6 **PASS with repair** R-O3ROT-1 (packet verifier rerun: 98527 checks in about 8 s, mutations in Blocks A, D, E and G are caught; Block G skips `m < 2d` and Block E enumerates `u` up to rotation, both recorded); `O3` stays **OPEN**>>

## 1. Rotation defect, linear parts and the mirror shift (item 1: PASS)

**ROT-BQ.** Re-derived: with `b = A - X`, `A = v z_{+d}`, `X = w`,
`b = Delta ++ 0^{G-d} ++ (-Delta)` (lengths `d + (G-d) + d = m`), the
residue sums are `B_rho = Delta_rho - Delta_{(rho-r) mod d}` (the tail
index of residue `rho` is `G + (rho-G) mod d`), and the quadratic part has
exactly the four listed support cases: both ends in `[0,d)` give `T_s`,
both in `[G,m)` give `T_s` (the signs cancel), head-to-tail gives
`-TOP_{G-s}` when `s > G-d`, and tail-to-head is impossible because
`G > d`. The truncation `j+s < m` never binds inside the support since
`m > 2d`. Independent check: every `u` at `m <= 26`, every `s < L`
(296 instances, 92 nonzero TOP values), no failure.

**LIN.** Re-derived with `w` circular. For `L^+`: the head never wraps;
the tail wraps exactly when `t+s >= d`, and pairing the wrapped tail with
the head indices `j >= d-s` cancels them, while the remaining head range
gives `sum_{j<d-s} Delta_j (u_{j+s} - u_{j+s+r}) = -T_s`. For `L^-` the
head wraps for `j < s` with phase `r+j-s`; for `s < d` the wrapped and
unwrapped parts combine to `-T_s`, and for `s >= d` they coincide and
cancel. Checked over every `u` at `m <= 26` with `L^+ = -T_s` and
`L^- = -T_s` (if `s < d`) or `0`. Note the `s >= d` branch of `L^-` is
mathematically forced (there `T_s = 0`), so the packet verifier's
corresponding check is correct but not discriminating; the `s < d` branch
is.

**ROT-SHIFT.** `S_{+d} = Y M H'`, `S_{-d} = Y H M` with `Y = p[0:m+d]`,
`M = p[0:G-d]`, `H = p[G-d:G]`, `H' = p[0:d]`, and `w v = Y` because
`p[m:m+d] = p[G:G+d]`. The case comparison of `p`-phases is correct, and
the case bounds use `2d <= m`. Checked as a literal word equality
`S_{-d}[i] = S_{+d}[(i-d) mod 2m]` over every `u` at `m <= 26` (296
instances), together with equal lag vectors and equal spectra; all pass.
The corollary `D^{(-d)}_s = D^{(+d)}_s` is exactly the rotation invariance
of circular pair counts.

**SLOT.** The proof is correct over an integral domain: if neither
disjunction holds, the first and last nonzero indices `i <= g_1-t <
d-t <= j` give `g = j-i in [g_0,d)` and `TOP_g` has the single nonzero
term `x_i x_j`. Checked for every zero-sum `x in {-1,0,1}^d`, `d <= 6`,
every `g_0 in [1,d)` (1059 vectors, 1044 nonzero), and, wider than the
packet verifier, for every `x in {-2,...,2}^d`, `d <= 5` (1930 vectors);
all pass. The packet's restriction to zero-sum `x` is a subset of the
lemma's hypothesis (which is only "integral domain"), not a defect.

**MATCH.** The four equalities are re-derived from
`Suf(t) = p[r-t:r]`, `T_t = Suf(t) + p[0:L-t]`, `Wpure(a) = p[a:a+L]`,
`W12(t) = Suf(t) + p[0:ell2] + p[0:L-t-ell2]`; the head comparisons reduce
to `Delta = 0` on `[d-t,d)` for (A) and on `[0,g_1-t]` for (B), and the
tails agree by `d`-periodicity. Checked for every `u`, `m <= 40`,
`d <= 8`, every `t <= g_1` (4688 cases, 2186 with neither side clear);
both directions pass.

**Hypotheses.** In `G >= L` the range `d <= h = m-L` and `m > 6d` hold
structurally (`h < m/6` from `5m < 6L`); the audit verifier loops exactly
over `L >= floor(5m/6)+1` and `d <= m-L`. The all-words fibre convention
`C_506` enters only through LAG-TILE/LAG-FIBRE when excluding the tiling
case `d = m`, as in the packet. Primitivity and unborderedness are not
assumed in the classification. No overreach found.

## 2. END-LAG, END-SPEC and the `m = 19` boundary (item 2: PASS)

**END-LAG.** `D_s = L^+_s + L^-_s + Q_s` from C2-DEFECT at its audited scope
(`0 <= s < m`). For `s < d`:
`-T_s - T_s + 2T_s - 1_{s>G-d} TOP_{G-s}`; for `s >= d`:
`0 - 0 + 0 - 1_{s>G-d} TOP_{G-s}`. The lag range `s in [1,L)` maps to
`g = G-s in [G-L+1, d) = [g_0, d)`, and `g >= 1` because `s <= G-1`
(`L <= G`). The vacuity criterion `g_0 >= d` iff `h >= 2d-1` is correct.
Checked over every `u` at `m <= 26`: `D_s = 0` for `1 <= s <= G-d` and
`D_s = -TOP_{G-s}` beyond; no failure.

**Census.** Re-derived and checked over every `u` at `m <= 26`:
- `U_t = T_t` for `t >= g_1+1` (then `L-t <= ell2`) and `U_t = W12(t)` for
  `t <= g_1`;
- `V_t = Wpure(d-t)` for `t <= d` and `V_t = T_{t-d}` for `t > d`;
- `Zp[t] = Wpure(t)` for `t <= h-2d`, else `T_{ell2-t}` with index in
  `[1,L-1]`;
- the `p`-identity
  `[a <= D_1] + #{t <= h-2d : t = a mod d} = floor((h-a)/d)`:
  for `a <= h-2d` both sides are `floor((h-a)/d)`; for `a > h-2d` both
  sides are `1` iff `a <= h-d = D_1` (and `0` otherwise), with
  `D_1 = g_0-1` if `g_1 >= 0` and `d-1` if `g_1 < 0`.
All pass. The two window `Zp` forms and the two `U`/`V` regimes are exercised
in both cases (e.g. `h-2d` is positive for small `d`).

**END-SPEC.** The proof consumes the identical matchings (`U_t = T_t`,
`V_t = T_{t-d}`, pure-phase count `c_h(a)+1` against `2c_h(a)` with
`c_h(a) >= 1`), then matches the slot pairs `(W12(t), Wpure(d-t))` against
`(T_t,T_{t+ell2})` in the order given by SLOT (legitimate by MATCH), matches
the non-`p` `Zp` words (which are exactly `T_s`, `s in [L-d, min(ell2,L-1)]`,
with surviving count `c_s = 1` since `m >= 3d`) and finishes the `p`-words
by the `p`-identity. The copy counts (`T_t`: `2 - 0 - [t <= L-1-d] >= 1`;
`T_{t+ell2}`: exactly the one surviving copy) are correct. Direct
independent check of the theorem (not only of its pieces): for every `u`
at `m <= 26` with TOP, `spectrum_L(S_{+d}) = spectrum_L(w+w)` and the same
for `S_{-d}`: 216 TOP instances (128 of them vacuous, i.e. `h >= 2d-1`),
all proportional. This is stronger than checking only the census pieces.

**The three `m = 19` instances.** `m = 19`, `L = 16`, `d = 2` gives
`h = 3 = 2d-1`, `g_0 = d` (empty TOP system) and `g_1 = 0` (no slots);
`r = 1`, so the end swaps are distinct from `P`. The exact solution sets
for both `u = 10` and `u = 01` are `{P, rot_{+2}(P), rot_{-2}(P)}`, with
`P[:14]110` and `01P[2:]` as displayed, all spectrum-proportional. The
explanation is correct: vacuous TOP makes the end swaps lag-valid, and the
prefix is lag-valid by the audited prefix slip-count proof. The only
instances in range with `h >= 2d-1`, `d = 2` and `r != 0` (so that the two
end swaps are distinct from `P` and from each other) are exactly
`m = 19, 21, 23`; for `d = 1` (`r = 0`) or `r = 0` (e.g. `m = 24`,
`L = 21`, `d = 2`) the three words coincide, which is why no other
multi-solution instance occurs.

## 3. C2-PREF-STRONG (item 3: PASS with repair R-O3ROT-1)

The identity is true on all tested data, but the proof as written covers
only `m >= 2d`, and the statement claims the whole `G < L` regime.

**What is correct.** For `m >= 2d` (`G >= d`): the head linear part
telescopes, `sum_{j<d} Delta_j(u_j + u_{j+r}) = sum_j (u_{j+r}^2 - u_j^2) = 0`;
the reads are `w_{(d+t-G) mod m} = w_{2d+t} = u_t` for `t < G-d`
(`2d+t < m`) and `u_{t-G}` for `t >= G-d`; with
`Q_G = sum_{j<d} Delta_j e_{j+G-d}` the linear tail plus `Q_G` cancels to
`2 sum_t e_t u_{t mod d}`; hence
`D_G = 2(sum_t z_t u_t - W_P) = -ham(z,P)` because `z ~ P`. The final
step `ham = 2W_P - 2 sum z_t u_t` is right. The packet verifier's Block G
checks exactly this range (`m < 2d` is skipped) and passes.

**The gap.** For `G < d` the two displayed steps fail: `(j-G) mod m` is
`j+d` only for `j < G` (for `j >= G` it is `j-G`), so the head sum does
not telescope, and `Q_G` has an extra range `j < d-G` with
`b_{j+G} = Delta_{j+G}`. Concretely at `m = 26`, `d = 20`,
`u = 00011111000111110001`, `z = 110010`, the claimed head term is `5`
(not `0`), and the tail plus `Q_G` is `-9`, not `2 sum e_t u_t = -4`; the
written proof does not apply.
The theorem itself is not refuted: the audit verifier checks
`D_G = -ham` for every `u` and every gap word at `m <= 16` (415,292
instances, 394,422 of them with `m < 2d`) and on fixed families at
`m = 17..20`, with no failure, and no counterexample is known. Repair:
the statement is narrowed to `m >= 2d`, and the case `G < d` is recorded
as OPEN with finite evidence only.

## 4. C2-ROT finite evidence (item 4: PASS with repairs R-O3ROT-2, R-O3ROT-3)

Independent reproduction with my own code (bit `i` = letter `i`, my own
rotation and enumeration):

- **Necklace convention.** With `u` up to rotation: `150` instances,
  `156` valid gap words, multi-solutions exactly `(19,16,2)`, `(21,18,2)`,
  `(23,20,2)` with `3` each. This matches the packet exactly.
- **Every `u`.** Over all `2^d` period words: `192` instances, `204` valid
  words; every valid word is `P` (`192`), `rot_{+d}(P)` (`6`) or
  `rot_{-d}(P)` (`6`), never another rotation, and every one has
  proportional spectrum. Multi-solutions again only at `m = 19, 21, 23`,
  for both `u = 01` and `u = 10`.
- **`m = 19` facts.** Both `u` give exactly the three words, `h = 2d-1`,
  empty TOP, proportional spectra.

So the finite statement is true and stronger than the packet states, but
the packet's counts `150`/`156` are in the labelled necklace convention,
which the note did not state (R-O3ROT-2). The note's parenthetical
"(in fact `P` or `rot_{+-d}(P)`)" is not tested by the packet verifier
(it only tests membership in the full rotation set); the audit verifier
confirms it over every `u`.

The uncommitted scratch census to `m <= 28` appears in Sec. 7 explicitly
labelled "heuristic context only, not evidence", which is acceptable, but
the ledger's "no counterexample to `m <= 28`" and Sec. 7's closing
"(none to `m <= 28` even uncommitted)" state it as a fact (R-O3ROT-3).
They are narrowed to the committed `m <= 24` range. My rerun does not
reproduce or rely on the scratch program.

## 5. Scope (item 5: PASS)

C2-ROT for arbitrary `z` is labelled OPEN (Sec. 7 and ledger); the
`G < L` multiset identity is OPEN (Sec. 6.2); `c >= 3` is untouched;
WORDS-LAG stays OPEN for `c = 2`; O3 stays OPEN and no leaf is upgraded
(Sec. 8, ledger). The C2-PREF narrowing of R-O3ROT-1 removes a claimed
proof, it does not add one. No scope violation: the note does not claim a
general lower bound or milestone completion, and it keeps source facts,
conjectures, finite computations and proofs distinct.

## 6. Packet verifier (item 6: PASS with repair R-O3ROT-1)

`python3 docs/research/verify_506_x10_o3_rot.py` reruns `OK: 98527 exact
checks passed` in about 8 s. Per-block counts (measured by importing the
module): A 8206, B 425, C 3307, D 8154, E 315, F 22, G 78098. The checks
are real computations against the displayed formulas, not restatements of
the conclusion:

- **Non-vacuity.** Block E performs 156 rotation checks and 156 spectrum
  checks on actual solutions (plus 3 aggregate counts); Block F rebuilds
  the exact three-element solution sets for both `u`; Block G runs 78,098
  prefix checks; Block C's slot test includes 1,044 nonzero
  defect vectors at `d <= 6`; in Block A's range (`m <= 20`) 20 TOP values
  are nonzero over every `u`, so the master-formula check has content.
- **Mutation tests.** Copies of the verifier (on reduced ranges) with a
  flipped sign or a dropped term in the checked formulas fail as expected:
  `b`-structure sign (2 failures), `TOP` sign in the master formula (2),
  dropping the `Zp` phases from the `p`-identity (8), a flipped prefix sign
  in Block G (766), and negated rotation membership in Block E (43). The
  checks are sensitive to the statements they test.
- **Coverage.** Block G skips `m < 2d` (R-O3ROT-1), Block E enumerates `u`
  up to rotation (R-O3ROT-2), and Block C's slot test only uses zero-sum
  `x in {-1,0,1}^d` (a subset of the lemma's hypothesis; the audit verifier
  widens it). These are coverage limits, not false checks.

## 7. Repairs applied to the note

- **R-O3ROT-1.** Theorem C2-PREF-STRONG narrowed to `m >= 2d`
  (equivalently `G >= d`); the verdict table, the introduction, the
  a-fortiori paragraph and the ledger say so, and `G < d` is marked OPEN
  with finite evidence only.
- **R-O3ROT-2.** The C2-ROT counting convention (`u` up to rotation, one
  representative per class) is stated in the verdict table and in Sec. 7;
  the audit verifier's all-`u` reproduction (`192`/`204`) is cited.
- **R-O3ROT-3.** The `m <= 28` scratch claims in Sec. 7 and the ledger are
  narrowed to the committed `m <= 24` evidence.

No proved theorem is weakened by these repairs beyond the unproved
`G < d` range of R-O3ROT-1, and no finite count changes.

## 8. Ledger

**Question.** Independent audit of the O3-rot packet: the rotation defect
(ROT-BQ), the end-swap lag formula (END-LAG), the mirror shift
(ROT-SHIFT), the slot lemma and window equalities (SLOT, MATCH), the
end-swap spectrum theorem (END-SPEC), the `m = 19` boundary explanation,
C2-PREF-STRONG, the finite C2-ROT evidence to `m <= 24`, the scope, and
the packet verifier.

**Result.** PASS with repairs R-O3ROT-1..3. All universal statements are
re-derived; every identity and census piece is reproduced over every `u`
(not only necklaces) by a from-scratch verifier (9,342,748 checks). The
C2-ROT finite evidence is reproduced exactly (`150`/`156`) and extended to
every `u` (`192`/`204`), with `P`/`rot_{+d}`/`rot_{-d}` the only valid
words and all spectra proportional. The one substantive repair is the
narrowing of C2-PREF-STRONG to `m >= 2d`; the `G < d` range is finite
evidence only. The `m <= 28` scratch claims are removed from the evidence
statement. O3 stays OPEN, no leaf upgraded.

**Epistemic class.** Independent audit (PASS with repairs). The universal
statements remain analytical proofs; the finite searches remain exact
computation, complete for their ranges, not proof beyond them. No Lean, no
milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; imported
WORDS-INT/ARC/BAL, TWO-ARC-CLASS with R-TWOARC-1..5, C2-FORM, C2-DEFECT
with R-O3C2-1..7, LAG-TILE and LAG-FIBRE at their audited scopes; all-words
fibre convention; binary alphabet in the finite part; `5m < 6L`.

**Evidence.** [verify_506_x10_o3_rot_audit.py](verify_506_x10_o3_rot_audit.py)
(9,342,748 checks, `OK`, about 3 minutes), the packet verifier rerun
(98,527 checks, `OK`, about 8 s), the per-block counts and mutation tests in
Sec. 6, and the re-derivations in Secs. 1--5.

**Failed approaches.** None needed against the packet's mathematics: no
counterexample and no refuted theorem was found. The issues found are a
proof gap at `G < d` behind a too-strong statement, an unstated counting
convention, and uncommitted scratch used in an evidence sentence; they are
recorded as repairs.

**Recommended next packet.** Prove `D_G(z) = -ham(z,P)` for `G < d` (the
`m < 2d` range), or find the first counterexample there; the audit
verifier's exhaustive `m <= 16` check and the fixed families at `m = 17..20`
are the evidence to extend. Then continue with arbitrary-`z` C2-ROT and
the `G < L` multiset identity.

**Branch and commit.** `research/506-s50-o3rotaudit-20261216`, based on
`origin/research/506-s50-o3rot-20261216` (`e9d9b31e`) with
`origin/optimal-noisy` merged in; this review, the independent verifier and
the repairs are committed there (signed commit; `Co-authored-by` per
AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O3ROT-1 to R-O3ROT-3; the universal theorems are re-derived, the finite evidence is reproduced and extended, and the one substantive repair narrows an unproved range).
