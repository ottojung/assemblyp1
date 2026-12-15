# Independent audit of the `H_SUM` / EQUIV / ETA-SUFF note (x10-r1-hsum-506.md, #506 milestone 2)

Audited note: [x10-r1-hsum-506.md](x10-r1-hsum-506.md) on branch
`research/506-s50-hsum-20261214` at `e6888751` (base `3ab01f19`).
The author of this audit wrote none of the audited note.
Audit branch: `research/506-s50-hsumaudit-20261214`, based on
`e6888751` with `origin/optimal-noisy` merged in.
Independent checker: [verify_506_x10_r1_hsum_audit.py](verify_506_x10_r1_hsum_audit.py)
(written from the definitions; shares no code with
`verify_506_x10_r1_hsum.py`; opposite balanced-partition placement,
larger classes last, is also tested).

Scope lock honored: exactly `eps = 1/20`, the `h = L = B` slice of
`R1 (3C)`, common read length `L`, estimator gets neither `h` nor `B`,
worst-case word-RAM `O(nL)`. No general lower bound and no milestone
completion is claimed; `H_SUM^eta` computability remains open.

## 0. Verdicts

| Item | Verdict | Summary |
|---|---|---|
| (1) `H_SUM(b,B0)` statement vs BRANCH-CHI/BST-GEN use | **PASS** | Verbatim from [x10-r1-sound-506.md](x10-r1-sound-506.md) §0.2; quantifiers and per-fixed-`b` reading match the branch use; partition placement caveat only (R-H2). |
| (2a) EQUIV forward: encoding, vanishing, sweep, linearity | **PASS** | Re-derived by hand (§2) and brute-forced independently (checker [B]: 12,620 target/class checks, exhaustive small cases, both partition placements, tight and scope `Lambda`). |
| (2b) EQUIV reverse: cost linear | **PASS** | Two linear correlations per read + prefix sums, `O(mL)` total (§3; checker [A]/[C]). |
| (3a) ETA-SUFF sufficiency (same `n0`, gates, `2^{-(u+4)}`) | **PASS** | Error budget re-derived exactly with `Fraction`s (§4; checker [D], `b = 1..500`); soundness unaffected (CHI gate). |
| (3b) "`eta` is strictly weaker / not EQUIV-strength" as originally defined (every `m`) | **FAIL as written → PASS with repair R-H1** | At `m = 1`, `|J|·eta <= 3/20 < 1/2`, so rounding recovers exact sums: the universal-`m` variant is EQUIV-strength (checker [G]). Repaired by restricting `H_SUM^eta` to the branch scale `m = n0(L,u)` (§5). |
| (4) FFT `Theta(log L)` overage at `n = n0` | **PASS** | Per-read FFT cost `L log2 L` vs linear budget `L`; ratio `log2 L` unbounded (checker [E], imported kind counts). Subsample remark is proof-relative, as stated. |

One load-bearing flaw was found, in item (3b) only: the original
§4.3 argument overlooked that its own universal-`m` definition
includes `m = 1`, where rounding collapses `eta`-accuracy to exact
sums. The repair (R-H1, applied to the audited note) restricts the
definition to the branch scale actually invoked, adds the
`n < n0` abstention clause needed for the work bound, and corrects
the "strictly weaker" wording. ETA-SUFF itself is unaffected.

## 1. Item (1): `H_SUM` statement matches its uses — PASS

[x10-r1-sound-506.md](x10-r1-sound-506.md) §0.2 states `H_SUM(b,B0)`
exactly as quoted in the audited note §1.3: every `L > L1`, anchor
`x in [1,B0]`, integer `b >= 1`, every input, exact normalized class
sums `S_J/|J|` of the balanced bounded partition of `A_x` in
worst-case `O(nL)`, constant depending only on `(b,B0)`. BRANCH-CHI
there fixes `b` and assumes `H_SUM(b,B0)`; BST-GEN (§0.1, §2) is the
statistical statement for estimators given exact sums. Lemma GAP-R
([x10-r1-gap-fix-506.md](x10-r1-gap-fix-506.md) §3, audited PASS in
[x10-r1-gap-fix-audit-506.md](x10-r1-gap-fix-audit-506.md)) restores
`gap_J >= (3/5)/b_max` for every `b`, `x`, which is the input ETA-SUFF
uses. Definitions agree: `F_a(u) = #{t : u_t = u_{t+x} = u_{t+x+a} = 1}`,
`X_J = (1/m) Σ_r (1/|J|) Σ_{a∈J} F_a(u⁽ʳ⁾)`, `A_x = Z_L ∖ {0,-x}`,
`M = ceil((L-2)/b)` consecutive classes, `b_max <= b`,
`b_min >= b_max - 1` (bounded note §2). Word-RAM has word size
`Theta(log(nL))` (bounded note §0), so counters up to `mL` are one
word; no hidden cost.

Two reading notes (not defects): (i) source `H_SUM` quantifies over
`b` inside but the branch fixes `b`; the per-fixed-`b` reading is the
one both notes use, and EQUIV is stated per fixed `b`. (ii) The
source fixes the size multiset (`b_min/b_max`) but the placement of
larger classes is pinned only by convention (larger first in the
source verifiers). EQUIV isolation needs only consecutiveness and
`|J| <= b`, so it is placement-independent (repair R-H2 records this;
checker [B] tests both placements).

## 2. Item (2a): EQUIV forward — PASS

Hand re-derivation (audited note §2.1): `S(b)` smallest even `> b`,
`beta = SL + S + 2`, `Lambda = max(beta + 2SL + b + 16, L1+2)`,
block A `u_{Si} = p_i, u_{Si+1} = 1`, block B `u_{beta+Sj} = q_j`,
anchor `x = 1`, targets `a_k = beta - 1 + Sk`.

- **Scope.** `H_SUM` quantifies over *every input* (arbitrary binary
  read tuples), so the single arbitrary binary word `u` of length
  `Lambda > L1` is a legal input; membership in `R1 (3C)` is not
  required (the hypothesis is about computing sums on presented
  reads, and runtime is worst-case over inputs). Anchor `1 ∈ [1,B0]`
  for `B0 >= 1`. For `L <= L1` naive `O(L^2) <= L1·L = O(L)`.
- **Support of `v_t = u_t u_{t+1}`.** Nonzero only at `t = Si`
  (value `p_i`), plus `t = Si+1` when `S = 2` (value `p_{i+1}`,
  `p_L := 0` since `u_{SL} = 0`); for `S >= 4`, `u_{Si+2} = 0` because
  `Si+2` is at neither block-A offset `0/1 mod S` nor in block B.
  Block-B positions have `u_{t+1} = 0`. Checker [B] verifies the
  support claim on every instance.
- **No wrap / outside block A.** For `a' ∈ J_k`, `|a' - a_k| <= b-1 < S`.
  Third position `s = Si + 1 + a'`: max `<= beta + 2S(L-1) + b < Lambda`
  (the note's displayed equality is off by one in the safe direction);
  min `>= beta - b + 1 >= SL + 3`, outside block A. In block B,
  `u_s = q_j` iff `s = beta + Sj`, forcing `j = i + k` and `a' = a_k`;
  `i + k >= L` lands in zero padding, matching zero extension in `c_k`.
- **Residual `S = 2` terms.** `b = 1` forces singleton classes, and
  `t = 2i+1` has third position `beta + 2(i+k) + 1`, odd offset in the
  B region where `u = 0`. Correct.
- **One target per class.** Targets differ by `S > b >= |J|`; a class
  is consecutive in `A_1 = {1,…,Lambda-2}` (no interior hole at
  `x = 1`), so two targets in one class would differ by `<= |J|-1 < S`,
  contradiction.
- **Linearity.** Constructing `u` costs `O(Lambda) = O(SL) = O(L)`
  (`L > L1`, fixed `b`); partition boundaries and the monotone target
  sweep cost `O(Lambda)`; recovery `c_k = |J_k| · (S_{J_k}/|J_k|)_c` is
  one multiplication by `<= b`, values `<= L`, one word. Total `O(L)`.

Checker [B] brute-forces `F` by definition (via the [A]-verified
support identity, sparse) for exhaustive `p,q` at `L <= 3` and
patterned larger cases, `b = 1..10`, tight and scope `Lambda`, both
partition placements: `F_{a_k} = c_k`, class sum `= c_k`, all other
class lags `0`, one target per class.

## 3. Item (2b): EQUIV reverse — PASS

`F_a = Σ_t v_t u_{t+x+a}`, `v_t = u_t u_{t+x}`: one `O(L)` scan per
read. With `R_s = Σ_t v_t u_{(t+s) mod L}`, `R_s = c_s + c'_{L-s}`
(`c` = linear corr of `(v,u)`, `c'` of `(u,v)`, `s = 0` term empty):
two BIN-CORR calls per read, `O(L)` each by (ii). `F_a = R_{x+a}`.
Accumulate `m` profiles in `O(L)` counters (streaming), prefix sums
over `A_x` in increasing order give all class sums in `O(L)`, divide
by `m|J|`. Total `O(mL)` worst-case, constant depending only on `b`
(for the partition). Checker [A] verifies the split identity and
`F_a = R_{x+a}` for all lags on finite instances; [C] verifies
direct-vs-two-correlation class sums agree.

## 4. Item (3a): ETA-SUFF sufficiency — PASS

Re-derived with exact `Fraction`s (checker [D]):

- `gamma = min_J gap_J >= (3/5)/b_max >= 3/(5b)` (GAP-R, imported audited).
- `eta = 3/(20b) = gamma_min/4`. If `argmax X~ ≠ J*`, some competitor
  has `X~_J >= X~_{J*}`, hence `X_J - X_{J*} >= -2eta` (each `|X~ - X| <= eta`),
  so deviation `>= gamma - 2eta >= 3/(5b) - 3/(10b) = 3/(10b) =: t0`.
- Bernstein (imported (S-BERN)) with `σ² = 2000L` (I-VAR),
  `M = 2L`, `2t0/3 <= 1/5` (`b >= 1`): rate
  `t0²/(2L(2000+1/5)) = 9/(400040 b² L)` per read. At
  `n0 >= 10⁷ b² L (u + ln L)`: exponent `>= (90000000/400040)(u+lnL) >= 224(u+lnL)`.
- Domination: `224(u+lnL) >= (u+5)ln2 + ln(2L)` via certified
  `ln2 < 7/10`, `ln3 > 69/100` (exact series bounds, checker [D]):
  difference `>= 81957/100 > 0` at worst point `u = 3`, `lnL = 69/100`,
  increasing in both. Stage-1 failure `<= 2^{-(u+5)}`.
- Refinement unchanged (exact inside class): coefficient
  `2401/18229410`, `×10⁷ >= 1317`, failure `<= 2^{-(u+5)}`.
  Total stage failure `2^{-(u+4)}`; with peak `2^{-(u+4)}` and CHI
  completeness `(5/8)2^-u`, BRANCH-CHI total `(3/4)2^-u`.
  Gate `n0 <= 2·10¹⁵ b² N*` unchanged (I-GATE).
- **Soundness.** Eta-accuracy only changes which candidate is
  produced; `(P-sound)` rests on the `CHI_u` verifier applied to the
  output (imported unconditional), so no soundness step consumes the
  approximation. Dependence between peak and stage reads is harmless:
  `{peak correct} ∩ {stage at x fails} ⊆ {stage at x fails}`, bounded
  marginally.

## 5. Item (3b): the flaw and repair R-H1 — FAIL as written, PASS with repair

As originally defined (`H_SUM^eta` for every supplied tuple, §1.3
pre-repair), take `m = 1`: each `X_J` is an integer divided by
`|J| <= b`, and an `eta`-accurate `X~_J` satisfies
`| |J| X~_J - (integer) | <= |J| eta <= 3/20 < 1/2`. Rounding recovers
the exact class sums in `O(L)`, so EQUIV forward applies unchanged:
universal-`m` `H_SUM^eta` ⟺ linear BIN-CORR ⟺ exact `H_SUM` (per
fixed `b`). Checker [G] demonstrates the rounding recovery on finite
instances for `b = 1..8` (174 recoveries at worst-case `±eta`).

The original §4.3 missed the `m = 1` case (it argued only from the
branch invocation `m = n0` and from replication). Repair R-H1,
applied to the audited note:

- `H_SUM^eta` is now quantified **only** at the branch scale
  `m = n0(L,u) = ceil(C_s L (u + ln L))`, `C_s = 10⁷ b²` — the only
  scale BRANCH-CHI invokes (stage 1 at `xhat` on `n_cap = n0` reads
  when `n >= n0`).
- The branch abstains for `n < n0`, preserving the `O(nL)` work bound
  (no completeness is required below `N_q >= n0`).
- §4.3 now states the universal-`m` collapse explicitly, shows the
  replication route at `m = n0` costs `O(n0 Lambda)` (superlinear, so
  no linear convolution), and claims only formal weakness with
  strictness open — not proved non-equivalence.

With R-H1, ETA-SUFF and its corollary stand as stated. The
branch-scale hypothesis remains open; exact `H_SUM` remains
EQUIV-equivalent to linear BIN-CORR; the universal-`m` eta variant
is now recorded as EQUIV-strength, not as the weakening.

## 6. Item (4): FFT overage — PASS

Full-profile FFT per read costs `Theta(L log L)` operations (imported
audited kind (ii)); the scope budget per read is `O(L)`. Ratio
`log2 L` (checker [E], exact for `L = 2^k`) is unbounded in `L`, and
at the completeness threshold `n = n0` the stage-1 cost is
`Theta(n0 L log L)` against required `O(nL)`: overage `Theta(log L)`.
Subsampling to `m = Theta(L(u+lnL)/log L)` makes the audited
Bernstein exponent `Theta((u+lnL)/log L)`, so the union bound
`2L exp(-Theta((u+lnL)/log L))` does not vanish at fixed `u` — a
statement about the audited proof shape, correctly labelled
proof-relative in the note, not a lower bound.

## 7. Independent checker and branch verifiers re-run

`verify_506_x10_r1_hsum_audit.py` (no shared code; standard library +
`Fraction` only; direct triple definition as ground truth):
**154,802 exact checks pass** — [A] profile identities (2,844),
[B] reduction brute force (12,620 target/class checks; exhaustive
`L <= 3`, patterned to `L = 15`, `b = 1..10`, both partition
placements, tight and scope `Lambda`), [C] reverse identity (144),
[D] eta budget (`b = 1..500`, coefficients 224/1317 re-derived,
domination `81957/100`), [E] op-count shapes, [F] spacing/partition
facts, [G] `m = 1` rounding collapse (174 recoveries).
Finite checks are evidence for listed instances; the universal
statements are proved in §§2–4 above and in the audited note.

Branch verifiers re-run: `verify_506_x10_r1_hsum.py` — 25,574 exact
checks pass; `verify_506_x10_r1_hsum_timing.py` — illustrative
timings reproduced (fixed-lag scans linear in `nL`; full-profile
bitset quadruple per doubling; profile-to-class-sums double per
doubling). Timings are not used in any verdict.

## 8. Repairs applied (signed commit on this branch)

- **R-H1** (load-bearing): branch-scale restriction of `H_SUM^eta`
  in §1.3, `n < n0` abstention in §3 corollary, §4.3 rewrite with the
  `m = 1` collapse, and "strictly weaker" → "formally weaker,
  strictness open" in §0/§5.
- **R-H2**: §2.1 note that isolation is independent of balanced
  partition placement; checker tests both placements.

Not repaired (not small edits, and not claimed): an `O(nL)` algorithm
for the branch-scale eta sums (`H_SUM^eta` computability stays open);
`B > L` completeness; leaf O3 proper.

## 9. Ledger

- **Question.** Independent audit, before merging into
  `optimal-noisy`, of the #506 milestone-2 `H_SUM` result at exactly
  `eps = 1/20`: statement match, both EQUIV directions, ETA-SUFF
  error budget, FFT overage.
- **Result.** Item (1) statement **PASS**; EQUIV forward and reverse
  **PASS** (exact `H_SUM(b,B0)` ⟺ worst-case linear-time binary
  cross-correlation for every fixed `b`; neither proved nor refuted).
  ETA-SUFF sufficiency **PASS** (`eta = 3/(20b)`, surviving deviation
  `3/(10b)`, exponent `>= 224(u+lnL)`, same `n0`/gates/allocation).
  The original "eta is strictly weaker (universal `m`)" claim
  **FAIL as written**, repaired by R-H1 to the branch-scale
  hypothesis (universal-`m` eta is EQUIV-strength by `m = 1`
  rounding). FFT overage **PASS**. `H_SUM^eta` (branch-scale)
  computability remains open; no milestone completion; leaf O3
  untouched.
- **Epistemic class.** Research audit. Audited theorems are proved
  here / in the audited note from imported audited facts (GAP-R,
  I-VAR, I-PEAK, I-CHI, I-GATE, I-KINDS) plus (S-BERN); finite checks
  are verified-finite evidence only. No Lean/kernel check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)`
  at `h = L = B`, `L > L1`, `x in [1,B0]`; word size
  `Theta(log(nL))`; per-fixed-`b` reading of `H_SUM`.
- **Evidence.** Hand re-derivations (§§1–6);
  `verify_506_x10_r1_hsum_audit.py` (154,802 independent exact
  checks); branch verifiers re-run (25,574 + timing scan);
  `git merge-tree` into `origin/optimal-noisy` clean;
  `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** None abandoned in this audit beyond the
  note's own §4.3 universal-`m` argument, refuted by the `m = 1`
  rounding (checker [G]) and replaced by R-H1. No `O(nL)` eta-sum
  algorithm is exhibited; FFT remains `Theta(log L)` over budget at
  `n = n0` (imported kinds, proof-relative subsample remark).
- **Recommended next packet.** (a) Branch-scale `H_SUM^eta`
  computability: an `O(mL)`, `O(L)`-space algorithm at `m = n0` to
  error `3/(20b)` outside kinds (i)–(iv) and refuted first stages, or
  a proof that even the branch-scale version is EQUIV-strength;
  (b) length-`h` accepting certificate for `B > L`; (c) `X9'` on
  `R1reg ∖ W_R1`. Merge the repaired `hsum` note into
  `optimal-noisy` once this audit is reviewed.
- **Branch and commit.** `research/506-s50-hsumaudit-20261214`,
  based on `e6888751` with `origin/optimal-noisy` merged; signed
  commits (Otto Jung, GPG `-S`), co-authored by the managed audit
  agent identity; pushed to origin (verified with `git ls-remote`);
  no merge into `main`; no GitHub post.
