# #506 milestone 3: independent review of the first 5% Lean files (15dd634)

Reviewer packet: independent review of `origin/research/506-s49-leanlb-20261211`
at `15dd6345e1278f99cc66beb26c5a7f30c3313212` — `AssemblyP1/Noisy5ChannelAlgebra.lean`,
`AssemblyP1/Noisy5AdjacentLower.lean`, their registration in `AssemblyP1.lean`,
[noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md) and
[verify_506_noisy5_algebra.py](verify_506_noisy5_algebra.py). The reviewer did
not write these files. Scope lock (unchanged): exactly `eps = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre truths,
`h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads of common
length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`, worst-case
word-RAM `O(nL)`. This review proves nothing new about the algorithm (milestone 2
is open) and claims no milestone completion.

## Verdict summary

| Item | Verdict |
|---|---|
| 1. Build, no `sorry`/`admit`/new axiom | **Pass for the two new modules.** The detached `/home/lubko/leanbuild-s49` output is **not** a complete full build (below), but its targeted closure for the two modules is current w.r.t. 15dd634 sources, both files re-elaborate and recompile fresh, and all 41 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. Root `AssemblyP1.lean` was **not** locally build-verified (29 unrelated direct imports have no oleans in the shared build); registration names were verified by importing the modules directly. CI `lake build --wfail` on a complete checkout remains the integrator's check. |
| 2. Faithfulness | **Pass with two qualifications.** Channel, inverse, moments, adjacent pair, KL bound, testing step and the packaged `B^4 log(1/delta)/(684 v5 L) <= n` bound (for `B > L`) all say what the note claims, for every `Feasible5` estimator. Qualifications: (a) `Feasible5` is the *finite-output* analogue of milestone 1's `Feasible`; no noisy unrestricted-kernel equivalence is formalized (see §2.5). (b) `Nstar5_lower` is conditional on an existence argument `h`; the unconditional content is `feasible5_lower`, and discharging `h` waits for milestone 2 (acceptable at this stage, §2.6). The `B = L` lower bound is correctly left open (§2.7). |
| 3. Style / integration | **Pass.** Naming, imports/opens, docstrings, `#print axioms` pattern and root registration (imports after the milestone-1 endpoint import, axiom block at the end) mirror the milestone-1 files. The only true parallel-lemma duplication is the 7-line rational `sum_product_q`; `Feasible5`/`Nstar5`/`noisy5Law` are law specializations tied to the originals, not rival models. One trailing-whitespace nit repaired on this branch. No `MainResults`/`Headlines` addition — consistent with milestone 1, whose lower-bound core is also absent there; manuscript integration is milestone 4. |

Required repairs before merge: **none blocking**. Three prose clarifications and
the whitespace nit were applied on this audit branch (based on 15dd634) in
commit `7c9c2e8` and re-built; they are listed in §4. The reviewed branch was
not edited.

## 1. Build and axioms

Setup note: the reviewer worktree directory was empty at start; the reviewer
cloned the repository into it, fetched `origin/research/506-s49-leanlb-20261211`,
and branched `research/506-s49-leanaudit-20261211` from 15dd634. Sources of the
two modules and `AssemblyP1.lean` are byte-identical to the clean `leanlb`
worktree at 15dd634 (verified by `diff`).

**The detached full build is incomplete — not reused as full-build evidence.**
`/home/lubko/leanbuild-s49/full-build.log` (1249 lines, last modified 07:12 UTC,
static since) contains no `Build completed successfully` line, no `error:`
lines, and no `Noisy5` mentions; it ends mid-replay at `[9032/10015]`. The job
denominator changes along the file (3188, 9241, 9992, 10015, …), i.e. several
appended lake invocations, not one full build. The shared
`AssemblyP1.olean` is dated Dec 10 22:19, i.e. before the reviewed commits, and
29 direct imports of `AssemblyP1.lean` have no oleans in the shared build
(first hit by `lake env lean AssemblyP1.lean`:
`AssemblyP1.CleanFrequencyFilter` object file does not exist). Starting a new
full build was therefore neither possible to justify from that log nor
necessary for the two-module question.

**Targeted evidence (all commands run in this worktree, `.lake/build` symlinked
to the shared build, packages symlinked as in `leanlb`):**

1. `lake build --no-build AssemblyP1.Noisy5ChannelAlgebra AssemblyP1.Noisy5AdjacentLower`
   — exit 0, `All targets up-to-date (9149 jobs)`, with both Noisy5 modules
   replayed and their printed axiom reports listing only the standard three.
   Lake trace hashes therefore match the 15dd634 sources for the two modules
   and their dependency closure. (Touching the sources does not force a rebuild
   — Lake keys on content hash — so this was supplemented by fresh compilation.)
2. `lake env lean AssemblyP1/Noisy5ChannelAlgebra.lean` and
   `lake env lean AssemblyP1/Noisy5AdjacentLower.lean` — both exit 0, no
   warnings or errors, printed axiom reports standard. Independently,
   `lake env lean -o <scratch>.olean <file>` recompiled both modules to fresh
   oleans (exit 0). This is a genuine kernel re-check of both files at 15dd634.
3. Axiom sweep over **every** theorem (not only the printed endpoints):
   a scratch file importing both modules with `#print axioms` for all 41
   theorems (16 + 25, parsed from the sources) — exit 0, every report is a
   subset of `{propext, Classical.choice, Quot.sound}` (in fact exactly that
   set), no `sorryAx`.
4. Text search: no `sorry`, `admit`, or `axiom` declaration in either file
   (the only occurrences are the `#print axioms` endpoint reports).
5. Repository's own checks: the in-file and root `#print axioms` pattern is the
   repo mechanism for these modules (the CI external axiom-audit tool and
   `scripts/audit_issue209_axioms_full.py` are heavy/full-library or
   module-specific to issue #209 and were not run; the sweep in (3) is the
   same `#print axioms` mechanism applied exhaustively to the reviewed files).
   Reviewed commits are Otto-signed with contributor co-author trailers;
   `verify-otto-commit` passes on 15dd634.
6. `python3 docs/research/verify_506_noisy5_algebra.py` — exit 0,
   `OK: 1247 checks passed`, output identical to the note's §6 record.
   The reviewer's own verifier (below) also passes.

Root registration caveat: `lake env lean AssemblyP1.lean` fails immediately on
the missing `CleanFrequencyFilter` olean (unrelated to Noisy5; 29 direct
imports lack oleans). The four root `#print axioms ...Noisy5...` names and the
two root imports were instead verified textually and by direct module import
(the sweep in (3) prints exactly those qualified names). A complete
`lake build` (CI `--wfail`) still has to confirm the root file end-to-end.

Epistemic class of §1: kernel-checked (fresh elaboration/compilation) for the
two modules; source-text checks for the root registration.

## 2. Faithfulness

### 2.1 Channel and inverse — pass

`noisy5Law S L := noisyLaw (1/20) S L` definitionally
(`Noisy5AdjacentLower.lean:52`), and `K5_cast_real` (line 51) proves
`((K5 a b : ℚ) : ℝ) = baseChannel (1/20) a b` with `baseChannel eps x y =
if x = y then 1-eps else eps/3` (`NoisyReadModel.lean:11`), i.e. `19/20` on the
diagonal, `1/60` off it. This is exactly milestone 1's channel at `eps = 1/20`;
no parallel read law is introduced (`noisyLaw` is `transform eps (readLaw S L)`,
uniform start, then the symmetric channel — the scope-lock model).
`K5_mul_M5`/`M5_mul_K5` (lines 60/66) prove `M5` (59/56 diagonal, -1/56 off) is
the two-sided entrywise inverse over ℚ, kernel-checked and independently
recomputed exactly in the review verifier.

### 2.2 Debiased moments `V`, `U` — pass

`chanExp5_debias` (line 80): `E[M5 a Y | clean c] = 1` if `c = a` else `0`.
`chanExp5_debias_sq` (line 88): second moment `3307/3136` (match) / `59/3136`
(differ). `chanVar5_debias` (line 95): variance `171/3136` / `59/3136`
(indeed `3307/3136 - 1 = 171/3136`). These agree with
[dense-split-certificate-506.md](dense-split-certificate-506.md) §2 and
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) §1 (both state
`V = 3307/3136`, `U = 59/3136`, `alpha = 59/56`), and with
[moment-reconciliation-506.md](moment-reconciliation-506.md) §4
(`M = K^{-1}`, 59/56, -1/56). The note's remark that the packet-named
`monotone-lap-certificate-506.md` does not exist on main is correct (checked:
no such file). Read-level forms `read_debias_unbiased` (line 121) and
`read_debias_second_moment` (line 152) state the product unbiasedness and the
`V`/`U` factorisation over matching/differing positions exactly as claimed.
One presentational note: `chanExp5` is a rational expectation over `K5`, not
the real law; the identities cast to the real channel via `K5_cast_real`, which
is all the note claims at this stage.

### 2.3 Adjacent pair, primitivity, fibre, `InClass` — pass

For `2 <= L <= g`, `S0 = runGenome (g-1)` (length `g`, `A^(g-1)C`) and
`T0 = runGenome g` (length `g+1`, `A^gC`) are shown in class at ceiling `g+1`
by the milestone-1 lemmas `CleanBoundaryL.runGenome_mem_class_of_le(_')`
(primitive via `run_primitive`, length bounds, `spectrumFibreCard _ L = 1` via
`fibre_one_positive`) — reused verbatim, not re-proved. `InClass B L S` is
milestone 1's class definition (`CleanBoundaryL.lean:451`): primitive,
`L <= S.len <= B`, singleton `L`-spectrum fibre. The clean read laws differ
(`readLaw S0 L ≠ readLaw T0 L`, via `SingletonLengthSeparation.equal_law_rotation`),
which is what the output-mass disjointness step needs. Edge cases check out:
`g = L` is allowed (pair lengths `L`, `L+1`, ceiling `B = L+1 > L`).

### 2.4 Per-read KL bound — pass

`noisy5Law_runGenome_eq` (line 135; hypothesis `L <= m+1`, used only there):
`q_j = P0 (1 + Z5/j)` with `ratio5 ∈ {57, 1/57, 1}` — independently re-derived:
`K_C(a)/K_A(a)` is `57` at `a = C`, `1/57` at `a = A`, `1` else.
`one_add_Z5_div_ge` (line 162): `1 + Z5/j >= 1/57` for `j >= L`.
`inc5_mean`/`inc5_second` + product marginals give
`Z5_second_moment` (line 246): `E_{P0}[Z5^2] = L * v5`, `v5 = 45472/855`
(re-derived exactly: `(19/20)(56/57)^2 + (1/60)56^2 = 45472/855`).
Hence `noisy5_adjacent_chiSq_le` (line 316):
`chi^2(q_g, q_{g+1}) <= 57 L v5 / (g^2 (g+1)^2)` (termwise
`1/(1+Z/(g+1)) <= 57`), and `noisy5_adjacent_kl` (line 384):
`divergence q_g q_{g+1} <= ` the same bound via the reused
`CleanSharpLower.kl_le_chiSq`. Direction verified:
`divergence p q` in `EmpiricalDivergence` is `KL(p ‖ q)`, so this is
`KL(q_g ‖ q_{g+1})` as claimed. Exact chi-square values for
`(L,g) ∈ {(2,2),(2,3),(3,3),(3,4)}` from the reviewed verifier (reproduced)
and two further cases `(2,5)`, `(4,4)` from the review verifier are all
`<=` the bound; e.g. at `L = g = 2` the bound is `22736/135 > 1`, confirming
the note's reason for not applying the clean `kl_testing_lower` (`C <= 1`).

Testing step: `exp_neg_half_divergence_le_hellinger` (line 394) is Jensen for
`log` (`exp(-KL/2) <= rho`); `testing_lower_of_divergence_le` (line 441) gives
`log(1/(4δ)) <= C·n` from `KL <= C` with no `C <= 1` hypothesis, via the reused
`AssemblyMinimax.iid_binary_risk` (`rho^(2n) <= 4 * max-error`; constant 4
verified against its statement). Hypotheses are explicit and discharged in the
application: both laws everywhere positive (`noisy5Law_pos`), `0 < δ`, test
values in `[0,1]`. The note's original sentence "needs no side condition" was
imprecise on exactly this point; repaired in `7c9c2e8`.

Packaged constants re-derived: `(g+1)^2 <= 4g^2` for `g >= 1` turns the KL
bound into `228 L v5/(g+1)^4`; with `log(1/δ)/3 <= log(1/(4δ))` iff
`δ <= 1/8` (equality at `δ = 1/8`), `3 * 4 * 57 = 684` and
`684 * v5 = 181888/5`. So `noisy5_randomized_minimax_lower` (line 542) proves
exactly `B^4 log(1/δ)/(684 v5 L) <= n` with `B = g+1`, uniformly in
`2 <= L <= g`, `0 < δ <= 1/8`; no hidden largeness assumption on `B`, `L`, `n`.

### 2.5 Every feasible estimator — pass, with the finite-support qualification

`Feasible5` (line 629) is token-for-token `CleanMinimaxDefinition.Feasible`
with `circularReadPMF` replaced by `noisy5Law (1/20)` and the bound-variable
name `Cfin` for `C` (verified mechanically by the review verifier): finite
output set, nonnegative kernel summing to 1 on it, error mass `<= δ` on every
truth in `InClass B L` under iid `tupleLikelihood (noisy5Law S L)`. The
randomized-to-binary-test reduction (`noisy5_randomized_testing_lower`, line
477) is the clean proof pattern (`outputMass_add_error`,
`outputMass_add_le_one` for the two distinct rotation classes) and needs the
error bound only on the two adjacent truths, so the `Feasible5` hypothesis is
stronger than necessary — the theorem quantifies over at least every
milestone-1-sense feasible estimator, including deterministic ones (a
deterministic estimator induces such a kernel exactly as in the clean
`deterministic_feasible`; that wrapper lemma for the noisy law is not in these
files but is not needed for the lower-bound statement).

Qualification: milestone 1's Lean `Nstar` also uses the finite-output
`Feasible`; the equivalence with *unrestricted* (countably supported) kernels
is the separate clean theorem `CleanUnrestrictedComparator.feasible_iff`. No
noisy analogue is formalized in the reviewed files, so as formalized the bound
covers finite-support kernels verbatim, and unrestricted kernels only modulo
that transfer. The transfer proof is law-generic in structure (move
out-of-class mass to a default genome; the only law-specific step is
nonnegativity of `tupleLikelihood`, here from `noisy5Law_isPmf`), so this is a
mechanical follow-up, not a mathematical gap in the testing bound. The note
now states this explicitly (`7c9c2e8`). Acceptable for milestone 3's
algorithm-independent part; recommended as an explicit small packet before any
claim is phrased over unrestricted comparators.

### 2.6 `Nstar5` existence argument — acceptable here, must be discharged later

`Nstar5 B L δ h := Nat.find h` with `h : ∃ n, Feasible5 B L n δ` (line 639)
mirrors `CleanMinimaxDefinition.Nstar` exactly, including the conditional
shape (there too the docstring notes the witness is logically irrelevant; the
value is independent of the proof by proof irrelevance). `Nstar5_lower`
(line 663) is therefore honestly conditional: *if* some feasible sample size
exists, the least one pays the bound. The unconditional, load-bearing content
is `feasible5_lower` (line 647): **every** feasible `n` at `B > L` pays it,
with no existence hypothesis. For milestone 3 this conditional form is
acceptable — indeed it is milestone 1's own convention — provided nobody cites
`Nstar5_lower` as an unconditional finite lower bound on a threshold whose
existence is still milestone 2. The note does not: its claim table labels the
row "kernel-checked conditional" and §5 assigns discharging `h` (via the
milestone-2 algorithm's `Feasible5` upper bound) to the remaining work. Before
milestone 3 is claimed complete, that discharge is mandatory, ideally with the
noisy `deterministic_feasible` wrapper and the unrestricted-kernel transfer.

### 2.7 `B = L` — correctly left open

No proved *unrestricted* noisy sample lower bound `Ω(L(t + log L))` at `B = L`
was found on main either: the scale appears as sufficient budgets for
subclasses ([filtered-spectrum-506.md](filtered-spectrum-506.md),
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) §2) and as benchmark
expectation ([filtered-unique-window-506.md](filtered-unique-window-506.md)
§6, [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
§1). The restricted-access coordinate bounds in
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md) §§2–6
(the #532 lineage cited by the filtered notes) bound partial-coordinate
access models and raw-symbol inspections, not unrestricted sample counts, so
they cannot be formalized *as* the missing statement without a model change
the scope lock forbids. The clean `B = L` threshold (exactly one read) indeed
does not transfer to 5% noise. Leaving `B = L` open is the faithful choice;
it remains required work before milestone 3 completion (competitiveness at
`B = L` needs a lower bound on `N*`), as the note's §5 records.

Hypotheses inventory (nothing hidden beyond the above): `2 <= L`; `L <= g`
resp. `L < B`; `0 < δ <= 1/8` for the packaged forms (`δ <= 1/8` used only for
`log(1/δ)/3 <= log(1/(4δ))`; the testing form needs only `0 < δ`); positivity
of both laws for the Jensen step (discharged); `L <= m+1` for the density
formula (discharged at both uses); finite-support kernel for `Feasible5`;
existence `h` for `Nstar5` only.

## 3. Style and integration

Consistent with milestone-1 files: module-per-topic naming
(`Noisy5ChannelAlgebra`, `Noisy5AdjacentLower`, namespaces matching files);
`5`-suffixed specializations (`K5`, `M5`, `noisy5Law`, `Feasible5`, `Nstar5`,
`v5`) mirroring the clean names they specialize; `open` lists and broad
`Mathlib.Tactic` import as in `CleanBoundaryL`/`CleanSharpLower`; docstrings on
definitions and principal theorems stating scope and non-goals; `#print axioms`
endpoints in-file and in the root; root imports placed directly after the
milestone-1 endpoint import `CleanRAMResults` and root axiom reports appended
at the end of `AssemblyP1.lean` under a milestone-3 comment. All note line
references to declarations were verified against the files (review verifier).
The reused objects are the milestone-1 ones (`DNAGenome`, `DNARead`,
`baseChannel`, `noisyLaw`, `readLaw`, `runGenome`, `InClass`, `outputMass`/
`errorMass`, `tupleLikelihood`, `divergence`, `hellinger`,
`CleanSharpLower.kl_le_chiSq`, `AssemblyMinimax.iid_binary_risk`); new
definitions (`K5`, `M5`, `chanExp5`, `debias5`, `readK5`, `base5`, `ratio5`,
`inc5`, `Z5`, `v5`) are the rational/local notation the proof needs, each tied
to the originals (`K5_cast_real`, definitional unfoldings). Two near-twins:
`sum_product_q` (the ℚ instance of `NoisyReadModel.sum_product` — genuine but
justified duplication, 7 lines) and `Feasible5`/`Nstar5` (forced by the clean
definitions hardcoding `circularReadPMF`; a future law-parameterized `Feasible`
could unify them, but touching milestone-1 definitions to do so now would be
worse). Minor nits: `prod_expect_single/pair` lack docstrings; one trailing
whitespace (repaired). No `Headlines`/`MainResults` entries — matches
milestone 1, where the lower-bound core likewise lives only in supporting
modules; endpoint promotion belongs to milestone 4.

## 4. Repairs made on this audit branch (commit `7c9c2e8`, based on 15dd634)

1. `Noisy5ChannelAlgebra.lean:137`: removed trailing whitespace (rebuild
   re-verified: `lake build` of both modules, exit 0).
2. Reviewed note §1: state that `Feasible5` is the finite-output analogue and
   that no noisy unrestricted-kernel equivalence is formalized.
3. Reviewed note §3: "needs no side condition" → "needs no `C ≤ 1` side
   condition (both laws everywhere positive and `0 < δ` still hypotheses,
   discharged by `noisy5Law_pos`)".
4. Reviewed note §4: add that the #532 restricted-access bounds do not supply
   an unrestricted `B = L` sample lower bound.

No mathematical statement was changed; no repair to any proof was needed.

## 5. What remains (unchanged from the reviewed note, plus review additions)

1. Milestone 2's 5% algorithm: `Feasible5` upper bound at the matching scale
   (discharges the `h` in `Nstar5`) with worst-case `O(nL)` word-RAM runtime.
2. Noisy unrestricted-kernel equivalence (transfer of
   `CleanUnrestrictedComparator.feasible_iff`) and/or a noisy
   `deterministic_feasible` wrapper, before phrasing lower bounds over
   unrestricted comparators.
3. `B = L` noisy lower bound (needs a proof first; §2.7).
4. Complete-checkout `lake build --wfail` incl. root `AssemblyP1.lean`
   (not locally verifiable here, §1), then manuscript integration (milestone 4).

## 6. Review verifier

[verify_506_noisy5_review.py](verify_506_noisy5_review.py) (run from repo root;
exact rational arithmetic plus source-text checks): re-derives the channel,
inverse, `V`, `U`, variances, ratios, `v5`, `684 * v5` and `(g+1)^2 <= 4g^2`
from `eps = 1/20`; checks exact chi-square `<=` bound and the density formula
for `(L,g) ∈ {(2,2),(2,3),(3,3),(3,4),(2,5),(4,4)}` (float KL values are sanity
only); checks absence of `sorry`/`admit`/axiom declarations, theorem counts
(16 + 25), note line references, root registration, the token-level
`Feasible5`/`Feasible` mirror, `InClass`, and the `Nat.find` shape of
`Nstar5`/`Nstar`. Recorded output: `OK: 1495 checks passed`. The reviewed
packet's verifier was also re-run: `OK: 1247 checks passed`, matching its note.

| Claim | Status |
|---|---|
| Two modules build; no `sorry`/`admit`/new axiom (41-theorem sweep) | **kernel-checked by reviewer** (fresh elaboration + scratch oleans + targeted lake build) |
| Detached full build complete / root builds locally | **not established** — log incomplete, 29 root imports missing oleans; CI check outstanding |
| Channel = `baseChannel (1/20)`; `M5` inverse; `V`, `U`, variances; read-level forms | **kernel-checked** (reviewed) + exact recomputation (reviewer) |
| Adjacent pair primitive, singleton fibre, in `InClass (g+1) L` | **kernel-checked** (reused milestone-1 lemmas) |
| `KL(q_g‖q_{g+1}) ≤ 57 L v5/(g²(g+1)²)`; Jensen testing form | **kernel-checked** |
| `B⁴log(1/δ)/(684 v5 L) ≤ n` for every finite-support `Feasible5`, `B > L` | **kernel-checked** |
| Same for unrestricted (countably supported) comparators | **open formalization step** — expected law-generic transfer, not proved for noisy law |
| `Nstar5 ≥ B⁴log(1/δ)/(684 v5 L)` | **kernel-checked conditional** on existence `h` |
| `B = L` lower bound | **open** — no proved unrestricted statement on main |
| 5% upper bound / runtime | **open** — milestone 2 |
