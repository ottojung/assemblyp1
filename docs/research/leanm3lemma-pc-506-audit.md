# Audit: Lean formalization of Lemma PC (`leanm3lemma-pc-506`)

**Packet:** independent audit of the Lean formalization of Lemma PC
(`AssemblyP1/leanm3lemma-pc-506.lean`) on
`origin/research/506-s51-leanm3lemmapc-20261225` at commit
`7d8bd2f21cfcc277818cf796e49151dd0e79cdfa` (#506, HANDOVER priority 7 / M3 /
open part 1, audit-first). Audit-only; no merge; no change to
`origin/optimal-noisy`.

**Sources read (as requested):** `HANDOVER.md` (absent in this worktree;
packet instructions and target commit used instead), `AGENTS.md`,
`docs/research/joint-input-linear-goal-506.md`,
`docs/research/lemma-pc-periodic-window-counts-506.md` (source combinatorial
note), target commit files `AssemblyP1/leanm3lemma-pc-506.lean`,
`AssemblyP1.lean` (one added import), and
`docs/research/leanm3lemma-pc-506-review.md`.

**Scope lock:** #506 milestone 2 only (exactly `epsilon = 1/20`, primitive
circular singleton own-length `L`-spectrum fibre, unknown length `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented reads, common length `L`,
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case
`O(nL)`). This audit records no new algorithmic claim and no milestone
completion.

## Verdict

**PASS with environment-blocked Lean execution** (static audit + finite
arithmetic/definition audit). The five claimed Lemma PC endpoints match the
source note's mathematical content, with explicit hypothesis
generalizations/notation differences recorded below; no hidden strengthening of
the conclusion, no vacuous hypothesis, and no `sorry`/`admit`/`axiom` was
found by static scan. The required Lean module check and `#print axioms`
command could not be executed in this session because `lean` hung in the
`futex` state on this host even for a trivial Init-only file (recorded below);
this is an environment blocker, not a source/Lean-content failure signal.

## Statement-to-Lean mapping

Source note: `docs/research/lemma-pc-periodic-window-counts-506.md` (Lemma PC,
items 1-5). Lean module: `AssemblyP1/leanm3lemma-pc-506.lean`, namespace
`AssemblyP1.leanm3lemmaPC506`.

| Source item | Lean theorem/def | Match | Notes |
|---|---|---|---|
| 1. Positions: `N_phi = #{x : l_phi(x) >= k}` | `positions_N` (`rfl`) / def `N` | exact | `N` counts `x < h` with `rmatch h p S P x phi k = true`; equivalent to `l_phi(x) >= k` by monotone match predicate. |
| 1. Positions: `c(F_phi) = #{x : l_phi(x) >= lambda}` | `positions_c` (`rfl`) / def `c` | exact | Same representation. |
| 2. Count formula under `GAP_P(k)` | `count_formula` | matches | Conclusion is the same Nat identity: `c = N - sum_{psi<p} aClosed(phi,psi,k,lam,p) * T(h,p,lam,S,P,psi)`. Proved via additive form `N = c + sum` (no Nat-underflow ambiguity). |
| 3. Necessity when `GAP_P(k)` fails | `necessity_no_gap` | matches | Gives `∃ phi < p, c phi < N phi - sum ...` i.e. RHS exceeds `c(F_phi)`, as source states. |
| 4. End patterns under `GAP_P(k)` | `end_patterns` | matches | Conjunction of the two equalities `T_psi = sum_{b != P[psi]} c(kappa_{psi-k} b)` and `= sum_{b != P[psi]} c(F_{psi-lambda} b)`. |
| 5. Start patterns under `GAP_P(k)` | `start_patterns` | matches | Left side is `StartCount h p lam S P phi` (break-before + forward match >= lam), equal to the two prefix-word occurrence sums. |

The prompt text lists six names but says "five claimed endpoints"; the six names
are the five Lemma PC items with positions split into `positions_N` and
`positions_c`, matching the module/review.

## Definitions and convention audit

- `rmatch h p S P x phi l`: forward match of length `l` from position `x` in
  circular `S` (length `h`) against periodic `P` phase `phi` (period `p`), by
  recursion on `l`; checks `S ((x+m)%h) = P ((phi+m)%p)`. Matches source
  `S[x+i] = P[phi+i]` (mod `h`/`p`).
- `lmatch h p S P e psi l`: backward length-`l` match ending at `e` with end
  phase `psi`, defined as `rmatch` from start `(e+h-l%h)%h`, phase
  `(psi+p-l%p)%p`. Equivalent to the source's end-indexed match window.
- `breakAfter e psi`: `S(e%h) != P(psi%p)` (break on the right/end side).
- `breakBefore x phi`: `S((x+h-1)%h) != P((phi+p-1)%p)` (break on the left).
- `T h p lam S P psi`: counts `e < h` with breakAfter and `lmatch >= lam`.
  This counts right-endpoints of P-matches of length >= lam with a right break
  and end phase `psi`. This equals the source's count of maximal P-matches of
  length >= lam with end phase `psi`: extending left does not change the end
  endpoint/phase, and any qualifying endpoint is the end of a unique maximal
  match whose length is >= lam.
- `StartCount h p lam S P phi`: counts `x < h` with breakBefore and `rmatch >=
  lam`. Symmetric characterization for starts.
- `Gap h p k lam S P`: `∀ e psi, breakAfter e psi = true -> lmatch e psi k =
  true -> lmatch e psi lam = true`. This is the end-break form. It is
  equivalent to the source's "no maximal P-match has length in `[k, lam-1]`":
  a maximal match in that interval gives a counterexample; conversely a
  counterexample end-match of length in `[k,lam-1]` extends left to a maximal
  match of length >=k and <lam or else already maximal, giving a source
  counterexample. (The Lean form is slightly stronger-looking but equivalent;
  it is also the useful form for the proof.)
- `aClosed` is the source closed form with `delta = (psi + p - ((phi+k)%p)) % p
  = (psi-phi-k) mod p` and the same floor/threshold. `aClosed_eq_aBrute` proves
  it equals the brute count `#{d in [k,lam-1] : d ≡ psi-phi (mod p)}` (as
  `aBrute`). Finite audit confirms both formulas agree on 2933 cases.
- `suffixWord` / `prefixWord` / `cWord` / `letter`: length `d+1` words are the
  `d`-periodic prefix/suffix plus a break letter, and `cWord` counts cyclic
  occurrences; this matches `kappa_{psi-k} b`, `F_{psi-lambda} b`,
  `b kappa_phi`, `b F_phi`.

## Hypotheses / edge-case audit

- `hn : 0 < h`, `hp : 0 < p`: required for modular arithmetic; weaker than the
  source note's `h >= 4`, `p >= 2`. Generalization only.
- `hklt : k < lam`: covers source `1 <= k <= lambda-1` (and is slightly more
  general at `k=0`). No strengthening.
- `hphi/hpsi < p`: phase in range, as in source.
- `hq : 0 < q`: nonempty alphabet for `letter` default; harmless and needed for
  the pattern-sum statement form.
- No primitivity and no `p < h` assumption is required by the Lean module; the
  header states this explicitly. This is a sound generalization of the
  combinatorial identity (the source carries those assumptions from the #506
  context). It does not weaken the source claim.
- `Gap` quantifies over all `Nat` indices `e psi`; modular indexing makes this
  equivalent to residues mod `h`,`p`.
- No vacuous hidden hypothesis: necessity constructs an explicit witness phase
  and proves strict inequality.

No hidden strengthening/weakening of the source conclusion was found.

## Source / axiom / hygiene check

Static scan of `AssemblyP1/leanm3lemma-pc-506.lean`:
- `sorry`: none
- `admit`: none
- `axiom`: none
- imports: only `import Init`
- non-`Init` proof dependencies visible in source: `Classical.byContradiction`
  used in `not_gap_witness` and `exists_break_ahead` (lines reported by scan:
  1077, 1618). Expected axiom footprint is therefore a subset of
  `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.

Commands:
```text
$ python3 -c "scan for sorry/admit/axiom"
SCAN DONE
```

## Lean execution (environment blocker)

Required commands attempted in this worktree (`/mnt/slow-drive`, toolchain
`leanprover/lean4:v4.34.0`):

```text
$ lake env lean AssemblyP1/leanm3lemma-pc-506.lean
(no output before timeout; command timed out / interrupted in harness)

$ timeout 60 /mnt/slow-drive/.../elan/toolchains/leanprover--lean4---v4.34.0/bin/lean AssemblyP1/leanm3lemma-pc-506.lean
EXIT:124 (timeout)

$ timeout 20 /mnt/slow-drive/.../bin/lean /tmp/opencode/test.lean   # trivial `theorem t : 1 = 1 := rfl`
EXIT:124 (timeout)

$ lean --version
Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b, Release)
```

Process-state probe (trivial file, direct toolchain binary):
```text
PID=3302785 ... STAT=Sl WCHAN=futex_wait_queue
COMMAND=/.../leanprover--lean4---v4.34.0/bin/lean /tmp/opencode/test.lean
```

Because of this blocker I could not obtain live `#print axioms` output for the
endpoints. The intended axiom-check scratch file is:

```lean
import AssemblyP1.«leanm3lemma-pc-506»

#print axioms AssemblyP1.leanm3lemmaPC506.positions_N
#print axioms AssemblyP1.leanm3lemmaPC506.positions_c
#print axioms AssemblyP1.leanm3lemmaPC506.count_formula
#print axioms AssemblyP1.leanm3lemmaPC506.necessity_no_gap
#print axioms AssemblyP1.leanm3lemmaPC506.end_patterns
#print axioms AssemblyP1.leanm3lemmaPC506.start_patterns
```

Expected result (from static proof inspection): only standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) or a subset, and no `sorryAx`.
This remains to be mechanically confirmed on a host where Lean executes.

## Root registration

Target commit adds `import AssemblyP1.«leanm3lemma-pc-506»` to
`AssemblyP1.lean` (after `import AssemblyP1.SpectrumPower`). The escaped name
matches the filename `AssemblyP1/leanm3lemma-pc-506.lean`; this is syntactically
correct and does not claim more than the module proves. I did not run a full
`AssemblyP1.lean` build (forbidden by packet / expensive).

## Finite audit checks

`python3 docs/research/verify_506_leanm3lemma_pc_audit.py`:
- confirms `aClosed == aBrute` on the audited parameter grid;
- confirms Lean delta equals source delta `(psi-phi-k) mod p`;
- confirms Lean `Gap` (end-break form) is equivalent to source maximal-match-gap
  on small exhaustive word cases;
- confirms count formula and `StartCount`/maximal-start equivalence under Gap.

```text
$ python3 docs/research/verify_506_leanm3lemma_pc_audit.py
OK: 8566 checks passed (leanm3lemma-pc audit)

$ python3 docs/research/verify_506_leanm3lemma_pc_audit.py --mutate
MUTATION: caught
MUTEXIT:1
```

## Repair instructions

No mathematical repair needed. Operational follow-up (not a Lean proof issue):

1. Re-run on a working Lean host:
   - `lake env lean AssemblyP1/leanm3lemma-pc-506.lean`
   - scratch `#print axioms` for the six endpoint names above and confirm no
     `sorryAx` and only standard axioms.
2. If desired, add the scratch axiom check as a tiny checked script/note in the
   integration workflow (optional; not required by source proof).

## Ledger

- **Question:** Independently audit the Lean formalization of Lemma PC on
  `origin/research/506-s51-leanm3lemmapc-20261225` (`7d8bd2f2`) for source
  faithfulness, hidden strengthening/weakening, vacuity, axiom/sorry hygiene,
  and root registration.
- **Result:** Static audit PASS with environment-blocked Lean execution. The
  six endpoint names (five Lemma PC items) match the source statement; `Gap`
  is an equivalent end-break form; no sorry/admit/axiom/import-hygiene issue
  found by inspection; root import is correct. Lean module/axiom commands were
  attempted but `lean` hung (futex) on this host, including on a trivial file.
- **Epistemic class:** static code audit + finite arithmetic/definition checks
  (`[numerical]` for the 8566-case audit script). Lean kernel check not
  obtained in this session (environment blocker).
- **Assumptions:** Audit is against the cited source note and target commit;
  source note itself is marked proved/imported with finite checks in its own
  provenance. No #506 scope extension.
- **Evidence:** target commit `7d8bd2f2` files; this note;
  `docs/research/verify_506_leanm3lemma_pc_audit.py` (`OK: 8566 checks passed`,
  `--mutate` caught); command transcripts above.
- **Failed approaches:** Live Lean module/axiom execution blocked by host
  `lean` runtime hang (futex) on even trivial Init-only input; recorded, not
  worked around.
- **Recommended next packet:** Run the Lean module + `#print axioms` scratch on
  a healthy Lean host; then continue M3 part 1 integration only after that
  mechanical confirmation. Separately, Lemma UNIT Euler-circuit half remains the
  next M3 proof obligation (per handover).
- **Branch and commit:** `research/506-s51-leanm3lemmapcaudit-20261226`,
  commit recorded below in git history (this session).
