# Audit: sepgen R-SEPG-4 per-comparison hygiene packet (#506 M2)

Status: **independent audit note (no new theorem, no milestone-2 claim).**
2026-12-31. Auditor: Iceman Free (OpenCode managed agent), independent audit
only. Packet audited: `research/506-s51-rsepgr4-percomparison-20261231` tip
`38fafcece47e96750324a1430630b0d0ae9e0f4b` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo`.
Audit base: `origin/optimal-noisy` (`6950bc2d8`, same as fetched base).

Scope lock re-read: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, `B = L`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h = L`, common read length `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`,
`N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`,
worst-case word-RAM `O(nL)` for `n>=1` including preprocessing/output; no
other noise rates, no fixed-L closure, no general lower bound, no M2
completion claim).

## 1. What was audited

Packet commit `38fafcece` adds only:
- `docs/research/sepgen-rsepgr4-percomparison-506.md`
- `docs/research/verify_506_sepgen_rsepgr4_percomparison.py`

The note is a hygiene packaging of the R-SEPG-4 per-comparison bound gap
identified in [sepgen-506-review.md](sepgen-506-review.md), citing the
existing proof chain (`sepgen-r4-506.md` / `verify_506_sepgen_r4.py`,
`sepgen-r4close-506.md` / `verify_506_sepgen_r4close.py`) and downstream
consumers (`near-power-proposer-506.md`, `sepgen-npow0-percmp-506.md`).

## 2. Verifier run

Executed from the packet worktree at commit `38fafcece`:

- `python3 -I docs/research/verify_506_sepgen_rsepgr4_percomparison.py`
  -> PASS. Output reported: constants/vacuity `L<=30`; binding
  `p_cmp(L,tau0(L))<=1/(1000L)` exhaustive `31..50000` (worst
  `p_cmp*L=0.000265944732` at `L=35, D=25`); global max-at-`D0` exhaustive
  `D` for `31..400` (56959 checks); Region-II `B(L)<=1/L^3` and
  `B(L)<=p_cmp(L,D0)` checked `31..50000`; `c1/c2/U0`/tail-envelope
  inequalities checked; cited files present.
- `python3 -I docs/research/verify_506_sepgen_rsepgr4_percomparison.py --mutate`
  -> PASS (`mutation checks caught 5/5`).

The local audit verifier
`docs/research/verify_506_sepgen_rsepgr4_percomparison_audit.py` independently
recomputes the key constants/bounds and checks scope/epistemic wording.

## 3. Scope-lock check

PASS.

- States `epsilon = 1/20` only, `B = L`, `h = L`, primitive circular singleton
  own-length `L`-spectrum fibre, unknown `h = L`, common read length `L`.
- Explicitly excludes other noise rates, `B > h`, heterogeneous lengths.
- Explicitly says "no milestone-2 closure", "No new theorem, no milestone-2
  claim", "does not close NPOW0 as a whole, and does not close milestone 2".
- No general lower bound or runtime claim is made.

## 4. Claims-vs-verifier check

PASS with one precision note.

| Note claim | Verifier evidence | Audit |
|---|---|---|
| Constants `p0,lambda,lambda^2,q1,tau_0,T_th,D0` | `check_constants()` asserts exact fractions/values, tau0(30/31/35), c1/c2/F(U0) | matches |
| Vacuity `L<=30` | `check_vacuous()` checks `tau0(L)>3L^2/(4(L-1))` for 2..30 and boundary | matches |
| Binding `D=D0`, all `L>=31` (cited chain) | local exhaustive `31..50000` only; cites r4 for exhaustive+analytic tail | matches as local recheck + citation |
| Global max-at-`D0`, `31..400` exhaustive in `D` | `check_global_max_small(400)` = 56959 checks | matches; note honestly labels as compact recheck and cites r4close 31..2000 |
| Region-II `B(L)<=p_cmp(L,D0)` for `31..50000` | `check_region_ii_certificate(50000)` | matches |
| `B(L)<=1/L^3` for `31..50000` | checked in same function | matches |
| linear inequalities at `L=31` and tail envelope | boundary at `L=31` checked; selected large-`L` envelope points checked; note gives "linear side grows faster" argument | precision note: verifier is boundary+certificate/spot-check, not a symbolic all-`L` proof; the note's prose supplies the monotonicity argument |
| cited proof-chain files present | `check_cited_files()` | matches (presence only, not semantic validation) |

The script does not run `verify_506_sepgen_r4.py` or
`verify_506_sepgen_r4close.py`; the note states "does not replace the cited
verifiers". This is acceptable for a hygiene packet.

## 5. Constants / bound justification

PASS.

- Model constants follow `epsilon=1/20`: `p0=29/300`, `lambda=1-4*epsilon=14/15`,
  `lambda^2=196/225`, `q1=p0+lambda^2=871/900`.
- `tau_0`, `T_th`, Chernoff decomposition match sepgen §4.3 / r4 / r4close.
- The global-maximum split is cited to r4close (`U0=0.8639675295472267`,
  `c1=KL(p0+lambda^2*U0/2||p0)`, `c2=F(1)`). The audit verifier independently
  recomputes these values and the binding/Region-II certificates on the same
  ranges.

## 6. Epistemic-status finding (concrete repair required)

FAIL (wording overclaim; mathematical scope otherwise bounded).

The packet's status/ledger says "proof-hygiene packaging note (no new theorem,
no milestone-2 claim)" and "Proof-hygiene packaging of proved/certified
results plus a local finite recheck. No new mathematical claim." However the
body uses definitive closure language:

- Section 3 heading: "Proved bound (every `L>=2` in scope)".
- Section 3: "Proposition (R-SEPG-4 per-comparison bound)..." / "The gap is
  closed by the existing proof chain..." / "Therefore the R-SEPG-4 gap is
  closed..."
- Section 5/ledger repeat "gap is closed...".

This upgrades the epistemic status of the cited chain. In particular,
`docs/research/sepgen-r4close-506.md` is explicitly labeled
"research note, unaudited (proof + finite certificate + analytic tail)".
`docs/research/sepgen-r4-506.md` is a research note claiming a proof but is
not itself an accepted/audited closure record. A hygiene packaging note must
not present an unaudited cited proof as "Proved/closed" without qualification.

**Concrete repair:** change section 3 heading/body and ledger/result wording to
"Reported closed by the existing cited proof chain (r4close currently
unaudited; this packet does not audit that proof)" or equivalent. Keep the
quantitative citations, but do not use "Proved..." / "gap is closed" as this
packet's conclusion. Alternatively, add an explicit caveat immediately before
the proposition that r4close remains unaudited and this note only packages its
claim.

No other scope/constant/computation overclaim was found.

## 7. Verdict

**FAIL (minor epistemic-status wording overclaim).**

The packet is within scope, makes no M2-closure/no-other-rate claim, and its
local verifier passes including mutation checks. The required repair is narrow:
qualify the "Proved bound / gap is closed" wording to reflect that the cited
r4close proof chain is unaudited and this packet is packaging, not an
independent proof/audit of that chain.

## Ledger

- Question: Is `sepgen-rsepgr4-percomparison-506` (38fafcece) a
  scope-locked, evidence-matching hygiene packaging of the R-SEPG-4
  per-comparison gap for #506 M2 (`epsilon=1/20` only)?
- Result: Local verifier and mutation checks pass; constants/bounds/scope
  match the cited chain. Audit fails on epistemic wording that presents the
  cited unaudited r4close chain as "Proved/closed" by this packet.
- Epistemic class: independent audit note (text/code inspection + local
  verifier run + independent recomputation).
- Assumptions: scope lock in `joint-input-linear-goal-506.md`; packet based on
  `origin/optimal-noisy`; cited chain files present on that base.
- Evidence: packet commit `38fafcece`; verifier run and `--mutate 5/5`;
  `verify_506_sepgen_rsepgr4_percomparison_audit.py`; cited
  `sepgen-r4-506.md` / `sepgen-r4close-506.md` status lines.
- Failed approaches: none (audit only).
- Recommended next packet: apply the wording repair in the packet note (or a
  follow-up hygiene note) to mark r4close as unaudited/cited; do not claim M2
  closure.
