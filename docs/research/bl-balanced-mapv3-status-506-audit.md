# Independent audit/repair: bl-balanced-mapv3-status-506.md (#506 M2)

**Date:** 2026-12-30
**Audit target:** `docs/research/bl-balanced-mapv3-status-506.md` and
`docs/research/verify_506_bl_balanced_mapv3_status.py` (source packet:
`origin/research/506-s51-bl-balanced-mapv3-status-20261230` @ `b8ec3e00`,
content commit `39549f9a` as recorded in that note's target text; audited
against current `origin/optimal-noisy` working base).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No closure claim, no leaf-label change, no theorem, no paper/note edits.

## 0. Verdict

**PASS with repairs R-MAPV3-1..R-MAPV3-3 (applied).** The original map-v3
status note is materially accurate on its core claims (family
46/39, retired rows, `C_LO(39)=6.825 x 10^14`, `C_LO(46)=8.05 x 10^14`,
`0.8279 delta`, `R(39)=79.5120`, `R(46)=80.9410`, cheap-phase thresholds,
named witness statuses, U(a)/U(b) non-closure, Theorem M2-C conditionality,
and the L132/L256 absent-note / L144 non-audit contradiction). Two issues
required repair: the verifier's `--mutate` exit code was inverted relative to
repo convention (exit 0 on detected mutations), and the contradiction record
named L132/L256/L144 but omitted four more unsupported audit-PASS claims in
the same band note (L124/L244/L236/L232) whose source search notes also exist
but contain no audit/PASS claim. The verifier was also too string-presence-only
for the contradiction claim; semantic grounding checks were added.

## 1. Checks performed

- Confirmed branch/worktree based on `origin/optimal-noisy` and packet
  source fetched from `origin/research/506-s51-bl-balanced-mapv3-status-20261230`.
- Read the target note and verifier from commit `b8ec3e00`.
- Read cited status-relevant notes on `origin/optimal-noisy`: map v2 and its
  review, m2-uab-status/map-refresh/refresh2, residual map, two-block certs
  (+review/audit), three-block-o3 (+audit), three-block-certificates,
  twoblockcertsband, bl-twoblock-bandL (+audit), bl-twoblock-bandL-eanext
  (+audit), bl-twoblock-band-eps1-20 (+verifier), bl-balanced-meters-bal-two,
  bl-balanced-33-l144-search, bl-balanced-33-l148-search, m2-band-census
  (+repair audit + unlisted audit), spread near-constant audit, spread
  near-periodic audit, packet-m2-opt-noisy.
- Recomputed/spot-checked key constants against map v2 table/text:
  `R(39)=79.5120`, `R(46)=80.9410`, `C_LO(39)=6.825 x 10^14`,
  `C_LO(46)=8.05 x 10^14`, LO-F budget `0.8279` at k=39, cheap-phase
  `2^4137.857` / `8.58 x 10^12` (k=39) and parenthesized `2^4137.831` /
  `9.95 x 10^12` (k=46) consistent with `C_LO/R`.
- Verified contradiction claim:
  `bl-twoblock-band-eps1-20-506.md` contains audit-PASS claims for L=144,
  L=132, L=256, L=244, L=236, L=124, L=232 and D=4 direct3 searches.
  `docs/research/bl-balanced-33-l132-search-506.md` and
  `docs/research/bl-balanced-24-l256-search-506.md` are absent.
  `bl-balanced-33-l144-search-506.md`, `bl-balanced-33-l124-search-506.md`,
  `bl-balanced-24-l244-search-506.md`, `bl-balanced-24-l236-search-506.md`,
  and `bl-balanced-24-l232-search-506.md` exist but contain no `audit PASS`
  claim (they are targeted-search notes with no audit/PASS in status/body).
  `verify_bl_twoblock_band_eps1_20.py` contains no L132/L256/L144/L124/L244/
  L236/L232/audit-PASS check.
- Verified three-block audit target: `three-block-certificates-506-audit.md`
  audits `three-block-o3-506.md` and does not mention
  `three-block-certificates-506.md`.
- Verified bandL/bandL-eanext self-status says "not independently audited"
  while independent audit notes exist and record PASS checks.
- Verified spread-nearconstant-audit has contradictory handover text
  ("NOT merged..." / "audit under way") while file is merged on optimal-noisy.
- Verified census numbers 57/53/1 unlisted by proxy and unlisted-candidate
  resolution by real H_GEM/C_506 membership note.
- Ran verifiers and integrity check (see Evidence).

## 2. Row/claim audit (summary)

| Claim family | Result | Notes |
| --- | --- | --- |
| File names / links | PASS | All relative links in the note resolve on `origin/optimal-noisy`. |
| Family/count/constant values | PASS | 46/39, retired rows 16,17,18,26,28,41,43, optional 34, R(39)=79.5120, R(46)=80.9410, C_LO(39)=6.825e14, C_LO(46)=8.05e14, 0.8279 delta, cheap-phase 2^4137.857 / 8.58e12 match map v2. |
| U(a)/U(b) status | PASS | No closure/label change; U(a) nonempty and U(b) not excluded; Theorem M2-C remains conditional, as stated. |
| Named witness statuses | PASS | SPREAD2/SHADOW/SAMECTX/O2/SHADOW'/BAL/TWO/HIGH-P/O3 statuses match cited notes. |
| Audit-state labels | PASS with caveat | Labels are conservative and mostly accurate. The band note's own "audit PASS" claims are unreliable; map-v3 records this (repaired to include full L144/L124/L244/L236/L232 set). |
| L132/L256/L144 contradiction | PASS (repaired for completeness) | L132/L256 absent; L144 exists but no audit PASS. R-MAPV3-3 extends record to L124/L244/L236/L232. |
| Absent-source checks | PASS | Verifier checks L132/L256 absent; this is correct. |
| Three-block audit target | PASS | Audit targets three-block-o3-506.md, not three-block-certificates-506.md. |
| Verifier mutate behavior | FAIL -> repaired (R-MAPV3-1) | Original exited 0 on detected mutations; repaired to exit 1 on detection / 0 only if missed. |
| Verifier semantic coverage | FAIL -> repaired (R-MAPV3-2) | Added R/cheap-phase checks and contradiction-grounding checks against band note and cited search notes. |

## 3. Repairs applied

- **R-MAPV3-1 (verifier):** fixed `--mutate` exit code to exit 1 when
  mutations are detected and 0 only when a mutation is missed, matching repo
  verifier convention.
- **R-MAPV3-2 (verifier):** added semantic checks for `R(39)=79.5120`,
  `R(46)=80.9410`, `2^4137.857`, `8.58 x 10^12`, and contradiction grounding:
  band note contains the L132/L256/L144/L124/L244/L236/L232 audit-PASS claims,
  while the existing L144/L124/L244/L236/L232 search notes contain no
  `audit PASS` string.
- **R-MAPV3-3 (note):** expanded the contradiction record in
  `bl-balanced-mapv3-status-506.md` from L132/L256/L144 to the full set of
  unsupported audit-PASS claims visible in the band note, without changing any
  closure/label status.

No closure claim added. No leaf-label changed. No theorem added.

## 4. Evidence

- `python3 -I docs/research/verify_506_bl_balanced_mapv3_status.py` -> PASS
  (`verify_506_bl_balanced_mapv3_status: 143 checks, 0 failures`).
- `python3 -I docs/research/verify_506_bl_balanced_mapv3_status.py --mutate`
  -> exit 1 with 25 critical mutation failures detected (expected).
- `python3 scripts/check-research-docs.py` -> PASS
  (`research documentation integrity checks passed`).

## 5. Failed approaches / residual risks

- Did not re-run every post-v2 verifier in the whole post-v2 range; this audit
  is a status-map audit focused on the map's claims and contradiction record.
- Did not attempt to adjudicate the mathematical truth of unaudited search
  packets beyond the map's claim level; where a note is unaudited, the map's
  "not audited / numerical / no nonexistence" stance is preserved.
- The `bl-twoblock-band-eps1-20-506.md` note still contains unsupported
  audit-PASS claims internally; this audit records them as unreliable in the
  status map but does not rewrite that source note (out of scope for this
  packet except where the map is wrong).

## 6. Recommended next packet

Audit/repair `bl-twoblock-band-eps1-20-506.md` itself: either ground or remove
its unsupported audit-PASS claims (including D=4 direct3 naming) and align its
verifier with the actual cited search-note evidence, while preserving the
no-closure scope lock.

## 7. Ledger

**Question.** Is the post-v2 M2 status map v3 (`bl-balanced-mapv3-status-506.md`)
and its verifier accurate against merged `origin/optimal-noisy` sources, and if
not, what minimal repairs are needed?

**Result.** PASS with repairs R-MAPV3-1..R-MAPV3-3. Core status claims checked
out; verifier mutate convention and contradiction-grounding were repaired; the
map's contradiction record was expanded to cover all unsupported audit-PASS
claims for existing/absent search notes named by the band note.

**Epistemic class.** audit/repair record (mechanical checks + source
cross-checks). No new theorem, no closure claim, no leaf-label change.

**Assumptions.** Scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`origin/optimal-noisy` as the source of merged truth; cited notes interpreted at
their stated scope.

**Evidence.** This audit note; repaired
[bl-balanced-mapv3-status-506.md](bl-balanced-mapv3-status-506.md);
repaired [verify_506_bl_balanced_mapv3_status.py](verify_506_bl_balanced_mapv3_status.py);
commands listed in §4.

**Failed approaches.** Treating the band note's audit-PASS claims as authoritative
would have overstated evidence; leaving the verifier's inverted mutate exit code
would have made mutation-detection semantics inconsistent with repo convention.

**Recommended next packet.** Audit/repair `bl-twoblock-band-eps1-20-506.md`
and its verifier so the band note's own audit claims match existing evidence.

**Branch and commit.** `research/506-s51-bl-balanced-mapv3-status-audit-20261230`;
commit recorded by the packet commit that adds this audit.
