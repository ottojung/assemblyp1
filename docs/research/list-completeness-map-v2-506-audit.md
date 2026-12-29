# Audit/repair check: saved list-completeness map v2 (#506, `epsilon = 1/20`)

**Question.** Audit the saved branch
`origin/research/list-completeness-map-v2-506` at `b0dd9a2b8a6` (handover
priority 1: consolidated v2 map, reviewed PASS with repairs R-V2-1..R-V2-10,
repairs not applied on that branch). Are R-V2-1..R-V2-10 already applied? If
not, apply the small safe ones (especially the R-V2-2 gap-map edit fix so
`docs/research/verify_506_list_completeness_map_audit.py` still passes) and
verify. No new theorem/closure claim.

**Result.** PASS (audit) / PASS with repairs already applied on
`origin/optimal-noisy` (no new repair commit needed here).

## Saved branch state (b0dd9a2b)

- `origin/research/list-completeness-map-v2-506` is still at
  `b0dd9a2b8a65467841f7d39b4d17e9b590bd28c7` (verified by
  `git ls-remote origin refs/heads/research/list-completeness-map-v2-506`).
- `b0dd9a2b` is an ancestor of `origin/optimal-noisy` (`git merge-base`
  returns `b0dd9a2b`), so the v2 note/review/verifiers are already present on
  `origin/optimal-noisy`.
- On `b0dd9a2b` the R-V2-1..R-V2-10 repairs are NOT applied (handover block
  states this; note still contains "minimal family", `5.6 sqrt(L ln L)`,
  G3/G4 E30-label replacements, old G14 replacement, no `U(b)(n,delta)`,
  no `dmin <= 149` fix). This confirms the packet premise for the saved
  branch.

## Optimal-noisy state (this audit base)

Repairs are already applied on `origin/optimal-noisy` by:

- `8222bdab` `research: apply v2 list-completeness map audit repairs (#506)`
- `af254757` `research: repair pass for #506 M2 map v2 (R-V2-1..10, R-V2-2 tested fix)`
- `36f6c181` `research: audit list-completeness map v2 note (#506) (R-MV2-1 applied)`

The R-V2-2-specific constraint is satisfied on optimal-noisy: the v2 note's
gap-map replacement set is G1,G2,G5-G14 (G3/G4 dropped), G14 keeps the old
"Attack the shared `(P-sound)` self-check (O7)" sentence plus the head-to-head
update, and the v2 verifier/audit checker both confirm the merged
`verify_506_m2_gap_map.py` and merged
`verify_506_list_completeness_map_audit.py` pass on the patched copy.

No new repairs were applied by this audit packet; no note/verifier source
changed on this branch except this audit note.

## Verification (origin/optimal-noisy base, this worktree)

Run from repo root:

- `python3 -I docs/research/verify_506_list_completeness_map.py`
  -> `OK: 1269392 checks passed ...`
- `python3 -I docs/research/verify_506_list_completeness_map_audit.py`
  -> `OK: 814264 checks passed`
- `python3 -I docs/research/verify_506_list_completeness_map_v2.py`
  -> `OK: 644471 checks passed (9 blocks: F K W D C H L T G)`
  (block G reports `12 replacements apply once each; patched gap map: OK: 1909
  gap-map checks passed; map audit: OK: 814264 checks passed`)
- `python3 -I docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$(pwd)/docs/research"`
  -> `OK: 702195 checks passed` (includes
  `G1, G2, G5..G14 apply once; patched gap map OK 1909; map audit checker
  passes; old patch fails [P], [Q]`)
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`

## Scope / merge

- Scope lock intact (issue #506, milestone 2, exactly `epsilon=1/20`,
  primitive circular singleton own-length spectrum fibre, unknown `h>=L>=2`,
  branching allowed, `n` iid uniform-start oriented reads, common length `L`,
  estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case
  word-RAM `O(nL)` for `n>=1` including preprocessing/output; no other noise
  rates, no general lower-bound claim, no milestone completion claim).
- No new theorem/closure claim; this is an audit/repair-status check.
- Merge-clean vs `origin/optimal-noisy`: this branch is based on
  `origin/optimal-noisy` and adds only this audit note.

## Evidence

- Saved branch pointer: `origin/research/list-completeness-map-v2-506` =
  `b0dd9a2b8a65467841f7d39b4d17e9b590bd28c7`.
- Optimal-noisy repair commits: `8222bdab`, `af254757`, `36f6c181`.
- Verifier commands/results listed above.
