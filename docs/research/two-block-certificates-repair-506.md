# Repair: two-block certificates h>2L overclaim (#506 M2)

Status: packet repair note (no closure claim). 2027-01-02.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
This note repairs only the F1 exhaustiveness overclaim identified by the
audit2 packet prompt in the "Truth cases for h above about 2L (full regime)"
section of [two-block-certificates-506.md](two-block-certificates-506.md)
(candidate worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/two_block_certificates_506`,
HEAD `7f082d9d7`). It does not claim M2 closure, does not add new witnesses,
and does not change any proved constant/certificate fact.

## F1 overclaim (repaired)

The candidate delta contained two unsupported exhaustiveness claims:

1. "The four witness types below are the only truth subtypes in `C_506(L)`
   with `h > 2L` that are certified by two-block patterns (not merely end
   patterns) under the XREP-2 framework:"
2. "Exact certified subclass/witness for h > 2L: The four witness types above
   (`SAMECTX`, `SHADOW`, `SHADOW′`, `O2`) are the exact certified subclasses of
   `C_506(L)` with `h > 2L` that admit two-block certificates."

These are universal/exhaustive classifications. The note only exhibits four
explicit witnesses (§6 / verifier block [H]) and does not prove that no other
`S in C_506(L) ∩ {h > 2L}` admits a two-block/end-pattern certificate or
refutation under XREP-2.

## Exact repaired wording / claim boundary

Replaced (1) with:

> "The four witness types below are **explicitly witnessed** examples in
> `C_506(L)` with `h > 2L` that are handled by the XREP-2 two-block/end-pattern
> mechanism (as recounted in §6); this list is **not** claimed to be exhaustive
> over `C_506(L) ∩ {h > 2L}`."

Replaced the "Remaining truth cases..." heading with:

> "**Known remaining/open cases (not an exhaustive partition):**"

Replaced (2) with:

> "**Witnessed certified examples for h > 2L (not exhaustive):** The four
> witness types above (`SAMECTX`, `SHADOW`, `SHADOW′`, `O2`) are explicit
> witnesses whose certificates/refutations are recounted in §6 and verified by
> the verifier block [H]. No claim is made that these are the only certified
> subclasses of `C_506(L)` with `h > 2L`."

The table rows, certificate/refutation details, constants, and the
known-remaining-case descriptions were kept unchanged.

## Supported facts retained

- `SAMECTX` (`h=7724, L=1000, k_S=40, H_0=8000`): 62 end-pattern certificates,
  ISO holds, outside `H_RM` by (R1) (witnessed in §6 / [H]).
- `SHADOW` (`h=6603, L=1000, k_S=39, H_0=8000`): two-block pattern
  `(offset 378, span 621)`, end-pattern count 2, ISO fails harmlessly
  (witnessed in §6 / [H]).
- `SHADOW'` (`h=6603, L=1000, k_S=39, H_0=8000`): false head `A^998 G`
  refuted by `(offset 378, span 621)` of count 0; ISO fails (witnessed in
  §6 / [H]).
- `O2` (`h=7000, L=1000, k_S=39, H_0=8000`): 204 end-pattern certificates,
  (W1) holds, outside `H_RM` by (R1) (witnessed in §6 / [H]).
- Known remaining/open cases listed in the section remain open examples/
  obstructions as stated (band/end-regime, O3/MB, meter-dominated, unrefutable
  false heads); no completeness claim is made for that list either.

## What remains open

- No exhaustive classification of `C_506(L) ∩ {h > 2L}` by XREP-2 certificate
  status is proved.
- The candidate note `two-block-certificates-506.md` remains unaudited as a
  whole except for its prior stated audit status; this packet repairs only the
  named F1 overclaim.
- M2 remains open (no closure claim).

## Evidence

- Repaired section in `docs/research/two-block-certificates-506.md`.
- Verifier: `python3 -I docs/research/verify_506_two_block_certificates_repair.py`
  (checks absence of the overclaim strings and presence of the repaired
  boundary/witness facts).
