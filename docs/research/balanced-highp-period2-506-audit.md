# Audit: `balanced-highp-period2-506.md` / `verify_506_balanced_highp_period2.py`

**Audit date:** 2026-12-28  
**Auditor branch:** `research/506-s51-m2highpbalanced2audit-20261228` (from `origin/optimal-noisy` = `690b7eaa3967a06ddd9dc281eb2cefc5363ea3e3`, merge 642)  
**Target audited:** commit `b82ce23fe7c3097c082645cd170a6b25f35b0f36` on `origin/research/506-s51-m2highpbalanced2-20261228` (`Add balanced high-period period 2 note and verifier for #506 M2 (epsilon=1/20, exactly p=300, h=5100)`)  
**Target files:** `docs/research/balanced-highp-period2-506.md`, `docs/research/verify_506_balanced_highp_period2.py`  
**Scope lock (unchanged):** #506 M2, exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output. No other noise rates, no general lower bounds, no milestone completion.

## 1. Statement/result accuracy — **FAIL** (repaired)

**Checked against source note/verifier and against imported audited helpers** (`verify_506_periodic_run_counts.py`, `verify_506_highp_witness.py`) and existing audited notes (`balanced-highp-period-506.md`, `balanced-highp-witness-506.md`, `highp-witness-506.md`, `bal-meter-506.md`, `xreprm-remaining-506.md`, `medium-and-dominant-runs-506.md`, `m2-highp-followup-506.md`).

### Confirmed (accurate)
- Pair-count/Eulerian realizability argument is correctly stated at the count level: for `P=AAC` (`p=3,k=4,h=12`) cyclic pair counts are Eulerian and connected, balanced target `4*n` is Eulerian/connected, sum 12. For HIGH-P `P` (`p=300,h=5100,k=17`) target `17*n` is Eulerian (in=out per letter) and weakly connected (all 16 pairs present), sum 5100. Verified by target verifier [A] and by independent recomputation.
- Pure repetition `P_hp^17` is non-primitive; `P_hp` is primitive (`verify_506_periodic_run_counts.is_prim`). Correct.
- Run-length/period compatibility for HIGH-P is arithmetic as stated: planted run length 1100 >= `L-1=999` at `L=1000`; `p_R(1000)=249 < 300 <= p_high(1000)=499`.
- Small analog `S=ACAACAAACAAC`, `P=AAC`, `p=3,h=12` is primitive, non-pure-periodic, balanced (`delta_q=0` for all 16 pairs), max run of `P` pattern is 7, and `rr_analysis(S,L,p_high(L),kS(h,L),need_c506=True)` gives `member=True, J=1, gap=dom=r1=r2=r5=r6=r7=c506=True, gcd_nc=1, Omega=5, Dp=2` at `L=7` and `Omega=2, Dp=4` at `L=8`. Confirmed by target verifier [B] and independent recomputation.
- No milestone closure / no Lean claim / no label-upgrade / scope lock `epsilon=1/20` are explicit in the note.
- Imported note statuses are represented consistently (the note imports audited/prior notes by name; it does not re-label them as closure). HIGH-P remains an open witness per `highp-witness-506.md`; balanced-highp-period remains open residue per `balanced-highp-period-506.md`.

### Defects found (repaired)

**R-BHP2A-1 (2026-12-28, statement accuracy).** Section 2.1 table claimed six additional small instances (`GCGCCGCCCGCC`, `AATATAATAAAT`, `CTGTGTCTGTCTCTGT`, `GCCGGCCCGCGG`, `CTCTACTCTACTACTCTACT`, `GATACGATATACGATACGAC`) as satisfying `rr_analysis` membership / all clauses. Independent recomputation showed this was false/misleading:
- `GCGCCGCCCGCC` (`p=3,h=12,P=CCG`) and `AATATAATAAAT` (`p=3,h=12,P=AAT`) **are** balanced primitive members at `L=7` (`member=True`, all required clauses true) — the rows were salvageable but unverified by the target verifier.
- `CTGTGTCTGTCTCTGT` (`p=4,h=16,P=CTGT`) has `delta_q=0` but `rr_analysis` at `L=7/8` gives `member=False, J=0, r1=False` (max run 9, but no run-class member under the checked rr_analysis classification). The note's `member=True` claim was false.
- `GCCGGCCCGCGG` was listed as `p=4,h=16` but has length 12 and no period-4 `P` with `delta_q==0`; the row was internally inconsistent.
- `CTCTACTCTACTACTCTACT` (`p=5,h=20,P=ACTCT`) gives `member=False` at `L=7` (`J=2,gap=False,dom=False,r1=False,c506=False`) and at `L=8` (`J=1,gap=False,r1=False,r7=False,c506=False`).
- `GATACGATATACGATACGAC` (`p=5,h=20,P=ACGAT`) gives `member=False` at `L=7/8` (`gap=False,r1=False,r7=False,c506=False` at L=7).
Repair: removed the false/unverified larger-p rows from the claim; retained only verified `p=3,h=12` rows (AAC/CCG/AAT), with exact clause outcomes stated; added explicit audit note that the larger-p draft rows were not confirmed.

**R-BHP2A-2 (2026-12-28, overclaim).** The text "All instances satisfy: ... `rr_analysis` reports `member=True`..." overclaimed. Repaired to scope to "All verified instances above satisfy..." and to list the exact checked clauses/parameters.

**R-BHP2A-3 (2026-12-28, r5/gcd definition confusion).** The note computed `L' = p*floor((L-1)/p)=900`, `gcd(900,300)=300!=1` and wrote "So the `r5` (gcd 1 of non-cycle arrow counts) condition **fails** for the straightforward HIGH-P parameterization with `L=1000`." This conflates a meter-length gcd with `rr_analysis`'s `r5` (`gcd_nc == 1`, where `gcd_nc` is the gcd of counts of `L`-windows whose adjacent `(L-1)` windows are non-run windows; see `verify_506_periodic_run_counts.py:rr_analysis`). No `rr_analysis` `gcd_nc` for a concrete balanced HIGH-P-parameter word was computed (no such word is constructed). Repair: rewrote §1.2 to distinguish `rr_analysis` `gcd_nc` from the unrelated `L'` meter-gcd computation; marked the HIGH-P `gcd_nc` as not computed; removed the false "r5 fails..." conclusion.

**R-BHP2A-4 (2026-12-28, dominance formula/value context).** The note stated `Omega = 5` for the small analog without giving `Ptot,Dp`/the full `dom` expression. Audit recomputation: `L=7 => Ptot=3, Dp=2, Omega=5, Omega+Ptot/(2*Dp)=23/4<=23, dom=True`; `L=8 => Ptot=3, Dp=4, Omega=2`. Repair: added the full formula/value context.

**R-BHP2A-5 (2026-12-28, verifier/note mismatch).** The verifier claimed in docstring/body to check "small instances (p=3,h=12; p=4,h=16; p=5,h=20)" but actually checked only `ACAACAAACAAC`. Repair: extended verifier block [B] to check the three verified `p=3,h=12` rows exactly (AAC/CCG/AAT), including deltas, primitivity, non-pure-repetition, max-run, and all rr_analysis clauses at the stated `L` values; added a negative sanity check that `CTGTGTCTGTCTCTGT` is **not** an rr_analysis member at `L=7`. Updated verifier docstring and note §5 to match.

## 2. Verifier rerun — **PASS**

Commands (repo root, `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/highpbalanced2audit`):
- `python3 -I docs/research/verify_506_balanced_highp_period2.py`  
  Output: `OK: 62 checks passed (4 blocks: A B C D)` (target original) / after repairs `OK: 145 checks passed (4 blocks: A B C D)`  
  Exit: `0`
- `python3 -I docs/research/verify_506_balanced_highp_period2.py --mutate`  
  Output: `MUTATION: 4/4 blocks caught`  
  Exit: `1`

**Mechanical checks (original target verifier):** every `ok()` call is an exact boolean/value assertion (no substring checks). Block [A] pins `k_small==4,h_small==12,k_hp==17`, Eulerian in/out per letter, connectivity, sum identities, all 16 HIGH-P pairs present. Block [B] pins `S=ACAACAAACAAC`, length/primitive/non-rotation/pure-repetition, all 16 deltas zero, max run >= `L-1` (L=7), rr_analysis `member/J/gap/dom/r1/r2/r5/r6/r7/c506` at L=7 and L=8. Block [C] pins `P_hp^17` non-primitive, `P_hp` primitive, run length `1100>=999`, period range `(249,499]`, sum/connectedness, and has an explicit `ok(blk, True, "open residue...")` marker (non-fatal but also non-claiming). Block [D] checks note link targets exist. Mutation handling is correct: each block has `if MUT: ok(blk, False, ...)` and main expects exactly `['A','B','C','D']` bad blocks / 4 BAD entries, exits 1.

**Mutation sensitivity (audit, beyond built-in `--mutate`):** 12 additional statement-level mutations were applied to a temp copy (with symlinked deps): `k_hp==17->16`, `h_small==12->11`, AAC max-run `==7->==8`, HIGH-P run threshold `>=999->>=1101`, `gcd_nc==1->==2`, `c506 True->False`, `delta==0->!=0`, `P_hp^17` non-primitive flipped, HIGH-P connectedness flipped, negative-sanity `member False->True`, period lower-bound broken, `r7 True->False`. All 12 failed (exit 1). Result: `caught 12 / 12`.

**Imports/signatures:** `verify_506_periodic_run_counts.py` and `verify_506_highp_witness.py` exist. Used symbols match signatures/behavior: `VPR.is_prim(S)`, `VPR.p_high(L)`, `VPR.p_low(L)`, `VPR.kS(h,L)`, `VPR.rr_analysis(S,L,thr,kk,need_c506=True)`, `VHP.make_highp()`.

## 3. Independent recomputation — **PASS** (with discrepancies reported above)

Independent script (stdlib only, importing repo helpers) recomputed:
- Pair counts / deltas / primitivity / max run of stated `P` pattern / `rr_analysis` flags for every table row named in the target note. Results: AAC/CCG/AAT `p=3,h=12` rows confirmed as claimed (member True). `CTGTGTCTGTCTCTGT` balanced but `member=False` (J=0,r1=False). `GCCGGCCCGCGG` length 12 inconsistent with `p=4,h=16` and no period-4 balanced P. The two `p=5,h=20` rows balanced but `member=False` with failing gap/r1/dom/r7/c506 combinations. (Exact values recorded in R-BHP2A-1.)
- Small analog dominance numbers: `L=7 => Ptot=3, Dp=2, Omega=5, dom=True`; `L=8 => Ptot=3, Dp=4, Omega=2, dom=True`.
- HIGH-P parameters: `make_highp()` gives `h=5100,p=300,k=17`, `P` primitive, `P^17` non-primitive, `p_low(1000)=249 < 300 <= p_high(1000)=499`, all 16 pair counts present.

## 4. Docs/scope/merge cleanliness — **PASS**

- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed` (exit 0).
- Relative links in the repaired note resolve (all local markdown/code links checked).
- Scope lock present (`epsilon=1/20`, M2, #506, no other rates, no general lower bounds, no milestone completion). No new `axiom`/`sorry`/`admit` tokens in the note/verifier.
- No label upgrades: note uses `[proved]`/`[numerical]`/`[judgement]` and "open residue" labels; does not claim closure.
- Merge cleanliness: target commit `b82ce23f` is a single commit on top of `48b91e38` (ancestor of current `origin/optimal-noisy` `690b7eaa`); it adds only the two target files. Audit branch adds the audit note and repairs those two files; no unrelated files.
- Commit/signature/trailers: target commit is signed (`gpgsig` present), author/committer `Otto Jung <otto.jung@vauplace.com>`, includes `Co-authored-by: Antonina Agent vj9tHKJkATMcniPHIIjiCU-group <vj9tHKJkATMcniPHIIjiCU-group@antonina.local>`. Audit commits on this branch must preserve this attribution and add the actual auditor co-author.

## Repairs applied on audit branch

- `R-BHP2A-1` (2026-12-28): corrected §2.1 table to verified `p=3,h=12` rows only; removed false/unverified larger-p membership claims.
- `R-BHP2A-2` (2026-12-28): scoped "all instances satisfy" to verified instances.
- `R-BHP2A-3` (2026-12-28): corrected §1.2 to distinguish `rr_analysis` `gcd_nc` from meter-length `L'` gcd; removed false HIGH-P `r5 fails` claim.
- `R-BHP2A-4` (2026-12-28): added `Ptot/Dp/Omega` dominance values for the verified small analog.
- `R-BHP2A-5` (2026-12-28): extended verifier block [B] to check all three verified `p=3,h=12` rows and a negative non-member case; aligned docstring/note verifier description.

## Final verdict

Overall for merge into optimal-noisy: **PASS with repairs applied on audit branch** (target note contained false/unverified membership-table claims and an r5-definition confusion; repaired and re-verified).
