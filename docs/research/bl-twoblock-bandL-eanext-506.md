# Band `L < h < 2L` extension check: multi-shadow obstruction persists under obvious EA/SA/contiguous unions; 3-block certificate exists (P3 small exact piece, #506, exactly `epsilon = 1/20`)

**Status:** research note; small exact finite-checked obstruction/extension record; not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (here in the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Builds on the repaired band packet on branch `research/506-s51-bl-twoblock-bandL-repair-20261229` (commit `bdbb0829`, note `bl-twoblock-bandL-506.md`, imported here, not duplicated on this branch) and on accepted/available notes on `origin/optimal-noisy`: [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-band-506.md](two-block-band-506.md) (Lemma TBB1/TBB3), [band-end-anchor-506.md](band-end-anchor-506.md) (EA/SA definitions, Lemma EA-cost/EA-select), [band-end-anchor-next-506.md](band-end-anchor-next-506.md) (Witness BEA-OBS, EA obstruction), [band-end-anchor-c506-506.md](band-end-anchor-c506-506.md) (C_506 membership, full two-block obstruction, explicit 3-block certificate), [band-end-anchor-witness-506.md](band-end-anchor-witness-506.md) (false-head refutation obstruction), and [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2). Labels: `[proved]`, `[finite check]`, `[imported]`, `[numerical]`, `[judgement]`, `[open]`.

## 1. Result

- **Imported band picture.** `[imported]` In the band `L < h < 2L` the truth-scale end regime is forced (`D_S = D_end = {lambda}` at `H_0(h)=2L`; B1), the fixed end pattern fails on B2, and B2's actual certificates are end-anchored at offsets `481..497` in the full (unaffordable at truth scale) family. `EA_k` is affordable for candidate heads (EA-cost) and contains B2's certificates, but is not complete: BEA-OBS gives a primitive band candidate head with no `EA_k` certificate.
- **BEA-OBS is in-class and defeats obvious affordable extensions.** `[finite check; imported]` For BEA-OBS (`L=1000`, `S=A^{1000} C A^{300} C A^{200} C`, `h=1503`, `U=A^{998}C`, `k=34`, `k_S=32`): `S` is primitive and in `C_506(1000)` (imported C_506 argument; verifier rechecks primitivity and the unique-Euler-tour graph data). The candidate head has `c(U)=1` and right-end anchor count `c(R(U))=3`. The end-anchored family `EA_k(U)` has no certificate (966 offsets, minimum count 2), the start-anchored family `SA_k(U)` has no certificate (minimum count 3 in this witness; its only C-containing member is the shared end pattern), and the contiguous `k`-mers of `U` have no certificate (`A^k` count 1401, `A^{k-1}C` count 3 at `k=34`). Therefore the union `EA_k(U) union SA_k(U) union {contiguous k-mers of U}` contains no certificate. The same holds at `k_S=32` (968 offsets, contiguous counts 1407 and 3).
- **Full fixed-shape two-block still fails; a 3-block certificate exists.** `[imported; finite check]` By the all-A / end-anchored case split of band-end-anchor-c506-506 (imported), every fixed-shape two-block pattern of `U` with XREP-2 split has count >=2. The explicit 34-point three-block pattern `P* = U|_{[487,500) union [688,701) union [991,999)}` has count 1 (unique anchor 2), rechecked by the verifier.
- **No extension claim.** `[open]` This does not give an affordable complete band mechanism. It rules out only the small obvious unions above for this in-class multi-shadow head; it does not rule out a different data-chosen multi-block or run-structure-aware family.

## 2. Witness and finite checks

Witness BEA-OBS [imported from band-end-anchor-next-506.md, C_506 membership from band-end-anchor-c506-506.md]:

```
L = 1000, lambda = 999, h = 1503, H0 = 2000, k = 34, b1=b2=17, k_S = 32
S = A^1000 C A^300 C A^200 C   (primitive, in C_506(1000))
U = A^998 C                     (run-exit candidate head, c(U)=1, anchor 2)
R(U) = A^16 C                   (right anchor, c(R)=3, window anchors 2,303,504)
```

The three right-anchor shadow windows cover every left EA offset collectively (BEA-OBS), so `EA_k` has no certificate. `SA_k` is start-anchored: left block `A^{17}` at offset 0, right block slides by span `d in {k+1,...,lambda}`. A member contains `C` only when `d=lambda` (the end pattern, already in `EA_k`); every other member is all-`A` with largest column <= 997 and is matched by anchors 0,1,2 inside `S[0..1000]=A^{1000}`, hence count >=3. Contiguous `k`-mers of `U` are `A^k` and `A^{k-1}C`; the latter occurs at the three `C` ends of `S`, count 3.

The explicit 3-block certificate for `U` is
`P* = U|_{[487,500) union [688,701) union [991,999)}` (lengths 13,13,8; 34 points), count 1, unique anchor 2; shadows fail at column 697 (anchor 303) and column 496 (anchor 504) [imported from band-end-anchor-c506-506.md, finite check].

## 3. Meaning / non-claims

- This is a **band-safe obstruction record** for the named small families, not a completeness theorem and not a lower bound.
- It does **not** claim that no affordable extension of `EA_k` exists. In particular it does not rule out a data-chosen family that uses more than two blocks, uses run-structure anchors, or uses a different candidate-head test.
- It does **not** claim `S in H_X2`, does not check `(R1-2)/(R3X)/(R4)/(R5)/(R6+)`, and does not claim B2/BEA-OBS are outside every existing proposer row.
- It does **not** address the false-candidate refutation side except by citation of [band-end-anchor-witness-506.md](band-end-anchor-witness-506.md) (a separate obstruction: `EA_k` cannot refute a false head whose end-anchored patterns all occur).
- No milestone-2 completion claim.

## 4. Verifier

[verify_506_bl_twoblock_bandL_eanext.py](verify_506_bl_twoblock_bandL_eanext.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim per block and exits 1 after reporting `MUTATE: FAIL` diagnostics.

Blocks:
- **[A]** Band/regime arithmetic: `L=1000,h=1503`, `k(2000)=34`, `k_S=32`, splits, `Full(2000)` false.
- **[B]** BEA-OBS/C_506 data: primitivity, distinct `L`-windows, unique degree-2 de Bruijn vertex, forced Euler tour, `c(U)=1`, right-anchor count 3 and anchors.
- **[C]** Obstruction extension: `EA_k` min>=2 (no cert), `SA_k` no cert (all >=2), contiguous k-mers no cert, union has no count-1 member; same at `k_S`.
- **[D]** 3-block certificate `P*`: count 1, anchor 2, shadow-failure columns.
- **[L]** Relative markdown links resolve.

## 5. Scope and non-claims

- No closure of the band `L < h < 2L`, no closure of `C_506`, no milestone-2 completion claim.
- No other noise rate.
- No claim that the 3-block certificate gives an affordable general selector.
- No claim about lower bounds.

## 6. Ledger

- **Question.** After the repaired band packet (bdbb0829) and BEA-OBS, does any obvious affordable extension of `EA_k` (SA_k or contiguous k-mers) certify the in-class multi-shadow band candidate head, or is there a small band-safe obstruction record with finite check?
- **Result.** For BEA-OBS (`C_506(1000)`), `EA_k`, `SA_k`, contiguous `k`-mers, and their union provide no certificate for `U=A^{998}C` at `k=34` and `k_S=32`; the fixed-shape full two-block family also has no certificate (imported case split). An explicit 34-point 3-block certificate `P*` exists. No affordable complete mechanism is claimed.
- **Epistemic class.** `[imported]` B1/B2/TBB1/EA-cost/EA-select/BEA-OBS/BEA-C506/P* as cited; `[finite check]` witness arithmetic, C_506 graph data, EA/SA/contiguous counts, and P* count in the verifier. `[open]` complete affordable band mechanism / selection rule.
- **Assumptions.** Scope lock #506, exactly `epsilon=1/20`, band `L<h<2L`, `L>=400`, XREP-2 parameter conventions as imported.
- **Evidence.** `python3 -I docs/research/verify_506_bl_twoblock_bandL_eanext.py` (`OK`) and `--mutate` (all blocks caught); `python3 scripts/check-research-docs.py`.
- **Failed approaches.** Fixed end pattern (B2); `EA_k` alone (BEA-OBS); `SA_k` and contiguous k-mers alone/union on BEA-OBS (this note); full fixed-shape two-block family on BEA-OBS (imported c506 argument).
- **Recommended next packet.** Either prove a small data-chosen 3-block (or other) selection rule affordable for C_506 band candidate heads and compatible with run-structure obligations, or give a stronger obstruction showing no fixed-shape small-family selector works on an in-class head satisfying the relevant XREP-2 hypotheses; keep finite-checked and no closure claim.
- **Branch/commit.** `research/506-s51-bl-twoblock-bandL-eanext-20261229` (this commit).
