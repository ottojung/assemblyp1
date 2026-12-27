# Audit: contest residuals beyond `C/R(k)` consolidation (#506, exactly `epsilon = 1/20`)

**Audit result: PASS with repairs/notes R-CRB-1..R-CRB-3 (no mathematical repair needed).**

## Audit target

- Packet branch: `origin/research/506-s51-contest-residuals3-20261226`
- Audited commit: `c478d8d9bdb36d2b40c1b4898c710d5a01196235` ("(#506 M2) Contest residuals beyond C/R(k): B = L log-close rivals and B > L near-twin residual, HANDOVER priority 6")
- Audited files/content: `docs/research/contest-residuals-beyond-506.md`, `docs/research/verify_506_contest_residuals_beyond.py` (and packet ledger `PACKET-506-s51-contest-residuals3-20261226-ledger.md` on the branch).
- Auditor worktree: `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/contest-residuals3audit` (branch `research/506-s51-contest-residuals3audit-20261226`, based on `origin/optimal-noisy`).
- Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output). No other noise rates; no general lower bound; no milestone completion claim.

## What was checked

- Re-read the target note and verifier from scratch (not the author).
- Re-read imported context on `origin/optimal-noisy`: `bl-contest-residual-506.md` + `bl-contest-residual-506-review.md` (R-BLCR-1..3), `near-twin-residual-506.md` + `near-twin-residual-506-review.md` (R-NR-1..8), `contest-residuals-506-review.md`, and `joint-input-linear-goal-506.md`.
- Confirmed content identity: `contest-residuals-beyond-506.md` and `verify_506_contest_residuals_beyond.py` are byte-identical between `origin/research/506-s51-contest-residuals3-20261226` and `origin/optimal-noisy` (HEAD `4aa09e1d`).
- Re-ran verifier:
  - `python3 -I docs/research/verify_506_contest_residuals_beyond.py` -> `OK: 70747 checks passed`.
  - `python3 -I docs/research/verify_506_contest_residuals_beyond.py --mutate` -> `MUTATION FAIL`, exit 1.
- Ran `python3 scripts/check-research-docs.py` -> `OK`.

## Findings

### 1. Residual characterization is precise (PASS)

The note is an obstruction/composition statement, not a closure claim. It combines the two audited priority-6 residual families:

- Family I (`B = L`, §2.1): imported from `bl-contest-residual-506.md` Proposition (B=L residual boundary). The necessary conjunction is faithfully reproduced: `L > L_cp(C,k)`; `S` not `tau_*(L)`-separated (`D_S(s) < tau_*(L)` for some `s != 0`); some non-rotation rival `g in P_L` with `(g,S)` not SEP* (`beta^ > 0.405`, hence `beta(g,S) > 0.40`); LO-F guards `4^L (L+1) > n` and no `B' > L` with `n >= C N*(B',L,delta)`. Lemma S consequences (log-close `d(g,S) < d_log(L)`, both `O(ln L)`-near-periodic) are also faithfully reproduced.
- Family II (`B > L` near-twin residual, §2.2): imported from `near-twin-residual-506.md` Theorem R for a near-twin of a truth in residual class (R1)-(R3). The conditions are faithfully reproduced: `gcd(|S|,|g|) < sqrt(L/5.5 x 10^8)`, quotients `> sqrt(5.5 x 10^8 L) > 5.5 x 10^8`, `g0 = 1` whenever `L < 2.2 x 10^9`; first differing level `k(S,g) <= g0`; `J` diameter `k-1`, `N = L-k+1 > L(1-2 x 10^-9)`; (R3) forces `beta(f_*) > 2.1 x 10^7 g0^2 (1-2 x 10^-9) - 1` (>= `2.09 x 10^7` for `g0=1`) and every product contrast fails its certificate too; at most `g0` distinct windows have `D=0`/counts positive multiples of `a`; low short-range complexity if `k>=2`.

The unified Proposition correctly states these as necessary conditions only ("is NOT settled ... only if ..."), not failure certificates.

### 2. Proved / conjectured / open distinction (PASS)

- Status line: "small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim."
- Proposition label: "[composition of imported audited statements; no new proof]".
- §2.3 lists proved closures (cheap phase below `L_cp`, `tau_*`-separated B=L, equal `(L-1)`-law pairs / Corollary N1, Theorem P pairs and all one-`C` pairs / Corollary F', two-region model judgement only).
- §3/§4 state "No member of either residual family is known..." and "obstruction-shaped open condition, not a constructed family"; "No claim that `U_BL` or the near-twin residual is empty."
- No conjecture is promoted to proof; no closure is claimed.

### 3. No new theorem/closure claim (PASS)

The note explicitly disclaims: no `U_BL`/near-twin-residual emptiness claim, no milestone 2 completion claim, no general lower bound, no Lean-checked statement, no new probabilistic or combinatorial closure argument. The evidence section labels the verifier as finite arithmetic/sanity checks.

### 4. Scope lock intact (PASS)

The note states `epsilon = 1/20`, `k <= 128`, `0 < delta <= 1/8`, `n >= C N*`, the #506 class/unknown-length/no-`h`-no-`B`/word-RAM assumptions via imported scope lock, and frames the result as priority-6 consolidation only. No other noise rates, no fixed-L extension, no known-length-only algorithm, no practical engineering claim.

### 5. Verifier (PASS)

`verify_506_contest_residuals_beyond.py` is a finite arithmetic/sanity verifier (not a proof of imported theorems). It checks [A] `R(k)`/`L_cp` values and monotonicity, [B] `f` bracket / `ln(1/f)>=1.255` / `d0`,`d_log`,`tau_*`, [C] B=L conjunction arithmetic (`d_log < tau_*` grid), [D] Lemma S finite witness on small/exhaustive and sampled pairs, [E] Theorem R arithmetic (g0/quotient/N/spread/g0=1 regime), [F] near-twin constants (`U < G0`, `a0` threshold, one-`C` constant, N1 arithmetic placeholder), [G] small finite witnesses for Lemmas MH/K/GJ/DV. 

- `python3 -I docs/research/verify_506_contest_residuals_beyond.py` -> `OK: 70747 checks passed`.
- `python3 -I docs/research/verify_506_contest_residuals_beyond.py --mutate` -> `MUTATION FAIL` (exit 1). The mutation hook flips one arithmetic boundary (`R(39)` by +5.0 in `maybe()`), which is detected; this is a narrow mutation, but it exercises the verifier's fail path.
- `python3 scripts/check-research-docs.py` -> `OK`.

No mathematical claim in the note depends on the verifier beyond the arithmetic/finite sanity it states.

### 6. Merge-clean vs `origin/optimal-noisy` (NOTE / not merge-clean as branch)

The audited content files are already identical on `origin/optimal-noisy` tip (`4aa09e1d`). However, the target branch `origin/research/506-s51-contest-residuals3-20261226` is **not** merge-clean with `origin/optimal-noisy`: it diverged at `0ce10c34` (merge 611). The symmetric diff is:

- only on target branch: `PACKET-506-s51-contest-residuals3-20261226-ledger.md`, `PACKET-506-s51-twoblockscores-20261226-ledger.md`
- only on `origin/optimal-noisy`: `PACKET-506-s51-contest-residuals3-20261226-ledger.md`, `PACKET-506-s51-twoblockscores-20261226-ledger.md`, `docs/research/twoblockcertsband-506-audit.md`, `docs/research/twoblockcertsband-506.md`, `docs/research/verify_506_twoblockcertsband.py`

(Names overlap for ledgers; content differs by branch state.) A git merge of the target branch into `origin/optimal-noisy` would not be a clean integration of the audited content and would risk deleting the twoblockcertsband files already on `origin/optimal-noisy`. Since the audited note/verifier are already present on `origin/optimal-noisy`, no merge of this stale branch is needed.

## Repairs / notes

- **R-CRB-1 (provenance metadata, minor; not repaired).** The note's Status/Ledger gives `branch research/506-s51-contestresid2-20261225`, `commit d57c471b`, while the audited packet is `origin/research/506-s51-contest-residuals3-20261226` at `c478d8d9` and the packet ledger says `Commit: (this commit)`. Content is unaffected; no mathematical claim affected. Repairing would require editing the integrated note on a new packet branch.
- **R-CRB-2 (wording compression, no repair needed).** The unified Proposition (II) summarizes Theorem R as "spread `beta(f_*) > 2.09 x 10^7 gcd^2`, with every menu score failing". This compresses two facts already stated precisely in §2.2: (R3) is the assumption that every menu score fails its certificate, and (R3) for `f_*` forces the displayed spread bound; product contrasts also fail their own certificates. The compression is not a false claim, but a reader should use §2.2 / the source Theorem R for the exact logical dependency.
- **R-CRB-3 (branch stale vs optimal-noisy, blocking for branch merge; not blocking for content).** Target branch is diverged and not merge-clean with `origin/optimal-noisy`; audited content is already on `origin/optimal-noisy`. Do not merge the stale branch.

## Verdict

**PASS** (no mathematical repair required). The residual characterization is precise, proved/open boundaries are clearly distinguished, scope lock is intact, no new theorem/closure is claimed, and the verifier passes (`OK: 70747 checks`) with `--mutate` failing. The only actionable process note is R-CRB-3: the target branch is stale/diverged and should not be merged into `origin/optimal-noisy` because the content is already integrated.
