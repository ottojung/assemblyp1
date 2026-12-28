# Audit: two-block band obstruction (L < h < 2L) in `two-block-certificates-506.md` (Section 10)

Date: 2026-12-28
Auditor: Iceman Free (OpenCode) (independent audit pass, no merge of target branch)

Target commit (audited): `b170d776a503ebf05127a5eaef076e9246fc794a` (`research/506-s51-twoblockcert-20261225`, origin)
Target note: `docs/research/two-block-certificates-506.md`, Section 10 “Two-block certificates in the band `L < h < 2L`”.
Audit branch: `research/506-s51-twoblockbandaudit-20261228` (based on `origin/optimal-noisy` `690b7eaa3967a06ddd9dc281eb2cefc5363ea3e3`).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon = 1/20`). No milestone-2 closure/lower-bound claim.

## Per-item verdicts

| Item | Verdict | Evidence / repair |
|---|---|---|
| Target commit identity/signature/scope | **PASS** | `git show --stat b170d776` changes only `docs/research/two-block-certificates-506.md` (+35). `git verify-commit b170d776` reports good signature by Otto Jung key `08AF2726387BD4A4C87DF1821BEDDF96D7B1BA2B` (fingerprint `8B9B E811 8B8A 2DD8 7CE7  A5C4 2522 8D24 4DA2 6B30`). Parent `043692d4` is ancestor of `origin/optimal-noisy`. |
| Lemma B1 (band forces end regime) | **PASS with repairs** (R-TBBA-3) | Correct: for `L>=400`, `L<h<2L` gives `H_0(h)=2L`; `Full(2L)` is false since `k(800)=29`, `bitlen(320000)=19`, `rho^29*19 = 88.60121696380011 > 64` (exact rational ratio `1.3843940150593768`), and `k(2L)=min(klog(2L),L)`, `bitlen(2L^2)` are nondecreasing in `L` (checked 400..20000). Therefore `D_S=D_end={lambda}` and end regime holds at scales with `Full(H)` false. R-TBBA-3 fixes proof wording (definition of `Full`, not “by Proposition REG”; monotonicity stated directly), brace/backtick typo, and states tested family includes contiguous `k`-mers plus end pattern. |
| Witness B2 (band SHADOW obstruction) | **PASS with repairs** (R-TBBA-1, R-TBBA-2) | Correct at the fixed instance `L=1000,h=1600,lambda=999,k_S=33`, `S=A^1098 C A^500 C` (length 1600, C at 1098,1599, primitive). `F=S[100,1099)=A^998 C` has `c(F)=1` with only anchor 100 (`y=601` fails because `S[1098]=C` while `F[497]=A`). Contiguous 33-mers are exactly `A^33` (count 1534) and `A^32C` (count 2, anchors 1066,1567), min 2. End pattern `[0,17)∪[983,999)` has count 2 (anchors 100,601); last block is `A^15C` (`F[983..997]=A`, `F[998]=C`). Thus end-regime family min is 2 > 1 = c(F). R-TBBA-1 restricts B2/Corollary to this fixed instance (target incorrectly claimed `L>=400` with `h=1600` band for all L and used `A^998C` for all L; in fact `L<h<2L` with `h=1600` means `801<=L<=1599`, and the window form differs for `L!=1000`). R-TBBA-2 fixes count/proof errors (anchor 601 excluded for `c(F)`; contiguous minimum attained at `A^{k_S-1}C=A^32C`, not `A^{b_1}C`; end-pattern last block is `A^{b_2-1}C`, not `A^{b_2}C`; correct anchor arithmetic). |
| Corollary B3 | **PASS with repairs** (R-TBBA-1, R-TBBA-2) | Follows from Lemma B1 and repaired Witness B2 for the fixed instance. Wording restricted to `L=1000,h=1600`; no general-band completeness claim, no row-by-row claim, no C_506(1000) membership claim, no milestone-2 closure. |
| Scope/non-claims | **PASS with repairs** (R-TBBA-1) | Explicit non-claims retained and strengthened: no row-by-row exclusion, no other affordable mechanism excluded, no generalization beyond exhibited witness, no `S in C_506(1000)` claim, no claim that same `h=1600` witness covers every `L>=400`, no lower bound / closure / milestone-2 completion. |
| Verifier reference / reproducibility | **FAIL -> PASS with repair** (R-TBBA-4) | Target commit message claimed `[verify_506_band_two_block.py]` verifies Section 10 and `--mutate` fails, but that verifier is the pre-existing old verifier for `docs/research/band-two-block-506.md` (different note/schema) and the target text referenced missing `verify_506_band_two_block_in_main.py` as a non-link. R-TBBA-4 adds independent stdlib verifier [verify_506_band_two_block_in_main.py](verify_506_band_two_block_in_main.py) (blocks A,B,L) and uses a markdown link in the note. |

## Repairs applied (2026-12-28)

- **R-TBBA-1 (major, scope).** Restricted Witness B2/Corollary B3 to the fixed instance `L=1000, h=1600, lambda=999, k_S=33`; removed the false universal claim “For `L>=400` ... `h=1600` (band ...)” and the false universal window form `A^998 C`; added explicit non-claims that `S in C_506(1000)` is not checked and that the same `h=1600` witness is not claimed for every `L>=400`.
- **R-TBBA-2 (major, arithmetic/proof).** Corrected `c(F)` proof to exclude `y=601` (`S[1098]=C` at window offset 497). Corrected contiguous-k_S-mer statement to exact counts `A^33:1534`, `A^32C:2` (minimum at `A^{k_S-1}C`, not `A^{b_1}C`). Corrected end-pattern last block to `A^{15}C = A^{b_2-1}C` on columns 983..998 and gave correct anchor mapping at `y=601`; end-pattern count remains 2 at anchors 100,601.
- **R-TBBA-3 (low, wording/arithmetic presentation).** Lemma B1 proof now uses definition of `Full` (divide by `L`) and states nondecreasing-factor argument directly; records exact `L=400` values (`k(800)=29`, `bitlen(320000)=19`, ratio `1.384394...`); fixes brace/backtick typo and states end-regime family contains contiguous `k(H_0)`-mers plus end pattern.
- **R-TBBA-4 (reproducibility).** Added independent verifier `docs/research/verify_506_band_two_block_in_main.py` (stdlib, `python3 -I`) with blocks A/B/L and `--mutate`; updated Section 10 to reference it as a markdown link.

## Verifier evidence

Commands (workdir `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/twoblockbandaudit`):

```text
$ python3 -I docs/research/verify_506_band_two_block_in_main.py
OK: verify_506_band_two_block_in_main.py passed (A,B,L)
exit=0

$ python3 -I docs/research/verify_506_band_two_block_in_main.py --mutate
MUTATE: FAIL block A
MUTATE: FAIL block B
MUTATE: FAIL block L
MUTATE: caught 3/3 blocks
exit=1
```

Extra statement-level mutations (12, temporary patched copies under `/tmp/opencode/muts/`, each run with `python3 -I`; exact outputs):

```text
M1_full2L_true_at_400: changed L=400 Full(2L) anchor inequality to <=64 -> FAIL block A, exit=1
M2_full2L_sample_allows_true: changed sampled Full(2L) expectation to True -> FAIL block A, exit=1
M3_band_allows_L400: changed fixed-instance band check to allow L=400 -> FAIL block A, exit=1
M4_cF_count_2: changed c(F) expected count to 2 -> FAIL block B, exit=1
M5_cF_anchor_601: changed c(F) expected anchors to [100,601] -> FAIL block B, exit=1
M6_kmer_A32C_count_1: changed A^32C expected count to 1 -> FAIL block B, exit=1
M7_end_pattern_count_1: changed end-pattern expected count to 1 -> FAIL block B, exit=1
M8_end_pattern_occ_only_100: changed end-pattern expected anchors to [100] -> FAIL block B, exit=1
M9_wrong_C_positions: changed S C positions to [1098,1598] -> FAIL block B, exit=1
M10_wrong_kS: changed k_S/klog(1600) expectation to 34 -> FAIL block B, exit=1
M11_wrong_window: changed F to A^999 -> FAIL block B, exit=1
M12_family_min_is_1: changed family-minimum expectation to 1 -> FAIL block B, exit=1
M13_end_occ_extra: changed end-pattern anchors to [100,601,602] -> FAIL block B, exit=1
M14_anchor_601_only: changed c(F) anchor to [601] -> FAIL block B, exit=1
```

(2 additional vacuous mutations were attempted and discarded from evidence: disabling the missing-link branch was not triggered because no link was missing; relaxing family min to `>=1` was not falsifying. They are not counted as catches.)

## Docs check

```text
$ python3 scripts/check-research-docs.py
research documentation integrity checks passed
exit=0
```

## Non-claims / scope

- No Lean proof, no `axiom`/`sorry`/`admit` added.
- No milestone-2 closure claim, no lower-bound claim, no general band closure claim.
- No claim that witness `S` is in `C_506(1000)`.
- No merge of target/audit branch into `optimal-noisy`; this is an audit record on the audit branch.

Overall for merge into optimal-noisy: **PASS with repairs (R-TBBA-1..R-TBBA-4 applied; target Section 10 was not merge-clean as stated and required scope/arithmetic/verifier repairs).**
