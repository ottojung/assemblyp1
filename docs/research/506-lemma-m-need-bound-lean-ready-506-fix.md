# #506 M2: Lemma M need-bound arithmetic fact (corrected packet)

Status: corrected small arithmetic support packet (no Lean file added; no M2 closure claim).
2026-12-30, branch `research/506-s51-lemma-m-lean-fix-20261230`, based on
`origin/optimal-noisy`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2
only, exactly `epsilon = 1/20`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`).

## Why this replaces the failed Lean-ready packet

The earlier packet (`ace0ec731`, `FormalProofs/LemmaMNeedBound506.lean` +
note/verifier) was independently audited as **FAIL / NOT MERGEABLE** because the
Lean file did not typecheck in the available environment:
`lake env lean FormalProofs/LemmaMNeedBound506.lean` failed with
`unknown module prefix 'Mathlib'` (mathlib oleans unavailable / not built in the
worktree). The math and Python checks passed, but the Lean artifact was not
verified by compilation. See the audit note
`docs/research/506-lemma-m-need-bound-lean-ready-506-audit.md` (commit
`8c0e335bf` in the audit worktree).

This corrected packet does **not** add a `.lean` file under `FormalProofs/` or
`AssemblyP1/` because targeted Lean compilation is not possible in this
environment (no `.lake` / no mathlib oleans). The checked artifact here is the
Python verifier plus this note. A Lean candidate is recorded below as an
uncompiled code block only; it is **not** claimed to compile or typecheck.

## Settled fact (from Lemma M)

For a circular word of length `h >= 2`, Lemma M
([tournament-bgl-506.md](tournament-bgl-506.md), audited) defines

`need(h) = 2*h + h*ceil(log2 h) + 1`.

The correctness argument uses

`0 <= Delta < 4^h * h! < 2^need(h)`,

because `h! <= h^h <= 2^(h*ceil(log2 h))` and `4^h = 2^(2*h)`, hence

`4^h * h! <= 2^(2*h) * h^h <= 2^(2*h + h*ceil(log2 h)) < 2^need(h)`.

This is a local arithmetic fact only; the CRT/determinant correctness and the
runtime bound remain in Lemma M.

## Corrected Lean candidate (uncompiled, not added as a file)

The following is a small Lean candidate for a future environment with mathlib
oleans built for the pinned toolchain. It is intentionally kept out of
`FormalProofs/`/`AssemblyP1/` in this packet because it has not been compiled
here.

```lean
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log

namespace AssemblyP1

/-- Ceiling-log2 in the form used by the Lemma M note for `h >= 2`:
`ceil(log2 h) = Nat.log 2 (h-1) + 1` (bit-length of `h-1`). -/
def lemmaMCeilLog2 (h : ℕ) : ℕ := Nat.log 2 (h - 1) + 1

/-- The Lemma M prime-sum stopping threshold. -/
def lemmaMNeed (h : ℕ) : ℕ := 2 * h + h * lemmaMCeilLog2 h + 1

lemma le_two_pow_lemmaMCeilLog2 (h : ℕ) (hh : 2 ≤ h) : h ≤ 2 ^ lemmaMCeilLog2 h := by
  -- For h >= 2, let k = Nat.log 2 (h-1), so (h-1) < 2^(k+1), hence h <= 2^(k+1).
  have hlt : h - 1 < 2 ^ (Nat.log 2 (h - 1) + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by decide : 1 < 2) (h - 1)
    simpa [Nat.log2_eq_log_two] using this
  unfold lemmaMCeilLog2
  omega

lemma factorial_le_pow_self' (h : ℕ) : Nat.factorial h ≤ h ^ h := by
  simpa using Nat.factorial_le_pow h

/-- Core arithmetic fact for Lemma M (#506):
`4^h * h! < 2^need(h)` for `h >= 2`. -/
theorem four_pow_mul_factorial_lt_two_pow_lemmaMNeed (h : ℕ) (hh : 2 ≤ h) :
    4 ^ h * Nat.factorial h < 2 ^ lemmaMNeed h := by
  have hfact : Nat.factorial h ≤ h ^ h := factorial_le_pow_self' h
  have hle : h ≤ 2 ^ lemmaMCeilLog2 h := le_two_pow_lemmaMCeilLog2 h hh
  have hpow : h ^ h ≤ (2 ^ lemmaMCeilLog2 h) ^ h := Nat.pow_le_pow_left hle h
  have hpow' : (2 ^ lemmaMCeilLog2 h) ^ h = 2 ^ (h * lemmaMCeilLog2 h) := by
    rw [← Nat.pow_mul]
    ring_nf
  have h4 : 4 ^ h = 2 ^ (2 * h) := by
    calc
      4 ^ h = (2 ^ 2) ^ h := by norm_num
      _ = 2 ^ (2 * h) := by rw [← Nat.pow_mul]
  have hmain : 4 ^ h * Nat.factorial h ≤ 2 ^ (2 * h + h * lemmaMCeilLog2 h) := by
    calc
      4 ^ h * Nat.factorial h = 2 ^ (2 * h) * Nat.factorial h := by rw [h4]
      _ ≤ 2 ^ (2 * h) * h ^ h := Nat.mul_le_mul_left _ hfact
      _ ≤ 2 ^ (2 * h) * (2 ^ lemmaMCeilLog2 h) ^ h := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (2 * h) * 2 ^ (h * lemmaMCeilLog2 h) := by rw [hpow']
      _ = 2 ^ (2 * h + h * lemmaMCeilLog2 h) := by rw [← Nat.pow_add]
  have hlt : 2 ^ (2 * h + h * lemmaMCeilLog2 h) < 2 ^ lemmaMNeed h := by
    unfold lemmaMNeed
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact Nat.lt_of_le_of_lt hmain hlt

end AssemblyP1
```

## Proof sketch (matches the candidate)

1. `h! <= h^h` by `Nat.factorial_le_pow`.
2. `h <= 2^(ceilLog2 h)` because `Nat.log 2 (h-1) = k` gives `h-1 < 2^(k+1)`.
3. Therefore `h^h <= (2^(ceilLog2 h))^h = 2^(h*ceilLog2 h)`.
4. `4^h = 2^(2*h)`, so `4^h * h! <= 2^(2*h + h*ceilLog2 h) < 2^(need h)`.

## Evidence / checks

- Arithmetic verifier (checked): `python3 -I docs/research/verify_506_lemma_m_need_bound_fix.py` -> `OK`.
- Mutation check (checked): `python3 -I docs/research/verify_506_lemma_m_need_bound_fix.py --mutate` detects the missing `2*h` factor and the floor-log mutation (exit 1 with MUTATION FAIL lines).
- Lean compile: **not possible in this environment** (no mathlib oleans / no `.lake` build). No `.lean` file added.

## Epistemic status

- [proved: arithmetic] The inequality is a settled consequence of `h! <= h^h` and `h <= 2^ceil(log2 h)`.
- [Lean candidate, not compiled] The statement/proof term is recorded as an uncompiled candidate only; no Lean typecheck was obtained.
- No M2 closure claim.
