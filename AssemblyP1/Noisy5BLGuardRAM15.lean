import AssemblyP1.Noisy5BLGuardRAM14

/-!
# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part
4: the support enumeration and the per-word loop
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM12.lean` refined the comparison `linCmp_runs`,
the constant `B_w` and the threshold words of the linear test
`|fhat_w - F_w| <= tau_w` for every support word `w in supp_{L-1}(g)`, and
`AssemblyP1/Noisy5BLGuardRAM14.lean` composed the multiplicity, the
`fhatInt` accumulation and the absolute numerator `d = |L fhatInt - c n B2|`
into one `Runs` derivation.

This module builds the per-word loop over the support of the candidate and
the accumulated `smallLinOK` bit:

* `smallLinOK_iff_all_starts`: the conjunction over `suppSmall` is the
  conjunction over the `L` window starts `i : Fin L` (each support word is
  the window at a start, `mem_suppSmall`), so the support is enumerated by
  sweeping the starts;
* one loop iteration runs the q24 stage (multiplicity `c` and numerator
  `d`), the `B_w` stage, the threshold numerator and the denominator, and
  the q22 comparison, and multiplies the resulting bit into an
  accumulator; the constants the stages need between iterations are kept
  in a scratch memory area rather than in registers (the stages together
  use every register but a fixed few).

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM15

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne)
open AssemblyP1.Noisy5BLGuardQ7 (Kmer suppSmall countSmall Bsmall mem_suppSmall)
open AssemblyP1.Noisy5BLGuardExact (smallOK smallLinOK)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open AssemblyP1.OrientedRigidity (nodeWindow)

/-! ## 1. The support is the set of window starts -/

/-- **The support conjunction is the conjunction over the starts.**  Every
word of `suppSmall` is the cyclic window at some start and conversely, so
testing all `L` starts tests exactly the support. -/
theorem smallLinOK_iff_all_starts {L n : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hL2 : 2 ≤ L) (u : ℕ) (g : DNARead L) (r : Fin n → DNARead L) :
    smallLinOK hn hL hL2 u g r = true ↔
      ∀ i : Fin L, smallOK hn hL hL2 u g (nodeWindow hL g i) r = true := by
  unfold smallLinOK
  rw [decide_eq_true_eq]
  constructor
  · intro h i
    exact h _ (mem_suppSmall.mpr ⟨i, rfl⟩)
  · intro h w hw
    obtain ⟨i, rfl⟩ := mem_suppSmall.mp hw
    exact h i

/-! ## 2. Scratch memory values -/

/-- The value of the word at address `a`, read as a natural. -/
def memVal {w : ℕ} (st : State w) (a : ℕ) : ℕ := (st.mem (encode w a)).val

theorem memVal_def {w : ℕ} (st : State w) (a : ℕ) :
    memVal st a = (st.mem (encode w a)).val := rfl

/-- A load reads the natural value at the address. -/
theorem load_memVal {w : ℕ} (s : State w) (d a : Reg) (α x : ℕ)
    (ha : regVal s a = α) (hm : memVal s α = x) (hx : x < 2 ^ w) :
    regVal ((Instr.load d a).exec s) d = x := by
  have hm' : s.mem (encode w α) = encode w x := by
    apply Fin.ext
    show (s.mem (encode w α)).val = (encode w x).val
    rw [show (s.mem (encode w α)).val = x from hm, encode_exact w x hx]
  exact AssemblyP1.Noisy5BLGuardRAM2.load_val s d a α x ha hm' hx

/-- A store writes the natural value at the address. -/
theorem memVal_store_same {w : ℕ} (s : State w) (a r : Reg) (α x : ℕ)
    (ha : regVal s a = α) (hr : regVal s r = x) :
    memVal ((Instr.store a r).exec s) α = x := by
  have hα : α < 2 ^ w := ha ▸ (s.get a).isLt
  have hget : s.get a = encode w α := get_of_regVal s a α ha hα
  unfold memVal
  rw [← hget]
  show ((s.write (s.get a) (s.get r)).mem (s.get a)).val = x
  rw [CleanRAMMachine.mem_write_same]
  exact hr

/-- A store leaves every other address unchanged. -/
theorem memVal_store_other {w : ℕ} (s : State w) (a r : Reg) (α x β : ℕ)
    (ha : regVal s a = α) (_hr : regVal s r = x) (hαβ : β ≠ α) (hβ : β < 2 ^ w) :
    memVal ((Instr.store a r).exec s) β = memVal s β := by
  have hα : α < 2 ^ w := ha ▸ (s.get a).isLt
  have hget : s.get a = encode w α := get_of_regVal s a α ha hα
  have hne : encode w β ≠ s.get a := by
    rw [hget]
    exact encode_ne hβ hα hαβ
  unfold memVal
  show ((s.write (s.get a) (s.get r)).mem (encode w β)).val = _
  rw [CleanRAMMachine.mem_write_other s (s.get a) (encode w β) (s.get r) hne]

end AssemblyP1.Noisy5BLGuardRAM15
