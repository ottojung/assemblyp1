/-
# Concrete instances for the q35 review (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

Small, kernel-checked inhabitants of the hypotheses of the new
`Noisy5BLGuardRAM28` endpoints, so that the statements are not vacuous.
The machine width is `8`, the footprint set is `{1}`, the concrete block is
`imm 3 1; store 3 4` (store register `4` to the cell whose address is held in
register `3`, i.e. cell `1`), and the state is the all-zero 8-bit state.

The two `writesOnly` facts at the end show that neither `1` nor `5` can be
dropped from the `(S)` footprint: both cells are really stored to.

This file is documentation-level verification (not part of the library
glob); check it with `lake env lean docs/research/verify_506_guard_q35_review_instance.lean`.

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque` or
`extern` is used.
-/
import AssemblyP1.Noisy5BLGuardRAM28

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM28

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal)
open AssemblyP1.Noisy5BLGuardRAM22 (sBranchCode)

/-- The concrete 8-bit state: zero registers, zero memory, empty tape. -/
def reviewState : State 8 :=
  { regs := fun _ => 0, mem := fun _ => 0, bits := [] }

/-- Store register `4` to cell `1` (the address comes from register `3`). -/
def reviewBlock : List Instr := [.imm 3 1, .store 3 4]

/-- The scan of the concrete block: the store address is the known constant
`1`, which is allowed. -/
theorem reviewBlock_scan :
    scanBlock {1} (fun _ => none) reviewBlock =
      some (Function.update (fun _ => none) 3 (some 1)) := rfl

/-- `scanBlock_frame` at concrete values: the block preserves memory outside
`{1}` and leaves `1` in register `3`. -/
theorem review_scanBlock_frame :
    (∀ a, a < 2 ^ 8 → a ∉ ({1} : Finset ℕ) →
        memVal (execBlock reviewBlock reviewState) a = memVal reviewState a) ∧
      regVal (execBlock reviewBlock reviewState) 3 = 1 := by
  have h := scanBlock_frame {1}
    (by intro v hv; rw [Finset.mem_singleton] at hv; subst hv; norm_num)
    reviewBlock (fun _ => none) (Function.update (fun _ => none) 3 (some 1))
    reviewState reviewBlock_scan none_invariant
  exact ⟨h.2, h.1 3 1 (by simp) (by decide)⟩

/-- The concrete block satisfies the footprint condition for `{1}`. -/
theorem reviewBlock_writesOnly : CodeWritesOnly ({1} : Finset ℕ) (block reviewBlock) := by
  show writesOnly ({1} : Finset ℕ) (block reviewBlock) = true
  decide

/-- `Runs.mem_frame` at concrete values. -/
theorem review_block_mem_frame :
    ∀ a, a < 2 ^ 8 → a ∉ ({1} : Finset ℕ) →
      memVal (execBlock reviewBlock reviewState) a = memVal reviewState a :=
  Runs.mem_frame (block_runs reviewBlock reviewState) {1}
    (by intro v hv; rw [Finset.mem_singleton] at hv; subst hv; norm_num)
    reviewBlock_writesOnly

/-- `Runs.get_frame` at concrete values: register `0` is untouched. -/
theorem review_block_get_frame :
    (execBlock reviewBlock reviewState).get 0 = reviewState.get 0 :=
  Runs.get_frame (block_runs reviewBlock reviewState) 0 (by decide)

/-- `read_index_lt` at `n = 3`, `L = 5`, `i = 2`, `j = 4`: `14 < 15`. -/
theorem review_read_index_lt :
    2 * 5 + 4 < 3 * 5 :=
  read_index_lt (⟨2, by norm_num⟩ : Fin 3) ⟨4, by norm_num⟩

/-- Both footprint cells fit the machine: `1, 5 < 2 ^ width 1 2`. -/
theorem review_one_five_lt_width :
    ∀ v ∈ ({1, 5} : Finset ℕ), v < 2 ^ width 1 2 :=
  one_five_lt_width 1 2

/-- Dropping cell `1` (keeping only `5`) makes the scan fail: cell `1` is
really stored to. -/
theorem review_footprint_needs_one : writesOnly ({5} : Finset ℕ) sBranchCode = false := by
  decide

/-- Dropping cell `5` (keeping only `1`) makes the scan fail: cell `5` is
really stored to. -/
theorem review_footprint_needs_five : writesOnly ({1} : Finset ℕ) sBranchCode = false := by
  decide

/-! ## The static store sites

The enumeration below mirrors `scanBlock` (same constant tracking) but also
records the resolved address of every `.store`, counting both branch arms
and scanning each loop body once.  It is a review-side computation, not a
proved semantic characterization; it substantiates the note's "stores in
exactly three places". -/

/-- The resolved address of every `.store` in an instruction list, in order. -/
def storesBlock (A : Finset ℕ) : (Reg → Option ℕ) → List Instr → Option (List ℕ)
  | _kn, [] => some []
  | kn, .imm d k :: is => storesBlock A (Function.update kn d (some k)) is
  | kn, .mov d src :: is => storesBlock A (Function.update kn d (kn src)) is
  | kn, .bin _ d _ _ :: is => storesBlock A (Function.update kn d none) is
  | kn, .load d _ :: is => storesBlock A (Function.update kn d none) is
  | kn, .store a _ :: is =>
      match kn a with
      | some v => if v ∈ A then (storesBlock A kn is).map (List.cons v) else none
      | none => none
  | kn, .readBit d ok :: is =>
      storesBlock A (Function.update (Function.update kn d none) ok none) is

/-- The static store sites of a code, with `codeScan`'s knowledge threading. -/
def storesCode (A : Finset ℕ) : (Reg → Option ℕ) → Code → Option (List ℕ)
  | _kn, .skip => some []
  | kn, .prim i => storesBlock A kn [i]
  | kn, .seq a b =>
      match codeScan A kn a with
      | some kn1 => (storesCode A kn a).bind (fun xs => (storesCode A kn1 b).map (xs ++ ·))
      | none => none
  | kn, .branch _ a b =>
      (storesCode A kn a).bind (fun xs => (storesCode A kn b).map (xs ++ ·))
  | _kn, .loop _ body => storesCode A (fun _ => none) body

/-- The `(S)` branch has exactly three static store sites, at cells `1`, `5`
and `5` (the note's `bumpU`, `sLinSetup` and `accBlock`). -/
theorem review_store_sites :
    storesCode ({1, 5} : Finset ℕ) (fun _ => none) sBranchCode = some [1, 5, 5] := by
  decide

/-! ## `hA` is necessary -/

/-- The 1-bit state. -/
def reviewStateOne : State 1 :=
  { regs := fun _ => 0, mem := fun _ => 0, bits := [] }

/-- Without the width hypothesis `hA`, the register invariant of
`scanBlock_frame` fails: at `w = 1` the scan tracks `2` in register `3`
(`2 ∈ {2}`), but `encode 1 2 = 0`, so the executed register value is `0`. -/
theorem review_hA_necessary :
    scanBlock {2} (fun _ => none) [.imm 3 2] =
        some (Function.update (fun _ => none) 3 (some 2)) ∧
      regVal (execBlock [.imm 3 2] reviewStateOne) 3 = 0 :=
  ⟨rfl, rfl⟩

end AssemblyP1.Noisy5BLGuardRAM28
