import AssemblyP1.SpectrumBEST
import AssemblyP1.BESTTreePaths

/-! Each unlabelled type-tree contributes the product of its capacities,
so the tree count in the exact spectrum formula is literally the usual
weighted directed arborescence sum. -/
namespace AssemblyP1.SpectrumBESTWeights
open SpectrumBEST BESTCyclic BESTCount BESTLastExit LabelledEulerTour
open scoped Classical BigOperators
variable {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}

abbrev Vtx := Fin (L-1) → α

abbrev ActiveTypes (c : (Fin L → α) → ℕ) (r : Vtx (α:=α) (L:=L)) :=
  ActiveVertex (tail c) (allEdges (EdgeCopy c)) r

abbrev TypeChoice (c : (Fin L → α) → ℕ) (r : Vtx (α:=α) (L:=L)) :=
  (v : ActiveTypes c r) → {w : Fin L → α // OrientedRigidity.winPrefix w=v.val ∧ 0<c w}

/-- The unlabelled edge-type trees, with identical reachability criterion
as the labelled trees. -/
def TypeTree (c : (Fin L → α) → ℕ) (r : Vtx (α:=α) (L:=L)) :=
  {t : TypeChoice c r // ∃ rank : Vtx (α:=α) (L:=L) → ℕ,
    ∀ v, rank (OrientedRigidity.winSuffix (t v).val) < rank v.val}

noncomputable instance (c : (Fin L → α) → ℕ) (r : Vtx (α:=α) (L:=L)) :
    Fintype (TypeTree c r) := by
  unfold TypeTree
  infer_instance

noncomputable def projectTree {c : (Fin L → α) → ℕ} {r : Vtx (α:=α) (L:=L)}
    (t : ExitTree (tail c) (head c) (allEdges (EdgeCopy c)) r) :
    TypeTree c r := by
  refine ⟨fun v => ⟨(t.val v).val.1,?_,Nat.zero_lt_of_lt (t.val v).val.2.isLt⟩,?_⟩
  · have he := (List.mem_filter.mp (t.val v).property).2
    exact of_decide_eq_true he
  · exact t.property

abbrev TreeLabellings {c : (Fin L → α) → ℕ} {r : Vtx (α:=α) (L:=L)} (t : TypeTree c r) :=
  (v : ActiveTypes c r) → Fin (c (t.val v).val)

noncomputable def labelledTreeEquiv {c : (Fin L → α) → ℕ} (r : Vtx (α:=α) (L:=L)) :
    ExitTree (tail c) (head c) (allEdges (EdgeCopy c)) r ≃
      ((t : TypeTree c r) × TreeLabellings t) := by
  refine ⟨fun t => ⟨projectTree t,fun v => (t.val v).val.2⟩,
    fun z => ⟨fun v => ⟨⟨(z.1.val v).val,z.2 v⟩,?_⟩,z.1.property⟩,?_,?_⟩
  · apply List.mem_filter.mpr
    exact ⟨mem_allEdges _,decide_eq_true (z.1.val v).property.1⟩
  · intro t
    apply Subtype.ext
    funext v
    apply Subtype.ext
    rfl
  · rintro ⟨t,l⟩
    rfl

/-- Explicit capacity-weight sum over unlabelled edge-type trees. -/
theorem treeCount_weight_sum (c : (Fin L → α) → ℕ) (r : Vtx (α:=α) (L:=L)) :
    treeCount c r = ∑ t : TypeTree c r, ∏ v : ActiveTypes c r, c (t.val v).val := by
  unfold treeCount
  rw [Fintype.card_congr (labelledTreeEquiv r),Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]

#print axioms treeCount_weight_sum
end AssemblyP1.SpectrumBESTWeights
