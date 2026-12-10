import AssemblyP1.PopulationReduction

/-!
# Counting anchor-containing candidates in clean all-length assembly

The held-out score proof counts each circular rotation class only once.
Every retained candidate contains the same first-block anchor read. The
count at length L+r is bounded by |alphabet|^r, without enumeration.
-/
namespace AssemblyP1.CleanAnchorCount
open Finset PopulationReduction
open scoped Classical

variable {α : Type} [Fintype α]

/-- Rotate a spelling to the chosen anchor position. -/
def shifted {G : ℕ} (hG : 0<G) (s : Fin G) (v : Fin G → α) : Fin G → α :=
  fun i => v ⟨(i.val+s.val)%G, Nat.mod_lt _ hG⟩

omit [Fintype α] in
/-- If two anchor-aligned spellings agree, the original words are rotations. -/
theorem shifted_eq_implies_rotation {G : ℕ} (hG : 0<G)
    (s t : Fin G) (x y : Fin G → α)
    (heq : shifted hG s x = shifted hG t y) :
    RotEquiv hG x y := by
  refine ⟨G-t.val+s.val, fun i => ?_⟩
  let j : Fin G := ⟨(i.val+(G-t.val))%G, Nat.mod_lt _ hG⟩
  have hh := congrFun heq j
  change x ⟨(j.val+s.val)%G, Nat.mod_lt _ hG⟩ =
    y ⟨(j.val+t.val)%G, Nat.mod_lt _ hG⟩ at hh
  have hx : (j.val+s.val)%G = (i.val+(G-t.val+s.val))%G := by
    dsimp [j]
    rw [Nat.mod_add_mod]
    congr 1
    omega
  have hy : (j.val+t.val)%G = i.val := by
    dsimp [j]
    rw [Nat.mod_add_mod]
    have ht : i.val+(G-t.val)+t.val=i.val+G := by omega
    rw [ht, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  simpa only [hx,hy] using hh

/-- The tail of an aligned word has only r free symbols. -/
def suffix {L r : ℕ} (v : Fin (L+r) → α) : Fin r → α :=
  fun i => v (Fin.natAdd L i)

/-- Counting lemma at exactly L+r: if each spelling contains an anchor
and no two listed spellings are rotation-equivalent, there are at most
|alphabet|^r candidates. The choice of anchor alignment is used only
in this counting proof, not as an algorithmic oracle. -/
theorem anchored_card (L r : ℕ) (hG : 0<L+r) (u : Fin L → α)
    (C : Finset (Fin (L+r) → α))
    (hanchor : ∀ v ∈ C, ∃ s : Fin (L+r), ∀ i : Fin L,
      shifted hG s v (Fin.castAdd r i)=u i)
    (hunique : ∀ x ∈ C, ∀ y ∈ C, RotEquiv hG x y → x=y) :
    C.card ≤ (Fintype.card α)^r := by
  classical
  let st : {v : Fin (L+r) → α // v ∈ C} → Fin (L+r) :=
    fun v => Classical.choose (hanchor v.1 v.2)
  let f : {v : Fin (L+r) → α // v ∈ C} → (Fin r → α) :=
    fun v => suffix (shifted hG (st v) v.1)
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply hunique x.1 x.2 y.1 y.2
    apply shifted_eq_implies_rotation hG (st x) (st y)
    funext i
    by_cases hi : i.val<L
    · let k : Fin L := ⟨i.val,hi⟩
      have hk : Fin.castAdd r k=i := Fin.ext rfl
      rw [← hk]
      have hx := Classical.choose_spec (hanchor x.1 x.2) k
      have hy := Classical.choose_spec (hanchor y.1 y.2) k
      exact hx.trans hy.symm
    · let k : Fin r := ⟨i.val-L, by omega⟩
      have hk : Fin.natAdd L k=i := by
        apply Fin.ext
        simp [k]
        omega
      rw [← hk]
      exact congrFun he k
  have h := Fintype.card_le_of_injective f hf
  simpa using h

#print axioms shifted_eq_implies_rotation
#print axioms anchored_card
end AssemblyP1.CleanAnchorCount
