import AssemblyP1.BESTLastExit
import Mathlib.Data.Fintype.Perm

/-! Finite cardinalities of local edge orders, with or without a
prescribed last edge. Parallel edges are different elements of E. -/
namespace AssemblyP1.BESTOrderCount
open scoped Classical BigOperators
variable {E : Type} [DecidableEq E] [Fintype E]

def Ordering (A : List E) := {l : List E // l.Perm A}

def indexOrdering {A : List E} (l : Ordering A) : Fin A.length → E :=
  fun i => l.val.get (Fin.cast l.property.length_eq.symm i)

omit [DecidableEq E] [Fintype E] in
theorem indexOrdering_injective (A : List E) :
    Function.Injective (indexOrdering (A:=A)) := by
  intro x y h
  apply Subtype.ext
  apply List.ext_get (x.property.length_eq.trans y.property.length_eq.symm)
  intro n hx hy
  have hn : n < A.length := by rw [← x.property.length_eq]; exact hx
  exact congrFun h ⟨n,hn⟩

noncomputable instance (A : List E) : Fintype (Ordering A) := by
  letI : Finite (Ordering A) := Finite.of_injective _ (indexOrdering_injective A)
  exact Fintype.ofFinite _

/-- Orders of a list of distinct edges are all permutations of its
positions. This uses actual lists, rather than a count assumption. -/
noncomputable def listOrderEquiv (A : List E) (hA : A.Nodup) :
    Ordering A ≃ Equiv.Perm (Fin A.length) := by
  let a : Fin A.length ≃ {e : E // e ∈ A} :=
    Equiv.ofBijective (fun i => ⟨A.get i,A.get_mem i⟩) (by
      constructor
      · intro x y h
        exact hA.get_inj_iff.mp (congrArg Subtype.val h)
      · rintro ⟨e,he⟩
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
        exact ⟨i,Subtype.ext hi⟩)
  let b (l : Ordering A) : Fin A.length ≃ {e : E // e ∈ A} :=
    Equiv.ofBijective (fun i => ⟨indexOrdering l i,l.property.mem_iff.mp (l.val.get_mem _)⟩) (by
      constructor
      · intro x y h
        have hnd := l.property.nodup_iff.mpr hA
        have he := hnd.get_inj_iff.mp (congrArg Subtype.val h)
        exact Fin.ext (congrArg (fun i : Fin l.val.length => i.val) he)
      · rintro ⟨e,he⟩
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp (l.property.mem_iff.mpr he)
        refine ⟨Fin.cast l.property.length_eq i,?_⟩
        exact Subtype.ext (by simpa [indexOrdering] using hi))
  let f : Ordering A → Equiv.Perm (Fin A.length) := fun l => (b l).trans a.symm
  let g : Equiv.Perm (Fin A.length) → Ordering A := fun p =>
    ⟨List.ofFn (fun i => A.get (p i)),by
      apply List.perm_of_nodup_nodup_toFinset_eq
      · apply List.nodup_ofFn.mpr
        intro i j h
        exact p.injective (hA.get_inj_iff.mp h)
      · exact hA
      · ext e
        rw [List.mem_toFinset,List.mem_toFinset,List.mem_ofFn,List.mem_iff_get]
        constructor
        · rintro ⟨i,hi⟩; exact ⟨p i,hi⟩
        · rintro ⟨i,hi⟩; exact ⟨p.symm i,by simpa using hi⟩⟩
  refine ⟨f,g,?_,?_⟩
  · intro l
    apply indexOrdering_injective A
    funext i
    change (List.ofFn (fun i => A.get (f l i))).get _ = _
    rw [List.get_ofFn]
    change (a (a.symm (b l i))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  · intro p
    apply Equiv.ext
    intro i
    change a.symm (b (g p) i) = p i
    apply a.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change indexOrdering (g p) i = A.get (p i)
    unfold indexOrdering g
    rw [List.get_ofFn]
    rfl

omit [DecidableEq E] in
theorem card_ordering (A : List E) (hA : A.Nodup) :
    Fintype.card (Ordering A) = A.length.factorial := by
  rw [Fintype.card_congr (listOrderEquiv A hA),Fintype.card_perm,Fintype.card_fin]

def LastOrdering (A : List E) (e : E) :=
  {l : Ordering A // l.val.getLast? = some e}

noncomputable instance (A : List E) (e : E) : Fintype (LastOrdering A e) := by
  unfold LastOrdering
  infer_instance

/-- Prescribing the last labelled edge removes exactly that edge from
the list of freely ordered edges. -/
noncomputable def lastOrderEquiv (A : List E) (hA : A.Nodup) (e : E) (he : e ∈ A) :
    LastOrdering A e ≃ Ordering (A.erase e) := by
  have hperm : (A.erase e ++ [e]).Perm A := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · apply List.nodup_append.mpr
      refine ⟨hA.erase _,by simp,?_⟩
      intro x hx y hy hxy
      simp at hy
      subst y
      subst x
      exact hA.not_mem_erase hx
    · exact hA
    · ext x
      by_cases hx : x=e
      · subst x; simp [he]
      · simp [hx,List.mem_erase_of_ne hx]
  refine ⟨fun l => ⟨l.val.val.erase e,l.val.property.erase _⟩,
    fun l => ⟨⟨l.val++[e],(l.property.append_right _).trans hperm⟩,List.getLast?_concat⟩,?_,?_⟩
  · intro l
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨P,hP⟩ := List.getLast?_eq_some_iff.mp l.property
    have hn : e ∉ P := by
      have hnd := l.val.property.nodup_iff.mpr hA
      rw [hP] at hnd
      exact fun h => (List.nodup_append.mp hnd).2.2 e h e (by simp) rfl
    change l.val.val.erase e ++ [e] = l.val.val
    rw [hP,List.erase_append_right _ hn]
    simp
  · intro l
    apply Subtype.ext
    have hn : e ∉ l.val := by
      intro hm
      have hz := l.property.mem_iff.mp hm
      exact hA.not_mem_erase hz
    change (l.val++[e]).erase e = l.val
    rw [List.erase_append_right _ hn]
    simp

theorem card_last_ordering (A : List E) (hA : A.Nodup) (e : E) (he : e ∈ A) :
    Fintype.card (LastOrdering A e) = (A.length-1).factorial := by
  rw [Fintype.card_congr (lastOrderEquiv A hA e he),card_ordering _ (hA.erase e),
    List.length_erase_of_mem he]

#print axioms card_ordering
#print axioms card_last_ordering
end AssemblyP1.BESTOrderCount
