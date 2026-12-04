import AssemblyP1.ScalarPrimitiveSpellings

/-! Existence of cyclic de Bruijn words via the existing Eulerian
circulation spelling theorem. -/
namespace AssemblyP1.DeBruijnExistence

open OrientedRigidity PopulationReduction Finset
variable {α : Type} [DecidableEq α] [Fintype α]

theorem prefix_fiber_card (m : ℕ) (v : Fin ((m+1)-1) → α) :
    (eOut (winPrefix (L:=m+1)) v).card = Fintype.card α := by
  classical
  unfold eOut
  rw [← Finset.card_univ (α:=α)]
  apply Finset.card_bij (fun w _ => w (Fin.last m))
  · simp
  · intro w hw z hz he
    have hwv := (Finset.mem_filter.mp hw).2
    have hzv := (Finset.mem_filter.mp hz).2
    funext i
    by_cases hi : i.val=m
    · have hi' : i=Fin.last m := Fin.ext hi
      simpa only [hi'] using he
    · let j : Fin ((m+1)-1) := ⟨i.val,by omega⟩
      have hh := congrFun (hwv.trans hzv.symm) j
      change w ⟨j.val,by have := j.isLt; omega⟩ = z ⟨j.val,by have := j.isLt; omega⟩ at hh
      have heq : (⟨j.val,by have := j.isLt; omega⟩ : Fin (m+1)) = i := Fin.ext rfl
      rwa [heq] at hh
  · intro a _
    let w : Fin (m+1) → α := fun i =>
      if hi : i.val < (m+1)-1 then v ⟨i.val,hi⟩ else a
    refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · funext j
      exact dite_eq_left j.isLt
    · dsimp [w]
      rw [dite_eq_right (by simp)]

theorem suffix_fiber_card (m : ℕ) (v : Fin ((m+1)-1) → α) :
    (eIn (winSuffix (L:=m+1)) v).card = Fintype.card α := by
  classical
  unfold eIn
  rw [← Finset.card_univ (α:=α)]
  apply Finset.card_bij (fun w _ => w 0)
  · simp
  · intro w hw z hz he
    have hwv := (Finset.mem_filter.mp hw).2
    have hzv := (Finset.mem_filter.mp hz).2
    funext i
    by_cases hi : i.val=0
    · have hi' : i=0 := Fin.ext hi
      simpa only [hi'] using he
    · let j : Fin ((m+1)-1) := ⟨i.val-1,by omega⟩
      have hj := congrFun (hwv.trans hzv.symm) j
      unfold winSuffix at hj
      have hj' : (⟨j.val+1,by have := j.isLt; omega⟩ : Fin (m+1))=i :=
        Fin.ext (by dsimp [j]; omega)
      simpa only [hj'] using hj
  · intro a _
    let w : Fin (m+1) → α := fun i =>
      if hi : i.val=0 then a else v ⟨i.val-1,by have := i.isLt; omega⟩
    refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · funext j
      change w ⟨j.val+1,by have := j.isLt; omega⟩ = v j
      simp [w]
    · simp [w]

theorem all_edges_balanced (m : ℕ) :
    CircBalanced (winPrefix (α:=α) (L:=m+1)) winSuffix (fun _ => 1) := by
  intro v
  simp only [Finset.sum_const,smul_eq_mul,mul_one]
  rw [prefix_fiber_card,suffix_fiber_card]

/-- Sliding a window along the concatenation of two vertices yields a
path from the first to the second. -/
def slideVertex (m : ℕ) (u v : Fin ((m+1)-1) → α) (t : ℕ) (ht : t ≤ m) :
    Fin ((m+1)-1) → α := fun i =>
  if h : t+i.val < (m+1)-1 then u ⟨t+i.val,h⟩
  else v ⟨t+i.val-((m+1)-1),by have := i.isLt; omega⟩

def slideEdge (m : ℕ) (u v : Fin ((m+1)-1) → α) (t : ℕ) (ht : t < m) :
    Fin (m+1) → α := fun i =>
  if h : t+i.val < (m+1)-1 then u ⟨t+i.val,h⟩
  else v ⟨t+i.val-((m+1)-1),by have := i.isLt; omega⟩

omit [DecidableEq α] [Fintype α] in
theorem slide_start (m : ℕ) (u v : Fin ((m+1)-1) → α) :
    slideVertex m u v 0 (by omega) = u := by
  funext i
  simp [slideVertex]

omit [DecidableEq α] [Fintype α] in
theorem slide_end (m : ℕ) (u v : Fin ((m+1)-1) → α) :
    slideVertex m u v m (le_refl _) = v := by
  funext i
  simp [slideVertex]

omit [DecidableEq α] [Fintype α] in
theorem slide_tail (m : ℕ) (u v : Fin ((m+1)-1) → α) (t : ℕ) (ht : t < m) :
    winPrefix (slideEdge m u v t ht) = slideVertex m u v t ht.le := by
  funext i
  rfl

omit [DecidableEq α] [Fintype α] in
theorem slide_head (m : ℕ) (u v : Fin ((m+1)-1) → α) (t : ℕ) (ht : t < m) :
    winSuffix (slideEdge m u v t ht) = slideVertex m u v (t+1) (by omega) := by
  funext i
  unfold winSuffix slideEdge slideVertex
  dsimp only
  split_ifs
  · apply congrArg u; apply Fin.ext; change t+(i.val+1)=t+1+i.val; omega
  · omega
  · omega
  · apply congrArg v; apply Fin.ext; change t+(i.val+1)-(m+1-1)=t+1+i.val-(m+1-1); omega

omit [DecidableEq α] in
theorem all_edges_reachable (m : ℕ) (u v : Fin ((m+1)-1) → α) :
    Reachable winPrefix winSuffix (Finset.univ : Finset (Fin (m+1) → α)) u v := by
  have hpath (t : ℕ) (ht : t ≤ m) :
      Reachable winPrefix winSuffix (Finset.univ : Finset (Fin (m+1) → α))
        u (slideVertex m u v t ht) := by
    induction t with
    | zero => rw [slide_start]; exact .refl _
    | succ t ih =>
      exact .step (slideEdge m u v t (by omega)) (ih (by omega))
        (Finset.mem_univ _) (slide_tail m u v t (by omega))
        (slide_head m u v t (by omega))
  simpa only [slide_end] using hpath m (le_refl _)

/-- Every positive word order on an alphabet of at least two symbols
has a circular spelling of every word exactly once. -/
theorem exists_debruijn (k : ℕ) (hk : 0 < k) (hq : 2 ≤ Fintype.card α) :
    ∃ (G : ℕ) (hG : 0 < G) (S : Fin G → α),
      G = Fintype.card α ^ k ∧ ∀ w : Fin k → α, specCount hG S w = 1 := by
  classical
  have hα : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let a : α := Classical.choice hα
  cases k with
  | zero => omega
  | succ m =>
    by_cases hm : m=0
    · subst m
      let G := Fintype.card α
      have hG : 0 < G := by dsimp [G]; omega
      let S : Fin G → α := (Fintype.equivFin α).symm
      refine ⟨G,hG,S,by simp [G],?_⟩
      intro w
      unfold specCount
      apply Finset.card_eq_one.mpr
      refine ⟨Fintype.equivFin α (w 0),?_⟩
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro he
        have hh := congrFun he (0 : Fin 1)
        change S ⟨(t.val+0)%G,Nat.mod_lt _ hG⟩ = w 0 at hh
        have hidx : (⟨(t.val+0)%G,Nat.mod_lt _ hG⟩ : Fin G)=t :=
          Fin.ext (by simp [Nat.mod_eq_of_lt t.isLt])
        rw [hidx] at hh
        exact (Fintype.equivFin α).symm.injective (by simpa [S] using hh)
      · intro he
        subst t
        funext i
        have hi : i=0 := Fin.ext (by omega)
        subst i
        unfold window cyc S
        change (Fintype.equivFin α).symm ⟨((Fintype.equivFin α (w 0)).val+0)%G,_⟩ = w 0
        have he : (⟨((Fintype.equivFin α (w 0)).val+0)%G,Nat.mod_lt _ hG⟩ : Fin G) = Fintype.equivFin α (w 0) := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt (Fintype.equivFin α (w 0)).isLt
        rw [he,Equiv.symm_apply_apply]
    · let G := Fintype.card α ^ (m+1)
      have hG : 0 < G := pow_pos (by omega) _
      have hconn : WeakConn (winPrefix (α:=α) (L:=m+1)) winSuffix
          (Finset.univ : Finset (Fin (m+1) → α)) := by
        intro u v _ _
        exact reachable_to_upath winPrefix winSuffix Finset.Subset.rfl
          (all_edges_reachable m u v)
      obtain ⟨H,hH,S,hspec,hlen⟩ := ScalarPrimitive.spell_exists_circulation
        hG (fun _ => a) (by omega : 1 < m+1) (fun _ => 1)
        (all_edges_balanced m) Finset.univ (by simp)
        ⟨fun _ => a,Finset.mem_univ _⟩ hconn
        (by simp [G])
      exact ⟨H,hH,S,hlen,fun w => congrFun hspec w⟩

#print axioms exists_debruijn

end AssemblyP1.DeBruijnExistence
