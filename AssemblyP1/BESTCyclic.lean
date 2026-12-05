import AssemblyP1.BESTCount
import AssemblyP1.ScalarPrimitiveSpellings

/-! Rooted lists and cyclically indexed labelled tours; a double-counting
bijection removes the root factor without a Matrix--Tree theorem. -/
namespace AssemblyP1.BESTCyclic
open BESTLastExit BESTOrderCount BESTCount PopulationReduction
open scoped Classical BigOperators
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (tail head : E → V)

noncomputable def allEdges (E : Type) [Fintype E] : List E :=
  (Finset.univ : Finset E).toList

omit [DecidableEq E] in
theorem allEdges_nodup : (allEdges E).Nodup := Finset.nodup_toList _
omit [DecidableEq E] in
theorem allEdges_length : (allEdges E).length = Fintype.card E := by simp [allEdges]
omit [DecidableEq E] in
theorem mem_allEdges (e : E) : e ∈ allEdges E := by simp [allEdges]

abbrev Cycle (G : ℕ) [NeZero G] :=
  {b : ZMod G ≃ E // ∀ i, head (b i) = tail (b (i+1))}

noncomputable instance (G : ℕ) [NeZero G] : Fintype (Cycle tail head G) := by
  unfold Cycle
  infer_instance

abbrev RootedCycle (G : ℕ) [NeZero G] (r : V) :=
  {b : Cycle tail head G // tail (b.val 0)=r}

noncomputable instance (G : ℕ) [NeZero G] (r : V) : Fintype (RootedCycle tail head G r) := by
  unfold RootedCycle
  infer_instance

omit [DecidableEq E] [DecidableEq V] [Fintype E] [Fintype V] in
theorem trail_first {T : List E} {s t : V} (h : TrailEnds tail head T s t) (hp : 0<T.length) :
    tail (T.get ⟨0,hp⟩)=s := by
  cases h with
  | nil => simp at hp
  | cons e T s t hte hT => exact hte

omit [DecidableEq E] [DecidableEq V] [Fintype E] [Fintype V] in
theorem trail_last {T : List E} {s t : V} (h : TrailEnds tail head T s t) (hp : 0<T.length) :
    head (T.get ⟨T.length-1,by omega⟩)=t := by
  obtain ⟨P,e,hT⟩ := list_split_last (List.length_pos_iff_ne_nil.mp hp)
  subst T
  rw [List.get_eq_getElem,List.getElem_append_right (by simp)]
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,Nat.sub_self]
  exact trail_last_head tail head h

omit [DecidableEq E] [DecidableEq V] [Fintype E] [Fintype V] in
theorem cyclic_get {G : ℕ} [NeZero G] {T : List E} (hG : T.length=G)
    {r : V} (hT : TrailEnds tail head T r r) (z : ZMod G) :
    head (T.get ⟨z.val,by rw [hG]; exact z.val_lt⟩) =
      tail (T.get ⟨(z+1).val,by rw [hG]; exact (z+1).val_lt⟩) := by
  have hp : 0<T.length := by rw [hG]; exact Nat.pos_of_ne_zero (NeZero.ne G)
  have hz : z.val<T.length := by rw [hG]; exact z.val_lt
  have hnext : (z+1).val=(z.val+1)%G := by
    calc
      (z+1).val = (((z.val+1:ℕ):ZMod G)).val := by rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
      _ = _ := ZMod.val_natCast _ _
  by_cases h : z.val+1<G
  · have he : (z+1).val=z.val+1 := hnext.trans (Nat.mod_eq_of_lt h)
    have hlt : z.val+1<T.length := by omega
    exact (trail_get_adj tail head hT z.val hlt).trans
      (congrArg (fun i : Fin T.length => tail (T.get i)) (Fin.ext he.symm))
  · have he : z.val+1=G := by omega
    have hz0 : (z+1).val=0 := by rw [hnext,he,Nat.mod_self]
    have hzlast : z.val=T.length-1 := by omega
    calc
      _ = head (T.get ⟨T.length-1,by omega⟩) :=
        congrArg (fun i : Fin T.length => head (T.get i)) (Fin.ext hzlast)
      _ = r := trail_last tail head hT hp
      _ = tail (T.get ⟨0,hp⟩) := (trail_first tail head hT hp).symm
      _ = _ := congrArg (fun i : Fin T.length => tail (T.get i)) (Fin.ext hz0.symm)

noncomputable def rootedListOfCycle {G : ℕ} [NeZero G] {r : V}
    (b : RootedCycle tail head G r) : RootedTour tail head (allEdges E) r := by
  let f : Fin G → E := fun i => b.val.val (i.val:ZMod G)
  have hfin : Function.Bijective f := by
    constructor
    · intro i j h
      have he := congrArg ZMod.val (b.val.val.injective h)
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at he
      exact Fin.ext he
    · intro e
      obtain ⟨z,rfl⟩ := b.val.val.surjective e
      exact ⟨⟨z.val,z.val_lt⟩,by simp [f]⟩
  refine ⟨⟨List.ofFn f,?_⟩,?_⟩
  · apply List.perm_of_nodup_nodup_toFinset_eq
    · exact List.nodup_ofFn.mpr hfin.1
    · exact allEdges_nodup
    · ext e
      simp [List.mem_ofFn,hfin.2 e,mem_allEdges]
  · have hG : 0<G := Nat.pos_of_ne_zero (NeZero.ne G)
    apply ScalarPrimitive.ofFn_trail tail head G f r r hG
    · intro hlast
      have he : ((G-1:ℕ):ZMod G)+1=0 := by
        calc
          _ = ((G-1+1:ℕ):ZMod G) := by rw [Nat.cast_add,Nat.cast_one]
          _ = 0 := by rw [show G-1+1=G by omega,ZMod.natCast_self]
      change head (b.val.val ((G-1:ℕ):ZMod G))=r
      rw [b.val.property,he,b.property]
    · intro i hi
      change head (b.val.val (i.val:ZMod G))=tail (b.val.val ((i.val+1:ℕ):ZMod G))
      rw [Nat.cast_add,Nat.cast_one,b.val.property]
    · intro h
      simpa [f] using b.property

noncomputable def cycleOfRootedList {G : ℕ} [NeZero G] {r : V}
    (hc : Fintype.card E=G) (T : RootedTour tail head (allEdges E) r) :
    RootedCycle tail head G r := by
  have hlen : T.val.val.length=G := T.val.property.length_eq.trans (allEdges_length.trans hc)
  let f : ZMod G → E := fun z => T.val.val.get ⟨z.val,by rw [hlen]; exact z.val_lt⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      have hnd := T.val.property.nodup_iff.mpr allEdges_nodup
      have he := hnd.get_inj_iff.mp h
      exact ZMod.val_injective G (congrArg (fun i : Fin T.val.val.length => i.val) he)
    · intro e
      have hm := T.val.property.mem_iff.mpr (mem_allEdges e)
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
      refine ⟨(i.val:ZMod G),?_⟩
      have he : ((i.val:ZMod G).val)=i.val := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
      exact (congrArg T.val.val.get (Fin.ext he)).trans hi
  refine ⟨⟨Equiv.ofBijective f hbij,fun z => cyclic_get tail head hlen T.property z⟩,?_⟩
  change tail (T.val.val.get ⟨(0:ZMod G).val,_⟩)=r
  simpa only [ZMod.val_zero] using trail_first tail head T.property (by rw [hlen]; exact Nat.pos_of_ne_zero (NeZero.ne G))

noncomputable def rootedCycleEquivList {G : ℕ} [NeZero G] (hc : Fintype.card E=G) (r : V) :
    RootedCycle tail head G r ≃ RootedTour tail head (allEdges E) r := by
  refine ⟨rootedListOfCycle tail head,cycleOfRootedList tail head hc,?_,?_⟩
  · intro b
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro z
    change (List.ofFn (fun i : Fin G => b.val.val (i.val:ZMod G))).get _ = b.val.val z
    exact (List.get_ofFn (fun i : Fin G => b.val.val (i.val:ZMod G)) _).trans
      (congrArg b.val.val (ZMod.natCast_zmod_val z))
  · intro T
    apply Subtype.ext
    apply Subtype.ext
    apply List.ext_get
    · simp only [rootedListOfCycle,List.length_ofFn]
      exact (T.val.property.length_eq.trans (allEdges_length.trans hc)).symm
    · intro n hn hn'
      change (List.ofFn (fun i : Fin G => (cycleOfRootedList tail head hc T).val.val (i.val:ZMod G))).get _ = _
      refine (List.get_ofFn (fun i : Fin G => (cycleOfRootedList tail head hc T).val.val (i.val:ZMod G)) _).trans ?_
      change T.val.val.get ⟨(n:ZMod G).val,_⟩=_
      congr 1
      exact Fin.ext ((ZMod.val_natCast G n).trans (Nat.mod_eq_of_lt (by have he := T.val.property.length_eq.trans (allEdges_length.trans hc); omega)))

def rotate {G : ℕ} [NeZero G] (b : Cycle tail head G) (z : ZMod G) :
    Cycle tail head G :=
  ⟨(Equiv.addRight z).trans b.val,fun i => by
    change head (b.val (i+z))=tail (b.val ((i+1)+z))
    rw [b.property,show i+z+1=i+1+z by abel]⟩

/-- Mark one outgoing edge from r and rotate it to position zero.
The inverse restores its original position. This is valid because copies
are individually labelled, even when the underlying genome is periodic. -/
noncomputable def rootMarkEquiv {G : ℕ} [NeZero G] (r : V) :
    RootedCycle tail head G r × ZMod G ≃ Cycle tail head G × {e : E // tail e=r} := by
  refine ⟨fun x => ⟨rotate tail head x.1.val (-x.2),⟨x.1.val.val 0,x.1.property⟩⟩,
    fun y => ⟨⟨rotate tail head y.1 (y.1.val.symm y.2.val),by
      change tail (y.1.val (0+y.1.val.symm y.2.val))=r
      rw [zero_add,Equiv.apply_symm_apply]
      exact y.2.property⟩,y.1.val.symm y.2.val⟩,?_,?_⟩
  · rintro ⟨b,z⟩
    have hz : (rotate tail head b.val (-z)).val.symm (b.val.val 0)=z := by
      apply (rotate tail head b.val (-z)).val.injective
      simp only [Equiv.apply_symm_apply]
      change b.val.val 0=b.val.val (z+-z)
      simp
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro i
      change b.val.val ((i+ (rotate tail head b.val (-z)).val.symm (b.val.val 0))+-z)=b.val.val i
      rw [hz]
      congr 1
      abel
    · exact hz
  · rintro ⟨b,e⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      change b.val ((i + -(b.val.symm e.val)) + b.val.symm e.val)=b.val i
      congr 1
      abel
    · apply Subtype.ext
      change b.val (0+b.val.symm e.val)=e.val
      rw [zero_add,Equiv.apply_symm_apply]

omit [Fintype V] in
theorem root_count_mul_length {G : ℕ} [NeZero G] (r : V) :
    Fintype.card (RootedCycle tail head G r)*G =
      Fintype.card (Cycle tail head G)*Fintype.card {e : E // tail e=r} := by
  have h := Fintype.card_congr (rootMarkEquiv tail head (G:=G) r)
  simpa only [Fintype.card_prod,ZMod.card] using h

omit [Fintype V] in
/-- Local degree in the full labelled edge list. -/
theorem degree_eq_card (r : V) :
    degree tail (allEdges E) r = Fintype.card {e : E // tail e=r} := by
  classical
  unfold degree outgoing
  rw [← List.toFinset_card_of_nodup ((allEdges_nodup (E:=E)).filter _),Fintype.card_subtype]
  congr 1
  ext e
  simp [allEdges]

omit [DecidableEq E] [Fintype E] in
/-- Extract the root factor from the local factorial product. -/
theorem factorial_root_factor (A : List E) (r : V) (hr : 0<degree tail A r) :
    (∏ v, if v=r then (degree tail A v).factorial else (degree tail A v-1).factorial) =
      degree tail A r * ∏ v, (degree tail A v-1).factorial := by
  classical
  rw [← Finset.prod_erase_mul (Finset.univ : Finset V) _ (Finset.mem_univ r),
    ← Finset.prod_erase_mul (Finset.univ : Finset V) (fun v => (degree tail A v-1).factorial) (Finset.mem_univ r)]
  have he : ∏ v ∈ (Finset.univ : Finset V).erase r,
      (if v=r then (degree tail A v).factorial else (degree tail A v-1).factorial) =
      ∏ v ∈ (Finset.univ : Finset V).erase r, (degree tail A v-1).factorial := by
    apply Finset.prod_congr rfl
    intro v hv
    exact ite_eq_right (Finset.mem_erase.mp hv).1
  rw [he,ite_eq_left rfl]
  have hf : (degree tail A r).factorial = degree tail A r*(degree tail A r-1).factorial := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [hk,Nat.factorial_succ]
    rfl
  rw [hf]
  ac_rfl

/-- Root-independent labelled cyclic count after division by length.
This is the weighted BEST count before removing labels. -/
theorem normalized_cycle_count {G : ℕ} [NeZero G] (hc : Fintype.card E=G)
    (hbal : balanced tail head (allEdges E)) (r : V) (hr : 0<degree tail (allEdges E) r) :
    (Fintype.card (Cycle tail head G):ℚ)/G =
      (Fintype.card (ExitTree tail head (allEdges E) r):ℚ) *
        ∏ v, ((degree tail (allEdges E) v-1).factorial:ℚ) := by
  have h := root_count_mul_length tail head (G:=G) r
  rw [Fintype.card_congr (rootedCycleEquivList tail head hc r),
    rooted_tour_count tail head _ r allEdges_nodup hbal,
    factorial_root_factor tail _ r hr,← degree_eq_card tail r] at h
  have hnat : Fintype.card (Cycle tail head G) =
      Fintype.card (ExitTree tail head (allEdges E) r) *
        (∏ v, (degree tail (allEdges E) v-1).factorial) * G := by
    apply Nat.eq_of_mul_eq_mul_right hr
    calc
      Fintype.card (Cycle tail head G)*degree tail (allEdges E) r = _ := h.symm
      _ = _ := by ac_rfl
  rw [hnat]
  push_cast
  have hG : (G:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne G
  field_simp

/-- The weighted tree count does not depend on the support root. -/
theorem root_independent_tree_count {G : ℕ} [NeZero G] (hc : Fintype.card E=G)
    (hbal : balanced tail head (allEdges E)) (r s : V)
    (hr : 0<degree tail (allEdges E) r) (hs : 0<degree tail (allEdges E) s) :
    Fintype.card (ExitTree tail head (allEdges E) r) =
      Fintype.card (ExitTree tail head (allEdges E) s) := by
  have he := (normalized_cycle_count tail head hc hbal r hr).symm.trans
    (normalized_cycle_count tail head hc hbal s hs)
  have hp : 0 < ∏ v, ((degree tail (allEdges E) v-1).factorial:ℚ) :=
    Finset.prod_pos (fun v _ => by exact_mod_cast Nat.factorial_pos _)
  exact_mod_cast (mul_right_cancel₀ hp.ne' he)

#print axioms normalized_cycle_count
#print axioms root_independent_tree_count
#print axioms root_count_mul_length
#print axioms rootedCycleEquivList
end AssemblyP1.BESTCyclic
