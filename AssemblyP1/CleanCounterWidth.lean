import AssemblyP1.CleanEndToEndVisits

/-! Integer bounds on the actual source graph before validation, including
invalid rounded vectors. The correctness event is not used. -/
set_option autoImplicit false
namespace AssemblyP1.CleanCounterWidth
open SourceFaithfulIs ResearchQuestions CleanConcreteComposition CleanMainComposition
open CleanLargeScore CleanLargeCountVector CleanObservedGraph CleanVertexIndex
open CleanFixedTrie CleanRealizableGuard CleanGraphPayload CleanIntegerArithmetic
open CleanHistogramScore CleanActualScanBounds CleanSharedLogScan CleanTableCost
open CleanLogPrecision CleanCappedScore CleanSparseCoverageScore
variable {L : ℕ}

theorem multiplicity_le {X : Type} [DecidableEq X] {m : ℕ}
    (r : Fin m → X) (w : X) : multiplicity r w ≤ m := by
  unfold CleanHistogramScore.multiplicity
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem observed_le (L n : ℕ) (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L) (hL : 2≤L) (hn : 0<n/3)
    (e : Arc L (vertexDictionary (source x y z)).next)
    (he : e∈arcList (source x y z)) :
    (guarded graphPrep L _ (arcList (source x y z))).observed e≤n/3 := by
  let info := guarded graphPrep L _ (arcList (source x y z))
  have hv := guarded_valid graphPrep graphPrep_valid L n x y z hL hn
  change info.observed e≤n/3
  by_cases hc : CleanStrongSupport.strongArcs (arcList (source x y z))=true
  · have ha : info.accepted=true := by
      change (guarded graphPrep L _ (arcList (source x y z))).accepted=true
      unfold guarded
      rw [ite_eq_left hc]
      exact (graphPrep_valid L n x y z hL hn
        ((sample_realizable x y z (by omega) hn).mp hc)).1
    have heq := hv.2.2.2 ha e he
    change info.observed e = _ at heq
    rw [heq]
    exact multiplicity_le _ _
  · unfold info guarded
    rw [ite_eq_right hc]
    simp

theorem roundDiv_le (h k m : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    roundDiv (h*k) m ≤ h := by
  unfold roundDiv
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*m)).2
  have hprod := Nat.mul_le_mul_left h hk
  nlinarith

theorem weighted_count_le (L n h : ℕ)
    (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : 0<n/3)
    (p : Arc L (vertexDictionary (source x y z)).next × ℕ)
    (hp : p∈vector (n/3) h (arcList (source x y z))
      (guarded graphPrep L _ (arcList (source x y z))).observed) :
    p.2≤h := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact roundDiv_le h _ _ hn (observed_le L n x y z hL hn e he)

theorem sum_map_le {A : Type} (xs : List A) (f : A → ℕ) (k : ℕ)
    (h : ∀ x∈xs,f x≤k) : (xs.map f).sum≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
    omega

/-- The candidate is charged before its sum/positivity/balance validation.
Even at this point every count is at most h, and the total at most n*h. -/
theorem unvalidated_total_le (L n h : ℕ)
    (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : 0<n/3) :
    total (vector (n/3) h (arcList (source x y z))
      (guarded graphPrep L _ (arcList (source x y z))).observed)≤n*h := by
  let es := arcList (source x y z)
  let xs := vector (n/3) h es (guarded graphPrep L _ es).observed
  have he : es.length≤n := (arc_length_le x y z).trans (by omega)
  have hx : xs.length=es.length := vector_length _ _ _ _
  change (xs.map Prod.snd).sum≤n*h
  apply le_trans (sum_map_le xs Prod.snd h
    (fun p hp => weighted_count_le L n h x y z hL hn p hp))
  rw [hx]
  exact Nat.mul_le_mul_right h he

theorem sharedCap_le (L n t : ℕ) {K : ℕ}
    (es : List (Arc L K)) (info : LargeInfo L K) (hn : L≤n) :
    sharedCap L n t (capForLarge n t es info.isRep info.accepted)≤n+L := by
  have hr := CleanLinearRuntime.nearRmax_le_half L n t
  unfold sharedCap
  apply max_le
  · omega
  · cases hc : capForLarge n t es info.isRep info.accepted with
    | none => simp
    | some h =>
      have hh := (cap_some n t es info.isRep info.accepted h hc).1
      simp; omega

/-- The actual log table's zero slot is also zero, and is read for
unused near-index cells. -/
theorem log_zero (D z q M : ℕ) (hz : z=0) :
    CleanLogLoop.seriesPair D z q M=(0,0) := by
  subst z
  induction M with
  | zero => rfl
  | succ M ih => simp [CleanLogLoop.seriesPair,ih]

theorem logTable_zero (H : ℕ) : logTable H 0=0 := by
  unfold logTable CleanIntegerLog.logInt CleanLogLoop.ratioFixed
  simp [log_zero]

theorem lookup_fit (n L cap j : ℕ) (hn : 1≤n) (hL : 2≤L)
    (hc : cap≤n+L) :
    tableLookup n L cap j<2^(7*wordBits n L) := by
  by_cases hj : j ≤ max 2 cap
  · have he := CleanLogArray.lookup_build n L cap j hj
    unfold tableLookup
    rw [he]
    by_cases hz : j=0
    · subst j; rw [logTable_zero]; positivity
    · exact capped_entry_fit n L cap j hn hL hc (by omega) hj
  · unfold tableLookup
    have hbad : ¬j<(CleanLogArray.build n L cap).size := by
      rw [CleanLogArray.size_build]; omega
    change (CleanLogArray.build n L cap)[j]! < _
    rw [getElem!_neg (CleanLogArray.build n L cap) j hbad]
    positivity

#print axioms observed_le
#print axioms unvalidated_total_le
#print axioms sharedCap_le
#print axioms lookup_fit
end AssemblyP1.CleanCounterWidth
