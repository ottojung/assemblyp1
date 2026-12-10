import AssemblyP1.BESTLocalFactors
import AssemblyP1.SpectrumBESTWeights
import AssemblyP1.StructuralLengthIdentifiability

/-! Local degree constraints for a spectrum of normalized BEST weight one.
This replaces the excursion-reordering argument with the existing
kernel-checked BEST identity and a strict local factorial inequality. -/
namespace AssemblyP1.SingletonBESTDegree

open Finset SpectrumBEST SpectrumBESTWeights BESTCount BESTLastExit BESTCyclic
open LabelledEulerTour OrientedRigidity BESTLocalFactors
open scoped Classical BigOperators

variable {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}

private theorem active_iff (c : (Fin L → α) → ℕ) (r v : Vtx (α:=α) (L:=L)) :
    Active (tail c) (allEdges (EdgeCopy c)) r v ↔
      v ≠ r ∧ 0 < capacityDegree c v := by
  unfold Active
  rw [← degree_eq_capacity c v]
  simp [BESTCount.degree, List.length_pos_iff]

/-- No root of BEST weight one can have a strict root-factor inequality. -/
theorem root_factor_not_strict (c : (Fin L → α) → ℕ) (r : Vtx (α:=α) (L:=L))
    (hbest : bestWeight c r = 1) :
    (capacityDegree c r-1).factorial ≤
      ∏ w ∈ Finset.univ.filter (fun w => winPrefix w=r), (c w).factorial := by
  have hden : (0:ℚ) < ∏ w, ((c w).factorial:ℚ) :=
    Finset.prod_pos (fun w _ => by exact_mod_cast Nat.factorial_pos (c w))
  have hnum : treeCount c r * (∏ v, (capacityDegree c v-1).factorial) =
      ∏ w, (c w).factorial := by
    unfold bestWeight at hbest
    have h := (div_eq_iff hden.ne').mp hbest
    rw [one_mul] at h
    exact_mod_cast h
  have htpos : 0 < treeCount c r := by
    by_contra! h
    have hz : treeCount c r = 0 := by omega
    rw [hz,zero_mul] at hnum
    exact (Nat.prod_factorial_pos Finset.univ c).ne' hnum.symm
  unfold treeCount at htpos
  obtain ⟨T⟩ := Fintype.card_pos_iff.mp htpos
  let t : TypeTree c r := projectTree T
  let s : Vtx (α:=α) (L:=L) → ℕ :=
    fun v => if hv : Active (tail c) (allEdges (EdgeCopy c)) r v then
      c (t.val ⟨v,hv⟩).val else 1
  have hsroot : s r = 1 := by simp [s,Active]
  have hszero (v : Vtx (α:=α) (L:=L)) (hz : capacityDegree c v=0) :
      s v = 1 := by
    have hn : ¬ Active (tail c) (allEdges (EdgeCopy c)) r v := by
      rw [active_iff, hz]
      simp
    simp [s,hn]
  have hselect (v : Vtx (α:=α) (L:=L)) (hvr : v≠r)
      (hv : 0<capacityDegree c v) :
      ∃ e, winPrefix e=v ∧ 0<c e ∧ s v=c e := by
    have ha := (active_iff c r v).mpr ⟨hvr,hv⟩
    refine ⟨(t.val ⟨v,ha⟩).val,(t.val ⟨v,ha⟩).property.1,
      (t.val ⟨v,ha⟩).property.2,?_⟩
    simp [s,ha]
  have hsprod : (∏ v, s v) = ∏ v : ActiveTypes c r, c (t.val v).val := by
    unfold s
    rw [Finset.prod_dite]
    simp only [Finset.prod_const_one, mul_one]
    apply Fintype.prod_equiv (Equiv.subtypeEquivRight (fun v => by simp))
    intro v
    rfl
  have htree : (∏ v, s v) ≤ treeCount c r := by
    rw [hsprod,treeCount_weight_sum]
    exact Finset.single_le_sum (fun u _ => Nat.zero_le
      (∏ v : ActiveTypes c r, c (u.val v).val)) (Finset.mem_univ t)
  by_contra! hroot
  have h := graph_factor_strict (winPrefix (α:=α) (L:=L)) c r s hsroot
    hszero hselect hroot
  have h' : (∏ w, (c w).factorial) <
      (∏ v, s v)*(∏ v, (capacityDegree c v-1).factorial) := h
  have hle := Nat.mul_le_mul_right (∏ v, (capacityDegree c v-1).factorial) htree
  rw [hnum] at hle
  exact (not_lt_of_ge hle) h'

/-- Any two heavy outgoing types must be the same type. -/
theorem heavy_out_unique_of_bestWeight_one (c : (Fin L → α) → ℕ)
    (r : Vtx (α:=α) (L:=L)) (hbest : bestWeight c r=1)
    (a b : Fin L → α) (ha : winPrefix a=r) (hb : winPrefix b=r)
    (hca : 2≤c a) (hcb : 2≤c b) : a=b := by
  by_contra hab
  have h := root_factor_two_heavy (Finset.univ.filter (fun w => winPrefix w=r)) c
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hb⟩) hab hca hcb
  exact (not_lt_of_ge (root_factor_not_strict c r hbest)) h

/-- Three distinct positive outgoing types are impossible. -/
theorem not_three_out_of_bestWeight_one (c : (Fin L → α) → ℕ)
    (r : Vtx (α:=α) (L:=L)) (hbest : bestWeight c r=1)
    (a b d : Fin L → α) (ha : winPrefix a=r) (hb : winPrefix b=r)
    (hd : winPrefix d=r) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (hca : 0<c a) (hcb : 0<c b) (hcd : 0<c d) : False := by
  have h := root_factor_three_positive (Finset.univ.filter (fun w => winPrefix w=r)) c
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hb⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ d,hd⟩)
    hab had hbd hca hcb hcd
  exact (not_lt_of_ge (root_factor_not_strict c r hbest)) h

#print axioms heavy_out_unique_of_bestWeight_one
#print axioms not_three_out_of_bestWeight_one


section Genome

open SourceFaithfulIs ResearchQuestions ResearchStatistics ExactReadLikelihood
open GenomeSpectrumFibre SpectrumFibreBurnside PopulationReduction

theorem bestWeight_one_of_primitive_singleton (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (r : Fin (L-1) → DNA) (hr : 0<capacityDegree (readCount S L) r) :
    bestWeight (readCount S L) r=1 := by
  let _ : NeZero S.len := ⟨S.len_pos.ne'⟩
  have hg := (StructuralLengthIdentifiability.gcd_one_iff_primitive_of_singleton S L hL hf).mpr hp
  have hw := gcd_one_weightedCount (G:=S.len) (L:=L) (readCount S L) hg
  have hc : Fintype.card (FibreOrbit S.len L (readCount S L))=1 := hf
  rw [hc,Nat.cast_one] at hw
  have hs : ∑ w, readCount S L w=S.len := by
    rw [readCount_eq_spec]
    exact spec_sum_total S.len_pos S.sym
  rw [weightedCount_best (readCount S L) (by omega) hs
    (truth_capacity_balanced S L) r hr] at hw
  exact hw

private theorem degree_pos_of_count_pos (S : DNAGenome) (L : ℕ)
    (w : DNARead L) (hw : 0<readCount S L w) :
    0<capacityDegree (readCount S L) (winPrefix w) := by
  unfold capacityDegree
  exact hw.trans_le (Finset.single_le_sum
    (fun a _ => Nat.zero_le (readCount S L a))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w,rfl⟩))

/-- In an actual primitive singleton spectrum, two distinct outgoing
read types cannot both occur more than once. -/
theorem heavy_out_unique (S : DNAGenome) (L : ℕ)
    (hL : 2≤L) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (a b : DNARead L) (hpre : winPrefix a=winPrefix b)
    (ha : 2≤readCount S L a) (hb : 2≤readCount S L b) : a=b := by
  apply heavy_out_unique_of_bestWeight_one (readCount S L) (winPrefix a)
    (bestWeight_one_of_primitive_singleton S L hL hp hf _
      (degree_pos_of_count_pos S L a (by omega))) a b rfl hpre.symm ha hb

/-- An actual primitive singleton spectrum has no vertex with three
distinct outgoing positive types. -/
theorem not_three_out (S : DNAGenome) (L : ℕ)
    (hL : 2≤L) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (a b d : DNARead L) (hb : winPrefix b=winPrefix a)
    (hd : winPrefix d=winPrefix a)
    (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (hca : 0<readCount S L a) (hcb : 0<readCount S L b)
    (hcd : 0<readCount S L d) : False :=
  not_three_out_of_bestWeight_one (readCount S L) (winPrefix a)
    (bestWeight_one_of_primitive_singleton S L hL hp hf _
      (degree_pos_of_count_pos S L a hca)) a b d rfl hb hd
    hab had hbd hca hcb hcd

/-- The structural cornerstone of unknown-length recovery:
every primitive singleton-spectrum DNA genome has a read type of
multiplicity exactly one, including branching support. -/
theorem exists_count_one (S : DNAGenome) (L : ℕ)
    (hL : 2≤L) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1) :
    ∃ w : DNARead L, readCount S L w=1 := by
  by_contra! hnone
  have hnb : Nonbranching S L := by
    intro v a ha b hb hpa hpb
    have hca : 0<readCount S L a := by
      rw [readCount_eq_spec]
      exact (mem_support_iff S.len_pos S.sym a).mp ha
    have hcb : 0<readCount S L b := by
      rw [readCount_eq_spec]
      exact (mem_support_iff S.len_pos S.sym b).mp hb
    exact heavy_out_unique S L hL hp hf a b (hpa.trans hpb.symm)
      (by have := hnone a; omega) (by have := hnone b; omega)
  obtain ⟨w,hw⟩ := ScalarPrimitive.support_ne_nil_of_truth (L:=L)
    (hG:=S.len_pos) S.sym
  apply hnone w
  rw [readCount_eq_spec]
  exact ScalarPrimitive.one_on_support_of_nonbranching_primitive
    (hL:=show 1<L by omega) hp hnb w hw

#print axioms heavy_out_unique
#print axioms not_three_out
#print axioms exists_count_one

end Genome

end AssemblyP1.SingletonBESTDegree
