import AssemblyP1.SingletonBESTDegree

/-! Factorial-free singleton validation at fixed read length. Work directly
on the de Bruijn type graph, avoiding a compressed-graph BEST adapter. -/
namespace AssemblyP1.SingletonBESTValidation

open Finset SpectrumBEST SpectrumBESTWeights BESTCount BESTLastExit
open LabelledEulerTour OrientedRigidity SpectrumFibreBurnside GenomeSpectrumFibre
open SourceFaithfulIs ResearchQuestions PopulationReduction
open scoped Classical BigOperators

section Local

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Outgoing type counts have the only shapes compatible with singleton
spelling: empty, a single positive type, or two types with one light. -/
def LocalShape (s : Finset E) (c : E → ℕ) : Prop :=
  s.card ≤ 2 ∧ (s.card=2 → ∃ e ∈ s, c e=1)

omit [Fintype E] in theorem local_factor (s : Finset E) (c : E → ℕ)
    (hp : ∀ e ∈ s, 0<c e) (hshape : LocalShape s c) :
    (∏ e ∈ s, (c e).factorial) =
      (if s.card=1 then ∑ e ∈ s, c e else 1) *
        ((∑ e ∈ s, c e)-1).factorial := by
  have hc := hshape.1
  rcases (show s.card=0 ∨ s.card=1 ∨ s.card=2 by omega) with h|h|h
  · have he := Finset.card_eq_zero.mp h
    simp [he]
  · obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
    have hpos := hp e (by simp [he])
    rw [he]
    simp only [Finset.prod_singleton,Finset.card_singleton,Finset.sum_singleton,ite_true]
    have hsucc : c e=(c e-1)+1 := by omega
    conv_lhs => rw [hsucc,Nat.factorial_succ]
    rw [← hsucc]
  · obtain ⟨e,f,hef,he⟩ := Finset.card_eq_two.mp h
    obtain ⟨w,hw,hwc⟩ := hshape.2 h
    rw [he] at hw
    have hcase := Finset.mem_insert.mp hw
    rcases hcase with hw|hw
    · subst w
      rw [he]
      simp [hef,hwc]
    · have hwe : w=f := Finset.mem_singleton.mp hw
      subst w
      rw [he]
      simp [hef,hwc]

end Local

variable {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}

def positiveOut (c : (Fin L → α) → ℕ) (v : Fin (L-1) → α) : Finset (Fin L → α) :=
  Finset.univ.filter (fun w => winPrefix w=v ∧ 0<c w)

noncomputable def forcedFactor (c : (Fin L → α) → ℕ) : ℕ :=
  ∏ v : Fin (L-1) → α, if (positiveOut c v).card=1 then capacityDegree c v else 1

theorem local_factor_prefix (c : (Fin L → α) → ℕ) (v : Fin (L-1) → α)
    (hshape : LocalShape (positiveOut c v) c) :
    (∏ w ∈ Finset.univ.filter (fun w => winPrefix w=v), (c w).factorial) =
      (if (positiveOut c v).card=1 then capacityDegree c v else 1) *
        (capacityDegree c v-1).factorial := by
  have hsub : positiveOut c v ⊆ Finset.univ.filter (fun w => winPrefix w=v) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2.1⟩
  have hz (w : Fin L → α) (hw : w ∈ Finset.univ.filter (fun w => winPrefix w=v))
      (hn : w ∉ positiveOut c v) : c w=0 := by
    by_contra! hh
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2,
      Nat.pos_of_ne_zero hh⟩)
  have hsum : (∑ w ∈ positiveOut c v, c w)=capacityDegree c v := by
    unfold capacityDegree
    exact Finset.sum_subset hsub hz
  have hprod : (∏ w ∈ positiveOut c v, (c w).factorial) =
      ∏ w ∈ Finset.univ.filter (fun w => winPrefix w=v), (c w).factorial :=
    Finset.prod_subset hsub (fun w hw hn => by simp [hz w hw hn])
  have h := local_factor (positiveOut c v) c (fun w hw => (Finset.mem_filter.mp hw).2.2) hshape
  rwa [hprod,hsum] at h

/-- Cancel all factorials in the BEST denominator, using a product of
only the single-outgoing-type capacities. -/
theorem denominator_factorization (c : (Fin L → α) → ℕ)
    (hshape : ∀ v, LocalShape (positiveOut c v) c) :
    (∏ w, (c w).factorial) =
      forcedFactor c * (∏ v : Fin (L-1) → α, (capacityDegree c v-1).factorial) := by
  rw [← Finset.prod_fiberwise Finset.univ winPrefix (fun w => (c w).factorial)]
  simp_rw [local_factor_prefix c _ (hshape _)]
  rw [Finset.prod_mul_distrib]
  rfl

/-- Given the necessary local shapes and gcd one, singleton fibre testing
is equivalent to one polynomial-size integer tree-count comparison.
At fixed L, no factorial of a length-dependent multiplicity is computed. -/
theorem singleton_iff_treeCount {G : ℕ} [NeZero G] (c : (Fin L → α) → ℕ)
    (hL : 0<L) (hsum : ∑ w, c w=G) (hbal : balancedCapacity c)
    (hg : spectrumGcd c=1)
    (r : Fin (L-1) → α) (hr : 0<capacityDegree c r)
    (hshape : ∀ v, LocalShape (positiveOut c v) c) :
    Fintype.card (FibreOrbit G L c)=1 ↔ treeCount c r=forcedFactor c := by
  have h := gcd_one_weightedCount (G:=G) c hg
  rw [weightedCount_best c hL hsum hbal r hr] at h
  have hd := denominator_factorization c hshape
  have hdQ : (∏ w, ((c w).factorial:ℚ)) =
      (forcedFactor c:ℚ) * (∏ v : Fin (L-1) → α, ((capacityDegree c v-1).factorial:ℚ)) := by
    exact_mod_cast hd
  have hp : (0:ℚ)<∏ v : Fin (L-1) → α, ((capacityDegree c v-1).factorial:ℚ) :=
    Finset.prod_pos (fun v _ => by exact_mod_cast Nat.factorial_pos _)
  have hden : (0:ℚ)<∏ w, ((c w).factorial:ℚ) :=
    Finset.prod_pos (fun w _ => by exact_mod_cast Nat.factorial_pos _)
  have hm := (div_eq_iff hden.ne').mp h
  rw [hdQ] at hm
  have he : (treeCount c r:ℚ) = (Fintype.card (FibreOrbit G L c):ℚ)*forcedFactor c := by
    apply (mul_right_cancel₀ hp.ne')
    calc
      _ = _ := hm
      _ = _ := by ring
  have hnat : treeCount c r = Fintype.card (FibreOrbit G L c)*forcedFactor c := by exact_mod_cast he
  have hfp : 0<forcedFactor c := by
    by_contra! hz
    have hz' : forcedFactor c=0 := by omega
    rw [hz',Nat.cast_zero,zero_mul] at hdQ
    linarith
  constructor
  · intro hf
    rw [hf,one_mul] at hnat
    exact hnat
  · intro ht
    rw [ht] at hnat
    exact Nat.eq_of_mul_eq_mul_right hfp (by simpa using hnat.symm :
      Fintype.card (FibreOrbit G L c)*forcedFactor c=1*forcedFactor c)

#print axioms local_factor
#print axioms denominator_factorization
#print axioms singleton_iff_treeCount


/-- The local shape is necessary at every vertex of a primitive singleton
genome. Together with gcd one and the tree-count test this is an exact
validator, not just a sufficient condition. -/
theorem localShape_of_primitive_singleton (S : DNAGenome) (L : ℕ)
    (hL : 2≤L) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (v : Fin (L-1) → DNA) :
    LocalShape (positiveOut (ExactReadLikelihood.readCount S L) v)
      (ExactReadLikelihood.readCount S L) := by
  let c := ExactReadLikelihood.readCount S L
  let s := positiveOut c v
  have hmem (e : DNARead L) (he : e∈s) :
      winPrefix e=v ∧ 0<c e := (Finset.mem_filter.mp he).2
  have hcard : s.card≤2 := by
    by_contra! h
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<s.card by omega)
    obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne (show 1<s.card by omega) a
    have hrem : 0<(s.erase a |>.erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba,hb⟩),
        Finset.card_erase_of_mem ha]
      omega
    obtain ⟨d,hd⟩ := Finset.card_pos.mp hrem
    have hd' := Finset.mem_erase.mp hd
    have hd'' := Finset.mem_erase.mp hd'.2
    exact SingletonBESTDegree.not_three_out S L hL hp hf a b d
      ((hmem b hb).1.trans (hmem a ha).1.symm)
      ((hmem d hd''.2).1.trans (hmem a ha).1.symm)
      hba.symm hd''.1.symm hd'.1.symm
      (hmem a ha).2 (hmem b hb).2 (hmem d hd''.2).2
  change s.card ≤ 2 ∧ (s.card=2 → ∃ e ∈ s, c e=1)
  refine ⟨hcard,?_⟩
  intro h
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h
  have ha : a∈s := by rw [he]; simp
  have hb : b∈s := by rw [he]; simp
  by_contra! hn
  apply hab
  have hca : 2 ≤ c a := by
    have hne : c a ≠ 1 := hn a ha
    have hpos := (hmem a ha).2
    omega
  have hcb : 2 ≤ c b := by
    have hne : c b ≠ 1 := hn b hb
    have hpos := (hmem b hb).2
    omega
  exact SingletonBESTDegree.heavy_out_unique S L hL hp hf a b
    ((hmem a ha).1.trans (hmem b hb).1.symm) hca hcb

/-- Complete exact validator on actual genome spectra. It is phrased using
the finite spectrum, with no assumption of branching or nonbranching. -/
theorem primitive_singleton_iff_validator (S : DNAGenome) (L : ℕ)
    (hL : 2≤L) (r : Fin (L-1) → DNA)
    (hr : 0<capacityDegree (ExactReadLikelihood.readCount S L) r) :
    (S.IsPrimitive ∧ spectrumFibreCard S L=1) ↔
      (spectrumGcd (ExactReadLikelihood.readCount S L)=1 ∧
      (∀ v, LocalShape (positiveOut (ExactReadLikelihood.readCount S L) v)
        (ExactReadLikelihood.readCount S L)) ∧
      treeCount (ExactReadLikelihood.readCount S L) r =
        forcedFactor (ExactReadLikelihood.readCount S L)) := by
  let c := ExactReadLikelihood.readCount S L
  let _ : NeZero S.len := ⟨S.len_pos.ne'⟩
  have hsum : ∑ w,c w=S.len := by
    dsimp [c]
    rw [GenomeSpectrumFibre.readCount_eq_spec]
    exact spec_sum_total S.len_pos S.sym
  constructor
  · rintro ⟨hp,hf⟩
    have hg := (StructuralLengthIdentifiability.gcd_one_iff_primitive_of_singleton S L hL hf).mpr hp
    have hl := localShape_of_primitive_singleton S L hL hp hf
    exact ⟨hg,hl,(singleton_iff_treeCount c (by omega) hsum
      (truth_capacity_balanced S L) hg r hr hl).mp hf⟩
  · rintro ⟨hg,hl,ht⟩
    have hf : spectrumFibreCard S L=1 :=
      (singleton_iff_treeCount c (by omega) hsum
        (truth_capacity_balanced S L) hg r hr hl).mpr ht
    exact ⟨(StructuralLengthIdentifiability.gcd_one_iff_primitive_of_singleton S L hL hf).mp hg,hf⟩

#print axioms primitive_singleton_iff_validator

end AssemblyP1.SingletonBESTValidation
