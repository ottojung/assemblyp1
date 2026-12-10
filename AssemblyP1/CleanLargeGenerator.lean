import AssemblyP1.CleanEstimatorComposition
import AssemblyP1.UnrestrictedRationalRealization
import AssemblyP1.FixedLUnifiedCandidate

/-! Large generator: round counts using support representatives, validate
the resulting circulation, and specify one Euler spelling per admissible
length. The spelling theorem is constructive at the level of existence;
the implementation uses the standard linear-time Hierholzer traversal. -/
namespace AssemblyP1.CleanLargeGenerator
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecoveryGenome CleanAllLengthsStructure CleanGenomeFilter
open CleanGenomeSeparation CleanCandidateFilter CleanCandidateKeys
open GenomeSpectrumFibre OrientedRigidity PopulationReduction
open scoped Classical BigOperators

noncomputable def counts (L h : ℕ) (E : Finset (DNARead L))
    (rep : RepMap L) (x : DNARead L → ℝ) (w : DNARead L) : ℕ :=
  if w∈E then (round ((h:ℝ)*x (rep E w))).toNat else 0

def ValidCounts (L h : ℕ) (E : Finset (DNARead L)) (q : DNARead L → ℕ) : Prop :=
  0<h ∧ 2≤L ∧ E.Nonempty ∧ WeakConn winPrefix winSuffix E ∧
    (∀ w,w∈E ↔ 0<q w) ∧ CircBalanced winPrefix winSuffix q ∧ ∑ w,q w=h

/-- The rounded vector at the true length is the true integer spectrum. -/
theorem counts_true (S : DNAGenome) (L : ℕ) (R : RepFamily L) (rep : RepMap L)
    (x : DNARead L → ℝ)
    (hacc : Accurate S L (R (supportEdges S L)) x)
    (hrep : ∀ w∈supportEdges S L,rep (supportEdges S L) w∈R (supportEdges S L) ∧
      readCount S L w=readCount S L (rep (supportEdges S L) w)) :
    counts L S.len (supportEdges S L) rep x=readCount S L := by
  funext w
  unfold counts
  by_cases hw : w∈supportEdges S L
  · rw [ite_eq_left hw]
    obtain ⟨hv,he⟩ := hrep w hw
    have hg : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
    have h := hacc (rep (supportEdges S L) w) hv
    rw [←count_pmf] at h
    change |(readCount S L (rep (supportEdges S L) w):ℝ)/(S.len:ℝ)-
      x (rep (supportEdges S L) w)|≤(0.01:ℝ)/S.len at h
    rw [←he] at h
    have hb : |(S.len:ℝ)*x (rep (supportEdges S L) w)-(readCount S L w:ℝ)|≤(0.01:ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h hg.le
      have heq : (S.len:ℝ)*((0.01:ℝ)/S.len)=(0.01:ℝ) := by field_simp
      rw [heq] at hm
      have habs : |(S.len:ℝ)*((readCount S L w:ℝ)/S.len-
          x (rep (supportEdges S L) w))|≤(0.01:ℝ) := by
        rw [abs_mul,abs_of_pos hg]
        exact hm
      have hh : (S.len:ℝ)*((readCount S L w:ℝ)/S.len-
          x (rep (supportEdges S L) w)) =
          (readCount S L w:ℝ)-(S.len:ℝ)*x (rep (supportEdges S L) w) := by
        field_simp
      rw [hh,abs_sub_comm] at habs
      exact habs
    have hr : round ((S.len:ℝ)*x (rep (supportEdges S L) w))=(readCount S L w:ℤ) := by
      rw [round_eq_iff,Set.mem_Ico]
      push_cast
      have hh := abs_le.mp hb
      constructor <;> linarith
    rw [hr,Int.toNat_natCast]
  · rw [ite_eq_right hw]
    have h := (mem_supportEdges S L w).not.mp hw
    omega

theorem valid_true (S : DNAGenome) (L : ℕ) (hL : 2≤L) :
    ValidCounts L S.len (supportEdges S L) (readCount S L) := by
  classical
  have he : supportEdges S L=OrientedRigidity.support (L:=L) S.len_pos S.sym := by
    ext w
    rw [mem_supportEdges,PopulationReduction.mem_support_iff,readCount_eq_spec]
  obtain ⟨_,hne,hconn⟩ := UnrestrictedRationalRealization.readMass_support S L
  exact ⟨S.len_pos,hL,he.symm ▸ hne,he.symm ▸ hconn,mem_supportEdges S L,
    UnrestrictedRationalRealization.readCount_balanced S L,CleanGenomeSeparation.count_total S L⟩

/-- Every validated count vector has a genuine genome of exactly the
enumerated length and spectrum, with no extra primitivity check. -/
theorem realize_counts (L h : ℕ) (E : Finset (DNARead L)) (q : DNARead L → ℕ)
    (hv : ValidCounts L h E q) :
    ∃ D : DNAGenome,D.len=h ∧ readCount D L=q := by
  obtain ⟨hh,hL,hne,hconn,hs,hbal,htot⟩ := hv
  obtain ⟨m,hm,W,hW,hmg⟩ := ScalarPrimitive.spell_exists_circulation hh
    (fun _ : Fin h => (0:DNA)) (by omega : 1<L) q hbal E hs hne hconn htot
  exact ⟨⟨m,hm,W⟩,hmg,hW⟩

noncomputable def atLength (L h : ℕ) (E : Finset (DNARead L)) (R : RepFamily L)
    (rep : RepMap L) (x : DNARead L → ℝ) : Finset DNAGenome :=
  if hv : ValidCounts L h E (counts L h E rep x) ∧
      (0.9:ℝ)/minimum (R E) x≤h ∧ (h:ℝ)≤(1.1:ℝ)/minimum (R E) x ∧
      0 < minimum (R E) x
  then {Classical.choose (realize_counts L h E _ hv.1)} else ∅

noncomputable def generate (L hmax : ℕ) (E : Finset (DNARead L)) (R : RepFamily L)
    (rep : RepMap L) (x : DNARead L → ℝ) : Finset DNAGenome :=
  (Finset.range (hmax+1)).biUnion (fun h => atLength L h E R rep x)

theorem atLength_spec (L h : ℕ) (E : Finset (DNARead L)) (R : RepFamily L)
    (rep : RepMap L) (x : DNARead L → ℝ) (D : DNAGenome)
    (hd : D∈atLength L h E R rep x) :
    D.len=h ∧ readCount D L=counts L h E rep x ∧
      ValidCounts L h E (counts L h E rep x) := by
  classical
  unfold atLength at hd
  split_ifs at hd with hv
  · have he := Finset.mem_singleton.mp hd
    rw [he]
    obtain ⟨hl,hq⟩ := Classical.choose_spec (realize_counts L h E _ hv.1)
    exact ⟨hl,hq,hv.1⟩
  · exact False.elim (Finset.notMem_empty _ hd)

theorem generate_support (L hmax : ℕ) (E : Finset (DNARead L)) (R : RepFamily L)
    (rep : RepMap L) (x : DNARead L → ℝ) :
    ∀ D∈generate L hmax E R rep x,supportEdges D L=E := by
  classical
  intro D hd
  obtain ⟨h,_,hh⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨_,hc,hv⟩ := atLength_spec L h E R rep x D hh
  ext w
  rw [mem_supportEdges,hc]
  exact (hv.2.2.2.2.1 w).symm

theorem generate_contains_truth (S : DNAGenome) (L hmax : ℕ)
    (hL : 2≤L) (hmaxle : S.len≤hmax) (hfibre : spectrumFibreCard S L=1)
    (R : RepFamily L) (rep : RepMap L) (x : DNARead L → ℝ)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hacc : Accurate S L (R (supportEdges S L)) x)
    (hrep : ∀ w∈supportEdges S L,rep (supportEdges S L) w∈R (supportEdges S L) ∧
      readCount S L w=readCount S L (rep (supportEdges S L) w)) :
    ∃ D∈generate L hmax (supportEdges S L) R rep x,IsRotation D S := by
  classical
  let E := supportEdges S L
  have hcounts := counts_true S L R rep x hacc hrep
  have hvalid : ValidCounts L S.len E (counts L S.len E rep x) := by
    rw [hcounts]
    exact valid_true S L hL
  have hnon : (R E).Nonempty := by
    obtain ⟨w,hw,_⟩ := hunit
    exact ⟨w,hw⟩
  have hpass := truth_passes S L (R E) x (minimum (R E) x) hR hunit
    (minimum_spec _ _ hnon) hacc
  have hv : ValidCounts L S.len E (counts L S.len E rep x) ∧
      (0.9:ℝ)/minimum (R E) x≤S.len ∧ (S.len:ℝ)≤(1.1:ℝ)/minimum (R E) x ∧
      0 < minimum (R E) x := ⟨hvalid,hpass.2.1,hpass.2.2.1,hpass.1⟩
  let D := Classical.choose (realize_counts L S.len E _ hv.1)
  have hd : D∈atLength L S.len E R rep x := by
    unfold atLength
    rw [dite_eq_left hv]
    exact Finset.mem_singleton_self _
  obtain ⟨hl,hq,_⟩ := atLength_spec L S.len E R rep x D hd
  refine ⟨D,Finset.mem_biUnion.mpr ⟨S.len,Finset.mem_range.mpr (by omega),hd⟩,?_⟩
  apply (KnownLengthIdentifiability.fibre_one_iff S L).mp hfibre D hl
  exact hq.trans hcounts

#print axioms counts_true
#print axioms valid_true
#print axioms realize_counts
#print axioms generate_support
#print axioms generate_contains_truth
end AssemblyP1.CleanLargeGenerator
