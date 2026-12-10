import AssemblyP1.CleanCandidateKeys
import AssemblyP1.CleanSelectionSummation

/-! The complete held-out selection bound for a finite actual-genome
candidate family. Statistical counting is performed on (length,law) keys,
not on algorithmic placements. The construction of a good candidate
family from the two training blocks is the remaining separate obligation. -/
namespace AssemblyP1.CleanGenomeSelection
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeSeparation CleanCandidateKeys CleanPenaltyScore
open CleanSelectionSummation DirectSpectrumRecovery
open scoped Classical BigOperators

noncomputable def scale (G L : ℕ) : ℝ := (G:ℝ)^2*((G-L:ℕ):ℝ)/L
noncomputable def sep (G L : ℕ) : ℝ := (1/500:ℝ)/scale G L

def keyBad (S : DNAGenome) (L n : ℕ) (k : Key L) (r : Fin n → DNARead L) : Prop :=
  tupleLikelihood (circularReadPMF S L) n r ≤
    (penaltyRoot S.len k.1)^2*tupleLikelihood k.2 n r

def familyBad (S : DNAGenome) (L n : ℕ) (C : Finset DNAGenome) (r : Fin n → DNARead L) : Prop :=
  ∃ D∈C,keyBad S L n (key L D) r

theorem familyBad_iff_keys (S : DNAGenome) (L n : ℕ) (C : Finset DNAGenome)
    (r : Fin n → DNARead L) :
    familyBad S L n C r ↔ ∃ k∈keys L C,keyBad S L n k r := by
  classical
  constructor
  · rintro ⟨D,hD,hb⟩
    exact ⟨key L D,Finset.mem_image.mpr ⟨D,hD,rfl⟩,hb⟩
  · rintro ⟨k,hk,hb⟩
    obtain ⟨D,hD,he⟩ := mem_keys hk
    exact ⟨D,hD,he ▸ hb⟩

theorem pmf_pos_iff_count (S : DNAGenome) (L : ℕ) (w : DNARead L) :
    0<circularReadPMF S L w ↔ 0<readCount S L w := by
  rw [←count_pmf]
  change 0<(readCount S L w:ℝ)/(S.len:ℝ) ↔ _
  have hg : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  rw [div_pos_iff_of_pos_right hg]
  exact_mod_cast Iff.rfl

theorem diff_support_gap (S D : DNAGenome) (L : ℕ) (hlen : D.len≤2*S.len)
    (hdiff : supportEdges S L≠supportEdges D L) :
    1/(4*(S.len:ℝ))≤1-hellinger (circularReadPMF S L) (circularReadPMF D L) := by
  apply different_support_gap S D L hlen
  by_contra! h
  apply hdiff
  ext w
  simp only [mem_supportEdges]
  rw [←pmf_pos_iff_count,←pmf_pos_iff_count]
  have hs := (circularReadPMF_isPmf S L).1 w
  have hd := (circularReadPMF_isPmf D L).1 w
  constructor
  · intro hpos
    by_contra! hn
    exact (h w).1 hpos (le_antisymm hn hd)
  · intro hpos
    by_contra! hn
    exact (h w).2 hpos (le_antisymm hn hs)

/-- The different-support portion of the family, regardless of the
number of placements or repeated count vectors. -/
theorem diff_family_bound (S : DNAGenome) (L n : ℕ) (hL : 0<L) (hLG : L≤S.len)
    (C : Finset DNAGenome) (u : DNARead L)
    (hlen : ∀ D∈C,L≤D.len ∧ D.len≤2*S.len)
    (hanchor : ∀ D∈C,0<readCount D L u)
    (hdiff : ∀ D∈C,supportEdges S L≠supportEdges D L) :
    eventProb (circularReadPMF S L) n (familyBad S L n C)≤
      2*Real.exp (1/8)*(8:ℝ)^(S.len-L)*Real.exp (-(n:ℝ)/(4*(S.len:ℝ))) := by
  classical
  let p := circularReadPMF S L
  let K := keys L C
  have h := different_support_selection_bound p n S.len L (2*S.len+1)
    (circularReadPMF_isPmf S L) hLG K Prod.snd Prod.fst (1/(4*(S.len:ℝ)))
    (fun k hk => by
      obtain ⟨D,hD,he⟩ := mem_keys hk
      rw [←he]
      exact circularReadPMF_isPmf D L)
    (fun k hk => by
      obtain ⟨D,hD,he⟩ := mem_keys hk
      rw [←he]
      exact diff_support_gap S D L (hlen D hD).2 (hdiff D hD))
    (fun k hk => by
      obtain ⟨D,hD,he⟩ := mem_keys hk
      rw [←he]
      change L≤D.len ∧ D.len-L<2*S.len+1
      have := hlen D hD
      omega)
    (fun j _ => anchored_keys_card L j hL C u (fun D hD => (hlen D hD).1) hanchor)
  have heq : eventProb p n (familyBad S L n C)=
      eventProb p n (fun r => ∃ k∈K,keyBad S L n k r) := by
    unfold eventProb
    apply Finset.sum_congr rfl
    intro r _
    by_cases hb : familyBad S L n C r
    · rw [ite_eq_left hb,ite_eq_left ((familyBad_iff_keys S L n C r).mp hb)]
    · rw [ite_eq_right hb,ite_eq_right (fun hh => hb ((familyBad_iff_keys S L n C r).mpr hh))]
  rw [heq]
  unfold keyBad
  convert h using 1
  ring

/-- The same-support portion: one passing law at each length, and no
same-length wrong candidate. -/
theorem same_family_bound (S : DNAGenome) (L n : ℕ) (hL : 2≤L) (hLG : L<S.len)
    (hprim : S.IsPrimitive) (hfibre : GenomeSpectrumFibre.spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (C : Finset DNAGenome)
    (hlen : ∀ D∈C,D.len≠S.len ∧ (0.89:ℝ)*S.len≤D.len ∧ (D.len:ℝ)≤(1.12:ℝ)*S.len)
    (hsupp : ∀ D∈C,supportEdges S L=supportEdges D L)
    (hclose : ∀ D∈C,∀ w,|circularReadPMF S L w-circularReadPMF D L w|≤(0.061:ℝ)/S.len)
    (hunique : ∀ D∈C,∀ E∈C,D.len=E.len→circularReadPMF D L=circularReadPMF E L)
    (ha : 8*Real.exp (-(n:ℝ)*sep S.len L)<1) :
    eventProb (circularReadPMF S L) n (familyBad S L n C)≤
      2*Real.exp (1/8)*(8*Real.exp (-(n:ℝ)*sep S.len L))/
        (1-8*Real.exp (-(n:ℝ)*sep S.len L)) := by
  classical
  let p := circularReadPMF S L
  let K := keys L C
  have h := same_support_selection_bound p n S.len (2*S.len+1)
    (circularReadPMF_isPmf S L) K Prod.snd Prod.fst (sep S.len L)
    (fun k hk => by
      obtain ⟨D,hD,he⟩ := mem_keys hk
      rw [←he]
      exact circularReadPMF_isPmf D L)
    (fun k hk => by
      obtain ⟨D,hD,he⟩ := mem_keys hk
      rw [←he]
      have hs (w : DNARead L) : 0<readCount S L w↔0<readCount D L w := by
        rw [←mem_supportEdges,←mem_supportEdges,hsupp D hD]
      have hsep := genome_separation_of_card S D L hL hLG hprim hfibre hcard
        (hlen D hD).1.symm (hlen D hD).2.1 (hlen D hD).2.2 hs (hclose D hD)
      change sep S.len L*(Nat.dist S.len D.len:ℝ)≤1-hellinger (circularReadPMF S L) (circularReadPMF D L)
      unfold sep scale
      convert hsep using 1
      ring)
    (fun k hk => by
      obtain ⟨D,hD,he⟩ := mem_keys hk
      rw [←he]
      change 0<Nat.dist S.len D.len ∧ Nat.dist S.len D.len-1<2*S.len+1
      have hh : D.len≤2*S.len := by
        have h := (hlen D hD).2.2
        have h' : (D.len:ℝ)≤2*(S.len:ℝ) := by linarith
        exact_mod_cast h'
      have hn := (hlen D hD).1
      unfold Nat.dist
      omega)
    (fun j _ => distance_keys_card L S.len j C (fun D hD => (hlen D hD).1) hunique) ha
  have heq : eventProb p n (familyBad S L n C)=
      eventProb p n (fun r => ∃ k∈K,keyBad S L n k r) := by
    unfold eventProb
    apply Finset.sum_congr rfl
    intro r _
    by_cases hb : familyBad S L n C r
    · rw [ite_eq_left hb,ite_eq_left ((familyBad_iff_keys S L n C r).mp hb)]
    · rw [ite_eq_right hb,ite_eq_right (fun hh => hb ((familyBad_iff_keys S L n C r).mpr hh))]
  rw [heq]
  unfold keyBad
  exact h

/-- All observed coordinates of a nonzero likelihood are positive. -/
theorem positive_observations {W : Type*} [Fintype W] (p : W → ℝ)
    (hp : IsPmf p) (n : ℕ) (r : Fin n → W)
    (hr : tupleLikelihood p n r≠0) : ∀ i,0<p (r i) := by
  intro i
  by_contra! h
  have hz : p (r i)=0 := le_antisymm h (hp.1 _)
  exact hr (Finset.prod_eq_zero (Finset.mem_univ i) hz)

/-- An approximate maximizer's error on a good candidate family is
bounded by the same- and different-support weighted likelihood events. -/
theorem selector_error_bound (S : DNAGenome) (L n : ℕ) (hL : 2≤L) (hLG : L<S.len)
    (hprim : S.IsPrimitive) (hfibre : GenomeSpectrumFibre.spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (C : Finset DNAGenome) (u : DNARead L) (T : DNAGenome)
    (hT : T∈C) (hTrot : IsRotation T S)
    (hlen : ∀ D∈C,L≤D.len ∧ D.len≤2*S.len)
    (hanchor : ∀ D∈C,0<readCount D L u)
    (hclose : ∀ D∈C,supportEdges S L=supportEdges D L →
      (0.89:ℝ)*S.len≤D.len ∧ (D.len:ℝ)≤(1.12:ℝ)*S.len ∧
      ∀ w, |circularReadPMF S L w-circularReadPMF D L w|≤(0.061:ℝ)/S.len)
    (hcorrect : ∀ D∈C,supportEdges S L=supportEdges D L → D.len=S.len → IsRotation D S)
    (hunique : ∀ D∈C,∀ E∈C,supportEdges S L=supportEdges D L →
      supportEdges S L=supportEdges E L → D.len=E.len →
      circularReadPMF D L=circularReadPMF E L)
    (ha : 8*Real.exp (-(n:ℝ)*sep S.len L)<1)
    (A : (Fin n → DNARead L) → DNAGenome)
    (approx : DNAGenome → (Fin n → DNARead L) → ℝ)
    (hvalid : ∀ r, tupleLikelihood (circularReadPMF S L) n r≠0 →
      A r∈C ∧ tupleLikelihood (circularReadPMF (A r) L) n r≠0 ∧
      approx T r≤approx (A r) r)
    (happrox : ∀ D∈C,∀ r, tupleLikelihood (circularReadPMF D L) n r≠0 →
      |approx D r-score (circularReadPMF D L) n r D.len|≤1/8) :
    eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (A r) S)≤
      2*Real.exp (1/8)*(8:ℝ)^(S.len-L)*Real.exp (-(n:ℝ)/(4*(S.len:ℝ)))+
      2*Real.exp (1/8)*(8*Real.exp (-(n:ℝ)*sep S.len L))/
        (1-8*Real.exp (-(n:ℝ)*sep S.len L)) := by
  classical
  let p := circularReadPMF S L
  let Cdiff := C.filter (fun D => supportEdges S L≠supportEdges D L)
  let Csame := C.filter (fun D => supportEdges S L=supportEdges D L ∧ ¬IsRotation D S)
  have hp := circularReadPMF_isPmf S L
  have hd := diff_family_bound S L n (by omega) hLG.le Cdiff u
    (fun D hD => hlen D (Finset.mem_filter.mp hD).1)
    (fun D hD => hanchor D (Finset.mem_filter.mp hD).1)
    (fun D hD => (Finset.mem_filter.mp hD).2)
  have hs := same_family_bound S L n hL hLG hprim hfibre hcard Csame
    (fun D hD => by
      obtain ⟨hm,he,hn⟩ := Finset.mem_filter.mp hD
      obtain ⟨hlo,hhi,_⟩ := hclose D hm he
      exact ⟨fun h => hn (hcorrect D hm he h),hlo,hhi⟩)
    (fun D hD => (Finset.mem_filter.mp hD).2.1)
    (fun D hD => (hclose D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2.1).2.2)
    (fun D hD E hE he => hunique D (Finset.mem_filter.mp hD).1 E (Finset.mem_filter.mp hE).1
      (Finset.mem_filter.mp hD).2.1 (Finset.mem_filter.mp hE).2.1 he) ha
  have hsub : eventProb p n (fun r => ¬IsRotation (A r) S)≤
      eventProb p n (fun r => familyBad S L n Cdiff r ∨ familyBad S L n Csame r) := by
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : tupleLikelihood p n r=0
    · simp [hr]
    · by_cases hwrong : ¬IsRotation (A r) S
      · obtain ⟨hAm,hAr,hmax⟩ := hvalid r hr
        have hTlaw := rotation_law S T L hTrot
        have hTpos : tupleLikelihood (circularReadPMF T L) n r≠0 := by rw [hTlaw]; exact hr
        have hTa := happrox T hT r hTpos
        rw [hTlaw,hTrot.1] at hTa
        have hAa := happrox (A r) hAm r hAr
        have hcmp := approximate_implies_weighted p (circularReadPMF (A r) L) n S.len (A r).len r
          (positive_observations p hp n r hr)
          (positive_observations _ (circularReadPMF_isPmf (A r) L) n r hAr)
          (approx T r) (approx (A r) r) hTa hAa hmax
        have hbad : familyBad S L n Cdiff r ∨ familyBad S L n Csame r := by
          by_cases he : supportEdges S L=supportEdges (A r) L
          · exact Or.inr ⟨A r,Finset.mem_filter.mpr ⟨hAm,he,hwrong⟩,hcmp⟩
          · exact Or.inl ⟨A r,Finset.mem_filter.mpr ⟨hAm,he⟩,hcmp⟩
        rw [ite_eq_left hwrong,ite_eq_left hbad]
      · rw [ite_eq_right hwrong]
        split_ifs
        · exact tupleLikelihood_nonneg p n r hp.1
        · rfl
  exact hsub.trans ((eventProb_or_le p hp n (familyBad S L n Cdiff)
    (familyBad S L n Csame)).trans (add_le_add hd hs))

#print axioms selector_error_bound
#print axioms diff_family_bound
#print axioms same_family_bound
end AssemblyP1.CleanGenomeSelection
