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

#print axioms diff_family_bound
#print axioms same_family_bound
end AssemblyP1.CleanGenomeSelection
