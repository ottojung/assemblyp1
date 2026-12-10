import AssemblyP1.CleanAnchorCount
import AssemblyP1.CleanGenomeFilter
import AssemblyP1.ExactLengthCriteria

/-! Deduplicate by (length, exact read law) in the proof only. The
algorithm may keep all placements; no runtime deduplication is required. -/
namespace AssemblyP1.CleanCandidateKeys
open Finset SourceFaithfulIs ResearchQuestions ResearchPopulation
open DNAReadModel ExactLengthCriteria ExactReadLikelihood
open FiniteReadRecoveryGenome CleanAnchorCount CleanGenomeSeparation
open scoped Classical BigOperators

abbrev Key (L : ℕ) := ℕ × (DNARead L → ℝ)

noncomputable def key (L : ℕ) (D : DNAGenome) : Key L :=
  (D.len,circularReadPMF D L)

noncomputable def keys (L : ℕ) (C : Finset DNAGenome) : Finset (Key L) :=
  C.image (key L)

theorem rotation_law (S D : DNAGenome) (L : ℕ) (h : IsRotation D S) :
    circularReadPMF D L=circularReadPMF S L := by
  have he := (rotationClass_eq_iff D S).mpr h
  change readLaw D L=readLaw S L
  rw [←rotationClass_readLaw D L,←rotationClass_readLaw S L,he]

theorem anchored_word (D : DNAGenome) (L j : ℕ) (hL : 0<L)
    (hlen : D.len=L+j) (u : DNARead L) (hu : 0<readCount D L u) :
    ∃ v : Fin (L+j) → DNA,
      (∀ i : Fin L, v (Fin.castAdd j i)=u i) ∧
      circularReadPMF (⟨L+j,by omega,v⟩ : DNAGenome) L=circularReadPMF D L := by
  rcases D with ⟨G,hG,sym⟩
  change G=L+j at hlen
  subst G
  let D : DNAGenome := ⟨L+j,hG,sym⟩
  obtain ⟨a,ha⟩ := HeavyCycleSpectrum.exists_window_of_readCount_pos hu
  let v := shifted hG a sym
  refine ⟨v,?_,?_⟩
  · intro i
    have hi := congrFun ha i
    simpa [v,shifted,Genome.window,Genome.cycl,Nat.add_comm] using hi
  · apply rotation_law
    refine ⟨rfl,?_⟩
    change PopulationReduction.RotEquiv hG v sym
    apply shifted_eq_implies_rotation hG ⟨0,hG⟩ a
    funext i
    unfold shifted v
    simp [shifted,Nat.mod_eq_of_lt i.isLt]

/-- Exact number of distinct length/law keys sharing an anchor at fixed
length L+j is at most 4^j. Rotations and repeated placements do not count. -/
theorem anchored_keys_card (L j : ℕ) (hL : 0<L) (C : Finset DNAGenome)
    (u : DNARead L) (hlen : ∀ D∈C,L≤D.len) (hanchor : ∀ D∈C,0<readCount D L u) :
    ((keys L C).filter (fun k => k.1-L=j)).card≤4^j := by
  classical
  let K := (keys L C).filter (fun k => k.1-L=j)
  have hwit (k : {k : Key L // k∈K}) :
      ∃ v : Fin (L+j) → DNA,
        (∀ i : Fin L,v (Fin.castAdd j i)=u i) ∧
        k.1.1=L+j ∧
        circularReadPMF (⟨L+j,by omega,v⟩ : DNAGenome) L=k.1.2 := by
    have hk := Finset.mem_filter.mp k.2
    obtain ⟨D,hD,hkey⟩ := Finset.mem_image.mp hk.1
    have hlen' : D.len=L+j := by
      have hk' : D.len-L=j := by simpa [←hkey,key] using hk.2
      have := hlen D hD
      omega
    obtain ⟨v,hpre,hlaw⟩ := anchored_word D L j hL hlen' u (hanchor D hD)
    refine ⟨v,hpre,?_,?_⟩
    · simpa [←hkey,key] using hlen'
    · simpa [←hkey,key] using hlaw
  let v : {k : Key L // k∈K} → (Fin (L+j) → DNA) := fun k => Classical.choose (hwit k)
  let f : {k : Key L // k∈K} → (Fin j → DNA) := fun k => suffix (v k)
  have hf : Function.Injective f := by
    intro x y he
    have hx := Classical.choose_spec (hwit x)
    have hy := Classical.choose_spec (hwit y)
    have hv : v x=v y := by
      funext i
      by_cases hi : i.val<L
      · let k : Fin L := ⟨i.val,hi⟩
        have hk : Fin.castAdd j k=i := Fin.ext rfl
        rw [←hk]
        exact (hx.1 k).trans (hy.1 k).symm
      · let k : Fin j := ⟨i.val-L,by omega⟩
        have hk : Fin.natAdd L k=i := by apply Fin.ext; simp [k];omega
        rw [←hk]
        exact congrFun he k
    apply Subtype.ext
    apply Prod.ext
    · exact hx.2.1.trans hy.2.1.symm
    · have h := congrArg (fun z : Fin (L+j) → DNA =>
        circularReadPMF (⟨L+j,by omega,z⟩ : DNAGenome) L) hv
      exact hx.2.2.symm.trans (h.trans hy.2.2)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using h

/-- Each key has a generating candidate. -/
theorem mem_keys {L : ℕ} {C : Finset DNAGenome} {k : Key L} (hk : k∈keys L C) :
    ∃ D∈C, key L D=k := by
  classical
  exact Finset.mem_image.mp hk

/-- If at each length there is only one passing law on this support,
then at each positive length distance there are at most two keys. -/
theorem distance_keys_card (L G j : ℕ) (C : Finset DNAGenome)
    (hneq : ∀ D∈C,D.len≠G)
    (hunique : ∀ D∈C,∀ E∈C,D.len=E.len→circularReadPMF D L=circularReadPMF E L) :
    ((keys L C).filter (fun k => Nat.dist G k.1-1=j)).card≤2 := by
  classical
  let K := (keys L C).filter (fun k => Nat.dist G k.1-1=j)
  let f : {k : Key L // k∈K} → Bool := fun k => decide (k.1.1<G)
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨hx,hxd⟩ := Finset.mem_filter.mp x.2
    obtain ⟨hy,hyd⟩ := Finset.mem_filter.mp y.2
    obtain ⟨D,hD,hDx⟩ := mem_keys hx
    obtain ⟨E,hE,hEy⟩ := mem_keys hy
    have hxl : D.len=x.1.1 := congrArg Prod.fst hDx
    have hyl : E.len=y.1.1 := congrArg Prod.fst hEy
    have hxn : x.1.1≠G := by rw [←hxl];exact hneq D hD
    have hyn : y.1.1≠G := by rw [←hyl];exact hneq E hE
    have hlen : x.1.1=y.1.1 := by
      change decide (x.1.1<G)=decide (y.1.1<G) at he
      by_cases hxlt : x.1.1<G
      · have hylt : y.1.1<G := by
          by_contra hn
          simp [hxlt,hn] at he
        simp [Nat.dist,Nat.sub_eq_zero_of_le hxlt.le] at hxd
        simp [Nat.dist,Nat.sub_eq_zero_of_le hylt.le] at hyd
        omega
      · have hylt : ¬ y.1.1<G := by
          intro hn
          simp [hxlt,hn] at he
        simp [Nat.dist,Nat.sub_eq_zero_of_le (show G≤x.1.1 by omega)] at hxd
        simp [Nat.dist,Nat.sub_eq_zero_of_le (show G≤y.1.1 by omega)] at hyd
        omega
    have hde : D.len=E.len := hxl.trans (hlen.trans hyl.symm)
    have hlaw := hunique D hD E hE hde
    apply Subtype.ext
    rw [←hDx,←hEy]
    exact Prod.ext hde hlaw
  have h := Fintype.card_le_of_injective f hf
  simpa using h

#print axioms distance_keys_card
#print axioms rotation_law
#print axioms anchored_word
#print axioms anchored_keys_card
end AssemblyP1.CleanCandidateKeys
