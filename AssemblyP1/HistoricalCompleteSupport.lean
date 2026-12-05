import AssemblyP1.HistoricalObservedOnlyUniqueness
import AssemblyP1.P2Multiplicity
import AssemblyP1.ResearchPopulation
import AssemblyP1.ResearchStatistics
import AssemblyP1.HistoricalOrientedWitnesses
import AssemblyP1.GenomeSpectrumFibre

/-! Complete-support historical bridging and the intrinsic P2 condition
coincide for primitive genomes in the historical read-length regime.
The literal triple quantifier and the shared middle endpoint are retained. -/
namespace AssemblyP1.HistoricalCompleteSupport

open SourceFaithfulIs HistoricalCovers HistoricalSharedEndpoint
open OrientedRigidity ResearchQuestions ResearchPopulation

variable {α : Type} [DecidableEq α]

/-- Every circular start matches a read in the complete support. -/
theorem all_starts_match (S : Genome α) (L : ℕ) (t : Fin S.len) :
    t ∈ MatchStarts S L (readSupport S L) := by
  apply MatchStarts_mem_iff.mpr
  refine ⟨S.window L t, ?_, rfl⟩
  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

/-- Every sufficiently short copy is bridged by the read beginning one
base before it, including across the circular origin. -/
theorem full_support_bridges_short (S : Genome α) (L e : ℕ)
    (he : e + 2 ≤ L) (t : Fin S.len) :
    BridgesCopy S L (MatchStarts S L (readSupport S L)) e t := by
  let r : Fin S.len := ⟨(t.val + S.len - 1) % S.len, Nat.mod_lt _ S.len_pos⟩
  refine ⟨r, all_starts_match S L r, ⟨0, by omega⟩, by simp; omega, ?_⟩
  change ((t.val + S.len - 1) % S.len + 0 + 1) % S.len = t.val
  rw [Nat.add_zero, Nat.mod_add_mod]
  have h : t.val + S.len - 1 + 1 = t.val + S.len := by have := S.len_pos; omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

/-- The cap on node multiplicity excludes three distinct starts of
equal (L-1)-windows. -/
private theorem no_three (S : Genome α) (L : ℕ)
    (cap : ∀ w : Fin (L-1) → α, nodeCount (L:=L) S.len_pos S.sym w ≤ 2)
    (a b c : Fin S.len) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : S.Agree (L-1) a b) (h2 : S.Agree (L-1) a c) : False := by
  let w := nodeWindow (L:=L) S.len_pos S.sym a
  have hb : nodeWindow (L:=L) S.len_pos S.sym b = w := by
    funext k
    exact (h1 k).symm
  have hc : nodeWindow (L:=L) S.len_pos S.sym c = w := by
    funext k
    exact (h2 k).symm
  have ht : 2 < (Finset.univ.filter (fun t : Fin S.len =>
      nodeWindow (L:=L) S.len_pos S.sym t = w)).card := by
    apply Finset.two_lt_card_iff.mpr
    exact ⟨a,b,c,by simp [w],by simp [hb],by simp [hc],hab,hac,hbc⟩
  exact (not_lt_of_ge (cap w)) ht

/-- For primitive genomes with historical read lengths, P2 is exactly
the historical matched-string condition evaluated on the complete support. -/
theorem complete_support_iff_P2 (S : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (hprim : PopulationReduction.IsPrimitive S.sym) :
    Feasible S L (readSupport S L) ↔ P2 S.len_pos L S.sym := by
  constructor
  · intro h
    exact HistoricalObservedOnlyUniqueness.historical_implies_P2 S L _ h hL
  · intro hp
    have cap := P2Multiplicity.P2.imp_nodeCount_le_two_of_powerPrimitive
      S.len_pos hL hLS S.sym hprim hp
    refine feasible_of_certificates S L _ ?_ ?_ ?_ ?_
    · intro t
      refine ⟨⟨0, by omega⟩, ?_⟩
      exact all_starts_match S L _
    · intro e a b c ht
      have hshort : e.val + 2 ≤ L := by
        by_contra! hn
        have h1 : S.Agree (L-1) a b := fun k =>
          ht.2.2.2.2.2.1 ⟨k.val, by have := k.isLt; omega⟩
        have h2 : S.Agree (L-1) a c := fun k =>
          ht.2.2.2.2.2.2.1 ⟨k.val, by have := k.isLt; omega⟩
        exact no_three S L cap a b c ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 h1 h2
      exact ⟨full_support_bridges_short S L e hshort a,
        full_support_bridges_short S L e hshort b,
        full_support_bridges_short S L e hshort c⟩
    · intro e a b _ he
      exact Or.inl (full_support_bridges_short S L e he a)
    · intro e f a b c d he hf hle hlf hi
      have hne (x y : Fin S.len) (h : distance S a x ≠ distance S a y) : x ≠ y :=
        fun hxy => h (congrArg (distance S a) hxy)
      have hzero : distance S a a = 0 := by
        unfold distance
        rw [show a.val + S.len - a.val = S.len by omega, Nat.mod_self]
      obtain ⟨hpos, hcb, hbd⟩ := hi
      have hab : a ≠ b := hne a b (by omega)
      have hac : a ≠ c := hne a c (by omega)
      have had : a ≠ d := hne a d (by omega)
      have hbd' : b ≠ d := hne b d (by omega)
      have hcd : c ≠ d := hne c d (by omega)
      by_cases hbc : b = c
      · subst c
        have h1 : S.Agree (L-1) a b := fun k =>
          he.2.2.2.1 ⟨k.val, by have := k.isLt; omega⟩
        have h2 : S.Agree (L-1) a d := fun k =>
          (he.2.2.2.1 ⟨k.val, by have := k.isLt; omega⟩).trans
            (hf.2.2.2.1 ⟨k.val, by have := k.isLt; omega⟩)
        exact no_three S L cap a b d hab had hbd' h1 h2
      · have hstrict : distance S a c < distance S a b := by
          by_contra! h
          have heq : distance S a c = distance S a b := by omega
          apply hbc
          rw [← HistoricalWindowExcursion.advance_distance S a b,
            ← HistoricalWindowExcursion.advance_distance S a c, heq]
        have hinter : Interleaved S a b c d := by
          refine ⟨⟨hab,hac,had,hbc,hbd',hcd⟩, ?_⟩
          have hc : InOpenArc S a b c := ⟨hpos,hstrict⟩
          have hd : ¬ InOpenArc S a b d := by
            intro h
            exact (not_lt_of_ge (Nat.le_of_lt hbd)) h.2
          exact ⟨fun _ => hd, fun _ => hc⟩
        rcases hp.2 e f a b c d he hf hinter with hs | hs <;> omega

/-- For a primitive genome, nonbranching is exactly the absence of
repeated overlap windows. Primitivity is necessary for the forward direction. -/
theorem primitive_nonbranching_iff_distinct_windows (S : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hprim : PopulationReduction.IsPrimitive S.sym) :
    ResearchStatistics.Nonbranching S L ↔ Function.Injective (S.window (L-1)) := by
  constructor
  · intro hnb a b hab
    let e := window (L:=L) S.len_pos S.sym a
    let f := window (L:=L) S.len_pos S.sym b
    have he : e ∈ support (L:=L) S.len_pos S.sym := Finset.mem_image.mpr
      ⟨a, Finset.mem_univ _, rfl⟩
    have hf : f ∈ support (L:=L) S.len_pos S.sym := Finset.mem_image.mpr
      ⟨b, Finset.mem_univ _, rfl⟩
    have hef : e = f := hnb (S.window (L-1) a) e he f hf rfl hab.symm
    have hone := ScalarPrimitive.one_on_support_of_nonbranching_primitive
      (hL := (show 1 < L by omega)) hprim hnb e he
    obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hone
    have ha : a ∈ Finset.univ.filter (fun r : Fin S.len =>
        window (L:=L) S.len_pos S.sym r = e) := by simp [e]
    have hb : b ∈ Finset.univ.filter (fun r : Fin S.len =>
        window (L:=L) S.len_pos S.sym r = e) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hef.symm⟩
    rw [ht,Finset.mem_singleton] at ha hb
    exact ha.trans hb.symm
  · intro hinj v e he f hf he' hf'
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hf
    have hab : S.window (L-1) a = S.window (L-1) b := he'.trans hf'.symm
    rw [hinj hab]

/-- The historical complete-support finite reversal already occurs in
the primitive class. The witness is kept outside the public headline file. -/
theorem primitive_known_length_failure :
    ∃ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L ∧ L ≤ S.len ∧ 0 < n ∧
      PopulationReduction.IsPrimitive S.sym ∧ R.HistoricallyBridged ∧
      R.observed = readSupport S L ∧ D.len = S.len ∧
      R.likelihood S < R.likelihood D := by
  let S := HistoricalOrientedWitnesses.Complete.truth
  let D := HistoricalOrientedWitnesses.Complete.competitor
  let R : IndexedReadSample S 3 8 := ⟨HistoricalOrientedWitnesses.Complete.starts⟩
  have hprim : PopulationReduction.IsPrimitive S.sym := by
    apply GenomeSpectrumFibre.primitive_of_spectrumGcd_one (L:=3) S.len_pos S.sym
    apply Nat.dvd_one.mp
    have hd := (SpectrumFibreBurnside.dvd_spectrumGcd_iff
      (specCount (L:=3) S.len_pos S.sym)).mp (dvd_refl _)
    exact hd (![0,0,0] : DNARead 3)
  exact ⟨S,D,3,8,R,by decide,by decide,by decide,hprim,
    HistoricalOrientedWitnesses.Complete.historical_bridging,
    HistoricalOrientedWitnesses.Complete.complete_support,rfl,
    HistoricalOrientedWitnesses.Complete.exact_strict⟩

end AssemblyP1.HistoricalCompleteSupport
