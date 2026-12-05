import AssemblyP1.ExactLengthCriteria
import AssemblyP1.PrimitiveFibreCount

/-! Structural criteria for length-regularized reconstruction.
A connected circular spectrum can be divided by its gcd, and every
other spelling with the same normalized law is on that integer ray. -/
namespace AssemblyP1.StructuralLengthIdentifiability
open SourceFaithfulIs ResearchQuestions ResearchPopulation ExactReadLikelihood
open PublicReadModel DNAReadModel DNABoundedReadModel
open GenomeSpectrumFibre SpectrumFibreBurnside
open FiniteReadRecoveryGenome PopulationReduction
open scoped Classical BigOperators

theorem law_cross_mul (S D : DNAGenome) (L : ℕ)
    (h : readLaw D L = readLaw S L) (w : DNARead L) :
    readCount D L w * S.len = readCount S L w * D.len := by
  have hw := congrFun h w
  change circularReadPMF D L w = circularReadPMF S L w at hw
  rw [circularReadPMF_eq_count,circularReadPMF_eq_count] at hw
  exact_mod_cast (div_eq_div_iff (by exact_mod_cast D.len_pos.ne')
    (by exact_mod_cast S.len_pos.ne')).mp hw

theorem gcd_pos (S : DNAGenome) (L : ℕ) :
    0 < spectrumGcd (readCount S L) := by
  apply spectrumGcd_pos (G:=S.len) _ S.len_pos
  rw [readCount_eq_spec]
  exact spec_sum_total S.len_pos S.sym

theorem gcd_one_length_divides (S D : DNAGenome) (L : ℕ)
    (hg : spectrumGcd (readCount S L) = 1)
    (h : readLaw D L = readLaw S L) : S.len ∣ D.len := by
  have hgcd : IsGcdOne (readCount S L) := by
    intro g hd
    exact Nat.dvd_one.mp (hg ▸ (dvd_spectrumGcd_iff _).mpr hd)
  exact (ScalarPrimitive.ray_multiple (readCount S L) (readCount D L)
    S.len_pos hgcd (law_cross_mul S D L h)).1

/-- A gcd greater than one gives a strictly shorter concrete genome
with exactly the same read probabilities. -/
theorem divided_genome (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hg : 1 < spectrumGcd (readCount S L)) :
    ∃ D : DNAGenome, D.len = S.len / spectrumGcd (readCount S L) ∧
      D.len < S.len ∧ readLaw D L = readLaw S L := by
  let g := spectrumGcd (readCount S L)
  have hd (w : DNARead L) : g ∣ OrientedRigidity.specCount S.len_pos S.sym w := by
    rw [← readCount_eq_spec]
    exact (dvd_spectrumGcd_iff _).mp dvd_rfl w
  obtain ⟨m,hm,W,hW,hmg⟩ := spell_exists_divided S.len_pos S.sym
    (by omega : 1 < L) g hg hd
  let D : DNAGenome := ⟨m,hm,W⟩
  have hdiv : m = S.len / g := by
    rw [← hmg,Nat.mul_div_cancel _ (by omega : 0 < g)]
  have hlt : m < S.len := by nlinarith
  refine ⟨D,hdiv,hlt,?_⟩
  funext w
  change circularReadPMF D L w = circularReadPMF S L w
  rw [circularReadPMF_eq_count,circularReadPMF_eq_count]
  apply (div_eq_div_iff (by exact_mod_cast hm.ne')
    (by exact_mod_cast S.len_pos.ne')).mpr
  have hc := congrFun hW w
  have hmul : OrientedRigidity.specCount S.len_pos S.sym w / g * g =
      OrientedRigidity.specCount S.len_pos S.sym w := Nat.div_mul_cancel (hd w)
  change (OrientedRigidity.specCount hm W w:ℝ) * S.len =
      (OrientedRigidity.specCount S.len_pos S.sym w:ℝ) * m
  rw [hc]
  exact_mod_cast (show OrientedRigidity.specCount S.len_pos S.sym w / g * S.len =
      OrientedRigidity.specCount S.len_pos S.sym w * m by
    calc
      _ = (OrientedRigidity.specCount S.len_pos S.sym w / g) * (m*g) := congrArg (fun n => (OrientedRigidity.specCount S.len_pos S.sym w / g) * n) hmg.symm
      _ = (OrientedRigidity.specCount S.len_pos S.sym w / g * g) * m := by ring
      _ = _ := by rw [hmul])

/-- The shortest length of a same-law genome is precisely the reduced
spectrum's total mass. Every same-law length is a multiple of it. -/
theorem shortest_same_law_length (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L) :
    (∃ D : DNAGenome, D.len = S.len / spectrumGcd (readCount S L) ∧
      readLaw D L = readLaw S L) ∧
    ∀ D : DNAGenome, readLaw D L = readLaw S L →
      S.len / spectrumGcd (readCount S L) ∣ D.len := by
  let g := spectrumGcd (readCount S L)
  have hg0 : 0 < g := gcd_pos S L
  have hsum : ∑ w : DNARead L, readCount S L w = S.len := by
    rw [readCount_eq_spec]
    exact spec_sum_total S.len_pos S.sym
  constructor
  · by_cases hg : g = 1
    · exact ⟨S,by change S.len = S.len / g; rw [hg,Nat.div_one],rfl⟩
    · obtain ⟨D,hD,_,hLaw⟩ := divided_genome S L hL (by omega)
      exact ⟨D,hD,hLaw⟩
  · intro D h
    let c0 := fun w : DNARead L => readCount S L w / g
    have hscale (w : DNARead L) : readCount S L w = g * c0 w :=
      (Nat.mul_div_cancel' ((dvd_spectrumGcd_iff _).mp dvd_rfl w)).symm
    have hgcd : IsGcdOne c0 := by
      have he : spectrumGcd c0 = 1 := by
        have he := PrimitiveFibreCount.ray_gcd (readCount S L) S.len_pos hsum 1
        rw [show SpectrumBEST.rayCapacity (readCount S L) 1 = c0 by funext w; simp [SpectrumBEST.rayCapacity,c0,g]] at he
        exact he
      intro k hk
      exact Nat.dvd_one.mp (he ▸ (dvd_spectrumGcd_iff _).mpr hk)
    obtain ⟨k,_,hk,_⟩ := ScalarPrimitive.spectrum_on_ray S.len_pos D.len_pos hg0
      c0 (readCount S L) (readCount D L) hscale hsum
      (fun w => (law_cross_mul S D L h w).symm) hgcd
    exact ⟨k,by rw [hk,Nat.mul_comm]⟩

/-- At any ceiling including the truth, identifiability has a concrete
three-part test. The same-length fibre and the gcd control different
obstructions; doubling supplies the strict upper endpoint. -/
theorem bounded_identifiable_iff (S : DNAGenome) (L B : ℕ) (hL : 2 ≤ L)
    (hG : S.len ≤ B) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      spectrumFibreCard S L = 1 ∧ spectrumGcd (readCount S L) = 1 ∧ B < 2*S.len := by
  constructor
  · intro h
    have hf : spectrumFibreCard S L = 1 :=
      (KnownLengthIdentifiability.fibre_one_iff_law S L).mpr
        (fun D hlen hlaw => h D (hlen ▸ hG) hlaw)
    have hg : spectrumGcd (readCount S L) = 1 := by
      by_contra hn
      have hp := gcd_pos S L
      obtain ⟨D,_,hlt,hlaw⟩ := divided_genome S L hL (by omega)
      obtain ⟨he,_⟩ := h D (hlt.le.trans hG) hlaw
      omega
    have hb : B < 2*S.len := by
      by_contra! hh
      obtain ⟨D,hlen,hlaw⟩ := OneSidedP2LengthWindow.exists_double_twin S L
      obtain ⟨he,_⟩ := h D (hlen ▸ hh) hlaw.symm
      have hpos := S.len_pos
      omega
    exact ⟨hf,hg,hb⟩
  · rintro ⟨hf,hg,hb⟩ D hd hlaw
    obtain ⟨k,hk⟩ := gcd_one_length_divides S D L hg hlaw
    have hs := S.len_pos
    have hpos := D.len_pos
    have hk1 : k = 1 := by
      by_contra hn
      have hk2 : 2 ≤ k := by by_contra! hh; interval_cases k <;> simp_all
      nlinarith
    apply (KnownLengthIdentifiability.fibre_one_iff_law S L).mp hf D
    · simpa [hk1] using hk
    · exact hlaw

theorem shortest_unique_iff (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L) :
    (∀ D : DNAGenome, D.len ≤ S.len → readLaw D L = readLaw S L → IsRotation D S) ↔
      spectrumFibreCard S L = 1 ∧ spectrumGcd (readCount S L) = 1 := by
  rw [bounded_identifiable_iff S L S.len hL le_rfl]
  have hp := S.len_pos
  simp [show S.len < 2*S.len by omega]

#print axioms shortest_same_law_length
#print axioms bounded_identifiable_iff
#print axioms shortest_unique_iff

/-- Primitivity and gcd one coincide inside a singleton spectrum fibre.
No repeat or bridging condition is needed. -/
theorem gcd_one_iff_primitive_of_singleton (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hf : spectrumFibreCard S L = 1) :
    spectrumGcd (readCount S L) = 1 ↔ S.IsPrimitive := by
  constructor
  · intro hg
    apply primitive_of_spectrumGcd_one S.len_pos S.sym (L:=L)
    rwa [← readCount_eq_spec]
  · intro hp
    have h := gcd_one_of_primitive_P2_words (fun {_} _ => True)
      S.len_pos S.sym (by omega : 1 < L) hp trivial
      (fun D _ hspec => by
        let E : DNAGenome := ⟨S.len,S.len_pos,D⟩
        have hc : readCount E L = readCount S L := by
          rw [readCount_eq_spec,readCount_eq_spec]
          exact hspec.symm
        obtain ⟨_,hr⟩ := (KnownLengthIdentifiability.fibre_one_iff S L).mp hf E rfl hc
        exact hr)
    exact h (spectrumGcd (readCount S L)) (fun w => by
      rw [← readCount_eq_spec]
      exact (dvd_spectrumGcd_iff _).mp dvd_rfl w)

/-- A singleton fibre and a primitive truth are the same condition
as a singleton fibre and gcd-one spectrum. -/
theorem singleton_gcd_iff_primitive (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L) :
    (spectrumFibreCard S L = 1 ∧ spectrumGcd (readCount S L) = 1) ↔
      (spectrumFibreCard S L = 1 ∧ S.IsPrimitive) := by
  constructor
  · rintro ⟨hf,hg⟩
    exact ⟨hf,(gcd_one_iff_primitive_of_singleton S L hL hf).mp hg⟩
  · rintro ⟨hf,hp⟩
    exact ⟨hf,(gcd_one_iff_primitive_of_singleton S L hL hf).mpr hp⟩

theorem bounded_identifiable_iff_primitive (S : DNAGenome) (L B : ℕ)
    (hL : 2 ≤ L) (hG : S.len ≤ B) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      spectrumFibreCard S L = 1 ∧ S.IsPrimitive ∧ B < 2*S.len := by
  rw [bounded_identifiable_iff S L B hL hG, ← and_assoc, ← and_assoc,
    singleton_gcd_iff_primitive S L hL]

#print axioms gcd_one_iff_primitive_of_singleton
#print axioms bounded_identifiable_iff_primitive

end AssemblyP1.StructuralLengthIdentifiability

