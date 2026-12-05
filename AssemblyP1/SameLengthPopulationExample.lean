import AssemblyP1.PublicReadModel

/-!
# Same-length population ambiguity in the introductory example

The paper's AACAG and AAGAC are primitive, nonrotational and have
identical circular 2-read laws. The literal triple occurrence of A
makes complete-support historical bridging impossible at L = 2.
The finite checks below are kernel-reduced, with no trusted evaluator.
-/
namespace AssemblyP1.SameLengthPopulationExample
open SourceFaithfulIs ResearchQuestions ResearchPopulation ExactReadLikelihood
open PublicReadModel

/-- AACAG, with A=0, C=1, G=2. -/
def truth : DNAGenome := ⟨5, by decide, ![0,0,1,0,2]⟩

/-- AAGAC. -/
def alternative : DNAGenome := ⟨5, by decide, ![0,0,2,0,1]⟩

private theorem prime_length_primitive (S : DNAGenome) (hlen : S.len = 5)
    (hnc : ∃ i j : Fin S.len, S.sym i ≠ S.sym j) : S.IsPrimitive := by
  rintro ⟨H,hH,U,q,hq,heq,hperiod⟩
  have hdvd : H ∣ 5 := ⟨q, by omega⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h | h
  · subst H
    obtain ⟨i,j,hij⟩ := hnc
    apply hij
    rw [hperiod i, hperiod j]
    congr 1
    apply Fin.ext
    change i.val % 1 = j.val % 1
    simp only [Nat.mod_one]
  · subst H
    omega

theorem truth_primitive : truth.IsPrimitive :=
  prime_length_primitive truth rfl ⟨⟨0,by decide⟩,⟨2,by decide⟩,by decide⟩

theorem alternative_primitive : alternative.IsPrimitive :=
  prime_length_primitive alternative rfl ⟨⟨0,by decide⟩,⟨2,by decide⟩,by decide⟩

theorem same_read_counts : ∀ w : DNARead 2,
    readCount truth 2 w = readCount alternative 2 w := by decide

theorem same_read_law : readLaw truth 2 = readLaw alternative 2 := by
  funext w
  change FiniteReadRecoveryGenome.circularReadPMF truth 2 w =
    FiniteReadRecoveryGenome.circularReadPMF alternative 2 w
  rw [← readMass_eq_circularReadPMF, ← readMass_eq_circularReadPMF]
  simp only [readMass, same_read_counts]
  rfl

theorem not_rotation : ¬ IsRotation alternative truth := by
  rintro ⟨hlen,k,hrot⟩
  have hcheck : ∀ k' : Fin 5, ∃ i : Fin 5,
      (![0,0,2,0,1] : Fin 5 → DNA) ⟨(i.val + k'.val) % 5, Nat.mod_lt _ (by decide : 0 < 5)⟩ ≠
        (![0,0,1,0,2] : Fin 5 → DNA) i := by decide
  obtain ⟨i,hi⟩ := hcheck ⟨k%5, Nat.mod_lt _ (by decide)⟩
  apply hi
  have h := hrot i
  change alternative.sym ⟨(i.val+k)%5,Nat.mod_lt _ (by decide : 0 < 5)⟩ = truth.sym i at h
  change alternative.sym ⟨(i.val+k%5)%5,Nat.mod_lt _ (by decide : 0 < 5)⟩ = truth.sym i
  simpa only [Nat.add_mod_mod] using h

theorem not_bridged (R : Population truth 2) : ¬ R.HistoricallyBridged := by
  intro h
  have htri : HistoricalCovers.IsTripleOccurrence truth 1
      ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨3,by decide⟩ := by decide
  have hb := (h.2.1 ⟨1,by decide⟩ ⟨0,by decide⟩
    ⟨1,by decide⟩ ⟨3,by decide⟩ htri).1
  obtain ⟨_,_,d,hd,_⟩ := hb
  change d.val+1+1 < 2 at hd
  omega

end AssemblyP1.SameLengthPopulationExample
