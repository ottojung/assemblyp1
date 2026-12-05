import AssemblyP1.KnownLengthIdentifiability

/-! An infinite family of primitive, identifiable, historically unbridgeable
genomes A^m C, at every read length 2 ≤ L ≤ m-1. -/
namespace AssemblyP1.UnbridgeableIdentifiability
open SourceFaithfulIs ResearchQuestions ResearchPopulation ExactReadLikelihood
open PublicReadModel KnownLengthIdentifiability GenomeSpectrumFibre
open scoped Classical BigOperators

/-- A circular genome with m copies of A followed by a single C. -/
def runGenome (m : ℕ) : DNAGenome :=
  ⟨m+1, Nat.succ_pos m, fun i => if i.val = m then 1 else 0⟩

/-- The first-base marginal of the complete read spectrum is the
mononucleotide count. This holds for every positive read length. -/
theorem marginal_count (D : DNAGenome) (L : ℕ) (hL : 0 < L) (a : DNA) :
    (∑ w : DNARead L, if w ⟨0,hL⟩ = a then readCount D L w else 0) =
      (Finset.univ.filter (fun i : Fin D.len => D.sym i = a)).card := by
  classical
  unfold readCount
  simp only [Finset.card_filter]
  rw [show (∑ w : DNARead L, if w ⟨0,hL⟩ = a then
        ∑ i : Fin D.len, if D.window L i = w then 1 else 0 else 0) =
      ∑ w : DNARead L, ∑ i : Fin D.len,
        if D.window L i = w then (if w ⟨0,hL⟩ = a then 1 else 0) else 0 by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : w ⟨0,hL⟩ = a <;> simp [hw]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq]
  simp [Genome.window,Genome.cycl,Nat.mod_eq_of_lt i.isLt]

theorem symbol_count_eq_of_spectrum (S D : DNAGenome) (L : ℕ) (hL : 0 < L)
    (h : readCount D L = readCount S L) (a : DNA) :
    (Finset.univ.filter (fun i : Fin D.len => D.sym i = a)).card =
      (Finset.univ.filter (fun i : Fin S.len => S.sym i = a)).card := by
  rw [← marginal_count D L hL a,← marginal_count S L hL a,h]

/-- Exactly one C occurs. -/
theorem run_count_C (m : ℕ) :
    (Finset.univ.filter (fun i : Fin (runGenome m).len => (runGenome m).sym i = 1)).card = 1 := by
  classical
  have h : (Finset.univ.filter (fun i : Fin (runGenome m).len => (runGenome m).sym i = 1)) =
      {⟨m,Nat.lt_succ_self m⟩} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    change (if i.val = m then (1:DNA) else 0) = 1 ↔ i = ⟨m,Nat.lt_succ_self m⟩
    constructor
    · intro h
      apply Fin.ext
      split_ifs at h with h'
      · exact h'
      · contradiction
    · intro h
      have hh := congrArg Fin.val h
      change i.val = m at hh
      simp [hh]
  rw [h,Finset.card_singleton]

/-- No G or T occur. -/
theorem run_count_other (m : ℕ) (a : DNA) (hA : a ≠ 0) (hC : a ≠ 1) :
    (Finset.univ.filter (fun i : Fin (runGenome m).len => (runGenome m).sym i = a)).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
  change ¬ (if i.val = m then (1:DNA) else 0) = a
  split_ifs
  · exact Ne.symm hC
  · exact Ne.symm hA

/-- Any same-length genome with the same spectrum is a rotation, since
the spectrum determines the unique C and the absence of G and T. -/
theorem equal_spectrum_rotation_positive (m L : ℕ) (hL : 0 < L) (D : DNAGenome)
    (hlen : D.len = (runGenome m).len) (h : readCount D L = readCount (runGenome m) L) :
    IsRotation D (runGenome m) := by
  classical
  rcases D with ⟨G,hG,d⟩
  change G = m+1 at hlen
  subst G
  let D : DNAGenome := ⟨m+1,hG,d⟩
  have hc := symbol_count_eq_of_spectrum (runGenome m) D L hL h (1:DNA)
  rw [run_count_C] at hc
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  have hc_iff (i : Fin (m+1)) : d i = 1 ↔ i = j := by
    have hh := Finset.ext_iff.mp hj i
    simpa [D] using hh
  have hall (i : Fin (m+1)) : d i = 0 ∨ d i = 1 := by
    by_contra! hn
    have hz := (symbol_count_eq_of_spectrum (runGenome m) D L hL h (d i)).trans
      (run_count_other m (d i) hn.1 hn.2)
    have hp : 0 < (Finset.univ.filter (fun j : Fin D.len => D.sym j = d i)).card := by
      apply Finset.card_pos.mpr
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    omega
  refine ⟨rfl,j.val+1,?_⟩
  intro i
  change d ⟨(i.val+(j.val+1))%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ =
    if i.val = m then 1 else 0
  let x : Fin (m+1) := ⟨(i.val+(j.val+1))%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩
  change d x = _
  have hiLt : i.val < m+1 := i.isLt
  have hjLt : j.val < m+1 := j.isLt
  have hx : x = j ↔ i.val = m := by
    constructor
    · intro he
      have he' := congrArg Fin.val he
      change (i.val+(j.val+1))%(m+1) = j.val at he'
      by_cases hlt : i.val + (j.val+1) < m+1
      · rw [Nat.mod_eq_of_lt hlt] at he'
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ i.val + (j.val+1)),Nat.mod_eq_of_lt (by omega : i.val + (j.val+1) - (m+1) < m+1)] at he'
        omega
    · intro hi
      apply Fin.ext
      change (i.val+(j.val+1))%(m+1) = j.val
      rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ i.val + (j.val+1)),Nat.mod_eq_of_lt (by omega : i.val + (j.val+1) - (m+1) < m+1)]
      omega
  split_ifs with hi
  · exact (hc_iff x).mpr (hx.mpr hi)
  · rcases hall x with ha | hc
    · exact ha
    · exact False.elim (hi (hx.mp ((hc_iff x).mp hc)))

theorem fibre_one_positive (m L : ℕ) (hL : 0 < L) :
    spectrumFibreCard (runGenome m) L = 1 :=
  (fibre_one_iff (runGenome m) L).mpr (equal_spectrum_rotation_positive m L hL)

theorem equal_spectrum_rotation (m : ℕ) (D : DNAGenome)
    (hlen : D.len = (runGenome m).len) (h : readCount D 2 = readCount (runGenome m) 2) :
    IsRotation D (runGenome m) :=
  equal_spectrum_rotation_positive m 2 (by decide) D hlen h

theorem fibre_one (m : ℕ) : spectrumFibreCard (runGenome m) 2 = 1 :=
  fibre_one_positive m 2 (by decide)

/-- The single C makes the genome primitive. -/
theorem run_primitive (m : ℕ) : (runGenome m).IsPrimitive := by
  rintro ⟨H,hH,U,q,hq,heq,hperiod⟩
  change H*q = m+1 at heq
  have hm : H ≤ m := by nlinarith
  have h1 := hperiod ⟨m,by change m < m+1; omega⟩
  have h2 := hperiod ⟨m-H,by change m-H < m+1; omega⟩
  change (if m = m then (1:DNA) else 0) =
    U ⟨m%H,Nat.mod_lt _ hH⟩ at h1
  change (if m-H = m then (1:DNA) else 0) =
    U ⟨(m-H)%H,Nat.mod_lt _ hH⟩ at h2
  rw [ite_eq_left rfl] at h1
  rw [ite_eq_right (by omega : m-H ≠ m)] at h2
  have hidx : (⟨m%H,Nat.mod_lt _ hH⟩ : Fin H) = ⟨(m-H)%H,Nat.mod_lt _ hH⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_sub_mod hm
  rw [hidx,← h2] at h1
  exact (by decide : (1:DNA) ≠ 0) h1

/-- The run contains a maximal triple of any positive length e
that fits in three distinct starts. The first, second and last
copies have unequal flanks on both sides. -/
theorem maximal_triple_length (m e : ℕ) (he : 0 < e) (hm : e+2 ≤ m) :
    ∃ a b c : Fin (runGenome m).len, (runGenome m).IsTripleRepeat e a b c := by
  let a : Fin (runGenome m).len := ⟨0,by change 0 < m+1; omega⟩
  let b : Fin (runGenome m).len := ⟨1,by change 1 < m+1; omega⟩
  let c : Fin (runGenome m).len := ⟨m-e,by change m-e < m+1; omega⟩
  have hw (i : Fin (runGenome m).len) (hi : i.val+e ≤ m) (k : Fin e) :
      (runGenome m).window e i k = 0 := by
    have hk := k.isLt
    change (if (i.val+k.val)%(m+1) = m then (1:DNA) else 0) = 0
    rw [Nat.mod_eq_of_lt (by omega : i.val+k.val < m+1),ite_eq_right (by omega : i.val+k.val ≠ m)]
  refine ⟨a,b,c,he,by change e < m+1; omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [a,b,Fin.ext_iff]
  · intro h
    have hv := congrArg Fin.val h
    dsimp [a,c] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    dsimp [b,c] at hv
    omega
  · intro k; rw [hw a (by dsimp [a]; omega),hw b (by dsimp [b]; omega)]
  · intro k; rw [hw a (by dsimp [a]; omega),hw c (by dsimp [c]; omega)]
  · intro k; rw [hw b (by dsimp [b]; omega),hw c (by dsimp [c]; omega)]
  · intro h
    have hh := h.1
    change (if (0+(m+1)-1)%(m+1) = m then (1:DNA) else 0) =
      (if (1+(m+1)-1)%(m+1) = m then (1:DNA) else 0) at hh
    rw [show 0+(m+1)-1 = m by omega,Nat.mod_eq_of_lt (Nat.lt_succ_self m),
      show 1+(m+1)-1 = m+1 by omega,Nat.mod_self] at hh
    simp [show 0 ≠ m by omega] at hh
  · intro h
    have hh := h.2
    change (if (1+e)%(m+1) = m then (1:DNA) else 0) =
      (if (m-e+e)%(m+1) = m then (1:DNA) else 0) at hh
    rw [show m-e+e = m by omega,Nat.mod_eq_of_lt (Nat.lt_succ_self m),
      Nat.mod_eq_of_lt (by omega : 1+e < m+1)] at hh
    simp [show 1+e ≠ m by omega] at hh

theorem maximal_triple (m : ℕ) (hm : 3 ≤ m) :
    ∃ a b c : Fin (runGenome m).len, (runGenome m).IsTripleRepeat 1 a b c :=
  maximal_triple_length m 1 (by decide) hm

/-- Length-(L-1) triple copies cannot be bridged by length-L reads. -/
theorem not_bridged_length (m L : ℕ) (hL : 2 ≤ L) (hm : L+1 ≤ m)
    (R : Population (runGenome m) L) : ¬ R.HistoricallyBridged := by
  intro h
  obtain ⟨a,b,c,htri⟩ := maximal_triple_length m (L-1) (by omega) (by omega)
  have hb := (h.2.1 ⟨L-1,by change L-1 < m+1; omega⟩ a b c
    (HistoricalCovers.IsTripleOccurrence.of_isTripleRepeat htri)).1
  obtain ⟨_,_,d,hd,_⟩ := hb
  change d.val+(L-1)+1 < L at hd
  omega

theorem sample_not_bridged_length (m L : ℕ) (hL : 2 ≤ L) (hm : L+1 ≤ m)
    (R : ReadSample (runGenome m) L) : ¬ R.HistoricallyBridged := by
  intro h
  obtain ⟨a,b,c,htri⟩ := maximal_triple_length m (L-1) (by omega) (by omega)
  have hb := (h.2.1 ⟨L-1,by change L-1 < m+1; omega⟩ a b c
    (HistoricalCovers.IsTripleOccurrence.of_isTripleRepeat htri)).1
  obtain ⟨_,_,d,hd,_⟩ := hb
  change d.val+(L-1)+1 < L at hd
  omega

theorem unbridged_strict_ML_length (m L : ℕ) (hL : 2 ≤ L) (hm : L+1 ≤ m) :
    ∃ R : ReadSample (runGenome m) L,
      ¬ R.HistoricallyBridged ∧
      ∀ D : DNAGenome, D.len = (runGenome m).len →
        R.likelihood D < R.likelihood (runGenome m) ∨ IsRotation D (runGenome m) := by
  let R : ReadSample (runGenome m) L := ⟨m+1,id,Nat.succ_pos m⟩
  refine ⟨R,sample_not_bridged_length m L hL hm R,?_⟩
  exact full_start_sample_success (runGenome m) L (fibre_one_positive m L (by omega))

/-- A literal triple occurrence of A of length one cannot be bridged by
reads of length two, even when all starts are available. -/
theorem not_bridged (m : ℕ) (hm : 3 ≤ m) (R : Population (runGenome m) 2) :
    ¬ R.HistoricallyBridged :=
  not_bridged_length m 2 (by decide) hm R

/-- No finite realization can bridge this repeat either. -/
theorem sample_not_bridged (m : ℕ) (hm : 3 ≤ m) (R : ReadSample (runGenome m) 2) :
    ¬ R.HistoricallyBridged :=
  sample_not_bridged_length m 2 (by decide) hm R

/-- The length-two specialization of the full-start finite witness. -/
theorem unbridged_strict_ML (m : ℕ) (hm : 3 ≤ m) :
    ∃ R : ReadSample (runGenome m) 2,
      ¬ R.HistoricallyBridged ∧
      ∀ D : DNAGenome, D.len = (runGenome m).len →
        R.likelihood D < R.likelihood (runGenome m) ∨ IsRotation D (runGenome m) :=
  unbridged_strict_ML_length m 2 (by decide) hm

end AssemblyP1.UnbridgeableIdentifiability
