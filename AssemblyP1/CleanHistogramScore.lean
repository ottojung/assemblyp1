import AssemblyP1.CleanCertifiedScore

/-! Sparse histogram score: no traversal of the full DNA read universe.
The index type can be the dictionary's consecutive integer IDs. The
histogram is constructed once, not once per candidate. -/
namespace AssemblyP1.CleanHistogramScore
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanCertifiedScore
open CleanScoreFixed CleanLogPrecision
open scoped BigOperators

variable {X : Type} [DecidableEq X]

def multiplicity {m : ℕ} (ids : Fin m → X) (x : X) : ℕ :=
  (Finset.univ.filter (fun i => ids i=x)).card

theorem grouped_sum {m : ℕ} (ids : Fin m → X) (E : Finset X)
    (hE : ∀ i,ids i∈E) (f : X → ℤ) :
    ∑ i, f (ids i) = ∑ x ∈ E, (multiplicity ids x:ℤ)*f x := by
  classical
  rw [←Finset.sum_fiberwise_of_maps_to (g := ids) (t := E)
    (fun i _ => hE i) (fun i => f (ids i))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [show (∑ i ∈ Finset.univ.filter (fun i => ids i=x), f (ids i)) =
      ∑ _i ∈ Finset.univ.filter (fun i => ids i=x), f x from
    Finset.sum_congr rfl (fun i hi => congrArg f (Finset.mem_filter.mp hi).2)]
  simp [multiplicity,Finset.sum_const]

def vectorScore (L n h : ℕ) (E : Finset X) (obs cnt : X → ℕ) : ℤ :=
  approxScore E obs cnt (fun j => logTable (n+L) j) (n-2*(n/3)) h 0

/-- A positive holdout law is exactly the absence of a positive histogram
entry with zero candidate multiplicity. The candidate's support can be
smaller than the shared dictionary. -/
theorem positive_iff {L m : ℕ} (D : DNAGenome) (z : Fin m → DNARead L)
    (ids : Fin m → X) (E : Finset X) (hE : ∀ i,ids i∈E)
    (cnt : X → ℕ) (hcnt : ∀ i,cnt (ids i)=readCount D L (z i)) :
    tupleLikelihood (circularReadPMF D L) m z≠0 ↔
      ∀ x∈E,0 < multiplicity ids x → 0 < cnt x := by
  classical
  unfold tupleLikelihood
  rw [Finset.prod_ne_zero_iff]
  have hp (i : Fin m) : circularReadPMF D L (z i)≠0 ↔ 0 < cnt (ids i) := by
    rw [circularReadPMF_eq_count]
    change (readCount D L (z i):ℝ)/D.len≠0 ↔ _
    rw [←hcnt i]
    have hd : (D.len:ℝ)≠0 := by exact_mod_cast D.len_pos.ne'
    rw [div_ne_zero_iff]
    constructor
    · intro h
      exact Nat.pos_of_ne_zero (by exact_mod_cast h.1)
    · intro h
      exact ⟨by exact_mod_cast h.ne',hd⟩
  constructor
  · intro h x hx hm
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hm
    have he := (Finset.mem_filter.mp hi).2
    rw [←he]
    exact (hp i).mp (h i (Finset.mem_univ _))
  · intro h i _
    apply (hp i).mpr
    apply h _ (hE i)
    apply Finset.card_pos.mpr
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

/-- Aggregated scoring agrees exactly (including the penalty) with the
integer score already certified in the statistical theorem. No logarithm
is recomputed for each individual observed read. -/
theorem vectorScore_eq (L n : ℕ) (D : DNAGenome)
    (z : Fin (n-2*(n/3)) → DNARead L)
    (ids : Fin (n-2*(n/3)) → X) (E : Finset X) (hE : ∀ i,ids i∈E)
    (cnt : X → ℕ) (hcnt : ∀ i,cnt (ids i)=readCount D L (z i)) :
    vectorScore L n D.len E (multiplicity ids) cnt=intScore L n D z := by
  classical
  unfold vectorScore intScore approxScore
  have h := grouped_sum ids E hE (fun x => (logTable (n+L) (cnt x):ℤ))
  simp only [Nat.cast_one,one_mul]
  simp_rw [hcnt] at h
  rw [h]

/-- Executable sparse score over consecutive dictionary IDs. Reject
zero-count entries only when they are actually observed. -/
def optionScore (_L n h : ℕ) (obs cnt : Array ℕ) (logs : Array ℕ) : Option ℤ :=
  if obs.size≠cnt.size then none
  else
    let r := (List.range obs.size).foldl (fun (s : Option ℤ) i =>
      match s with
      | none => none
      | some a =>
        if obs[i]! = 0 then some a
        else if cnt[i]! = 0 then none
        else some (a+((obs[i]! : ℕ):ℤ)*((logs[cnt[i]!]! : ℕ):ℤ))) (some 0)
    r.map (fun a => a-(n-2*(n/3):ℕ)*((logs[h]! : ℕ):ℤ)-6*h*((logs[2]! : ℕ):ℤ))

#print axioms grouped_sum
#print axioms positive_iff
#print axioms vectorScore_eq
end AssemblyP1.CleanHistogramScore
