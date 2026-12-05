import AssemblyP1.DirectSpectrumRecovery
import AssemblyP1.BayesOptimalityCertificate

/-! Formal mathematical certificates used by the algorithmic complexity
section. These prove the clean reduction's circular/linear feasibility
equivalence and the exact likelihood connection. The external NP-hardness
theorem for equal-length binary superstring and machine-level complexity
bounds remain paper-level premises, not Lean axioms. -/
namespace AssemblyP1.AssemblyComplexityCertificate

open ResearchQuestions SourceFaithfulIs ExactReadLikelihood
open FiniteReadRecovery ResearchPopulation NoisyReadModel NoisyRecovery
open scoped Classical BigOperators

def BinaryWord {K : ℕ} (w : Fin K → DNA) : Prop :=
  ∀ i, w i = 0 ∨ w i = 1

def LinearContains {K L : ℕ} (g : Fin K → DNA) (w : DNARead L) : Prop :=
  ∃ i : ℕ, ∃ h : i+L ≤ K, ∀ j : Fin L, g ⟨i+j.val, by omega⟩ = w j

def CircleContains {N L : ℕ} [NeZero N] (g : Fin N → DNA) (w : DNARead L) : Prop :=
  ∃ t : Fin N, ∀ j : Fin L, g (t+(Fin.ofNat N j.val)) = w j

theorem circleContains_rotate {N L : ℕ} [NeZero N] (g : Fin N → DNA)
    (w : DNARead L) (a : Fin N) (h : CircleContains g w) :
    CircleContains (fun i => g (a+i)) w := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t-a,?_⟩
  intro j
  change g (a+((t-a)+(Fin.ofNat N j.val))) = w j
  rw [← add_assoc,add_comm a (t-a),sub_add_cancel]
  exact ht j

/-- A separator at the end of a linear word excludes circular binary
occurrences that would cross the cut. The target length is exactly K:
a shorter binary superstring can always be padded by binary symbols. -/
theorem marker_reduction (K L n : ℕ) (hL : 0 < L) (hKL : L ≤ K)
    (w : Fin n → DNARead L) (hw : ∀ i, BinaryWord (w i)) :
    (∃ g : Fin K → DNA, BinaryWord g ∧ ∀ i, LinearContains g (w i)) ↔
    (∃ g : Fin (K+L) → DNA,
      letI : NeZero (K+L) := ⟨by omega⟩
      CircleContains g (fun _ : Fin L => 3) ∧ ∀ i, CircleContains g (w i)) := by
  let : NeZero (K+L) := ⟨by omega⟩
  constructor
  · rintro ⟨g,_,hg⟩
    let c : Fin (K+L) → DNA := fun i => if hi : i.val<K then g ⟨i.val,hi⟩ else 3
    refine ⟨c,⟨(Fin.ofNat (K+L) K),?_⟩,?_⟩
    · intro j
      have ht : (↑((Fin.ofNat (K+L) K)+(Fin.ofNat (K+L) j.val)) : ℕ) = K+j.val := by
        rw [Fin.val_add,Fin.val_ofNat,Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (show K<K+L by omega),
          Nat.mod_eq_of_lt (show j.val<K+L by omega),
          Nat.mod_eq_of_lt (show K+j.val<K+L by omega)]
      change (if hi : (Fin.ofNat (K+L) K + Fin.ofNat (K+L) j.val).val<K then g ⟨_,hi⟩ else 3) = 3
      rw [dite_eq_right (by omega)]
    · intro i
      obtain ⟨t,ht,hi⟩ := hg i
      refine ⟨(Fin.ofNat (K+L) t),?_⟩
      intro j
      have hval : (↑((Fin.ofNat (K+L) t)+(Fin.ofNat (K+L) j.val)) : ℕ) = t+j.val := by
        rw [Fin.val_add,Fin.val_ofNat,Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (show t<K+L by omega),
          Nat.mod_eq_of_lt (show j.val<K+L by omega),
          Nat.mod_eq_of_lt (show t+j.val<K+L by omega)]
      change (if h : (Fin.ofNat (K+L) t + Fin.ofNat (K+L) j.val).val<K then g ⟨_,h⟩ else 3) = w i j
      rw [dite_eq_left (by omega)]
      convert hi j using 1
      apply congrArg g
      exact Fin.ext hval
  · rintro ⟨c,⟨s,hs⟩,hc⟩
    let a : Fin (K+L) := s+(Fin.ofNat (K+L) L)
    let c' : Fin (K+L) → DNA := fun i => c (a+i)
    have hmarker (i : Fin (K+L)) (hi : K ≤ i.val) : c' i = 3 := by
      let j : Fin L := ⟨i.val-K,by omega⟩
      have hie : i = (Fin.ofNat (K+L) K)+(Fin.ofNat (K+L) j.val) := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_ofNat,Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (show K<K+L by omega),
          Nat.mod_eq_of_lt (show j.val<K+L by omega),
          Nat.mod_eq_of_lt (show K+j.val<K+L by omega)]
        dsimp [j]
        omega
      have hsum : (Fin.ofNat (K+L) L)+(Fin.ofNat (K+L) K)=0 := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_ofNat,Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (show L<K+L by omega),Nat.mod_eq_of_lt (show K<K+L by omega),Nat.add_comm,Nat.mod_self]
        rfl
      unfold c' a
      rw [hie,← add_assoc,add_assoc s,hsum,add_zero]
      exact hs j
    let g : Fin K → DNA := fun i =>
      if c' ⟨i.val,by omega⟩ = 1 then 1 else 0
    refine ⟨g,?_ ,?_⟩
    · intro i
      unfold g
      split <;> simp
    · intro i
      obtain ⟨t,ht⟩ := circleContains_rotate c (w i) a (hc i)
      have htK : t.val<K := by
        by_contra! hn
        have hz := ht ⟨0,hL⟩
        simp at hz
        have hm := hmarker t hn
        change c' t = w i ⟨0,hL⟩ at hz
        rcases hw i ⟨0,hL⟩ with h | h <;> rw [hm,h] at hz <;> contradiction
      have hfit : t.val+L≤K := by
        by_contra! h
        let j : Fin L := ⟨K-t.val,by omega⟩
        have hval : (↑(t+(Fin.ofNat (K+L) j.val)) : ℕ) = K := by
          rw [Fin.val_add,Fin.val_ofNat]
          rw [Nat.mod_eq_of_lt (show j.val<K+L by omega),
            Nat.mod_eq_of_lt (show t.val+j.val<K+L by dsimp [j]; omega)]
          dsimp [j]
          omega
        have hm := hmarker (t+(Fin.ofNat (K+L) j.val)) (by omega)
        have he := ht j
        change c' (t+(Fin.ofNat (K+L) j.val)) = w i j at he
        rcases hw i j with h0 | h1
        · rw [hm,h0] at he; contradiction
        · rw [hm,h1] at he; contradiction
      refine ⟨t.val,hfit,?_⟩
      intro j
      have he : (t+(Fin.ofNat (K+L) j.val)) = ⟨t.val+j.val,by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (show j.val<K+L by omega),
          Nat.mod_eq_of_lt (show t.val+j.val<K+L by omega)]
      have hh := ht j
      change c' (t+(Fin.ofNat (K+L) j.val)) = w i j at hh
      rw [he] at hh
      dsimp [g]
      rw [hh]
      rcases hw i j with h0|h1
      · simp [h0]
      · simp [h1]

/-- Feasibility is precisely positive iid likelihood in the repository's
actual error-free circular model. -/
theorem positive_iid_iff_occurs (S : DNAGenome) (L n : ℕ)
    (r : Fin n → DNARead L) :
    0 < iidLikelihood S L n r ↔ ∀ i, ∃ t : Fin S.len, S.window L t = r i := by
  unfold iidLikelihood
  constructor
  · intro h i
    by_contra! he
    have hc : readCount S L (r i) = 0 := by
      unfold readCount
      have hz : (Finset.univ.filter (fun t : Fin S.len => S.window L t = r i)) = ∅ := by
        ext t
        simp [he t]
      rw [hz,Finset.card_empty]
    have hz : readMass S L (r i) = 0 := by simp [readMass,hc]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz] at h
    exact (lt_irrefl _ h)
  · intro h
    apply Finset.prod_pos
    intro i _
    obtain ⟨t,ht⟩ := h i
    have hc : 0 < readCount S L (r i) :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
    unfold readMass
    exact div_pos (by exact_mod_cast hc) (by exact_mod_cast S.len_pos)

/-- Fixed positive prior weights preserve every likelihood comparison. -/
theorem uniform_bayes_iff_ml {Θ X : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nonempty Θ] [Fintype X] (lik : Θ → X → ℝ) (d : X → Θ)
    (a : ℝ) (ha : 0<a) :
    BayesOptimalityCertificate.BayesOptimal (fun θ x => a*lik θ x) d ↔
      ∀ x θ, lik θ x ≤ lik (d x) x := by
  rw [BayesOptimalityCertificate.pointwiseMAP_iff_bayesOptimal]
  constructor
  · intro h x θ
    exact (mul_le_mul_iff_right₀ ha).mp (h x θ)
  · intro h x θ
    exact mul_le_mul_of_nonneg_left (h x θ) ha.le

/-- The abstract product gap used by the fixed-rate reduction. This is
the arithmetic implication, not the yet-unformalized block decoder. -/
theorem threshold_gap {n : ℕ} (_hn : 0<n) (u r : ℝ) (hu : 0<u)
    (_hr : 0≤r) (N h : ℕ) (_hN : 0<N)
    (hgap : r^(h+1) < (1/(N:ℝ))^n)
    (p : Fin n → ℝ) (hp : ∀ i, 0≤p i ∧ p i≤u)
    (j : Fin n) (hj : p j ≤ u*r^(h+1)) :
    (∏ i, p i) < (u/(N:ℝ))^n := by
  have hprod : (∏ i, p i) ≤ ∏ i : Fin n, if i=j then u*r^(h+1) else u := by
    apply Finset.prod_le_prod₀
    · exact fun i _ => (hp i).1
    · intro i _
      by_cases he : i=j
      · subst i; simpa using hj
      · simpa [he] using (hp i).2
  have he : (∏ i : Fin n, if i=j then u*r^(h+1) else u) = u^n*r^(h+1) := by
    simp_rw [show ∀ i : Fin n, (if i=j then u*r^(h+1) else u) =
      u*(if i=j then r^(h+1) else 1) from fun i => by split <;> simp_all]
    rw [Finset.prod_mul_distrib]
    simp
  rw [he] at hprod
  refine hprod.trans_lt ?_
  rw [div_pow]
  have hh := mul_lt_mul_of_pos_left hgap (pow_pos hu n)
  simpa [one_div,pow_succ,inv_pow,div_eq_mul_inv] using hh

#print axioms marker_reduction
#print axioms positive_iid_iff_occurs
#print axioms uniform_bayes_iff_ml
#print axioms threshold_gap
end AssemblyP1.AssemblyComplexityCertificate

