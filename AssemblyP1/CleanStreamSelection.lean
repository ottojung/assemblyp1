import AssemblyP1.CleanArgmax

/-! Streaming score maximization. Unlike the mathematical choice-based
argmax, this implementation stores one scored candidate and uses only
integer comparisons; zero-likelihood candidates are represented by none. -/
namespace AssemblyP1.CleanStreamSelection
open Finset SourceFaithfulIs ResearchQuestions FiniteReadRecovery
open FiniteReadRecoveryGenome CleanCandidateKeys
open scoped Classical BigOperators

variable {X : Type*}

def pick (a : Option (X × ℤ)) (b : X × ℤ) : Option (X × ℤ) :=
  match a with
  | none => some b
  | some p => if p.2 < b.2 then some b else some p

def step (score : X → Option ℤ) (a : Option (X × ℤ)) (b : X) : Option (X × ℤ) :=
  match score b with
  | none => a
  | some z => pick a (b,z)

def scan (score : X → Option ℤ) (xs : List X) : Option (X × ℤ) :=
  xs.foldl (step score) none

def Valid (score : X → Option ℤ) (xs : List X) (a : Option (X × ℤ)) : Prop :=
  match a with
  | none => ∀ x∈xs,score x=none
  | some (x,z) => x∈xs ∧ score x=some z ∧
      ∀ y∈xs,∀ q : ℤ,score y=some q → q≤z

theorem step_valid (score : X → Option ℤ) (xs : List X) (a : Option (X × ℤ)) (b : X)
    (h : Valid score xs a) : Valid score (b::xs) (step score a b) := by
  cases hs : score b with
  | none =>
    simp only [step,hs]
    cases a with
    | none =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hs
      · exact h x hx
    | some p =>
      obtain ⟨x,z⟩ := p
      rcases h with ⟨hx,hz,hm⟩
      refine ⟨List.mem_cons_of_mem _ hx,hz,?_⟩
      intro y hy q hq
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [hs] at hq
        contradiction
      · exact hm y hy q hq
  | some q =>
    simp only [step,hs]
    cases a with
    | none =>
      change Valid score (b::xs) (some (b,q))
      refine ⟨List.mem_cons_self,hs,?_⟩
      intro y hy z hz
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [hs] at hz
        exact le_of_eq (Option.some.inj hz).symm
      · rw [h y hy] at hz
        contradiction
    | some p =>
      obtain ⟨x,z⟩ := p
      rcases h with ⟨hx,hz,hm⟩
      change Valid score (b::xs) (if z<q then some (b,q) else some (x,z))
      split_ifs with hlt
      · refine ⟨List.mem_cons_self,hs,?_⟩
        intro y hy k hk
        rcases List.mem_cons.mp hy with rfl|hy
        · rw [hs] at hk
          exact le_of_eq (Option.some.inj hk).symm
        · exact (hm y hy k hk).trans hlt.le
      · refine ⟨List.mem_cons_of_mem _ hx,hz,?_⟩
        intro y hy k hk
        rcases List.mem_cons.mp hy with rfl|hy
        · rw [hs] at hk
          have he := Option.some.inj hk
          omega
        · exact hm y hy k hk

theorem fold_valid (score : X → Option ℤ) (xs seen : List X) (a : Option (X × ℤ))
    (h : Valid score seen a) :
    Valid score (xs.reverse++seen) (xs.foldl (step score) a) := by
  induction xs generalizing seen a with
  | nil => simpa using h
  | cons x xs ih =>
    have hstep := step_valid score seen a x h
    have hrec := ih (x::seen) (step score a x) hstep
    simpa [List.reverse_cons,List.append_assoc] using hrec

theorem valid_perm (score : X → Option ℤ) (xs ys : List X)
    (hmem : ∀ x,x∈xs ↔ x∈ys) (a : Option (X × ℤ)) :
    Valid score xs a → Valid score ys a := by
  cases a with
  | none =>
    intro h x hx
    exact h x ((hmem x).mpr hx)
  | some p =>
    obtain ⟨x,z⟩ := p
    rintro ⟨hx,hz,hm⟩
    exact ⟨(hmem x).mp hx,hz,fun y hy q hq => hm y ((hmem y).mpr hy) q hq⟩

theorem scan_valid (score : X → Option ℤ) (xs : List X) :
    Valid score xs (scan score xs) := by
  have h0 : Valid score [] none := by simp [Valid]
  have h := fold_valid score xs [] none h0
  unfold scan
  exact valid_perm score (xs.reverse++[]) xs (by simp) _ h

def selected (score : X → Option ℤ) (xs : List X) (fallback : X) : X :=
  match scan score xs with
  | none => fallback
  | some (x,_) => x

/-- If any candidate has a score, the selected candidate is one of the
actual candidates and attains a score at least as large. -/
theorem selected_valid (score : X → Option ℤ) (xs : List X) (fallback T : X)
    (hT : T∈xs) (q : ℤ) (hq : score T=some q) :
    ∃ z, selected score xs fallback∈xs ∧
      score (selected score xs fallback)=some z ∧ q≤z := by
  have h := scan_valid score xs
  unfold selected
  cases he : scan score xs with
  | none =>
    rw [he] at h
    have hnone := h T hT
    rw [hq] at hnone
    contradiction
  | some p =>
    rw [he] at h
    obtain ⟨x,z⟩ := p
    exact ⟨z,h.1,h.2.1,h.2.2 T hT q hq⟩

/-- Number of candidate-score evaluations in the fused fold, not merely
the number of successful candidates. The per-candidate budget pays all
attempts including none and rejected scores. -/
def scanCost (xs : List X) (per : ℕ) : ℕ := xs.length * per

theorem scanCost_cons (xs : List X) (x : X) (per : ℕ) :
    scanCost (x::xs) per = per+scanCost xs per := by
  unfold scanCost
  simp
  ring

theorem scanCost_le (xs : List X) (per cap : ℕ) (h : xs.length≤cap) :
    scanCost xs per≤cap*per := Nat.mul_le_mul_right per h

#print axioms scan_valid
#print axioms selected_valid
#print axioms scanCost_le
end AssemblyP1.CleanStreamSelection
