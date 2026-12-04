import AssemblyP1.OrientedRigidity

/-! The cyclic combinatorial step of historical support feasibility,
after contraction of doubled-edge paths. Each edge of the contracted
walk has a single occurrence, labels occur at most twice, and repeated
labels have noncrossing occurrence pairs. -/
namespace AssemblyP1.NoncrossingExcursion

open Finset OrientedRigidity

variable {V : Type} [DecidableEq V]

def next {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  ⟨(i.val+1)%(n+1), Nat.mod_lt _ (by omega)⟩

@[simp] theorem next_last (n : ℕ) : next (Fin.last n) = 0 := by
  apply Fin.ext
  simp [next]

theorem next_val {n : ℕ} (i : Fin (n+1)) (hi : i.val < n) :
    (next i).val = i.val+1 := Nat.mod_eq_of_lt (by omega)

def AtMostTwo {n : ℕ} (v : Fin (n+1) → V) : Prop :=
  ∀ i j k, v i = v j → v j = v k → i = j ∨ i = k ∨ j = k

def Noncrossing {n : ℕ} (v : Fin (n+1) → V) : Prop :=
  ∀ a b c d, a.val < b.val → b.val < c.val → c.val < d.val →
    v a = v c → v b ≠ v d

omit [DecidableEq V] in
/-- With a repeated label at zero and k, every label strictly between
these starts occurs only in that interval. -/
theorem interior_closed {n : ℕ} (v : Fin (n+1) → V)
    (htwo : AtMostTwo v) (hnc : Noncrossing v)
    (k : Fin (n+1)) (hk : 0 < k.val) (hvk : v 0 = v k)
    (i j : Fin (n+1)) (hi0 : 0 < i.val) (hik : i.val < k.val)
    (heq : v i = v j) : 0 < j.val ∧ j.val < k.val := by
  have hne0 : i ≠ (0 : Fin (n+1)) := by intro h; subst i; simp at hi0
  have hnek : i ≠ k := by intro h; subst i; omega
  have hkne : (0 : Fin (n+1)) ≠ k := by intro h; rw [← h] at hk; simp at hk
  have hj0 : j ≠ 0 := by
    intro h; subst j
    rcases htwo i 0 k heq hvk with h | h | h
    · exact hne0 h
    · exact hnek h
    · exact hkne h
  have hjk : j ≠ k := by
    intro h; subst j
    rcases htwo i k 0 heq hvk.symm with h | h | h
    · exact hnek h
    · exact hne0 h
    · exact hkne h.symm
  constructor
  · by_contra! h
    apply hj0
    apply Fin.ext
    simpa using h
  · by_contra! h
    have hjgt : k.val < j.val := by
      have hn : j.val ≠ k.val := fun he => hjk (Fin.ext he)
      omega
    exact hnc 0 i k j hi0 hik hjgt hvk heq

omit [DecidableEq V] in
/-- Reachability cannot enter a label interval if every selected edge
whose head is inside also has its tail inside. -/
theorem reachable_stays_outside {n : ℕ} (v : Fin (n+1) → V)
    (A : Finset (Fin (n+1))) (P : V → Prop)
    (hclosed : ∀ i ∈ A, P (v (next i)) → P (v i))
    {x y : V} (h : Reachable v (v ∘ next) A x y) (hx : ¬ P x) : ¬ P y := by
  induction h with
  | refl => exact hx
  | step e _ he ht hh ih =>
    intro hy
    apply ih
    rw [← ht]
    apply hclosed e he
    change v (next e) = _ at hh
    rw [hh]
    exact hy

/-- A nontrivial selected path out of x has a selected first edge. -/
theorem reachable_first {n : ℕ} (v : Fin (n+1) → V)
    (A : Finset (Fin (n+1))) {x y : V}
    (h : Reachable v (v ∘ next) A x y) (hne : x ≠ y) :
    ∃ i ∈ A, v i = x := by
  induction h with
  | refl => exact (hne rfl).elim
  | @step w z e hpred he ht hh ih =>
    by_cases heq : x = w
    · exact ⟨e,he,ht.trans heq.symm⟩
    · exact ih heq

/-- A selected proper nonempty edge set, cut immediately after a
selected edge and before an omitted one, has a missing run returning
to the same label. This is the purely combinatorial interval step of
the paper, with the contraction itself still an external obligation. -/
theorem omitted_run_returns {n : ℕ} (v : Fin (n+1) → V)
    (A : Finset (Fin (n+1))) (htwo : AtMostTwo v) (hnc : Noncrossing v)
    (hprev : Fin.last n ∈ A) (hzero : (0 : Fin (n+1)) ∉ A)
    (hreach : ∀ i ∈ A, ∀ j ∈ A,
      Reachable v (v ∘ next) A (v (next i)) (v j)) :
    ∃ k ∈ A, 0 < k.val ∧ v 0 = v k ∧
      ∀ i : Fin (n+1), i.val < k.val → i ∉ A := by
  classical
  have hfirst : ∃ k ∈ A, v k = v 0 := by
    by_cases he : v 0 = v (Fin.last n)
    · exact ⟨_,hprev,he.symm⟩
    · have hr := hreach _ hprev _ hprev
      rw [next_last] at hr
      exact reachable_first v A hr he
  obtain ⟨k,hkA,hkv⟩ := hfirst
  have hkpos : 0 < k.val := by
    by_contra! h
    have he : k = 0 := Fin.ext (by simpa using h)
    exact hzero (he ▸ hkA)
  let P : V → Prop := fun x => ∃ i : Fin (n+1), 0 < i.val ∧ i.val < k.val ∧ v i = x
  have hP0 : ¬ P (v 0) := by
    rintro ⟨i,hi0,hik,he⟩
    have := interior_closed v htwo hnc k hkpos hkv.symm i 0 hi0 hik he
    simp at this
  have hclosed : ∀ i ∈ A, P (v (next i)) → P (v i) := by
    intro i hiA hi
    obtain ⟨j,hj0,hjk,he⟩ := hi
    obtain ⟨hni0,hnik⟩ := interior_closed v htwo hnc k hkpos hkv.symm
      j (next i) hj0 hjk he
    have hin : i.val < n := by
      by_contra! hh
      have he : i = Fin.last n := Fin.ext (by simp; omega)
      rw [he,next_last] at hni0
      simp at hni0
    have hni := next_val i hin
    have hi0 : 0 < i.val := by
      by_contra! hh
      have he : i = 0 := Fin.ext (by simpa using hh)
      exact hzero (he ▸ hiA)
    exact ⟨i,hi0,by omega,rfl⟩
  refine ⟨k,hkA,hkpos,hkv.symm,?_⟩
  intro i hik hiA
  have hi0 : 0 < i.val := by
    by_contra! hh
    have he : i = 0 := Fin.ext (by simpa using hh)
    exact hzero (he ▸ hiA)
  have hr := hreach _ hprev i hiA
  rw [next_last] at hr
  exact reachable_stays_outside v A P hclosed hr hP0 ⟨i,hi0,hik,rfl⟩

#print axioms interior_closed
#print axioms omitted_run_returns

end AssemblyP1.NoncrossingExcursion
