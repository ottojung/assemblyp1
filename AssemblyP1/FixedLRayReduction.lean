import AssemblyP1.FixedLShellCount

/-! Finite arithmetic reduction of noisy information rays. This module
does not assert graph validity of lap subtraction; that is a separate
structural theorem. It proves that any relevant invariant (w,k) can be
represented by bounded nonnegative counts, preserving the support and
heaviness of the changed coordinates. -/
namespace AssemblyP1.FixedLRayReduction

open Finset FixedLShellCount
open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def invariant (c k : ι → ℕ) (i : ι) : ℤ :=
  (countLen c:ℤ)*(k i:ℤ)-(countLen k:ℤ)*(c i:ℤ)

def reduced (c k : ι → ℕ) (m : ℕ) (i : ι) : ℕ := c i-m*k i

def feasible (L : ℕ) (c k : ι → ℕ) (m : ℕ) : Prop :=
  L+m*countLen k≤countLen c ∧ ∀ i, 0<k i → 2+m*k i≤c i

omit [DecidableEq ι] in
theorem reduced_add (c k : ι → ℕ) (L m : ℕ) (h : feasible L c k m) (i : ι) :
    reduced c k m i+m*k i=c i := by
  unfold reduced
  apply Nat.sub_add_cancel
  by_cases hz : k i=0
  · simp [hz]
  · have := h.2 i (Nat.pos_of_ne_zero hz)
    omega

omit [DecidableEq ι] in
theorem reduced_total (c k : ι → ℕ) (L m : ℕ) (h : feasible L c k m) :
    countLen (reduced c k m)+m*countLen k=countLen c := by
  unfold countLen
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => reduced_add c k L m h i)

omit [DecidableEq ι] in
theorem reduced_invariant (c k : ι → ℕ) (L m : ℕ) (h : feasible L c k m) :
    invariant (reduced c k m) k=invariant c k := by
  funext i
  have ht : (countLen (reduced c k m):ℤ)+(m:ℤ)*countLen k=countLen c := by
    exact_mod_cast reduced_total c k L m h
  have hi : (reduced c k m i:ℤ)+(m:ℤ)*k i=c i := by
    exact_mod_cast reduced_add c k L m h i
  unfold invariant
  linear_combination (k i:ℤ)*ht-(countLen k:ℤ)*hi

omit [DecidableEq ι] in
theorem reduced_heavy (c k : ι → ℕ) (L m : ℕ) (h : feasible L c k m)
    (i : ι) (hi : 0<k i) : 2≤reduced c k m i := by
  have ha := reduced_add c k L m h i
  have hh := h.2 i hi
  omega

omit [DecidableEq ι] in
theorem reduced_support (c k : ι → ℕ) (L m : ℕ) (h : feasible L c k m)
    (i : ι) : reduced c k m i=0 ↔ c i=0 := by
  by_cases hz : k i=0
  · simp [reduced,hz]
  · have hh := reduced_heavy c k L m h i (Nat.pos_of_ne_zero hz)
    have hc := h.2 i (Nat.pos_of_ne_zero hz)
    omega

omit [DecidableEq ι] in
/-- A count-one coordinate outside k proves that the ray step Δ
is bounded by the invariant-coordinate bound R. -/
theorem step_le_bound (c k : ι → ℕ) (R : ℕ)
    (hlight : ∃ i, c i=1 ∧ k i=0)
    (hbound : ∀ i, |invariant c k i|≤(R:ℤ)) :
    countLen k≤R := by
  obtain ⟨i,hi,hki⟩ := hlight
  have h := hbound i
  simp [invariant,hi,hki] at h
  exact_mod_cast h

omit [DecidableEq ι] in
/-- There is a maximal feasible lap subtraction. -/
theorem exists_max_feasible (L : ℕ) (c k : ι → ℕ)
    (h0 : feasible L c k 0) (hk : 0<countLen k) :
    ∃ m, feasible L c k m ∧ ¬ feasible L c k (m+1) := by
  classical
  let F := (Finset.range (countLen c+1)).filter (feasible L c k)
  have hF : F.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),h0⟩⟩
  let m := F.max' hF
  have hm : m∈F := Finset.max'_mem F hF
  refine ⟨m,(Finset.mem_filter.mp hm).2,?_⟩
  intro hn
  have hm' : m+1≤countLen c := by
    have hmul : (m+1)*1≤(m+1)*countLen k := Nat.mul_le_mul_left _ hk
    have hh := hn.1
    omega
  have hmem : m+1∈F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
  have hh := Finset.le_max' F _ hmem
  omega

omit [DecidableEq ι] in
/-- Maximality means either the length floor binds, or one changed
coordinate has multiplicity at most k_i+1. -/
theorem maximal_binds (L : ℕ) (c k : ι → ℕ) (m : ℕ)
    (hm : feasible L c k m) (hn : ¬ feasible L c k (m+1)) :
    countLen (reduced c k m)<L+countLen k ∨
      ∃ i, 0<k i ∧ reduced c k m i≤k i+1 := by
  by_contra! h
  apply hn
  constructor
  · have ht := reduced_total c k L m hm
    rw [Nat.add_mul]
    omega
  · intro i hi
    have hh := h.2 i hi
    have ht := reduced_add c k L m hm i
    rw [Nat.add_mul]
    omega

omit [DecidableEq ι] in
/-- If a changed coordinate binds, the representative total length
is at most 3R. The proof keeps the arithmetic in integers. -/
theorem bound_at_coordinate (d k : ι → ℕ) (R : ℕ) (i : ι)
    (hi : 0<k i) (hb : countLen k≤R)
    (hd : d i≤k i+1) (hw : |invariant d k i|≤(R:ℤ)) :
    countLen d≤3*R := by
  have h1 : (countLen d:ℤ)*(k i:ℤ)≤R+(countLen k:ℤ)*(d i:ℤ) := by
    unfold invariant at hw
    have := (le_abs_self _).trans hw
    linarith
  have hi' : (1:ℤ)≤k i := by exact_mod_cast hi
  have hb' : (countLen k:ℤ)≤R := by exact_mod_cast hb
  have hd' : (d i:ℤ)≤(k i:ℤ)+1 := by exact_mod_cast hd
  have h2 : (countLen k:ℤ)*(d i:ℤ)≤(R:ℤ)*((k i:ℤ)+1) :=
    mul_le_mul hb' hd' (by positivity) (by positivity)
  have h3 : (R:ℤ)+(R:ℤ)*((k i:ℤ)+1)≤3*(R:ℤ)*(k i:ℤ) := by
    nlinarith [mul_nonneg (show (0:ℤ)≤R by positivity) (sub_nonneg.mpr hi')]
  have h4 := h1.trans (by linarith [h2,h3] :
    (R:ℤ)+(countLen k:ℤ)*(d i:ℤ)≤3*(R:ℤ)*(k i:ℤ))
  have h5 : countLen d*k i≤3*R*k i := by exact_mod_cast h4
  exact Nat.le_of_mul_le_mul_right h5 hi

omit [DecidableEq ι] in
/-- Bounded representative theorem used by finite noisy information
minimization. All changed counts remain heavy and all positive types
are preserved. A structural lap-edit theorem may now transport the
primitive singleton promise. -/
theorem bounded_representative (L : ℕ) (c k : ι → ℕ) (R : ℕ)
    (hL : L≤countLen c) (hk : 0<countLen k)
    (hheavy : ∀ i, 0<k i → 2≤c i)
    (hlight : ∃ i, c i=1 ∧ k i=0)
    (hw : ∀ i, |invariant c k i|≤(R:ℤ)) :
    ∃ m, let d := reduced c k m
      L≤countLen d ∧ countLen d ≤ max (L+R) (3*R) ∧
      invariant d k=invariant c k ∧
      (∀ i, d i=0 ↔ c i=0) ∧ (∀ i, 0<k i → 2≤d i) := by
  have h0 : feasible L c k 0 := by
    constructor
    · simpa using hL
    · intro i hi
      simpa using hheavy i hi
  obtain ⟨m,hm,hn⟩ := exists_max_feasible L c k h0 hk
  let d := reduced c k m
  have htot := reduced_total c k L m hm
  have hdl : L≤countLen d := by
    have hh := hm.1
    change L≤countLen (reduced c k m)
    omega
  have hinv := reduced_invariant c k L m hm
  have hstep := step_le_bound c k R hlight hw
  refine ⟨m,hdl,?_,hinv,reduced_support c k L m hm,reduced_heavy c k L m hm⟩
  rcases maximal_binds L c k m hm hn with h|⟨i,hi,hd⟩
  · have hh : countLen d≤L+R := by change countLen (reduced c k m)≤L+R; omega
    exact hh.trans (le_max_left _ _)
  · have hwi : |invariant d k i|≤(R:ℤ) := by
      dsimp [d]
      rw [hinv]
      exact hw i
    exact (bound_at_coordinate d k R i hi hstep hd hwi).trans (le_max_right _ _)

#print axioms bounded_representative
end AssemblyP1.FixedLRayReduction
