import AssemblyP1.CleanSuffixExtend

/-! Exact proof-only traces of the two concrete transition-update walks.
No traces need be materialized by the runtime builder. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixWalkTrace
open CleanSuffixAutomaton CleanSuffixExtend
variable {N : ℕ} [NeZero N]

def traceC (S : Store N) (target : Fin N) (expected : Option (Fin N))
    (c : Fin 4) : ℕ → Fin N → List (Fin N)
  | 0, _ => []
  | fuel+1, p =>
    if (S p).next c = expected then
      if p=0 then [p]
      else p :: traceC (setTrans S p c target) target expected c fuel (S p).link
    else []

theorem trace_walk_length (S : Store N) (cur : Fin N) (c : Fin 4)
    (fuel : ℕ) (p : Fin N) :
    (traceC S cur none c fuel p).length = (walkC S cur c fuel p).2.2 := by
  induction fuel generalizing S p with
  | zero => rfl
  | succ fuel ih =>
    simp only [traceC,walkC]
    split_ifs <;> simp [ih]

theorem trace_redirect_length (S : Store N) (clone q : Fin N) (c : Fin 4)
    (fuel : ℕ) (p : Fin N) :
    (traceC S clone (some q) c fuel p).length =
      (redirectC S clone q c fuel p).2.2 := by
  induction fuel generalizing S p with
  | zero => rfl
  | succ fuel ih =>
    simp only [traceC,redirectC]
    split_ifs <;> simp [ih]

def Descending (S : Store N) : Prop :=
  ∀ p, p ≠ 0 → (S (S p).link).len < (S p).len

theorem descending_setTrans (S : Store N) (p t : Fin N) (c : Fin 4)
    (h : Descending S) : Descending (setTrans S p c t) := by
  intro v hv
  rw [setTrans_link,setTrans_len,setTrans_len]
  exact h v hv

theorem trace_length_le (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (fuel : ℕ) (p v : Fin N)
    (hd : Descending S) (hv : v ∈ traceC S t e c fuel p) :
    (S v).len ≤ (S p).len := by
  induction fuel generalizing S p with
  | zero => simp [traceC] at hv
  | succ fuel ih =>
    simp only [traceC] at hv
    split_ifs at hv with h hp
    · have : v=p := by simpa using hv
      rw [this]
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact le_rfl
      · have hlen := ih (setTrans S p c t) (S p).link
          (descending_setTrans S p t c hd) hv
        simp only [setTrans_len] at hlen
        exact hlen.trans (hd p hp).le
    · simp at hv

theorem trace_nodup (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (fuel : ℕ) (p : Fin N)
    (hd : Descending S) : (traceC S t e c fuel p).Nodup := by
  induction fuel generalizing S p with
  | zero => simp [traceC]
  | succ fuel ih =>
    simp only [traceC]
    split_ifs with h hp
    · simp
    · rw [List.nodup_cons]
      refine ⟨?_, ih (setTrans S p c t) (S p).link
        (descending_setTrans S p t c hd)⟩
      intro hm
      have hlen := trace_length_le (setTrans S p c t) t e c fuel
        (S p).link p (descending_setTrans S p t c hd) hm
      simp only [setTrans_len] at hlen
      have := hd p hp
      omega
    · simp

theorem trace_original_test (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (fuel : ℕ) (p v : Fin N)
    (hd : Descending S) (hv : v ∈ traceC S t e c fuel p) :
    (S v).next c = e := by
  induction fuel generalizing S p with
  | zero => simp [traceC] at hv
  | succ fuel ih =>
    simp only [traceC] at hv
    split_ifs at hv with h hp
    · have : v=p := by simpa using hv
      rwa [this]
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact h
      · have hlen := trace_length_le (setTrans S p c t) t e c fuel
          (S p).link v (descending_setTrans S p t c hd) hv
        simp only [setTrans_len] at hlen
        have hlt := hd p hp
        have hne : v ≠ p := by
          intro he
          rw [he] at hlen
          omega
        have htest := ih (setTrans S p c t) (S p).link
          (descending_setTrans S p t c hd) hv
        rw [setTrans_next_other _ _ _ _ _ _ (by
          intro he
          exact hne (Prod.mk.inj he).1)] at htest
        exact htest
    · simp at hv

theorem trace_ancestor (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (fuel : ℕ) (p v : Fin N)
    (hv : v ∈ traceC S t e c fuel p) :
    ∃ k, (fun u => (S u).link)^[k] p = v := by
  induction fuel generalizing S p with
  | zero => simp [traceC] at hv
  | succ fuel ih =>
    simp only [traceC] at hv
    split_ifs at hv with h hp
    · have : v=p := by simpa using hv
      exact ⟨0,this.symm⟩
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨0,rfl⟩
      · obtain ⟨k,hk⟩ := ih (setTrans S p c t) (S p).link hv
        have heq : (fun u => ((setTrans S p c t) u).link) =
            (fun u => (S u).link) := funext (setTrans_link S p c t)
        rw [heq] at hk
        exact ⟨k+1,by rw [Function.iterate_succ_apply]; exact hk⟩
    · simp at hv

/-- The two runtime operations differ only in the tested value. -/
def runC (S : Store N) (target : Fin N) (expected : Option (Fin N))
    (c : Fin 4) : ℕ → Fin N → Store N × Fin N × ℕ
  | 0, p => (S,p,0)
  | fuel+1, p =>
    if (S p).next c = expected then
      if p=0 then (setTrans S p c target,0,1)
      else
        let r := runC (setTrans S p c target) target expected c fuel (S p).link
        (r.1,r.2.1,r.2.2+1)
    else (S,p,0)

theorem runC_walk (S : Store N) (t : Fin N) (c : Fin 4) (f : ℕ) (p : Fin N) :
    runC S t none c f p = walkC S t c f p := by
  induction f generalizing S p with
  | zero => rfl
  | succ f ih =>
    simp only [runC,walkC]
    split_ifs <;> simp [ih]

theorem runC_redirect (S : Store N) (t q : Fin N) (c : Fin 4) (f : ℕ) (p : Fin N) :
    runC S t (some q) c f p = redirectC S t q c f p := by
  induction f generalizing S p with
  | zero => rfl
  | succ f ih =>
    simp only [runC,redirectC]
    split_ifs <;> simp [ih]

/-- Exact frame rule: only transitions in the trace are modified. -/
theorem runC_next (S : Store N) (t : Fin N) (e : Option (Fin N))
    (c a : Fin 4) (f : ℕ) (p v : Fin N) :
    ((runC S t e c f p).1 v).next a =
      if v ∈ traceC S t e c f p ∧ a=c then some t else (S v).next a := by
  induction f generalizing S p with
  | zero => simp [runC,traceC]
  | succ f ih =>
    by_cases ht : (S p).next c = e
    · simp only [runC,traceC,ite_eq_left ht]
      by_cases hp : p=0
      · simp only [ite_eq_left hp,List.mem_singleton]
        by_cases he : (v,a)=(p,c)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          simp [setTrans_next_self]
        · rw [setTrans_next_other _ _ _ _ _ _ he]
          have hne : ¬ (v=p ∧ a=c) := fun h => he (Prod.ext h.1 h.2)
          simp [hne]
      · simp only [ite_eq_right hp]
        rw [ih]
        by_cases he : (v,a)=(p,c)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          rw [setTrans_next_self]
          simp
        · rw [setTrans_next_other _ _ _ _ _ _ he]
          have hne : ¬ (v=p ∧ a=c) := fun h => he (Prod.ext h.1 h.2)
          simp only [List.mem_cons,or_and_right,hne,false_or]
    · simp [runC,traceC,ht]

theorem runC_link (S : Store N) (t : Fin N) (e : Option (Fin N))
    (c : Fin 4) (f : ℕ) (p v : Fin N) :
    ((runC S t e c f p).1 v).link = (S v).link := by
  induction f generalizing S p with
  | zero => rfl
  | succ f ih =>
    simp only [runC]
    split_ifs with ht hp
    · exact setTrans_link _ _ _ _ _
    · rw [ih,setTrans_link]
    · rfl

theorem runC_stop_ancestor (S : Store N) (t : Fin N) (e : Option (Fin N))
    (c : Fin 4) (f : ℕ) (p : Fin N) :
    ∃ k, (fun u => (S u).link)^[k] p = (runC S t e c f p).2.1 := by
  induction f generalizing S p with
  | zero => exact ⟨0,rfl⟩
  | succ f ih =>
    simp only [runC]
    split_ifs with ht hp
    · exact ⟨0,hp⟩
    · obtain ⟨k,hk⟩ := ih (setTrans S p c t) (S p).link
      have heq : (fun u => ((setTrans S p c t) u).link) =
          (fun u => (S u).link) := funext (setTrans_link S p c t)
      rw [heq] at hk
      exact ⟨k+1,by rw [Function.iterate_succ_apply]; exact hk⟩
    · exact ⟨0,rfl⟩

#print axioms trace_walk_length
#print axioms trace_redirect_length
#print axioms trace_nodup
#print axioms trace_original_test
#print axioms trace_ancestor
#print axioms runC_next
#print axioms runC_link
#print axioms runC_stop_ancestor

end AssemblyP1.CleanSuffixWalkTrace
