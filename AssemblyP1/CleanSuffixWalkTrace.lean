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

omit [NeZero N] in
/-- An old live chain is unaffected by changes to links in fresh slots. -/
theorem iterate_agree_below (f g : Fin N → Fin N) (n : ℕ)
    (hbelow : ∀ v, v.val<n → (f v).val<n)
    (heq : ∀ v, v.val<n → g v=f v) (k : ℕ) (p : Fin N)
    (hp : p.val<n) :
    g^[k] p=f^[k] p ∧ (f^[k] p).val<n := by
  induction k generalizing p with
  | zero => exact ⟨rfl,hp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,heq p hp]
    exact ih (f p) (hbelow p hp)

/-- If the start is an ancestor of the old terminal state and all its
old links agree, every state in the update trace is an old ancestor. -/
theorem trace_old_ancestor (S S' : Store N) (n : ℕ)
    (t : Fin N) (e : Option (Fin N)) (c : Fin 4) (f : ℕ)
    (last p v : Fin N)
    (hbelow : ∀ u, u.val<n → (S u).link.val<n)
    (heq : ∀ u, u.val<n → (S' u).link=(S u).link)
    (hlast : last.val<n)
    (hp : ∃ k, (fun u => (S u).link)^[k] last=p)
    (hv : v ∈ traceC S' t e c f p) :
    v.val<n ∧ ∃ k, (fun u => (S u).link)^[k] last=v := by
  obtain ⟨a,ha⟩ := hp
  have hpl : p.val<n := by
    rw [←ha]
    exact (iterate_agree_below (fun u => (S u).link)
      (fun u => (S u).link) n hbelow (fun _ _ => rfl) a last hlast).2
  obtain ⟨b,hb⟩ := trace_ancestor S' t e c f p v hv
  have hagree := iterate_agree_below (fun u => (S u).link)
    (fun u => (S' u).link) n hbelow heq b p hpl
  rw [hb] at hagree
  refine ⟨hagree.1 ▸ hagree.2,b+a,?_⟩
  rw [Function.iterate_add_apply,ha,←hagree.1]

/-- The update sets for missing transitions and clone redirections are
disjoint. The second trace tests for the old target, not the fresh last
state installed by the first. -/
theorem walk_redirect_disjoint (S : Store N) (cur clone q : Fin N)
    (c : Fin 4) (wf rf : ℕ) (p stop : Fin N) (newLen : ℕ)
    (hd : Descending
      (cloneState (runC S cur none c wf p).1 clone q newLen))
    (hcur : cur ≠ q)
    (hfresh : ∀ v ∈ traceC S cur none c wf p, v ≠ clone) :
    Disjoint (traceC S cur none c wf p).toFinset
      (traceC (cloneState (runC S cur none c wf p).1 clone q newLen)
        clone (some q) c rf stop).toFinset := by
  classical
  rw [Finset.disjoint_left]
  intro v hw hr
  rw [List.mem_toFinset] at hw hr
  have ht := trace_original_test _ _ _ _ _ _ _ hd hr
  rw [cloneState_of_ne _ _ _ _ (hfresh v hw),runC_next] at ht
  simp [hw] at ht
  exact hcur ht

/-- The finite set of states on a terminal suffix-link chain. This set
is used only in proofs, not in the execution of an extension. -/
noncomputable def ancestors (S : Store N) (last : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v => ∃ k, (fun u => (S u).link)^[k] last=v)

omit [NeZero N] in
theorem mem_ancestors (S : Store N) (last v : Fin N) :
    v ∈ ancestors S last ↔ ∃ k, (fun u => (S u).link)^[k] last=v := by
  classical
  simp [ancestors]

/-- Both counted walks in a clone extension consist of disjoint subsets
of the old terminal chain, with cardinalities equal to the counters.
The only clone-specific hypothesis is well-formed descending links
after allocation, already covered by the structural clone invariant. -/
theorem clone_extension_traces (S : Store N) (n m : ℕ)
    (last cur clone q : Fin N) (c : Fin 4) (wf rf newLen : ℕ)
    (hi : Inv S n m last) (hc : cur.val=n) (hcl : clone.val=n+1)
    (_hcap : n+2≤N) (hq : q≠cur) :
    let S₀ := push S cur m
    let r := walkC S₀ cur c wf last
    let S₂ := cloneState r.1 clone q newLen
    let W := (traceC S₀ cur none c wf last).toFinset
    let R := (traceC S₂ clone (some q) c rf r.2.1).toFinset
    Descending S₂ →
      W ⊆ ancestors S last ∧ R ⊆ ancestors S last ∧
      Disjoint W R ∧ W.card=r.2.2 ∧
      R.card=(redirectC S₂ clone q c rf r.2.1).2.2 := by
  classical
  dsimp only
  intro hd₂
  let S₀ := push S cur m
  let r := walkC S₀ cur c wf last
  let S₂ := cloneState r.1 clone q newLen
  let W := (traceC S₀ cur none c wf last).toFinset
  let R := (traceC S₂ clone (some q) c rf r.2.1).toFinset
  have hlink₀ : ∀ u : Fin N, u.val<n → (S₀ u).link=(S u).link := by
    intro u hu
    unfold S₀
    rw [push_of_ne (by intro he; rw [he,hc] at hu; omega)]
  have hlinkr : ∀ u : Fin N, (r.1 u).link=(S₀ u).link := by
    intro u
    unfold r
    rw [←runC_walk,runC_link]
  have hlink₂ : ∀ u : Fin N, u.val<n → (S₂ u).link=(S u).link := by
    intro u hu
    unfold S₂
    rw [cloneState_of_ne _ _ _ _ (by intro he; rw [he,hcl] at hu; omega),
      hlinkr,hlink₀ u hu]
  have hstop : ∃ k, (fun u => (S u).link)^[k] last=r.2.1 := by
    obtain ⟨k,hk⟩ := runC_stop_ancestor S₀ cur none c wf last
    rw [runC_walk] at hk
    have hagree := iterate_agree_below (fun u => (S u).link)
      (fun u => (S₀ u).link) n (fun u _ => hi.link_lt_n u)
      hlink₀ k last hi.last_lt
    exact ⟨k,hagree.1.symm.trans hk⟩
  have hW : ∀ v ∈ W, v.val<n ∧ v∈ancestors S last := by
    intro v hv
    rw [List.mem_toFinset] at hv
    have h := trace_old_ancestor S S₀ n cur none c wf last last v
      (fun u _ => hi.link_lt_n u) hlink₀ hi.last_lt ⟨0,rfl⟩ hv
    exact ⟨h.1,(mem_ancestors S last v).mpr h.2⟩
  have hR : ∀ v ∈ R, v.val<n ∧ v∈ancestors S last := by
    intro v hv
    rw [List.mem_toFinset] at hv
    have h := trace_old_ancestor S S₂ n clone (some q) c rf last r.2.1 v
      (fun u _ => hi.link_lt_n u) hlink₂ hi.last_lt hstop hv
    exact ⟨h.1,(mem_ancestors S last v).mpr h.2⟩
  have hdis : Disjoint W R := by
    unfold W R S₂ r
    rw [←runC_walk]
    apply walk_redirect_disjoint
    · simpa only [runC_walk] using hd₂
    · exact Ne.symm hq
    · intro v hv he
      have hl := (hW v (List.mem_toFinset.mpr hv)).1
      rw [he,hcl] at hl
      omega
  have hd₀ : Descending S₀ := (push_inv hi hc (by omega)).link_lt
  refine ⟨fun v hv => (hW v hv).2,fun v hv => (hR v hv).2,hdis,?_,?_⟩
  · change W.card = r.2.2
    unfold W r
    rw [List.toFinset_card_of_nodup (trace_nodup _ _ _ _ _ _ hd₀),trace_walk_length]
  · change R.card = (redirectC S₂ clone q c rf r.2.1).2.2
    unfold R
    rw [List.toFinset_card_of_nodup (trace_nodup _ _ _ _ _ _ hd₂),trace_redirect_length]

#print axioms trace_walk_length
#print axioms trace_redirect_length
#print axioms trace_nodup
#print axioms trace_original_test
#print axioms trace_ancestor
#print axioms runC_next
#print axioms runC_link
#print axioms runC_stop_ancestor
#print axioms trace_old_ancestor
#print axioms walk_redirect_disjoint
#print axioms clone_extension_traces

end AssemblyP1.CleanSuffixWalkTrace
