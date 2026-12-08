import AssemblyP1.CleanSuffixWalkTrace
import AssemblyP1.CleanSuffixPotential

/-! Amortization via the terminal chain. The semantic obligation is stated
as the image-coverage property of the actual post-extension transitions.
The lemmas do not assert that image coverage is already proved. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixChainCost
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixStep CleanSuffixWalkTrace
open CleanSuffixPotential
variable {N : ℕ} [NeZero N]

/-- Every non-root new suffix class is obtained by appending the new
letter to a class on the old terminal chain. -/
def ChainImageCover (S T : Store N) (last cur : Fin N) (c : Fin 4) : Prop :=
  ∀ v ∈ ancestors T cur, v≠0 →
    ∃ u ∈ ancestors S last, (T u).next c=some v

theorem chain_cost_of_updates (S T : Store N) (last cur clone : Fin N)
    (c : Fin 4) (W R : Finset (Fin N))
    (hc : ChainImageCover S T last cur c)
    (hW : W ⊆ ancestors S last) (hR : R ⊆ ancestors S last)
    (hd : Disjoint W R)
    (hw : ∀ u∈W,(T u).next c=some cur)
    (hr : ∀ u∈R,(T u).next c=some clone) :
    (ancestors T cur).card + W.card + R.card ≤
      (ancestors S last).card + 3 := by
  classical
  let f := fun u : Fin N => ((T u).next c).getD 0
  have hsub : ancestors T cur ⊆ insert 0 ((ancestors S last).image f) := by
    intro v hv
    by_cases hz : v=0
    · simp [hz]
    · obtain ⟨u,hu,he⟩ := hc v hv hz
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u,hu,by simp [f,he]⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hcount := image_two_fibres_le (ancestors S last) W R f cur clone
    hW hR hd (fun u hu => by simp [f,hw u hu]) (fun u hu => by simp [f,hr u hu])
  omega

/-- When no clone is allocated, the original walk provides the single
collapsed fibre; link changes can be arbitrary. -/
theorem direct_cost (S T : Store N) (n m : ℕ) (last cur : Fin N)
    (c : Fin 4) (wf : ℕ) (hi : Inv S n m last)
    (hcur : cur.val=n) (hcap : n+1≤N)
    (hcover : ChainImageCover S T last cur c)
    (hframe : ∀ u, (T u).next c =
      ((walkC (push S cur m) cur c wf last).1 u).next c) :
    (ancestors T cur).card + (walkC (push S cur m) cur c wf last).2.2 ≤
      (ancestors S last).card + 3 := by
  classical
  let S₀ := push S cur m
  let W := (traceC S₀ cur none c wf last).toFinset
  have hW : W ⊆ ancestors S last := by
    intro v hv
    rw [List.mem_toFinset] at hv
    have h := trace_old_ancestor S S₀ n cur none c wf last last v
      (fun u _ => hi.link_lt_n u)
      (fun u hu => by
        unfold S₀
        rw [push_of_ne (by intro he; rw [he,hcur] at hu; omega)])
      hi.last_lt ⟨0,rfl⟩ hv
    exact (mem_ancestors S last v).mpr h.2
  have hcard : W.card = (walkC S₀ cur c wf last).2.2 := by
    unfold W
    rw [List.toFinset_card_of_nodup (trace_nodup _ _ _ _ _ _
      (push_inv hi hcur hcap).link_lt),trace_walk_length]
  have hw : ∀ u∈W,(T u).next c=some cur := by
    intro u hu
    rw [List.mem_toFinset] at hu
    rw [hframe,←runC_walk,runC_next]
    simp [hu,S₀]
  have h := chain_cost_of_updates S T last cur cur c W ∅ hcover
    hW (Finset.empty_subset _) (Finset.disjoint_empty_right _) hw (by simp)
  rw [hcard,Finset.card_empty,Nat.add_zero] at h
  exact h

/-- The genuine clone branch, with the exact old-chain subsets and
transition frame rule supplied by the verified walks. -/
theorem clone_cost (S T : Store N) (n m : ℕ) (last cur clone q : Fin N)
    (c : Fin 4) (wf rf newLen : ℕ) (hi : Inv S n m last)
    (hcur : cur.val=n) (hcl : clone.val=n+1) (hcap : n+2≤N)
    (hq : q≠cur) (hcover : ChainImageCover S T last cur c) :
    let S₀ := push S cur m
    let r := walkC S₀ cur c wf last
    let S₂ := cloneState r.1 clone q newLen
    let rd := redirectC S₂ clone q c rf r.2.1
    Descending S₂ →
    (∀ u, (T u).next c=(rd.1 u).next c) →
      (ancestors T cur).card+r.2.2+rd.2.2 ≤ (ancestors S last).card+3 := by
  classical
  dsimp only
  intro hd₂ hframe
  let S₀ := push S cur m
  let r := walkC S₀ cur c wf last
  let S₂ := cloneState r.1 clone q newLen
  let rd := redirectC S₂ clone q c rf r.2.1
  let W := (traceC S₀ cur none c wf last).toFinset
  let R := (traceC S₂ clone (some q) c rf r.2.1).toFinset
  have htr := clone_extension_traces S n m last cur clone q c wf rf newLen
    hi hcur hcl hcap hq hd₂
  change W ⊆ ancestors S last ∧ R ⊆ ancestors S last ∧
    Disjoint W R ∧ W.card=r.2.2 ∧ R.card=rd.2.2 at htr
  obtain ⟨hW,hR,hdis,hWcard,hRcard⟩ := htr
  have hne : ∀ u ∈ W, u≠clone := by
    intro u hu he
    obtain ⟨k,hk⟩ := (mem_ancestors S last u).mp (hW hu)
    have hlt := (iterate_agree_below (fun u => (S u).link) (fun u => (S u).link)
      n (fun u _ => hi.link_lt_n u) (fun _ _ => rfl) k last hi.last_lt).2
    rw [hk,he,hcl] at hlt
    omega
  have hw : ∀ u∈W,(T u).next c=some cur := by
    intro u hu
    have hnR : u∉R := fun hm => Finset.disjoint_left.mp hdis hu hm
    have hnot : u∉traceC S₂ clone (some q) c rf r.2.1 :=
      fun hm => hnR (List.mem_toFinset.mpr hm)
    have hmem : u∈traceC S₀ cur none c wf last := List.mem_toFinset.mp hu
    change (T u).next c=some cur
    rw [hframe]
    change ((redirectC S₂ clone q c rf r.2.1).1 u).next c=some cur
    rw [←runC_redirect,runC_next]
    simp only [hnot,false_and,ite_false]
    change ((cloneState r.1 clone q newLen) u).next c=some cur
    rw [cloneState_of_ne _ _ _ _ (hne u hu)]
    change ((walkC S₀ cur c wf last).1 u).next c=some cur
    rw [←runC_walk,runC_next]
    simp [hmem]
  have hr : ∀ u∈R,(T u).next c=some clone := by
    intro u hu
    have hmem : u∈traceC S₂ clone (some q) c rf r.2.1 := List.mem_toFinset.mp hu
    rw [hframe,←runC_redirect,runC_next]
    simp [hmem,S₂,r,S₀]
  have h := chain_cost_of_updates S T last cur clone c W R hcover hW hR hdis hw hr
  rw [hWcard,hRcard] at h
  exact h

#print axioms chain_cost_of_updates
#print axioms direct_cost
#print axioms clone_cost
end AssemblyP1.CleanSuffixChainCost
