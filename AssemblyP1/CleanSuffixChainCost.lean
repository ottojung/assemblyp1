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

/-- The actual extension satisfies the per-symbol amortized inequality
provided the semantic chain-image coverage holds for that extension. -/
theorem extendC_cost (S : Store N) (n m : ℕ) (last cur clone : Fin N)
    (c : Fin 4) (wf rf : ℕ) (hi : Inv S n m last)
    (hc : cur.val=n) (hcl : clone.val=n+1) (hcap : n+2≤N)
    (hwf : m<wf) :
    let e := extendC S last n m cur clone c wf rf
    ChainImageCover S e.1 last cur c →
      (ancestors e.1 cur).card+e.2.2.2.1+e.2.2.2.2 ≤
        (ancestors S last).card+3 := by
  let S₀ := push S cur m
  let r := walkC S₀ cur c wf last
  let T := (extendFinish r.1 r.2.1 n m cur clone c rf r.2.2).1
  let f := extendFinish r.1 r.2.1 n m cur clone c rf r.2.2
  change ChainImageCover S T last cur c →
    (ancestors T cur).card+r.2.2+f.2.2 ≤ (ancestors S last).card+3
  intro hcover
  have h₀ : Inv S₀ (n+1) (m+1) cur := push_inv hi hc (by omega)
  have hne : last≠cur := by
    intro he
    have h := hi.last_lt
    rw [he,hc] at h
    omega
  have hlen : (S₀ last).len=m := by
    unfold S₀
    rw [push_of_ne hne,hi.last_len]
  have hB : LinksBelow S₀ n := push_linksBelow hi hi.link_lt_n hc
  have hcurlen : (S₀ cur).len=m+1 := by simp [S₀,push_self]
  have hcurmiss : ∀ a,(S₀ cur).next a=none := by
    intro a
    simp [S₀,push_self]
  obtain ⟨hInv,_,_,hstop,_⟩ := walkC_ok (c:=c) wf S₀ last h₀ hB
    (by omega) (by omega) hi.last_lt hcurlen hcurmiss hc
  change Inv r.1 (n+1) (m+1) cur at hInv
  change r.2.1.val<n at hstop
  have direct : ∀ T' : Store N,
      ChainImageCover S T' last cur c →
      (∀ u,(T' u).next c=(r.1 u).next c) →
      (ancestors T' cur).card+r.2.2 ≤ (ancestors S last).card+3 := by
    intro T' hv hf
    exact direct_cost S T' n m last cur c wf hi hc (by omega) hv hf
  revert hcover
  unfold T f
  unfold extendFinish
  cases hq : (r.1 r.2.1).next c with
  | none =>
    dsimp only
    split_ifs with hroot <;> intro hcover
    · simpa only [Nat.add_zero] using
        direct (setLink r.1 cur 0) hcover (fun u => setLink_next _ _ _ _ _)
    · simpa only [Nat.add_zero] using direct r.1 hcover (fun _ => rfl)
  | some q =>
    dsimp only
    split_ifs with hqc heq hc1 hc2 <;> intro hcover
    · simpa only [Nat.add_zero] using
        direct (setLink r.1 cur 0) hcover (fun u => setLink_next _ _ _ _ _)
    · simpa only [Nat.add_zero] using
        direct (setLink r.1 cur q) hcover (fun u => setLink_next _ _ _ _ _)
    · have hq_lt := hInv.next_lt r.2.1 c q (by omega) hq
      have hlt := hInv.next_len r.2.1 c q (by omega) hq
      have hcllen : (r.1 r.2.1).len+1 < (r.1 q).len := by omega
      have hcloneInv := CleanSuffixExtend.Inv.cloneState hInv hcl hcap hq_lt hcllen hc1
      let S₂ := cloneState r.1 clone q ((r.1 r.2.1).len+1)
      let rd := redirectC S₂ clone q c rf r.2.1
      exact clone_cost S (setLink (setLink rd.1 q clone) cur clone)
        n m last cur clone q c wf rf ((r.1 r.2.1).len+1)
        hi hc hcl hcap hqc hcover hcloneInv.link_lt
        (fun u => by rw [setLink_next,setLink_next])
    · simpa only [Nat.add_zero] using
        direct (setLink r.1 cur q) hcover (fun u => setLink_next _ _ _ _ _)
    · simpa only [Nat.add_zero] using
        direct (setLink r.1 cur q) hcover (fun u => setLink_next _ _ _ _ _)

open CleanSuffixArrayBuild CleanSuffixArrayStep

/-- Only reachable builder states need semantic image coverage. Structural
well-formedness alone is not enough to imply the suffix semantics. -/
def Reachable (b : Build N) : Prop :=
  ∃ xs : List (Fin 4), buildAux start xs=b

theorem reachable_step (b : Build N) (c : Fin 4) (hb : Reachable b) :
    Reachable (step b c) := by
  obtain ⟨xs,rfl⟩ := hb
  exact ⟨xs++[c],by simp [buildAux,List.foldl_append]⟩

/-- The semantic image condition for successful reachable extensions. -/
def BuildChainCover (N : ℕ) [NeZero N] : Prop :=
  ∀ (b : Build N) (c : Fin 4), Reachable b → b.live+2≤N →
    ChainImageCover b.store.toFun (step b c).store.toFun
      b.last (step b c).last c

theorem step_cost (b : Build N) (c : Fin 4) (hb : Valid b)
    (hr : Reachable b) (hcover : BuildChainCover N) :
    (step b c).writes + (ancestors (step b c).store.toFun (step b c).last).card ≤
      b.writes + (ancestors b.store.toFun b.last).card + 3 := by
  by_cases hcap : b.live+2≤N
  · have hcv := hcover b c hr hcap
    let cur : Fin N := ⟨b.live,by omega⟩
    let clone : Fin N := ⟨b.live+1,by omega⟩
    let e := extendA b.store b.last b.live b.len cur clone c (b.len+1) (b.len+1)
    have he := extendA_refine b.store b.last b.live b.len cur clone c
      (b.len+1) (b.len+1)
    dsimp only at he
    change (e.1.toFun,e.2) =
      extendC b.store.toFun b.last b.live b.len cur clone c (b.len+1) (b.len+1) at he
    have hl : e.2.1=cur := rfl
    unfold step at hcv ⊢
    rw [dite_eq_left hcap] at hcv ⊢
    dsimp only at hcv ⊢
    change ChainImageCover b.store.toFun e.1.toFun b.last e.2.1 c at hcv
    rw [hl] at hcv
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp only at he1 he2
    rw [he1] at hcv
    have h := extendC_cost b.store.toFun b.live b.len b.last cur clone c
      (b.len+1) (b.len+1) hb.1 rfl rfl hcap (by omega) hcv
    rw [←he1,←he2] at h
    change b.writes+e.2.2.2.1+e.2.2.2.2+
      (ancestors e.1.toFun e.2.1).card ≤ _
    rw [hl]
    omega
  · simp only [step,dite_eq_right hcap]
    omega

theorem fold_cost (b : Build N) (xs : List (Fin 4)) (hb : Valid b)
    (hr : Reachable b) (hc : BuildChainCover N) :
    (buildAux b xs).writes +
      (ancestors (buildAux b xs).store.toFun (buildAux b xs).last).card ≤
      b.writes+(ancestors b.store.toFun b.last).card+3*xs.length := by
  induction xs generalizing b with
  | nil => simp [buildAux]
  | cons c cs ih =>
    have h₁ := step_cost b c hb hr hc
    have h₂ := ih (step b c) (step_valid b c hb) (reachable_step b c hr)
    change (buildAux (step b c) cs).writes+
      (ancestors (buildAux (step b c) cs).store.toFun (buildAux (step b c) cs).last).card ≤
      b.writes+(ancestors b.store.toFun b.last).card+3*(c::cs).length
    simp only [List.length_cons]
    omega

/-- The initial terminal chain consists only of the root. -/
theorem start_potential : (ancestors (start : Build N).store.toFun
    (start : Build N).last).card = 1 := by
  classical
  have hroot : ((start : Build N).store.toFun 0).link=0 := by
    exact (start_valid (N:=N)).1.root_link
  have hi : ∀ k : ℕ,
      (fun v => ((start : Build N).store.toFun v).link)^[k] 0=0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply,hroot,ih]
  have hs : ancestors (start : Build N).store.toFun (start : Build N).last = {0} := by
    ext v
    rw [mem_ancestors,Finset.mem_singleton]
    change (∃ k,(fun u => ((start : Build N).store.toFun u).link)^[k] 0=v) ↔ v=0
    constructor
    · rintro ⟨k,hk⟩
      rw [hi k] at hk
      exact hk.symm
    · intro hv
      exact ⟨0,hv.symm⟩
  rw [hs,Finset.card_singleton]

/-- Whole-builder transition-write bound, conditional on the concrete
chain-image coverage property (not yet the final semantic theorem). -/
theorem build_writes_le (xs : List (Fin 4))
    (hc : letI : NeZero (2*xs.length+1) := ⟨by omega⟩
      BuildChainCover (2*xs.length+1)) :
    (build xs).writes≤3*xs.length+1 := by
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  have h := fold_cost (start : Build (2*xs.length+1)) xs start_valid ⟨[],rfl⟩ hc
  have hpot := start_potential (N:=2*xs.length+1)
  change (build xs).writes+_ ≤ 0+_+3*xs.length at h
  rw [hpot] at h
  omega

#print axioms chain_cost_of_updates
#print axioms direct_cost
#print axioms clone_cost
#print axioms extendC_cost
#print axioms step_cost
#print axioms fold_cost
#print axioms build_writes_le
end AssemblyP1.CleanSuffixChainCost
