import AssemblyP1.CleanSuffixFinalReduction

/-! Exact membership of the actual clone redirect trace, derived from
the old semantic invariant and the concrete first walk. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRedirectMembership
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayBuild CleanSuffixStep
open CleanSuffixStepFrame CleanSuffixFinishFrame CleanSuffixStopActual
open CleanSuffixActualFrame CleanSuffixPrefix CleanSuffixLiveIndex
open CleanSuffixLinkThreshold CleanSuffixLiveChain CleanSuffixWalkTrace
open CleanSuffixEndpos CleanSuffixClassSplit CleanSuffixTerminalSemantics
open CleanSuffixStrongInvariant CleanSuffixPartitionTransport CleanSuffixStopSemantics
open CleanSuffixAppendCompose CleanSuffixTransitionLayout CleanSuffixWholeInduction
open CleanSuffixActualRows CleanSuffixWalkExact CleanSuffixWalkChain
open CleanSuffixMissingMembership CleanSuffixFinalReduction CleanNearIndex
variable {N : ℕ} [NeZero N]
variable (b : Build N) (hb : Valid b) (c : Fin 4) (hcap : b.live+2≤N)

include hb in
theorem S1_valid : Inv (S1 b c hcap) (b.live+1) (b.len+1) (cur b hcap) := by
  have hS0 := push_valid b hb hcap
  have hBelow := push_linksBelow hb.1 hb.1.link_lt_n (cur:=cur b hcap) rfl
  have hl := S0_last_len b hb hcap
  have hh := walkC_ok (c:=c) (b.len+1) (S0 b hcap) b.last hS0 hBelow
    (by omega) (by omega) hb.1.last_lt
    (by rw [S0,push_self]) (by intro d; rw [S0,push_self]) rfl
  exact hh.1

theorem cloned_old_link (q u : Fin b.live) :
    (cloned b hb c hcap q (embed b hb u)).link =
      (b.store.toFun (embed b hb u)).link := by
  rw [cloned,cloneState_of_ne _ _ _ _ (old_ne_clone b hb hcap u),S1_old_link]

theorem cloned_old_len (q u : Fin b.live) :
    (cloned b hb c hcap q (embed b hb u)).len =
      (b.store.toFun (embed b hb u)).len := by
  rw [cloned,cloneState_of_ne _ _ _ _ (old_ne_clone b hb hcap u),S1_old_len]

theorem cloned_target_iff (q u : Fin b.live) (hW : MissingExact b hb c hcap) :
    (cloned b hb c hcap q (embed b hb u)).next c=some (embed b hb q) ↔
      liveNext b hb u c=some q := by
  rw [cloned,cloneState_of_ne _ _ _ _ (old_ne_clone b hb hcap u),
    walk_next,S0_old b hb hcap u]
  by_cases hw : embed b hb u∈W b c hcap
  · have hn := ((hW u).mp hw).2
    simp [hw,hn,Ne.symm (old_ne_cur b hb hcap q)]
  · simp only [hw,false_and,ite_false]
    exact (liveNext_some_iff b hb u q c).symm

theorem redirect_exact (xs z : Word) (ls : Fin b.live → Word)
    (q : Fin b.live) (on : Bool)
    (hl : LastStored b) (hs : StrongInv b hb xs ls)
    (C : CaseInfo b hb c hcap xs z ls q on) (ho : on=true) :
    RedirectExact b hb c hcap q := by
  obtain ⟨p,hp,hnext,hanc,hz⟩ := C.clone_stop ho
  let F := liveForest b hb
  let S := cloned b hb c hcap q
  have H := complete_of_strong hs
  have hold := (spelling_iff b hb xs ls).mp hs.2.2.2.2.2.2
  have hlast := longest_terminal b hb hl xs hs.1.symm ls hs.2.1 hs.2.2.1
  have hW := missing_exact b hb c hcap xs ls hs
  have hplen : (S1 b c hcap (stop b c hcap)).len+1=z.length := by
    rw [hp,S1_old_len b hb c hcap p,hz]
    simp [H.index.longest_length]
    rfl
  have hqlen : (S1 b c hcap (embed b hb q)).len=(ls q).length := by
    rw [S1_old_len b hb c hcap q,H.index.longest_length]
    rfl
  have hqrep := C.rep
  rw [hz] at hqrep
  have hzseen := C.repeated.seen
  rw [hz] at hzseen
  have hg := clone_guards _ _ H.index p q xs c hzseen hqrep
  have hlink :
      (S1 b c hcap (S1 b c hcap (embed b hb q)).link).len =
        F.len (F.link q) := by
    rw [S1_old_link b hb c hcap q]
    let u := F.link q
    have hu : embed b hb u=(b.store.toFun (embed b hb q)).link := rfl
    rw [←hu,S1_old_len b hb c hcap u]
    rfl
  have hguard : (S1 b c hcap (S1 b c hcap (embed b hb q)).link).len <
      (S1 b c hcap (stop b c hcap)).len+1 := by
    rw [hlink,hp,S1_old_len b hb c hcap p]
    exact hg.1
  have hsplit := C.split_len ho
  have hInv : Inv S (b.live+2) (b.len+1) (cur b hcap) := by
    unfold S cloned
    exact Inv.cloneState (S1_valid b hb c hcap) rfl hcap
      (by have := q.isLt; change q.val<b.live+1; omega)
      (by rw [hplen,hqlen]; exact hsplit) hguard
  have hlinks (v : Fin N) (hv : v.val<b.live) :
      (S v).link=(b.store.toFun v).link := by
    let u : Fin b.live := ⟨v.val,hv⟩
    have he : embed b hb u=v := rfl
    rw [←he]
    exact cloned_old_link b hb c hcap q u
  have hlen : (S (stop b c hcap)).len<b.len+1 := by
    rw [hp]
    change (cloned b hb c hcap q (embed b hb p)).len<b.len+1
    rw [cloned_old_len]
    exact Nat.lt_succ_of_le (hb.1.len_le _ p.isLt)
  have chain_iff (v : Fin N) :
      v∈chainC S (b.len+1) (stop b c hcap) ↔
        ∃ u : Fin b.live, embed b hb u=v ∧ F.Ancestor u p := by
    rw [←mem_ancestors_iff_mem_chainC S hInv.link_lt hInv.root_link _ _ _ hlen,
      mem_ancestors,hp]
    constructor
    · rintro ⟨k,hk⟩
      have he := iterate_agree_below (fun v=>(b.store.toFun v).link)
        (fun v=>(S v).link) b.live (fun v _=>hb.1.link_lt_n v) hlinks k
        (embed b hb p) p.isLt
      refine ⟨F.link^[k] p,?_,⟨k,rfl⟩⟩
      rw [embed_iter,←he.1,hk]
    · rintro ⟨u,rfl,k,hk⟩
      have he := iterate_agree_below (fun v=>(b.store.toFun v).link)
        (fun v=>(S v).link) b.live (fun v _=>hb.1.link_lt_n v) hlinks k
        (embed b hb p) p.isLt
      refine ⟨k,he.1.trans ?_⟩
      rw [←embed_iter,hk]
  have mono : ∀ a w t, chainC S (b.len+1) (stop b c hcap)=a++w::t →
      (S w).next c=some (embed b hb q) →
      ∀ u∈a,(S u).next c=some (embed b hb q) := by
    intro a w t he hw u hu
    have hwm : w∈chainC S (b.len+1) (stop b c hcap) := by rw [he]; simp
    have hum : u∈chainC S (b.len+1) (stop b c hcap) := by
      rw [he]; exact List.mem_append.mpr (Or.inl hu)
    obtain ⟨w',hw',hwa⟩ := (chain_iff w).mp hwm
    obtain ⟨u',hu',hua⟩ := (chain_iff u).mp hum
    have hpair := chain_pairwise S hInv.link_lt (b.len+1) (stop b c hcap)
    rw [he,List.pairwise_append] at hpair
    have hlt := hpair.2.2 u hu w (by simp)
    rw [←hw',←hu'] at hlt
    change (cloned b hb c hcap q (embed b hb w')).len <
      (cloned b hb c hcap q (embed b hb u')).len at hlt
    rw [cloned_old_len,cloned_old_len] at hlt
    have horder := above_by_length F hwa hua (Nat.le_of_lt hlt)
    rw [←hw'] at hw
    rw [←hu']
    apply (cloned_target_iff b hb c hcap q u' hW).mpr
    exact next_target_between H hold horder hua c
      ((cloned_target_iff b hb c hcap q w' hW).mp hw) hnext
  intro u
  unfold R
  change embed b hb u∈traceC S (clone b hcap) (some (embed b hb q)) c
    (b.len+1) (stop b c hcap) ↔ _
  rw [mem_traceC_iff_of_mono _ _ _ _ hInv.link_lt _ _ _ mono,
    chain_iff,cloned_target_iff b hb c hcap q u hW]
  constructor
  · rintro ⟨⟨v,hv,ha⟩,hn⟩
    have he := embed_inj b hb hv
    subst v
    exact ⟨F.ancestor_trans ha hanc,hn⟩
  · rintro ⟨ha,hn⟩
    have hseen := (next_exists_iff H hold u c).mp ⟨q,hn⟩
    have hfresh := (fresh_iff_terminal H _ _ hlast c c).mpr ⟨ha,rfl⟩
    have hle := C.repeated.max _ hseen hfresh
    rw [hz] at hle
    have hlen : F.len u≤F.len p := by
      simpa [List.length_append,H.index.longest_length] using hle
    exact ⟨⟨u,rfl,above_by_length F ha hanc hlen⟩,hn⟩

theorem cloneTraceCorrect : CloneTraceCorrect N := by
  intro b hb c hcap xs z ls q on hl hs C ho
  exact redirect_exact b hb c hcap xs z ls q on hl hs C ho

theorem suffixValid : SuffixValid :=
  suffixValid_of_clone (fun _ => cloneTraceCorrect)

theorem writes_le (xs : Word) : (build xs).writes≤3*xs.length+1 :=
  writes_of_clone (fun _ => cloneTraceCorrect) xs

#print axioms redirect_exact
#print axioms cloneTraceCorrect
#print axioms suffixValid
#print axioms writes_le
end AssemblyP1.CleanSuffixRedirectMembership
