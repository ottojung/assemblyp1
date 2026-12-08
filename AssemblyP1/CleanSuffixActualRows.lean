import AssemblyP1.CleanSuffixActualFrame

/-! Actual row update equations for the three finish branches.
Only the exact trace membership equivalences are separate obligations. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixActualRows
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayBuild
open CleanSuffixStepFrame CleanSuffixFinishFrame CleanSuffixStopActual
open CleanSuffixActualFrame CleanSuffixPrefix CleanSuffixLiveIndex
open CleanSuffixLinkThreshold CleanSuffixLiveChain CleanSuffixWalkTrace
open CleanSuffixEndpos CleanSuffixClassSplit CleanSuffixTerminalSemantics
open CleanSuffixStrongInvariant CleanSuffixPartitionTransport
open CleanSuffixAppendCompose CleanSuffixTransitionLayout CleanSuffixWholeInduction
variable {N : ℕ} [NeZero N]
variable (b : Build N) (hb : Valid b) (c : Fin 4) (hcap : b.live+2≤N)

def R (q : Fin b.live) : List (Fin N) :=
  traceC (cloned b hb c hcap q) (clone b hcap) (some (embed b hb q)) c
    (b.len+1) (stop b c hcap)

def MissingExact : Prop :=
  ∀ u : Fin b.live, embed b hb u∈W b c hcap ↔
    (liveForest b hb).Ancestor u (terminal b hb) ∧ liveNext b hb u c=none

def RedirectExact (q : Fin b.live) : Prop :=
  ∀ u : Fin b.live, embed b hb u∈R b hb c hcap q ↔
    (liveForest b hb).Ancestor u (terminal b hb) ∧ liveNext b hb u c=some q

include hb
theorem W_old (v : Fin N) (hv : v∈W b c hcap) : v.val<b.live := by
  have hm := trace_ancestor _ _ _ _ _ _ _ hv
  have hm' := (chain_push_iff b hb hcap v).mp
    ((CleanSuffixWalkExact.mem_ancestors_iff_mem_chainC (S0 b hcap)
      (push_valid b hb hcap).link_lt (S0_root_link b hb hcap)
      (b.len+1) b.last v (by rw [S0_last_len b hb hcap]; omega)).mp
      ((mem_ancestors _ _ _).mpr hm))
  obtain ⟨u,hu,_⟩ := live_of_chain b hb hm'
  rw [←hu]
  exact u.isLt

theorem R_old (q p : Fin b.live) (hp : stop b c hcap=embed b hb p)
    (ha : (liveForest b hb).Ancestor p (terminal b hb))
    (v : Fin N) (hv : v∈R b hb c hcap q) : v.val<b.live := by
  have hlinks : ∀ u : Fin N,u.val<b.live →
      (cloned b hb c hcap q u).link=(b.store.toFun u).link := by
    intro u hu
    let u' : Fin b.live := ⟨u.val,hu⟩
    have he : embed b hb u'=u := rfl
    rw [←he]
    unfold cloned
    rw [cloneState_of_ne _ _ _ _ (old_ne_clone b hb hcap u'),S1_old_link]
  obtain ⟨k,hk⟩ := (mem_ancestors _ _ _).mp ((mem_chain_iff b hb p).mpr ha)
  have h := trace_old_ancestor b.store.toFun (cloned b hb c hcap q)
    b.live (clone b hcap) (some (embed b hb q)) c (b.len+1) b.last
    (stop b c hcap) v (fun u _=>hb.1.link_lt_n u) hlinks hb.1.last_lt
    ⟨k,hk.trans hp.symm⟩ hv
  exact h.1

variable {xs z : Word} {ls : Fin b.live → Word} {q : Fin b.live} {on : Bool}
variable (C : CaseInfo b hb c hcap xs z ls q on)
include C

theorem old_row_direct (ho : on=false) (u : Fin b.live) (d : Fin 4) :
    ((step b c).store.toFun (embed b hb u)).next d=(S1 b c hcap (embed b hb u)).next d := by
  rw [step_store b c hcap,C.direct_finish ho,setLink_next]

theorem old_row_clone (ho : on=true) (u : Fin b.live) (d : Fin 4) :
    ((step b c).store.toFun (embed b hb u)).next d =
      if embed b hb u∈R b hb c hcap q ∧ d=c then some (clone b hcap)
      else (S1 b c hcap (embed b hb u)).next d := by
  rw [step_store b c hcap,C.clone_finish ho,setLink_next,setLink_next]
  unfold redirected
  rw [←runC_redirect,runC_next]
  unfold R cloned
  rw [cloneState_of_ne _ _ _ _ (old_ne_clone b hb hcap u)]

theorem current_empty (d : Fin 4) :
    ((step b c).store.toFun (cur b hcap)).next d=none := by
  have hW : cur b hcap∉W b c hcap := fun h=>Nat.lt_irrefl _ (W_old b hb c hcap _ h)
  have hS1 : (S1 b c hcap (cur b hcap)).next d=none := by
    rw [walk_next,ite_eq_right (by simp [hW]),S0,push_self]
  cases ho : on
  · rw [step_store b c hcap,C.direct_finish ho,setLink_next]
    exact hS1
  · obtain ⟨p,hp,_,ha,_⟩ := C.clone_stop ho
    have hR : cur b hcap∉R b hb c hcap q :=
      fun h=>Nat.lt_irrefl _ (R_old b hb c hcap q p hp ha _ h)
    rw [step_store b c hcap,C.clone_finish ho,setLink_next,setLink_next]
    unfold redirected
    rw [←runC_redirect,runC_next]
    change (if cur b hcap∈R b hb c hcap q ∧ d=c then _ else _)=none
    rw [ite_eq_right (by simp [hR]),cloned,cloneState_of_ne _ _ _ _
      (Ne.symm (clone_ne_cur b hcap))]
    exact hS1

theorem clone_row_copy (ho : on=true) (hR : RedirectExact b hb c hcap q)
    (d : Fin 4) :
    ((step b c).store.toFun (clone b hcap)).next d=
      ((step b c).store.toFun (embed b hb q)).next d := by
  obtain ⟨p,hp,_,ha,_⟩ := C.clone_stop ho
  have hn : clone b hcap∉R b hb c hcap q := by
    intro h
    have hlt := R_old b hb c hcap q p hp ha _ h
    change b.live+1<b.live at hlt
    omega
  have hq : embed b hb q∉R b hb c hcap q := by
    intro h
    have he := (hR q).mp h
    have ht := (liveNext_some_iff b hb q q c).mp he.2
    exact (Nat.lt_irrefl _) (hb.1.next_len _ _ _ q.isLt ht)
  rw [old_row_clone b hb c hcap C ho q d,ite_eq_right (by simp [hq])]
  rw [step_store b c hcap,C.clone_finish ho,setLink_next,setLink_next]
  unfold redirected
  rw [←runC_redirect,runC_next]
  change (if clone b hcap∈R b hb c hcap q ∧ d=c then _ else _)=_
  rw [ite_eq_right (by simp [hn]),cloned,cloneState_self]

theorem actual_rows (hl : LastStored b) (hs : StrongInv b hb xs ls)
    (hW : MissingExact b hb c hcap)
    (hR : on=true → RedirectExact b hb c hcap q) :
    TransitionLayout ls xs c q (oldEmbed b c)
      (terminal (step b c) (step_valid b c hb))
      (cloneOpt b c hb q z on C.frame) (liveNext b hb) (liveNext (step b c) (step_valid b c hb)) := by
  let b' := step b c
  let hb' := step_valid b c hb
  let cl := cloneOpt b c hb q z on C.frame
  let t := terminal b' hb'
  have ht : embed b' hb' t=cur b hcap := Fin.ext (step_last_val b c hcap)
  have hcl : ∀ j,cl=some j → on=true ∧ embed b' hb' j=clone b hcap := by
    intro j hj
    unfold cl cloneOpt at hj
    split_ifs at hj with hh
    exact ⟨hh,Fin.ext (congrArg (fun v : Fin b'.live=>v.val) (Option.some.inj hj).symm)⟩
  have hclNone : cl=none ↔ on=false := by
    cases ho : on <;> simp [cl,cloneOpt,ho]
  have H := complete_of_strong hs
  -- We only use freshness for the old labels. The terminal label is
  -- identified below from its length and the stored prefix.
  have hlast := longest_terminal b hb hl xs hs.1.symm ls hs.2.1 hs.2.2.1
  have hf (u : Fin b.live) (d : Fin 4) :
      Fresh xs c (ls u++[d]) ↔ (liveForest b hb).Ancestor u (terminal b hb) ∧ d=c := by
    rw [fresh_iff_terminal H _ _ hlast,eq_comm (a:=c)]
  have hS1 (u : Fin b.live) (d : Fin 4) :
      (S1 b c hcap (embed b hb u)).next d =
        if embed b hb u∈W b c hcap ∧ d=c then some (cur b hcap)
        else (b.store.toFun (embed b hb u)).next d := by
    rw [walk_next,S0_old b hb hcap u]
  have hFresh (u : Fin b.live) (d : Fin 4) (hn : liveNext b hb u d=none) :
      embed b hb u∈W b c hcap ∧ d=c ↔ Fresh xs c (ls u++[d]) := by
    rw [hW u,hf]
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · rintro ⟨ha,rfl⟩
      exact ⟨⟨ha,hn⟩,rfl⟩
  have hOld (u : Fin b.live) (d : Fin 4) (v : Fin b.live)
      (hn : liveNext b hb u d=some v) :
      ¬(embed b hb u∈W b c hcap ∧ d=c) := by
    rintro ⟨hm,rfl⟩
    have hh := (hW u).mp hm
    rw [hn] at hh
    exact by have h := hh.2; cases h
  have hRedirect (ho : on=true) (u : Fin b.live) (d : Fin 4) :
      embed b hb u∈R b hb c hcap q ∧ d=c ↔
      Fresh xs c (ls u++[d]) ∧ liveNext b hb u d=some q := by
    rw [hR ho u,hf]
    constructor
    · rintro ⟨⟨ha,hn⟩,rfl⟩
      exact ⟨⟨ha,rfl⟩,hn⟩
    · rintro ⟨⟨ha,rfl⟩,hn⟩
      exact ⟨⟨ha,hn⟩,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro u d hn hfr
    apply (liveNext_some_iff b' hb' (oldEmbed b c u) t d).mpr
    rw [oldEmbed_id b c hb,ht]
    have hw := (hFresh u d hn).mpr hfr
    cases ho : on
    · rw [old_row_direct b hb c hcap C ho,hS1,ite_eq_left hw]
    · rw [old_row_clone b hb c hcap C ho,hS1,ite_eq_left hw]
      rw [ite_eq_right]
      intro hr
      have hr' := (hRedirect ho u d).mp hr
      rw [hn] at hr'
      exact by have h := hr'.2; cases h
  · intro u d hn hfr
    apply (liveNext_none_iff b' hb' (oldEmbed b c u) d).mpr
    rw [oldEmbed_id b c hb]
    have hw : ¬(embed b hb u∈W b c hcap ∧ d=c) := fun h=>hfr ((hFresh u d hn).mp h)
    have hn' := (liveNext_none_iff b hb u d).mp hn
    cases ho : on
    · rw [old_row_direct b hb c hcap C ho,hS1,ite_eq_right hw,hn']
    · rw [old_row_clone b hb c hcap C ho,hS1,ite_eq_right hw,hn']
      rw [ite_eq_right]
      intro hr
      exact hfr ((hRedirect ho u d).mp hr).1
  · intro u d j hn hj hfr
    obtain ⟨ho,he⟩ := hcl j hj
    apply (liveNext_some_iff b' hb' (oldEmbed b c u) j d).mpr
    rw [oldEmbed_id b c hb,he,old_row_clone b hb c hcap C ho,ite_eq_left ((hRedirect ho u d).mpr ⟨hfr,hn⟩)]
  · intro u d v hn hnot
    apply (liveNext_some_iff b' hb' (oldEmbed b c u) (oldEmbed b c v) d).mpr
    rw [oldEmbed_id b c hb,oldEmbed_id b c hb]
    have hn' := (liveNext_some_iff b hb u v d).mp hn
    have hw := hOld u d v hn
    cases ho : on
    · rw [old_row_direct b hb c hcap C ho,hS1,ite_eq_right hw,hn']
    · rw [old_row_clone b hb c hcap C ho,hS1,ite_eq_right hw,hn']
      rw [ite_eq_right]
      intro hr
      obtain ⟨hf',he⟩ := (hRedirect ho u d).mp hr
      have hv := Option.some.inj (hn.symm.trans he)
      rcases hnot with h|h|h
      · exact h hv
      · have := hclNone.mp h
        simp [ho] at this
      · exact h hf'
  · intro d
    apply (liveNext_none_iff b' hb' t d).mpr
    rw [ht]
    exact current_empty b hb c hcap C d
  · intro j hj d
    obtain ⟨ho,he⟩ := hcl j hj
    have hEq := clone_row_copy b hb c hcap C ho (hR ho) d
    have hMap : (liveNext b' hb' j d).map (embed b' hb')=
        (liveNext b' hb' (oldEmbed b c q) d).map (embed b' hb') := by
      rw [liveNext_map,liveNext_map,he,oldEmbed_id,hEq]
    cases hj' : liveNext b' hb' j d <;>
      cases hq' : liveNext b' hb' (oldEmbed b c q) d <;>
      simp_all [Option.map_none,Option.map_some,Option.some.injEq,
        (embed_inj b' hb').eq_iff]

#print axioms W_old
#print axioms R_old
#print axioms actual_rows
end AssemblyP1.CleanSuffixActualRows
