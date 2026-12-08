import AssemblyP1.CleanSuffixFinishFrame
import AssemblyP1.CleanSuffixWalkExact

/-! Identify the actual missing-walk stop as the longest repeated suffix,
including the all-missing root branch. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixStopActual
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixStep CleanSuffixArrayBuild
open CleanSuffixStepFrame CleanSuffixFinishFrame CleanSuffixPrefix CleanSuffixLiveChain
open CleanSuffixWalkTrace CleanSuffixWalkChain CleanSuffixWalkExact
open CleanSuffixEndpos CleanSuffixClassSplit CleanSuffixStopSemantics
open CleanSuffixPartitionTransport CleanSuffixLinkThreshold CleanSuffixLiveIndex
open CleanSuffixStrongInvariant CleanSuffixTerminalSemantics CleanSuffixAppendCompose
open CleanSuffixTransitionLayout
variable {N : ℕ} [NeZero N]

theorem chain_pairwise (S : Store N) (hd : Descending S) (f : ℕ) (p : Fin N) :
    (chainC S f p).Pairwise (fun u v => (S v).len < (S u).len) := by
  induction f generalizing p with
  | zero => simp [chainC]
  | succ f ih =>
    by_cases hp : p=0
    · simp [chainC,hp]
    · rw [chainC_succ_of_ne hp,List.pairwise_cons]
      exact ⟨fun v hv => chainC_len_lt_of_mem_link S hd f p v hp hv,ih _⟩

theorem higher_in_prefix (S : Store N) (hd : Descending S) (f : ℕ) (p w u : Fin N)
    (a rest : List (Fin N)) (he : chainC S f p=a++w::rest)
    (hu : u∈chainC S f p) (hlen : (S w).len<(S u).len) : u∈a := by
  have hp := chain_pairwise S hd f p
  rw [he,List.pairwise_append,List.pairwise_cons] at hp
  rw [he,List.mem_append,List.mem_cons] at hu
  rcases hu with hu|rfl|hu
  · exact hu
  · omega
  · have := hp.2.1.1 u hu
    omega

variable (b : Build N) (hb : Valid b) (c : Fin 4) (hcap : b.live+2≤N)

def S0 : Store N := push b.store.toFun (cur b hcap) b.len
def W : List (Fin N) := traceC (S0 b hcap) (cur b hcap) none c (b.len+1) b.last
include hb

theorem push_valid : Inv (S0 b hcap) (b.live+1) (b.len+1) (cur b hcap) :=
  push_inv hb.1 rfl (by omega)

theorem S0_old (u : Fin b.live) : S0 b hcap (embed b hb u)=b.store.toFun (embed b hb u) :=
  push_of_ne (old_ne_cur b hb hcap u) b.len

theorem S0_last_len : (S0 b hcap b.last).len=b.len := by
  have hne : b.last≠cur b hcap := by
    intro h
    have he := congrArg (fun i : Fin N => i.val) h
    have hh := hb.1.last_lt
    change b.last.val=b.live at he
    omega
  rw [S0,push_of_ne hne]
  exact hb.1.last_len

theorem S0_root_link : (S0 b hcap 0).link=0 := (push_valid b hb hcap).root_link

theorem chain_push_iff (v : Fin N) :
    v∈chainC (S0 b hcap) (b.len+1) b.last ↔ v∈ancestors b.store.toFun b.last := by
  rw [←mem_ancestors_iff_mem_chainC _ (push_valid b hb hcap).link_lt
    (S0_root_link b hb hcap) _ _ _ (by rw [S0_last_len b hb hcap]; omega)]
  rw [mem_ancestors,mem_ancestors]
  have he (u : Fin N) (hu : u.val<b.live) :
      (S0 b hcap u).link=(b.store.toFun u).link := by
    unfold S0
    rw [push_of_ne (by intro h; rw [h] at hu; exact Nat.lt_irrefl _ hu)]
  constructor <;> rintro ⟨k,hk⟩
  · have hh := iterate_agree_below (fun u => (b.store.toFun u).link)
      (fun u => (S0 b hcap u).link) b.live (fun u _=>hb.1.link_lt_n u)
      he k b.last hb.1.last_lt
    exact ⟨k,hh.1.symm.trans hk⟩
  · have hh := iterate_agree_below (fun u => (b.store.toFun u).link)
      (fun u => (S0 b hcap u).link) b.live (fun u _=>hb.1.link_lt_n u)
      he k b.last hb.1.last_lt
    exact ⟨k,hh.1.trans hk⟩

omit hb in
theorem walk_next (v : Fin N) (d : Fin 4) :
    (S1 b c hcap v).next d =
      if v∈W b c hcap ∧ d=c then some (cur b hcap) else (S0 b hcap v).next d := by
  unfold S1 CleanSuffixFinishFrame.walk W S0
  rw [←runC_walk,runC_next]

/-- The actual walk either exhausts the old chain or stops at a genuine
old transition. In the latter case all longer terminal states failed
the old transition test (their rows were missing). -/
theorem actual_stop (xs : Word) (ls : Fin b.live → Word)
    (hl : LastStored b) (h : StrongInv b hb xs ls) :
    ((S1 b c hcap (stop b c hcap)).next c=some (cur b hcap) ∧ RepeatedSuffix xs c []) ∨
    ∃ p q : Fin b.live,
      stop b c hcap=embed b hb p ∧
      (S1 b c hcap (stop b c hcap)).next c=some (embed b hb q) ∧
      RepeatedSuffix xs c (ls p++[c]) ∧ Rep (liveForest b hb) ls q (ls p++[c]) ∧
      liveNext b hb p c=some q ∧ (liveForest b hb).Ancestor p (terminal b hb) := by
  have H := complete_of_strong h
  have hNext := (spelling_iff b hb xs ls).mp h.2.2.2.2.2.2
  have hlast := longest_terminal b hb hl xs h.1.symm ls h.2.1 h.2.2.1
  have hclass : ∀ v w, Rep (liveForest b hb) ls v w → EndposEq xs w (ls v) :=
    fun v w hw => (rep_iff_class H v w).mp hw
  have hf := stopC_first_fail (S0 b hcap) (cur b hcap) none c
    (push_valid b hb hcap).link_lt (S0_root_link b hb hcap) (b.len+1) b.last
    (by rw [S0_last_len b hb hcap]; omega)
  rw [stopC,runC_walk] at hf
  change (W b c hcap=chainC (S0 b hcap) (b.len+1) b.last ∧
    stop b c hcap=0 ∧ (S0 b hcap 0).next c=none ∧ (0 : Fin N)∈W b c hcap) ∨ _ at hf
  rcases hf with ⟨hW,hstop,hroot,hmem⟩|⟨rest,he,hfail,hnot⟩
  · left
    constructor
    · rw [walk_next,hstop,ite_eq_left ⟨hmem,rfl⟩]
    · apply all_missing_repeated _ _ H.index (terminal b hb) xs c hlast hclass
      intro u hu
      have hmem' := (chain_push_iff b hb hcap _).mpr ((mem_chain_iff b hb u).mpr hu)
      rw [←hW] at hmem'
      have hn := trace_original_test (S0 b hcap) (cur b hcap) none c
        (b.len+1) b.last (embed b hb u) (push_valid b hb hcap).link_lt hmem'
      rw [S0_old b hb hcap u] at hn
      exact (next_none_iff H hNext u c).mp ((liveNext_none_iff b hb u c).mpr hn)
  · right
    change chainC (S0 b hcap) (b.len+1) b.last=W b c hcap++stop b c hcap::rest at he
    change (S0 b hcap (stop b c hcap)).next c≠none at hfail
    change stop b c hcap∉W b c hcap at hnot
    have hpMem : stop b c hcap∈chainC (S0 b hcap) (b.len+1) b.last := by rw [he]; simp
    obtain ⟨p,hp,hpAnc⟩ := live_of_chain b hb ((chain_push_iff b hb hcap _).mp hpMem)
    obtain ⟨qN,hqN⟩ := Option.ne_none_iff_exists'.mp hfail
    rw [←hp,S0_old b hb hcap p] at hqN
    let q : Fin b.live := ⟨qN.val,hb.1.next_lt _ _ _ p.isLt hqN⟩
    have hq : embed b hb q=qN := rfl
    have hqn : liveNext b hb p c=some q := (liveNext_some_iff b hb p q c).mpr (by rwa [hq])
    have hrep := next_target_rep H hNext p q c hqn
    refine ⟨p,q,hp.symm,?_,?_,hrep,hqn,hpAnc⟩
    · rw [walk_next,ite_eq_right (by simp [hnot]),←hp,S0_old b hb hcap p,hqN,hq]
    · apply first_existing_repeated _ _ H.index (terminal b hb) p xs c hlast hclass hpAnc
        ((next_exists_iff H hNext p c).mp ⟨q,hqn⟩)
      intro u hu hlen
      have hum := (chain_push_iff b hb hcap _).mpr ((mem_chain_iff b hb u).mpr hu)
      have hp' : (S0 b hcap (stop b c hcap)).len<(S0 b hcap (embed b hb u)).len := by
        rw [←hp,S0_old b hb hcap p,S0_old b hb hcap u]
        exact hlen
      have hw := higher_in_prefix (S0 b hcap) (push_valid b hb hcap).link_lt _
        b.last (stop b c hcap) (embed b hb u) (W b c hcap) rest he hum hp'
      have hn := trace_original_test (S0 b hcap) (cur b hcap) none c
        (b.len+1) b.last (embed b hb u) (push_valid b hb hcap).link_lt hw
      rw [S0_old b hb hcap u] at hn
      exact (next_none_iff H hNext u c).mp ((liveNext_none_iff b hb u c).mpr hn)

#print axioms actual_stop
end AssemblyP1.CleanSuffixStopActual
