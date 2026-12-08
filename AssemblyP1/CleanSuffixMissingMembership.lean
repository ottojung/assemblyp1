import AssemblyP1.CleanSuffixActualRows
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixMissingMembership
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayBuild
open CleanSuffixStepFrame CleanSuffixFinishFrame CleanSuffixStopActual
open CleanSuffixActualFrame CleanSuffixPrefix CleanSuffixLiveIndex
open CleanSuffixLinkThreshold CleanSuffixLiveChain CleanSuffixWalkTrace
open CleanSuffixEndpos CleanSuffixClassSplit CleanSuffixTerminalSemantics
open CleanSuffixStrongInvariant CleanSuffixPartitionTransport
open CleanSuffixAppendCompose CleanSuffixTransitionLayout CleanSuffixWholeInduction
open CleanSuffixActualRows CleanSuffixWalkExact CleanSuffixWalkChain
variable {N : ℕ} [NeZero N]
theorem missing_exact (b : Build N) (hb : Valid b) (c : Fin 4)
    (hcap : b.live+2≤N) (xs : Word) (ls : Fin b.live → Word)
    (hs : StrongInv b hb xs ls) : MissingExact b hb c hcap := by
  have H := complete_of_strong hs
  have hc := (spelling_iff b hb xs ls).mp hs.2.2.2.2.2.2
  have hd := (push_valid b hb hcap).link_lt
  have mono : ∀ s w t_, chainC (S0 b hcap) (b.len+1) b.last = s ++ w :: t_ →
      (S0 b hcap w).next c=none → ∀ u ∈ s, (S0 b hcap u).next c=none := by
    intro s w t he hw u hu
    have hwmem : w∈chainC (S0 b hcap) (b.len+1) b.last := by rw [he]; simp
    have humem : u∈chainC (S0 b hcap) (b.len+1) b.last := by rw [he]; exact List.mem_append.mpr (Or.inl hu)
    obtain ⟨w',hw',ha⟩ := live_of_chain b hb ((chain_push_iff b hb hcap _).mp hwmem)
    obtain ⟨u',hu',hb'⟩ := live_of_chain b hb ((chain_push_iff b hb hcap _).mp humem)
    have hp := chain_pairwise (S0 b hcap) hd (b.len+1) b.last
    rw [he,List.pairwise_append] at hp
    have hlt := hp.2.2 u hu w (by simp)
    rw [←hw',←hu',S0_old b hb hcap w',S0_old b hb hcap u'] at hlt
    have hlen : (liveForest b hb).len w' ≤ (liveForest b hb).len u' := Nat.le_of_lt hlt
    have hanc := above_by_length (liveForest b hb) ha hb' hlen
    rw [←hw',S0_old b hb hcap w'] at hw
    rw [←hu',S0_old b hb hcap u']
    exact (liveNext_none_iff b hb u' c).mp
      (next_none_upward H hc hanc c ((liveNext_none_iff b hb w' c).mpr hw))
  intro u
  unfold W
  rw [mem_missing_trace_iff_of_mono _ _ _ hd _ _ _ mono,
    chain_push_iff b hb hcap,mem_chain_iff b hb u,S0_old b hb hcap u,
    ←liveNext_none_iff b hb u c]
#print axioms missing_exact
end CleanSuffixMissingMembership
