import AssemblyP1.CleanRAMLargeGuard
import AssemblyP1.CleanRAMGraphLengthFrame

/-! Compose the actual representative minimum, logarithm and arithmetic
guard. The graph acceptance bit is an input, not a connectivity oracle:
the strong graph controller supplies it. The header supplies n,t,L.
All arithmetic bounds below are derived from the input dimensions. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeCap
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMReachMarks (boolWord)
open CleanGuardedLengthScan CleanSharedLogScan CleanGuardWordBounds CleanGuardSuccess
open CleanIntegerArithmetic CleanLocalFilter CleanScoreWidth
variable {L K : ℕ}

def setup : List Arith := [.imm 7 3,.bin .div 17 0 7]
def setupCode : Code := block (setup.map Arith.instr)
def code : Code := .seq setupCode (.seq CleanRAMLargeMinimumEntry.code
  (.seq CleanRAMLargeLogBound.code CleanRAMLargeGuard.code))

theorem rep_le (a : Array (Arc L K)) (flag : Arc L K → Bool) (m : ℕ)
    (h : ∀ e∈a.toList,e.entry.second ≤ m) : repMinimum a.toList flag ≤ m := by
  unfold repMinimum
  apply CleanActualWordBounds.minimumPairs_le
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact h e (List.mem_filter.mp he).1

theorem option_word (b : Bool) (h : ℕ) :
    (if boolWord b=1 then some h else none)=(if b then some h else none) := by
  cases b <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1800000 in
theorem cap_runs (n t : ℕ) (s : State (width n L)) (lo hi arc p : ℕ)
    (a : Array (Arc L K)) (observed : Arc L K → ℕ) (flag : Arc L K → Bool) (accepted : Bool)
    (h0 : regVal s 0=n) (h1 : regVal s 1=t) (h31 : regVal s 31=L)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h28 : regVal s 28=a.size)
    (h29 : regVal s 29=boolWord accepted)
    (hL : 2≤L) (ht : 0<t) (htb : t≤n+5) (hE : a.size≤n)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (haFit : arc+7*a.size<2^width n L) (hpFit : p+2*capacity a+1<2^width n L)
    (hsecond : ∀ e∈a.toList,e.entry.second ≤ n/3)
    (hobs : ∀ j : Fin a.size,observed (arcAt a j)≤n/3) :
    ∃ u k,Runs code s u k ∧ k≤54*a.size+12*Nat.log 2 (n+L+2)+125 ∧
      (if regVal u 3=1 then some (regVal u 4) else none)=capForLarge n t a.toList flag accepted ∧
      regVal u 12=repMinimum a.toList flag ∧
      regVal u 17=n/3 ∧
      (∀ r∈[(0 : Reg),1,14,16,18,19,20,21,24,27,28,29,30,31],regVal u r=regVal s r) ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  let k := repMinimum a.toList flag
  have hk : k≤n/3 := rep_le a flag _ hsecond
  have hh := lengthCap_bound n k
  obtain ⟨hd,hpow⟩ := power_bound n L hL
  have hpow2 : 2^(W n L)≤2^width n L := by
    unfold width
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hwide : 2*(n+L+2)<2^width n L := by
    have h2 : 2*2^W n L≤2^width n L := by
      rw [←pow_succ']
      unfold width
      apply Nat.pow_le_pow_right (by decide)
      have h : 0<W n L := by
        by_contra! h
        simp [show W n L=0 by omega] at hpow
      omega
    omega
  have hc : 16<2^width n L := by omega
  obtain ⟨hs,hw,hr,_,_,_,hmul,hkfit⟩ :=
    guards_fit n L t (lengthCap (n/3) k) a.size k hL htb hh hE (by omega)
  have hlog := Nat.log_le_self 2 (n+L+2)
  have hsum : a.size+(Nat.log 2 (n+L+2)+1)<2^width n L := by omega
  have hf : Safe (width n L) setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,
      show 3<2^width n L by omega,show n/3<2^width n L by omega]
  obtain ⟨v,hv,hvr,hvm,hvb⟩ := block_refines setup s hf
  have hv17 : regVal v 17=n/3 := by
    rw [hvr]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0]
  have hvreg (r : Reg) (hr : r≠7 ∧ r≠17) : regVal v r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame hv
    simp [setup,block,preserves,preservesInstr,Arith.instr,hr.1,hr.2]
  have hva := CleanRAMPayloadCapacity.arcs_mem s v lo hi arc a.toList ha hvm
  have hvd : DenseAt v p a observed flag := by intro j; rw [hvm]; exact hm j
  obtain ⟨q,j,hq,hj,hq12,hqm,hqb⟩ := CleanRAMLargeMinimumEntry.minimum_runs
    v lo hi arc p (n/3) a observed flag ((hvreg 16 (by decide)).trans h16)
    ((hvreg 14 (by decide)).trans h14) ((hvreg 28 (by decide)).trans h28) hv17
    (by omega) (by omega) hva hvd haFit hpFit hsecond (fun i=>(hobs i).trans_lt (by omega))
  have hqreg (r : Reg) (hr : r∈[(0 : Reg),1,14,16,17,18,19,20,21,24,27,28,29,30,31]) :
      regVal q r=regVal v r := by
    apply congrArg Fin.val
    apply run_frame hq
    have hframe : ∀ r∈[(0 : Reg),1,14,16,17,18,19,20,21,24,27,28,29,30,31],
        preserves r CleanRAMLargeMinimumEntry.code := by
      intro r hr'
      simp at hr'
      rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (refine ⟨?_,CleanRAMLargeMinimumEntry.loop_preserves _ (by decide),?_⟩ <;>
          simp [CleanRAMLargeMinimumEntry.setup,CleanRAMLargeMinimumEntry.finish,block,preserves,preservesInstr])
    exact hframe r hr
  obtain ⟨z,i,hz,hi,hz15,hz14,hz12,hzr,hzm,hzb⟩ :=
    CleanRAMLargeLogBound.log_bound_runs q n L
      ((hqreg 0 (by decide)).trans ((hvreg 0 (by decide)).trans h0))
      ((hqreg 31 (by decide)).trans ((hvreg 31 (by decide)).trans h31)) hwide
  have hzreg (r : Reg) (hr : r∈[(0 : Reg),1,16,17,18,19,20,21,24,27,28,29,30,31]) :
      regVal z r=regVal v r := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (hzr _ (by decide)).trans (hqreg _ (by decide))
  obtain ⟨u,hu,hu4,hu3,hum,hub⟩ := CleanRAMLargeGuard.guard_runs z n L t a.size k accepted
    ((hzreg 0 (by decide)).trans ((hvreg 0 (by decide)).trans h0))
    ((hzreg 31 (by decide)).trans ((hvreg 31 (by decide)).trans h31))
    ((hzreg 1 (by decide)).trans ((hvreg 1 (by decide)).trans h1))
    ((hzreg 28 (by decide)).trans ((hvreg 28 (by decide)).trans h28))
    hz15 (hz12.trans hq12)
    ((hzreg 29 (by decide)).trans ((hvreg 29 (by decide)).trans h29))
    hL ht hc (widen (by decide : 8≤16) hs) (widen (by decide : 8≤16) hmul)
    (widen (by decide : 8≤16) hkfit) hsum (widen (by decide : 8≤16) hw)
    (widen (by decide : 8≤16) hr)
  have hureg (r : Reg) (hr : r∈[(0 : Reg),1,12,14,16,17,18,19,20,21,24,27,28,29,30,31]) :
      regVal u r=regVal z r := by
    apply congrArg Fin.val
    apply run_frame hu
    have hframe : ∀ r∈[(0 : Reg),1,12,14,16,17,18,19,20,21,24,27,28,29,30,31],
        preserves r CleanRAMLargeGuard.code := by
      intro r hr'
      simp at hr'
      rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [CleanRAMLargeGuard.code,CleanRAMLargeGuard.acode,CleanRAMLargeGuard.stat,
          CleanRAMLargeGuard.cap,CleanRAMLargeGuard.work,block,preserves,preservesInstr,Arith.instr]
    exact hframe r hr
  refine ⟨u,1+5+(1+j+(1+i+59)),Runs.seq hv (Runs.seq hq (Runs.seq hz hu)),by omega,
    ?_,(hureg 12 (by decide)).trans (hz12.trans hq12),
    (hureg 17 (by decide)).trans ((hzreg 17 (by decide)).trans hv17),
    ?_,hum.trans (hzm.trans (hqm.trans hvm)),hub.trans (hzb.trans (hqb.trans hvb))⟩
  · rw [hu3,hu4,option_word]
    exact CleanRAMLargeGuard.option_eq n t a.toList flag accepted
  · intro r hr'
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr'
    rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first
      | exact (hureg 14 (by decide)).trans (hz14.trans ((hqreg 14 (by decide)).trans (hvreg 14 (by decide))))
      | exact (hureg _ (by decide)).trans ((hzreg _ (by decide)).trans (hvreg _ (by decide)))

#print axioms cap_runs
end AssemblyP1.CleanRAMLargeCap
