import AssemblyP1.CleanRAMJunctionOutgoing

/-! The incoming scan handles the circular wrap by a final single-pair
iteration. The edge stream is traversed exactly once, with no copy. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionIncoming
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMJunctionSummary CleanRAMJunctionMem CleanRAMJunctionStep
open CleanRAMJunctionInputs CleanRAMJunctionInit CleanRAMJunctionScanSetup CleanRAMJunctionOutgoing
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open ResearchQuestions
variable {w K : ℕ}

def code : Code := .seq (block (shiftSetup.map Arith.instr))
  (.seq CleanRAMJunctionLoop.code (.seq (block (wrapSetup.map Arith.instr)) CleanRAMJunctionLoop.code))

theorem ids_before {G : ℕ} (s t : State w) (ptr base K : ℕ) (ids : Fin G → Fin K)
    (hi : IDsAt s ptr (List.ofFn fun r=>(ids r).val))
    (hp : ptr+G≤ base) (hf : base+2*K<2^w)
    (hm : ∀ x,Outside x base (2*K) → t.mem x=s.mem x) :
    IDsAt t ptr (List.ofFn fun r=>(ids r).val) := by
  apply ids_frame s t _ _ hi
  intro i hil
  have hi' : i<G := by simpa using hil
  apply hm
  unfold Outside
  rw [encode_exact _ _ (by omega)]
  omega

set_option maxHeartbeats 1500000 in
theorem incoming_runs (s : State w) (np ep base : ℕ) (D : DNAGenome)
    (nodes edges : Fin D.len → Fin K)
    (hr : Input s np ep base K D.len) (hw : 4<2^w)
    (hn : np+D.len≤ base) (he : ep+D.len≤ base) (hf : base+4*K<2^w)
    (hnode : IDsAt s np (List.ofFn fun r=>(nodes r).val))
    (hedge : IDsAt s ep (List.ofFn fun r=>(edges r).val))
    (hout : TableAt s base K (pairs nodes edges).reverse)
    (hin : TableAt s (base+2*K) K []) :
    ∃ t,Runs code s t (58*D.len+29) ∧ Input t np ep base K D.len ∧
      TableAt t base K (pairs nodes edges).reverse ∧
      TableAt t (base+2*K) K (incoming D nodes edges).reverse ∧
      (∀ x,Outside x (base+2*K) (2*K) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let G := D.len
  let b := base+2*K
  let ps := incoming D nodes edges
  let xs := ps.take (G-1)
  let ys := ps.drop (G-1)
  have hg : 0<G := D.len_pos
  have hps : ps.length=G := incoming_length D nodes edges
  have hxs : xs.length=G-1 := by simp [xs,hps]
  have hys : ys.length=1 := by simp [ys,hps]; omega
  have hpairs : ∀ p∈ps,p.1<K ∧ p.2<K := pairs_bound _ _
  have hx : ∀ p∈xs,p.1<K ∧ p.2<K :=
    fun p hp=>hpairs p (List.mem_of_mem_take hp)
  have hy : ∀ p∈ys,p.1<K ∧ p.2<K :=
    fun p hp=>hpairs p (List.mem_of_mem_drop hp)
  obtain ⟨u,hu,hur,hum,hub⟩ := shift_runs s np ep base K G hr hg (by omega) hf (by omega)
  have huNode := ids_frame s u np _ hnode (fun i _=>congrFun hum _)
  have huEdge := ids_frame s u ep _ hedge (fun i _=>congrFun hum _)
  have huin := CleanRAMJunctionMem.frame s u b K [] hin (fun i _=>congrFun hum _)
  obtain ⟨v,hv,hvr,hvm,hvf,hvb⟩ := CleanRAMJunctionLoop.loop_runs u (np+1) ep b K xs []
    (by rw [hxs]; exact hur) huin hx (by simp)
    (by rw [hxs]; omega) (by rw [hxs]; omega) (by dsimp [b]; omega)
    (Or.inl (by rw [hxs]; dsimp [b]; omega)) (Or.inl (by rw [hxs]; dsimp [b]; omega))
    (incoming_first u np ep D nodes edges huNode huEdge)
  rw [hxs] at hv hvr
  have hvInput := input_frame s v np ep base K G hr (fun r h=>
    (congrArg Fin.val (run_frame hv (CleanRAMJunctionLoop.preserves_high r h))).trans
      (congrArg Fin.val (run_frame hu (shift_preserves r h))))
  obtain ⟨z,hz,hzr,hzm,hzb⟩ := wrap_runs v np ep base K G hvInput hvr (by omega)
  have hvNode := ids_before u v np b K nodes huNode (by dsimp [b]; omega) (by dsimp [b]; omega) hvf
  have hvEdge := ids_before u v ep b K edges huEdge (by dsimp [b]; omega) (by dsimp [b]; omega) hvf
  have hzNode := ids_frame v z np _ hvNode (fun i _=>congrFun hzm _)
  have hzEdge := ids_frame v z ep _ hvEdge (fun i _=>congrFun hzm _)
  have hvDone : TableAt v b K xs.reverse := by simpa using hvm
  have hzDone := CleanRAMJunctionMem.frame v z b K xs.reverse hvDone (fun i _=>congrFun hzm _)
  obtain ⟨t,ht,_,htm,htf,htb⟩ := CleanRAMJunctionLoop.loop_runs z np (ep+(G-1)) b K ys xs.reverse
    (by rw [hys]; exact hzr) hzDone hy (fun p hp=>(hx p (List.mem_reverse.mp hp)).2)
    (by rw [hys]; omega) (by rw [hys]; omega) (by dsimp [b]; omega)
    (Or.inl (by rw [hys]; dsimp [b]; omega)) (Or.inl (by rw [hys]; dsimp [b]; omega))
    (incoming_last z np ep D nodes edges hzNode hzEdge)
  rw [hys] at ht
  have htInput := input_frame v t np ep base K G hvInput (fun r h=>
    (congrArg Fin.val (run_frame ht (CleanRAMJunctionLoop.preserves_high r h))).trans
      (congrArg Fin.val (run_frame hz (wrap_preserves r h))))
  have htFrame (x : Word w) (hx : Outside x b (2*K)) : t.mem x=s.mem x := by
    rw [htf _ hx,hzm,hvf _ hx,hum]
  have hrev : ys.reverse++xs.reverse=ps.reverse := by
    rw [←List.reverse_append]
    exact congrArg List.reverse (List.take_append_drop (G-1) ps)
  rw [hrev] at htm
  have hrun := Runs.seq hu (Runs.seq hv (Runs.seq hz ht))
  refine ⟨t,?_,htInput,?_,htm,htFrame,htb.trans (hzb.trans (hvb.trans hub))⟩
  · have hcost : 1+17+(1+(58*(G-1)+1)+(1+7+(58*1+1)))=58*G+29 := by omega
    rw [←hcost]
    exact hrun
  · apply CleanRAMJunctionMem.frame s t base K _ hout
    intro i hi
    apply htFrame
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    dsimp [b]
    omega

#print axioms incoming_runs
end AssemblyP1.CleanRAMJunctionIncoming
