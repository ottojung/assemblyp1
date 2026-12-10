import AssemblyP1.CleanRAMJunctionScanSetup

/-! Construct the outgoing table and leave the incoming table zeroed.
Both scratch regions are explicitly initialized, and the source
class-ID arrays remain intact. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionOutgoing
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMJunctionSummary CleanRAMJunctionMem CleanRAMJunctionStep
open CleanRAMJunctionInit CleanRAMJunctionInputs
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
variable {w G K : ℕ}

def code : Code := .seq CleanRAMJunctionInit.code CleanRAMJunctionLoop.code

theorem ids_frame (s t : State w) (ptr : ℕ) (xs : List ℕ)
    (hm : IDsAt s ptr xs) (hf : ∀ i<xs.length,t.mem (encode w (ptr+i))=s.mem (encode w (ptr+i))) :
    IDsAt t ptr xs := by
  intro i hi
  rw [hf _ hi]
  exact hm i hi

theorem outgoing_runs (s : State w) (np ep base : ℕ) (nodes edges : Fin G → Fin K)
    (hr : Input s np ep base K G) (hw : 4<2^w)
    (hn : np+G≤base) (he : ep+G≤base) (hf : base+4*K<2^w)
    (hnode : IDsAt s np (List.ofFn fun r=>(nodes r).val))
    (hedge : IDsAt s ep (List.ofFn fun r=>(edges r).val)) :
    ∃ t,Runs code s t (32*K+58*G+27) ∧ Input t np ep base K G ∧
      TableAt t base K (pairs nodes edges).reverse ∧ TableAt t (base+2*K) K [] ∧
      (∀ x,Outside x base (4*K) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,huInput,hur,huout,huin,huf,hub⟩ := init_runs s np ep base K G hr hw hf
  have hnu : IDsAt u np (List.ofFn fun r=>(nodes r).val) := by
    apply ids_frame s u _ _ hnode
    intro i hi
    have hi' : i<G := by simpa using hi
    apply huf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega
  have heu : IDsAt u ep (List.ofFn fun r=>(edges r).val) := by
    apply ids_frame s u _ _ hedge
    intro i hi
    have hi' : i<G := by simpa using hi
    apply huf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega
  have hi := outgoing_at u np ep nodes edges hnu heu
  have hlen := pairs_length nodes edges
  obtain ⟨t,ht,_,htout,htf,htb⟩ := CleanRAMJunctionLoop.loop_runs u np ep base K
    (pairs nodes edges) [] (by rwa [hlen]) huout (pairs_bound nodes edges) (by simp)
    (by rw [hlen]; omega) (by rw [hlen]; omega) (by omega)
    (Or.inl (by rwa [hlen])) (Or.inl (by rwa [hlen])) hi
  rw [hlen] at ht
  have htInput := input_frame u t np ep base K G huInput
    (fun r h=>congrArg Fin.val (run_frame ht (CleanRAMJunctionLoop.preserves_high r h)))
  refine ⟨t,?_,htInput,by simpa using htout,?_,?_,htb.trans hub⟩
  · have hcost : 1+(32*K+25)+(58*G+1)=32*K+58*G+27 := by omega
    rw [←hcost]
    exact Runs.seq hu ht
  · apply CleanRAMJunctionMem.frame u t _ _ [] huin
    intro i hi'
    apply htf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega
  · intro x hx
    rw [htf _ (by unfold Outside at *; omega),huf _ hx]

#print axioms outgoing_runs
end AssemblyP1.CleanRAMJunctionOutgoing
