import AssemblyP1.CleanRAMBooth

/-! The empty-junction case reads one edge ID at the actual Booth
minimum index and stores it as the canonical single representative. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepFallback
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement
open CleanRAMJunctionInputs
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open ResearchQuestions CleanConcreteComposition
variable {w K : ℕ}

def emitSetup : List Arith := [.bin .add 5 25 17]
def emitStore : List Instr := [.load 7 5,.store 30 7]
def emitFinish : List Arith := [.imm 18 1,.bin .add 29 30 18]
def emitCode : Code := .seq (block (emitSetup.map Arith.instr))
  (.seq (block emitStore) (block (emitFinish.map Arith.instr)))
def code : Code := .seq CleanRAMBooth.code emitCode

theorem emit_runs (s : State w) (ep dst G : ℕ) (edges : Fin G → Fin K) (i : Fin G)
    (h25 : regVal s 25=ep) (h30 : regVal s 30=dst) (h17 : regVal s 17=i.val)
    (he : ep+G<2^w) (hd : dst+1<2^w)
    (hm : IDsAt s ep (List.ofFn fun r=>(edges r).val)) :
    ∃ t,Runs emitCode s t 15 ∧ regVal t 18=1 ∧ regVal t 29=dst+1 ∧
      IDsAt t dst [(edges i).val] ∧
      (∀ x,Outside x dst 1 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hi := i.isLt
  have ha : ep+i.val<2^w := by omega
  have hs : Safe w emitSetup (regVal s) := by
    simp [emitSetup,Safe,Arith.result,natEval,h25,h17,ha]
  obtain ⟨u,hu,hreg,hum,hub⟩ := block_refines emitSetup s hs
  have hu5 : regVal u 5=ep+i.val := by
    rw [hreg]; simp [emitSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h25,h17]
  have hu30 : regVal u 30=dst := by rw [hreg]; simp [emitSetup,calculate,Arith.update,Arith.dst,h30]
  let z := (Instr.load 7 5).exec u
  let v := (Instr.store 30 7).exec z
  have hz7 : z.get 7=encode w (edges i).val := by
    change (u.put 7 (u.mem (u.get 5))).get 7=_
    rw [get_put_same,get_of_regVal u 5 _ hu5 ha,hum]
    exact id_at s ep edges hm i
  have hz30 : regVal z 30=dst := by
    change regVal (u.put 7 (u.mem (u.get 5))) 30=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu30
  have hvm : v.mem=Function.update s.mem (encode w dst) (encode w (edges i).val) := by
    change Function.update u.mem (z.get 30) (z.get 7)=_
    rw [get_of_regVal z 30 _ hz30 (by omega),hz7,hum]
  have hv30 : regVal v 30=dst := hz30
  have h1 : 1<2^w := by omega
  have hsafe : Safe w emitFinish (regVal v) := by
    simp [emitFinish,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv30,h1,hd]
  obtain ⟨t,ht,htreg,htm,htb⟩ := block_refines emitFinish v hsafe
  have ht18 : regVal t 18=1 := by
    rw [htreg]; simp [emitFinish,calculate,Arith.result,Arith.update,Arith.dst,natEval]
  have ht29 : regVal t 29=dst+1 := by
    rw [htreg]; simp [emitFinish,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv30]
  refine ⟨t,Runs.seq hu (Runs.seq (block_runs emitStore u) ht),ht18,ht29,?_,?_,htb.trans hub⟩
  · intro j hj
    have hj' : j=0 := by simp at hj; omega
    subst j
    simp only [Nat.add_zero,List.getElem_cons_zero]
    rw [htm,hvm,Function.update_self]
  · intro x hx
    rw [htm,hvm,Function.update_of_ne]
    intro heq
    have hh := congrArg Fin.val heq
    rw [encode_exact _ _ (by omega)] at hh
    unfold Outside at hx
    omega

theorem fallback_runs (s : State w) (D : DNAGenome) (src ep dst L : ℕ)
    (edges : Fin D.len → Fin K)
    (h28 : regVal s 28=D.len) (h31 : regVal s 31=src)
    (h25 : regVal s 25=ep) (h30 : regVal s 30=dst)
    (hf : src+D.len<2^w) (hw : 4*D.len+4<2^w) (he : ep+D.len<2^w) (hd : dst+1<2^w)
    (hD : ReadAt s src D.sym) (hm : IDsAt s ep (List.ofFn fun r=>(edges r).val)) :
    ∃ t k,Runs code s t k ∧ k≤216*D.len+44 ∧ regVal t 18=1 ∧ regVal t 29=dst+1 ∧
      IDsAt t dst [(edges (minStart L D)).val] ∧
      (∀ x,Outside x dst 1 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,j,hu,hj,hu17,hum,hub⟩ := CleanRAMBooth.booth_runs s D src h28 h31 hw hf hD
  have hu25 := (congrArg Fin.val (run_frame hu (CleanRAMBooth.booth_preserves 25 (by decide)))).trans h25
  have hu30 := (congrArg Fin.val (run_frame hu (CleanRAMBooth.booth_preserves 30 (by decide)))).trans h30
  have hum' := CleanRAMJunctionOutgoing.ids_frame s u ep _ hm (fun i _=>congrFun hum _)
  obtain ⟨t,ht,ht18,ht29,htout,htf,htb⟩ := emit_runs u ep dst D.len edges (minStart L D) hu25 hu30
    hu17 he hd hum'
  exact ⟨t,1+j+15,Runs.seq hu ht,by omega,ht18,ht29,htout,
    fun x hx=>(htf x hx).trans (congrFun hum x),htb.trans hub⟩

#print axioms fallback_runs
end AssemblyP1.CleanRAMRepFallback
