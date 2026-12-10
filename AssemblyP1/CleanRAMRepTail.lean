import AssemblyP1.CleanRAMRepFallback

/-! Compute the actual number of selected representatives and execute
Booth only on the empty list. Both branches return the source repIndices
list and its count. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepTail
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame CleanRAMPlacement
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanNearIndex CleanConcreteComposition ResearchQuestions
variable {w K : ℕ}

def countCode : Code := .prim (.bin .sub 18 29 30)
def chooseCode : Code := .branch 18 .skip CleanRAMRepFallback.code
def code : Code := .seq countCode chooseCode

theorem count_runs (s : State w) (dst len : ℕ)
    (h29 : regVal s 29=dst+len) (h30 : regVal s 30=dst) :
    ∃ t,Runs countCode s t 1 ∧ regVal t 18=len ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let t := (Instr.bin .sub 18 29 30).exec s
  have ht18 : regVal t 18=len := by
    change regVal (s.put 18 (CleanRAMArithmetic.sub (s.get 29) (s.get 30))) 18=_
    rw [at_put_same,sub_exact]
    change regVal s 29-regVal s 30=_
    rw [h29,h30]
    omega
  exact ⟨t,Runs.prim _ _,ht18,rfl,rfl⟩

theorem tail_runs (s : State w) (D : DNAGenome) (src ep dst L : ℕ)
    (nodes edges : Fin D.len → Fin K)
    (h28 : regVal s 28=D.len) (h31 : regVal s 31=src)
    (h25 : regVal s 25=ep) (h30 : regVal s 30=dst)
    (h29 : regVal s 29=dst+(junctionIndices D nodes edges).length)
    (hf : src+D.len<2^w) (hw : 4*D.len+4<2^w) (he : ep+D.len<2^w) (hd : dst+D.len<2^w)
    (hD : ReadAt s src D.sym) (hm : IDsAt s ep (List.ofFn fun r=>(edges r).val))
    (hout : IDsAt s dst (junctionIndices D nodes edges)) :
    let ys := repIndices minStart L D nodes edges
    ∃ t k,Runs code s t k ∧ k≤216*D.len+47 ∧
      regVal t 18=ys.length ∧ regVal t 29=dst+ys.length ∧ IDsAt t dst ys ∧
      (∀ x,Outside x dst ys.length → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  have hG := D.len_pos
  obtain ⟨u,hu,hu18,hum,hub⟩ := count_runs s dst _ h29 h30
  have hp (r : Reg) (hne : r≠18) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (by simpa [countCode,preserves,preservesInstr] using hne))
  cases hJ : junctionIndices D nodes edges with
  | nil =>
    have hz : (u.get 18).val=0 := by change regVal u 18=0; rw [hu18,hJ]; rfl
    obtain ⟨t,k,ht,hk,ht18,ht29,htout,htf,htb⟩ :=
      CleanRAMRepFallback.fallback_runs u D src ep dst L edges
        ((hp 28 (by decide)).trans h28) ((hp 31 (by decide)).trans h31)
        ((hp 25 (by decide)).trans h25) ((hp 30 (by decide)).trans h30) hf hw he (by omega)
        (by intro i; rw [hum]; exact hD i)
        (CleanRAMJunctionOutgoing.ids_frame s u ep _ hm (fun i _=>congrFun hum _))
    have hrep : repIndices minStart L D nodes edges=[(edges (minStart L D)).val] := by simp [repIndices,hJ]
    rw [hrep]
    exact ⟨t,1+1+(1+k),Runs.seq hu (Runs.no hz ht),by omega,ht18,ht29,htout,
      fun x hx=>(htf x hx).trans (congrFun hum x),htb.trans hub⟩
  | cons e es =>
    have hgo : (u.get 18).val≠0 := by change regVal u 18≠0; rw [hu18,hJ]; simp
    have hrep : repIndices minStart L D nodes edges=e::es := by simp [repIndices,hJ]
    rw [hrep]
    exact ⟨u,4,Runs.seq hu (Runs.yes hgo (Runs.skip u)),by omega,by rwa [hJ] at hu18,
      by rw [hp 29 (by decide),h29,hJ],
      CleanRAMJunctionOutgoing.ids_frame s u dst _ (by rw [←hJ]; exact hout) (fun i _=>congrFun hum _),
      fun x _=>congrFun hum x,hub⟩

#print axioms tail_runs
end AssemblyP1.CleanRAMRepTail
