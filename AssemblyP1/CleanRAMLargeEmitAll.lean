import AssemblyP1.CleanRAMLargeEmit

/-! One fixed record export to all three output buffers. The representative
buffer is compacted by an actual branch on the flag register. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeEmitAll
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMLargeEmit
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM (FlatEdges)
open CleanRAMSparseAccum (FlatMem)
open CleanRAMReachMarks (boolWord)
variable {w K : ℕ}

def repList (flag : Bool) (weight train : ℕ) : List (ℕ×ℕ) :=
  if flag then [(weight,train)] else []

@[simp] theorem repList_length (flag : Bool) (weight train : ℕ) :
    (repList flag weight train).length=boolWord flag := by
  cases flag <;> rfl

def branchCode : Code := .branch 13 repCode .skip
def code : Code := .seq tripleCode (.seq holdoutCode branchCode)

theorem rep_runs (s : State w) (base weight train : ℕ) (flag : Bool)
    (h20 : regVal s 20=base) (h7 : regVal s 7=weight) (h10 : regVal s 10=train)
    (h13 : regVal s 13=boolWord flag) (hf : base+2<2^w) :
    ∃ t k,Runs branchCode s t k ∧ k≤20 ∧ FlatMem t base (repList flag weight train) ∧
      (∀ p,Outside p base (2*boolWord flag) → t.mem p=s.mem p) ∧ t.bits=s.bits ∧
      (∀ r,r≠30 → r≠31 → t.get r=s.get r) := by
  cases flag
  · have hz : (s.get 13).val=0 := h13
    refine ⟨s,2,Runs.no hz (Runs.skip _),by decide,?_,fun _ _=>rfl,rfl,fun _ _ _=>rfl⟩
    intro i hi
    simp [repList] at hi
  · have hg : (s.get 13).val≠0 := by change regVal s 13≠0; rw [h13]; decide
    obtain ⟨t,ht,hm,hframe,htb,hreg⟩ := pair_runs s base weight train 20 7 10 h20 h7 h10 (by decide) hf
    exact ⟨t,20,Runs.yes hg ht,by decide,hm,hframe,htb,hreg⟩

theorem emit_all_runs (s : State w) (edge hold rep weight freq train : ℕ)
    (tail head : Fin K) (flag : Bool)
    (h15 : regVal s 15=edge) (h19 : regVal s 19=hold) (h20 : regVal s 20=rep)
    (h8 : regVal s 8=tail.val) (h11 : regVal s 11=head.val) (h7 : regVal s 7=weight)
    (h9 : regVal s 9=freq) (h10 : regVal s 10=train) (h13 : regVal s 13=boolWord flag)
    (he : edge+3≤hold) (hh : hold+2≤rep) (hf : rep+2<2^w) :
    ∃ t k,Runs code s t k ∧ k≤68 ∧ FlatEdges t edge [(tail,head,weight)] ∧
      FlatMem t hold [(freq,weight)] ∧ FlatMem t rep (repList flag weight train) ∧
      (∀ p,Outside p edge 3 → Outside p hold 2 → Outside p rep (2*boolWord flag) →
        t.mem p=s.mem p) ∧ t.bits=s.bits ∧ (∀ r,r≠30 → r≠31 → t.get r=s.get r) := by
  obtain ⟨u,hu,hue,huf,hub,hur⟩ := triple_runs s edge tail head weight h15 h8 h11 h7 (by omega)
  have ur (r : Reg) (hr : r≠30 ∧ r≠31) : regVal u r=regVal s r := frame_reg hur r hr
  obtain ⟨v,hv,hvh,hvf,hvb,hvr⟩ := pair_runs u hold freq weight 19 9 7
    ((ur 19 (by decide)).trans h19) ((ur 9 (by decide)).trans h9)
    ((ur 7 (by decide)).trans h7) (by decide) (by omega)
  have vr (r : Reg) (hr : r≠30 ∧ r≠31) : regVal v r=regVal s r :=
    (frame_reg hvr r hr).trans (ur r hr)
  obtain ⟨t,k,ht,hk,htr,htf,htb,hreg⟩ := rep_runs v rep weight train flag
    ((vr 20 (by decide)).trans h20) ((vr 7 (by decide)).trans h7)
    ((vr 10 (by decide)).trans h10) ((vr 13 (by decide)).trans h13) hf
  have hve : FlatEdges v edge [(tail,head,weight)] := by
    apply edges_mem_frame u v edge _ hue
    intro j hj
    apply hvf
    left
    rw [encode_exact _ _ (by simp at hj; omega)]
    simp at hj
    omega
  have hte : FlatEdges t edge [(tail,head,weight)] := by
    apply edges_mem_frame v t edge _ hve
    intro j hj
    apply htf
    left
    rw [encode_exact _ _ (by simp at hj; omega)]
    simp at hj
    omega
  have hth : FlatMem t hold [(freq,weight)] := by
    apply flat_mem_frame v t hold _ hvh
    intro j hj
    apply htf
    left
    rw [encode_exact _ _ (by simp at hj; omega)]
    simp at hj
    omega
  refine ⟨t,1+27+(1+19+k),Runs.seq hu (Runs.seq hv ht),by omega,hte,hth,htr,?_,
    htb.trans (hvb.trans hub),?_⟩
  · intro p he hh hr
    rw [htf p hr,hvf p hh,huf p he]
  · intro r h30 h31
    exact (hreg r h30 h31).trans ((hvr r h30 h31).trans (hur r h30 h31))

#print axioms emit_all_runs
end AssemblyP1.CleanRAMLargeEmitAll
