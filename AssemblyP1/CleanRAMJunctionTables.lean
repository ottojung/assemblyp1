import AssemblyP1.CleanRAMJunctionIncoming

/-! Produce both exact source junction-flag tables. The extra last-edge
word per vertex remains scratch; the consumer reads only the flags. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionTables
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMJunctionSummary CleanRAMJunctionMem CleanRAMJunctionInit
open CleanRAMJunctionInputs CleanRAMJunctionOutgoing CleanRAMJunctionIncoming
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanLocalJunctions
open ResearchQuestions
variable {w K : ℕ}

def FlagMem (s : State w) (base K : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ v<K,s.mem (encode w (base+2*v+1))=encode w (flagWord (f v))

def outFlags (D : DNAGenome) (nodes edges : Fin D.len → Fin K) (v : ℕ) : Bool :=
  (cell (pairs nodes edges).reverse v).varied

def inFlags (D : DNAGenome) (nodes edges : Fin D.len → Fin K) (v : ℕ) : Bool :=
  (cell (incoming D nodes edges).reverse v).varied

theorem flags_frame (s t : State w) (base K : ℕ) (f : ℕ → Bool)
    (hm : FlagMem s base K f)
    (hf : ∀ i<2*K,t.mem (encode w (base+i))=s.mem (encode w (base+i))) :
    FlagMem t base K f := by
  intro v hv
  rw [show base+2*v+1=base+(2*v+1) by omega,hf _ (by omega)]
  exact hm v hv

theorem out_eq (D : DNAGenome) (nodes edges : Fin D.len → Fin K) (v : Fin K) :
    outFlags D nodes edges v.val=(flags nodes edges)[v.val]! := flags_eq nodes edges v

theorem in_eq (D : DNAGenome) (nodes edges : Fin D.len → Fin K) (v : Fin K) :
    inFlags D nodes edges v.val=(flags (fun r=>nodes (nextStart D r)) edges)[v.val]! :=
  flags_eq (fun r=>nodes (nextStart D r)) edges v

def code : Code := .seq CleanRAMJunctionOutgoing.code CleanRAMJunctionIncoming.code

theorem tables_runs (s : State w) (np ep base : ℕ) (D : DNAGenome)
    (nodes edges : Fin D.len → Fin K) (hr : Input s np ep base K D.len)
    (hw : 4<2^w) (hn : np+D.len≤ base) (he : ep+D.len≤ base) (hf : base+4*K<2^w)
    (hnode : IDsAt s np (List.ofFn fun r=>(nodes r).val))
    (hedge : IDsAt s ep (List.ofFn fun r=>(edges r).val)) :
    ∃ t,Runs code s t (32*K+116*D.len+57) ∧ Input t np ep base K D.len ∧
      FlagMem t base K (outFlags D nodes edges) ∧
      FlagMem t (base+2*K) K (inFlags D nodes edges) ∧
      (∀ x,Outside x base (4*K) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,huout,huin,huf,hub⟩ :=
    outgoing_runs s np ep base nodes edges hr hw hn he hf hnode hedge
  have hun := ids_frame s u np _ hnode (fun i hi=>by
    have hi' : i<D.len := by simpa using hi
    apply huf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega)
  have hue := ids_frame s u ep _ hedge (fun i hi=>by
    have hi' : i<D.len := by simpa using hi
    apply huf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega)
  obtain ⟨t,ht,htr,htout,htin,htf,htb⟩ :=
    incoming_runs u np ep base D nodes edges hur hw hn he hf hun hue huout huin
  refine ⟨t,?_,htr,fun v hv=>(htout v hv).2,fun v hv=>(htin v hv).2,?_,htb.trans hub⟩
  · have heq : 1+(32*K+58*D.len+27)+(58*D.len+29)=32*K+116*D.len+57 := by omega
    rw [←heq]
    exact Runs.seq hu ht
  · intro x hx
    rw [htf _ (by unfold Outside at *; omega),huf _ hx]

#print axioms tables_runs
end AssemblyP1.CleanRAMJunctionTables
