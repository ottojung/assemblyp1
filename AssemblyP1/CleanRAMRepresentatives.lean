import AssemblyP1.CleanRAMRepTail

/-! Complete exact representative selection from the candidate DNA
and its two substring class-ID arrays. This includes the nonempty
junction case and the canonical minimum-rotation fallback. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepresentatives
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame CleanRAMPlacement
open CleanRAMJunctionInit CleanRAMJunctionReps CleanRAMRepTail
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanNearIndex CleanConcreteComposition ResearchQuestions
variable {w K : ℕ}

def code : Code := .seq CleanRAMJunctionReps.code CleanRAMRepTail.code

theorem reps_runs (s : State w) (D : DNAGenome) (src np ep base dst L : ℕ)
    (nodes edges : Fin D.len → Fin K)
    (hr : Input s np ep base K D.len) (h30 : regVal s 30=dst) (h31 : regVal s 31=src)
    (hw : 4*D.len+4<2^w) (hs : src+D.len≤ base) (hn : np+D.len≤ base) (he : ep+D.len≤ base)
    (hf : base+4*K≤ dst) (hd : dst+D.len<2^w)
    (hD : ReadAt s src D.sym)
    (hnode : IDsAt s np (List.ofFn fun r=>(nodes r).val))
    (hedge : IDsAt s ep (List.ofFn fun r=>(edges r).val)) :
    let ys := repIndices minStart L D nodes edges
    ∃ t k,Runs code s t k ∧ k≤32*K+381*D.len+125 ∧
      regVal t 18=ys.length ∧ regVal t 29=dst+ys.length ∧ IDsAt t dst ys ∧
      (∀ x,Outside x base (4*K) → Outside x dst D.len → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  obtain ⟨u,j,hu,hj,hu29,huout,huf,hub⟩ :=
    junction_runs s np ep base dst D nodes edges hr h30 (by omega) hn he hf hd hnode hedge
  have hG := D.len_pos
  have hlen := junctionIndices_length D nodes edges
  have hrep := repIndices_length minStart L D nodes edges
  have hreg (r : Reg) (hr : 24≤r.val) (h29 : r≠29) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (reps_preserves r hr h29))
  have huD : ReadAt u src D.sym := by
    intro i
    have hi := i.isLt
    rw [huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)
      (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
    exact hD i
  have hue := CleanRAMJunctionOutgoing.ids_frame s u ep _ hedge (fun i hi=>by
    have hi' : i<D.len := by simpa using hi
    apply huf
    · unfold Outside
      rw [encode_exact _ _ (by omega)]
      omega
    · unfold Outside
      rw [encode_exact _ _ (by omega)]
      omega)
  obtain ⟨t,k,ht,hk,ht18,ht29,htout,htf,htb⟩ := tail_runs u D src ep dst L nodes edges
    ((hreg 28 (by decide) (by decide)).trans hr.height)
    ((hreg 31 (by decide) (by decide)).trans h31)
    ((hreg 25 (by decide) (by decide)).trans hr.edges)
    ((hreg 30 (by decide) (by decide)).trans h30) hu29
    (by omega) hw (by omega) hd huD hue huout
  refine ⟨t,1+j+k,Runs.seq hu ht,by omega,ht18,ht29,htout,?_,htb.trans hub⟩
  intro x hx hy
  rw [htf _ (by unfold Outside at *; omega),huf _ hx (by unfold Outside at *; omega)]

#print axioms reps_runs
end AssemblyP1.CleanRAMRepresentatives
