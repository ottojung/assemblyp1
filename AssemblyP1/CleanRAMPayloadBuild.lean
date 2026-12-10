import AssemblyP1.CleanRAMPayloadCapacity
import AssemblyP1.CleanRAMPayloadInit

/-! The complete concrete payload builder: compute the exact
capacity from graph records, zero the decoded dense table, and
scatter the actual assignment's observations and flags. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPayloadBuild
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMArcLoop CleanRAMGraphAssignment
open CleanRAMChainMemory (Idx)
open CleanObservedGraph CleanGraphPayload CleanGraphAssignment CleanIndexedOverwrite
open CleanRAMPayloadScatter (Payload CellsAt)
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def code : Code := .seq CleanRAMPayloadCapacity.code
  (.seq CleanRAMPayloadInit.code CleanRAMPayloadLoop.code)

theorem code_preserves (r : Reg) (h : r∈[(16 : Reg),17,18,19,20,21,23,24,28,29,30,31]) :
    preserves r code := by
  refine ⟨CleanRAMPayloadCapacity.capacity_preserves r ?_,
    CleanRAMPayloadInit.init_preserves r ?_,CleanRAMPayloadLoop.loop_preserves r ?_⟩
  all_goals
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem build_runs (s : State w) (lo hi arc base dst : ℕ)
    (a : Array (Arc L K)) (hne : 0<a.size)
    (h16 : regVal s 16=arc) (h28 : regVal s 28=a.size)
    (ha : ArcListAt s lo hi arc a.toList) (hv : ViewAt s base dst a hne)
    (hsep : base+2*a.size≤dst)
    (hArc : arc+7*a.size≤dst+a.size) (hinput : hi≤dst+a.size)
    (hf : dst+a.size+2*capacity a+1<2^w)
    (hid : ∀ e∈a.toList,e.entry.id+1<2^w)
    (hobs : ∀ j : Idx a,(arcAt a j).entry.second<2^w) :
    let payload := dst+a.size
    let asn := assignment L K a
    ∃ t k,Runs code s t k ∧ k≤101*a.size+16*capacity a+37 ∧
      CellsAt t payload (collect (capacity a) (payloadRecords a asn.rep asn.flag)) ∧
      ArcListAt t lo hi arc a.toList ∧ ViewAt t base dst a hne ∧
      regVal t 14=payload ∧ regVal t 27=capacity a ∧
      (∀ r∈[(16 : Reg),17,18,19,20,21,23,24,28,29,30,31],regVal t r=regVal s r) ∧
      (∀ p,Outside p payload (2*capacity a) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let payload := dst+a.size
  let cap := capacity a
  obtain ⟨u,j,hu,hj,hu27,hum,hub⟩ := CleanRAMPayloadCapacity.capacity_runs
    s lo hi arc a h16 h28 ha (by omega) hid
  have huReg (r : Reg) (hr : r∉[(5 : Reg),6,7,8,25,26,27]) :
      regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (CleanRAMPayloadCapacity.capacity_preserves r hr))
  have huV : ViewAt u base dst a hne := by
    apply CleanRAMPayloadLoop.view_before s u base dst payload (2*cap) a hne hv hsep
      (by dsimp [payload]; omega) (by dsimp [payload]; omega) (fun p _=>congrFun hum p)
    intro r hr
    apply huReg
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide
  have huA := CleanRAMPayloadCapacity.arcs_mem s u lo hi arc a.toList ha hum
  obtain ⟨v,hvRun,hvR,hvCells,hvf,hvb⟩ := CleanRAMPayloadInit.init_runs u arc dst a.size cap
    ((huReg 16 (by decide)).trans h16) huV.repReg ((huReg 28 (by decide)).trans h28)
    hu27 (by omega) hf
  have hvReg (r : Reg) (hr : r∉[(1 : Reg),2,3,4,7,14,25,26]) :
      regVal v r=regVal u r :=
    congrArg Fin.val (run_frame hvRun (CleanRAMPayloadInit.init_preserves r hr))
  have hvV : ViewAt v base dst a hne := by
    apply CleanRAMPayloadLoop.view_before u v base dst payload (2*cap) a hne huV hsep
      (by dsimp [payload]; omega) (by dsimp [payload]; omega) hvf
    intro r hr
    apply hvReg
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide
  have hvA := CleanRAMAdjacencyInit.arcs_before u v lo hi arc payload (2*cap)
    a.toList huA (by simpa using hArc) hinput (by dsimp [payload]; omega) hvf
  obtain ⟨t,k,ht,hk,htr,htCells,htf,htb⟩ := CleanRAMPayloadLoop.loop_runs v lo hi arc base dst
    payload 0 a hne (List.finRange a.size) (Array.replicate cap none) (by simpa using hvR)
    (CleanRAMAdjacencySource.seq_finRange _) hvA hvV hvCells (by simp [cap]) hsep
    (by dsimp [payload]; omega) hArc hinput (by simpa [cap,payload] using hf) hobs
  rw [CleanRAMPayloadLoop.collect_eq] at htCells
  have hrun : Runs code s t (1+j+(1+(16*cap+25)+k)) :=
    Runs.seq hu (Runs.seq hvRun ht)
  have hreg (r : Reg) (hr : r∈[(16 : Reg),17,18,19,20,21,23,24,28,29,30,31]) :
      regVal t r=regVal s r := congrArg Fin.val (run_frame hrun (code_preserves r hr))
  have hframe (p : Word w) (hp : Outside p payload (2*cap)) : t.mem p=s.mem p := by
    rw [htf p (by simpa using hp),hvf p hp,hum]
  have htV : ViewAt t base dst a hne := by
    apply CleanRAMPayloadLoop.view_before s t base dst payload (2*cap) a hne hv hsep
      (by dsimp [payload]; omega) (by dsimp [payload]; omega) hframe
    intro r hr
    apply hreg
    simp at hr ⊢
    tauto
  have htA := CleanRAMAdjacencyInit.arcs_before s t lo hi arc payload (2*cap)
    a.toList ha (by simpa using hArc) hinput (by dsimp [payload]; omega) hframe
  have ht27 : regVal t 27=cap :=
    (congrArg Fin.val (run_frame ht (CleanRAMPayloadLoop.loop_preserves 27 (by decide)))).trans
      ((hvReg 27 (by decide)).trans hu27)
  refine ⟨t,_,hrun,?_,htCells,htA,htV,htr.payloadReg,ht27,hreg,hframe,
    htb.trans (hvb.trans hub)⟩
  simp only [List.length_finRange] at hk
  dsimp [cap] at *
  omega

theorem cells_at_arc (s : State w) (payload : ℕ) (a : Array (Arc L K))
    (h : CellsAt s payload
      (collect (capacity a) (payloadRecords a (assignment L K a).rep (assignment L K a).flag)))
    (hid : Function.Injective (idAt a)) (i : Idx a) :
    let asn := assignment L K a
    s.mem (encode w (payload+2*idAt a i))=encode w (arcAt a (asn.rep i)).entry.second ∧
    s.mem (encode w (payload+2*idAt a i+1))=encode w (boolWord (asn.flag i)) := by
  dsimp only
  have hi : idAt a i <
      (collect (capacity a) (payloadRecords a (assignment L K a).rep (assignment L K a).flag)).size := by
    rw [collect_size]
    exact id_lt_capacity a i
  have hh := h (idAt a i) hi
  rw [payload_at a _ _ hid i] at hh
  exact hh

#print axioms build_runs
#print axioms cells_at_arc
end AssemblyP1.CleanRAMPayloadBuild
