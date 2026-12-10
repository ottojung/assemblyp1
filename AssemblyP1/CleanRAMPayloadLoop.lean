import AssemblyP1.CleanRAMPayloadBody

/-! Complete ascending payload scan, with exact last-write semantics.
The previously computed graph, seed and representative tables remain
intact throughout, including the no-seed fallback register. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPayloadLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMGraphAssignment CleanRAMChainMemory
open CleanRAMArcLoop
open CleanRAMAdjacencyLoop (SeqIds)
open CleanObservedGraph CleanGraphPayload CleanGraphAssignment
open CleanRAMPayloadBody
open CleanRAMPayloadScatter (Payload CellsAt)
open CleanIndexedOverwrite
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def code : Code := .loop 26 CleanRAMPayloadBody.body

theorem view_before (s t : State w) (base dst payload len : ℕ)
    (a : Array (Arc L K)) (hne : 0<a.size)
    (hv : ViewAt s base dst a hne)
    (hsep : base+2*a.size≤dst) (hrep : dst+a.size≤payload)
    (hf : payload<2^w)
    (hm : ∀ p,Outside p payload len → t.mem p=s.mem p)
    (hr : ∀ r∈[(18 : Reg),19,23,30],regVal t r=regVal s r) :
    ViewAt t base dst a hne := by
  refine ⟨(hr 18 (by decide)).trans hv.tableReg,(hr 19 (by decide)).trans hv.repReg,
    (hr 30 (by decide)).trans hv.modeReg,
    seed_before s t base payload len a _ hv.seeds (by omega) hf hm,?_⟩
  by_cases hmode : mode a=true
  · have h := hv.view
    rw [hmode] at h ⊢
    apply rep_frame s t dst a _ h
    intro i
    apply hm
    left
    have hi := i.isLt
    rw [encode_exact _ _ (by omega)]
    omega
  · have hmode' := Bool.eq_false_of_not_eq_true hmode
    have h := hv.view
    rw [hmode'] at h ⊢
    exact (hr 23 (by decide)).trans h

theorem loop_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,8,9,13,22,25,26]) :
    preserves r code := body_preserves r h

theorem body_view_regs {s t : State w} {k : ℕ}
    (h : Runs CleanRAMPayloadBody.body s t k) :
    ∀ r∈[(18 : Reg),19,23,30],regVal t r=regVal s r := by
  intro r hr
  apply congrArg Fin.val
  apply run_frame h
  apply body_preserves
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl <;> decide

theorem loop_runs (s : State w) (lo hi arc base dst payload i : ℕ)
    (a : Array (Arc L K)) (hne : 0<a.size) (xs : List (Idx a))
    (acc : Array (Option Payload))
    (hr : Ready s arc payload i xs.length) (hseq : SeqIds i xs)
    (ha : ArcListAt s lo hi arc a.toList) (hv : ViewAt s base dst a hne)
    (hm : CellsAt s payload acc) (hcap : acc.size=capacity a)
    (hsep : base+2*a.size≤dst) (hrep : dst+a.size≤payload)
    (hArc : arc+7*a.size≤payload) (hinput : hi≤payload)
    (hf : payload+2*acc.size+1<2^w)
    (hobs : ∀ j : Idx a,(arcAt a j).entry.second<2^w) :
    ∃ t k,Runs code s t k ∧ k≤76*xs.length+1 ∧
      Ready t arc payload (i+xs.length) 0 ∧
      CellsAt t payload (xs.foldl (step a) acc) ∧
      (∀ p,Outside p payload (2*acc.size) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  induction xs generalizing s i acc with
  | nil => exact ⟨s,1,Runs.done hr.countReg,by simp,by simpa using hr,hm,fun _ _=>rfl,rfl⟩
  | cons e xs ih =>
    have he : e.val=i := hseq.1
    have hr' : Ready s arc payload e.val (xs.length+1) := by rw [he]; exact hr
    obtain ⟨u,j,hu,hj,hur,hum,huf,hub⟩ :=
      body_runs s lo hi arc base dst payload xs.length a hne e acc hr' ha hv hm hcap
        hsep hrep hArc hf hobs
    let b := step a acc e
    have hb : b.size=acc.size := step_size _ _ _
    have hua := CleanRAMAdjacencyInit.arcs_before s u lo hi arc payload (2*acc.size)
      a.toList ha (by simpa using hArc) hinput (by omega) huf
    have huv := view_before s u base dst payload (2*acc.size) a hne hv hsep hrep
      (by omega) huf (body_view_regs hu)
    obtain ⟨t,k,ht,hk,htr,htm,htf,htb⟩ :=
      ih u (i+1) b (by simpa [he] using hur) hseq.2 hua huv hum (hb.trans hcap) (by rwa [hb])
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.countReg]; simp
    refine ⟨t,1+j+k,Runs.more hg hu ht,?_,?_,htm,?_,htb.trans hub⟩
    · simp only [List.length_cons]; omega
    · rw [List.length_cons,show i+(xs.length+1)=i+1+xs.length by omega]
      exact htr
    · intro p hp
      rw [htf _ (by rwa [hb]),huf p hp]

theorem payload_fold_eq (a : Array (Arc L K)) (xs : List (Idx a))
    (acc : Array (Option Payload)) :
    xs.foldl (step a) acc=(xs.map (record a)).foldl update acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.foldl_cons,List.map_cons]
    exact ih (step a acc e)

theorem collect_eq (a : Array (Arc L K)) :
    (List.finRange a.size).foldl (step a) (Array.replicate (capacity a) none)=
    collect (capacity a) (payloadRecords a (assignment L K a).rep (assignment L K a).flag) := by
  rw [payload_fold_eq]
  rfl

#print axioms loop_runs
#print axioms collect_eq
end AssemblyP1.CleanRAMPayloadLoop
