import AssemblyP1.CleanRAMEulerForward
import AssemblyP1.CleanRAMEulerBacktrack

/-! Read the top vertex, find the first live edge in its actual row,
and branch to the verified forward or backtrack program. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMEulerStack CleanRAMEulerState CleanStackEuler
open CleanRAMReachStack (StackAt)
variable {w K E : ℕ}

def code : Code := .seq (peekCode 11 12 19)
  (.seq CleanRAMEulerFind.code (.branch 8 CleanRAMEulerForward.code CleanRAMEulerBacktrack.code))

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

set_option maxHeartbeats 1600000 in
theorem step_runs (g : EGraph K E) (s : State w) (l : Layout K E (total g)) (q : EState g)
    (hvs : q.vStack≠[]) (hs : StateAt s l g q) (hfixed : FixedAt s l g)
    (hc : Conserved g q) (hrel : StackRel g q)
    (hdeg : ∀ v,(g.adj v).length≤4) (hf : Fits l w)
    (hK : K<2^w) (hE : E<2^w) :
    ∃ t k,Runs code s t k ∧ k≤196 ∧ StateAt t l g (step g q) ∧ FixedAt t l g ∧
      Frame l s t ∧ t.bits=s.bits := by
  obtain ⟨v,vs,hvs'⟩ := List.exists_cons_of_ne_nil hvs
  obtain ⟨hel,hvl,hrem⟩ := state_bounds g q hc hrel
  rw [hvs',List.length_cons] at hvl
  have hword := hf
  unfold Fits at hword
  have hrow := l.rowSep
  have hwsep := l.edgeSep
  have hvsep := l.vsSep
  have hesep := l.esSep
  have hvsAt : StackAt s l.vs (v::vs) := hvs' ▸ hs.vs
  have h12 : regVal s 12=vs.length+1 := by rw [hs.vCount,hvs',List.length_cons]
  obtain ⟨u,hu,hu19,hum,hub⟩ :=
    peek_runs s 11 12 19 l.vs vs v hs.bases.vertexReg h12 (by decide) hvsAt (by omega) hK
  have hus : StateAt u l g q := by
    apply state_mem hs hum
    intro r hr
    apply congrArg Fin.val
    apply run_frame hu
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have huf := fixed_mem hfixed hum
  have hv := v.isLt
  obtain ⟨b,j,hb,hj,hb8,hbm,hbb⟩ :=
    CleanRAMEulerFind.find_runs u l.row l.edge v (getRem g q) (g.adj v)
      hus.bases.rowReg hu19 hus.bases.weightReg (huf.rows v) hus.rem (hdeg v)
      (by omega) (by omega) (fun e=>(hrem e).trans_lt (by omega))
  have hbs : StateAt b l g q := by
    apply state_mem hus hbm
    intro r hr
    apply congrArg Fin.val
    apply run_frame hb
    apply CleanRAMEulerFind.find_preserves
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr ⊢
    tauto
  have hbf := fixed_mem huf hbm
  have hmem : b.mem=s.mem := hbm.trans hum
  change regVal b 8=((findLive g q v).map (fun e=>e.val+1)).getD 0 at hb8
  cases he : findLive g q v with
  | none =>
    have hz : regVal b 8=0 := by simpa [he] using hb8
    obtain ⟨t,k,ht,hk,hts,htf,htframe,htb⟩ :=
      CleanRAMEulerBacktrack.backtrack_runs g b l q v vs hvs' he hbs hbf hc hrel hdeg hf hE
    exact ⟨t,1+9+(1+j+(1+k)),Runs.seq hu (Runs.seq hb (Runs.no hz ht)),by omega,
      hts,htf,fun x hx=>(htframe x hx).trans (congrFun hmem x),htb.trans (hbb.trans hub)⟩
  | some e =>
    have h8 : regVal b 8=e.val+1 := by simpa [he] using hb8
    have hnz : (b.get 8).val≠0 := by change regVal b 8≠0; omega
    obtain ⟨t,ht,hts,htf,htframe,htb⟩ :=
      CleanRAMEulerForward.forward_runs g b l q v vs e hvs' he h8 hbs hbf hc hrel hdeg hf hK
    exact ⟨t,1+9+(1+j+(1+51)),Runs.seq hu (Runs.seq hb (Runs.yes hnz ht)),by omega,
      hts,htf,fun x hx=>(htframe x hx).trans (congrFun hmem x),htb.trans (hbb.trans hub)⟩

theorem step_preserves31 : preserves 31 code := by decide

#print axioms step_runs
end AssemblyP1.CleanRAMEulerStep
