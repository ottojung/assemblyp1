import AssemblyP1.CleanRAMFallback

/-! Actual branch between the source chain assignment and the
lexicographic fallback. The representation retains the seed table
and the single fallback ID rather than expanding it into E copies. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphAssignment
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMChainMemory
open CleanRAMGraphSeedSucc (TablesAt)
open CleanRAMReachMarks (boolWord)
open CleanRAMArcLoop
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def mode (a : Array (Arc L K)) : Bool := hasSeed a (sharedTables a).seed

def reps (a : Array (Arc L K)) : Table a :=
  (assignReps a (sharedTables a).succ (sharedTables a).seed).1

structure ViewAt (s : State w) (base dst : ℕ) (a : Array (Arc L K)) (hne : 0< a.size) : Prop where
  tableReg : regVal s 18=base
  repReg : regVal s 19=dst
  modeReg : regVal s 30=boolWord (mode a)
  seeds : SeedAt s base a (sharedTables a).seed
  view : if mode a then RepAt s dst a (reps a) else regVal s 23=(fallbackIdx a hne).val

def code : Code := .seq (.prim (.bin .add 18 17 21))
  (.branch 30 CleanRAMChainAssign.code CleanRAMFallback.code)

theorem code_preserves (r : Reg) (hr : r∈[(16 : Reg),17,19,20,21,24,28,29,30,31]) :
    preserves r code := by
  refine ⟨?_,CleanRAMChainAssign.assign_preserves r hr,CleanRAMFallback.fallback_preserves r (by simp at hr ⊢; tauto)⟩
  change r≠18
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 1000000 in
theorem assignment_runs (s : State w) (arc lo hi base dst : ℕ) (a : Array (Arc L K)) (hne : 0< a.size)
    (h16 : regVal s 16=arc) (h17 : regVal s 17+regVal s 21=base)
    (h19 : regVal s 19=dst) (h28 : regVal s 28=a.size)
    (h30 : regVal s 30=boolWord (mode a)) (h31 : regVal s 31=L)
    (ha : ArcListAt s lo hi arc a.toList) (htables : TablesAt s base a)
    (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w)
    (hhi : hi+1<2^w) (haFit : arc+7*a.size+1<2^w) (hw : 4≤2^w) :
    ∃ t k,Runs code s t k ∧ k≤(23*L+77)*a.size+28 ∧ ViewAt t base dst a hne ∧
      (∀ r∈[(16 : Reg),17,19,20,21,24,28,29,30,31],regVal t r=regVal s r) ∧
      (∀ p,Outside p dst a.size → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  let u := (Instr.bin .add 18 17 21).exec s
  have hu18 : regVal u 18=base := by
    change (CleanRAMArithmetic.add (s.get 17) (s.get 21)).val=_
    rw [add_exact _ _ (by change regVal s 17+regVal s 21<2^w; rw [h17]; omega)]
    exact h17
  have hu30 : regVal u 30=boolWord (mode a) := h30
  obtain ⟨hseed,hsucc⟩ := tables_split s base a htables
  by_cases hm : mode a=true
  · have hgo : (u.get 30).val≠0 := by change regVal u 30≠0; rw [hu30,hm]; simp [boolWord]
    obtain ⟨t,k,ht,hk,htr,hrep,htf,htb⟩ :=
      CleanRAMChainAssign.assign_runs u base dst a (sharedTables a).succ (sharedTables a).seed
        h17 h19 h28 hsucc hseed hsep hf
    have hrun : Runs code s t (1+1+(1+k)) := Runs.seq (Runs.prim _ _) (Runs.yes hgo ht)
    have hreg (r : Reg) (hr : r∈[(16 : Reg),17,19,20,21,24,28,29,30,31]) : regVal t r=regVal s r :=
      congrArg Fin.val (run_frame hrun (code_preserves r hr))
    refine ⟨t,1+1+(1+k),hrun,?_,⟨htr.baseReg,htr.destReg,(hreg 30 (by decide)).trans h30,
      seed_before u t base dst a.size a _ hseed hsep (by omega) htf,?_⟩,hreg,htf,htb⟩
    · have he : (23*L+77)*a.size=23*L*a.size+77*a.size := by ring
      omega
    · rw [hm]
      exact hrep
  · have hm' : mode a=false := Bool.eq_false_of_not_eq_true hm
    have hgo : (u.get 30).val=0 := by change regVal u 30=0; rw [hu30,hm']; rfl
    obtain ⟨t,k,ht,hk,ht23,htm,htb⟩ :=
      CleanRAMFallback.fallback_runs u arc lo hi a hne h16 h28 h31 (CleanRAMFallback.arcs_mem' s u lo hi arc a.toList ha rfl) hhi haFit hw
    have hrun : Runs code s t (1+1+(1+k)) := Runs.seq (Runs.prim _ _) (Runs.no hgo ht)
    have hreg (r : Reg) (hr : r∈[(16 : Reg),17,19,20,21,24,28,29,30,31]) : regVal t r=regVal s r :=
      congrArg Fin.val (run_frame hrun (code_preserves r hr))
    have ht18 : regVal t 18=base :=
      (congrArg Fin.val (run_frame ht (CleanRAMFallback.fallback_preserves 18 (by decide)))).trans hu18
    have hseeds : SeedAt t base a (sharedTables a).seed := by
      intro i
      rw [htm]
      exact hseed i
    refine ⟨t,1+1+(1+k),hrun,?_,⟨ht18,(hreg 19 (by decide)).trans h19,(hreg 30 (by decide)).trans h30,
      hseeds,?_⟩,hreg,fun p _=>congrFun htm p,htb⟩
    · have he : (23*L+77)*a.size=(23*L+45)*a.size+32*a.size := by ring
      omega
    · rw [hm']
      exact ht23

#print axioms assignment_runs
end AssemblyP1.CleanRAMGraphAssignment
