import AssemblyP1.CleanRAMGraphSeedSuccStore

/-! Produce the source seed and successor for one actual arc. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphSeedSuccBody
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMGraphSuccessor CleanRAMGraphSeedSuccStore CleanRAMGraphJunction
open CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def seedValue (a : Array (Arc L K)) (i : Fin a.size) : Bool :=
  (sharedJunction a).getD (tailAt a i).val false
def succValue (a : Array (Arc L K)) (i : Fin a.size) : Option (Fin a.size) :=
  if (sharedJunction a).getD (headAt a i).val false=false then
    (firstOutArr a).getD (headAt a i).val none else none

theorem seed_eq (a : Array (Arc L K)) (i : Fin a.size) :
    (sharedTables a).seed.getD i.val false=seedValue a i := by
  rw [getD_eq_getElem]
  unfold sharedTables
  dsimp only
  rw [getElem?_pos _ _ (by simp),Array.getElem_ofFn]
  rfl

theorem succ_eq (a : Array (Arc L K)) (i : Fin a.size) :
    (sharedTables a).succ.getD i.val none=succValue a i := by
  rw [getD_eq_getElem]
  unfold sharedTables
  dsimp only
  rw [getElem?_pos _ _ (by simp),Array.getElem_ofFn]
  rfl

def body : Code := .seq (flagCode 5) (.seq (.prim (.mov 3 22))
  (.seq (flagCode 6) (.seq succCode CleanRAMGraphSeedSuccStore.code)))

theorem body_runs (s : State w) (src dst left out base : ℕ) (a : Array (Arc L K)) (i : Fin a.size)
    (hr : CleanRAMGraphSeedSuccStore.Ready s src dst (left+1))
    (h17 : regVal s 17=base) (h24 : regVal s 24=out)
    (h5 : s.mem (encode w (src+5))=encode w (tailAt a i).val)
    (h6 : s.mem (encode w (src+6))=encode w (headAt a i).val)
    (hj : JunctionAt s base a) (ho : RowsAt s out (rows (tailAt a)))
    (hs : src+7<2^w) (hd : dst+2<2^w)
    (hbase : base+K+1<2^w) (hout : out+5*(K+1)<2^w) (hE : a.size+1<2^w) :
    ∃ t k,Runs body s t k ∧ k≤72 ∧
      CleanRAMGraphSeedSuccStore.Ready t (src+7) (dst+2) left ∧
      CleanRAMGraphSeedSuccStore.RowAt t dst (seedValue a i) (succValue a i) ∧
      regVal t 17=base ∧ regVal t 24=out ∧
      (∀ p,Outside p dst 2 → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu23,hu22,hum,hub⟩ :=
    flag_runs s src base 5 a (tailAt a i) hr.source h17 h5 hj (by decide) hs hbase
  let v := (Instr.mov 3 22).exec u
  have hv3 : regVal v 3=boolWord (seedValue a i) := hu22
  have hvreg (r : Reg) (h : r≠7 ∧ r≠23 ∧ r≠22 ∧ r≠3) : regVal v r=regVal s r := by
    change regVal (u.put 3 (u.get 22)) r=_
    rw [at_put_other _ _ _ _ h.2.2.2]
    exact congrArg Fin.val (run_frame hu (flag_preserves 5 r ⟨h.1,h.2.1,h.2.2.1⟩))
  have hvj : JunctionAt v base a := by
    intro x
    change u.mem _=_
    rw [hum]
    exact hj x
  obtain ⟨q,hq,hq23,hq22,hqm,hqb⟩ :=
    flag_runs v src base 6 a (headAt a i) ((hvreg 27 (by decide)).trans hr.source)
      ((hvreg 17 (by decide)).trans h17) (by change u.mem _=_; rw [hum]; exact h6)
      hvj (by decide) hs hbase
  have hqmem : q.mem=s.mem := hqm.trans hum
  have hqreg (r : Reg) (h : r≠7 ∧ r≠23 ∧ r≠22 ∧ r≠3) : regVal q r=regVal s r :=
    (congrArg Fin.val (run_frame hq (flag_preserves 6 r ⟨h.1,h.2.1,h.2.2.1⟩))).trans (hvreg r h)
  have hq3 : regVal q 3=boolWord (seedValue a i) :=
    (congrArg Fin.val (run_frame hq (flag_preserves 6 3 (by decide)))).trans hv3
  have hqo : RowsAt q out (rows (tailAt a)) := by
    intro j hj'
    unfold CleanRAMAdjacencyRows.RowAt
    rw [hqmem]
    exact ho j hj'
  obtain ⟨z,j,hz,hj',hz2,hzm,hzb⟩ :=
    succ_runs q out a (headAt a i) ((hqreg 24 (by decide)).trans h24) hq23 hq22 hqo hout hE
  have hzreg (r : Reg) (h : r≠7 ∧ r≠23 ∧ r≠22 ∧ r≠3 ∧ r≠2 ∧ r≠5 ∧ r≠6) :
      regVal z r=regVal s r :=
    (congrArg Fin.val (run_frame hz (succ_preserves r ⟨h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩))).trans
      (hqreg r ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hz3 : regVal z 3=boolWord (seedValue a i) :=
    (congrArg Fin.val (run_frame hz (succ_preserves 3 (by decide)))).trans hq3
  have hzr : CleanRAMGraphSeedSuccStore.Ready z src dst (left+1) :=
    ⟨(hzreg 27 (by decide)).trans hr.source,(hzreg 19 (by decide)).trans hr.dest,
      (hzreg 26 (by decide)).trans hr.count⟩
  obtain ⟨t,ht,htr,hta,htf,htb⟩ :=
    store_runs z src dst left (seedValue a i) (succValue a i) hzr hz3 hz2 hs hd
  have ht17 : regVal t 17=base :=
    (congrArg Fin.val (run_frame ht (store_preserves 17 (by decide)))).trans ((hzreg 17 (by decide)).trans h17)
  have ht24 : regVal t 24=out :=
    (congrArg Fin.val (run_frame ht (store_preserves 24 (by decide)))).trans ((hzreg 24 (by decide)).trans h24)
  exact ⟨t,1+13+(1+1+(1+13+(1+j+27))),Runs.seq hu (Runs.seq (Runs.prim _ _) (Runs.seq hq (Runs.seq hz ht))),
    by omega,htr,hta,ht17,ht24,fun p hp=>by rw [htf p hp,hzm,hqmem],htb.trans (hzb.trans (hqb.trans hub))⟩

#print axioms body_runs
end AssemblyP1.CleanRAMGraphSeedSuccBody
