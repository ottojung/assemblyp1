import AssemblyP1.CleanRAMDenseLookup
import AssemblyP1.CleanGuardedLengthScan

/-! A linear scan of the actual representative flags. A sentinel
strictly above the training count distinguishes an empty set from
a nonempty set containing a zero count. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeMinimum
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMReachMarks (boolWord)
open CleanRAMAdjacencyLoop (SeqIds)
open CleanGuardedLengthScan CleanLocalFilter
variable {w L K : ℕ}

def update (flag : Arc L K → Bool) (m : ℕ) (e : Arc L K) : ℕ :=
  if flag e then min m e.entry.second else m

def choose : Code := .branch 13
  (.seq (.prim (.bin .lt 5 10 12)) (.branch 5 (.prim (.mov 12 10)) .skip)) .skip

theorem choose_runs (s : State w) (m c : ℕ) (b : Bool)
    (h12 : regVal s 12=m) (h10 : regVal s 10=c)
    (h13 : regVal s 13=boolWord b) (hf : 1<2^w) :
    ∃ t k,Runs choose s t k ∧ k≤5 ∧
      regVal t 12=(if b then min m c else m) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  cases b with
  | false =>
    have hz : (s.get 13).val=0 := by change regVal s 13=0; simpa [boolWord] using h13
    exact ⟨s,2,Runs.no hz (Runs.skip s),by decide,h12,rfl,rfl⟩
  | true =>
    have hg : (s.get 13).val≠0 := by change regVal s 13≠0; rw [h13]; decide
    let u := (Instr.bin .lt 5 10 12).exec s
    have hu5 : regVal u 5=(if c < m then 1 else 0) := by
      change (Bin.eval .lt (s.get 10) (s.get 12)).val=_
      rw [lt_val _ _ hf]
      change (if regVal s 10 < regVal s 12 then 1 else 0)=_
      rw [h10,h12]
    by_cases hc : c < m
    · have hn : (u.get 5).val≠0 := by change regVal u 5≠0; rw [hu5,ite_eq_left hc]; decide
      let t := (Instr.mov 12 10).exec u
      refine ⟨t,5,Runs.yes hg (Runs.seq (Runs.prim _ _) (Runs.yes hn (Runs.prim _ _))),
        by decide,?_,rfl,rfl⟩
      change regVal u 10=min m c
      rw [min_eq_right hc.le]
      exact h10
    · have hz : (u.get 5).val=0 := by change regVal u 5=0; rw [hu5,ite_eq_right hc]
      refine ⟨u,5,Runs.yes hg (Runs.seq (Runs.prim _ _) (Runs.no hz (Runs.skip _))),
        by decide,?_,rfl,rfl⟩
      change regVal s 12=min m c
      rw [min_eq_left (by omega)]
      exact h12

theorem choose_preserves (r : Reg) (h5 : r≠5) (h12 : r≠12) : preserves r choose := by
  simp [choose,preserves,preservesInstr,h5,h12]

structure Ready (s : State w) (arc p i left m : ℕ) : Prop where
  arcReg : regVal s 16=arc
  payloadReg : regVal s 14=p
  indexReg : regVal s 25=i
  countReg : regVal s 26=left
  minReg : regVal s 12=m

def advance : List Arith := [.imm 7 1,.bin .add 25 25 7,.bin .sub 26 26 7]
def body : Code := .seq CleanRAMDenseLookup.code (.seq choose (block (advance.map Arith.instr)))
def loopCode : Code := .loop 26 body

theorem body_runs (s : State w) (lo hi arc p left m : ℕ) (a : Array (Arc L K))
    (i : Fin a.size) (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hr : Ready s arc p i.val (left+1) m)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (haFit : arc+7*a.size<2^w) (hpFit : p+2*capacity a+1<2^w)
    (hsecond : (arcAt a i).entry.second<2^w) (hobs : observed (arcAt a i)<2^w) :
    ∃ t k,Runs body s t k ∧ k≤53 ∧
      Ready t arc p (i.val+1) left (update flag m (arcAt a i)) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,_,hu10,_,hu13,hum,hub⟩ :=
    lookup_runs s lo hi arc p a i observed flag hr.arcReg hr.payloadReg hr.indexReg ha hm
      haFit hpFit hsecond hobs
  have huReg (r : Reg) (h : r∉[(5 : Reg),6,7,8,9,10,13]) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (code_preserves r h))
  have hu12 := (huReg 12 (by decide)).trans hr.minReg
  have hi' := i.isLt
  obtain ⟨v,j,hv,hj,hv12,hvm,hvb⟩ := choose_runs u m _ _ hu12 hu10 hu13 (by omega)
  have hv16 : regVal v 16=arc := (congrArg Fin.val (run_frame hv (choose_preserves 16 (by decide) (by decide)))).trans
    ((huReg 16 (by decide)).trans hr.arcReg)
  have hv14 : regVal v 14=p := (congrArg Fin.val (run_frame hv (choose_preserves 14 (by decide) (by decide)))).trans
    ((huReg 14 (by decide)).trans hr.payloadReg)
  have hv25 : regVal v 25=i.val := (congrArg Fin.val (run_frame hv (choose_preserves 25 (by decide) (by decide)))).trans
    ((huReg 25 (by decide)).trans hr.indexReg)
  have hv26 : regVal v 26=left+1 := (congrArg Fin.val (run_frame hv (choose_preserves 26 (by decide) (by decide)))).trans
    ((huReg 26 (by decide)).trans hr.countReg)
  have hleft : left<2^w := by have h : regVal v 26<2^w := (v.get 26).isLt; omega
  have hs : Safe w advance (regVal v) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv25,hv26,
      show 1<2^w by omega,show i.val+1<2^w by omega,hleft]
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines advance v hs
  refine ⟨t,1+39+(1+j+7),Runs.seq hu (Runs.seq hv ht),by omega,?_,
    htm.trans (hvm.trans hum),htb.trans (hvb.trans hub)⟩
  constructor <;> rw [htr] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv16,hv14,hv25,hv26,hv12,update]

theorem loop_runs (s : State w) (lo hi arc p i m : ℕ) (a : Array (Arc L K))
    (xs : List (Fin a.size)) (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hr : Ready s arc p i xs.length m) (hseq : SeqIds i xs)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (haFit : arc+7*a.size<2^w) (hpFit : p+2*capacity a+1<2^w)
    (hsecond : ∀ j : Fin a.size,(arcAt a j).entry.second<2^w)
    (hobs : ∀ j : Fin a.size,observed (arcAt a j)<2^w) :
    ∃ t k,Runs loopCode s t k ∧ k≤54*xs.length+1 ∧
      regVal t 12=xs.foldl (fun z j=>update flag z (arcAt a j)) m ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  induction xs generalizing s i m with
  | nil => exact ⟨s,1,Runs.done hr.countReg,by simp,hr.minReg,rfl,rfl⟩
  | cons e xs ih =>
    have he : e.val=i := hseq.1
    have hr' : Ready s arc p e.val (xs.length+1) m := by rw [he]; exact hr
    obtain ⟨u,j,hu,hj,hur,hum,hub⟩ := body_runs s lo hi arc p xs.length m a e observed flag
      hr' ha hm haFit hpFit (hsecond _) (hobs _)
    have hua := CleanRAMPayloadCapacity.arcs_mem s u lo hi arc a.toList ha hum
    have hum' : DenseAt u p a observed flag := by intro j; rw [hum]; exact hm j
    obtain ⟨t,k,ht,hk,ht12,htm,htb⟩ := ih u (i+1) (update flag m (arcAt a e))
      (by simpa [he] using hur) hseq.2 hua hum'
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.countReg]; simp
    refine ⟨t,1+j+k,Runs.more hg hu ht,?_,ht12,htm.trans hum,htb.trans hub⟩
    simp only [List.length_cons]
    omega

theorem arc_indices (a : Array (Arc L K)) :
    (List.finRange a.size).map (arcAt a)=a.toList := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [arcAt]

theorem fold_indices (a : Array (Arc L K)) (xs : List (Fin a.size))
    (flag : Arc L K → Bool) (m : ℕ) :
    xs.foldl (fun z j=>update flag z (arcAt a j)) m =
      (xs.map (arcAt a)).foldl (update flag) m := by
  induction xs generalizing m with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons,List.map_cons]; exact ih _

theorem fold_filter (es : List (Arc L K)) (flag : Arc L K → Bool) (m : ℕ) :
    es.foldl (update flag) m =
      ((es.filter flag).map (fun e=>(0,e.entry.second))).foldl (fun k q=>min k q.2) m := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    cases h : flag e <;> simp [h,update,ih]

theorem sentinel_correct (es : List (Arc L K)) (flag : Arc L K → Bool) (m : ℕ)
    (hbound : ∀ e∈es,e.entry.second ≤ m) :
    let v := es.foldl (update flag) (m+1)
    (if v=m+1 then 0 else v)=repMinimum es flag := by
  dsimp only
  rw [fold_filter]
  generalize hp : ((es.filter flag).map (fun e=>(0,e.entry.second)))=ps
  have hb : ∀ p∈ps,p.2 ≤ m := by
    intro p h
    rw [←hp] at h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact hbound e (List.mem_filter.mp he).1
  unfold repMinimum
  rw [hp]
  cases ps with
  | nil => simp [minimumPairs]
  | cons p ps =>
    have hpm := hb p List.mem_cons_self
    simp only [List.foldl_cons,minimumPairs,min_eq_right (show p.2 ≤ m+1 by omega)]
    have hv := (fold_min_spec ps p.2).1
    rw [ite_eq_right (by omega)]

#print axioms loop_runs
#print axioms sentinel_correct
end AssemblyP1.CleanRAMLargeMinimum
