import AssemblyP1.CleanRAMWithinScan
import AssemblyP1.CleanRAMMinimum

/-! Compose the actual minimum, length guard and representative-pair
scan. Input memory is a flat list of (multiplicity, training count)
pairs. Neither rejected candidates nor empty lists incur an oracle call. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPassesPairs
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMWithinScan CleanLocalFilter CleanIntegerFilter CleanIntegerArithmetic
open CleanRAMSparseAccum (FlatMem)

local instance (n h k : ℕ) : Decidable (lengthInterval n h k) :=
  inferInstanceAs (Decidable (_ ∧ _))

def minSetup : List Instr :=
  [.imm 21 1,.bin .add 0 16 21,.mov 1 17,.mov 2 18]
def lenSetup : List Instr := [.mov 0 18,.mov 1 19,.mov 20 2]
def code : Code := .seq (block minSetup) (.seq CleanRAMMinimum.code
  (.seq (block lenSetup) (.seq CleanRAMFilter.lengthCode
    (.seq CleanRAMWithinScan.normalize (.branch 22 CleanRAMWithinScan.code .skip)))))

structure Inputs {w : ℕ} (s : State w) (ptr count m h : ℕ) : Prop where
  pointer : regVal s 16=ptr
  countReg : regVal s 17=count
  training : regVal s 18=m
  height : regVal s 19=h

theorem count_region {w : ℕ} (s : State w) (ptr : ℕ) (ps : List (ℕ×ℕ))
    (hm : FlatMem s ptr ps) : CleanRAMMinimum.CountRegion s (ptr+1) ps := by
  intro i
  have he := (hm i.val i.isLt).2
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he

theorem min_setup {w : ℕ} (s : State w) (ptr count m h : ℕ)
    (hf : ptr+1<2^w) (hw : 1<2^w) (hi : Inputs s ptr count m h) :
    let u := execBlock minSetup s
    regVal u 0=ptr+1 ∧ regVal u 1=count ∧ regVal u 2=m ∧
      regVal u 21=1 ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  let a := (Instr.imm 21 1).exec s
  let b := (Instr.bin .add 0 16 21).exec a
  let u := execBlock [.mov 1 17,.mov 2 18] b
  have ha21 : regVal a 21=1 := by
    change (encode w 1).val=1
    exact encode_exact _ _ hw
  have ha16 : regVal a 16=ptr := by
    change regVal (s.put 21 (encode w 1)) 16=ptr
    rw [at_put_other _ _ _ _ (by decide)]
    exact hi.pointer
  have hb0 : regVal b 0=ptr+1 := by
    change (CleanRAMArithmetic.add (a.get 16) (a.get 21)).val=_
    rw [add_exact _ _ (by change regVal a 16+regVal a 21<2^w; rw [ha16,ha21]; exact hf)]
    change regVal a 16+regVal a 21=_
    rw [ha16,ha21]
  have hu0 : regVal u 0=ptr+1 := by simpa [u,execBlock,Instr.exec,at_put_other] using hb0
  have hu1 : regVal u 1=count := by
    simp only [u,b,a,execBlock,List.foldl,Instr.exec,regVal]
    repeat first | rw [get_put_other _ _ _ _ (by decide)] | rw [get_put_same]
    exact hi.countReg
  have hu2 : regVal u 2=m := by
    simp only [u,b,a,execBlock,List.foldl,Instr.exec,regVal]
    repeat first | rw [get_put_other _ _ _ _ (by decide)] | rw [get_put_same]
    exact hi.training
  have hu21 : regVal u 21=1 := by
    simpa [u,b,execBlock,Instr.exec,at_put_other] using ha21
  exact ⟨hu0,hu1,hu2,hu21,rfl,rfl⟩

theorem len_setup {w : ℕ} (s : State w) (m h k : ℕ)
    (h18 : regVal s 18=m) (h19 : regVal s 19=h) (h2 : regVal s 2=k) :
    let u := execBlock lenSetup s
    regVal u 0=m ∧ regVal u 1=h ∧ regVal u 2=k ∧
      regVal u 20=k ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩ <;>
    simp only [lenSetup,execBlock,List.foldl,Instr.exec,regVal] <;>
    (repeat first | rw [get_put_other _ _ _ _ (by decide)] | rw [get_put_same]) <;>
    assumption

macro "pair_frame" : tactic =>
  `(tactic| simp [minSetup,lenSetup,CleanRAMWithinScan.normalize,CleanRAMMinimum.code,
    CleanRAMMinimum.init,CleanRAMMinimum.body,CleanRAMMinimum.compareCount,
    CleanRAMMinimum.advancePair,CleanRAMFilter.lengthCode,CleanRAMFilter.lengthGuard,
    CleanRAMNumeric.Arith.instr,block,preserves,preservesInstr])

theorem passes_runs {n L h : ℕ} (s : State (width n L)) (ptr : ℕ)
    (ps : List (ℕ×ℕ)) (hL : 2≤L) (hh : h≤n+L)
    (hp : ∀ p∈ps,p.1≤h ∧ p.2≤n/3)
    (hi : Inputs s ptr ps.length (n/3) h)
    (hf : ptr+2*ps.length+1<2^width n L) (hm : FlatMem s ptr ps) :
    ∃ u j,Runs code s u j ∧ u.mem=s.mem ∧ u.bits=s.bits ∧
      regVal u 22=(if passesPairs (n/3) h ps then 1 else 0) ∧
      j≤68*ps.length+61 := by
  have hw := filter_bound_fit n L hL
  let a := execBlock minSetup s
  obtain ⟨ha0,ha1,ha2,ha21,ham,hab⟩ :=
    min_setup s ptr ps.length (n/3) h (by omega) (by omega) hi
  have haCode : Runs (block minSetup) s a 9 := block_runs minSetup s
  have haM : FlatMem a ptr ps := by intro i hi; rw [ham]; exact hm i hi
  obtain ⟨b,jb,hb,hb2,hbm,hbb,hjb⟩ :=
    CleanRAMMinimum.code_runs a (ptr+1) (n/3) ps (by omega) (by omega)
      ha0 ha1 ha2 (count_region a ptr ps haM) (fun p h=> (hp p h).2)
  let k := minimumPairs ps
  have hk : k≤n/3 := CleanActualWordBounds.minimumPairs_le ps (n/3) (fun p h=>(hp p h).2)
  have habCode := Runs.seq haCode hb
  have hb18 : regVal b 18=n/3 :=
    (congrArg Fin.val (run_frame habCode (by pair_frame))).trans hi.training
  have hb19 : regVal b 19=h :=
    (congrArg Fin.val (run_frame habCode (by pair_frame))).trans hi.height
  let c := execBlock lenSetup b
  obtain ⟨hc0,hc1,hc2,hc20,hcm,hcb⟩ := len_setup b (n/3) h k hb18 hb19 hb2
  have hcCode : Runs (block lenSetup) b c 7 := block_runs lenSetup b
  obtain ⟨d,hd,hcheck,hdm,hdb⟩ := CleanRAMFilter.length_actual c hL hh hk hc0 hc1 hc2
  have hprefix := Runs.seq haCode (Runs.seq hb (Runs.seq hcCode hd))
  have hd21 : regVal d 21=1 :=
    (congrArg Fin.val (run_frame (Runs.seq hb (Runs.seq hcCode hd)) (by pair_frame))).trans ha21
  let e := (Instr.bin .eq 22 15 21).exec d
  have he22 : regVal e 22=(if 0<k ∧ lengthInterval (n/3) h k then 1 else 0) := by
    rw [norm_flag d (by omega) hd21]
    simp only [hcheck]
  have heCode : Runs CleanRAMWithinScan.normalize d e 1 := Runs.prim _ _
  have hpre := Runs.seq hprefix heCode
  have heM : e.mem=s.mem := hdm.trans (hcm.trans (hbm.trans ham))
  have heB : e.bits=s.bits := hdb.trans (hcb.trans (hbb.trans hab))
  have htest : passesPairs (n/3) h ps =
      (decide (0<k ∧ lengthInterval (n/3) h k) &&
        ps.all (fun p=>decide (within (n/3) h p.1 p.2 k))) := rfl
  by_cases hpass : 0<k ∧ lengthInterval (n/3) h k
  · have heok : regVal e 22=1 := by rw [he22,ite_eq_left hpass]
    have hr : Ready e ptr ps.length (n/3) h k := by
      refine ⟨?_,?_,?_,?_,?_,?_,heok⟩
      · exact (congrArg Fin.val (run_frame hpre (by pair_frame))).trans hi.pointer
      · exact (congrArg Fin.val (run_frame hpre (by pair_frame))).trans hi.countReg
      · exact (congrArg Fin.val (run_frame hpre (by pair_frame))).trans hi.training
      · exact (congrArg Fin.val (run_frame hpre (by pair_frame))).trans hi.height
      · exact (congrArg Fin.val (run_frame (Runs.seq hd heCode) (by pair_frame))).trans hc20
      · exact (congrArg Fin.val (run_frame heCode (by pair_frame))).trans hd21
    have hemem : FlatMem e ptr ps := by intro i hi; rw [heM]; exact hm i hi
    obtain ⟨u,ju,hu,hum,hub,hval,hju⟩ :=
      scan_runs e ptr ps hL hh hk hp hr (by omega) hemem
    have hgo : (e.get 22).val≠0 := by change regVal e 22≠0; rw [heok]; decide
    refine ⟨u,1+9+(1+jb+(1+7+(1+29+(1+1+(1+ju))))),
      Runs.seq haCode (Runs.seq hb (Runs.seq hcCode (Runs.seq hd (Runs.seq heCode (Runs.yes hgo hu))))),
      hum.trans heM,hub.trans heB,?_,by omega⟩
    rw [htest,decide_eq_true hpass,Bool.true_and]
    exact hval
  · have hzero : (e.get 22).val=0 := by change regVal e 22=0; rw [he22,ite_eq_right hpass]
    refine ⟨e,1+9+(1+jb+(1+7+(1+29+(1+1+2)))),
      Runs.seq haCode (Runs.seq hb (Runs.seq hcCode (Runs.seq hd (Runs.seq heCode (Runs.no hzero (Runs.skip e)))))),
      heM,heB,?_,by omega⟩
    rw [htest,decide_eq_false hpass,Bool.false_and]
    exact hzero

#print axioms passes_runs
end AssemblyP1.CleanRAMPassesPairs
