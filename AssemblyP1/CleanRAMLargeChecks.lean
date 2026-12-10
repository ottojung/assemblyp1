import AssemblyP1.CleanRAMLargeValidate
import AssemblyP1.CleanRAMPassesPairs

/-! Validity and representative filtering on the actual materialized
buffers. The filter is not executed if validity fails. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeChecks
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMReachMarks
open CleanLargeCountVector CleanLargeScore CleanLocalFilter CleanObservedGraph
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM (FlatEdges recordOf RegionsDisjoint)
open CleanRAMSparseAccum (FlatMem)
variable {w L K : ℕ}

-- 26 = representative-pair base, 27 = representative count,
-- 28 = training sample count. They survive the validity check.
def filterSetup : List Instr := [.mov 16 26,.mov 17 27,.mov 19 18,.mov 18 28]
def filterCode : Code := .seq (block filterSetup) CleanRAMPassesPairs.code
def checksCode : Code := .seq CleanRAMLargeValidate.code
  (.branch 20 filterCode (.prim (.imm 22 0)))

theorem setup_runs (s : State w) (ptr count m h : ℕ)
    (h26 : regVal s 26=ptr) (h27 : regVal s 27=count)
    (h28 : regVal s 28=m) (h18 : regVal s 18=h) :
    ∃ t,Runs (block filterSetup) s t 9 ∧ CleanRAMPassesPairs.Inputs t ptr count m h ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let t := execBlock filterSetup s
  refine ⟨t,block_runs _ _,?_,rfl,rfl⟩
  constructor <;>
    simp only [t,filterSetup,execBlock,List.foldl,Instr.exec,regVal] <;>
    (repeat first | rw [get_put_other _ _ _ _ (by decide)] | rw [get_put_same]) <;>
    assumption

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem valid_preserves (r : Reg) (hr : r∈[(18 : Reg),24,25,26,27,28,29,30,31]) :
    preserves r CleanRAMLargeValidate.code := by
  refine ⟨CleanRAMLargeValidate.balance_preserves r ?_,?_⟩
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr ⊢
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 1400000 in
theorem checks_runs {n h : ℕ} (s : State (width n L)) (base ptr rep : ℕ)
    (xs : Weighted L K) (flag : Arc L K → Bool)
    (hL : 2≤L) (hh : h≤n)
    (hb : base+K<2^width n L) (hp : ptr+3*xs.length<2^width n L)
    (hdisj : RegionsDisjoint base K ptr xs.length)
    (hrepfit : rep+2*(repPairs flag xs).length+1<2^width n L)
    (hrepsep : rep+2*(repPairs flag xs).length≤base ∨ base+K≤rep)
    (hxs : xs.length≤n) (hweight : ∀ p∈xs,p.2≤h)
    (htrain : ∀ p∈repPairs flag xs,p.2≤n/3)
    (hr : CleanBalanceScanRAM.Ready s base ptr xs.length)
    (h16 : regVal s 16=K) (h17 : regVal s 17=n) (h18 : regVal s 18=h)
    (h24 : regVal s 24=L) (h25 : regVal s 25=xs.length)
    (h22 : regVal s 22=boolWord (allPositive xs)) (h23 : regVal s 23=total xs)
    (h26 : regVal s 26=rep) (h27 : regVal s 27=(repPairs flag xs).length)
    (h28 : regVal s 28=n/3)
    (hflat : FlatEdges s ptr (recordOf xs)) (hrep : FlatMem s rep (repPairs flag xs)) :
    ∃ t k,Runs checksCode s t k ∧ k≤20*K+102*xs.length+138 ∧
      regVal t 22=boolWord (validate L h K xs && decide (L≤h) && passesPairs (n/3) h (repPairs flag xs)) ∧
      (∀ a : Word (width n L),Outside a base K → t.mem a=s.mem a) ∧ t.bits=s.bits ∧
      (regVal t 22=1 → regVal t 19=h) := by
  obtain ⟨u,hu,hu20,huf,_,hub⟩ :=
    CleanRAMLargeValidate.validate_runs s base ptr xs hL hh hb hp hdisj hxs hweight
      hr h16 h17 h18 h24 h25 h22 h23 hflat
  let b := validate L h K xs && decide (L≤h)
  have hreg (r : Reg) (he : r∈[(18 : Reg),24,25,26,27,28,29,30,31]) :
      regVal u r=regVal s r := congrArg Fin.val (run_frame hu (valid_preserves r he))
  have hplen := CleanRAMLargeVectorLoop.rep_length_le flag xs
  have hpair : ∀ p∈repPairs flag xs,p.1≤h ∧ p.2≤n/3 := by
    intro p hm
    refine ⟨?_,htrain p hm⟩
    unfold repPairs at hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact hweight q (List.mem_filter.mp hq).1
  cases he : b
  · have hz : (u.get 20).val=0 := by change regVal u 20=0; rw [hu20]; change boolWord b=0; rw [he]; rfl
    let t := (Instr.imm 22 0).exec u
    refine ⟨t,1+(20*K+34*xs.length+65)+2,Runs.seq hu (Runs.no hz (Runs.prim _ _)),by omega,
      ?_,huf,hub,?_⟩
    · change (encode (width n L) 0).val=boolWord (b && _)
      rw [he]; simp [boolWord,encode_exact _ _ (by positivity : 0<2^width n L)]
    · intro hh
      change (encode (width n L) 0).val=1 at hh
      simp [encode_exact _ _ (by positivity : 0<2^width n L)] at hh
  · have hg : (u.get 20).val≠0 := by change regVal u 20≠0; rw [hu20]; change boolWord b≠0; rw [he]; decide
    obtain ⟨v,hv,hvr,hvm,hvb⟩ := setup_runs u rep (repPairs flag xs).length (n/3) h
      ((hreg 26 (by decide)).trans h26) ((hreg 27 (by decide)).trans h27)
      ((hreg 28 (by decide)).trans h28) ((hreg 18 (by decide)).trans h18)
    have hvmem : FlatMem v rep (repPairs flag xs) := by
      intro i hi
      obtain ⟨ha,hb'⟩ := hrep i hi
      refine ⟨?_,?_⟩
      · rw [hvm,huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
        exact ha
      · rw [hvm,huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
        exact hb'
    obtain ⟨t,k,ht,htm,htb,ht22,hk⟩ := CleanRAMPassesPairs.passes_runs v rep
      (repPairs flag xs) hL (by omega) hpair hvr hrepfit hvmem
    refine ⟨t,1+(20*K+34*xs.length+65)+(1+(1+9+k)),
      Runs.seq hu (Runs.yes hg (Runs.seq hv ht)),by omega,?_,?_,htb.trans (hvb.trans hub),?_⟩
    · change regVal t 22=boolWord (b && _)
      rw [he]
      simpa [boolWord] using ht22
    · intro a ha
      rw [htm,hvm,huf a ha]
    · intro _
      exact (congrArg Fin.val (run_frame ht (by decide : preserves 19 CleanRAMPassesPairs.code))).trans hvr.height

theorem checks_preserves (r : Reg) (hr : r∈[(24 : Reg),25,26,27,28,29,30,31]) :
    preserves r checksCode := by
  refine ⟨valid_preserves r ?_,?_⟩
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr ⊢
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms checks_runs
end AssemblyP1.CleanRAMLargeChecks
