import AssemblyP1.CleanRAMOuterHeader

/-! Actual input preparation followed by the dictionary and matcher.
The fixed header survives the entire construction, and the matcher
is strictly below the descriptor of the subsequent selector. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMainInput
open ResearchQuestions CleanExplicitOutput CleanFullEstimator CleanTripleSplit
open CleanFixedTrie CleanReadDictionary CleanTrieFlatten CleanDictionaryMatcher
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMDictionaryBlock
open CleanRAMStreamRows CleanRAMLocalItems CleanRAMLargeControlMem
open CleanRAMOuterHeader CleanRAMOuterLayout CleanRAMCopy

def code : Code := .seq CleanRAMInputShift.code
  (.seq CleanRAMOuterHeader.code CleanRAMMatcherShifted.code)

set_option maxHeartbeats 1200000 in
theorem entry_runs {n L : ℕ} (s : State (width n L)) (r : Input n L)
    (confidence : ℕ) (hL : 2≤L) (hn : 64*L≤n)
    (h30 : regVal s 30=n) (h26 : regVal s 26=L) (h9 : regVal s 9=confidence)
    (hin : CleanRAMInput.InputRegion s 0 r) :
    let u := resize (splitLen_eq n) (readAt r)
    let d := build (sampleRecords (block1 u) (block2 u) (block3 u))
    ∃ t alloc S k,Runs code s t k ∧ k≤(522*L+486)*n+365 ∧
      Header t n L confidence ∧
      RowsLay t.mem (alloc+11*CleanRAMMatcherShifted.capacity n L) (fromDictionary d).rows.size (fromDictionary d).rows ∧
      TerminalsAt t (alloc+7*CleanRAMMatcherShifted.capacity n L) (fromDictionary d).terminal ∧
      CleanRAMInput.InputRegion t 32 r ∧ t.bits=s.bits ∧
      n*L+33+8≤alloc ∧ alloc≤n*L+33+8+8*(n*L) ∧
      alloc+16*CleanRAMMatcherShifted.capacity n L≤descriptor n L ∧
      DictAt t (n*L+33) (n*L+33) alloc d S ∧ CountsBound d n ∧
      ValuesAt t 0 4 [n*L+33,alloc,d.next] := by
  dsimp only
  have hf := limit_fit n L hL hn
  unfold limit nearBase at hf
  obtain ⟨a,ha,hai,ha30,ha26,ha9,_,hab⟩ :=
    CleanRAMInputShift.shift_runs s r h30 h26 hin (by unfold CleanRAMInputShift.inputBase; omega)
  obtain ⟨b,hb,hbh,hb30,hb26,hbf,hbb⟩ :=
    CleanRAMOuterHeader.setup_runs a confidence ha30 ha26 (ha9.trans h9) hL hn
  have hbi : CleanRAMInput.InputRegion b 32 r := by
    intro i j
    have hi := CleanRAMInput.row_bound i 32 (L:=L)
    have hj := j.isLt
    rw [hbf _ (by rw [encode_exact _ _ (by omega)]; omega)]
    exact hai i j
  obtain ⟨t,alloc,S,k,ht,hk,hrows,hterm,hti,htb,hal,hal',hd,hcount,_,_,_,hsave,htf⟩ :=
    CleanRAMMatcherShifted.entry_runs b r (by omega) hL hb30 hb26 hbi
  have hth : Header t n L confidence := by
    constructor
    · apply values_frame b t 0 1 _ hbh.dims
      intro j hj
      simp at hj
      exact htf _ (by rw [encode_exact _ _ (by omega)]; omega)
        (Or.inl (by rw [encode_exact _ _ (by omega)]; omega))
    · apply values_frame b t 0 10 _ hbh.layout
      intro j hj
      simp at hj
      exact htf _ (by rw [encode_exact _ _ (by omega)]; omega)
        (Or.inr (by rw [encode_exact _ _ (by omega)]; omega))
  refine ⟨t,alloc,S,1+(12*(n*L)+15)+(1+85+k),Runs.seq ha (Runs.seq hb ht),?_,
    hth,hrows,hterm,hti,htb.trans (hbb.trans hab),hal,hal',matcher_before n L alloc hL hn hal',hd,hcount,hsave⟩
  nlinarith

#print axioms entry_runs
end AssemblyP1.CleanRAMMainInput
