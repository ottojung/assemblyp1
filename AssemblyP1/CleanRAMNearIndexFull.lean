import AssemblyP1.CleanRAMRepIndexSetup

/-! Complete near-candidate source indexer from raw circular DNA,
including the representative array and actual live count. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearIndexFull
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMPlacement CleanRAMRegisterFrame
open CleanRAMJunctionInit CleanRAMRepIndexSetup CleanSuffixRAMIndexSetup
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanSuffixArrayBuild CleanSuffixLiveIndex CleanCircularMatcher
open CleanNearIndex CleanConcreteComposition ResearchQuestions
variable {w : ℕ}

def code : Code := .seq CleanSuffixRAMCircularIndex.code
  (.seq (block (CleanRAMRepIndexSetup.setup.map Arith.instr)) CleanRAMRepresentatives.code)

theorem reps_preserves (r : Reg) (hr : 24≤r.val) (h29 : r≠29) :
    preserves r CleanRAMRepresentatives.code := by
  have h18 : r≠18 := by intro he; rw [he] at hr; omega
  have h5 : r≠5 := by intro he; rw [he] at hr; omega
  have h7 : r≠7 := by intro he; rw [he] at hr; omega
  refine ⟨CleanRAMJunctionReps.reps_preserves r hr h29,?_⟩
  simp only [CleanRAMRepTail.code,preserves]
  refine ⟨h18,?_⟩
  simp only [CleanRAMRepTail.chooseCode,preserves]
  refine ⟨trivial,CleanRAMBooth.booth_preserves r (by omega),?_⟩
  simp [CleanRAMRepFallback.emitCode,CleanRAMRepFallback.emitSetup,
    CleanRAMRepFallback.emitStore,CleanRAMRepFallback.emitFinish,
    block,preserves,preservesInstr,Arith.instr,h5,h7,h18,h29]

set_option maxHeartbeats 2000000 in
theorem index_runs (s : State w) (D : DNAGenome) (src dst L : ℕ)
    (hL : 1≤L) (hG : L≤D.len)
    (h20 : regVal s 20=src) (h21 : regVal s 21=dst)
    (h22 : regVal s 22=D.len) (h23 : regVal s 23=L) (h31 : regVal s 31=src)
    (hsep : src+D.len≤dst)
    (hf : let M := D.len+L-1
          let N := 2*M+1
          endAddr (dst+M+8*N) M N D.len+4*N+D.len<2^w)
    (hD : ReadAt s src D.sym) :
    let xs := circularText D L
    let : NeZero (2*xs.length+1) := ⟨by omega⟩
    let b := build xs
    let hb := (build_valid xs).1
    let pref := dst+xs.length+8*(2*xs.length+1)
    let finish := endAddr pref xs.length b.live D.len
    let I := indexer minStart L D
    ∃ t k,Runs code s t k ∧ k≤2827*D.len+697 ∧
      regVal t 25=finish-D.len ∧ regVal t 26=finish ∧
      regVal t 27=b.live ∧ regVal t 28=D.len ∧
      regVal t 30=finish+4*b.live ∧ regVal t 31=src ∧
      (∀ j, j<xs.length → t.mem (encode w (dst+j))=encode w (xs[j]!.val)) ∧
      IDsAt t (edgeOut pref xs.length b.live D.len) (List.ofFn (fun r : Fin D.len=>(positions b hb L D.len r).val)) ∧
      regVal t 18=I.representatives.length ∧
      regVal t 29=finish+4*b.live+I.representatives.length ∧
      IDsAt t (finish+4*b.live) I.representatives ∧
      (∀ x,Outside x dst (finish+4*b.live+D.len-dst) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  let xs := circularText D L
  let : NeZero (2*xs.length+1) := ⟨by omega⟩
  let b := build xs
  let hb := (build_valid xs).1
  let M := xs.length
  let K := b.live
  let G := D.len
  let pref := dst+M+8*(2*M+1)
  let finish := endAddr pref M K G
  let nodes := positions b hb (L-1) G
  let edges := positions b hb L G
  have hlen : M=G+L-1 := circularText_len D L
  have hK : K≤2*M+1 := hb.1.n_le
  have hg := D.len_pos
  have hspace : dst+M+8*(2*M+1)+2*(M+1)+3*(2*M+1)+2*G+4*(2*M+1)+G<2^w := by
    dsimp only at hf
    simp only [endAddr,edgeOut,nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,next,heads] at hf
    omega
  have hfit : finish+4*K+G<2^w := by
    simp only [finish,pref,endAddr,edgeOut,nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,next,heads]
    omega
  obtain ⟨u,j,hu,hj,hu15,hu20,hu23,hu25,hu31,hutext,hun,hue,huf,hub⟩ :=
    CleanSuffixRAMCircularIndex.circular_index_runs s D src dst L hL hG h20 h21 h22 h23 hsep
      (by simp only [endAddr,edgeOut,nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,next,heads]; omega) hD
  have hfinishG : 2*G≤ finish := by simp only [finish,endAddr,edgeOut]; omega
  obtain ⟨v,hv,hvr,hv30,hv31,hvm,hvb⟩ := setup_runs u finish K G src hu15 hu20 hu25 (hu31.trans h31)
    hfinishG hfit (by omega)
  have hnp : finish-2*G=nodeOut pref M K := by simp only [finish,endAddr,edgeOut]; omega
  have hep : finish-G=edgeOut pref M K G := by simp only [finish,endAddr]; omega
  have hvD : ReadAt v src D.sym := by
    intro i
    have hi := i.isLt
    rw [hvm,huf _ (by unfold Outside; left; rw [encode_exact _ _ (by omega)]; omega)]
    exact hD i
  have hvn : IDsAt v (finish-2*G) (List.ofFn fun r=>(nodes r).val) := by
    rw [hnp]
    exact CleanRAMJunctionOutgoing.ids_frame u v _ _ hun (fun i _=>congrFun hvm _)
  have hve : IDsAt v (finish-G) (List.ofFn fun r=>(edges r).val) := by
    rw [hep]
    exact CleanRAMJunctionOutgoing.ids_frame u v _ _ hue (fun i _=>congrFun hvm _)
  obtain ⟨t,k,ht,hk,ht18,ht29,htout,htf,htb⟩ := CleanRAMRepresentatives.reps_runs v D src
    (finish-2*G) (finish-G) finish (finish+4*K) L nodes edges hvr hv30 hv31
    (by omega) (by simp only [finish,pref,endAddr,edgeOut,nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,next,heads]; omega)
    (by change finish-2*G+G≤ finish; omega) (by change finish-G+G≤ finish; omega) (by omega) hfit hvD hvn hve
  have hrep : (indexer minStart L D).representatives=repIndices minStart L D nodes edges := rfl
  have hreg (r : Reg) (hr : 24≤r.val) (h29 : r≠29) : regVal t r=regVal v r :=
    congrArg Fin.val (run_frame ht (reps_preserves r hr h29))
  refine ⟨t,1+j+(1+23+k),Runs.seq hu (Runs.seq hv ht),?_,
    (hreg 25 (by decide) (by decide)).trans hvr.edges,
    (hreg 26 (by decide) (by decide)).trans hvr.table,
    (hreg 27 (by decide) (by decide)).trans hvr.capacity,
    (hreg 28 (by decide) (by decide)).trans hvr.height,
    (hreg 30 (by decide) (by decide)).trans hv30,
    (hreg 31 (by decide) (by decide)).trans hv31,
    ?_,?_,?_,?_,?_,?_,htb.trans (hvb.trans hub)⟩
  · change j≤1159*M+515 at hj
    change k≤32*K+381*G+125 at hk
    omega
  · intro i hi
    change i<M at hi
    have hdst : dst+i<2^w := by omega
    have hf' : dst+M≤finish := by
      simp only [finish,pref,endAddr,edgeOut,nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,next,heads]
      omega
    rw [htf _ (by unfold Outside; left; rw [encode_exact _ _ hdst]; omega)
      (by unfold Outside; left; rw [encode_exact _ _ hdst]; omega),hvm]
    exact hutext i hi
  · rw [←hep]
    apply CleanRAMJunctionOutgoing.ids_frame v t _ _ hve
    intro i hi
    have hi' : i<G := by simpa using hi
    apply htf <;> unfold Outside <;> left <;> rw [encode_exact _ _ (by omega)] <;> omega
  · rw [hrep]; exact ht18
  · rw [hrep]; exact ht29
  · rw [hrep]; exact htout
  · intro x hx
    change Outside x dst (finish+4*K+G-dst) at hx
    have hfinish : dst≤ finish := by simp only [finish,pref,endAddr,edgeOut,nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,next,heads]; omega
    rw [htf _ (by unfold Outside at *; omega) (by unfold Outside at *; omega),hvm,
      huf _ (by change Outside x dst (finish-dst); unfold Outside at *; omega)]

#print axioms index_runs
end AssemblyP1.CleanRAMNearIndexFull
