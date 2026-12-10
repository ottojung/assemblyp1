import AssemblyP1.CleanSuffixRAMPositions

/-! Gather the L-1 and L labels from adjacent prefix slices. The two
tables are adjacent, each of size K, and the output arrays follow them. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMPositionTables
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixArrayBuild CleanSuffixLiveIndex CleanSuffixLinkThreshold
open CleanSuffixRAMLabelChoice CleanSuffixRAMPositionStep CleanSuffixRAMPositions
open CleanSuffixRAMBuildLoop (WordsAt)
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
variable {w N : ℕ} [NeZero N]

def nodeSetup : List Arith :=
  [.imm 6 1,.bin .sub 24 23 6,.bin .add 24 21 24,.bin .sub 29 22 15,
   .bin .add 25 22 15,.imm 6 0,.bin .add 26 20 6]
def edgeSetup : List Arith :=
  [.imm 6 0,.bin .add 24 21 23,.bin .add 29 22 6,.bin .add 26 20 6]
def nodeCode : Code := .seq (block (nodeSetup.map Arith.instr)) CleanSuffixRAMPositionLoop.code
def edgeCode : Code := .seq (block (edgeSetup.map Arith.instr)) CleanSuffixRAMPositionLoop.code
def code : Code := .seq nodeCode edgeCode

structure Input (s : State w) (pref edges K L G : ℕ) : Prop where
  live : regVal s 15=K
  height : regVal s 20=G
  prefixes : regVal s 21=pref
  edgeTable : regVal s 22=edges
  readLen : regVal s 23=L

theorem node_setup_runs (s : State w) (pref edges K L G : ℕ)
    (hr : Input s pref edges K L G) (hs : pref+L<2^w) (hd : edges+K<2^w) (hw : 1<2^w) :
    ∃ t,Runs (block (nodeSetup.map Arith.instr)) s t 15 ∧
      Ready t (pref+(L-1)) (edges-K) (edges+K) G ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := hw
  have hL : L-1<2^w := by omega
  have hsrc : pref+(L-1)<2^w := by omega
  have hn : edges-K<2^w := by omega
  have hG : G<2^w := hr.height ▸ (s.get 20).isLt
  have ha : Safe w nodeSetup (regVal s) := by
    simp [nodeSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.live,hr.height,hr.prefixes,hr.edgeTable,hr.readLen,h0,h1,hL,hsrc,hn,hd,hG]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines nodeSetup s ha
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [nodeSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.live,hr.height,hr.prefixes,hr.edgeTable,hr.readLen]

theorem edge_setup_runs (s : State w) (pref edges K L G : ℕ)
    (hr : Input s pref edges K L G) (hs : pref+L<2^w) (h25 : regVal s 25=edges+K+G) :
    ∃ t,Runs (block (edgeSetup.map Arith.instr)) s t 9 ∧
      Ready t (pref+L) edges (edges+K+G) G ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have he : edges<2^w := hr.edgeTable ▸ (s.get 22).isLt
  have hG : G<2^w := hr.height ▸ (s.get 20).isLt
  have ha : Safe w edgeSetup (regVal s) := by
    simp [edgeSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.height,hr.prefixes,hr.edgeTable,hr.readLen,h0,hs,he,hG]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines edgeSetup s ha
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [edgeSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.height,hr.prefixes,hr.edgeTable,hr.readLen,h25]

def keep (r : Reg) : Prop := r=15 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=31
theorem node_preserves (r : Reg) (hr : keep r) : preserves r nodeCode := by
  rcases hr with h|h|h|h|h|h <;> subst r <;>
    simp [nodeCode,nodeSetup,CleanSuffixRAMPositionLoop.code,CleanSuffixRAMPositionStep.body,readCode,CleanSuffixRAMPositionStep.advance,
      block,preserves,preservesInstr,Arith.instr]

theorem edge_preserves (r : Reg) (hr : keep r) : preserves r edgeCode := by
  rcases hr with h|h|h|h|h|h <;> subst r <;>
    simp [edgeCode,edgeSetup,CleanSuffixRAMPositionLoop.code,CleanSuffixRAMPositionStep.body,readCode,CleanSuffixRAMPositionStep.advance,
      block,preserves,preservesInstr,Arith.instr]

theorem frame_input (s t : State w) (pref edges K L G : ℕ) (hr : Input s pref edges K L G)
    (hf : ∀ r,keep r → regVal t r=regVal s r) : Input t pref edges K L G :=
  ⟨(hf 15 (by simp [keep])).trans hr.live,(hf 20 (by simp [keep])).trans hr.height,
    (hf 21 (by simp [keep])).trans hr.prefixes,(hf 22 (by simp [keep])).trans hr.edgeTable,
    (hf 23 (by simp [keep])).trans hr.readLen⟩

theorem positions_pair_runs (s : State w) (pref edges L G : ℕ) (b : Build N) (hb : Valid b)
    (hr : Input s pref edges b.live L G) (hc : G+L≤b.len+1)
    (hprev : pref+b.len+1≤edges-b.live) (hK : b.live≤edges)
    (hf : edges+b.live+2*G<2^w)
    (hm : WordsAt Fin.val s pref b.ends.toList)
    (hn : ∀ v,LabelAt s (edges-b.live) (liveForest b hb) (L-1) v)
    (he : ∀ v,LabelAt s edges (liveForest b hb) L v) :
    ∃ t,Runs code s t (40*G+29) ∧
      regVal t 15=b.live ∧ regVal t 20=G ∧ regVal t 23=L ∧
      regVal t 25=edges+b.live+2*G ∧ regVal t 31=regVal s 31 ∧
      IDsAt t (edges+b.live) (List.ofFn (fun r : Fin G=>(positions b hb (L-1) G r).val)) ∧
      IDsAt t (edges+b.live+G) (List.ofFn (fun r : Fin G=>(positions b hb L G r).val)) ∧
      (∀ x,Outside x (edges+b.live) (2*G) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let K := b.live
  obtain ⟨u,hu,hur,hum,hub⟩ := node_setup_runs s pref edges K L G hr (by omega) (by omega) (by have := hb.1.n_pos; omega)
  have hmu : WordsAt Fin.val u pref b.ends.toList := by intro i a ha; rw [hum]; exact hm i a ha
  have hnu : ∀ v,LabelAt u (edges-K) (liveForest b hb) (L-1) v := by
    intro v; unfold LabelAt; rw [hum]; exact hn v
  obtain ⟨v,hv,hvr,hvn,hvf,hvb⟩ :=
    positions_runs u pref (edges-K) (edges+K) b hb (L-1) G (by omega) hur
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hmu hnu
  have hrunV : Runs nodeCode s v (1+15+(20*G+1)) := Runs.seq hu hv
  have hvInput := frame_input s v pref edges K L G hr
    (fun r h=>congrArg Fin.val (run_frame hrunV (node_preserves r h)))
  obtain ⟨z,hz,hzr,hzm,hzb⟩ :=
    edge_setup_runs v pref edges K L G hvInput (by omega) hvr.destination
  have hmz : WordsAt Fin.val z pref b.ends.toList := by
    intro i a ha
    have hi := (List.getElem?_eq_some_iff.mp ha).1
    have hi' : i<b.len+1 := by simpa [hb.2.2.1] using hi
    rw [hzm,hvf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega),hum]
    exact hm i a ha
  have hez : ∀ v,LabelAt z edges (liveForest b hb) L v := by
    intro q
    have hq := q.isLt
    unfold LabelAt
    rw [hzm,hvf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega),hum]
    exact he q
  obtain ⟨t,ht,htr,hte,htf,htb⟩ :=
    positions_runs z pref edges (edges+K+G) b hb L G hc hzr (by omega) (by omega)
      (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hmz hez
  have hrun := Runs.seq hrunV (Runs.seq hz ht)
  have hrunE : Runs edgeCode v t (1+9+(20*G+1)) := Runs.seq hz ht
  have hkreg (r : Reg) (h : keep r) : regVal t r=regVal s r :=
    (congrArg Fin.val (run_frame hrunE (edge_preserves r h))).trans
      (congrArg Fin.val (run_frame hrunV (node_preserves r h)))
  refine ⟨t,?_,(hkreg 15 (by simp [keep])).trans hr.live,
    (hkreg 20 (by simp [keep])).trans hr.height,(hkreg 23 (by simp [keep])).trans hr.readLen,
    by rw [htr.destination]; omega,hkreg 31 (by simp [keep]),?_,hte,?_,htb.trans (hzb.trans (hvb.trans hub))⟩
  · have hcost : 1+(1+15+(20*G+1))+(1+9+(20*G+1))=40*G+29 := by omega
    rw [←hcost]
    exact hrun
  · intro i hi
    have hi' : i<G := by simpa using hi
    rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega),hzm]
    exact hvn i hi
  · intro x hx
    rw [htf _ (by unfold Outside at *; omega),hzm,hvf _ (by unfold Outside at *; omega),hum]

#print axioms positions_pair_runs
end AssemblyP1.CleanSuffixRAMPositionTables
