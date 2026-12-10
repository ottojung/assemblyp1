import AssemblyP1.CleanRAMArcStore

/-! One compact edge becomes one indexed arc. The two endpoint
lookups are read-only and the output is disjoint from the trie. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMArcBody
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphCompactEmit (EdgeAt)
open CleanRAMVertexEndpoint (endpoint)
open CleanRAMArcEndpoint CleanRAMArcStore
open CleanRAMTrieInsert CleanRAMTrieSeparation
open CleanRAMDictionaryBlock (DictAt)
open CleanRAMGraphCompactLoop (edge_frame)
open CleanFixedTrie CleanObservedGraph CleanVertexIndex ResearchQuestions OrientedRigidity
open CleanRAMCopy (Outside)
variable {w L : ℕ}

structure Ready (s : State w) (root alloc src dst L left : ℕ) : Prop where
  rootReg : regVal s 23=root
  allocReg : regVal s 16=alloc
  source : regVal s 25=src
  dest : regVal s 24=dst
  lenReg : regVal s 26=L-1
  count : regVal s 27=left

def advance : List Arith :=
  [.imm 4 5,.bin .add 25 25 4,.imm 4 7,.bin .add 24 24 4,
   .imm 4 1,.bin .sub 27 27 4]
def body : Code := .seq (CleanRAMArcEndpoint.code false 28)
  (.seq (CleanRAMArcEndpoint.code true 29)
    (.seq CleanRAMArcStore.code (block (advance.map Arith.instr))))

theorem endpoint_preserves (suffix : Bool) (dst r : Reg)
    (hr : r∈[(16 : Reg),23,24,25,26,27,28,29]) (hne : r≠dst) :
    preserves r (CleanRAMArcEndpoint.code suffix dst) := by
  have h1 : r∈[(16 : Reg),18,23,24,25,26,27,28,29,30,31] := by simp at hr ⊢; tauto
  have h2 : 10≤r.val := by
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h4 : r≠4 := by intro he; rw [he] at h2; omega
  exact ⟨CleanRAMVertexInsert.setup_preserves suffix r h1,
    CleanRAMGraphGatherStep.lookup_preserves r h2,h4,hne⟩

theorem advance_runs (s : State w) (root alloc src dst left : ℕ)
    (hr : Ready s root alloc src dst L (left+1)) (hs : src+5<2^w) (hd : dst+7<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 13 ∧
      Ready t root alloc (src+5) (dst+7) L left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 27).isLt
    change regVal s 27<2^w at h
    rw [hr.count] at h
    omega
  have hsafe : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.source,hr.dest,hr.count,
      hs,hd,hl,show 5<2^w by omega,show 7<2^w by omega,show 1<2^w by omega]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hsafe
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.rootReg,hr.allocReg,hr.source,hr.dest,hr.lenReg,hr.count]

set_option maxHeartbeats 1000000 in
theorem body_runs (s : State w) (root alloc lo src dst left readLo readHi : ℕ)
    (p : DNARead L×Entry) (d : Dictionary) (S : Finset ℕ) (e : Arc L d.next)
    (hr : Ready s root alloc src dst L (left+1))
    (hD : DictAt s root lo alloc d S) (hvalid : d.Valid)
    (hc : EdgeAt s readLo readHi src p) (he : arc? d p=some e)
    (hL : 2≤L) (hsep : src+5≤ dst) (hread : readHi≤ dst) (halloc : alloc≤ dst)
    (hf : dst+7<2^w) :
    ∃ t k,Runs body s t k ∧ k≤26*(L-1)+199 ∧
      Ready t root alloc (src+5) (dst+7) L left ∧
      DictAt t root lo alloc d S ∧ ArcAt t readLo readHi dst e ∧
      (∀ a,Outside a dst 7 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨hew,hee,htail,hhead⟩ := (arc?_eq d p e).mp he
  have htid : vertexId d (endpoint false p.1)=some e.tail := by simpa [endpoint,hew] using htail
  have hhid : vertexId d (endpoint true p.1)=some e.head := by simpa [endpoint,hew] using hhead
  obtain ⟨u,j,hu,hj,hu28,hum,hub⟩ :=
    lookup_id_runs s src root alloc lo readLo readHi p d S false e.tail 28 hc hD hvalid htid
      hr.rootReg hr.source hr.lenReg hr.allocReg (by omega) hL (by omega)
  have hureg (r : Reg) (hh : r∈[(16 : Reg),23,24,25,26,27]) : regVal u r=regVal s r := by
    have h1 : r∈[(16 : Reg),23,24,25,26,27,28,29] := by simp at hh ⊢; tauto
    have h2 : r≠28 := by simp at hh; rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact congrArg Fin.val (run_frame hu (endpoint_preserves false 28 r h1 h2))
  have huD : DictAt u root lo alloc d S :=
    ⟨hum.symm ▸ hD.tree,hD.nonnull,hum.symm ▸ hD.sep,hum.symm ▸ hD.nodes,hD.packed,hD.below,hD.above⟩
  have huc : EdgeAt u readLo readHi src p := by
    apply edge_frame s u readLo readHi src p hc <;> intros <;> rw [hum]
  obtain ⟨v,k,hv,hk,hv29,hvm,hvb⟩ :=
    lookup_id_runs u src root alloc lo readLo readHi p d S true e.head 29 huc huD hvalid hhid
      ((hureg 23 (by decide)).trans hr.rootReg) ((hureg 25 (by decide)).trans hr.source)
      ((hureg 26 (by decide)).trans hr.lenReg) ((hureg 16 (by decide)).trans hr.allocReg)
      (by omega) hL (by omega)
  have hvreg (r : Reg) (hh : r∈[(16 : Reg),23,24,25,26,27]) : regVal v r=regVal s r := by
    have h1 : r∈[(16 : Reg),23,24,25,26,27,28,29] := by simp at hh ⊢; tauto
    have h2 : r≠29 := by simp at hh; rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (congrArg Fin.val (run_frame hv (endpoint_preserves true 29 r h1 h2))).trans (hureg r hh)
  have hv28 : regVal v 28=e.tail.val :=
    (congrArg Fin.val (run_frame hv (endpoint_preserves true 29 28 (by decide) (by decide)))).trans hu28
  have hvc : EdgeAt v readLo readHi src (e.word,e.entry) := by
    rw [hew,hee]
    apply edge_frame u v readLo readHi src p huc <;> intros <;> rw [hvm]
  obtain ⟨z,hz,hza,hzf,hzb⟩ :=
    store_runs v readLo readHi src dst e hvc ((hvreg 25 (by decide)).trans hr.source)
      ((hvreg 24 (by decide)).trans hr.dest) hv28 hv29 hsep hread hf
  have hzreg (r : Reg) (hh : r∈[(16 : Reg),23,24,25,26,27]) : regVal z r=regVal s r := by
    have h1 : 5≤r.val := by simp at hh; rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h2 : r≠30 := by simp at hh; rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h3 : r≠31 := by simp at hh; rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (congrArg Fin.val (run_frame hz (store_preserves r h1 h2 h3))).trans (hvreg r hh)
  have hzr : Ready z root alloc src dst L (left+1) :=
    ⟨(hzreg 23 (by decide)).trans hr.rootReg,(hzreg 16 (by decide)).trans hr.allocReg,
      (hzreg 25 (by decide)).trans hr.source,(hzreg 24 (by decide)).trans hr.dest,
      (hzreg 26 (by decide)).trans hr.lenReg,(hzreg 27 (by decide)).trans hr.count⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs z root alloc src dst left hzr (by omega) hf
  have hframe (a : Word w) (ha : Outside a dst 7) : t.mem a=s.mem a := by
    rw [htm,hzf a ha,hvm,hum]
  have hagr : AgreesOn s.mem t.mem S := by
    intro q hq i hi
    have hqa := hD.below q hq
    apply hframe
    left
    rw [encode_exact _ _ (by omega)]
    omega
  have htD : DictAt t root lo alloc d S :=
    ⟨treeAt_agrees s.mem t.mem S hagr _ _ hD.tree hD.nodes,hD.nonnull,
      sep_agrees s.mem t.mem S hagr _ _ hD.tree hD.nodes hD.sep,
      by rw [nodes_agrees s.mem t.mem S hagr _ _ hD.tree hD.nodes]; exact hD.nodes,
      hD.packed,hD.below,hD.above⟩
  have hta : ArcAt t readLo readHi dst e := by
    refine ⟨?_,?_,?_⟩
    · apply edge_frame z t readLo readHi dst (e.word,e.entry) hza.1 <;> intros <;> rw [htm]
    · rw [htm]; exact hza.2.1
    · rw [htm]; exact hza.2.2
  exact ⟨t,1+j+(1+k+(1+95+13)),Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),by omega,
    htr,htD,hta,hframe,htb.trans (hzb.trans (hvb.trans hub))⟩

#print axioms body_runs
end AssemblyP1.CleanRAMArcBody
