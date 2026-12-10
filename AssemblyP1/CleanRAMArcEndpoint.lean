import AssemblyP1.CleanRAMVertexBuild
import AssemblyP1.CleanObservedGraph

/-! Read the assigned vertex ID by walking the existing pointer trie.
This is a fixed read-only endpoint lookup, with the encoded ID decoded
into the specified output register. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMArcEndpoint
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMVertexEndpoint CleanRAMVertexInsert CleanRAMGraphCompactEmit
open CleanRAMDictionaryBlock (DictAt)
open CleanRAMTrieLookup CleanRAMTrieTerminal CleanRAMGraphGatherStep
open CleanFixedTrie CleanVertexIndex CleanCircularMatcher
open ResearchQuestions
variable {w L : ℕ}

def code (suffix : Bool) (dst : Reg) : Code :=
  .seq (block (CleanRAMVertexEndpoint.setup suffix))
    (.seq lookupCode (.seq (.prim (.imm 4 1)) (.prim (.bin .sub dst 6 4))))

theorem lookup_id_runs (s : State w) (row root alloc lo readLo readHi : ℕ)
    (p : DNARead L×Entry) (d : Dictionary) (S : Finset ℕ) (suffix : Bool)
    (i : Fin d.next) (dst : Reg)
    (hc : EdgeAt s readLo readHi row p) (hd : DictAt s root lo alloc d S)
    (hvalid : d.Valid) (hID : vertexId d (endpoint suffix p.1)=some i)
    (hr : regVal s 23=root) (hrow : regVal s 25=row)
    (hl : regVal s 26=L-1) (ha : regVal s 16=alloc)
    (hf : readHi+1<2^w) (hL : 2≤L) (hw : 4≤2^w) :
    ∃ t k,Runs (code suffix dst) s t k ∧ k≤13*(L-1)+44 ∧
      regVal t dst=i.val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨e,he,hei⟩ := (vertexId_some d hvalid _ i).mp hID
  obtain ⟨u,ptr,j,hu,hj,hur,_,hut,hulo,huhi,hum,hub⟩ :=
    setup_runs s row root alloc readLo readHi p suffix hc hr hrow hl ha hf (by omega) hw
  let xs := readWord (endpoint suffix p.1)
  have hlen : xs.length=L-1 := readWord_len _
  have hready : CleanRAMTrieLookup.Ready u root ptr xs.length :=
    ⟨hur.ptr,hur.text,by rw [hlen]; exact hur.count,hur.one⟩
  obtain ⟨v,k,hv,hve,hvm,hvb,hk⟩ :=
    lookup_runs u root ptr d.root xs hready (by rw [hum]; exact hd.tree)
      hut (by rw [hlen]; omega)
  have hv6 : regVal v 6=e.id+1 := (CleanRAMGraphCells.result_fields v e (hve.trans he)).1
  -- A fresh immediate is cheap and avoids relying on terminal register contents.
  let z := (Instr.imm 4 1).exec v
  let t := (Instr.bin .sub dst 6 4).exec z
  have hz6 : regVal z 6=e.id+1 := hv6
  have hz4 : regVal z 4=1 := encode_exact _ _ (by omega)
  have htval : regVal t dst=i.val := by
    change regVal (z.put dst (CleanRAMArithmetic.sub (z.get 6) (z.get 4))) dst=_
    rw [at_put_same]
    rw [sub_exact]
    change regVal z 6-regVal z 4=_
    rw [hz6,hz4,hei]
    omega
  exact ⟨t,1+j+(1+k+(1+1+1)),Runs.seq hu (Runs.seq hv (Runs.seq (Runs.prim _ _) (Runs.prim _ _))),
    by rw [hlen] at hk; omega,htval,hvm.trans hum,hvb.trans hub⟩

#print axioms lookup_id_runs
end AssemblyP1.CleanRAMArcEndpoint
