import AssemblyP1.CleanRAMTrieWholeInsert
import AssemblyP1.CleanReadDictionary
import AssemblyP1.CleanRAMInput

/-! Repeated insertion into one shared dictionary. The source read
words are explicit row-major memory, not a primitive read operation.
The block selector stays constant throughout a fixed count loop. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDictionaryBlock
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanFixedTrie CleanTrieHistogram
open CleanRAMTrieLookup CleanRAMTrieLink CleanRAMTrieSeparation
open CleanRAMTrieStepOwnership CleanRAMTrieRebuild
open CleanRAMTrieBump (blockNo selected)
open CleanRAMCopy (Outside)

-- Persistent: 23 root, 24 input pointer, 25 remaining reads, 26 L,
-- 27 one, 10 block selector, 16 free pointer, 18 next ID.
def readSetup : List Instr := [.mov 0 23,.mov 1 24,.mov 2 26,.imm 4 1]
def advance : List Arith := [.bin .add 24 24 26,.bin .sub 25 25 27]
def body : Code := .seq (block readSetup)
  (.seq CleanRAMTrieWholeInsert.code (block (advance.map Arith.instr)))
def code : Code := .loop 25 body

structure Ready {w : ℕ} (s : State w) (root ptr L left alloc next : ℕ) (b : Block) : Prop where
  root : regVal s 23=root
  ptr : regVal s 24=ptr
  len : regVal s 26=L
  count : regVal s 25=left
  one : regVal s 27=1
  block : regVal s 10=blockNo b
  free : regVal s 16=alloc
  nextReg : regVal s 18=next

structure DictAt {w : ℕ} (s : State w) (root lo alloc : ℕ)
    (d : Dictionary) (S : Finset ℕ) : Prop where
  tree : TreeAt s.mem root d.root
  nonnull : root≠0
  sep : Separated s.mem root d.root
  nodes : Nodes s.mem root d.root⊆S
  packed : Packed (w:=w) S
  below : ∀ q∈S,q+8≤alloc
  above : ∀ q∈S,lo≤q

def CountsBound (d : Dictionary) (m : ℕ) : Prop :=
  d.next ≤ m ∧ ∀ (b : Block) (v : List (Fin 4)),count d b v ≤ m

theorem selected_eq_count (e : Entry) (b : Block) :
    selected e b=CleanTrieHistogram.Entry.count e b := by cases b <;> rfl

theorem add_counts (d : Dictionary) (m : ℕ) (b : Block) (v : List (Fin 4))
    (h : CountsBound d m) : CountsBound (d.add b v).1 (m+1) := by
  refine ⟨(add_next_le d b v).trans (by have := h.1; omega),?_⟩
  intro c z
  rw [count_add]
  have h' := h.2 c z
  split <;> omega

theorem counts_fit {w : ℕ} (d : Dictionary) (m : ℕ) (b : Block) (v : List (Fin 4))
    (h : CountsBound d m) (hm : m+1<2^w) :
    d.next+1<2^w ∧ ∀ e,lookup d.root v=some e → selected e b+1<2^w := by
  refine ⟨by have := h.1; omega,?_⟩
  intro e he
  have hh := h.2 b v
  rw [count,he] at hh
  change CleanTrieHistogram.Entry.count e b ≤ m at hh
  rw [selected_eq_count]
  omega

def WordsAt {w : ℕ} (s : State w) (ptr L : ℕ) (xs : List (List (Fin 4))) : Prop :=
  ∀ i : Fin xs.length,TextAt s.mem (ptr+i.val*L) xs[i]

theorem words_head {w : ℕ} (s : State w) (ptr L : ℕ) (v : List (Fin 4)) (xs : List (List (Fin 4)))
    (h : WordsAt s ptr L (v::xs)) : TextAt s.mem ptr v := by
  simpa using h ⟨0,by simp⟩

theorem words_tail {w : ℕ} (s : State w) (ptr L : ℕ) (v : List (Fin 4)) (xs : List (List (Fin 4)))
    (h : WordsAt s ptr L (v::xs)) : WordsAt s (ptr+L) L xs := by
  intro i
  have hh := h ⟨i.val+1,by simp⟩
  change TextAt s.mem (ptr+(i.val+1)*L) xs[i] at hh
  simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem words_frame {w : ℕ} (s t : State w) (ptr L : ℕ) (xs : List (List (Fin 4)))
    (h : WordsAt s ptr L xs) (hL : ∀ v∈xs,v.length=L)
    (hf : ∀ j<xs.length*L,t.mem (encode w (ptr+j))=s.mem (encode w (ptr+j))) :
    WordsAt t ptr L xs := by
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  have hlen := hL xs[i] (List.getElem_mem i.isLt)
  have hmul := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hmul
  change (t.mem (encode w (ptr+i.val*L+j.val))).val=_
  rw [Nat.add_assoc,hf _ (by omega)]
  simpa [cell,Nat.add_assoc] using h i j

theorem setup_runs {w : ℕ} (s : State w) (root ptr L left alloc next : ℕ) (b : Block)
    (h : Ready s root ptr L left alloc next b) (hw : 1<2^w) :
    ∃ u,Runs (block readSetup) s u 9 ∧ CleanRAMTrieInsert.Ready u root ptr L alloc ∧
      Ready u root ptr L left alloc next b ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  let u := execBlock readSetup s
  have hu : Runs (block readSetup) s u 9 := block_runs readSetup s
  have hreg (r : Reg) (hp : preserves r (block readSetup)) :
      regVal u r=regVal s r := congrArg Fin.val (run_frame hu hp)
  refine ⟨u,hu,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · simpa [u,readSetup,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using h.root
  · simpa [u,readSetup,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using h.ptr
  · simpa [u,readSetup,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using h.len
  · simp [u,readSetup,execBlock,Instr.exec,encode_exact _ _ hw]
  · exact (hreg 16 (by simp [readSetup,block,preserves,preservesInstr])).trans h.free
  · exact (hreg 23 (by simp [readSetup,block,preserves,preservesInstr])).trans h.root
  · exact (hreg 24 (by simp [readSetup,block,preserves,preservesInstr])).trans h.ptr
  · exact (hreg 26 (by simp [readSetup,block,preserves,preservesInstr])).trans h.len
  · exact (hreg 25 (by simp [readSetup,block,preserves,preservesInstr])).trans h.count
  · exact (hreg 27 (by simp [readSetup,block,preserves,preservesInstr])).trans h.one
  · exact (hreg 10 (by simp [readSetup,block,preserves,preservesInstr])).trans h.block
  · exact (hreg 16 (by simp [readSetup,block,preserves,preservesInstr])).trans h.free
  · exact (hreg 18 (by simp [readSetup,block,preserves,preservesInstr])).trans h.nextReg

theorem insert_preserves (r : Reg) (hr : r∈[(10 : Reg),23,24,25,26,27,28,29,30,31]) :
    preserves r CleanRAMTrieWholeInsert.code := by
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [CleanRAMTrieWholeInsert.code,CleanRAMTrieInsert.ensureLoop,CleanRAMTrieInsert.descendBody,
      CleanRAMTrieInsert.stepRead,CleanRAMTrieInsert.stepExisting,CleanRAMTrieInsert.stepNext,
      CleanRAMTrieInsert.stepCreate,CleanRAMTrieInsert.saveText,CleanRAMTrieInsert.restoreText,
      CleanRAMTrieInsert.linkNode,CleanRAMTrieAllocate.code,CleanRAMTrieAllocate.prepare,
      CleanRAMTrieAllocate.advanceAlloc,CleanRAMTrieFinish.code,CleanRAMTrieFinish.readID,
      CleanRAMTrieFinish.oldCode,CleanRAMTrieFinish.returnID,CleanRAMTrieNewTerminal.code,
      CleanRAMTrieNewTerminal.initCode,CleanRAMTrieNewTerminal.setup,CleanRAMTrieNewTerminal.writeID,
      CleanRAMTrieBump.code,CleanRAMTrieBump.instructions,CleanRAMOutput.fillCode,
      CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,
      block,preserves,preservesInstr,Arith.instr]

theorem advance_runs {w : ℕ} (s : State w) (root ptr L left alloc next : ℕ) (b : Block)
    (hr : Ready s root ptr L (left+1) alloc next b) (hp : ptr+L<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 5 ∧
      Ready t root (ptr+L) L left alloc next b ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have hh : regVal s 25<2^w := (s.get 25).isLt
    rw [hr.count] at hh
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.ptr,hr.len,hr.count,hr.one,hp,hl]
  obtain ⟨t,ht,hr',hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hr'] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.root,hr.ptr,hr.len,
      hr.count,hr.one,hr.block,hr.free,hr.nextReg]

theorem body_runs {w : ℕ} (s : State w) (root lo ptr L left alloc m : ℕ)
    (d : Dictionary) (S : Finset ℕ) (b : Block) (v : List (Fin 4))
    (hr : Ready s root ptr L (left+1) alloc d.next b)
    (hd : DictAt s root lo alloc d S) (hcounts : CountsBound d m)
    (hL : v.length=L) (hv : TextAt s.mem ptr v)
    (hp : ptr+L<2^w) (hsep : ptr+L≤lo)
    (halloc : alloc+8*L<2^w) (hm : m+1<2^w) (hw : 1<2^w) :
    let d' := (d.add b v).1
    ∃ t S' alloc' k,Runs body s t k ∧ k≤121*L+96 ∧
      Ready t root (ptr+L) L left alloc' d'.next b ∧
      DictAt t root lo alloc' d' S' ∧ CountsBound d' (m+1) ∧
      alloc≤alloc' ∧ alloc'≤alloc+8*L ∧
      (∀ a : Word w,Outside a lo (alloc'-lo) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  dsimp only
  obtain ⟨u,hu,hur,huReady,hum,hub⟩ := setup_runs s root ptr L (left+1) alloc d.next b hr hw
  obtain ⟨hnext,hfit⟩ := counts_fit d m b v hcounts hm
  have hrA : root∈S := mem_p_of_subset hd.nonnull hd.tree hd.nodes
  have hlo : lo≤alloc := by have := hd.above root hrA; have := hd.below root hrA; omega
  obtain ⟨a,q,S1,alloc1,k1,k2,ha,hq,hk1,hk2,hqt,hqs,hqn,hqp,hqb,hqold,hal,ha8,
    hq16,hq18,hq20,hqGrowth,hqFrame,hqBits⟩ :=
    CleanRAMTrieWholeInsert.insert_runs u ptr v d.root root S alloc d.next b
      (by rw [hL]; exact hur) (by rw [hum]; exact hd.tree) hd.nonnull
      (by rw [hum]; exact hd.sep) (by rw [hum]; exact hd.nodes) hd.packed hd.below
      (by rw [hum]; exact hv) (by have := hd.nonnull; have := hd.below root hrA; omega)
      (by rwa [hL]) (by rwa [hL])
      (by intro x hx; rw [hL]; exact hsep.trans (hd.above x hx))
      huReady.block huReady.nextReg hnext hfit
  have hsrc := CleanRAMTrieFinish.source_result d b v
  have hrun : Runs CleanRAMTrieWholeInsert.code u q (1+k1+k2) := Runs.seq ha hq
  let d' := (d.add b v).1
  have hqTree : TreeAt q.mem root d'.root := by rw [hsrc.1]; exact hqt
  have hqSep : Separated q.mem root d'.root := by rw [hsrc.1]; exact hqs
  have hqNodes : Nodes q.mem root d'.root⊆S1 := by rw [hsrc.1]; exact hqn
  have hqGrowth' : Growth (Nodes u.mem root d.root) (Nodes q.mem root d'.root) alloc alloc1 := by
    rw [hsrc.1]
    exact hqGrowth
  let S2 := S ∪ Nodes q.mem root d'.root
  have hsub : S2⊆S1 := Finset.union_subset hqold hqNodes
  have hAbove : ∀ x∈S2,lo≤x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hd.above x h
    · rcases hqGrowth' x h with hh|⟨hh,_⟩
      · rw [hum] at hh
        exact hd.above x (hd.nodes hh)
      · omega
  have hPack : Packed (w:=w) S2 :=
    ⟨fun x hx=>hqp.1 x (hsub hx),fun x hx y hy hxy=>hqp.2 x (hsub hx) y (hsub hy) hxy⟩
  have hqDict : DictAt q root lo alloc1 d' S2 :=
    ⟨hqTree,hd.nonnull,hqSep,fun _ hx=>Finset.mem_union_right _ hx,hPack,
      fun x hx=>hqb x (hsub hx),hAbove⟩
  have hreg (r : Reg) (hr : r∈[(10 : Reg),23,24,25,26,27,28,29,30,31]) :
      regVal q r=regVal u r := congrArg Fin.val (run_frame hrun (insert_preserves r hr))
  have hqReady : Ready q root ptr L (left+1) alloc1 d'.next b :=
    ⟨(hreg 23 (by decide)).trans huReady.root,(hreg 24 (by decide)).trans huReady.ptr,
      (hreg 26 (by decide)).trans huReady.len,(hreg 25 (by decide)).trans huReady.count,
      (hreg 27 (by decide)).trans huReady.one,(hreg 10 (by decide)).trans huReady.block,
      hq16, hq18.trans hsrc.2.1.symm⟩
  obtain ⟨t,ht,htReady,htm,htb⟩ := advance_runs q root ptr L left alloc1 d'.next b hqReady hp
  have htDict : DictAt t root lo alloc1 d' S2 := by
    exact ⟨htm.symm ▸ hqDict.tree,hqDict.nonnull,htm.symm ▸ hqDict.sep,htm.symm ▸ hqDict.nodes,hqDict.packed,hqDict.below,hqDict.above⟩
  have hqf (x : Word w) (hx : Outside x lo (alloc1-lo)) : q.mem x=s.mem x := by
    have hRange : x.val<lo ∨ alloc1≤x.val := by unfold Outside at hx; omega
    have hAvoid : Avoid x.val (Nodes u.mem root d.root) := by
      intro a ha'
      rw [hum] at ha'
      have haS := hd.nodes ha'
      have := hd.above a haS
      have := hd.below a haS
      omega
    exact (hqFrame x hAvoid (by unfold Outside; omega)).trans (congrFun hum x)
  refine ⟨t,S2,alloc1,1+9+(1+(1+k1+k2)+5),Runs.seq hu (Runs.seq hrun ht),?_,
    htReady,htDict,add_counts d m b v hcounts,hal,?_,?_,htb.trans (hqBits.trans hub)⟩
  · rw [hL] at hk1
    omega
  · rwa [hL] at ha8
  · intro x hx
    exact (congrFun htm x).trans (hqf x hx)

def records (b : Block) (xs : List (List (Fin 4))) : List (Block × List (Fin 4)) :=
  xs.map (fun v => (b,v))

theorem fold_runs {w : ℕ} (s : State w) (root lo ptr L alloc m : ℕ)
    (d : Dictionary) (S : Finset ℕ) (b : Block) (xs : List (List (Fin 4)))
    (hr : Ready s root ptr L xs.length alloc d.next b)
    (hd : DictAt s root lo alloc d S) (hc : CountsBound d m)
    (hwords : WordsAt s ptr L xs) (hL : ∀ v∈xs,v.length=L)
    (hp : ptr+xs.length*L<2^w) (hsep : ptr+xs.length*L≤lo)
    (ha : alloc+8*(xs.length*L)<2^w) (hm : m+xs.length<2^w)
    (hw : 1<2^w) :
    let d' := foldBuild (records b xs) d
    ∃ t S' alloc' k,Runs code s t k ∧ k≤(121*L+97)*xs.length+1 ∧
      Ready t root (ptr+xs.length*L) L 0 alloc' d'.next b ∧
      DictAt t root lo alloc' d' S' ∧ CountsBound d' (m+xs.length) ∧
      alloc≤alloc' ∧ alloc'≤alloc+8*(xs.length*L) ∧
      (∀ a : Word w,Outside a lo (alloc'-lo) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  dsimp only
  induction xs generalizing s ptr d S alloc m with
  | nil =>
    exact ⟨s,S,alloc,1,Runs.done hr.count,by simp,by simpa [records,foldBuild] using hr,
      by simpa [records,foldBuild] using hd,by simpa [records,foldBuild] using hc,
      le_rfl,by simp,fun _ _=>rfl,rfl⟩
  | cons v xs ih =>
    have hv := hL v (by simp)
    have hlen : ∀ v∈xs,v.length=L := fun v h=>hL v (by simp [h])
    have hmul : (v::xs).length*L=xs.length*L+L := by simp [Nat.succ_mul]
    rw [hmul] at hp hsep ha
    obtain ⟨u,S1,alloc1,ku,hu,hku,hur,hud,huc,hal,ha1,huf,hub⟩ :=
      body_runs s root lo ptr L xs.length alloc m d S b v hr hd hc hv
        (words_head s ptr L v xs hwords) (by omega) (by omega) (by omega)
        (by simp at hm; omega) hw
    have hwords1 : WordsAt u (ptr+L) L xs := by
      apply words_frame s u _ _ _ (words_tail s ptr L v xs hwords) hlen
      intro j hj
      apply huf
      unfold Outside
      rw [encode_exact _ _ (by omega)]
      left
      omega
    have hmul8 : 8*(xs.length*L+L)=8*(xs.length*L)+8*L := by omega
    rw [hmul8] at ha
    obtain ⟨t,S2,alloc2,kt,ht,hkt,htr,htd,htc,hal2,ha2,htf,htb⟩ :=
      ih (s:=u) (ptr:=ptr+L) (alloc:=alloc1) (m:=m+1) (d:=(d.add b v).1) (S:=S1) hur hud huc hwords1 hlen
        (by omega) (by omega) (by omega) (by simp at hm; omega)
    have hgo : (s.get 25).val≠0 := by change regVal s 25≠0; rw [hr.count]; simp
    have hrun : Runs code s t (1+ku+kt) := Runs.more hgo hu ht
    have hbudget : (121*L+97)*(v::xs).length=(121*L+97)*xs.length+(121*L+97) := by
      simp [Nat.mul_succ]
    have htr' : Ready t root (ptr+(v::xs).length*L) L 0 alloc2
        (foldBuild (records b (v::xs)) d).next b := by
      rw [hmul]
      simpa [records,foldBuild,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr
    refine ⟨t,S2,alloc2,1+ku+kt,hrun,by rw [hbudget]; omega,htr',?_,?_,by omega,?_,?_,
      htb.trans hub⟩
    · exact htd
    · simpa [records,foldBuild,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htc
    · rw [hmul,hmul8]
      omega
    · intro a ha'
      exact (htf a ha').trans (huf a (by unfold Outside at *; omega))

#print axioms fold_runs
#print axioms body_runs
end AssemblyP1.CleanRAMDictionaryBlock

