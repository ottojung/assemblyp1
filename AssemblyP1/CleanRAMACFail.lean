import AssemblyP1.CleanRAMACRowRead

/-! Actual failure-link calculation from a flattened trie node and
the already-built AC rows. A root or a child of the root has failure
zero. Other nodes read their parent's failure and follow its last
letter transition. All addresses are calculated in fixed RAM code. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMACFail
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement CleanACBuild CleanRAMACRowRead

-- 0 = raw node pointer, 1 = output table base, 2 = node ID,
-- 4 = computed failure, 5 = lookup row, 7 = field, 8 = stride.
def offsetZero : Code := .prim (.imm 7 0)
def lastAddress : List Instr :=
  [.mov 5 4,.imm 6 1,.bin .add 6 0 6,.load 7 6,.imm 6 1,.bin .add 7 7 6]
def deepCode : Code := .seq offsetZero
  (.seq CleanRAMACRowRead.code (.seq (block lastAddress) CleanRAMACRowRead.code))
def nonrootCode : Code := .seq (.prim (.load 5 0)) (.branch 5 deepCode .skip)
def code : Code := .seq (.prim (.imm 4 0)) (.branch 2 nonrootCode .skip)

def HeaderAt {w : ℕ} (s : State w) (raw : ℕ) (node : Node) : Prop :=
  s.mem (encode w raw)=encode w node.parent ∧
  s.mem (encode w (raw+1))=encode w node.last.val

theorem deep_runs {w : ℕ} (s : State w) (raw base : ℕ)
    (rows : Array Row) (p f : Fin rows.size) (a : Letter)
    (hf : rows[p].fail=f.val)
    (hm : PrefixAt s base rows) (hspace : base+5*rows.size≤2^w)
    (hraw : raw+1<2^w) (hw : 5<2^w)
    (hletter : s.mem (encode w (raw+1))=encode w a.val)
    (h0 : regVal s 0=raw) (h1 : regVal s 1=base)
    (h5 : regVal s 5=p.val) (h8 : regVal s 8=5) :
    ∃ t, Runs deepCode s t 35 ∧
      t.get 4=encode w (rows[f].go.get a) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.imm 7 0).exec s
  have hu : Runs offsetZero s u 1 := Runs.prim _ _
  have hu7 : regVal u 7=0 := by simp [u,Instr.exec,encode_exact _ _ (by omega : 0<2^w)]
  obtain ⟨v,hv,hv4,hvp,hvm,hvb,hvr⟩ :=
    prefix_read_runs u base rows p 0 hm hspace
      (by simpa [u,Instr.exec,at_put_other] using h1)
      (by simpa [u,Instr.exec,at_put_other] using h5) hu7
      (by simpa [u,Instr.exec,at_put_other] using h8)
  rw [field_zero,hf] at hv4
  have hv0 : regVal v 0=raw := by
    rw [regVal,hvr 0 (by decide) (by decide)]
    simpa [u,Instr.exec,regVal,get_put_other] using h0
  have hv1 : regVal v 1=base := by
    rw [regVal,hvr 1 (by decide) (by decide)]
    simpa [u,Instr.exec,regVal,get_put_other] using h1
  have hv8 : regVal v 8=5 := by
    rw [regVal,hvr 8 (by decide) (by decide)]
    simpa [u,Instr.exec,regVal,get_put_other] using h8
  have hfv : f.val<2^w := by have := f.isLt; omega
  let x := (Instr.mov 5 4).exec v
  let y := (Instr.imm 6 1).exec x
  let z := (Instr.bin .add 6 0 6).exec y
  have hy0 : regVal y 0=raw := by simpa [y,x,Instr.exec,at_put_other] using hv0
  have hy6 : regVal y 6=1 := by simp [y,Instr.exec,encode_exact _ _ (by omega : 1<2^w)]
  have hz6 : regVal z 6=raw+1 := by
    change (Bin.eval .add (y.get 0) (y.get 6)).val=_
    rw [natEval_exact _ _ _ (by change regVal y 0+regVal y 6<2^w; rw [hy0,hy6]; omega)]
    change regVal y 0+regVal y 6=_
    rw [hy0,hy6]
  let j := (Instr.load 7 6).exec z
  have hj7 : regVal j 7=a.val := by
    change (z.mem (z.get 6)).val=a.val
    rw [get_of_regVal z 6 _ hz6 hraw]
    change (v.mem (encode w (raw+1))).val=a.val
    rw [hvm]
    change (s.mem (encode w (raw+1))).val=a.val
    rw [hletter,encode_exact _ _ (by have := a.isLt; omega)]
  let k := (Instr.imm 6 1).exec j
  let l := (Instr.bin .add 7 7 6).exec k
  have hk7 : regVal k 7=a.val := by simpa [k,Instr.exec,at_put_other] using hj7
  have hk6 : regVal k 6=1 := by simp [k,Instr.exec,encode_exact _ _ (by omega : 1<2^w)]
  have hl7 : regVal l 7=1+a.val := by
    change (Bin.eval .add (k.get 7) (k.get 6)).val=_
    rw [natEval_exact _ _ _ (by change regVal k 7+regVal k 6<2^w; rw [hk7,hk6]; have := a.isLt; omega)]
    change regVal k 7+regVal k 6=_
    rw [hk7,hk6,Nat.add_comm]
  have hx5 : regVal x 5=f.val := by
    change (v.get 4).val=f.val
    rw [hv4,encode_exact _ _ hfv]
  have hl5 : regVal l 5=f.val := by
    have hrun : Runs (block (lastAddress.drop 1)) x l 11 := block_runs _ _
    have he := run_frame (r:=5) hrun (by simp [lastAddress,block,preserves,preservesInstr] : preserves 5 (block (lastAddress.drop 1)))
    exact (congrArg Fin.val he).trans hx5
  have hl1 : regVal l 1=base := by
    simpa [l,k,j,z,y,x,Instr.exec,at_put_other] using hv1
  have hl8 : regVal l 8=5 := by
    simpa [l,k,j,z,y,x,Instr.exec,at_put_other] using hv8
  have hlast : Runs (block lastAddress) v l 13 := block_runs _ _
  have hlm : l.mem=v.mem := rfl
  have hlb : l.bits=v.bits := rfl
  have hlp : PrefixAt l base rows := by
    intro i off
    rw [hlm]
    exact hvp i off
  obtain ⟨t,ht,ht4,_,htm,htb,_⟩ :=
    prefix_read_runs l base rows f ⟨1+a.val,by have := a.isLt; omega⟩ hlp hspace hl1 hl5 hl7 hl8
  rw [field_go] at ht4
  refine ⟨t,?_,ht4,htm.trans (hlm.trans hvm),htb.trans (hlb.trans hvb)⟩
  exact Runs.seq hu (Runs.seq hv (Runs.seq hlast ht))

#print axioms deep_runs

/-- Complete branching calculation for the actual next source row.
The only table premise concerns the prefix already computed. -/
theorem fail_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i : ℕ) (hi : i < N)
    (hm : PrefixAt s base (buildRows nodes i))
    (hspace : base+5*N<2^w) (hraw : raw+1<2^w) (hw : 5<2^w)
    (hh : HeaderAt s raw (nodes i))
    (h0 : regVal s 0=raw) (h1 : regVal s 1=base)
    (h2 : regVal s 2=i) (h8 : regVal s 8=5) :
    ∃ t k, Runs code s t k ∧ k≤41 ∧
      t.get 4=encode w (failFor nodes (buildRows nodes i) i) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.imm 4 0).exec s
  have hu : Runs (.prim (.imm 4 0)) s u 1 := Runs.prim _ _
  have hu4 : u.get 4=encode w 0 := by simp [u,Instr.exec]
  have hu2 : regVal u 2=i := by simpa [u,Instr.exec,at_put_other] using h2
  by_cases hz : i=0
  · have hrun : Runs code s u 4 := Runs.seq hu (Runs.no (by simpa [regVal,hz] using hu2) (Runs.skip u))
    refine ⟨u,4,hrun,by decide,?_,rfl,rfl⟩
    simpa [failFor,hz] using hu4
  · have hip : 0 < i := by omega
    have hp := hT.parent_lt i hip hi
    let p := (nodes i).parent
    have hp' : p < i := hp
    let v := (Instr.load 5 0).exec u
    have huv : Runs (.prim (.load 5 0)) u v 1 := Runs.prim _ _
    have hu0 : regVal u 0=raw := by simpa [u,Instr.exec,at_put_other] using h0
    have hv5 : v.get 5=encode w p := by
      change u.mem (u.get 0)=encode w p
      rw [get_of_regVal u 0 _ hu0 (by omega : raw<2^w)]
      exact hh.1
    have hv5' : regVal v 5=p := by rw [regVal,hv5,encode_exact _ _ (by omega)]
    have hv4 : v.get 4=encode w 0 := by
      rw [show v.get 4=u.get 4 by simp [v,Instr.exec,get_put_other]]
      exact hu4
    have hbranch (t : State w) (k : ℕ) (h : Runs (.branch 5 deepCode .skip) v t k) :
        Runs code s t (5+k) := by
      have hne : (u.get 2).val≠0 := by change regVal u 2≠0; rw [hu2]; exact hz
      have hrun := Runs.seq hu (Runs.yes (b:=.skip) hne (Runs.seq huv h))
      simpa only [code,nonrootCode,show 1+1+(1+(1+1+k))=5+k by omega] using hrun
    by_cases hpz : p=0
    · refine ⟨v,7,hbranch v 2 (Runs.no (by simpa [regVal,hpz] using hv5') (Runs.skip v)),by decide,?_,rfl,rfl⟩
      simpa [failFor,hz,show (nodes i).parent=0 from hpz] using hv4
    · let rows := buildRows nodes i
      have hsize : rows.size=i := buildRows_size _ _
      let pi : Fin rows.size := ⟨p,by rw [hsize]; exact hp'⟩
      have hprev := buildRows_correct hT i (by omega) p hp'
      have hfail := hprev.2.2.1 (by omega)
      have hfl : rows[p]!.fail < p := hT.depth_order _ _ hprev.1 (by omega) hfail.2.2.1
      let f : Fin rows.size := ⟨rows[p]!.fail,by rw [hsize]; omega⟩
      have hfe : rows[pi].fail=f.val := by
        change rows[p].fail=rows[p]!.fail
        rw [getElem!_pos rows p pi.isLt]
      have hspace' : base+5*rows.size≤2^w := by rw [hsize]; omega
      have hv0 : regVal v 0=raw := by simpa [v,u,Instr.exec,at_put_other] using h0
      have hv1 : regVal v 1=base := by simpa [v,u,Instr.exec,at_put_other] using h1
      have hv8 : regVal v 8=5 := by simpa [v,u,Instr.exec,at_put_other] using h8
      obtain ⟨t,ht,hv,htm,htb⟩ := deep_runs v raw base rows pi f (nodes i).last
        hfe hm hspace' hraw hw hh.2 hv0 hv1 hv5' hv8
      have hne : (v.get 5).val≠0 := by change regVal v 5≠0; rw [hv5']; exact hpz
      refine ⟨t,41,hbranch t 36 (Runs.yes hne ht),by decide,?_,htm,htb⟩
      have he : failFor nodes rows i=rows[f].go.get (nodes i).last := by
        unfold failFor
        rw [ite_eq_right hz,ite_eq_right (show (nodes i).parent≠0 from hpz)]
        change rows[rows[p]!.fail]!.go.get (nodes i).last=_
        rw [getElem!_pos rows (rows[p]!.fail) f.isLt]
        rfl
      rw [he]
      exact hv

#print axioms fail_runs

end AssemblyP1.CleanRAMACFail
