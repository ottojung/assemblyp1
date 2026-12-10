import AssemblyP1.CleanSuffixRAMAllocate

/-! Read the exact quantities used by finishA's clone decision. Only
the current state, the target state, and its suffix link are inspected.
The statically chosen field offsets are zero (length) and one (link). -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMFinishRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk
open CleanSuffixRAMWalk CleanSuffixRAMRedirect
variable {N : ℕ} {w : ℕ}

def fieldSetup (idx : Reg) (off : ℕ) : List Arith :=
  [.imm 5 8,.bin .mul 5 idx 5,.bin .add 5 5 13,.imm 6 off,.bin .add 5 5 6]
def fieldCode (idx dst : Reg) (off : ℕ) : Code :=
  .seq (block ((fieldSetup idx off).map Arith.instr)) (.prim (.load dst 5))

theorem field_preserves (idx dst r : Reg) (off : ℕ)
    (h5 : r≠5) (h6 : r≠6) (hd : r≠dst) : preserves r (fieldCode idx dst off) := by
  simp [fieldCode,fieldSetup,block,preserves,preservesInstr,Arith.instr,h5,h6,hd]

theorem field_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (v : Fin N) (idx dst : Reg) (off : ℕ)
    (hoff : off<8) (hidx : idx≠5) (hfit : base+8*N<2^w)
    (hv : regVal s idx=v.val) (h13 : regVal s 13=base)
    (hm : MemFrame base a s.mem) (hval : fieldOf (a.get v) off<2^w) :
    ∃ t,Runs (fieldCode idx dst off) s t 13 ∧
      regVal t dst=fieldOf (a.get v) off ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r : Reg,r≠5 → r≠6 → r≠dst → regVal t r=regVal s r) := by
  have hvlt := v.isLt
  have h8 : 8<2^w := by omega
  have hmul : v.val*8<2^w := by omega
  have hrow : v.val*8+base<2^w := by omega
  have hOff : off<2^w := by omega
  have haddr : v.val*8+base+off<2^w := by omega
  have hs : Safe w (fieldSetup idx off) (regVal s) := by
    simp [fieldSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hidx,hv,h13,h8,hmul,hrow,hOff,haddr]
  obtain ⟨u,hu,hvu,hum,hub⟩ := block_refines (fieldSetup idx off) s hs
  have hu5 : regVal u 5=base+8*v.val+off := by
    rw [hvu]
    simp [fieldSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hidx,hv,h13]
    omega
  let t := (Instr.load dst 5).exec u
  have ht : Runs (fieldCode idx dst off) s t 13 := Runs.seq hu (Runs.prim _ _)
  have hread : regVal t dst=fieldOf (a.get v) off := by
    change regVal (u.put dst (u.mem (u.get 5))) dst=_
    rw [at_put_same]
    rw [get_of_regVal u 5 _ hu5 (by omega),hum]
    change (s.mem (encode w (base+rowStride*v.val+off))).val=_
    rw [hm v off hoff,encode_exact _ _ hval]
  exact ⟨t,ht,hread,hum,hub,
    fun r h5 h6 hd=>congrArg Fin.val (run_frame ht (field_preserves idx dst r off h5 h6 hd))⟩

def decode : List Arith := [.imm 9 1,.bin .sub 16 6 9]
def inc : List Arith := [.bin .add 17 17 9]
def someCode : Code :=
  .seq (block (decode.map Arith.instr))
    (.seq (fieldCode 0 17 0)
      (.seq (block (inc.map Arith.instr))
        (.seq (fieldCode 16 8 0)
          (.seq (fieldCode 16 7 1) (fieldCode 7 11 0)))))

structure SomeData (s : CleanRAMMachine.State w) (a : Arr N) (p q : Fin N) : Prop where
  target : regVal s 16=q.val
  newLen : regVal s 17=(a.get p).len+1
  qLen : regVal s 8=(a.get q).len
  linkLen : regVal s 11=(a.get (a.get q).link).len

theorem some_preserves (r : Reg) (hr : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠9 ∧ r≠11 ∧ r≠16 ∧ r≠17) :
    preserves r someCode := by
  simp [someCode,decode,inc,fieldCode,fieldSetup,block,preserves,preservesInstr,Arith.instr,
    hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2]

theorem some_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N) (p q : Fin N)
    (hfit : base+8*N<2^w) (hm : MemFrame base a s.mem)
    (hpLen : (a.get p).len+1<2^w) (hqLen : (a.get q).len<2^w)
    (hlLen : (a.get (a.get q).link).len<2^w)
    (h0 : regVal s 0=p.val) (h6 : regVal s 6=q.val+1) (h13 : regVal s 13=base) :
    ∃ t,Runs someCode s t 65 ∧ SomeData t a p q ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hp := p.isLt
  have hq := q.isLt
  have hl := (a.get q).link.isLt
  have h1 : 1<2^w := by omega
  have hqW : q.val<2^w := by omega
  have hs : Safe w decode (regVal s) := by
    simp [decode,Safe,Arith.result,Arith.update,Arith.dst,natEval,h6,h1,hqW]
  obtain ⟨u,hu,hv,hum,hub⟩ := block_refines decode s hs
  have hu0 : regVal u 0=p.val := by rw [hv]; simp [decode,calculate,Arith.update,Arith.dst,h0]
  have hu9 : regVal u 9=1 := by rw [hv]; simp [decode,calculate,Arith.result,Arith.update,Arith.dst]
  have hu13 : regVal u 13=base := by rw [hv]; simp [decode,calculate,Arith.update,Arith.dst,h13]
  have hu16 : regVal u 16=q.val := by
    rw [hv]; simp [decode,calculate,Arith.result,Arith.update,Arith.dst,natEval,h6]
  have hum' : MemFrame base a u.mem := hum.symm ▸ hm
  obtain ⟨v,hvRun,hv17,hvm,hvb,hvf⟩ :=
    field_runs u base a p 0 17 0 (by decide) (by decide) hfit hu0 hu13 hum'
      (by change (a.get p).len<2^w; omega)
  have hv17' : regVal v 17=(a.get p).len := hv17
  have hv9 := (hvf 9 (by decide) (by decide) (by decide)).trans hu9
  have hInc : Safe w inc (regVal v) := by
    simp [inc,Safe,Arith.result,natEval,hv17',hv9,hpLen]
  obtain ⟨z,hz,hzv,hzm,hzb⟩ := block_refines inc v hInc
  have hz17 : regVal z 17=(a.get p).len+1 := by
    rw [hzv]; simp [inc,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv17',hv9]
  have hz16 : regVal z 16=q.val := by
    rw [hzv]; simp [inc,calculate,Arith.update,Arith.dst]
    exact (hvf 16 (by decide) (by decide) (by decide)).trans hu16
  have hz13 : regVal z 13=base := by
    rw [hzv]; simp [inc,calculate,Arith.update,Arith.dst]
    exact (hvf 13 (by decide) (by decide) (by decide)).trans hu13
  have hzm' : MemFrame base a z.mem := (hzm.trans (hvm.trans hum)).symm ▸ hm
  obtain ⟨b,hb,hb8,hbm,hbb,hbf⟩ :=
    field_runs z base a q 16 8 0 (by decide) (by decide) hfit hz16 hz13 hzm' hqLen
  have hbm' : MemFrame base a b.mem := hbm.symm ▸ hzm'
  obtain ⟨j,hj,hj7,hjm,hjb,hjf⟩ :=
    field_runs b base a q 16 7 1 (by decide) (by decide) hfit
      ((hbf 16 (by decide) (by decide) (by decide)).trans hz16)
      ((hbf 13 (by decide) (by decide) (by decide)).trans hz13) hbm'
      (by change (a.get q).link.val<2^w; omega)
  have hjm' : MemFrame base a j.mem := hjm.symm ▸ hbm'
  obtain ⟨t,ht,ht11,htm,htb,htf⟩ :=
    field_runs j base a (a.get q).link 7 11 0 (by decide) (by decide) hfit hj7
      ((hjf 13 (by decide) (by decide) (by decide)).trans
        ((hbf 13 (by decide) (by decide) (by decide)).trans hz13)) hjm' hlLen
  have h16 : regVal t 16=q.val :=
    (htf 16 (by decide) (by decide) (by decide)).trans
      ((hjf 16 (by decide) (by decide) (by decide)).trans
        ((hbf 16 (by decide) (by decide) (by decide)).trans hz16))
  have h17 : regVal t 17=(a.get p).len+1 :=
    (htf 17 (by decide) (by decide) (by decide)).trans
      ((hjf 17 (by decide) (by decide) (by decide)).trans
        ((hbf 17 (by decide) (by decide) (by decide)).trans hz17))
  have h8 : regVal t 8=(a.get q).len :=
    (htf 8 (by decide) (by decide) (by decide)).trans
      ((hjf 8 (by decide) (by decide) (by decide)).trans hb8)
  exact ⟨t,Runs.seq hu (Runs.seq hvRun (Runs.seq hz (Runs.seq hb (Runs.seq hj ht)))),
    ⟨h16,h17,h8,ht11⟩,htm.trans (hjm.trans (hbm.trans (hzm.trans (hvm.trans hum)))),
    htb.trans (hjb.trans (hbb.trans (hzb.trans (hvb.trans hub))))⟩

#print axioms field_runs
#print axioms some_runs
end AssemblyP1.CleanSuffixRAMFinishRead

