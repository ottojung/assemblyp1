import AssemblyP1.CleanRAMNearItemSetup

/-! Restore the saved winner words and load the shared terminal/log
addresses, sample count and anchor ID before evaluating the candidate. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearItemHeader
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMNearItemSetup CleanRAMNearPrepareSetup CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMNearHeaderRead CleanRAMRegisterFrame
variable {w : ℕ}

-- 32-word header: 10..23 controller at offsets 0..13;
-- 24..27 winner at offsets 14..17; shared row/terminal/log/anchor at 20..23.
def fields : List (ℕ×Reg) := [(11,16),(10,29),(9,17),(22,30),
  (18,24),(17,25),(16,26),(15,27)]
def code : Code := CleanRAMNearHeaderRead.code fields

structure Header (s : State w) (base term logs aid n : ℕ) (saved : State w) : Prop where
  terminal : s.mem (encode w (base-11))=encode w term
  logTable : s.mem (encode w (base-10))=encode w logs
  anchor : s.mem (encode w (base-9))=encode w (aid+1)
  count : s.mem (encode w (base-22))=encode w n
  winner24 : s.mem (encode w (base-18))=saved.get 24
  winner25 : s.mem (encode w (base-17))=saved.get 25
  winner26 : s.mem (encode w (base-16))=saved.get 26
  winner27 : s.mem (encode w (base-15))=saved.get 27

structure Loaded (s : State w) (base L G ep K R term logs aid n : ℕ) (saved : State w) : Prop where
  arranged : Arranged s base L G ep K R
  termReg : regVal s 16=term
  logReg : regVal s 29=logs
  aidReg : regVal s 17=aid+1
  nReg : regVal s 30=n
  winnerRegs : ∀ r : Reg,r=24 ∨ r=25 ∨ r=26 ∨ r=27 → s.get r=saved.get r

theorem header_runs (s : State w) (base L G ep K R term logs aid n : ℕ)
    (saved : State w) (hr : Arranged s base L G ep K R)
    (hm : Header s base term logs aid n saved) (hb : 32≤base) (hf : base<2^w)
    (ht : term<2^w) (hl : logs<2^w) (ha : aid+1<2^w) (hn : n<2^w) :
    ∃ t,Runs code s t 65 ∧ Loaded t base L G ep K R term logs aid n saved ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨t,htr,hval,htm,htb,hreg⟩ := reads_runs s base fields hr.base31 hf
    (by intro p hp; simp [fields] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
    (by decide) (by decide)
  have hp (r : Reg) (h5 : r≠5) (h6 : r≠6) (hh : r∉fields.map Prod.snd) :
      regVal t r=regVal s r := congrArg Fin.val (hreg r h5 h6 hh)
  have h16 : regVal t 16=term := by
    have h := hval (11,16) (by decide)
    rw [hm.terminal] at h
    exact (congrArg Fin.val h).trans (encode_exact _ _ ht)
  have h29 : regVal t 29=logs := by
    have h := hval (10,29) (by decide)
    rw [hm.logTable] at h
    exact (congrArg Fin.val h).trans (encode_exact _ _ hl)
  have h17 : regVal t 17=aid+1 := by
    have h := hval (9,17) (by decide)
    rw [hm.anchor] at h
    exact (congrArg Fin.val h).trans (encode_exact _ _ ha)
  have h30 : regVal t 30=n := by
    have h := hval (22,30) (by decide)
    rw [hm.count] at h
    exact (congrArg Fin.val h).trans (encode_exact _ _ hn)
  refine ⟨t,htr,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,h16,h29,h17,h30,?_⟩,htm,htb⟩
  · exact (hp 7 (by decide) (by decide) (by decide)).trans hr.readLen
  · exact (hp 8 (by decide) (by decide) (by decide)).trans hr.height
  · exact (hp 9 (by decide) (by decide) (by decide)).trans hr.items
  · exact (hp 19 (by decide) (by decide) (by decide)).trans hr.live
  · exact (hp 20 (by decide) (by decide) (by decide)).trans hr.reps
  · exact (hp 21 (by decide) (by decide) (by decide)).trans hr.repIDs
  · exact (hp 22 (by decide) (by decide) (by decide)).trans hr.cells
  · exact (hp 28 (by decide) (by decide) (by decide)).trans hr.baseReg
  · exact (hp 31 (by decide) (by decide) (by decide)).trans hr.base31
  · exact (hp 10 (by decide) (by decide) (by decide)).trans hr.idsPtr
  · exact (hp 11 (by decide) (by decide) (by decide)).trans hr.statePtr
  · exact (hp 12 (by decide) (by decide) (by decide)).trans hr.remaining
  · exact (hp 13 (by decide) (by decide) (by decide)).trans hr.dst
  · exact (hp 14 (by decide) (by decide) (by decide)).trans hr.one
  · exact (hp 15 (by decide) (by decide) (by decide)).trans hr.four
  · exact (hp 18 (by decide) (by decide) (by decide)).trans hr.five
  · exact (hp 23 (by decide) (by decide) (by decide)).trans hr.anchor
  · intro r h
    rcases h with rfl|rfl|rfl|rfl
    · exact (hval (18,24) (by decide)).trans hm.winner24
    · exact (hval (17,25) (by decide)).trans hm.winner25
    · exact (hval (16,26) (by decide)).trans hm.winner26
    · exact (hval (15,27) (by decide)).trans hm.winner27

#print axioms header_runs
end AssemblyP1.CleanRAMNearItemHeader
