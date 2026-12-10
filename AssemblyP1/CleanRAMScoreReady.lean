import AssemblyP1.CleanRAMScoreCompose

/-! Fetch both penalty entries from the shared log table and derive their
arithmetic fits from input dimensions, rather than assuming the driver
has magically populated penalty registers. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMScoreReady
open CleanRAMMachine CleanRAMArithmetic CleanRAMSparseAccum
open CleanRAMSparseLoop CleanRAMRegisterFrame
open CleanSparseCoverageScore CleanCappedScore CleanRAMCallSites
open CleanScoreWidth CleanScoreWordBounds

def setup : List Instr :=
  [.imm 15 2,.bin .add 16 2 15,.load 14 16,
    .bin .add 16 2 12,.load 13 16]
def code : Code := .seq (block setup) CleanRAMScoreCompose.scoreCode

theorem penalty_fits (n L cap m h : ℕ)
    (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hm : m≤n) (hh : h≤n+L) :
    m*tableLookup n L cap h<2^width n L ∧ 6<2^width n L ∧
    6*h<2^width n L ∧ 6*h*tableLookup n L cap 2<2^width n L ∧
    m*tableLookup n L cap h+6*h*tableLookup n L cap 2<2^width n L := by
  let P := 2^(7*W n L)
  have hlog (j : ℕ) : tableLookup n L cap j≤P :=
    (CleanCounterWidth.lookup_fit n L cap j hn hL hc).le
  have hbudget := polynomial_width n L 0 m h hn hL (by omega) hm hh
  change (0*n+m+6*h)*P<2^(11*W n L) at hbudget
  have hsum : m*tableLookup n L cap h+6*h*tableLookup n L cap 2≤(m+6*h)*P := by
    have h1 := Nat.mul_le_mul_left m (hlog h)
    have h2 := Nat.mul_le_mul_left (6*h) (hlog 2)
    rw [Nat.add_mul]
    omega
  have hb : (m+6*h)*P<2^width n L :=
    widen (by decide : 11≤16) (by simpa using hbudget)
  have hp : 1≤P := by dsimp [P]; exact Nat.one_le_pow _ _ (by decide)
  have h6h : 6*h≤(m+6*h)*P := by
    calc 6*h ≤ m+6*h := by omega
         _ = (m+6*h)*1 := by simp
         _ ≤ _ := Nat.mul_le_mul_left _ hp
  have hw : 8≤W n L := by unfold W CleanTableCost.wordBits; omega
  have h6 : 6<2^width n L := by
    have he : 2^3≤2^width n L := Nat.pow_le_pow_right (by decide) (by unfold width; omega)
    omega
  exact ⟨by omega,h6,h6h.trans_lt hb,by omega,hsum.trans_lt hb⟩

theorem setup_runs {w n L cap : ℕ} (s : State w) (base h : ℕ)
    (h2 : regVal s 2=base) (h12 : regVal s 12=h)
    (ha : base+2<2^w) (hb : base+h<2^w)
    (hl2 : s.mem (encode w (base+2))=encode w (tableLookup n L cap 2))
    (hlh : s.mem (encode w (base+h))=encode w (tableLookup n L cap h))
    (hf2 : tableLookup n L cap 2<2^w) (hfh : tableLookup n L cap h<2^w) :
    ∃ t,Runs (block setup) s t 11 ∧
      regVal t 13=tableLookup n L cap h ∧ regVal t 14=tableLookup n L cap 2 ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r,r≠13 → r≠14 → r≠15 → r≠16 → regVal t r=regVal s r) := by
  let a := (Instr.imm 15 2).exec s
  let b := (Instr.bin .add 16 2 15).exec a
  let c := (Instr.load 14 16).exec b
  let u := (Instr.bin .add 16 2 12).exec c
  let t := (Instr.load 13 16).exec u
  have ha2 : regVal a 2=base := by simpa [a,Instr.exec,at_put_other] using h2
  have ha15 : regVal a 15=2 := by simp [a,Instr.exec,encode_exact _ _ (show 2<2^w by omega)]
  have hb16 : regVal b 16=base+2 := by
    change (CleanRAMArithmetic.add (a.get 2) (a.get 15)).val=_
    rw [add_exact _ _ (by change regVal a 2+regVal a 15<2^w; rw [ha2,ha15]; exact ha)]
    change regVal a 2+regVal a 15=_
    rw [ha2,ha15]
  have hc14 : regVal c 14=tableLookup n L cap 2 := by
    change (b.mem (b.get 16)).val=_
    rw [get_of_regVal b 16 _ hb16 ha,show b.mem=s.mem from rfl,hl2,encode_exact _ _ hf2]
  have hc2 : regVal c 2=base := by simpa [c,b,a,Instr.exec,at_put_other] using h2
  have hc12 : regVal c 12=h := by simpa [c,b,a,Instr.exec,at_put_other] using h12
  have hu16 : regVal u 16=base+h := by
    change (CleanRAMArithmetic.add (c.get 2) (c.get 12)).val=_
    rw [add_exact _ _ (by change regVal c 2+regVal c 12<2^w; rw [hc2,hc12]; exact hb)]
    change regVal c 2+regVal c 12=_
    rw [hc2,hc12]
  have ht13 : regVal t 13=tableLookup n L cap h := by
    change (u.mem (u.get 16)).val=_
    rw [get_of_regVal u 16 _ hu16 hb,show u.mem=s.mem from rfl,hlh,encode_exact _ _ hfh]
  have hrun : Runs (block setup) s t 11 := block_runs setup s
  refine ⟨t,hrun,ht13,by simpa [t,u,Instr.exec,at_put_other] using hc14,rfl,rfl,?_⟩
  intro r h13 h14 h15 h16
  exact congrArg Fin.val (run_frame hrun (by simp [setup,block,preserves,preservesInstr,h13,h14,h15,h16]))

theorem score_from_table {n L cap h m : ℕ}
    (s : State (width n L)) (cur logBase : ℕ)
    (xs : List (ℕ × ℕ)) (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hm : m≤n) (hh : h≤n+L)
    (hr : Ready cur logBase 0 0 xs s)
    (hf : FlatMem s cur xs)
    (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (h::2::xs.map Prod.snd))
    (hcur : cur+2*xs.length<2^width n L)
    (haddr : ∀ j∈h::2::xs.map Prod.snd,logBase+j<2^width n L)
    (hfit : RAMScoreFits n L cap h xs)
    (h11 : regVal s 11=m) (h12 : regVal s 12=h) :
    ∃ t k,Runs code s t k ∧
      CleanRAMFinalScore.readOut t=sparseScore (tableLookup n L cap) m h xs ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤24*xs.length+39 := by
  have hw (j : ℕ) : tableLookup n L cap j<2^width n L :=
    widen (by decide : 7≤16) (CleanCounterWidth.lookup_fit n L cap j hn hL hc)
  obtain ⟨u,hu,h13,h14,hum,hub,hframe⟩ :=
    setup_runs s logBase h hr.logs h12 (haddr 2 (by simp)) (haddr h (by simp))
      (hl 2 (by simp)) (hl h (by simp)) (hw 2) (hw h)
  have hur : Ready cur logBase 0 0 xs u :=
    ⟨(hframe 0 (by decide) (by decide) (by decide) (by decide)).trans hr.remaining,
      (hframe 1 (by decide) (by decide) (by decide) (by decide)).trans hr.pointer,
      (hframe 2 (by decide) (by decide) (by decide) (by decide)).trans hr.logs,
      (hframe 3 (by decide) (by decide) (by decide) (by decide)).trans hr.massReg,
      (hframe 4 (by decide) (by decide) (by decide) (by decide)).trans hr.dotReg,
      (hframe 10 (by decide) (by decide) (by decide) (by decide)).trans hr.one⟩
  have huf : FlatMem u cur xs := by intro i hi; rw [hum]; exact hf i hi
  have hul : LogMem (n:=n) (L:=L) (cap:=cap) u logBase (xs.map Prod.snd) := by
    intro j hj; rw [hum]; exact hl j (by simp [hj])
  obtain ⟨a,b,c,d,e⟩ := penalty_fits n L cap m h hn hL hc hm hh
  obtain ⟨t,k,ht,hout,htm,htb,hk⟩ :=
    CleanRAMScoreCompose.actual_score u cur logBase xs hn hL hc hur huf hul hcur
      (fun p hp=>haddr p.2 (by simp [List.mem_map.mpr ⟨p,hp,rfl⟩])) hfit
      ((hframe 11 (by decide) (by decide) (by decide) (by decide)).trans h11)
      ((hframe 12 (by decide) (by decide) (by decide) (by decide)).trans h12)
      h13 h14 a b c d e
  exact ⟨t,12+k,Runs.seq hu ht,hout,htm.trans hum,htb.trans hub,by omega⟩

#print axioms score_from_table
end AssemblyP1.CleanRAMScoreReady
