import AssemblyP1.CleanRAMNearRepCopy

/-! Read fixed controller header fields just before the candidate
buffer. Register 31 continues to hold the candidate base, and the
address calculation and load are actual machine instructions. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearHeaderRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
variable {w : ℕ}

def cell (i : ℕ) (r : Reg) : List Instr :=
  [.imm 6 i,.bin .sub 5 31 6,.load r 5]
def code : List (ℕ×Reg) → Code
  | [] => .skip
  | p::ps => .seq (block (cell p.1 p.2)) (code ps)

theorem cell_runs (s : State w) (base i : ℕ) (r : Reg)
    (hb : regVal s 31=base) (hi : i≤base) (hf : base<2^w) :
    ∃ t,Runs (block (cell i r)) s t 7 ∧
      t.get r=s.mem (encode w (base-i)) ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ q : Reg,q≠5 → q≠6 → q≠r → t.get q=s.get q) := by
  let a := (Instr.imm 6 i).exec s
  let u := (Instr.bin .sub 5 31 6).exec a
  let t := (Instr.load r 5).exec u
  have ha6 : regVal a 6=i := by
    change regVal (s.put 6 (encode w i)) 6=_
    rw [at_put_same,encode_exact _ _ (by omega)]
  have ha31 : regVal a 31=base := by
    change regVal (s.put 6 (encode w i)) 31=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hb
  have hu5 : regVal u 5=base-i := by
    change regVal (a.put 5 (CleanRAMArithmetic.sub (a.get 31) (a.get 6))) 5=_
    rw [at_put_same,sub_exact]
    change regVal a 31-regVal a 6=_
    rw [ha31,ha6]
  have hval : t.get r=s.mem (encode w (base-i)) := by
    change (u.put r (u.mem (u.get 5))).get r=_
    rw [get_put_same,get_of_regVal u 5 _ hu5 (by omega)]
    rfl
  have hrun : Runs (block (cell i r)) s t 7 := block_runs _ _
  exact ⟨t,hrun,hval,rfl,rfl,fun q h5 h6 hr=>run_frame hrun
    (by simp [cell,block,preserves,preservesInstr,h5,h6,hr])⟩

theorem reads_runs (s : State w) (base : ℕ) (ps : List (ℕ×Reg))
    (hb : regVal s 31=base) (hf : base<2^w)
    (hi : ∀ p∈ps,p.1≤base)
    (hr : ∀ p∈ps,p.2≠5 ∧ p.2≠6 ∧ p.2≠31)
    (hn : (ps.map Prod.snd).Nodup) :
    ∃ t,Runs (code ps) s t (8*ps.length+1) ∧
      (∀ p∈ps,t.get p.2=s.mem (encode w (base-p.1))) ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ q : Reg,q≠5 → q≠6 → q∉ps.map Prod.snd → t.get q=s.get q) := by
  induction ps generalizing s with
  | nil => exact ⟨s,Runs.skip s,by simp,rfl,rfl,fun _ _ _ _=>rfl⟩
  | cons p ps ih =>
    obtain ⟨u,hu,huval,hum,hub,hur⟩ := cell_runs s base p.1 p.2 hb (hi p (by simp)) hf
    have hp := hr p (by simp)
    have hu31 : regVal u 31=base :=
      (congrArg Fin.val (hur 31 (by decide) (by decide) hp.2.2.symm)).trans hb
    have hnodup := List.nodup_cons.mp hn
    obtain ⟨t,ht,htval,htm,htb,htr⟩ := ih u hu31
      (fun q hq=>hi q (by simp [hq])) (fun q hq=>hr q (by simp [hq])) hnodup.2
    refine ⟨t,?_,?_,htm.trans hum,htb.trans hub,?_⟩
    · have hrun := Runs.seq hu ht
      simpa [code,show ∀ n : ℕ,1+7+(8*n+1)=8*(n+1)+1 by omega] using hrun
    · intro q hq
      rcases List.mem_cons.mp hq with he|hq
      · subst q
        exact (htr p.2 hp.1 hp.2.1 hnodup.1).trans huval
      · rw [htval q hq,hum]
    · intro q h5 h6 hq
      exact (htr q h5 h6 (fun he=>hq (by simp [he]))).trans
        (hur q h5 h6 (fun he=>hq (by simp [he])))

def matchFields : List (ℕ×Reg) := [(29,21),(12,22)]
def matchCode : Code := code matchFields

theorem match_fields_runs (s : State w) (base L row ep rp K R G : ℕ)
    (hb : 32≤base) (hf : base<2^w)
    (h31 : regVal s 31=base) (h25 : regVal s 25=ep)
    (h27 : regVal s 27=K) (h28 : regVal s 28=G)
    (h30 : regVal s 30=rp) (h18 : regVal s 18=R)
    (hL : s.mem (encode w (base-29))=encode w L)
    (hrow : s.mem (encode w (base-12))=encode w row)
    (hLf : L<2^w) (hrf : row<2^w) :
    ∃ t,Runs matchCode s t 17 ∧
      CleanRAMNearMatchSetup.Input t base L G row ep rp K R ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨t,ht,hval,hm,hbits,hreg⟩ := reads_runs s base matchFields h31 hf
    (by intro p hp; simp [matchFields] at hp; rcases hp with rfl|rfl <;> omega)
    (by decide) (by decide)
  have h21 : regVal t 21=L := by
    have h := hval (29,21) (by decide)
    rw [hL] at h
    exact (congrArg Fin.val h).trans (encode_exact _ _ hLf)
  have h22 : regVal t 22=row := by
    have h := hval (12,22) (by decide)
    rw [hrow] at h
    exact (congrArg Fin.val h).trans (encode_exact _ _ hrf)
  have he (r : Reg) (h5 : r≠5) (h6 : r≠6) (hm : r∉matchFields.map Prod.snd) :
      regVal t r=regVal s r := congrArg Fin.val (hreg r h5 h6 hm)
  exact ⟨t,ht,⟨(he 31 (by decide) (by decide) (by decide)).trans h31,h21,
    (he 28 (by decide) (by decide) (by decide)).trans h28,h22,
    (he 25 (by decide) (by decide) (by decide)).trans h25,
    (he 30 (by decide) (by decide) (by decide)).trans h30,
    (he 27 (by decide) (by decide) (by decide)).trans h27,
    (he 18 (by decide) (by decide) (by decide)).trans h18⟩,hm,hbits⟩

#print axioms reads_runs
#print axioms match_fields_runs
end AssemblyP1.CleanRAMNearHeaderRead
