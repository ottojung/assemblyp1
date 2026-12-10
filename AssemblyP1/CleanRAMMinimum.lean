import AssemblyP1.CleanRAMFilter
import AssemblyP1.CleanRAMPlacement

/-! Minimum representative count by an actual flat-memory scan.
The input bound m is the number of training reads, so each count is
at most m. Empty representative lists still return zero. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMinimum
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanLocalFilter

-- 0: address of current second field, 1: remaining pairs, 2: minimum,
-- 3=1, 4=2, 5: loaded count, 6: smaller flag.
def init : List Instr := [.imm 3 1,.imm 4 2]
def compareCount : List Instr := [.load 5 0,.bin .lt 6 5 2]
def advancePair : List Instr := [.bin .add 0 0 4,.bin .sub 1 1 3]
def body : Code :=
  .seq (block compareCount) (.seq (.branch 6 (.prim (.mov 2 5)) .skip) (block advancePair))
def code : Code :=
  .seq (block init) (.branch 1 (.loop 1 body) (.prim (.imm 2 0)))

def CountRegion {w : ℕ} (s : State w) (base : ℕ) (ps : List (ℕ×ℕ)) : Prop :=
  ∀ i : Fin ps.length,s.mem (encode w (base+2*i.val))=encode w (ps.get i).2

theorem region_head {w : ℕ} (s : State w) (base : ℕ) (p : ℕ×ℕ)
    (ps : List (ℕ×ℕ)) (h : CountRegion s base (p::ps)) :
    s.mem (encode w base)=encode w p.2 := by
  simpa using h ⟨0,by simp⟩

theorem region_tail {w : ℕ} (s : State w) (base : ℕ) (p : ℕ×ℕ)
    (ps : List (ℕ×ℕ)) (h : CountRegion s base (p::ps)) :
    CountRegion s (base+2) ps := by
  intro i
  have ht := h ⟨i.val+1,by simp⟩
  change s.mem (encode w (base+2*(i.val+1)))=encode w (ps.get i).2 at ht
  have he : base+2*(i.val+1)=base+2+2*i.val := by omega
  rw [he] at ht
  exact ht

structure Ready {w : ℕ} (base left k : ℕ) (s : State w) : Prop where
  ptr : regVal s 0=base
  count : regVal s 1=left
  minimum : regVal s 2=k
  one : regVal s 3=1
  two : regVal s 4=2

theorem init_ready {w : ℕ} (s : State w) (base left k : ℕ) (hw : 2<2^w)
    (h0 : regVal s 0=base) (h1 : regVal s 1=left) (h2 : regVal s 2=k) :
    Ready base left k (execBlock init s) := by
  constructor
  · simpa [init,execBlock,Instr.exec,at_put_other] using h0
  · simpa [init,execBlock,Instr.exec,at_put_other] using h1
  · simpa [init,execBlock,Instr.exec,at_put_other] using h2
  · simp [init,execBlock,Instr.exec,at_put_other,encode_exact _ _ (show 1<2^w by omega)]
  · simp [init,execBlock,Instr.exec,encode_exact _ _ hw]

theorem update_minimum {w : ℕ} (s : State w) (base left k x : ℕ)
    (hw : 2<2^w) (hbase : base+2<2^w) (hx : x<2^w)
    (hr : Ready base (left+1) k s) (hmem : s.mem (encode w base)=encode w x) :
    ∃ t,Runs body s t 14 ∧ Ready (base+2) left (min k x) t ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let p := (Instr.load 5 0).exec s
  have haddr := get_of_regVal s 0 base hr.ptr (by omega)
  have hp5 : regVal p 5=x := by
    change (s.mem (s.get 0)).val=_
    rw [haddr,hmem,encode_exact _ _ hx]
  have hp2 : regVal p 2=k := by simpa [p,Instr.exec,at_put_other] using hr.minimum
  let q := (Instr.bin .lt 6 5 2).exec p
  have hq6 : regVal q 6=(if x<k then 1 else 0) := by
    change (Bin.eval .lt (p.get 5) (p.get 2)).val=_
    rw [lt_val _ _ (by omega)]
    change (if regVal p 5<regVal p 2 then 1 else 0)=_
    rw [hp5,hp2]
  have hq5 : regVal q 5=x := by simpa [q,Instr.exec,at_put_other] using hp5
  have hq2 : regVal q 2=k := by simpa [q,Instr.exec,at_put_other] using hp2
  have hq0 : regVal q 0=base := by simpa [q,p,Instr.exec,at_put_other] using hr.ptr
  have hq1 : regVal q 1=left+1 := by simpa [q,p,Instr.exec,at_put_other] using hr.count
  have hq3 : regVal q 3=1 := by simpa [q,p,Instr.exec,at_put_other] using hr.one
  have hq4 : regVal q 4=2 := by simpa [q,p,Instr.exec,at_put_other] using hr.two
  have hcompare : Runs (block compareCount) s q 5 := block_runs compareCount s
  let u := if x<k then (Instr.mov 2 5).exec q else q
  have hchoose : Runs (.branch 6 (.prim (.mov 2 5)) .skip) q u 2 := by
    by_cases h : x<k
    · rw [show u=(Instr.mov 2 5).exec q by simp [u,h]]
      apply Runs.yes _ (Runs.prim (.mov 2 5) q)
      change regVal q 6≠0
      rw [hq6,ite_eq_left h]
      decide
    · rw [show u=q by simp [u,h]]
      apply Runs.no _ (Runs.skip q)
      change regVal q 6=0
      rw [hq6,ite_eq_right h]
  have hu0 : regVal u 0=base := by by_cases h : x<k <;> simp [u,h,Instr.exec,at_put_other,hq0]
  have hu1 : regVal u 1=left+1 := by by_cases h : x<k <;> simp [u,h,Instr.exec,at_put_other,hq1]
  have hu3 : regVal u 3=1 := by by_cases h : x<k <;> simp [u,h,Instr.exec,at_put_other,hq3]
  have hu4 : regVal u 4=2 := by by_cases h : x<k <;> simp [u,h,Instr.exec,at_put_other,hq4]
  have hu2 : regVal u 2=min k x := by
    by_cases h : x<k
    · rw [min_eq_right h.le]
      simpa [u,h,Instr.exec,regVal] using hq5
    · rw [min_eq_left (by omega)]
      simpa [u,h] using hq2
  have hum : u.mem=s.mem := by by_cases h : x<k <;> simp [u,h,q,p,Instr.exec,State.put]
  have hub : u.bits=s.bits := by by_cases h : x<k <;> simp [u,h,q,p,Instr.exec,State.put]
  let v := (Instr.bin .add 0 0 4).exec u
  have hv0 : regVal v 0=base+2 := by
    change (CleanRAMArithmetic.add (u.get 0) (u.get 4)).val=_
    rw [add_exact _ _ (by change regVal u 0+regVal u 4<2^w; rw [hu0,hu4]; exact hbase)]
    change regVal u 0+regVal u 4=_
    rw [hu0,hu4]
  have hv1 : regVal v 1=left+1 := by simpa [v,Instr.exec,at_put_other] using hu1
  have hv3 : regVal v 3=1 := by simpa [v,Instr.exec,at_put_other] using hu3
  let t := (Instr.bin .sub 1 1 3).exec v
  have ht1 : regVal t 1=left := by
    change (CleanRAMArithmetic.sub (v.get 1) (v.get 3)).val=_
    rw [sub_exact]
    change regVal v 1-regVal v 3=_
    rw [hv1,hv3]
    omega
  have hadvance : Runs (block advancePair) u t 5 := block_runs advancePair u
  refine ⟨t,Runs.seq hcompare (Runs.seq hchoose hadvance),?_,hum,hub⟩
  constructor
  · simpa [t,Instr.exec,at_put_other] using hv0
  · exact ht1
  · simpa [t,v,Instr.exec,at_put_other] using hu2
  · simpa [t,Instr.exec,at_put_other] using hv3
  · simpa [t,v,Instr.exec,at_put_other] using hu4

theorem loop_runs {w : ℕ} (s : State w) (base k : ℕ) (ps : List (ℕ×ℕ))
    (hw : 2<2^w) (hb : base+2*ps.length<2^w)
    (hr : Ready base ps.length k s) (hm : CountRegion s base ps)
    (hp : ∀ p∈ps,p.2<2^w) :
    ∃ t,Runs (.loop 1 body) s t (15*ps.length+1) ∧
      regVal t 2=ps.foldl (fun a p=>min a p.2) k ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  induction ps generalizing s base k with
  | nil => exact ⟨s,Runs.done hr.count,hr.minimum,rfl,rfl⟩
  | cons p ps ih =>
    have hgo : regVal s 1≠0 := by rw [hr.count]; simp
    obtain ⟨u,hu,hready,hum,hub⟩ := update_minimum s base ps.length k p.2 hw
      (by simp at hb; omega) (hp p List.mem_cons_self) hr (region_head s base p ps hm)
    have htail : CountRegion u (base+2) ps := by
      intro i
      rw [hum]
      exact region_tail s base p ps hm i
    obtain ⟨t,ht,hv,htm,htb⟩ := ih u (base+2) (min k p.2)
      (by simp at hb; omega) hready htail (fun q hq=>hp q (List.mem_cons_of_mem _ hq))
    have hrun := Runs.more hgo hu ht
    refine ⟨t,?_,hv,htm.trans hum,htb.trans hub⟩
    simpa [List.length_cons,show ∀ l : ℕ,1+14+(15*l+1)=15*(l+1)+1 by omega] using hrun

theorem code_runs {w : ℕ} (s : State w) (base m : ℕ) (ps : List (ℕ×ℕ))
    (hw : 2<2^w) (hb : base+2*ps.length<2^w)
    (h0 : regVal s 0=base) (h1 : regVal s 1=ps.length) (h2 : regVal s 2=m)
    (hm : CountRegion s base ps) (hp : ∀ p : ℕ × ℕ, p ∈ ps → p.2 ≤ m) :
    ∃ t k,Runs code s t k ∧ regVal t 2=minimumPairs ps ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤15*ps.length+8 := by
  let u := execBlock init s
  have hr := init_ready s base ps.length m hw h0 h1 h2
  have hinit : Runs (block init) s u 5 := block_runs init s
  cases ps with
  | nil =>
    let t := (Instr.imm 2 0).exec u
    have hrun : Runs code s t 8 := Runs.seq hinit (Runs.no hr.count (Runs.prim (.imm 2 0) u))
    exact ⟨t,8,hrun,by simp [t,Instr.exec,encode_exact _ _ (by positivity : 0<2^w),minimumPairs],
      rfl,rfl,by simp⟩
  | cons p ps =>
    have hg : regVal u 1≠0 := by rw [hr.count]; simp
    have hpfit : ∀ q∈p::ps,q.2<2^w := by
      intro q hq
      have hs := (s.get 2).isLt
      change regVal s 2<2^w at hs
      rw [h2] at hs
      exact (hp q hq).trans_lt hs
    obtain ⟨t,ht,hv,htm,htb⟩ := loop_runs u base m (p::ps) hw hb hr hm hpfit
    have hrun := Runs.seq hinit (Runs.yes (b:=.prim (.imm 2 0)) hg ht)
    refine ⟨t,15*(p::ps).length+8,?_,?_,htm,htb,by omega⟩
    · simpa [code,show ∀ l : ℕ,1+5+(1+(15*l+1))=15*l+8 by omega] using hrun
    · rw [hv]
      simp [minimumPairs,min_eq_right (hp p List.mem_cons_self)]

#print axioms update_minimum
#print axioms code_runs
end AssemblyP1.CleanRAMMinimum
