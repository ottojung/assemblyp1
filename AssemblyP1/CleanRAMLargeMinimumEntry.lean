import AssemblyP1.CleanRAMLargeMinimum

/-! Complete representative minimum, including initialization and the
empty-set sentinel conversion. Training sample size is supplied in r17. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeMinimumEntry
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMLargeMinimum
open CleanGuardedLengthScan
variable {w L K : ℕ}

def setup : List Instr := [.imm 25 0,.mov 26 28,.imm 7 1,.bin .add 11 17 7,.mov 12 11]
def finish : Code := .seq (.prim (.bin .eq 5 12 11))
  (.branch 5 (.prim (.imm 12 0)) .skip)
def code : Code := .seq (block setup) (.seq loopCode finish)

theorem loop_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,8,9,10,12,13,25,26]) :
    preserves r loopCode := by
  have h' : r∉[(5 : Reg),6,7,8,9,10,13] := by
    simp only [List.mem_cons,not_or] at h ⊢
    tauto
  have hs : r≠5 ∧ r≠7 ∧ r≠12 ∧ r≠25 ∧ r≠26 := by
    simp only [List.mem_cons,not_or] at h
    tauto
  exact ⟨CleanRAMDenseLookup.code_preserves r h',
    choose_preserves r hs.1 hs.2.2.1,by
      simp [CleanRAMLargeMinimum.advance,block,preserves,preservesInstr,Arith.instr,hs.2.1,hs.2.2.2.1,hs.2.2.2.2]⟩

theorem setup_runs (s : State w) (arc p E m : ℕ)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h28 : regVal s 28=E)
    (h17 : regVal s 17=m) (hf : m+1<2^w) :
    ∃ t,Runs (block setup) s t 11 ∧ Ready t arc p 0 E (m+1) ∧
      regVal t 11=m+1 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := execBlock ([.imm 25 0,.mov 26 28,.imm 7 1] : List Instr) s
  have hu17 : regVal u 17=m := h17
  have hu7 : regVal u 7=1 := by
    change (encode w 1).val=_
    exact encode_exact _ _ (by omega)
  let v := (Instr.bin .add 11 17 7).exec u
  have hv11 : regVal v 11=m+1 := by
    change (CleanRAMArithmetic.add (u.get 17) (u.get 7)).val=_
    rw [add_exact _ _ (by change regVal u 17+regVal u 7<2^w; rw [hu17,hu7]; exact hf)]
    change regVal u 17+regVal u 7=_
    rw [hu17,hu7]
  let t := (Instr.mov 12 11).exec v
  have ht : Runs (block setup) s t 11 := block_runs _ _
  refine ⟨t,ht,⟨h16,h14,?_,h28,hv11⟩,hv11,rfl,rfl⟩
  change (encode w 0).val=_
  exact encode_exact _ _ (by omega)

theorem finish_runs (s : State w) (v sent : ℕ) (h12 : regVal s 12=v)
    (h11 : regVal s 11=sent) (hf : 1<2^w) :
    ∃ t,Runs finish s t 4 ∧ regVal t 12=(if v=sent then 0 else v) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.bin .eq 5 12 11).exec s
  have hu5 : regVal u 5=(if v=sent then 1 else 0) := by
    change (Bin.eval .eq (s.get 12) (s.get 11)).val=_
    have hsafe : natEval .eq (s.get 12).val (s.get 11).val<2^w := by
      simp [natEval]; split_ifs <;> omega
    rw [natEval_exact _ _ _ hsafe]
    change (if regVal s 12=regVal s 11 then 1 else 0)=_
    rw [h12,h11]
  by_cases he : v=sent
  · let t := (Instr.imm 12 0).exec u
    have hg : (u.get 5).val≠0 := by change regVal u 5≠0; rw [hu5,ite_eq_left he]; decide
    refine ⟨t,Runs.seq (Runs.prim _ _) (Runs.yes hg (Runs.prim _ _)),?_,rfl,rfl⟩
    change (encode w 0).val=_
    rw [encode_exact _ _ (by omega),ite_eq_left he]
  · have hz : (u.get 5).val=0 := by change regVal u 5=0; rw [hu5,ite_eq_right he]
    refine ⟨u,Runs.seq (Runs.prim _ _) (Runs.no hz (Runs.skip _)),?_,rfl,rfl⟩
    change regVal s 12=_
    rw [h12,ite_eq_right he]

theorem minimum_runs (s : State w) (lo hi arc p m : ℕ) (a : Array (Arc L K))
    (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h28 : regVal s 28=a.size)
    (h17 : regVal s 17=m) (hf : m+1<2^w) (hw : 1<2^w)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (haFit : arc+7*a.size<2^w) (hpFit : p+2*capacity a+1<2^w)
    (hsecond : ∀ e∈a.toList,e.entry.second ≤ m)
    (hobs : ∀ j : Fin a.size,observed (arcAt a j)<2^w) :
    ∃ t k,Runs code s t k ∧ k≤54*a.size+18 ∧
      regVal t 12=repMinimum a.toList flag ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hu11,hum,hub⟩ := setup_runs s arc p a.size m h16 h14 h28 h17 hf
  have ha' := CleanRAMPayloadCapacity.arcs_mem s u lo hi arc a.toList ha hum
  have hm' : DenseAt u p a observed flag := by intro j; rw [hum]; exact hm j
  have hsecond' : ∀ j : Fin a.size,(arcAt a j).entry.second<2^w := by
    intro j
    have h : (arcAt a j).entry.second ≤ m := hsecond _ (CleanArrayPropagation.arc_mem_toList a j)
    omega
  obtain ⟨v,j,hv,hj,hv12,hvm,hvb⟩ := loop_runs u lo hi arc p 0 (m+1) a (List.finRange a.size)
    observed flag (by simpa using hur) (CleanRAMAdjacencySource.seq_finRange _) ha' hm' haFit hpFit
      hsecond' hobs
  rw [fold_indices,arc_indices] at hv12
  have hv11 : regVal v 11=m+1 :=
    (congrArg Fin.val (run_frame hv (loop_preserves 11 (by decide)))).trans hu11
  obtain ⟨t,ht,ht12,htm,htb⟩ := finish_runs v _ (m+1) hv12 hv11 hw
  rw [sentinel_correct a.toList flag m hsecond] at ht12
  refine ⟨t,1+11+(1+j+4),Runs.seq hu (Runs.seq hv ht),?_,ht12,
    htm.trans (hvm.trans hum),htb.trans (hvb.trans hub)⟩
  simp at hj
  omega

#print axioms minimum_runs
end AssemblyP1.CleanRAMLargeMinimumEntry
