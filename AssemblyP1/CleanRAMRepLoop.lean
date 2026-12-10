import AssemblyP1.CleanRAMRepStep

/-! The output scan compacts only the qualifying occurrence IDs.
The number of writes is bounded by the number of input positions. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMJunctionSummary CleanRAMJunctionTables
open CleanRAMJunctionStep (PairsAt)
open CleanRAMRepEmit CleanRAMRepStep
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
variable {w : ℕ}

def collect (f g : ℕ → Bool) : List Pair → List ℕ
  | [] => []
  | p::ps => emit (f p.1 || g p.1) p.2 ++ collect f g ps

theorem emit_length (flag : Bool) (e : ℕ) : (emit flag e).length≤1 := by
  cases flag <;> simp [emit]

theorem length_le (f g : ℕ → Bool) (xs : List Pair) :
    (collect f g xs).length≤xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have := emit_length (f p.1 || g p.1) p.2
    simp only [collect,List.length_append,List.length_cons]
    omega

def code : Code := .loop 23 CleanRAMRepStep.body

set_option maxHeartbeats 1500000 in
theorem loop_runs (s : State w) (np ep base K dst : ℕ) (xs : List Pair) (f g : ℕ → Bool)
    (hr : Ready s np ep base K dst xs.length)
    (hx : ∀ p∈xs,p.1<K ∧ p.2<K)
    (hn : np+xs.length≤dst) (he : ep+xs.length≤dst)
    (hf : base+4*K≤dst) (hd : dst+xs.length<2^w)
    (hm : FlagMem s base K f) (hm' : FlagMem s (base+2*K) K g)
    (hi : PairsAt s np ep xs) :
    let ys := collect f g xs
    ∃ t k,Runs code s t k ∧ k≤49*xs.length+1 ∧
      Ready t (np+xs.length) (ep+xs.length) base K (dst+ys.length) 0 ∧
      IDsAt t dst ys ∧ (∀ x,Outside x dst ys.length → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  induction xs generalizing s np ep dst with
  | nil =>
    exact ⟨s,1,Runs.done hr.pair.count,by simp,by simpa [collect] using hr,
      by intro i hi; simp [collect] at hi,fun _ _=>rfl,rfl⟩
  | cons p ps ih =>
    let ys := emit (f p.1 || g p.1) p.2
    have hy : ys.length≤1 := emit_length (f p.1 || g p.1) p.2
    have htlen := length_le f g ps
    have hp := hx p (by simp)
    simp only [List.length_cons] at hn he hd
    obtain ⟨u,j,hu,hj,hur,huout,huf,hub⟩ := body_runs s np ep base K dst ps.length p f g hr
      (by omega) (by omega) (by omega) (by omega) hp.1 hp.2 hm hm'
      (by simpa using (hi 0 p rfl).1) (by simpa using (hi 0 p rfl).2)
    have hum : FlagMem u base K f := by
      apply flags_frame s u base K f hm
      intro i hi'
      apply huf
      unfold Outside
      rw [encode_exact _ _ (by omega)]
      omega
    have hum' : FlagMem u (base+2*K) K g := by
      apply flags_frame s u (base+2*K) K g hm'
      intro i hi'
      apply huf
      unfold Outside
      rw [encode_exact _ _ (by omega)]
      omega
    have hui : PairsAt u (np+1) (ep+1) ps := by
      intro i q hq
      have hil := (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨hh,hh'⟩ := hi (i+1) q hq
      constructor
      · rw [huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
      · rw [huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh'
    obtain ⟨t,k,ht,hk,htr,htout,htf,htb⟩ :=
      ih u (np+1) (ep+1) (dst+ys.length) hur (fun q hq=>hx q (by simp [hq]))
        (by omega) (by omega) (by omega) (by omega) hum hum' hui
    have hg : (s.get 23).val≠0 := by change regVal s 23≠0; rw [hr.pair.count]; simp
    have hlen : (collect f g (p::ps)).length=ys.length+(collect f g ps).length := by simp [collect,ys]
    refine ⟨t,1+j+k,Runs.more hg hu ht,by simp only [List.length_cons]; omega,?_,?_,?_,htb.trans hub⟩
    · rw [hlen]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr
    · intro i hi'
      change i<(ys++collect f g ps).length at hi'
      by_cases hil : i<ys.length
      · have haddr : dst+i<2^w := by omega
        rw [htf _ (by left; rw [encode_exact _ _ haddr]; omega)]
        change u.mem (encode w (dst+i))=encode w (ys++collect f g ps)[i]
        rw [List.getElem_append_left hil]
        exact huout i hil
      · have htail : i-ys.length<(collect f g ps).length := by simp only [List.length_append] at hi'; omega
        have h := htout (i-ys.length) htail
        change t.mem (encode w (dst+i))=encode w (ys++collect f g ps)[i]
        rw [List.getElem_append_right (by omega : ys.length≤ i)]
        rw [show dst+i=dst+ys.length+(i-ys.length) by omega]
        exact h
    · intro x hx
      unfold Outside at hx
      rw [hlen] at hx
      have hh : Outside x dst ys.length := by unfold Outside; omega
      rw [htf _ (by unfold Outside; omega),huf _ hh]

theorem preserves_high (r : Reg) (hr : 24≤r.val) (h29 : r≠29) :
    preserves r code := CleanRAMRepStep.preserves_high r hr h29

#print axioms loop_runs
end AssemblyP1.CleanRAMRepLoop
