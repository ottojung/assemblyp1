import AssemblyP1.CleanRAMGraphSeedSuccBody
import AssemblyP1.CleanRAMGraphConnected

/-! Fixed arc scan producing the shared seed/successor records.
The original graph and the junction table lie before the output. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphSeedSuccLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMGraphSeedSuccStore CleanRAMGraphSeedSuccBody CleanRAMGraphJunction
open CleanRAMAdjacencyRows (RowsAt)
open CleanRAMReachCheckLoop (PairsAt)
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment CleanDenseAdjacency
open CleanRAMCopy (Outside)
variable {w L K E : ℕ}

def RecordsAt (s : State w) (dst : ℕ) : List (Bool×Option (Fin E)) → Prop
  | [] => True
  | p::ps => CleanRAMGraphSeedSuccStore.RowAt s dst p.1 p.2 ∧ RecordsAt s (dst+2) ps

def code : Code := .loop 26 CleanRAMGraphSeedSuccBody.body

theorem pairs_before (s t : State w) (src dst len : ℕ) (ps : List (Fin K×Fin K))
    (h : PairsAt s src ps) (hs : src+7*ps.length≤ dst) (hf : dst<2^w)
    (hm : ∀ p,Outside p dst len → t.mem p=s.mem p) : PairsAt t src ps := by
  induction ps generalizing src with
  | nil => trivial
  | cons p ps ih =>
    simp only [List.length_cons] at hs
    refine ⟨?_,?_,ih (src+7) h.2.2 (by omega)⟩
    · rw [hm _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
      exact h.1
    · rw [hm _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
      exact h.2.1

theorem junction_before (s t : State w) (base dst len : ℕ) (a : Array (Arc L K))
    (h : JunctionAt s base a) (hs : base+K≤ dst) (hf : dst<2^w)
    (hm : ∀ p,Outside p dst len → t.mem p=s.mem p) : JunctionAt t base a := by
  intro v
  rw [hm _ (by left; rw [encode_exact _ _ (by have := v.isLt; omega)]; have := v.isLt; omega)]
  exact h v

theorem loop_runs (s : State w) (src dst out base : ℕ) (a : Array (Arc L K)) (xs : List (Fin a.size))
    (hr : CleanRAMGraphSeedSuccStore.Ready s src dst xs.length)
    (h17 : regVal s 17=base) (h24 : regVal s 24=out)
    (hp : PairsAt s src (xs.map fun i=>(tailAt a i,headAt a i)))
    (hj : JunctionAt s base a) (ho : RowsAt s out (rows (tailAt a)))
    (hod : ∀ v : Fin K,(row (rows (tailAt a)) v).length ≤ 4)
    (hsrc : src+7*xs.length≤ dst) (hout : out+5*(K+1)≤ dst)
    (hbase : base+K≤ dst) (hf : dst+2*xs.length+1<2^w) (hE : a.size+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤73*xs.length+1 ∧
      CleanRAMGraphSeedSuccStore.Ready t (src+7*xs.length) (dst+2*xs.length) 0 ∧
      RecordsAt t dst (xs.map fun i=>(seedValue a i,succValue a i)) ∧
      regVal t 17=base ∧ regVal t 24=out ∧
      (∀ p,Outside p dst (2*xs.length) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  induction xs generalizing s src dst with
  | nil => exact ⟨s,1,Runs.done hr.count,by simp,by simpa using hr,trivial,h17,h24,fun _ _=>rfl,rfl⟩
  | cons i xs ih =>
    simp only [List.length_cons] at hsrc hf
    obtain ⟨u,j,hu,hjcost,hur,hud,hu17,hu24,huf,hub⟩ :=
      body_runs s src dst xs.length out base a i hr h17 h24 hp.1 hp.2.1 hj ho
        (by omega) (by omega) (by omega) (by omega) hE
    have hup := pairs_before s u (src+7) dst 2 (xs.map fun i=>(tailAt a i,headAt a i)) hp.2.2
      (by simp; omega) (by omega) huf
    have huj := junction_before s u base dst 2 a hj hbase (by omega) huf
    have huo := CleanRAMGraphConnected.rows_before s u out dst 2 (tailAt a) ho hod hout (by omega) huf
    obtain ⟨t,k,ht,hk,htr,htd,ht17,ht24,htf,htb⟩ :=
      ih u (src+7) (dst+2) hur hu17 hu24 hup huj huo
        (by omega) (by omega) (by omega) (by omega)
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.count]; simp
    refine ⟨t,1+j+k,Runs.more hg hu ht,?_,?_,?_,ht17,ht24,?_,htb.trans hub⟩
    · simp only [List.length_cons]; omega
    · constructor
      · rw [htr.source]; simp only [List.length_cons]; omega
      · rw [htr.dest]; simp only [List.length_cons]; omega
      · exact htr.count
    · exact ⟨⟨(htf _ (by left; rw [encode_exact _ _ (by omega)]; omega)).trans hud.1,
        (htf _ (by left; rw [encode_exact _ _ (by omega)]; omega)).trans hud.2⟩,htd⟩
    · intro p hp'
      simp only [List.length_cons] at hp'
      rw [htf _ (by unfold Outside at *; omega),huf _ (by unfold Outside at *; omega)]

theorem records_get (s : State w) (dst : ℕ) (ps : List (Bool×Option (Fin E)))
    (h : RecordsAt s dst ps) (i : ℕ) (hi : i< ps.length) :
    CleanRAMGraphSeedSuccStore.RowAt s (dst+2*i) ps[i].1 ps[i].2 := by
  induction ps generalizing dst i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 2,List.getElem_cons_succ] using
        ih (dst+2) h.2 i (by simpa using hi)

#print axioms loop_runs
end AssemblyP1.CleanRAMGraphSeedSuccLoop
