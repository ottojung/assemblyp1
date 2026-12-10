import AssemblyP1.CleanSuffixRAMBucketStep

/-! Build the source bucket array by a fixed loop over live state IDs.
The linked representation stores each state once. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMBucketLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixRAMForest CleanSuffixBatch
open CleanSuffixRAMBucketMem CleanSuffixRAMBucketStep
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def code : Code := .loop 26 CleanSuffixRAMBucketStep.body

theorem new_after (f : Fin K → ℕ) (a : Array (List (Fin K))) (v q : Fin K)
    (hne : q≠v) (hn : ∀ i<a.size,q∉a[i]!) :
    ∀ i<(insertBucket f a v).size,q∉(insertBucket f a v)[i]! := by
  intro i hi
  have hi' : i<a.size := by simpa using hi
  rw [insertBucket_at _ _ _ _ hi']
  split <;> simp [hne,hn i hi']

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (base heads next M j : ℕ) (F : LinkForest K)
    (vs : List (Fin K)) (a : Array (List (Fin K)))
    (hr : Ready s base heads next j vs.length) (hm : ForestAt s base F)
    (ha : a.size=M+1) (hlen : ∀ v,F.len v≤M) (hb : BucketsAt s heads next a)
    (hnew : ∀ v∈vs,∀ i<a.size,v∉a[i]!) (hnd : vs.Nodup)
    (hidx : ∀ i v,vs[i]?=some v → v.val=j+i)
    (hf : base+8*K<2^w) (hh : heads+M+1<2^w) (hn : next+K<2^w)
    (hsep : heads+M+1≤ next ∨ next+K≤ heads)
    (hsh : base+8*K≤ heads ∨ heads+M+1≤ base)
    (hsn : base+8*K≤ next ∨ next+K≤ base) :
    ∃ t,Runs code s t (38*vs.length+1) ∧
      Ready t base heads next (j+vs.length) 0 ∧ ForestAt t base F ∧
      BucketsAt t heads next (vs.foldl (insertBucket F.len) a) ∧
      (∀ x,Outside x heads (M+1) → Outside x next K → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  induction vs generalizing s j a with
  | nil =>
    exact ⟨s,Runs.done hr.count,by simpa using hr,hm,hb,fun _ _ _=>rfl,rfl⟩
  | cons v vs ih =>
    have hv : v.val=j := by simpa using hidx 0 v rfl
    have hready : Ready s base heads next v.val (vs.length+1) := by
      rw [hv]
      exact hr
    obtain ⟨u,hu,hur,hum,hub,huf,hubits⟩ :=
      body_runs s base heads next M vs.length F v a hready hm ha (hlen v) hb
        (hnew v (by simp)) hf hh hn hsep hsh hsn
    have htail (i : ℕ) (q : Fin K) (hq : vs[i]?=some q) : q.val=v.val+1+i := by
      have he := hidx (i+1) q hq
      omega
    have hnew' : ∀ q∈vs,∀ i<(insertBucket F.len a v).size,q∉(insertBucket F.len a v)[i]! := by
      intro q hq
      apply new_after
      · intro he; subst q; exact (List.nodup_cons.mp hnd).1 hq
      · exact hnew q (by simp [hq])
    obtain ⟨t,ht,htr,htm,htb,htf,htbits⟩ :=
      ih u (v.val+1) (insertBucket F.len a v) hur hum (by simpa using ha) hub
        hnew' (List.nodup_cons.mp hnd).2 htail
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.count]; simp
    have hrun : Runs code s t (1+37+(38*vs.length+1)) := Runs.more hg hu ht
    refine ⟨t,?_,?_,htm,htb,?_,htbits.trans hubits⟩
    · simpa [List.length_cons,show ∀ x : ℕ,1+37+(38*x+1)=38*(x+1)+1 by omega] using hrun
    · simpa [hv,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr
    · intro x hx hy
      rw [htf _ hx hy,huf]
      · intro he
        have he' := congrArg Fin.val he
        rw [encode_exact _ _ (by have := hlen v; omega)] at he'
        unfold Outside at hx
        have := hlen v
        omega
      · intro he
        have he' := congrArg Fin.val he
        rw [encode_exact _ _ (by have := v.isLt; omega)] at he'
        unfold Outside at hy
        have := v.isLt
        omega

theorem all_runs (s : State w) (base heads next M : ℕ) (F : LinkForest K)
    (hr : Ready s base heads next 0 K) (hm : ForestAt s base F)
    (hlen : ∀ v,F.len v≤M)
    (hb : BucketsAt s heads next (Array.replicate (M+1) ([] : List (Fin K))))
    (hf : base+8*K<2^w) (hh : heads+M+1<2^w) (hn : next+K<2^w)
    (hsep : heads+M+1≤ next ∨ next+K≤ heads)
    (hsh : base+8*K≤ heads ∨ heads+M+1≤ base)
    (hsn : base+8*K≤ next ∨ next+K≤ base) :
    ∃ t,Runs code s t (38*K+1) ∧ Ready t base heads next K 0 ∧ ForestAt t base F ∧
      BucketsAt t heads next (buckets F.len M) ∧
      (∀ x,Outside x heads (M+1) → Outside x next K → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hnew : ∀ v∈List.finRange K,∀ i<(Array.replicate (M+1) ([] : List (Fin K))).size,
      v∉(Array.replicate (M+1) ([] : List (Fin K)))[i]! := by
    intro v _ i hi
    rw [getElem!_pos (Array.replicate (M+1) ([] : List (Fin K))) i (by simpa using hi)]
    simp
  have hidx : ∀ i v,(List.finRange K)[i]?=some v → v.val=0+i := by
    intro i v hv
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hv
    rw [List.getElem_finRange] at he
    subst v
    simp
  obtain ⟨t,ht,htr,htm,htb,htf,htbits⟩ :=
    loop_runs s base heads next M 0 F (List.finRange K) (Array.replicate (M+1) [])
      (by simpa using hr) hm (by simp) hlen hb hnew (List.nodup_finRange K) hidx hf hh hn hsep hsh hsn
  exact ⟨t,by simpa using ht,by simpa using htr,htm,htb,htf,htbits⟩

#print axioms loop_runs
#print axioms all_runs
end AssemblyP1.CleanSuffixRAMBucketLoop
