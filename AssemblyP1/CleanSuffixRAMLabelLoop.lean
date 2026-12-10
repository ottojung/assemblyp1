import AssemblyP1.CleanSuffixRAMLabelBucket

/-! The complete outer counting-bucket traversal. The sum of chain lengths
is the number of live states, not the product of state count and length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMLabelLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanSuffixLinkThreshold CleanSuffixBatch CleanSuffixRAMForest CleanSuffixRAMBucketMem
open CleanSuffixRAMLabelChoice CleanSuffixRAMLabelBucket
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def work (a : Array (List (Fin K))) (len : ℕ) : ℕ → ℕ
  | 0 => 0
  | left+1 => a[len]!.length + work a (len+1) left

theorem work_eq (a : Array (List (Fin K))) (len left : ℕ) :
    work a len left=((List.range' len left).flatMap (fun i=>a[i]!)).length := by
  induction left generalizing len with
  | zero => rfl
  | succ left ih =>
    rw [work,List.range'_succ,List.flatMap_cons,List.length_append,ih]

theorem work_all (F : LinkForest K) (M : ℕ) (hlen : ∀ v,F.len v≤M) :
    work (buckets F.len M) 0 (M+1)=K := by
  rw [work_eq,←List.range_eq_range']
  exact order_length F.len M hlen

def code : Code := .loop 26 CleanSuffixRAMLabelBucket.body

theorem loop_runs (s : State w) (base heads next labels ell len M left : ℕ)
    (F : LinkForest K) (hr : Ready s base heads next labels ell len left)
    (hroot : F.root.val=0) (hcur : len+left≤M+1) (hlen : ∀ v,F.len v≤M)
    (hf : base+8*K<2^w) (hh : heads+M+1<2^w) (hn : next+K<2^w) (hl : labels+K<2^w)
    (hfl : base+8*K≤ labels ∨ labels+K≤ base)
    (hhl : heads+M+1≤ labels ∨ labels+K≤ heads)
    (hnl : next+K≤ labels ∨ labels+K≤ next)
    (hm : ForestAt s base F) (hb : BucketsAt s heads next (buckets F.len M))
    (hbelow : BelowAt s labels F ell len) :
    ∃ t k,Runs code s t k ∧ k≤59*work (buckets F.len M) len left+16*left+1 ∧
      Ready t base heads next labels ell (len+left) 0 ∧ ForestAt t base F ∧
      BucketsAt t heads next (buckets F.len M) ∧ BelowAt t labels F ell (len+left) ∧
      (∀ x,Outside x labels K → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  induction left generalizing s len with
  | zero =>
    exact ⟨s,1,Runs.done hr.count,by simp [work],by simpa using hr,hm,hb,
      by simpa using hbelow,fun _ _=>rfl,rfl⟩
  | succ left ih =>
    obtain ⟨u,j,hu,hj,hur,hum,hub,hubelow,huf,hubits⟩ :=
      body_runs s base heads next labels ell len M left F hr hroot (by omega) hlen
        hf hh hn hl hfl hhl hnl hm hb hbelow
    obtain ⟨t,k,ht,hk,htr,htm,htb,htbelow,htf,htbits⟩ :=
      ih u (len+1) hur (by omega) hum hub hubelow
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.count]; omega
    refine ⟨t,1+j+k,Runs.more hg hu ht,?_,?_,htm,htb,?_,
      fun x hx=>(htf x hx).trans (huf x hx),htbits.trans hubits⟩
    · rw [work]; omega
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htbelow

theorem all_runs (s : State w) (base heads next labels ell M : ℕ)
    (F : LinkForest K) (hr : Ready s base heads next labels ell 0 (M+1))
    (hroot : F.root.val=0) (hlen : ∀ v,F.len v≤M)
    (hf : base+8*K<2^w) (hh : heads+M+1<2^w) (hn : next+K<2^w) (hl : labels+K<2^w)
    (hfl : base+8*K≤ labels ∨ labels+K≤ base)
    (hhl : heads+M+1≤ labels ∨ labels+K≤ heads)
    (hnl : next+K≤ labels ∨ labels+K≤ next)
    (hm : ForestAt s base F) (hb : BucketsAt s heads next (buckets F.len M)) :
    ∃ t k,Runs code s t k ∧ k≤59*K+16*M+17 ∧
      Ready t base heads next labels ell (M+1) 0 ∧ ForestAt t base F ∧
      BucketsAt t heads next (buckets F.len M) ∧ (∀ v,LabelAt t labels F ell v) ∧
      (∀ x,Outside x labels K → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨t,k,ht,hk,htr,htm,htb,htbelow,htf,htbits⟩ :=
    loop_runs s base heads next labels ell 0 M (M+1) F hr hroot (by omega) hlen
      hf hh hn hl hfl hhl hnl hm hb (fun v hv=>by omega)
  rw [work_all F M hlen] at hk
  exact ⟨t,k,ht,by omega,by simpa using htr,htm,htb,
    fun v=>htbelow v (by have := hlen v; omega),htf,htbits⟩

#print axioms work_all
#print axioms all_runs
end AssemblyP1.CleanSuffixRAMLabelLoop
