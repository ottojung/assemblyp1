import AssemblyP1.CleanSuffixArrayBuild

/-! All equal-length threshold queries in a single pass over the suffix-link
forest. Counting buckets replace comparison sorting. Every state is
processed exactly once, and parent labels have already been computed.
The root and unused capacity states cause no special work. -/
namespace AssemblyP1.CleanSuffixBatch
open CleanSuffixLinkThreshold
variable {N : ℕ}

def insertBucket (f : Fin N → ℕ) (a : Array (List (Fin N))) (v : Fin N) :=
  a.modify (f v) (v :: ·)

@[simp] theorem insertBucket_size (f : Fin N → ℕ) (a : Array (List (Fin N))) (v : Fin N) :
    (insertBucket f a v).size=a.size := by simp [insertBucket]

theorem insertBucket_at (f : Fin N → ℕ) (a : Array (List (Fin N)))
    (v : Fin N) (i : ℕ) (hi : i< a.size) :
    (insertBucket f a v)[i]! = if f v=i then v::a[i]! else a[i]! := by
  rw [getElem!_pos (insertBucket f a v) i (by simpa using hi),getElem!_pos a i hi]
  unfold insertBucket
  rw [Array.getElem_modify]

def buckets (f : Fin N → ℕ) (M : ℕ) :=
  (List.finRange N).foldl (insertBucket f) (Array.replicate (M+1) [])

theorem fold_size (f : Fin N → ℕ) (xs : List (Fin N)) (a : Array (List (Fin N))) :
    (xs.foldl (insertBucket f) a).size=a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons v vs ih => simp [List.foldl_cons,ih]

@[simp] theorem buckets_size (f : Fin N → ℕ) (M : ℕ) :
    (buckets f M).size=M+1 := by simp [buckets,fold_size]

theorem fold_at (f : Fin N → ℕ) (xs : List (Fin N)) (a : Array (List (Fin N)))
    (i : ℕ) (hi : i< a.size) :
    (xs.foldl (insertBucket f) a)[i]! = (xs.filter (fun v => f v==i)).reverse ++ a[i]! := by
  induction xs generalizing a with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons,ih _ (by simpa using hi),insertBucket_at _ _ _ _ hi]
    by_cases h : f v=i <;> simp [h,List.reverse_cons,List.append_assoc]

theorem bucket_at (f : Fin N → ℕ) (M i : ℕ) (hi : i≤ M) :
    (buckets f M)[i]! = ((List.finRange N).filter (fun v => f v==i)).reverse := by
  unfold buckets
  rw [fold_at _ _ _ _ (by simpa using Nat.lt_succ_of_le hi)]
  rw [getElem!_pos _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

theorem mem_bucket (f : Fin N → ℕ) (M i : ℕ) (hi : i≤ M) (v : Fin N) :
    v∈(buckets f M)[i]! ↔ f v=i := by
  rw [bucket_at _ _ _ hi]
  simp

theorem bucket_nodup (f : Fin N → ℕ) (M i : ℕ) (hi : i≤ M) :
    ((buckets f M)[i]!).Nodup := by
  rw [bucket_at _ _ _ hi,List.nodup_reverse]
  exact (List.nodup_finRange N).filter _

def order (f : Fin N → ℕ) (M : ℕ) : List (Fin N) :=
  let b := buckets f M
  (List.range (M+1)).flatMap (fun i => b[i]!)

theorem order_mem (f : Fin N → ℕ) (M : ℕ) (hf : ∀ v,f v≤ M) (v : Fin N) :
    v∈order f M := by
  unfold order
  apply List.mem_flatMap.mpr
  exact ⟨f v,List.mem_range.mpr (by have := hf v; omega),(mem_bucket _ _ _ (hf v) v).mpr rfl⟩

theorem order_sorted (f : Fin N → ℕ) (M : ℕ) :
    (order f M).Pairwise (fun u v => f u≤ f v) := by
  unfold order
  rw [List.pairwise_flatMap]
  constructor
  · intro i hi
    have hi' : i≤ M := by have := List.mem_range.mp hi; omega
    apply List.Pairwise.imp (R := fun u v : Fin N => f u=i ∧ f v=i)
      (fun h => by omega)
    apply List.pairwise_iff_getElem.mpr
    intro j k hj hk hjk
    exact ⟨(mem_bucket _ _ _ hi' _).mp (List.getElem_mem hj),
      (mem_bucket _ _ _ hi' _).mp (List.getElem_mem hk)⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij u hu v hv
    have hi' : (List.range (M+1))[i]≤ M := by have := List.mem_range.mp (List.getElem_mem hi); omega
    have hj' : (List.range (M+1))[j]≤ M := by have := List.mem_range.mp (List.getElem_mem hj); omega
    rw [(mem_bucket _ _ _ hi' _).mp hu,(mem_bucket _ _ _ hj' _).mp hv]
    simp
    omega

theorem order_nodup (f : Fin N → ℕ) (M : ℕ) : (order f M).Nodup := by
  unfold order
  rw [List.nodup_flatMap]
  constructor
  · intro i hi
    exact bucket_nodup _ _ _ (by have := List.mem_range.mp hi; omega)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    change List.Disjoint _ _
    intro v hu hv
    have hi' : (List.range (M+1))[i]≤ M := by have := List.mem_range.mp (List.getElem_mem hi); omega
    have hj' : (List.range (M+1))[j]≤ M := by have := List.mem_range.mp (List.getElem_mem hj); omega
    have he := ((mem_bucket _ _ _ hi' v).mp hu).symm.trans ((mem_bucket _ _ _ hj' v).mp hv)
    simp at he
    omega

theorem order_length (f : Fin N → ℕ) (M : ℕ) (hf : ∀ v,f v≤ M) :
    (order f M).length=N := by
  classical
  have h : (order f M).toFinset=Finset.univ := by ext v; simp [order_mem f M hf v]
  rw [←List.toFinset_card_of_nodup (order_nodup f M),h]
  simp

/-! Label propagation in nondecreasing length order. -/

variable [NeZero N]

def label (F : LinkForest N) (ell : ℕ) (a : Array (Fin N)) (v : Fin N) : Fin N :=
  if ell=0 ∨ F.len v< ell then F.root
  else if F.len (F.link v)< ell then v else a[(F.link v).val]!

def assign (F : LinkForest N) (ell : ℕ) (a : Array (Fin N)) (v : Fin N) :=
  let x := label F ell a v
  a.modify v.val (fun _ => x)

@[simp] theorem assign_size (F : LinkForest N) (ell : ℕ) (a : Array (Fin N)) (v : Fin N) :
    (assign F ell a v).size=a.size := by simp [assign]

theorem assign_at (F : LinkForest N) (ell : ℕ) (a : Array (Fin N)) (ha : a.size=N)
    (v u : Fin N) :
    (assign F ell a v)[u.val]! = if v=u then label F ell a v else a[u.val]! := by
  have hu : u.val< a.size := by rw [ha]; exact u.isLt
  rw [getElem!_pos (assign F ell a v) u.val (by simpa using hu),getElem!_pos a u.val hu]
  unfold assign
  dsimp only
  rw [Array.getElem_modify]
  simp only [Fin.ext_iff]

theorem label_correct (F : LinkForest N) (ell : ℕ) (a : Array (Fin N)) (v : Fin N)
    (h : F.len (F.link v)< F.len v → a[(F.link v).val]! = F.threshold (F.link v) ell) :
    label F ell a v=F.threshold v ell := by
  unfold label
  split_ifs with hzero hsmall
  · rcases hzero with hz|hs
    · subst ell
      exact (F.threshold_zero v).symm
    · unfold LinkForest.threshold
      rw [dite_eq_right (by omega : ¬ell≤ F.len v)]
  · exact (F.threshold_eq_self hsmall (by omega)).symm
  · have hv : v≠F.root := by
      intro he
      subst v
      rw [F.len_root] at hzero
      omega
    have hl := F.len_link_lt v hv
    rw [h hl]
    apply F.threshold_unique
    · have hh := F.threshold_spec (v := F.link v) (ell := ell) (by omega)
      exact ⟨F.ancestor_trans hh.1 (F.ancestor_link v),hh.2⟩
    · exact F.threshold_spec (by omega)

theorem fold_correct (F : LinkForest N) (ell : ℕ)
    (xs : List (Fin N)) (a : Array (Fin N)) (ha : a.size=N)
    (hs : xs.Pairwise (fun u v => F.len u≤ F.len v))
    (hpre : ∀ u, u∉xs → a[u.val]! = F.threshold u ell) :
    ∀ u : Fin N,(xs.foldl (assign F ell) a)[u.val]! = F.threshold u ell := by
  induction xs generalizing a with
  | nil => intro u; exact hpre u (by simp)
  | cons v vs ih =>
    obtain ⟨hvs,hss⟩ := List.pairwise_cons.mp hs
    have hv := label_correct F ell a v (fun hl => hpre _ (by
      intro hm
      rcases List.mem_cons.mp hm with he|hm
      · rw [he] at hl; omega
      · have := hvs _ hm; omega))
    rw [List.foldl_cons]
    apply ih _ (by simpa using ha) hss
    intro u hu
    rw [assign_at F ell a ha v u]
    by_cases he : v=u
    · subst u
      simp [hv]
    · rw [ite_eq_right he]
      exact hpre u (by simp [Ne.symm he,hu])

def batch (F : LinkForest N) (M ell : ℕ) : Array (Fin N) :=
  (order F.len M).foldl (assign F ell) (Array.replicate N F.root)

theorem batch_correct (F : LinkForest N) (M ell : ℕ) (hf : ∀ v,F.len v≤ M)
    (v : Fin N) : (batch F M ell)[v.val]! = F.threshold v ell := by
  unfold batch
  exact fold_correct F ell _ _ (by simp) (order_sorted _ _) (fun u hu =>
    False.elim (hu (order_mem _ _ hf u))) v

#print axioms order_length
#print axioms batch_correct
end AssemblyP1.CleanSuffixBatch
