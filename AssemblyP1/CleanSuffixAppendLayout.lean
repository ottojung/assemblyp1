import AssemblyP1.CleanSuffixIntervalTransport

/-! The exact state layout of an append, expressed by finite state IDs,
stored lengths and link updates. The two cases differ only by an optional
clone. The concrete proof supplies this layout from extendA/step. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixAppendLayout
open CleanSuffixEndpos CleanSuffixClassSplit CleanSuffixPotential
open CleanSuffixStopSemantics CleanSuffixClassCoverage CleanSuffixLinkThreshold
open CleanSuffixPartitionTransport CleanSuffixIntervalTransport
variable {M P : ℕ} {F : LinkForest M} {T : LinkForest P}
variable {ls : Fin M → Word} {lt : Fin P → Word} {xs z : Word} {c : Fin 4}
variable {q : Fin M} {emb : Fin M → Fin P} {cur : Fin P} {cl : Option (Fin P)}

/-- Structural layout only: no new substring or transition semantics
are assumed. Labels of existing states remain unchanged. -/
structure Layout (F : LinkForest M) (T : LinkForest P)
    (ls : Fin M → Word) (lt : Fin P → Word)
    (xs z : Word) (c : Fin 4) (q : Fin M)
    (emb : Fin M → Fin P) (cur : Fin P) (cl : Option (Fin P)) : Prop where
  inj : Function.Injective emb
  root : emb F.root = T.root
  old_label : ∀ v, lt (emb v)=ls v
  old_len : ∀ v, T.len (emb v)=F.len v
  old_link : ∀ v, T.link (emb v)=
    if v=q then cl.getD (emb (F.link v)) else emb (F.link v)
  cur_label : lt cur=xs++[c]
  cur_len : T.len cur=(xs++[c]).length
  cur_link : T.link cur=cl.getD (emb q)
  cur_fresh : ∀ v, cur≠emb v
  clone_label : ∀ j, cl=some j → lt j=z
  clone_len : ∀ j, cl=some j → T.len j=z.length
  clone_link : ∀ j, cl=some j → T.link j=emb (F.link q)
  clone_fresh : ∀ j, cl=some j → (∀ v, j≠emb v) ∧ j≠cur
  clone_split : ∀ j, cl=some j → z.length<(ls q).length
  direct : cl=none → ls q=z
  cover : ∀ v, v=cur ∨ (∃ u,emb u=v) ∨ cl=some v

variable (A : Layout F T ls lt xs z c q emb cur cl)
include A

theorem old_root_iff (v : Fin M) : emb v=T.root ↔ v=F.root := by
  rw [←A.root]
  exact A.inj.eq_iff

theorem cur_ne_root : cur≠T.root := A.root ▸ A.cur_fresh F.root

theorem clone_ne_root (j : Fin P) (hj : cl=some j) : j≠T.root :=
  A.root ▸ (A.clone_fresh j hj).1 F.root

theorem len_label (H : CompleteClasses F ls xs) :
    ∀ v,(lt v).length=T.len v := by
  intro v
  rcases A.cover v with rfl|⟨u,rfl⟩|hc
  · rw [A.cur_label,A.cur_len]
  · rw [A.old_label,A.old_len,H.index.longest_length]
  · rw [A.clone_label v hc,A.clone_len v hc]

theorem old_link_unchanged (v : Fin M) (h : v≠q ∨ cl=none) :
    T.link (emb v)=emb (F.link v) := by
  rw [A.old_link]
  rcases h with h|h
  · simp [h]
  · simp [h]

theorem link_label_suffix (H : CompleteClasses F ls xs)
    (hz : RepeatedSuffix xs c z) (hq : Rep F ls q z) :
    ∀ v, lt (T.link v) <:+ lt v := by
  intro v
  rcases A.cover v with rfl|⟨u,rfl⟩|hc
  · rw [A.cur_link,A.cur_label]
    cases hcl : cl with
    | none =>
      rw [Option.getD_none,A.old_label,A.direct hcl]
      exact (fresh_iff_suffix _ _ _).mp hz.fresh
    | some j =>
      rw [Option.getD_some,A.clone_label j hcl]
      exact (fresh_iff_suffix _ _ _).mp hz.fresh
  · rw [A.old_label]
    by_cases he : u=q
    · subst u
      cases hcl : cl with
      | none =>
        rw [old_link_unchanged A q (Or.inr hcl),A.old_label]
        exact H.index.longest_link_suffix q
      | some j =>
        rw [A.old_link,ite_eq_left rfl,hcl,Option.getD_some,A.clone_label j hcl]
        exact hq.1
    · rw [old_link_unchanged A u (Or.inl he),A.old_label]
      exact H.index.longest_link_suffix u
  · rw [A.clone_link v hc,A.old_label,A.clone_label v hc]
    have hqroot : q≠F.root := by
      intro he
      have h := A.clone_split v hc
      rw [H.index.longest_length,he,F.len_root] at h
      omega
    apply List.suffix_of_suffix_length_le (H.index.longest_link_suffix q) hq.1
    rw [H.index.longest_length]
    exact (hq.2.2 hqroot).le

/-- All new intervals agree exactly with the new end-position classes. -/
theorem rep_class (H : CompleteClasses F ls xs)
    (hz : RepeatedSuffix xs c z) (hq : Rep F ls q z) :
    ∀ v w, Rep T lt v w ↔ EndposEq (xs++[c]) w (lt v) := by
  intro v w
  rcases A.cover v with rfl|⟨u,rfl⟩|hc
  · have hlink : T.len (T.link v)=z.length := by
      rw [A.cur_link]
      cases hcl : cl with
      | none =>
        rw [Option.getD_none,A.old_len,←H.index.longest_length,A.direct hcl]
      | some j => rw [Option.getD_some,A.clone_len j hcl]
    exact rep_current hz A.cur_label A.cur_len hlink (cur_ne_root A) w
  · by_cases he : u=q
    · subst u
      cases hcl : cl with
      | none =>
        have hlink : T.len (T.link (emb q))=F.len (F.link q) := by
          rw [old_link_unchanged A q (Or.inr hcl),A.old_len]
        rw [rep_unchanged (A.old_label q) (A.old_len q) hlink (old_root_iff A q),A.old_label]
        exact (direct_class H hz (A.direct hcl) w).symm
      | some j =>
        have hlink : T.len (T.link (emb q))=z.length := by
          rw [A.old_link,ite_eq_left rfl,hcl,Option.getD_some,A.clone_len j hcl]
        have hroot : emb q≠T.root := by
          intro h
          have he := (old_root_iff A q).mp h
          have hh := A.clone_split j hcl
          rw [H.index.longest_length,he,F.len_root] at hh
          omega
        rw [rep_long_portion H hq (A.clone_split j hcl) (A.old_label q)
          (A.old_len q) hlink hroot,A.old_label]
        exact (split_old_class H hz hq (A.clone_split j hcl) w).symm
    · have hlink : T.len (T.link (emb u))=F.len (F.link u) := by
        rw [old_link_unchanged A u (Or.inl he),A.old_len]
      rw [rep_unchanged (A.old_label u) (A.old_len u) hlink (old_root_iff A u),A.old_label]
      exact (other_class H hz hq he w).symm
  · have hlink : T.len (T.link v)=F.len (F.link q) := by
      rw [A.clone_link v hc,A.old_len]
    have hqroot : q≠F.root := by
      intro he
      have hh := A.clone_split v hc
      rw [H.index.longest_length,he,F.len_root] at hh
      omega
    rw [rep_short_portion H hq (A.clone_label v hc) (A.clone_len v hc)
      hlink hqroot (clone_ne_root A v hc),A.clone_label v hc]
    exact (clone_class H hz hq w).symm

theorem distinct_classes (H : CompleteClasses F ls xs)
    (hz : RepeatedSuffix xs c z) (hq : Rep F ls q z) :
    ∀ v u,EndposEq (xs++[c]) (lt v) (lt u) → v=u := by
  intro v u he
  rcases A.cover v with rfl|⟨a,rfl⟩|hv
  · rcases A.cover u with rfl|⟨b,rfl⟩|hu
    · rfl
    · rw [A.cur_label,A.old_label] at he
      exact False.elim (current_old_distinct (c:=c) H b he)
    · rw [A.cur_label,A.clone_label u hu] at he
      exact False.elim (current_clone_distinct hz he)
  · rcases A.cover u with rfl|⟨b,rfl⟩|hu
    · rw [A.old_label,A.cur_label] at he
      exact False.elim (current_old_distinct (c:=c) H a (endposEq_symm he))
    · rw [A.old_label,A.old_label] at he
      exact congrArg emb (old_labels_distinct H he)
    · rw [A.old_label,A.clone_label u hu] at he
      exact False.elim (clone_old_distinct H hq hz (A.clone_split u hu) he)
  · rcases A.cover u with rfl|⟨b,rfl⟩|hu
    · rw [A.clone_label v hv,A.cur_label] at he
      exact False.elim (current_clone_distinct hz (endposEq_symm he))
    · rw [A.clone_label v hv,A.old_label] at he
      exact False.elim (clone_old_distinct H hq hz (A.clone_split v hv) (endposEq_symm he))
    · exact Option.some.inj (hv.symm.trans hu)

theorem new_index (H : CompleteClasses F ls xs)
    (hz : RepeatedSuffix xs c z) (hq : Rep F ls q z) :
    IsSubstringIndex T lt :=
  index_of_intervals (len_label A H) (link_label_suffix A H hz hq)
    (rep_class A H hz hq) (distinct_classes A H hz hq)

theorem new_seen (H : CompleteClasses F ls xs) (hz : RepeatedSuffix xs c z) :
    ∀ v, Seen (xs++[c]) (lt v) := by
  intro v
  rcases A.cover v with rfl|⟨u,rfl⟩|hc
  · rw [A.cur_label,seen_append_iff]
    exact Or.inr ((fresh_iff_suffix _ _ _).mpr (List.suffix_refl _))
  · rw [A.old_label,seen_append_iff]
    exact Or.inl (H.seen u)
  · rw [A.clone_label v hc,seen_append_iff]
    exact Or.inl hz.seen

/-- Exact new class characterization in the form required by StrongInv. -/
theorem new_classRep (H : CompleteClasses F ls xs)
    (hz : RepeatedSuffix xs c z) (hq : Rep F ls q z) :
    ∀ v w, Rep T lt v w ↔
      w <:+ lt v ∧ w.length≤T.len v ∧ EndposEq (xs++[c]) w (lt v) := by
  intro v w
  exact ⟨fun hr => ⟨hr.1,hr.2.1,(rep_class A H hz hq v w).mp hr⟩,
    fun hr => (rep_class A H hz hq v w).mpr hr.2.2⟩

theorem old_prefix_rep (H : CompleteClasses F ls xs)
    (hz : RepeatedSuffix xs c z) (hq : Rep F ls q z)
    (u : Fin M) (w : Word) (hw : Rep F ls u w) (hfull : w.length=F.len u) :
    Rep T lt (emb u) w := by
  apply (rep_class A H hz hq _ _).mpr
  rw [A.old_label]
  cases hcl : cl with
  | none =>
    by_cases he : u=q
    · subst u
      exact (direct_class H hz (A.direct hcl) w).mpr hw
    · exact (other_class H hz hq he w).mpr hw
  | some j => exact old_prefix_survives H hq (A.clone_split j hcl) hz w hw hfull

#print axioms rep_class
#print axioms distinct_classes
#print axioms new_index
#print axioms new_classRep
#print axioms old_prefix_rep
end AssemblyP1.CleanSuffixAppendLayout
