import AssemblyP1.CleanTrieContract
import AssemblyP1.CleanTrieHistogram

/-! The concrete trie contains exactly the prefixes of words inserted
into it, and the terminal payload belongs to a complete inserted word.
The equal-length assumption therefore supplies the full terminal
contract without a separate axiom about trie labels. -/
namespace AssemblyP1.CleanTrieLanguage
open CleanFixedTrie CleanTrieFlatten CleanACBuild CleanTrieContract CleanTrieHistogram
variable {A : Type}

theorem lang_empty (w : List Letter) : ¬Lang (.empty : Trie A) w := by
  simp [Lang,nonempty,nodeCount]

theorem lang_insert (r : Trie A) (v : A) (w u : List Letter) :
    Lang (CleanFixedTrie.insert r v w) u ↔ Lang r u ∨ u <+: w := by
  induction u generalizing r w with
  | nil =>
    cases w with
    | nil => simp [Lang,walk,CleanFixedTrie.insert,setValue,nonempty,nodeCount]
    | cons b w => simp [Lang,walk,CleanFixedTrie.insert,setChild,nonempty,nodeCount]
  | cons a u ih =>
    cases w with
    | nil =>
      simp [Lang,walk,CleanFixedTrie.insert]
    | cons b w =>
      by_cases h : a=b
      · subst b
        change Lang (child (setChild r a (CleanFixedTrie.insert (child r a) v w)) a) u ↔
          Lang (child r a) u ∨ a::u <+: a::w
        rw [child_setChild,ite_eq_left rfl,ih]
        simp
      · have hba : b≠a := Ne.symm h
        change Lang (child (setChild r b (CleanFixedTrie.insert (child r b) v w)) a) u ↔
          Lang (child r a) u ∨ a::u <+: b::w
        rw [child_setChild,ite_eq_right hba]
        simp [h]

theorem lang_add (d : Dictionary) (b : Block) (w u : List Letter) :
    Lang (d.add b w).1.root u ↔ Lang d.root u ∨ u <+: w := by
  unfold Dictionary.add
  split <;> exact lang_insert _ _ _ _

theorem lang_fold (xs : List (Block × List Letter)) (d : Dictionary) (u : List Letter) :
    Lang (foldBuild xs d).root u ↔ Lang d.root u ∨ ∃ x∈xs,u <+: x.2 := by
  induction xs generalizing d with
  | nil => simp [foldBuild]
  | cons x xs ih =>
    change Lang (foldBuild xs (d.add x.1 x.2).1).root u ↔ _
    rw [ih,lang_add]
    simp only [List.mem_cons,exists_eq_or_imp]
    aesop

theorem lang_build (xs : List (Block × List Letter)) (u : List Letter) :
    Lang (build xs).root u ↔ ∃ x∈xs,u <+: x.2 := by
  change Lang (foldBuild xs ⟨.empty,0⟩).root u ↔ _
  rw [lang_fold]
  simp [lang_empty]

theorem lang_build_cap (xs : List (Block × List Letter)) (L : ℕ)
    (hL : ∀ x∈xs,x.2.length=L) (u : List Letter)
    (hu : Lang (build xs).root u) : u.length≤L := by
  obtain ⟨x,hx,hp⟩ := (lang_build xs u).mp hu
  exact hp.length_le.trans (hL x hx).le

theorem lookup_build_terminal (xs : List (Block × List Letter)) (L : ℕ)
    (hL : ∀ x∈xs,x.2.length=L) (w : List Letter) (e : Entry)
    (he : lookup (build xs).root w=some e) :
    Lang (build xs).root w ∧ w.length=L := by
  have hsome : (lookup (build xs).root w).isSome=true := by simp [he]
  obtain ⟨x,hx,hw⟩ := (build_present xs w).mp hsome
  refine ⟨(lang_build xs w).mpr ⟨x,hx,?_⟩,hw ▸ hL x hx⟩
  rw [hw]

theorem nonempty_build (xs : List (Block × List Letter)) (hx : xs≠[]) :
    nonempty (build xs).root := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have h := (lang_build (x::xs) []).mpr ⟨x,List.mem_cons_self,List.nil_prefix⟩
    exact h

#print axioms lang_insert
#print axioms lang_build
#print axioms lookup_build_terminal
#print axioms nonempty_build
end AssemblyP1.CleanTrieLanguage
