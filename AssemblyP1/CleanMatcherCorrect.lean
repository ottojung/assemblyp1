import AssemblyP1.CleanTrieLanguage
import AssemblyP1.CleanDictionaryMatcher

/-! End-to-end correctness of the actual matcher, including trie building,
breadth-first flattening, materialized AC rows and the single-pass scan.
Only the input's uniform read length is required. -/
namespace AssemblyP1.CleanMatcherCorrect
open CleanFixedTrie CleanTrieFlatten CleanACBuild CleanACStream CleanACSemantics
open CleanTrieContract CleanTrieLanguage CleanDictionaryMatcher

theorem terminalContract (xs : List (Block × List Letter)) (L : ℕ)
    (hx : xs≠[]) (hL : ∀ x∈xs,x.2.length=L) :
    TerminalContract (nodeCount (build xs).root) L
      (Lang (build xs).root) (path (trace (build xs).root))
      (lookup (build xs).root) (flatTerminal (build xs).root) := by
  exact ⟨lang_build_cap xs L hL,lookup_build_terminal xs L hL,
    flatTerminal_eq (build xs).root (nonempty_build xs hx)⟩

theorem fromDictionary_rows (d : Dictionary) :
    (fromDictionary d).rows=buildRows (flatNodes d.root) (nodeCount d.root) := by
  unfold fromDictionary flatNodes
  simp [flatten_count]

theorem fromDictionary_terminals (d : Dictionary) :
    (fromDictionary d).terminal=flatTerminal d.root := rfl

theorem matcher_correct (xs : List (Block × List Letter)) (L : ℕ)
    (hL : ∀ x∈xs,x.2.length=L)
    (text : List Letter) (i : ℕ) (hi : i< text.length) (v : Entry) :
    (run (fromDictionary (build xs)) text)[i]! = some v ↔
      ∃ w,lookup (build xs).root w=some v ∧ w <:+ text.take (i+1) := by
  by_cases hx : xs=[]
  · subst xs
    have hnone : (text.map (fun _ => (none : Option Entry)))[i]! = none := by
      rw [getElem!_pos _ i (by simpa using hi)]
      simp
    change (text.map (fun _ => (none : Option Entry)))[i]! = some v ↔ _
    rw [hnone]
    simp [build]
  · have hr := nonempty_build xs hx
    have hrows : (fromDictionary (build xs)).rows.isEmpty=false := by
      rw [fromDictionary_rows]
      have h : 0< nodeCount (build xs).root := hr
      cases he : (buildRows (flatNodes (build xs).root) (nodeCount (build xs).root)).isEmpty with
      | false => rfl
      | true =>
        have hzero := Array.isEmpty_iff_size_eq_zero.mp he
        rw [buildRows_size] at hzero
        omega
    unfold run
    simp only [hrows,Bool.false_eq_true,ite_false]
    rw [fromDictionary_rows,fromDictionary_terminals]
    exact reports_match (trieContract _ hr) (lookup (build xs).root)
      (flatTerminal (build xs).root) (terminalContract xs L hx hL) text i hi v

theorem run_length (m : Matcher) (text : List Letter) :
    (run m text).length=text.length := by
  unfold run
  split
  · simp
  · rw [matchesFrom_eq]
    simp

/-- A direct substring oracle yields the same payload as the matcher.
The oracle is only a specification and is not executed in the scan. -/
theorem match_at (xs : List (Block × List Letter)) (L : ℕ)
    (hL : ∀ x∈xs,x.2.length=L)
    (text : List Letter) (i : ℕ) (hi : i< text.length) :
    (run (fromDictionary (build xs)) text)[i]! =
      if L≤ i+1 then lookup (build xs).root ((text.take (i+1)).drop (i+1-L)) else none := by
  have hlen : (text.take (i+1)).length=i+1 := by
    simp [List.length_take,Nat.min_eq_left (by omega : i+1≤ text.length)]
  have hspec (v : Entry) := matcher_correct xs L hL text i hi v
  by_cases hl : L≤ i+1
  · rw [ite_eq_left hl]
    cases he : lookup (build xs).root ((text.take (i+1)).drop (i+1-L)) with
    | some v =>
      apply (hspec v).mpr
      exact ⟨_,he,List.drop_suffix _ _⟩
    | none =>
      cases hr : (run (fromDictionary (build xs)) text)[i]! with
      | none => rfl
      | some v =>
        obtain ⟨w,hw,hs⟩ := (hspec v).mp hr
        have hwlen := (lookup_build_terminal xs L hL w v hw).2
        have heq := (List.suffix_iff_eq_drop.mp hs)
        rw [hlen,hwlen] at heq
        rw [heq,he] at hw
        contradiction
  · rw [ite_eq_right hl]
    cases hr : (run (fromDictionary (build xs)) text)[i]! with
    | none => rfl
    | some v =>
      obtain ⟨w,hw,hs⟩ := (hspec v).mp hr
      have hwlen := (lookup_build_terminal xs L hL w v hw).2
      have hle := hs.length_le
      omega

#print axioms terminalContract
#print axioms matcher_correct
#print axioms match_at
end AssemblyP1.CleanMatcherCorrect
