import Mathlib.Tactic

/-! The local semantic invariants behind Aho–Corasick on a fixed alphabet.
The transition table can be constructed breadth-first: direct trie edges,
failure of a child via its parent's failure, and missing transitions via
failure. The lemmas below check these rules without enumerating strings. -/
namespace AssemblyP1.CleanACSemantics

variable {A : Type}

def PrefixClosed (P : List A → Prop) : Prop :=
  ∀ u v, P (u++v) → P u

def Longest (P : List A → Prop) (t s : List A) : Prop :=
  P s ∧ s <:+ t ∧ ∀ w, P w → w <:+ t → w.length ≤ s.length

def Failure (P : List A → Prop) (p f : List A) : Prop :=
  P f ∧ f <:+ p ∧ f.length < p.length ∧
    ∀ w, P w → w <:+ p → w.length < p.length → w.length ≤ f.length

theorem extend_suffix {u v : List A} (h : u <:+ v) (a : A) :
    u++[a] <:+ v++[a] :=
  List.suffix_concat_iff.mpr (Or.inr ⟨u,rfl,h⟩)

theorem longest_unique (P : List A → Prop) (t s u : List A)
    (hs : Longest P t s) (hu : Longest P t u) : s=u := by
  have h1 := hs.2.2 u hu.1 hu.2.1
  have h2 := hu.2.2 s hs.1 hs.2.1
  exact (List.suffix_of_suffix_length_le hs.2.1 hu.2.1 h2).eq_of_length (by omega)

/-- The longest trie-prefix suffix is sufficient state for the next
character, regardless of the entire earlier text. -/
theorem extend_longest (P : List A → Prop) (hP : PrefixClosed P)
    (t s u : List A) (a : A) (hs : Longest P t s)
    (hu : Longest P (s++[a]) u) : Longest P (t++[a]) u := by
  refine ⟨hu.1,hu.2.1.trans (extend_suffix hs.2.1 a),?_⟩
  intro w hw hwt
  apply hu.2.2 w hw
  rcases List.suffix_concat_iff.mp hwt with h|⟨v,rfl,hv⟩
  · rw [h]
    exact List.nil_suffix
  · have hvP := hP v [a] hw
    have hvlen := hs.2.2 v hvP hv
    exact extend_suffix (List.suffix_of_suffix_length_le hv hs.2.1 hvlen) a

theorem direct_longest (P : List A → Prop) (p : List A) (a : A)
    (hp : P (p++[a])) : Longest P (p++[a]) (p++[a]) :=
  ⟨hp,List.suffix_refl _,fun _ _ h => h.length_le⟩

theorem root_missing (P : List A → Prop) (hroot : P []) (a : A)
    (ha : ¬P [a]) : Longest P [a] [] := by
  refine ⟨hroot,List.nil_suffix,?_⟩
  intro w hw hs
  rcases (List.suffix_concat_iff (l₂ := [])).mp hs with rfl|⟨v,rfl,hv⟩
  · simp
  · have h := List.suffix_nil.mp hv
    subst v
    exact False.elim (ha hw)

/-- Missing transition: the proper-suffix failure state is sufficient. -/
theorem missing_transition (P : List A → Prop) (hP : PrefixClosed P)
    (p f u : List A) (a : A) (hf : Failure P p f) (ha : ¬P (p++[a]))
    (hu : Longest P (f++[a]) u) : Longest P (p++[a]) u := by
  refine ⟨hu.1,hu.2.1.trans (extend_suffix hf.2.1 a),?_⟩
  intro w hw hwt
  apply hu.2.2 w hw
  rcases List.suffix_concat_iff.mp hwt with rfl|⟨v,rfl,hv⟩
  · exact List.nil_suffix
  · have hvP := hP v [a] hw
    have hvlt : v.length<p.length := by
      by_contra! hn
      have he := hv.eq_of_length_le hn
      subst v
      exact ha hw
    have hvlen := hf.2.2.2 v hvP hv hvlt
    exact extend_suffix (List.suffix_of_suffix_length_le hv hf.2.1 hvlen) a

/-- Every depth-one node has root as its failure state. -/
theorem failure_root_child (P : List A → Prop) (hroot : P []) (a : A) :
    Failure P [a] [] := by
  refine ⟨hroot,List.nil_suffix,by simp,?_⟩
  intro w _ _ h
  simpa using (show w.length=0 by simpa using h)

/-- Breadth-first failure construction for a child of a non-root node.
A lookup of the already constructed transition of the parent's failure
state computes the child's proper-prefix suffix. -/
theorem child_failure (P : List A → Prop) (hP : PrefixClosed P)
    (p f u : List A) (a : A) (hf : Failure P p f)
    (hu : Longest P (f++[a]) u) : Failure P (p++[a]) u := by
  refine ⟨hu.1,hu.2.1.trans (extend_suffix hf.2.1 a),?_,?_⟩
  · have hlen := hu.2.1.length_le
    have hlt := hf.2.2.1
    simp only [List.length_append,List.length_singleton] at *
    omega
  · intro w hw hwt hlt
    apply hu.2.2 w hw
    rcases List.suffix_concat_iff.mp hwt with rfl|⟨v,rfl,hv⟩
    · exact List.nil_suffix
    · have hvP := hP v [a] hw
      have hvlt : v.length<p.length := by simpa using hlt
      exact extend_suffix (List.suffix_of_suffix_length_le hv hf.2.1
        (hf.2.2.2 v hvP hv hvlt)) a

/-- Semantic table scan using constant-time transitions on indexed states. -/
structure Table (A : Type) where
  states : ℕ
  root : Fin states
  label : Fin states → List A
  next : Fin states → A → Fin states

def Table.scan (T : Table A) (s : Fin T.states) (text : List A) : Fin T.states :=
  text.foldl T.next s

def Table.Valid (T : Table A) (P : List A → Prop) : Prop :=
  T.label T.root=[] ∧ P [] ∧ PrefixClosed P ∧
  ∀ s a, P (T.label s) → Longest P (T.label s++[a]) (T.label (T.next s a))

theorem scan_longest (T : Table A) (P : List A → Prop) (hT : T.Valid P)
    (s : Fin T.states) (t : List A) (hs : Longest P t (T.label s)) (text : List A) :
    Longest P (t++text) (T.label (T.scan s text)) := by
  induction text generalizing s t with
  | nil => simpa [Table.scan] using hs
  | cons a text ih =>
    have hnext := extend_longest P hT.2.2.1 t (T.label s) (T.label (T.next s a))
      a hs (hT.2.2.2 s a hs.1)
    have h := ih (T.next s a) (t++[a]) hnext
    simpa [Table.scan,List.append_assoc] using h

theorem scan_root_longest (T : Table A) (P : List A → Prop) (hT : T.Valid P)
    (text : List A) : Longest P text (T.label (T.scan T.root text)) := by
  have h : Longest P [] (T.label T.root) := by
    rw [hT.1]
    exact ⟨hT.2.1,List.nil_suffix,fun w _ h => h.length_le⟩
  simpa using scan_longest T P hT T.root [] h text

/-- Equal-length patterns: at most one terminal matches at a given end
position, so no variable-size output list is needed. -/
theorem equal_length_match (T : Table A) (P : List A → Prop) (hT : T.Valid P)
    (L : ℕ) (hcap : ∀ s,P s → s.length≤L)
    (text w : List A) (hw : P w) (hlen : w.length=L) :
    w <:+ text ↔ T.label (T.scan T.root text)=w := by
  have h := scan_root_longest T P hT text
  constructor
  · intro hs
    have hle := h.2.2 w hw hs
    have hhi := hcap _ h.1
    have hlen' : (T.label (T.scan T.root text)).length=w.length := by omega
    exact (List.suffix_of_suffix_length_le h.2.1 hs (by omega)).eq_of_length hlen'
  · intro he
    rw [←he]
    exact h.2.1

#print axioms extend_longest
#print axioms missing_transition
#print axioms child_failure
#print axioms equal_length_match
end AssemblyP1.CleanACSemantics
