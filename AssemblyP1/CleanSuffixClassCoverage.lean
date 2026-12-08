import AssemblyP1.CleanSuffixStopSemantics

/-! Bridges from prefix representation to full substring-class coverage.
These facts are used by the inductive semantics, and do not assume
that the concrete builder has established that semantics. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixClassCoverage
open CleanSuffixEndpos CleanSuffixClassSplit CleanSuffixPotential
open CleanSuffixStopSemantics CleanSuffixLinkThreshold CleanSuffixAppend
variable {M : ℕ}

theorem seen_iff_substring (xs w : Word) : Seen xs w ↔ IsSubstring w xs := by
  constructor
  · rintro ⟨i,hi,p,hp⟩
    refine ⟨p,xs.drop i,?_⟩
    rw [←hp,List.take_append_drop]
  · rintro ⟨p,s,rfl⟩
    refine ⟨(p++w).length,?_,p,?_⟩
    · simp [←List.append_assoc]
    · simp [←List.append_assoc]

/-- Prefix coverage already implies coverage of every substring,
without an additional reachability or totality assumption. -/
theorem seen_rep (F : LinkForest M) (longest : Fin M → Word)
    (I : IsSubstringIndex F longest) (xs : Word) (ends : ℕ → Fin M)
    (hp : ∀ i,i≤xs.length → Rep F longest (ends i) (xs.take i))
    (w : Word) (hw : Seen xs w) : ∃ v, Rep F longest v w := by
  obtain ⟨i,hi,p,hp'⟩ := hw
  have hlen := congrArg List.length hp'
  rw [List.length_take,Nat.min_eq_left hi,List.length_append] at hlen
  have hwlen : w.length ≤ i := by omega
  have h := threshold_rep I (hp i hi) hwlen hi
  have he : (xs.take i).drop (i-w.length)=w := by
    rw [hp',show i-w.length=p.length by omega]
    simp
  rw [he] at h
  exact ⟨_,h⟩

/-- A complete end-position representation assigns distinct classes to
distinct live states, including the root. -/
theorem distinct_longest_classes (F : LinkForest M) (longest : Fin M → Word)
    (I : IsSubstringIndex F longest) (xs : Word)
    (hseen : ∀ v, Seen xs (longest v))
    (hclass : ∀ v w, (w <:+ longest v) → w.length≤F.len v →
      EndposEq xs w (longest v) → Rep F longest v w)
    (v u : Fin M) (he : EndposEq xs (longest v) (longest u)) : v=u := by
  obtain ⟨i,hi⟩ := hseen v
  have hu := (he i).mp hi
  rcases le_total (longest v).length (longest u).length with h|h
  · have hs := suffix_of_common_end hi hu h
    have hr := hclass u (longest v) hs (by rw [←I.longest_length]; exact h) he
    exact I.state_unique v u _ (rep_longest F longest I v) hr
  · have hs := suffix_of_common_end hu hi h
    have hr := hclass v (longest u) hs (by rw [←I.longest_length]; exact h)
      (endposEq_symm he)
    exact I.state_unique v u _ hr (rep_longest F longest I u)

/-- The complete representation identifies end-position equivalence
with equality of state IDs. -/
theorem rep_eq_iff_endpos (F : LinkForest M) (longest : Fin M → Word)
    (I : IsSubstringIndex F longest) (xs : Word)
    (hseen : ∀ v,Seen xs (longest v))
    (hclass : ∀ v w, Rep F longest v w ↔
      w <:+ longest v ∧ w.length≤F.len v ∧ EndposEq xs w (longest v))
    {v u : Fin M} {w z : Word}
    (hw : Rep F longest v w) (hz : Rep F longest u z) :
    v=u ↔ EndposEq xs w z := by
  have hew := ((hclass v w).mp hw).2.2
  have hez := ((hclass u z).mp hz).2.2
  constructor
  · intro h
    subst u
    exact endposEq_trans hew (endposEq_symm hez)
  · intro h
    apply distinct_longest_classes F longest I xs hseen
      (fun v w hs hl he => (hclass v w).mpr ⟨hs,hl,he⟩)
    exact endposEq_trans (endposEq_symm hew) (endposEq_trans h hez)

#print axioms seen_iff_substring
#print axioms seen_rep
#print axioms distinct_longest_classes
#print axioms rep_eq_iff_endpos
end AssemblyP1.CleanSuffixClassCoverage
