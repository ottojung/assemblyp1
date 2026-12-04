import AssemblyP1.HistoricalSharedEndpoint

/-! Local consequences of literal historical bridging used in the
observed-support feasibility argument. The graph contraction and
omitted-excursion argument are separate obligations. -/

namespace AssemblyP1.HistoricalFeasibilityIngredients

open SourceFaithfulIs HistoricalCovers HistoricalSharedEndpoint

variable {α : Type*} [DecidableEq α]

/-- A three-occurrence substring long enough to be unbridgeable is excluded,
without a maximality hypothesis. -/
theorem triple_length_bound (S : Genome α) (L : ℕ) (W : Finset (Fin L → α))
    (hf : Feasible S L W) (e : Fin S.len) (a b c : Fin S.len)
    (ht : IsTripleOccurrence S e.val a b c) : e.val + 2 ≤ L :=
  bridgesCopy_length (hf.2.1 e a b c ht).1

/-- Two sufficiently long maximal repeats cannot interleave, including
the shared-middle endpoint case. -/
theorem long_repeats_not_interleaved (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hf : Feasible S L W)
    (e f : Fin S.len) (a b c d : Fin S.len)
    (he : S.IsRepeat e.val a b) (hg : S.IsRepeat f.val c d)
    (hle : L < e.val + 2) (hlf : L < f.val + 2) :
    ¬ InterleavedShared S a b c d := by
  intro hi
  rcases hf.2.2 e f a b c d he hg hi with h | h | h | h
  · exact (Nat.not_le_of_lt hle) (bridgesCopy_length h)
  · exact (Nat.not_le_of_lt hle) (bridgesCopy_length h)
  · exact (Nat.not_le_of_lt hlf) (bridgesCopy_length h)
  · exact (Nat.not_le_of_lt hlf) (bridgesCopy_length h)

/-- If all matching starts within the possible backward bridging interval
of the middle copy of a triple are absent, the historical predicate fails.
The offset formulation works across the circular origin. -/
theorem triple_missing_bridge_contradiction (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hf : Feasible S L W)
    (e : Fin S.len) (a b c : Fin S.len)
    (ht : IsTripleOccurrence S e.val a b c)
    (hmissing : ∀ r : Fin S.len, ∀ j : ℕ,
      1 ≤ j → j + e.val < L →
      (r.val + j) % S.len = b.val →
      r ∉ MatchStarts S L W) : False := by
  obtain ⟨r, hr, j, hj, heq⟩ := (hf.2.1 e a b c ht).2.1
  apply hmissing r (j.val + 1) (by omega) (by omega) ?_ hr
  simpa [Nat.add_assoc] using heq

/-- Historical coverage rules out a consecutive run of at least L-1
unmatched starts. This is the circular gap estimate in the paper. -/
theorem cannot_miss_full_coverage_interval (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hf : Feasible S L W)
    (t : Fin S.len) (h : ℕ) (hlarge : L - 1 ≤ h)
    (hmissing : ∀ j : ℕ, j < h →
      (⟨(t.val + j) % S.len, Nat.mod_lt _ S.len_pos⟩ : Fin S.len)
        ∉ MatchStarts S L W) : False := by
  obtain ⟨d, hd⟩ := hf.1 t
  exact hmissing d.val (by omega) hd

/-- Every (L-1)-window has at most two occurrences under the literal
historical predicate. This is the vertex-throughput bound needed before
contracting the doubled-edge paths. -/
theorem overlap_vertex_count_le_two (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hf : Feasible S L W)
    (hL : 2 ≤ L) (hLS : L ≤ S.len) (w : Fin (L-1) → α) :
    (Finset.univ.filter (fun t : Fin S.len => S.window (L-1) t = w)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  have hwa : S.window (L-1) a = w := (Finset.mem_filter.mp ha).2
  have hwb : S.window (L-1) b = w := (Finset.mem_filter.mp hb).2
  have hwc : S.window (L-1) c = w := (Finset.mem_filter.mp hc).2
  let e : Fin S.len := ⟨L-1, by omega⟩
  have ht : IsTripleOccurrence S e.val a b c := by
    refine ⟨by dsimp [e]; omega, e.isLt, hab, hac, hbc, ?_, ?_, ?_⟩
    · intro d
      exact congrFun (hwa.trans hwb.symm) d
    · intro d
      exact congrFun (hwa.trans hwc.symm) d
    · intro d
      exact congrFun (hwb.trans hwc.symm) d
  have hbound := triple_length_bound S L W hf e a b c ht
  dsimp [e] at hbound
  omega

def advance (S : Genome α) (t : Fin S.len) (k : ℕ) : Fin S.len :=
  ⟨(t.val+k)%S.len,Nat.mod_lt _ S.len_pos⟩

omit [DecidableEq α] in
theorem advance_add (S : Genome α) (t : Fin S.len) (j k : ℕ) :
    advance S (advance S t j) k = advance S t (j+k) := by
  apply Fin.ext
  simp only [advance]
  rw [Nat.mod_add_mod,Nat.add_assoc]

omit [DecidableEq α] in
theorem advance_zero (S : Genome α) (t : Fin S.len) : advance S t 0 = t := by
  apply Fin.ext
  simp [advance,Nat.mod_eq_of_lt t.isLt]

omit [DecidableEq α] in
theorem advance_injective (S : Genome α) (k : ℕ) :
    Function.Injective (fun t => advance S t k) := by
  intro t u he
  have h : t.val+k ≡ u.val+k [MOD S.len] := congrArg Fin.val he
  have h' := Nat.ModEq.add_right_cancel' k h
  apply Fin.ext
  simpa [Nat.ModEq,Nat.mod_eq_of_lt t.isLt,Nat.mod_eq_of_lt u.isLt] using h'

omit [DecidableEq α] in
theorem advance_ne (S : Genome α) (t : Fin S.len) (k : ℕ)
    (hk : k % S.len ≠ 0) : t ≠ advance S t k := by
  intro he
  have h : t.val+0 ≡ t.val+k [MOD S.len] := by
    change (t.val+0)%S.len = (t.val+k)%S.len
    simpa [advance,Nat.mod_eq_of_lt t.isLt] using congrArg Fin.val he
  have h' := Nat.ModEq.add_left_cancel' t.val h
  exact hk (by simpa [Nat.ModEq] using h'.symm)

theorem window_advance (S : Genome α) (t : Fin S.len) (j e : ℕ) (k : Fin e) :
    S.window e (advance S t j) k = S.cycl (t.val+j+k.val) := by
  unfold Genome.window Genome.cycl advance
  congr 1
  apply Fin.ext
  exact Nat.mod_add_mod (t.val+j) S.len k.val

/-- Two overlapping occurrences of a repeated word produce a literal
triple on the overlap, unless the three cyclic starts coincide. -/
theorem overlapping_pair_triple (S : Genome α) (t : Fin S.len) (d e : ℕ)
    (hd : 0 < d) (hdG : d < S.len) (h2d : 2*d ≠ S.len)
    (he : 0 < e) (heG : e < S.len)
    (hAgree : S.Agree (d+e) t (advance S t d)) :
    IsTripleOccurrence S e t (advance S t d) (advance S t (2*d)) := by
  have hdmod : d % S.len ≠ 0 := by rw [Nat.mod_eq_of_lt hdG]; omega
  have h2mod : (2*d)%S.len ≠ 0 := by
    by_cases hlt : 2*d < S.len
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : S.len ≤ 2*d),
        Nat.mod_eq_of_lt (by omega : 2*d-S.len < S.len)]
      omega
  have h1 : S.Agree e t (advance S t d) := by
    intro k
    exact hAgree ⟨k.val,by omega⟩
  have h2 : S.Agree e (advance S t d) (advance S t (2*d)) := by
    intro k
    have h := hAgree ⟨d+k.val,by omega⟩
    rw [window_advance] at h
    change S.cycl (t.val+(d+k.val)) = S.cycl (t.val+d+(d+k.val)) at h
    rw [window_advance,window_advance]
    convert h using 1 <;> congr 1 <;> omega
  refine ⟨he,heG,advance_ne S t d hdmod,advance_ne S t (2*d) h2mod,?_,h1,?_,h2⟩
  · have hne := advance_ne S (advance S t d) d hdmod
    rw [advance_add,show d+d=2*d by omega] at hne
    exact hne
  · intro k
    exact (h1 k).trans (h2 k)

/-- The last (word-level) step of the support-feasibility proof:
an omitted excursion between overlapping repeat copies contradicts
literal historical triple bridging. The noncollision condition is
explicit; the graph argument must discharge it. -/
theorem omitted_repeat_excursion_contradiction (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hf : Feasible S L W)
    (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (t : Fin S.len) (d r : ℕ)
    (hd : 0 < d) (hdG : d < S.len) (hr : r < d) (h2d : 2*d ≠ S.len)
    (hAgree : S.Agree (L-1+r) t (advance S t d))
    (hmissing : ∀ k : ℕ, k < d-r →
      advance S t (r+k) ∉ MatchStarts S L W) : False := by
  have hgap : d-r < L-1 := by
    by_contra! h
    apply cannot_miss_full_coverage_interval S L W hf (advance S t r) (d-r) h
    intro k hk
    change advance S (advance S t r) k ∉ MatchStarts S L W
    rw [advance_add]
    exact hmissing k hk
  let e := L-1-(d-r)
  have he : 0 < e := by dsimp [e]; omega
  have heG : e < S.len := by dsimp [e]; omega
  have hlen : d+e = L-1+r := by dsimp [e]; omega
  have hA : S.Agree (d+e) t (advance S t d) := by rwa [hlen]
  have ht := overlapping_pair_triple S t d e hd hdG h2d he heG hA
  apply triple_missing_bridge_contradiction S L W hf ⟨e,heG⟩ t
    (advance S t d) (advance S t (2*d)) ht
  intro u j hj hjL hjEq
  have hjle : j ≤ d-r := by dsimp [e] at hjL; omega
  have hshift : advance S u j = advance S t d := Fin.ext hjEq
  have hshift' : advance S (advance S t (d-j)) j = advance S t d := by
    rw [advance_add,show d-j+j=d by omega]
  have hu : u = advance S t (d-j) :=
    advance_injective S j (hshift.trans hshift'.symm)
  rw [hu,show d-j=r+(d-r-j) by omega]
  exact hmissing (d-r-j) (by omega)

/-- Maximality excludes the half-circle collision for a repeat whose
length reaches the halfway point. -/
theorem maximal_repeat_not_half_turn (S : Genome α) (t : Fin S.len)
    (d e : ℕ) (hd : 0 < d) (hle : d ≤ e)
    (hrep : S.IsRepeat e t (advance S t d)) :
    2*d ≠ S.len := by
  intro hhalf
  have h := hrep.2.2.2.1 (⟨d-1, by omega⟩ : Fin e)
  rw [window_advance] at h
  change S.cycl (t.val+(d-1)) = S.cycl (t.val+d+(d-1)) at h
  apply hrep.2.2.2.2.1
  unfold Genome.Preceding Genome.cycl advance
  have hmod : ((t.val+d)%S.len + S.len - 1)%S.len =
      (t.val+(d-1))%S.len := by
    have hs : 1 ≤ S.len := by omega
    calc
      _ = ((t.val+d)%S.len + (S.len-1))%S.len := by congr 1; omega
      _ = (t.val+d+(S.len-1))%S.len := Nat.mod_add_mod _ _ _
      _ = (t.val+(d-1)+S.len)%S.len := by congr 1; omega
      _ = _ := Nat.add_mod_right _ _
  have hh : t.val+d+(d-1) = t.val+S.len-1 := by omega
  rw [hh] at h
  refine h.symm.trans (congrArg S.sym ?_)
  exact Fin.ext hmod.symm

/-- The omitted-excursion contradiction for a maximal repeat needs
no explicit noncollision hypothesis. -/
theorem omitted_maximal_repeat_excursion_contradiction (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hf : Feasible S L W)
    (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (t : Fin S.len) (d r : ℕ)
    (hd : 0 < d) (hdG : d < S.len) (hr : r < d)
    (hrep : S.IsRepeat (L-1+r) t (advance S t d))
    (hmissing : ∀ k : ℕ, k < d-r →
      advance S t (r+k) ∉ MatchStarts S L W) : False := by
  have hgap : d-r < L-1 := by
    by_contra! h
    apply cannot_miss_full_coverage_interval S L W hf (advance S t r) (d-r) h
    intro k hk
    change advance S (advance S t r) k ∉ MatchStarts S L W
    rw [advance_add]
    exact hmissing k hk
  have hhalf := maximal_repeat_not_half_turn S t d (L-1+r) hd (by omega) hrep
  exact omitted_repeat_excursion_contradiction S L W hf hL hLS t d r hd hdG hr
    hhalf hrep.2.2.2.1 hmissing

#print axioms maximal_repeat_not_half_turn
#print axioms omitted_maximal_repeat_excursion_contradiction
#print axioms overlapping_pair_triple
#print axioms omitted_repeat_excursion_contradiction

#print axioms triple_length_bound
#print axioms long_repeats_not_interleaved
#print axioms triple_missing_bridge_contradiction
#print axioms cannot_miss_full_coverage_interval
#print axioms overlap_vertex_count_le_two

end AssemblyP1.HistoricalFeasibilityIngredients
