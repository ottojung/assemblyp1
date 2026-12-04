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

#print axioms triple_length_bound
#print axioms long_repeats_not_interleaved
#print axioms triple_missing_bridge_contradiction
#print axioms cannot_miss_full_coverage_interval
#print axioms overlap_vertex_count_le_two

end AssemblyP1.HistoricalFeasibilityIngredients
