import AssemblyP1.HistoricalCovers

/-! The historical source permits a shared middle start in interleaving.
This additive predicate keeps the earlier strictly alternating predicate
unchanged and quantifies over every ordered pair of maximal repeats. -/

namespace AssemblyP1.HistoricalSharedEndpoint

open SourceFaithfulIs HistoricalCovers

variable {α : Type*} [DecidableEq α]

/-- Clockwise distance from a selected origin. -/
def distance (S : Genome α) (a b : Fin S.len) : ℕ :=
  (b.val + S.len - a.val) % S.len

/-- With first repeat starts a,b and second repeat starts c,d, the
source's order is a < c ≤ b < d on the lift starting at a. Since the
bridging condition ranges over all ordered repeats, it includes either
orientation of either repeat and either ordering of the repeat pair. -/
def InterleavedShared (S : Genome α) (a b c d : Fin S.len) : Prop :=
  0 < distance S a c ∧ distance S a c ≤ distance S a b ∧
    distance S a b < distance S a d

instance (S : Genome α) (a b c d : Fin S.len) :
    Decidable (InterleavedShared S a b c d) := by
  unfold InterleavedShared
  infer_instance

/-- Literal matched-string coverage and bridging, consuming only observed
read types, with the source's shared-middle-endpoint convention. -/
def Feasible (S : Genome α) (L : ℕ) (W : Finset (Fin L → α)) : Prop :=
  HistoricalCovers.HistoricalCovers S L W ∧
    (∀ (e : Fin S.len) (a b c : Fin S.len),
      IsTripleOccurrence S e.val a b c →
      IsTripleRepeatAllBridged S L (MatchStarts S L W) e.val a b c) ∧
    (∀ (e f : Fin S.len) (a b c d : Fin S.len),
      S.IsRepeat e.val a b → S.IsRepeat f.val c d →
      InterleavedShared S a b c d →
      IsInterleavedPairBridged S L (MatchStarts S L W) e.val f.val a b c d)

/-- A certificate separating bridgeable repeat lengths from long pairs.
This avoids a huge redundant finite enumeration without weakening the
universally quantified historical predicate. -/
theorem feasible_of_certificates
    (S : Genome α) (L : ℕ) (W : Finset (Fin L → α))
    (hcov : HistoricalCovers.HistoricalCovers S L W)
    (htri : ∀ (e : Fin S.len) (a b c : Fin S.len),
      IsTripleOccurrence S e.val a b c →
      IsTripleRepeatAllBridged S L (MatchStarts S L W) e.val a b c)
    (hshort : ∀ (e : Fin S.len) (a b : Fin S.len),
      S.IsRepeat e.val a b → e.val + 2 ≤ L →
      BridgesRepeat S L (MatchStarts S L W) e.val a b)
    (hlong : ∀ (e f : Fin S.len) (a b c d : Fin S.len),
      S.IsRepeat e.val a b → S.IsRepeat f.val c d →
      L < e.val + 2 → L < f.val + 2 →
      ¬ InterleavedShared S a b c d) :
    Feasible S L W := by
  refine ⟨hcov, htri, ?_⟩
  intro e f a b c d he hf hi
  by_cases h1 : e.val + 2 ≤ L
  · rcases hshort e a b he h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases h2 : f.val + 2 ≤ L
  · rcases hshort f c d hf h2 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  exact False.elim (hlong e f a b c d he hf (Nat.lt_of_not_ge h1)
    (Nat.lt_of_not_ge h2) hi)

end AssemblyP1.HistoricalSharedEndpoint
