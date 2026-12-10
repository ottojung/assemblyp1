import AssemblyP1.CleanStackSpelling
import AssemblyP1.CleanDenseAdjacency
import AssemblyP1.CleanCandidateKeyTransfer

/-! Dense Euler reconstruction. The residual traversal and certificate
operate on integer IDs, while the output is a concrete symbol array.
All obligations other than completeness of the actual Euler run are
separate and explicit. -/
namespace AssemblyP1.CleanDenseSpelling
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open PopulationReduction CleanAllLengthsStructure CleanStackEuler CleanStackSpelling
open CleanCandidateKeys CleanCandidateKeyTransfer
variable {m E L : ℕ}

theorem trail_map (g : EGraph m E) (word : Fin E → DNARead L)
    (vert : Fin m → DNARead (L-1))
    (ht : ∀ e,winPrefix (word e)=vert (g.tail e))
    (hh : ∀ e,winSuffix (word e)=vert (g.head e))
    {T : List (Fin E)} {s t : Fin m} (h : TrailEnds g.tail g.head T s t) :
    TrailEnds winPrefix winSuffix (T.map word) (vert s) (vert t) := by
  induction h with
  | nil s => exact TrailEnds.nil _
  | cons e T s t he hT ih =>
    exact TrailEnds.cons _ _ _ _ ((ht e).trans (congrArg vert he)) (by rwa [hh])

theorem use_map_inj (word : Fin E → DNARead L) (hi : Function.Injective word)
    (T : List (Fin E)) (e : Fin E) :
    edgeUse (T.map word) (word e)=edgeUse T e := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    simp only [List.map_cons,edgeUse_cons,ih]
    by_cases h : a=e
    · simp [h]
    · have hne : word a≠word e := fun hw => h (hi hw)
      simp [h,hne]

theorem use_map_missing (word : Fin E → DNARead L) (T : List (Fin E)) (w : DNARead L)
    (hw : ∀ e,word e≠w) : edgeUse (T.map word) w=0 := by
  induction T with
  | nil => rfl
  | cons e T ih => simp [edgeUse_cons,ih,hw e]

/-- The concrete run is started at the tail of edge zero. Positive
weights and weak connectivity guarantee this is an incident vertex. -/
def denseTour (g : EGraph m E) (hE : 0< E) : List (Fin E) :=
  (run g (init g (g.tail ⟨0,hE⟩)) (2*total g+1)).outRev

def RunValid : Prop :=
  ∀ (m E : ℕ) (g : EGraph m E) (hE : 0< E),
    (∀ e,0< g.mult e) →
    CircBalanced g.tail g.head g.mult →
    WeakConn g.tail g.head Finset.univ →
    checkTour g (denseTour g hE) (g.tail ⟨0,hE⟩)=true

/-- Runtime checker remains useful as a defensive guard. -/
def realizeDense (g : EGraph m E) (word : Fin E → DNARead L) : DNAGenome :=
  if hE : 0< E then
    let T := denseTour g hE
    if checkTour g T (g.tail ⟨0,hE⟩) then spell L (T.map word)
    else CleanStatisticalTheorem.fallback L
  else CleanStatisticalTheorem.fallback L

theorem checkTour_length (g : EGraph m E) (T : List (Fin E)) (s : Fin m)
    (h : checkTour g T s=true) : T.length=total g := by
  unfold checkTour at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  exact h.1.2

theorem realizeDense_correct (g : EGraph m E) (word : Fin E → DNARead L)
    (vert : Fin m → DNARead (L-1)) (hL : 0< L) (hE : 0< E)
    (hpos : 0< total g)
    (ht : ∀ e,winPrefix (word e)=vert (g.tail e))
    (hh : ∀ e,winSuffix (word e)=vert (g.head e))
    (hi : Function.Injective word)
    (hck : checkTour g (denseTour g hE) (g.tail ⟨0,hE⟩)=true) :
    (realizeDense g word).len=total g ∧
    (∀ e,readCount (realizeDense g word) L (word e)=g.mult e) ∧
    ∀ w,(∀ e,word e≠w) → readCount (realizeDense g word) L w=0 := by
  unfold realizeDense
  rw [dite_eq_left hE]
  dsimp only
  rw [ite_eq_left hck]
  obtain ⟨hu,htrail⟩ := checkTour_sound _ _ _ hck
  have hlen := checkTour_length _ _ _ hck
  have hs := spell_correct L hL ((denseTour g hE).map word)
    (by rw [List.length_map,hlen]; exact hpos) _
    (trail_map g word vert ht hh htrail)
  refine ⟨by rw [hs.1,List.length_map,hlen],?_,?_⟩
  · intro e
    rw [hs.2,use_map_inj word hi,hu]
  · intro w hw
    rw [hs.2,use_map_missing word _ w hw]

theorem key_of_counts (D S : DNAGenome) (L : ℕ) (hlen : D.len=S.len)
    (hc : readCount D L=readCount S L) : key L D=key L S := by
  unfold key
  rw [Prod.mk.injEq]
  exact ⟨hlen,(KnownLengthIdentifiability.law_eq_iff_count_eq S D L hlen).mpr hc⟩

#print axioms realizeDense_correct
#print axioms key_of_counts
end AssemblyP1.CleanDenseSpelling
