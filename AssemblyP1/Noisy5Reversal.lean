import AssemblyP1.Noisy5AdjacentLower
import Mathlib.Data.ZMod.Basic

/-!
# Reversal symmetry of the exactly-5% read law (#506 milestone 3)

Theorem A of `docs/research/x10-wholeread-decoder-506.md` (independently
audited PASS for this theorem on `origin/research/506-s50-wholeaudit-20261213`),
for the repository's circular-genome read model at exactly `epsilon = 1/20`:

  `noisy5Law (revGenome S) L y = noisy5Law S L (revRead y)`

for every circular genome `S`, every read length `L` and every read `y`
(the note states `L ≥ 2`; the identity holds for every `L`, and is proved
here for every `L`, which is the same statement without weakening).

The corollary `eventProb_revGenome_statistic` is Corollary A1 of the note:
a branch whose output depends only on a reversal-invariant statistic has
the same output law under `S` and under `rev S`.  The underlying event
form is `eventProb_revGenome_of_invariant`.

Everything is stated for the existing definitions (`DNAGenome`, `DNARead`,
`noisy5Law`); no new modelling assumption, no new axiom.  The proof goes
through the clean read law (`readLaw_revGenome`, a start-reindexing
bijection) and the reversal covariance of the product channel
(`readChannel_revRead`, `transform_revRead`).
-/

namespace AssemblyP1.Noisy5Reversal

open FiniteReadRecovery FiniteReadRecoveryGenome ResearchQuestions ResearchPopulation
open NoisyReadModel Noisy5AdjacentLower
open scoped BigOperators Classical

/-- Reversal of a length-`L` read: `(rev y)_i = y_{L-1-i}`. -/
def revRead {L : ℕ} (y : DNARead L) : DNARead L := fun i => y (Fin.rev i)

/-- Reversal of a circular genome: `(rev S)_i = S_{h-1-i}`. -/
def revGenome (S : DNAGenome) : DNAGenome :=
  ⟨S.len, S.len_pos, fun i => S.sym (Fin.rev i)⟩

theorem revRead_involutive {L : ℕ} (y : DNARead L) : revRead (revRead y) = y := by
  funext i
  simp [revRead]

/-- The start permutation accompanying reversal: `t ↦ -(t + L) mod h`. -/
def revStart (h : ℕ) (hh : 0 < h) (L : ℕ) (t : Fin h) : Fin h :=
  ⟨(h - ((t.val + L) % h)) % h, Nat.mod_lt _ hh⟩

/-- Cast of a remainder in `ZMod h`. -/
theorem zmodCast_mod (a h : ℕ) : ((a % h : ℕ) : ZMod h) = (a : ZMod h) := by
  rw [ZMod.natCast_eq_natCast_iff]
  show (a % h) % h = a % h
  exact Nat.mod_mod a h

/-- Two naturals below `h` with equal `ZMod h` casts are equal. -/
theorem nat_eq_of_cast_eq {a b h : ℕ} (ha : a < h) (hb : b < h)
    (hcast : (a : ZMod h) = (b : ZMod h)) : a = b := by
  have h2 : a % h = b % h := (ZMod.natCast_eq_natCast_iff' a b h).mp hcast
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2

theorem revStart_val_cast (h : ℕ) (hh : 0 < h) (L : ℕ) (t : Fin h) :
    (((h - ((t.val + L) % h)) % h : ℕ) : ZMod h) =
      -(t.val : ZMod h) - (L : ZMod h) := by
  rw [zmodCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ hh)), ZMod.natCast_self,
    zmodCast_mod, Nat.cast_add]
  ring

/-- The cast of a "negative remainder": `↑((h - (a mod h)) mod h) = -(↑a)`. -/
theorem neg_cast (h : ℕ) (hh : 0 < h) (a : ℕ) :
    (((h - (a % h)) % h : ℕ) : ZMod h) = -(a : ZMod h) := by
  rw [zmodCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ hh)), ZMod.natCast_self,
    zmodCast_mod]
  simp

theorem revStart_involutive (h : ℕ) (hh : 0 < h) (L : ℕ) (t : Fin h) :
    revStart h hh L (revStart h hh L t) = t := by
  apply Fin.ext
  refine nat_eq_of_cast_eq (h := h) (Nat.mod_lt _ hh) t.isLt ?_
  have h1 : (((revStart h hh L (revStart h hh L t)).val : ℕ) : ZMod h) =
      -(((revStart h hh L t).val : ℕ) : ZMod h) - (L : ZMod h) :=
    revStart_val_cast h hh L (revStart h hh L t)
  have h2 : (((revStart h hh L t).val : ℕ) : ZMod h) =
      -(t.val : ZMod h) - (L : ZMod h) := revStart_val_cast h hh L t
  rw [h1, h2]
  ring

/-- `revStart` as an equivalence of starts. -/
def revStartEquiv (h : ℕ) (hh : 0 < h) (L : ℕ) : Fin h ≃ Fin h :=
  ⟨revStart h hh L, revStart h hh L, revStart_involutive h hh L,
    revStart_involutive h hh L⟩

/-- Reversal of reads as an equivalence. -/
def revReadEquiv {L : ℕ} : DNARead L ≃ DNARead L :=
  ⟨revRead, revRead, revRead_involutive, revRead_involutive⟩

/-- Pointwise reversal covariance of the product substitution channel:
reading a reversed clean read through the channel equals reading the
clean read through the reversed observation. -/
theorem readChannel_revRead {ε : ℝ} {L : ℕ} (x y : DNARead L) :
    readChannel ε (revRead x) y = readChannel ε x (revRead y) := by
  unfold readChannel revRead
  have h := Function.Bijective.prod_comp Fin.rev_bijective
    (fun i => baseChannel ε (x i) (y i.rev))
  simpa only [Fin.rev_rev] using h

/-- The channel transform commutes with reversal of the clean law. -/
theorem transform_revRead {ε : ℝ} {L : ℕ} (p : DNARead L → ℝ) (y : DNARead L) :
    transform ε (fun z => p (revRead z)) y = transform ε p (revRead y) := by
  unfold transform
  have h1 : ∀ x : DNARead L, p (revRead x) * readChannel ε x y =
      p (revRead x) * readChannel ε (revRead x) (revRead y) := by
    intro x
    have hch := readChannel_revRead (ε := ε) (revRead x) y
    rw [revRead_involutive] at hch
    rw [hch]
  calc (∑ x : DNARead L, p (revRead x) * readChannel ε x y)
      = ∑ x : DNARead L, p (revRead x) * readChannel ε (revRead x) (revRead y) :=
        Finset.sum_congr rfl (fun x _ => h1 x)
    _ = ∑ x : DNARead L, p x * readChannel ε x (revRead y) :=
        Equiv.sum_comp revReadEquiv (fun x => p x * readChannel ε x (revRead y))

/-- Modular arithmetic of the window reversal:
`h - ((t + j) mod h + 1) = (revStart t + (L-1-j)) mod h`. -/
theorem window_index (h : ℕ) (hh : 0 < h) (L : ℕ) (t : Fin h) (j : Fin L) :
    h - ((t.val + j.val) % h + 1) =
      ((h - ((t.val + L) % h)) % h + (L - (j.val + 1))) % h := by
  refine nat_eq_of_cast_eq (h := h) ?_ (Nat.mod_lt _ hh) ?_
  · have hlt := Nat.mod_lt (t.val + j.val) hh
    omega
  · have hx1 : ((h - ((t.val + j.val) % h + 1) : ℕ) : ZMod h) =
        -1 - (t.val : ZMod h) - (j.val : ZMod h) := by
      rw [show h - ((t.val + j.val) % h + 1) = h - 1 - (t.val + j.val) % h by
        have := Nat.mod_lt (t.val + j.val) hh
        omega]
      have hh1 : (((h - 1 : ℕ)) : ZMod h) = -1 := by
        rw [Nat.cast_sub hh, ZMod.natCast_self]
        simp
      rw [Nat.cast_sub (by have := Nat.mod_lt (t.val + j.val) hh; omega), hh1,
        zmodCast_mod, Nat.cast_add]
      ring
    have hLj : (((L - (j.val + 1) : ℕ)) : ZMod h) =
        (L : ZMod h) - 1 - (j.val : ZMod h) := by
      rw [Nat.cast_sub (by omega : j.val + 1 ≤ L), Nat.cast_add, Nat.cast_one]
      ring
    have e2 : ((((h - ((t.val + L) % h)) % h + (L - (j.val + 1))) % h : ℕ) : ZMod h) =
        -(t.val : ZMod h) - (L : ZMod h) + (((L - (j.val + 1) : ℕ)) : ZMod h) := by
      rw [zmodCast_mod, Nat.cast_add, revStart_val_cast h hh L t]
    rw [hx1, e2, hLj]
    ring

/-- The window of the reversed genome at start `t` is the reversal of the
window of `S` at the reversed start. -/
theorem revGenome_window (S : DNAGenome) (L : ℕ) (t : Fin S.len) :
    (revGenome S).window L t =
      revRead (S.window L (revStart S.len S.len_pos L t)) := by
  funext j
  show S.sym (Fin.rev ⟨(t.val + j.val) % S.len, Nat.mod_lt _ S.len_pos⟩) =
    S.sym ⟨((revStart S.len S.len_pos L t).val + (Fin.rev j).val) % S.len,
      Nat.mod_lt _ S.len_pos⟩
  have hj : (Fin.rev j).val = L - (j.val + 1) := rfl
  rw [hj]
  congr 1
  apply Fin.ext
  show S.len - ((t.val + j.val) % S.len + 1) =
    ((revStart S.len S.len_pos L t).val + (L - (j.val + 1))) % S.len
  exact window_index S.len S.len_pos L t j

/-- Theorem A for the clean read law: reversing the truth reverses the read. -/
theorem readLaw_revGenome (S : DNAGenome) (L : ℕ) (y : DNARead L) :
    readLaw (revGenome S) L y = readLaw S L (revRead y) := by
  have hiff : ∀ t : Fin S.len,
      ((revGenome S).window L t = y) ↔
        (S.window L (revStart S.len S.len_pos L t) = revRead y) := by
    intro t
    rw [revGenome_window S L t]
    constructor
    · intro hh
      have h2 := congrArg revRead hh
      simpa [revRead_involutive] using h2
    · intro hh
      rw [hh, revRead_involutive]
  unfold readLaw circularReadPMF
  show (∑ t : Fin S.len,
        if (revGenome S).window L t = y then 1 / ((S.len : ℝ)) else 0) =
      ∑ t : Fin S.len, if S.window L t = revRead y then 1 / ((S.len : ℝ)) else 0
  have h := Finset.sum_comp_equiv (s := (Finset.univ : Finset (Fin S.len)))
    (f := fun s => if S.window L s = revRead y then 1 / ((S.len : ℝ)) else 0)
    (e := revStartEquiv S.len S.len_pos L)
  simp only [Finset.map_univ_equiv] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro t _
  show (if (revGenome S).window L t = y then 1 / ((S.len : ℝ)) else 0) =
    if S.window L (revStart S.len S.len_pos L t) = revRead y then 1 / ((S.len : ℝ)) else 0
  by_cases ht : (revGenome S).window L t = y
  · rw [ite_eq_left ht, ite_eq_left ((hiff t).mp ht)]
  · rw [ite_eq_right ht, ite_eq_right (fun hh => ht ((hiff t).mpr hh))]

/-- **Theorem A (reversal symmetry of the exactly-5% read law).**
`q_{rev S}(y) = q_S(rev y)` for every circular genome `S`, read length `L`
and read `y`. -/
theorem noisy5Law_revGenome (S : DNAGenome) (L : ℕ) (y : DNARead L) :
    noisy5Law (revGenome S) L y = noisy5Law S L (revRead y) := by
  have hclean : readLaw (revGenome S) L = fun z => readLaw S L (revRead z) :=
    funext (readLaw_revGenome S L)
  unfold noisy5Law noisyLaw
  rw [hclean]
  exact transform_revRead (readLaw S L) y

/-- Pointwise reversal of read tuples as an equivalence. -/
def revTupleEquiv {n L : ℕ} : (Fin n → DNARead L) ≃ (Fin n → DNARead L) :=
  ⟨fun r i => revRead (r i), fun r i => revRead (r i),
    fun r => by funext i; exact revRead_involutive (r i),
    fun r => by funext i; exact revRead_involutive (r i)⟩

/-- **Corollary A1 (event form).** An event invariant under pointwise
reversal of the read tuple has the same probability under `rev S` as
under `S`. -/
theorem eventProb_revGenome_of_invariant {n L : ℕ} (S : DNAGenome)
    (E : (Fin n → DNARead L) → Prop)
    (hE : ∀ r, E (fun i => revRead (r i)) ↔ E r) :
    eventProb (noisy5Law (revGenome S) L) n E =
      eventProb (noisy5Law S L) n E := by
  have hTL : ∀ r : Fin n → DNARead L,
      tupleLikelihood (noisy5Law (revGenome S) L) n r =
        tupleLikelihood (noisy5Law S L) n (fun i => revRead (r i)) := by
    intro r
    unfold tupleLikelihood
    apply Finset.prod_congr rfl
    intro i _
    exact noisy5Law_revGenome S L (r i)
  unfold eventProb
  calc (∑ r : Fin n → DNARead L,
        if E r then tupleLikelihood (noisy5Law (revGenome S) L) n r else 0)
      = ∑ r : Fin n → DNARead L,
          if E (fun i => revRead (r i)) then
            tupleLikelihood (noisy5Law S L) n (fun i => revRead (r i)) else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hTL r]
        by_cases hr : E r
        · rw [ite_eq_left hr, ite_eq_left ((hE r).mpr hr)]
        · rw [ite_eq_right hr, ite_eq_right (fun hh => hr ((hE r).mp hh))]
    _ = ∑ r : Fin n → DNARead L,
          if E r then tupleLikelihood (noisy5Law S L) n r else 0 :=
        Equiv.sum_comp revTupleEquiv
          (fun r => if E r then tupleLikelihood (noisy5Law S L) n r else 0)

/-- **Corollary A1 (statistic form).** A branch whose output depends only
on a reversal-invariant statistic has the same output law under `S` and
under `rev S`: for every output value `a`, the event `F = a` has the same
probability under both truths. -/
theorem eventProb_revGenome_statistic {n L : ℕ} {β : Type} (S : DNAGenome)
    (F : (Fin n → DNARead L) → β) (a : β)
    (hF : ∀ r, F (fun i => revRead (r i)) = F r) :
    eventProb (noisy5Law (revGenome S) L) n (fun r => F r = a) =
      eventProb (noisy5Law S L) n (fun r => F r = a) :=
  eventProb_revGenome_of_invariant S (fun r => F r = a) (fun r => by rw [hF r])

#print axioms readLaw_revGenome
#print axioms noisy5Law_revGenome
#print axioms eventProb_revGenome_of_invariant
#print axioms eventProb_revGenome_statistic

end AssemblyP1.Noisy5Reversal
