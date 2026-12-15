import AssemblyP1.Noisy5BLGuardConc

/-!
# The cyclic lag identity `hlag` for rotations (#506 milestone 3, exactly `epsilon = 1/20`)

`Noisy5BLGuardConc.BNDconj_tail` takes the cyclic lag identity

`hlag : lagRead g (s+1) b a = lagGenome S (L-(s+1)) a b`

as an explicit hypothesis.  As stated (with only the letter-count hypothesis
`hg`) it is false: `S = AACC`, `g = ACAC`, `L = 4` have equal letter counts but
`g` is not a rotation of `S` (`docs/research/lean-506-guard-conc-review.md`
Section 4, verifier [E]).  The correct hypothesis is that `g` is a rotation of
`S`; this module proves the identity in that form and re-derives the assembled
accept theorems without `hlag`.

The two ingredients are finite and exact:

* rotation invariance of the cyclic lag statistic `R_g(t;a,b)`, and
* the cyclic symmetry `R_S(t;b,a) = R_S(h-t;a,b)` of a circular word.

Both are cardinality identities of filtered index sets, reindexed along
shifts of the circle (`card_filter_shift`, from the existing
`sum_fin_shift`).  No `sorry`, `admit` or `axiom` is used.  Exactly
`epsilon = 1/20`; no other noise rate is considered.
-/

namespace AssemblyP1.Noisy5BLGuardLag

open Finset
open scoped BigOperators
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardConc
open AssemblyP1.FiniteReadRecovery
open AssemblyP1.Noisy5AdjacentLower

noncomputable section

/-! ## Cyclic-index arithmetic

All statements are about `cycIdx h hh t = ⟨t % h, _⟩`; only the residues
matter, never the proof of positivity. -/

/-- The cyclic index does not depend on the proof of positivity. -/
theorem cycIdx_proof_irrel {h : ℕ} (h1 h2 : 0 < h) (t : ℕ) :
    cycIdx h h1 t = cycIdx h h2 t := Fin.ext rfl

/-- Reassociating two shifts. -/
theorem cycIdx_cycIdx_add_add {h : ℕ} (hh : 0 < h) (d t : ℕ) (i : Fin h) :
    cycIdx h hh (cycIdx h hh (i.val + d) + t) = cycIdx h hh (i.val + (d + t)) := by
  have hmod : ((i.val + d) % h + t) % h = (i.val + (d + t)) % h := by
    have h1 : (i.val + d) % h ≡ i.val + d [MOD h] := Nat.mod_modEq _ _
    have h2 : (i.val + d) % h + t ≡ i.val + d + t [MOD h] := h1.add_right t
    have h3 : i.val + d + t = i.val + (d + t) := by ring
    rw [Nat.ModEq] at h2
    rw [h2, h3]
  unfold cycIdx
  exact Fin.ext hmod

/-- Shifting by `h - t` and then by `t` returns to the start. -/
theorem cycIdx_cycIdx_add_sub {h : ℕ} (hh : 0 < h) {t : ℕ} (ht : t < h) (j : Fin h) :
    cycIdx h hh (cycIdx h hh (j.val + (h - t)) + t) = j := by
  have hmod : ((j.val + (h - t)) % h + t) % h = j.val := by
    have h1 : (j.val + (h - t)) % h ≡ j.val + (h - t) [MOD h] := Nat.mod_modEq _ _
    have h2 : (j.val + (h - t)) % h + t ≡ j.val + (h - t) + t [MOD h] := h1.add_right t
    have h3 : j.val + (h - t) + t ≡ j.val [MOD h] := by
      have heq : j.val + (h - t) + t = j.val + h := by
        rw [Nat.add_assoc, Nat.sub_add_cancel (le_of_lt ht)]
      rw [heq, Nat.ModEq]
      simp [Nat.add_mod_right]
    have h4 : (j.val + (h - t)) % h + t ≡ j.val [MOD h] := h2.trans h3
    rw [Nat.ModEq] at h4
    rw [h4, Nat.mod_eq_of_lt j.isLt]
  unfold cycIdx
  exact Fin.ext hmod

/-- A full turn is the identity. -/
theorem cycIdx_add_h {h : ℕ} (hh : 0 < h) (j : Fin h) :
    cycIdx h hh (j.val + h) = j := by
  unfold cycIdx
  apply Fin.ext
  show (j.val + h) % h = j.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- A shift of the circle is a bijection, so it preserves the cardinality of a
filtered index set. -/
theorem card_filter_shift {h : ℕ} (hh : 0 < h) (d : ℕ) (P : Fin h → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin h => P (cycIdx h hh (i.val + d)))).card =
      (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact AssemblyP1.Noisy5BLGuardRandomRepair.sum_fin_shift hh (fun k => if P k then 1 else 0) d

/-! ## The cyclic lag symmetry of a circular word -/

/-- `R_S(t;b,a) = R_S(h-t;a,b)`: reading a circular word at lag `t` in the
order `(b,a)` is the same as reading it at lag `h-t` in the order `(a,b)`. -/
theorem lagGenome_cyclic (S : DNAGenome) {t : ℕ} (hth : t < S.len)
    (a b : DNA) :
    lagGenome S t b a = lagGenome S (S.len - t) a b := by
  unfold lagGenome
  have hcard :
      (Finset.univ.filter (fun i : Fin S.len =>
        S.sym i = b ∧ S.sym (cycIdx S.len S.len_pos (i.val + t)) = a)).card =
      (Finset.univ.filter (fun j : Fin S.len =>
        S.sym j = a ∧ S.sym (cycIdx S.len S.len_pos (j.val + (S.len - t))) = b)).card := by
    rw [← card_filter_shift S.len_pos t
      (fun j : Fin S.len => S.sym j = a ∧ S.sym (cycIdx S.len S.len_pos (j.val + (S.len - t))) = b)]
    congr 1
    apply Finset.filter_congr
    intro i _
    show (S.sym i = b ∧ S.sym (cycIdx S.len S.len_pos (i.val + t)) = a) ↔
      (S.sym (cycIdx S.len S.len_pos (i.val + t)) = a ∧
        S.sym (cycIdx S.len S.len_pos (cycIdx S.len S.len_pos (i.val + t) + (S.len - t))) = b)
    rw [cycIdx_cycIdx_add_add S.len_pos t (S.len - t) i, Nat.add_sub_cancel' (le_of_lt hth),
      cycIdx_add_h S.len_pos i]
    tauto
  rw [hcard]

/-- The lag statistic does not depend on the proof of positivity. -/
theorem lagRead_congr {L : ℕ} (h1 h2 : 0 < L) (g : DNARead L) (t : ℕ) (a b : DNA) :
    lagRead h1 g t a b = lagRead h2 g t a b := by
  unfold lagRead
  have hf : (Finset.univ.filter (fun i : Fin L => g i = a ∧ g (cycIdx L h1 (i.val + t)) = b)) =
      (Finset.univ.filter (fun i : Fin L => g i = a ∧ g (cycIdx L h2 (i.val + t)) = b)) := by
    apply Finset.filter_congr
    intro i _
    rw [cycIdx_proof_irrel h1 h2]
  rw [hf]

/-! ## Rotation invariance and the lag identity -/

/-- A rotation of a circular word has the same lag statistic. -/
theorem lagRead_rotate (S : DNAGenome) {L : ℕ} (hSL : S.len = L) (hL : 0 < L)
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (t : ℕ) (a b : DNA) :
    lagRead hL g t a b = lagGenome S t a b := by
  subst hSL
  rw [lagRead_congr hL S.len_pos g t a b]
  unfold lagRead lagGenome
  have hgfun : g = fun i : Fin S.len => S.sym (cycIdx S.len S.len_pos (i.val + d)) := funext hg
  have hfilter : (Finset.univ.filter (fun i : Fin S.len =>
      S.sym (cycIdx S.len S.len_pos (i.val + d)) = a ∧
        S.sym (cycIdx S.len S.len_pos (cycIdx S.len S.len_pos (i.val + d) + t)) = b)) =
      (Finset.univ.filter (fun i : Fin S.len => g i = a ∧ g (cycIdx S.len S.len_pos (i.val + t)) = b)) := by
    simp only [hgfun]
    apply Finset.filter_congr
    intro i _
    have e1 : cycIdx S.len S.len_pos (cycIdx S.len S.len_pos (i.val + t) + d) =
        cycIdx S.len S.len_pos (i.val + (d + t)) := by
      rw [cycIdx_cycIdx_add_add S.len_pos t d i, Nat.add_comm t d]
    rw [cycIdx_cycIdx_add_add S.len_pos d t i, e1]
  rw [← card_filter_shift S.len_pos d
    (fun k : Fin S.len => S.sym k = a ∧ S.sym (cycIdx S.len S.len_pos (k.val + t)) = b)]
  rw [hfilter]

/-- A rotation of a circular word has the same letter counts. -/
theorem readCount_rotate (S : DNAGenome) {L : ℕ} (hSL : S.len = L)
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d))) (a : DNA) :
    readCount g a = genomeCount S a := by
  subst hSL
  unfold readCount genomeCount
  have hgfun : g = fun i : Fin S.len => S.sym (cycIdx S.len S.len_pos (i.val + d)) := funext hg
  simp only [hgfun]
  rw [← card_filter_shift S.len_pos d (fun k : Fin S.len => S.sym k = a)]

/-- **The cyclic lag identity for rotations**: for `h = L` and `g` a rotation of
`S`, the hypothesis `hlag` of `BNDconj_tail` holds. -/
theorem hlag_of_rotate (S : DNAGenome) {L : ℕ} (hSL : S.len = L) (hL2 : 2 ≤ L)
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (s : Fin (L - 1)) (a b : DNA) :
    lagRead (by omega : 0 < L) g (s.val + 1) b a = lagGenome S (L - (s.val + 1)) a b := by
  have hL0 : 0 < L := by omega
  rw [lagRead_rotate S hSL hL0 g d hg (s.val + 1) b a]
  have ht : s.val + 1 < S.len := by
    rw [hSL]
    have := s.isLt
    omega
  have hcyc := lagGenome_cyclic S ht a b
  rw [hSL] at hcyc
  exact hcyc

/-! ## The assembled theorems without `hlag` -/

/-- `BNDconj_tail` with `hlag` discharged for rotations. -/
theorem BNDconj_tail_rotate {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 0 < L) (hL2 : 2 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d))) :
    eventProb (noisy5Law S L) n (fun r => ¬ BNDconj u hL g r) ≤ (1 / 2 : ℝ) ^ (u + 3) :=
  BNDconj_tail S hL hL2 hn hu hnth g (hlag_of_rotate S hSL hL2 g d hg)

/-- `otherConj_accept_large` with `hlag` discharged (and the letter counts
derived) for rotations.  The `(Q)` accept bound remains a hypothesis. -/
theorem otherConj_accept_large_rotate {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 18 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (BQ : ℝ)
    (hQ : 1 - BQ ≤ eventProb (noisy5Law S L) n (fun r => Qconj u r)) :
    1 - ((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 3) + BQ) ≤
      eventProb (noisy5Law S L) n
        (fun r => Vconj (u + 2) g r ∧ UMconj u g r ∧
          BNDconj u (by omega : 0 < L) g r ∧ Qconj u r) :=
  otherConj_accept_large S hSL hL hn hu hnth28 hnth29 g
    (readCount_rotate S hSL g d hg) (hlag_of_rotate S hSL (by omega) g d hg) BQ hQ

/-- `PsiUc_accept_large` with `hlag` discharged for rotations.  The `(Q)`
accept bound remains a hypothesis. -/
theorem PsiUc_accept_large_rotate {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 18 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (BQ : ℝ)
    (hQ : 1 - BQ ≤ eventProb (noisy5Law S L) n (fun r => Qconj u r))
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (hgate : gate L u n = true) (hprim : primitiveOk g = true) :
    1 - (((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 3) + BQ) +
        (1 / 2 : ℝ) ^ (u + 2)) ≤
      eventProb (noisy5Law S L) n (fun r => PsiUc u (by omega : 0 < L) Sconj g r = true) :=
  PsiUc_accept_large S hSL hL hn hu hnth28 hnth29 g
    (readCount_rotate S hSL g d hg) (hlag_of_rotate S hSL (by omega) g d hg) BQ hQ Sconj hgate hprim

end

end AssemblyP1.Noisy5BLGuardLag
