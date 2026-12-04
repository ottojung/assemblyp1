import AssemblyP1.SourceFaithfulIs

namespace AssemblyP1.RawOverlapSpelling
open SourceFaithfulIs
variable {α : Type} [DecidableEq α]

/-- A concrete spanning closed walk in the raw positive-overlap graph,
with each advance strictly between zero and the read length. Its visited
read types are exactly W, and concatenating the consumed prefixes spells D.
The starting position is the chosen origin of D. -/
def RawSpellingCertificate (D : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (k : ℕ) (p : Fin (k+1) → Fin D.len)
    (adv : Fin (k+1) → ℕ) : Prop :=
  (p 0).val = 0 ∧
  (∀ i, 0 < adv i ∧ adv i < L) ∧
  (∀ i, ((p i).val + adv i) % D.len = (p (i+1)).val) ∧
  (∀ i (j : Fin L), ∀ (hj : adv i + j.val < L),
    D.window L (p i) ⟨adv i + j.val, hj⟩ = D.window L (p (i+1)) j) ∧
  (List.ofFn adv).sum = D.len ∧
  Finset.univ.image (fun i => D.window L (p i)) = W ∧
  (List.ofFn (fun i => (List.ofFn (D.window L (p i))).take (adv i))).flatten =
    List.ofFn D.sym

end AssemblyP1.RawOverlapSpelling
