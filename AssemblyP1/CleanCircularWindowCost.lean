import AssemblyP1.CleanMinRotation
import AssemblyP1.CleanCircularMatcher
import AssemblyP1.CleanACStream

/-! Runtime cost of the minimum circular window and circular matching (#506).

Scope (no overlap with other runtime workers):

* `CleanMinRotation` (a382baf) counts Booth comparisons (`≤ 6 * h`).
  This module counts Booth *letter accesses* (`get` evaluations):
  the equality test reads both letters and the strict test in the
  unequal branch re-reads both, so at most 4 per step.
* the least-`L`-window read costs exactly `L` evaluations, combined
  with the Booth accesses into one minimum-window cost;
* circular matching scans `circularText D L` with 2 visits per symbol
  (one transition + one terminal lookup, `CleanACStream.scanVisits`).
  `CleanACRotation.scan_work` covers the `readGenome` special case;
  here the general-`D` bound `≤ 4 * D.len` for `L ≤ D.len`.

No noise model, no paper claims, no semantic changes.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanCircularWindowCost

open AssemblyP1.CleanMinRotation
open AssemblyP1.ResearchQuestions
open AssemblyP1.SourceFaithfulIs

/-! ## Booth letter accesses -/

/-- Actual `get` evaluations in one Booth step: the equality test reads
both letters; the strict comparison in the unequal branch re-reads both. -/
def stepGets {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (st : State) : ℕ :=
  if get s hpos st.i st.k = get s hpos st.j st.k then 2 else 4

theorem stepGets_le {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (st : State) : stepGets s hpos st ≤ 4 := by
  unfold stepGets
  split <;> omega

/-- Every counted comparison needs its letters: accesses dominate. -/
theorem stepComparisons_le_stepGets {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (st : State) : stepComparisons s hpos st ≤ stepGets s hpos st := by
  unfold stepComparisons stepGets
  split <;> omega

/-- Instrument the actual loop with a letter-access count. Like
`loopCounted`, this counts nothing once the state is done. -/
def loopGetCounted {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    ℕ → State → State × ℕ
  | 0, st => (st, 0)
  | fuel + 1, st =>
    if _ : done (h := h) st then (st, 0)
    else
      let r := loopGetCounted s hpos fuel (next s hpos st)
      (r.1, stepGets s hpos st + r.2)

theorem loopGetCounted_state {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (fuel : ℕ) (st : State) :
    (loopGetCounted s hpos fuel st).1 = loop s hpos fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [loopGetCounted, loop]
    split_ifs <;> simp [ih]

theorem loopGetCounted_le {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (fuel : ℕ) (st : State) :
    (loopGetCounted s hpos fuel st).2 ≤ 4 * fuel := by
  induction fuel generalizing st with
  | zero => simp [loopGetCounted]
  | succ k ih =>
    simp only [loopGetCounted]
    split_ifs
    · simp
    · have hstep := stepGets_le s hpos st
      have hrest := ih (next s hpos st)
      dsimp only
      omega

/-- Letter accesses follow the concrete run. Each access reads one
indexed genome letter through `get`. -/
def boothGets {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) : ℕ :=
  (loopGetCounted s hpos (3 * h) init).2

theorem booth_gets_linear {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    boothGets s hpos ≤ 12 * h := by
  unfold boothGets
  have hbound := loopGetCounted_le s hpos (3 * h) init
  omega

/-! ## Minimum circular window: one cost summary -/

/-- Reading the least length-`L` window evaluates the window function at
exactly `L` indices (`List.ofFn` over `Fin L`). -/
def windowGets (L : ℕ) : ℕ := L

theorem window_read_length {D : DNAGenome} {L : ℕ} (r : Fin D.len) :
    (List.ofFn (D.window L r)).length = L := List.length_ofFn

/-- Minimum circular window: at most `12 * h + L` letter accesses and at
most `6 * h` comparisons. Correctness (the window is least) is
`booth_genome_least`; this is only the cost side. -/
theorem min_circular_window_summary {D : DNAGenome} {L : ℕ}
    (_hL : L ≤ D.len) :
    boothGets D.sym D.len_pos + windowGets L ≤ 12 * D.len + L ∧
      boothComps D.sym D.len_pos ≤ 6 * D.len := by
  refine ⟨?_, booth_comps_linear D.sym D.len_pos⟩
  have hgets := booth_gets_linear D.sym D.len_pos
  unfold windowGets
  omega

/-! ## Circular matching runtime -/

/-- The circular scan performs exactly 2 visits per materialized symbol:
one transition-table lookup and one terminal-table lookup. -/
theorem circular_match_visits_eq (D : DNAGenome) (L : ℕ) :
    AssemblyP1.CleanACStream.scanVisits
      (AssemblyP1.CleanCircularMatcher.circularText D L) =
      2 * (D.len + L - 1) := by
  rw [show AssemblyP1.CleanACStream.scanVisits
      (AssemblyP1.CleanCircularMatcher.circularText D L) =
      2 * (AssemblyP1.CleanCircularMatcher.circularText D L).length from rfl,
    AssemblyP1.CleanCircularMatcher.circularText_len]

/-- General-`D` circular matching bound: at most `4 * D.len` visits when
`L ≤ D.len`. Each visit is one integer array lookup. -/
theorem circular_match_visits_le (D : DNAGenome) (L : ℕ)
    (hL : L ≤ D.len) :
    AssemblyP1.CleanACStream.scanVisits
      (AssemblyP1.CleanCircularMatcher.circularText D L) ≤ 4 * D.len := by
  rw [circular_match_visits_eq]
  omega

/-- The doubled-circle materialization holds one genome letter per symbol. -/
theorem circular_text_letters (D : DNAGenome) (L : ℕ) :
    (AssemblyP1.CleanCircularMatcher.circularText D L).length =
      D.len + L - 1 :=
  AssemblyP1.CleanCircularMatcher.circularText_len D L

#print axioms stepGets_le
#print axioms stepComparisons_le_stepGets
#print axioms loopGetCounted_state
#print axioms loopGetCounted_le
#print axioms booth_gets_linear
#print axioms window_read_length
#print axioms min_circular_window_summary
#print axioms circular_match_visits_eq
#print axioms circular_match_visits_le
#print axioms circular_text_letters

end AssemblyP1.CleanCircularWindowCost
