import AssemblyP1.CleanSuffixChainCost
import AssemblyP1.CleanSuffixLiveIndex

/-! Prefix-state persistence and the identification of the stored
terminal ID with the last prefix in the actual builder. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixPrefix
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayBuild
open CleanSuffixArrayStep CleanSuffixLiveIndex CleanSuffixLinkThreshold
open CleanSuffixChainCost
variable {N : ℕ} [NeZero N]

def LastStored (b : Build N) : Prop :=
  b.ends[b.len]?=some b.last

theorem start_lastStored : LastStored (start : Build N) := rfl

theorem step_lastStored (b : Build N) (c : Fin 4)
    (hb : Valid b) (hl : LastStored b) :
    LastStored (step b c) := by
  unfold step
  split_ifs with hcap
  · let cur : Fin N := ⟨b.live,by omega⟩
    let clone : Fin N := ⟨b.live+1,by omega⟩
    let e := extendA b.store b.last b.live b.len cur clone c (b.len+1) (b.len+1)
    change (b.ends.push e.2.1)[b.len+1]?=some e.2.1
    rw [←hb.2.2.1]
    simp
  · exact hl

theorem buildAux_lastStored (b : Build N) (xs : List (Fin 4))
    (hb : Valid b) (hl : LastStored b) : LastStored (buildAux b xs) := by
  induction xs generalizing b with
  | nil => exact hl
  | cons c cs ih =>
    exact ih (step b c) (step_valid b c hb) (step_lastStored b c hb hl)

theorem reachable_lastStored (b : Build N) (hr : Reachable b) :
    LastStored b := by
  obtain ⟨xs,rfl⟩ := hr
  exact buildAux_lastStored start xs start_valid start_lastStored

/-- The actual prefix array never modifies a previously stored ID. -/
theorem step_ends_old (b : Build N) (c : Fin 4) (i : ℕ)
    (hi : i<b.ends.size) : (step b c).ends[i]?=b.ends[i]? := by
  unfold step
  split_ifs with hcap
  · simp only
    rw [Array.getElem?_push]
    simp [hi, Nat.ne_of_lt hi]
  · rfl

theorem buildAux_ends_old (b : Build N) (xs : List (Fin 4)) (i : ℕ)
    (hi : i<b.ends.size) :
    (buildAux b xs).ends[i]?=b.ends[i]? := by
  induction xs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    have h' : i<(step b c).ends.size := by
      unfold step
      split_ifs <;> simp_all <;> omega
    change (buildAux (step b c) cs).ends[i]?=b.ends[i]?
    rw [ih _ h',step_ends_old b c i hi]

/-- Embedding a live vertex into the allocated store. -/
def embed (b : Build N) (hb : Valid b) (v : Fin b.live) : Fin N :=
  Fin.castLE hb.1.n_le v

def terminal (b : Build N) (hb : Valid b) : Fin b.live :=
  ⟨b.last.val,hb.1.last_lt⟩

theorem terminal_eq_lastAt (b : Build N) (hb : Valid b)
    (hl : LastStored b) : terminal b hb=lastAt b hb b.len := by
  have hi : b.len<b.ends.size := by rw [hb.2.2.1]; omega
  unfold LastStored at hl
  rw [Array.getElem?_eq_getElem hi] at hl
  have he := Option.some.inj hl
  unfold terminal lastAt
  rw [dite_eq_left hi]
  apply Fin.ext
  exact congrArg (fun v : Fin N => v.val) he.symm

theorem terminal_len (b : Build N) (hb : Valid b) :
    (liveForest b hb).len (terminal b hb)=b.len := hb.1.last_len

theorem longest_terminal (b : Build N) (hb : Valid b) (hl : LastStored b)
    (xs : List (Fin 4)) (hlen : xs.length=b.len)
    (longest : Fin b.live → List (Fin 4))
    (I : IsSubstringIndex (liveForest b hb) longest)
    (hprefix : ∀ i,i≤xs.length →
      Rep (liveForest b hb) longest (lastAt b hb i) (xs.take i)) :
    longest (terminal b hb)=xs := by
  have h := hprefix xs.length le_rfl
  rw [List.take_length,hlen,←terminal_eq_lastAt b hb hl] at h
  exact (h.1.eq_of_length (by rw [I.longest_length,terminal_len,hlen])).symm

#print axioms reachable_lastStored
#print axioms buildAux_ends_old
#print axioms terminal_eq_lastAt
#print axioms longest_terminal

end AssemblyP1.CleanSuffixPrefix
