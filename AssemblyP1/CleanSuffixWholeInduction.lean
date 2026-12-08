import AssemblyP1.CleanSuffixAppendCompose
import AssemblyP1.CleanNearIndex

/-! Whole-builder induction and its two consequences. The only remaining
hypothesis is the actual successful-step structural/row layout theorem.
No unrestricted semantic statement about arbitrary stores is assumed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixWholeInduction
open CleanSuffixEndpos CleanSuffixClassSplit CleanSuffixLinkThreshold
open CleanSuffixAppendLayout CleanSuffixTransitionLayout CleanSuffixAppendCompose
open CleanSuffixStrongInvariant CleanSuffixArrayBuild CleanSuffixLiveIndex
open CleanSuffixPrefix CleanSuffixChainCost CleanNearIndex
open CleanSuffixArrayStep CleanSuffixExtend
variable {N : ℕ} [NeZero N]

theorem step_live_ge (b : Build N) (c : Fin 4) : b.live≤(step b c).live := by
  unfold step
  split_ifs with hcap
  · have h := extendA_count b.store b.last b.live b.len
      ⟨b.live,by omega⟩ ⟨b.live+1,by omega⟩ c (b.len+1) (b.len+1)
    change b.live≤(extendA _ _ _ _ _ _ _ _ _).2.2.1
    omega
  · exact le_rfl

def oldEmbed (b : Build N) (c : Fin 4) : Fin b.live → Fin (step b c).live :=
  Fin.castLE (step_live_ge b c)

theorem oldEmbed_id (b : Build N) (c : Fin 4) (hb : Valid b) (v : Fin b.live) :
    embed (step b c) (step_valid b c hb) (oldEmbed b c v)=embed b hb v := rfl

theorem step_prefix_id (b : Build N) (c : Fin 4) (hb : Valid b)
    (i : ℕ) (hi : i≤b.len) :
    lastAt (step b c) (step_valid b c hb) i=oldEmbed b c (lastAt b hb i) := by
  have ha : i<b.ends.size := by rw [hb.2.2.1]; omega
  have hn : i<(step b c).ends.size := by
    unfold step
    split_ifs <;> simp_all <;> omega
  have h := step_ends_old b c i ha
  rw [Array.getElem?_eq_getElem hn,Array.getElem?_eq_getElem ha] at h
  unfold lastAt
  rw [dite_eq_left hn,dite_eq_left ha]
  apply Fin.ext
  exact congrArg (fun j : Fin N => j.val) (Option.some.inj h)

/-- The final operational obligation: on an actual successful append,
produce the repeated suffix and the two layouts for that very store. -/
def StepLayouts (N : ℕ) [NeZero N] : Prop :=
  ∀ (b : Build N) (hb : Valid b) (xs : Word) (ls : Fin b.live → Word)
    (c : Fin 4), LastStored b → StrongInv b hb xs ls → b.live+2≤N →
    ∃ (z : Word) (q : Fin b.live) (lt : Fin (step b c).live → Word)
      (cl : Option (Fin (step b c).live)),
      RepeatedSuffix xs c z ∧ Rep (liveForest b hb) ls q z ∧
      Layout (liveForest b hb) (liveForest (step b c) (step_valid b c hb))
        ls lt xs z c q (oldEmbed b c) (terminal (step b c) (step_valid b c hb)) cl ∧
      TransitionLayout ls xs c q (oldEmbed b c)
        (terminal (step b c) (step_valid b c hb)) cl
        (liveNext b hb) (liveNext (step b c) (step_valid b c hb))

theorem step_of_layouts (hc : StepLayouts N) (b : Build N) (hb : Valid b)
    (xs : Word) (ls : Fin b.live → Word) (c : Fin 4)
    (hl : LastStored b) (hs : StrongInv b hb xs ls) (hcap : b.live+2≤N) :
    (∃ lt, StrongInv (step b c) (step_valid b c hb) (xs++[c]) lt) ∧
      ChainImageCover b.store.toFun (step b c).store.toFun b.last (step b c).last c := by
  obtain ⟨z,q,lt,cl,hz,hq,A,B⟩ := hc b hb xs ls c hl hs hcap
  have hLen := step_len b c hcap
  rw [hs.1] at hLen
  have hh := append_from_layout hs hl (step_lastStored b c hb hl)
    hLen hz hq A B (oldEmbed_id b c hb)
    (fun i hi => step_prefix_id b c hb i (by rw [hs.1]; exact hi))
  exact ⟨⟨lt,hh.1⟩,hh.2⟩

theorem fold_strong (hc : StepLayouts N) (b : Build N) (hb : Valid b)
    (xs ys : Word) (ls : Fin b.live → Word)
    (hl : LastStored b) (hs : StrongInv b hb xs ls)
    (hcap : 2*(b.len+ys.length)+1≤N) :
    ∃ lt, StrongInv (buildAux b ys) (buildAux_valid b ys hb) (xs++ys) lt := by
  induction ys generalizing b xs with
  | nil => simpa [buildAux] using (show ∃ lt,StrongInv b hb xs lt from ⟨ls,hs⟩)
  | cons c ys ih =>
    have hstep : b.live+2≤N := by
      have := hb.2.1
      simp at hcap
      omega
    obtain ⟨lt,ht⟩ := (step_of_layouts hc b hb xs ls c hl hs hstep).1
    have hcap' : 2*((step b c).len+ys.length)+1≤N := by
      rw [step_len b c hstep]
      simp at hcap
      omega
    have hh := ih (step b c) (step_valid b c hb) (xs++[c]) lt
      (step_lastStored b c hb hl) ht hcap'
    simpa [buildAux,List.foldl_cons,List.append_assoc] using hh

/-- Saturated calls may leave the builder unchanged; this reachable-state
induction remembers the actual accepted text, so it covers them too. -/
theorem fold_reachable_strong (hc : StepLayouts N) (b : Build N) (hb : Valid b)
    (xs ys : Word) (ls : Fin b.live → Word)
    (hl : LastStored b) (hs : StrongInv b hb xs ls) :
    ∃ txt lt, StrongInv (buildAux b ys) (buildAux_valid b ys hb) txt lt := by
  induction ys generalizing b xs with
  | nil => exact ⟨xs,ls,hs⟩
  | cons c ys ih =>
    by_cases hcap : b.live+2≤N
    · obtain ⟨lt,ht⟩ := (step_of_layouts hc b hb xs ls c hl hs hcap).1
      exact ih (step b c) (step_valid b c hb) (xs++[c]) lt
        (step_lastStored b c hb hl) ht
    · have he : step b c=b := by simp [step,hcap]
      have transport (b' : Build N) (hb' : Valid b') (hh : b'=b) :
          ∃ lt, StrongInv b' hb' xs lt := by
        subst b'
        exact ⟨ls,hs⟩
      obtain ⟨lt,ht⟩ := transport (step b c) (step_valid b c hb) he
      exact ih (step b c) (step_valid b c hb) xs lt
        (step_lastStored b c hb hl) ht

theorem reachable_strong (hc : StepLayouts N) (b : Build N) (hb : Valid b)
    (hr : Reachable b) : ∃ xs ls, StrongInv b hb xs ls := by
  obtain ⟨ys,rfl⟩ := hr
  exact fold_reachable_strong hc start start_valid [] ys (fun _=>[])
    start_lastStored strongInv_start

theorem chainCover_of_layouts (hc : StepLayouts N) : BuildChainCover N := by
  intro b c hr hcap
  have hb : Valid b := by
    obtain ⟨ys,rfl⟩ := hr
    exact buildAux_valid start ys start_valid
  obtain ⟨xs,ls,hs⟩ := reachable_strong hc b hb hr
  exact (step_of_layouts hc b hb xs ls c (reachable_lastStored b hr) hs hcap).2

theorem suffixValid_of_layouts
    (hc : ∀ N [NeZero N], StepLayouts N) : SuffixValid := by
  intro xs
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  obtain ⟨lt,ht⟩ := fold_strong (hc (2*xs.length+1)) start start_valid [] xs
    (fun _=>[]) start_lastStored strongInv_start (by simp [start])
  have h := strongInv_semantic ht
  simpa only [build,List.nil_append] using h

theorem writes_of_layouts (hc : ∀ N [NeZero N], StepLayouts N)
    (xs : Word) : (build xs).writes≤3*xs.length+1 :=
  build_writes_le xs (chainCover_of_layouts (hc (2*xs.length+1)))

#print axioms step_prefix_id
#print axioms step_of_layouts
#print axioms fold_strong
#print axioms chainCover_of_layouts
#print axioms suffixValid_of_layouts
#print axioms writes_of_layouts
end AssemblyP1.CleanSuffixWholeInduction
