import AssemblyP1.CleanSuffixRAMPositionLoop
import AssemblyP1.CleanRAMRepresentativePairs

/-! Connect the indirect lookup loop to the actual source indexer.
The pref-state array comes from the constructor, and both threshold
tables come from the counted bucket passes. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMPositions
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanSuffixArrayBuild CleanSuffixLiveIndex CleanSuffixLinkThreshold
open CleanSuffixRAMLabelChoice
open CleanSuffixRAMBuildLoop (WordsAt)
open CleanSuffixRAMPositionStep
open CleanRAMCopy (Outside)
open CleanRAMRepresentativePairs (IDsAt)
variable {w N : ℕ} [NeZero N]

def prefixStates (b : Build N) (hb : Valid b) (ell G : ℕ) : List (Fin b.live) :=
  List.ofFn (fun r : Fin G=>lastAt b hb (r.val+ell))

theorem prefix_slice (s : State w) (base : ℕ) (b : Build N) (hb : Valid b)
    (ell G : ℕ) (hc : G+ell≤b.len+1)
    (hm : WordsAt Fin.val s base b.ends.toList) :
    WordsAt Fin.val s (base+ell) (prefixStates b hb ell G) := by
  intro i a ha
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp ha
  have hi' : i<G := by simpa [prefixStates] using hi
  have hcap : i+ell<b.ends.size := by rw [hb.2.2.1]; omega
  have ha' : a=lastAt b hb (i+ell) := by
    simpa [prefixStates] using he.symm
  have hval : a.val=(b.ends[i+ell]'hcap).val := by
    rw [ha',lastAt,dite_eq_left hcap]
  rw [show base+ell+i=base+(i+ell) by omega,hval]
  apply hm (i+ell) (b.ends[i+ell]'hcap)
  apply List.getElem?_eq_some_iff.mpr
  refine ⟨by simpa using hcap,?_⟩
  simp

theorem source_eq (b : Build N) (hb : Valid b) (ell G : ℕ) :
    (prefixStates b hb ell G).map (fun v=>(liveForest b hb).threshold v ell) =
      List.ofFn (positions b hb ell G) := by
  apply List.ext_getElem
  · simp [prefixStates]
  · intro i hi hj
    simp [prefixStates,positions_correct]

theorem words_ids (s : State w) (base : ℕ) {K : ℕ} (xs : List (Fin K))
    (hm : WordsAt Fin.val s base xs) :
    IDsAt s base (xs.map Fin.val) := by
  intro i hi
  have hi' : i<xs.length := by simpa using hi
  have he : xs[i]?=some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi',rfl⟩
  simpa using hm i xs[i] he

theorem positions_runs (s : State w) (pref labels dst : ℕ) (b : Build N) (hb : Valid b)
    (ell G : ℕ) (hc : G+ell≤b.len+1)
    (hr : Ready s (pref+ell) labels dst G)
    (hs : pref+ell+G<2^w) (ht : labels+b.live<2^w) (hd : dst+G<2^w)
    (hsep : pref+ell+G≤ dst ∨ dst+G≤ pref+ell)
    (htsep : labels+b.live≤ dst ∨ dst+G≤ labels)
    (hm : WordsAt Fin.val s pref b.ends.toList)
    (hl : ∀ v,LabelAt s labels (liveForest b hb) ell v) :
    ∃ t,Runs CleanSuffixRAMPositionLoop.code s t (20*G+1) ∧
      Ready t (pref+ell+G) labels (dst+G) 0 ∧
      IDsAt t dst (List.ofFn (fun r : Fin G=>(positions b hb ell G r).val)) ∧
      (∀ x,Outside x dst G → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let xs := prefixStates b hb ell G
  have hlen : xs.length=G := by simp [xs,prefixStates]
  obtain ⟨t,ht',htr,htl,htf,htb⟩ :=
    CleanSuffixRAMPositionLoop.loop_runs s (pref+ell) labels dst ell (liveForest b hb) xs
      (by rwa [hlen]) (by rwa [hlen]) ht (by rwa [hlen]) (by rwa [hlen]) (by rwa [hlen])
      (prefix_slice s pref b hb ell G hc hm) hl
  have he := source_eq b hb ell G
  change WordsAt Fin.val t dst ((prefixStates b hb ell G).map _) at htl
  rw [he] at htl
  have hids := words_ids t dst _ htl
  rw [List.map_ofFn] at hids
  exact ⟨t,by rwa [hlen] at ht',by rwa [hlen] at htr,hids,by rwa [hlen] at htf,htb⟩

#print axioms prefix_slice
#print axioms positions_runs
end AssemblyP1.CleanSuffixRAMPositions
