import AssemblyP1.CleanSuffixPrefix
import AssemblyP1.CleanSuffixClassCoverage

/-! The potential argument on live old and new forests. No common
labelling of unused slots, or preservation of an old clone label in
the new forest, is required. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixLiveChain
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayBuild
open CleanSuffixLinkThreshold CleanSuffixLiveIndex CleanSuffixPrefix
open CleanSuffixWalkTrace CleanSuffixChainCost
open CleanSuffixClassSplit CleanSuffixStopSemantics
variable {N : ℕ} [NeZero N]

theorem embed_inj (b : Build N) (hb : Valid b) :
    Function.Injective (embed b hb) := by
  intro u v h
  exact Fin.ext (congrArg (fun i : Fin N => i.val) h)

theorem embed_iter (b : Build N) (hb : Valid b) (v : Fin b.live) (k : ℕ) :
    embed b hb ((liveForest b hb).link^[k] v) =
      (fun u => (b.store.toFun u).link)^[k] (embed b hb v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    rfl

theorem embed_terminal (b : Build N) (hb : Valid b) :
    embed b hb (terminal b hb)=b.last := rfl

theorem mem_chain_iff (b : Build N) (hb : Valid b) (u : Fin b.live) :
    embed b hb u ∈ ancestors b.store.toFun b.last ↔
      (liveForest b hb).Ancestor u (terminal b hb) := by
  rw [mem_ancestors]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,embed_inj b hb ?_⟩
    rw [embed_iter,embed_terminal,h]
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rw [←embed_terminal b hb,←embed_iter,h]

theorem live_of_chain (b : Build N) (hb : Valid b) {u : Fin N}
    (hu : u ∈ ancestors b.store.toFun b.last) :
    ∃ v : Fin b.live, embed b hb v=u ∧
      (liveForest b hb).Ancestor v (terminal b hb) := by
  obtain ⟨k,h⟩ := (mem_ancestors _ _ _).mp hu
  refine ⟨(liveForest b hb).link^[k] (terminal b hb),?_,⟨k,rfl⟩⟩
  rw [embed_iter,embed_terminal,h]

/-- Semantic reduction of the operational chain-image condition.
Only old/new live-state labels and the actual cross-append transition
property appear in the hypotheses. -/
theorem chain_image_live
    (b b' : Build N) (hb : Valid b) (hb' : Valid b')
    (xs : Word) (c : Fin 4)
    (ls : Fin b.live → Word) (lt : Fin b'.live → Word)
    (hs : IsSubstringIndex (liveForest b hb) ls)
    (ht : IsSubstringIndex (liveForest b' hb') lt)
    (hsLast : ls (terminal b hb)=xs)
    (htLast : lt (terminal b' hb')=xs++[c])
    (hnext : ∀ (u : Fin b.live) (v : Fin b'.live) (z : Word),
      Rep (liveForest b hb) ls u z →
      Rep (liveForest b' hb') lt v (z++[c]) →
      (b'.store.toFun (embed b hb u)).next c=some (embed b' hb' v)) :
    ChainImageCover b.store.toFun b'.store.toFun b.last b'.last c := by
  intro j hj hjne
  obtain ⟨v,rfl,hv⟩ := live_of_chain b' hb' hj
  have hne : v≠(liveForest b' hb').root := by
    intro h
    subst v
    exact hjne rfl
  have hwne : lt v≠[] := by
    intro h
    have hlen := ht.longest_length v
    rw [h] at hlen
    have hlt := (liveForest b' hb').len_link_lt v hne
    simp at hlen
    omega
  have hw : lt v <:+ xs++[c] := by
    rw [←htLast]
    exact longest_ancestor_suffix ht hv
  obtain ⟨z,hz,hzs⟩ := fresh_nonempty_snoc ((fresh_iff_suffix _ _ _).mpr hw) hwne
  let u := (liveForest b hb).threshold (terminal b hb) z.length
  have hp : Rep (liveForest b hb) ls (terminal b hb) (xs.take xs.length) := by
    rw [List.take_length,←hsLast]
    exact rep_longest _ _ hs _
  have hr := threshold_rep hs hp hzs.length_le (le_refl xs.length)
  rw [List.take_length,←(List.suffix_iff_eq_drop.mp hzs)] at hr
  have hlen : z.length ≤ (liveForest b hb).len (terminal b hb) :=
    hzs.length_le.trans (by rw [←hsLast,hs.longest_length])
  refine ⟨embed b hb u,(mem_chain_iff b hb u).mpr
    ((liveForest b hb).threshold_ancestor hlen),?_⟩
  apply hnext u v z hr
  rw [←hz]
  exact rep_longest _ _ ht _
  
#print axioms embed_iter
#print axioms live_of_chain
#print axioms chain_image_live
end AssemblyP1.CleanSuffixLiveChain
