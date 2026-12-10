import AssemblyP1.CleanSuffixTransitionLayout
import AssemblyP1.CleanSuffixLiveChain
import AssemblyP1.CleanSuffixPrefix

/-! Combine the structural and transition layouts with the actual live
builder state. Once those two operational layouts are proved, this
theorem simultaneously yields the strong invariant and the terminal
chain image bound's semantic premise. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixAppendCompose
open CleanSuffixEndpos CleanSuffixPotential CleanSuffixClassSplit
open CleanSuffixStopSemantics CleanSuffixClassCoverage CleanSuffixLinkThreshold
open CleanSuffixPartitionTransport CleanSuffixIntervalTransport CleanSuffixAppendLayout
open CleanSuffixTransitionLayout CleanSuffixStrongInvariant CleanSuffixLiveIndex
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayBuild CleanSuffixPrefix
open CleanSuffixLiveChain CleanSuffixChainCost
variable {N : ℕ} [NeZero N]

def liveNext (b : Build N) (hb : Valid b) (v : Fin b.live) (d : Fin 4) :
    Option (Fin b.live) :=
  match h : (b.store.toFun (embed b hb v)).next d with
  | none => none
  | some j => some ⟨j.val,hb.1.next_lt _ _ _ v.isLt h⟩

theorem liveNext_map (b : Build N) (hb : Valid b) (v : Fin b.live) (d : Fin 4) :
    (liveNext b hb v d).map (embed b hb) =
      (b.store.toFun (embed b hb v)).next d := by
  unfold liveNext
  split <;> rename_i he <;> simpa [embed] using he.symm

theorem liveNext_some_iff (b : Build N) (hb : Valid b)
    (v j : Fin b.live) (d : Fin 4) :
    liveNext b hb v d=some j ↔
      (b.store.toFun (embed b hb v)).next d=some (embed b hb j) := by
  rw [←liveNext_map]
  cases h : liveNext b hb v d with
  | none => simp
  | some k => simp only [Option.map_some,Option.some.injEq,(embed_inj b hb).eq_iff]

theorem liveNext_none_iff (b : Build N) (hb : Valid b)
    (v : Fin b.live) (d : Fin 4) :
    liveNext b hb v d=none ↔ (b.store.toFun (embed b hb v)).next d=none := by
  rw [←liveNext_map]
  cases h : liveNext b hb v d <;> simp

theorem spelling_iff (b : Build N) (hb : Valid b) (xs : Word)
    (ls : Fin b.live → Word) :
    SpellsLive b hb xs ls ↔
      TransitionCorrect (liveForest b hb) ls xs (liveNext b hb) := by
  constructor
  · intro h v w d hw
    have hh := h v w d hw
    refine ⟨?_,?_⟩
    · rw [seen_iff_substring]
      constructor
      · rintro ⟨j,hj⟩
        exact hh.1.mp ⟨_,(liveNext_some_iff b hb v j d).mp hj⟩
      · intro hs
        obtain ⟨j,hj⟩ := hh.1.mpr hs
        obtain ⟨u,hu,_⟩ := hh.2 j hj
        have he : embed b hb u=j := Fin.ext hu
        exact ⟨u,(liveNext_some_iff b hb v u d).mpr (by rwa [he])⟩
    · intro j hj
      obtain ⟨u,hu,hr⟩ := hh.2 (embed b hb j) ((liveNext_some_iff b hb v j d).mp hj)
      have he : u=j := Fin.ext hu
      rwa [he] at hr
  · intro h v w d hw
    have hh := h v w d hw
    refine ⟨?_,?_⟩
    · rw [←seen_iff_substring]
      constructor
      · rintro ⟨j,hj⟩
        have hn : liveNext b hb v d≠none := by
          intro he
          change (b.store.toFun (embed b hb v)).next d=some j at hj
          rw [(liveNext_none_iff b hb v d).mp he] at hj
          contradiction
        cases he : liveNext b hb v d with
        | none => contradiction
        | some u => exact hh.1.mp ⟨u,he⟩
      · intro hs
        obtain ⟨u,hu⟩ := hh.1.mpr hs
        exact ⟨_,(liveNext_some_iff b hb v u d).mp hu⟩
    · intro j hj
      let u : Fin b.live := ⟨j.val,hb.1.next_lt _ _ _ v.isLt hj⟩
      have he : embed b hb u=j := rfl
      exact ⟨u,rfl,hh.2 u ((liveNext_some_iff b hb v u d).mpr (by rwa [he]))⟩

variable {b b' : Build N} {hb : Valid b} {hb' : Valid b'}
variable {xs z : Word} {c : Fin 4} {ls : Fin b.live → Word} {lt : Fin b'.live → Word}
variable {q : Fin b.live} {emb : Fin b.live → Fin b'.live} {cl : Option (Fin b'.live)}

theorem append_from_layout
    (h : StrongInv b hb xs ls) (hLast : LastStored b) (hLast' : LastStored b')
    (hLen' : b'.len=xs.length+1)
    (hz : RepeatedSuffix xs c z) (hq : Rep (liveForest b hb) ls q z)
    (A : Layout (liveForest b hb) (liveForest b' hb') ls lt xs z c q emb
      (terminal b' hb') cl)
    (B : TransitionLayout ls xs c q emb (terminal b' hb') cl
      (liveNext b hb) (liveNext b' hb'))
    (hIds : ∀ v,embed b' hb' (emb v)=embed b hb v)
    (hPref : ∀ i,i≤xs.length → lastAt b' hb' i=emb (lastAt b hb i)) :
    StrongInv b' hb' (xs++[c]) lt ∧
      ChainImageCover b.store.toFun b'.store.toFun b.last b'.last c := by
  have H := complete_of_strong h
  have hOld := (spelling_iff b hb xs ls).mp h.2.2.2.2.2.2
  have I := new_index A H hz hq
  have hr := rep_class A H hz hq
  have hs := new_seen A H hz
  have hl : b'.len=(xs++[c]).length := by simpa using hLen'
  refine ⟨?_,?_⟩
  · refine ⟨hl,I,?_,?_,new_classRep A H hz hq,?_,?_⟩
    · intro i hi
      by_cases he : i≤xs.length
      · rw [take_append_old xs i c he,hPref i he]
        apply old_prefix_rep A H hz hq _ _ (h.2.2.1 i he)
        rw [List.length_take,Nat.min_eq_left he,lastAt_len b hb i (by rw [h.1]; exact he)]
      · have hi' : i=(xs++[c]).length := by
          simp only [List.length_append,List.length_singleton] at hi ⊢
          omega
        rw [hi',←hl,←terminal_eq_lastAt b' hb' hLast',hl,List.take_length,←A.cur_label]
        exact rep_longest _ _ I _
    · intro v w hw
      exact (seen_iff_substring _ _).mp ((seen_congr ((hr v w).mp hw)).mpr (hs v))
    · intro v hne he
      have hEq := distinct_classes A H hz hq _ _ he
      have hlt := (liveForest b' hb').len_link_lt v hne
      rw [hEq] at hlt
      exact (Nat.lt_irrefl _) hlt
    · exact (spelling_iff b' hb' _ lt).mpr (new_correct A B H hz hq hOld)
  · have hls := longest_terminal b hb hLast xs h.1.symm ls h.2.1 h.2.2.1
    apply chain_image_live b b' hb hb' xs c ls lt H.index I hls A.cur_label
    intro u v w hu hv
    have hn := cross_append A B H hz hq hOld u v w hu hv
    have hn' := (liveNext_some_iff b' hb' (emb u) v c).mp hn
    rwa [hIds] at hn'

#print axioms liveNext_map
#print axioms spelling_iff
#print axioms append_from_layout
end AssemblyP1.CleanSuffixAppendCompose
