import AssemblyP1.CleanRAMDictionaryBuild

/-! Connect the operational dictionary build to the actual row-major
input and the exact three-way split of the concrete estimator.
No read list is constructed by the RAM program: lists below describe
the contents of its already-present input region. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDictionaryInput
open ResearchQuestions CleanExplicitOutput CleanFullEstimator CleanTripleSplit
open CleanCircularMatcher CleanFixedTrie CleanReadDictionary
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMInput
open CleanRAMPlacement CleanRAMTrieLookup
open CleanRAMDictionaryBlock CleanRAMDictionaryInit CleanRAMDictionaryBuild
open CleanRAMCopy (Outside)

def words {L m : ℕ} (r : Fin m → DNARead L) : List (List (Fin 4)) :=
  List.ofFn (fun i => readWord (r i))

@[simp] theorem words_length {L m : ℕ} (r : Fin m → DNARead L) :
    (words r).length=m := List.length_ofFn

theorem words_uniform {L m : ℕ} (r : Fin m → DNARead L) :
    ∀ v ∈ words r, v.length=L := by
  intro v hv
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
  rw [←hi]
  simp

theorem records_eq {L m : ℕ} (b : Block) (r : Fin m → DNARead L) :
    CleanRAMDictionaryBlock.records b (words r)=CleanReadDictionary.records b r := by
  simp [CleanRAMDictionaryBlock.records,words,CleanReadDictionary.records,List.map_ofFn,Function.comp_def]

theorem words_at {w L m : ℕ} (s : State w) (ptr : ℕ) (r : Fin m → DNARead L)
    (hw : 4≤2^w) (h : ∀ i : Fin m, ReadAt s (ptr+i.val*L) (r i)) :
    WordsAt s ptr L (words r) := by
  intro i j
  let k : Fin m := ⟨i.val,by simpa using i.isLt⟩
  have hi : (words r)[i.val]=readWord (r k) := by
    exact List.getElem_ofFn _
  have hj : j.val<L := by
    have hlen : (words r)[i.val].length=L := by rw [hi]; simp
    have hj' := j.isLt
    change j.val < (words r)[i.val].length at hj'
    rw [hlen] at hj'
    omega
  let q : Fin L := ⟨j.val,hj⟩
  have hval : ((words r)[i.val][j.val]).val=(r k q).val := by
    have he : (words r)[i.val][j.val]=r k q := by
      simp only [words, List.getElem_ofFn, readWord]
      rfl
    exact congrArg Fin.val he
  change cell s.mem (ptr+i.val*L+j.val)=((words r)[i.val][j.val]).val
  rw [hval,cell]
  have he := h k q
  change s.mem (encode w (ptr+i.val*L+j.val))=encode w (r k q).val at he
  rw [he,encode_exact]
  exact lt_of_lt_of_le (r k q).isLt hw

theorem split_first_at {w n L : ℕ} (s : State w) (ptr : ℕ)
    (r : Input n L) (hr : InputRegion s ptr r) (hw : 4≤2^w) :
    WordsAt s ptr L (words (block1 (resize (splitLen_eq n) (readAt r)))) := by
  apply words_at s _ _ hw
  intro i
  let k : Fin n := Fin.cast (splitLen_eq n) (Fin.castAdd (n/3+(n-2*(n/3))) i)
  exact region_read s ptr r hr k

theorem split_second_at {w n L : ℕ} (s : State w) (ptr : ℕ)
    (r : Input n L) (hr : InputRegion s ptr r) (hw : 4≤2^w) :
    WordsAt s (ptr+(n/3)*L) L (words (block2 (resize (splitLen_eq n) (readAt r)))) := by
  apply words_at s _ _ hw
  intro i
  let k : Fin n := Fin.cast (splitLen_eq n) (Fin.natAdd (n/3) (Fin.castAdd (n-2*(n/3)) i))
  have hk : k.val=n/3+i.val := rfl
  have h := region_read s ptr r hr k
  rw [hk,Nat.add_mul,←Nat.add_assoc] at h
  exact h

theorem split_third_at {w n L : ℕ} (s : State w) (ptr : ℕ)
    (r : Input n L) (hr : InputRegion s ptr r) (hw : 4≤2^w) :
    WordsAt s (ptr+2*(n/3)*L) L (words (block3 (resize (splitLen_eq n) (readAt r)))) := by
  apply words_at s _ _ hw
  intro i
  let k : Fin n := Fin.cast (splitLen_eq n) (Fin.natAdd (n/3) (Fin.natAdd (n/3) i))
  have hk : k.val=n/3+(n/3+i.val) := rfl
  have h := region_read s ptr r hr k
  have he : ptr+k.val*L=ptr+2*(n/3)*L+i.val*L := by rw [hk]; ring
  rw [he] at h
  exact h

/-- Actual input adapter: the result is exactly the shared source
dictionary used by the main estimator, with the original input intact. -/
theorem input_build_runs {w n L : ℕ} (s : State w) (root ptr : ℕ)
    (r : Input n L) (hr : Start s root ptr n L) (hin : InputRegion s ptr r)
    (hn : 0<n) (hw : 4≤2^w) (hp0 : root≠0) (hsep : ptr+n*L≤root)
    (hspace : root+8+8*(n*L)<2^w) :
    let u := resize (splitLen_eq n) (readAt r)
    let d := build (sampleRecords (block1 u) (block2 u) (block3 u))
    ∃ t S alloc k,Runs CleanRAMDictionaryInit.code s t k ∧ k≤(121*L+97)*n+129 ∧
      CleanRAMDictionaryBlock.Ready t root (ptr+n*L) L 0 alloc d.next .third ∧
      DictAt t root root alloc d S ∧ CountsBound d n ∧
      root+8≤alloc ∧ alloc≤root+8+8*(n*L) ∧
      (∀ a : Word w,Outside a root (alloc-root) → t.mem a=s.mem a) ∧
      InputRegion t ptr r ∧ t.bits=s.bits := by
  dsimp only
  let u := resize (splitLen_eq n) (readAt r)
  obtain ⟨t,S,alloc,k,hk,hkb,ht,hd,hc,ha,ha',hf,hb⟩ :=
    build_runs s root ptr n L (words (block1 u)) (words (block2 u)) (words (block3 u))
      hr hn (by simp) (by simp) (by simp)
      (words_uniform _) (words_uniform _) (words_uniform _)
      (split_first_at s ptr r hin hw) (split_second_at s ptr r hin hw)
      (split_third_at s ptr r hin hw) hp0 hsep hspace
  simp only [records_eq] at ht hd hc
  have hinput : InputRegion t ptr r := by
    intro i j
    have hi := row_bound (L:=L) i ptr
    have hj := j.isLt
    rw [hf _ (by unfold Outside; left; rw [encode_exact _ _ (by omega)]; omega)]
    exact hin i j
  exact ⟨t,S,alloc,k,hk,hkb,ht,hd,hc,ha,ha',hf,hinput,hb⟩

#print axioms input_build_runs
end AssemblyP1.CleanRAMDictionaryInput
