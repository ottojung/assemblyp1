import AssemblyP1.CleanRAMDictionaryInit

/-! Complete fixed dictionary build on the three row-major sample
blocks. The code allocates its root, derives both split sizes from n,
inserts every read, and assigns exactly the source dictionary IDs. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDictionaryBuild
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanFixedTrie CleanTrieHistogram
open CleanRAMDictionaryBlock CleanRAMDictionaryInit
open CleanRAMTrieLookup CleanRAMTrieLink
open CleanRAMCopy (Outside)

theorem dict_mem {w : ℕ} {s t : State w} {root lo alloc : ℕ} {d : Dictionary} {S : Finset ℕ}
    (hd : DictAt s root lo alloc d S) (he : t.mem=s.mem) : DictAt t root lo alloc d S :=
  ⟨he.symm ▸ hd.tree,hd.nonnull,he.symm ▸ hd.sep,he.symm ▸ hd.nodes,
    hd.packed,hd.below,hd.above⟩

theorem before_words {w : ℕ} {s t : State w} {ptr L lo : ℕ}
    (xs : List (List (Fin 4))) (h : WordsAt s ptr L xs)
    (hL : ∀ v∈xs,v.length=L) (hp : ptr+xs.length*L≤lo) (hlo : lo<2^w)
    (hf : ∀ a : Word w,a.val<lo → t.mem a=s.mem a) :
    WordsAt t ptr L xs := by
  apply words_frame s t _ _ _ h hL
  intro j hj
  apply hf
  rw [encode_exact _ _ (by omega)]
  omega

theorem before_from_outside {w : ℕ} {s t : State w} {lo len : ℕ}
    (hf : ∀ a : Word w,Outside a lo len → t.mem a=s.mem a) :
    ∀ a : Word w,a.val<lo → t.mem a=s.mem a :=
  fun a ha=>hf a (Or.inl ha)

theorem build_runs {w : ℕ} (s : State w) (root ptr n L : ℕ)
    (xs ys zs : List (List (Fin 4)))
    (hr : Start s root ptr n L) (hn : 0<n)
    (hx : xs.length=n/3) (hy : ys.length=n/3) (hz : zs.length=n-2*(n/3))
    (hLx : ∀ v∈xs,v.length=L) (hLy : ∀ v∈ys,v.length=L) (hLz : ∀ v∈zs,v.length=L)
    (hxs : WordsAt s ptr L xs) (hys : WordsAt s (ptr+(n/3)*L) L ys)
    (hzs : WordsAt s (ptr+2*(n/3)*L) L zs)
    (hp0 : root≠0) (hsep : ptr+n*L≤root)
    (hspace : root+8+8*(n*L)<2^w) :
    let d := build (records .first xs++records .second ys++records .third zs)
    ∃ t S alloc k,Runs CleanRAMDictionaryInit.code s t k ∧ k≤(121*L+97)*n+129 ∧
      Ready t root (ptr+n*L) L 0 alloc d.next .third ∧
      DictAt t root root alloc d S ∧ CountsBound d n ∧
      root+8≤alloc ∧ alloc≤root+8+8*(n*L) ∧
      (∀ a : Word w,Outside a root (alloc-root) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  dsimp only
  let a := n/3
  let c := n-2*a
  have hsum : a+a+c=n := by dsimp [a,c]; omega
  have hmul : a*L+a*L+c*L=n*L := by rw [←Nat.add_mul,←Nat.add_mul,hsum]
  have hlen : xs.length+ys.length+zs.length=n := by rw [hx,hy,hz]; exact hsum
  have hxn : xs.length*L=a*L := by rw [hx]
  have hyn : ys.length*L=a*L := by rw [hy]
  have hzn : zs.length*L=c*L := by rw [hz]
  have htrain : 2*a*L=a*L+a*L := by ring
  have hroot : root<2^w := by omega
  have hw : 1<2^w := by omega
  have hnW : n<2^w := hr.count ▸ (s.get 30).isLt
  obtain ⟨u,hu,hur,hus,hud,huf,hub⟩ := init_runs s root ptr n L hr hp0 (by omega)
  have huX : WordsAt u ptr L xs :=
    before_words xs hxs hLx (by omega) hroot (before_from_outside huf)
  obtain ⟨v,S1,alloc1,k1,hv,hk1,hvr,hvd,hvc,hva,hva',hvf,hvb⟩ :=
    fold_runs u root root ptr L (root+8) 0 emptyDict {root} .first xs
      (by rw [hx]; exact hur) hud empty_counts huX hLx
      (by omega) (by omega) (by omega) (by omega) hw
  have hvS := split_frame hv hus
  let d1 := foldBuild (records .first xs) emptyDict
  obtain ⟨q,hq,hqr,hqs,hqm,hqb⟩ :=
    second_setup_runs v root (ptr+a*L) n L alloc1 d1.next
      (by rw [←hxn]; exact hvr) hvS (by omega)
  have hqD : DictAt q root root alloc1 d1 S1 := dict_mem hvd hqm
  have hqF (b : Word w) (hb : Outside b root (alloc1-root)) : q.mem b=s.mem b := by
    have h := hvf b hb
    have hi := huf b (by unfold Outside at *; omega)
    exact (congrFun hqm b).trans (h.trans hi)
  have hqY : WordsAt q (ptr+a*L) L ys :=
    before_words ys hys hLy (by omega) hroot (before_from_outside hqF)
  obtain ⟨r,S2,alloc2,k2,hrun, hk2,hrr,hrd,hrc,hra,hra',hrf,hrb⟩ :=
    fold_runs q root root (ptr+a*L) L alloc1 a d1 S1 .second ys
      (by rw [hy]; exact hqr) hqD (by rw [hx] at hvc; simpa using hvc) hqY hLy
      (by omega) (by omega) (by omega) (by omega) hw
  let d2 := foldBuild (records .second ys) d1
  have hrS := split_frame hrun hqs
  obtain ⟨j,hj,hjr,hjm,hjb⟩ :=
    third_setup_runs r root (ptr+2*a*L) n L alloc2 d2.next
      (by rw [htrain]; rw [hyn] at hrr; simpa [Nat.add_assoc] using hrr) hrS (by omega)
  have hjD : DictAt j root root alloc2 d2 S2 := dict_mem hrd hjm
  have hjF (b : Word w) (hb : Outside b root (alloc2-root)) : j.mem b=s.mem b :=
    (congrFun hjm b).trans ((hrf b hb).trans (hqF b (by unfold Outside at *; omega)))
  have hjZ : WordsAt j (ptr+2*a*L) L zs :=
    before_words zs hzs hLz (by omega) hroot (before_from_outside hjF)
  obtain ⟨t,S3,alloc3,k3,ht,hk3,htr,htd,htc,hta,hta',htf,htb⟩ :=
    fold_runs j root root (ptr+2*a*L) L alloc2 (2*a) d2 S2 .third zs
      (by rw [hz]; exact hjr) hjD (by rw [hy] at hrc; simpa [a, two_mul] using hrc)
      hjZ hLz (by omega) (by omega) (by omega) (by omega) hw
  have hnonempty : records .first xs++records .second ys++records .third zs≠[] := by
    intro he
    have hh := congrArg List.length he
    simp [records] at hh
    rcases hh with ⟨ex,ey,ez⟩
    rw [ex,ey,ez] at hlen
    simp at hlen
    omega
  have hdEq : foldBuild (records .third zs) d2 =
      build (records .first xs++records .second ys++records .third zs) := by
    rw [←fold_emptyDict _ hnonempty]
    simp [foldBuild,List.foldl_append,d2,d1]
  have hpEq : ptr+2*a*L+zs.length*L=ptr+n*L := by omega
  have hnEq : 2*a+zs.length=n := by dsimp [a,c] at *; omega
  rw [hdEq,hpEq] at htr
  rw [hdEq] at htd htc
  rw [hnEq] at htc
  have hcode : Runs CleanRAMDictionaryInit.code s t
      (1+111+(1+k1+(1+5+(1+k2+(1+5+k3))))) :=
    Runs.seq hu (Runs.seq hv (Runs.seq hq (Runs.seq hrun (Runs.seq hj ht))))
  have hkSum : (121*L+97)*xs.length+(121*L+97)*ys.length+(121*L+97)*zs.length =
      (121*L+97)*n := by rw [←Nat.mul_add,←Nat.mul_add,hlen]
  refine ⟨t,S3,alloc3,_,hcode,by omega,htr,htd,htc,by omega,by omega,?_,
    htb.trans (hjb.trans (hrb.trans (hqb.trans (hvb.trans hub))))⟩
  intro b hb
  exact (htf b hb).trans (hjF b (by unfold Outside at *; omega))

#print axioms build_runs
end AssemblyP1.CleanRAMDictionaryBuild

