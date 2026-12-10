import AssemblyP1.CleanSuffixStopActual

/-! The concrete extension chooses exactly the class-splitting branch
specified by its repeated suffix, with both numeric guards justified. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixActualFrame
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayBuild
open CleanSuffixStepFrame CleanSuffixFinishFrame CleanSuffixStopActual
open CleanSuffixPrefix CleanSuffixLiveIndex CleanSuffixLinkThreshold
open CleanSuffixEndpos CleanSuffixClassSplit CleanSuffixStopSemantics
open CleanSuffixStrongInvariant CleanSuffixPartitionTransport
open CleanSuffixAppendLayout CleanSuffixAppendCompose
variable {N : ℕ} [NeZero N]
variable (b : Build N) (hb : Valid b) (c : Fin 4) (hcap : b.live+2≤N)

structure CaseInfo (xs z : Word) (ls : Fin b.live → Word)
    (q : Fin b.live) (on : Bool) : Prop where
  repeated : RepeatedSuffix xs c z
  rep : Rep (liveForest b hb) ls q z
  frame : Frame b hb c q z on
  split_len : on=true → z.length<(ls q).length
  direct_label : on=false → ls q=z
  direct_finish : on=false →
    finish b c hcap=(setLink (S1 b c hcap) (cur b hcap) (embed b hb q),b.live+1,0)
  clone_finish : on=true →
    finish b c hcap=(setLink (setLink (redirected b hb c hcap q).1 (embed b hb q)
      (clone b hcap)) (cur b hcap) (clone b hcap),b.live+2,(redirected b hb c hcap q).2.2)
  clone_stop : on=true → ∃ p : Fin b.live,
    stop b c hcap=embed b hb p ∧ liveNext b hb p c=some q ∧
    (liveForest b hb).Ancestor p (terminal b hb) ∧ z=ls p++[c]

theorem actual_case (xs : Word) (ls : Fin b.live → Word)
    (hl : LastStored b) (hs : StrongInv b hb xs ls) :
    ∃ z q on, CaseInfo b hb c hcap xs z ls q on := by
  have H := complete_of_strong hs
  rcases actual_stop b hb c hcap xs ls hl hs with ⟨hn,hz⟩|⟨p,q,hp,hn,hz,hr,hnext,hanc⟩
  · let q := (liveForest b hb).root
    have hq : ls q=[] := by
      apply List.eq_nil_of_length_eq_zero
      rw [H.index.longest_length,(liveForest b hb).len_root]
    have hrep : Rep (liveForest b hb) ls q [] := by
      rw [←hq]
      exact rep_longest _ _ H.index _
    have he := root_finish b c hcap hn
    have he' : finish b c hcap=(setLink (S1 b c hcap) (cur b hcap) (embed b hb q),b.live+1,0) := he
    exact ⟨[],q,false,⟨hz,hrep,direct_frame b hb c hcap q [] he',
      by simp,fun _=>hq,fun _=>he',by simp,by simp⟩⟩
  · let z := ls p++[c]
    have hzlen : z.length=(liveForest b hb).len p+1 := by simp [z,H.index.longest_length]
    have hpLen : (S1 b c hcap (stop b c hcap)).len+1=z.length := by
      rw [hp,S1_old_len b hb c hcap p,hzlen]
      rfl
    have hqLen : (S1 b c hcap (embed b hb q)).len=(ls q).length := by
      rw [S1_old_len b hb c hcap q,H.index.longest_length]
      rfl
    by_cases he : z.length=(ls q).length
    · have hlabel : ls q=z := (hr.1.eq_of_length he).symm
      have hfinish := old_direct_finish b hb c hcap q hn (hpLen.trans (he.trans hqLen.symm))
      exact ⟨z,q,false,⟨hz,hr,direct_frame b hb c hcap q z hfinish,
        by simp,fun _=>hlabel,fun _=>hfinish,by simp,by simp⟩⟩
    · have hlt : z.length<(ls q).length := by
        have hle := hr.2.1
        rw [←H.index.longest_length] at hle
        change z.length≤(ls q).length at hle
        exact Nat.lt_of_le_of_ne hle he
      have hg := clone_guards _ _ H.index p q xs c hz.seen hr
      have hlink :
          (S1 b c hcap (S1 b c hcap (embed b hb q)).link).len =
            (liveForest b hb).len ((liveForest b hb).link q) := by
        rw [S1_old_link b hb c hcap q]
        let u := (liveForest b hb).link q
        have hu : embed b hb u=(b.store.toFun (embed b hb q)).link := rfl
        rw [←hu,S1_old_len b hb c hcap u]
        rfl
      have hguard : (S1 b c hcap (S1 b c hcap (embed b hb q)).link).len <
          (S1 b c hcap (stop b c hcap)).len+1 := by rw [hlink,hpLen,hzlen]; exact hg.1
      have hguard' : (S1 b c hcap (stop b c hcap)).len+1<b.len+1 := by
        rw [hpLen,hzlen,hs.1]
        exact hg.2.2
      have hfinish := old_clone_finish b hb c hcap q hn
        (by rw [hpLen,hqLen]; exact he) hguard hguard'
      exact ⟨z,q,true,⟨hz,hr,clone_frame b hb c hcap q z hpLen.symm hfinish,
        fun _=>hlt,by simp,by simp,fun _=>hfinish,fun _=>⟨p,hp,hnext,hanc,rfl⟩⟩⟩

#print axioms actual_case
end AssemblyP1.CleanSuffixActualFrame
