import AssemblyP1.CleanRAMFlattenLetters

/-! Dequeue and process one trie node, then advance the FIFO head.
The pending queue is the only loop guard; no source tree size is
computed by the program. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFlattenBody
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanFixedTrie CleanTrieFlatten CleanTrieFIFO CleanACBuild
open CleanRAMTrieLookup CleanRAMFlattenLayout
open CleanRAMFlattenLetters CleanRAMLocalHistogram
open CleanRAMACFail (HeaderAt)
open CleanRAMACTransition (ChildAt)
open CleanRAMCopy (Outside)

abbrev Mem (w : ℕ) := Word w → Word w

structure Ready {w : ℕ} (s : State w) (l : Layout w) (i left : ℕ) : Prop where
  head : regVal s 17=l.queue+i
  rawHead : regVal s 19=l.raw+6*i
  queueTail : regVal s 20=l.queue+(i+left)
  rawTail : regVal s 21=l.raw+6*(i+left)
  tail : regVal s 22=i+left
  indexReg : regVal s 25=i
  one : regVal s 27=1
  six : regVal s 28=6
  termHead : regVal s 29=l.term+4*i
  count : regVal s 30=left

def RowAt {w : ℕ} (s : State w) (l : Layout w) (i : ℕ) (r : Node×Option Entry) : Prop :=
  HeaderAt s (l.raw+6*i) r.1 ∧ ChildAt s (l.raw+6*i) r.1 ∧
    PayloadAt s (l.term+4*i) r.2

def RowsAt {w : ℕ} (s : State w) (l : Layout w) (i : ℕ) (rs : List (Node×Option Entry)) : Prop :=
  ∀ k : Fin rs.length,RowAt s l (i+k.val) rs[k]

def PriorFrame {w : ℕ} (s t : State w) (l : Layout w) (i : ℕ) : Prop :=
  ∀ x : Word w,(l.raw≤x.val ∧ x.val<l.raw+6*i) ∨
    (l.term≤x.val ∧ x.val<l.term+4*i) → t.mem x=s.mem x

def advance : List Arith :=
  [.bin .add 17 17 27,.bin .add 19 19 28,.imm 18 4,.bin .add 29 29 18,
   .bin .add 25 25 27,.bin .sub 30 22 25]
def code : Code := .seq (.prim (.load 24 17))
  (.seq allCode (.seq CleanRAMFlattenPayload.code (block (advance.map Arith.instr))))

theorem jobs_head {w : ℕ} (s : State w) (m : Mem w) (l : Layout w) (i : ℕ)
    (j : Job Entry) (js : List (Job Entry)) (h : JobsAt s m l i (j::js)) :
    JobAt s m l i j := by
  simpa using h ⟨0,by simp⟩

theorem jobs_tail {w : ℕ} (s : State w) (m : Mem w) (l : Layout w) (i : ℕ)
    (j : Job Entry) (js : List (Job Entry)) (h : JobsAt s m l i (j::js)) :
    JobsAt s m l (i+1) js := by
  intro k
  have hk := h ⟨k.val+1,by simp⟩
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hk

theorem jobs_nonempty {w : ℕ} {s : State w} {m : Mem w} {l : Layout w} {i : ℕ}
    {js : List (Job Entry)} (h : JobsAt s m l i js) :
    ∀ j∈js,nonempty j.tree := by
  intro j hj
  obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp hj
  obtain ⟨p,hp,_,_,_⟩ := h ⟨k,hk⟩
  change SourceJob m l p js[k] at hp
  rw [hget] at hp
  apply (CleanTrieContract.nonempty_iff _).mpr
  intro he
  have ht := hp.tree
  rw [he] at ht
  exact hp.nonnull ht

theorem all_preserves_head : preserves 17 allCode := by
  simp [allCode,CleanRAMFlattenChild.code,CleanRAMFlattenChild.readCode,
    CleanRAMFlattenChild.setup,CleanRAMFlattenChild.yesCode,CleanRAMFlattenChild.enqueueHead,
    CleanRAMFlattenChild.advance,block,preserves,preservesInstr,Arith.instr]

theorem payload_frame_job {w : ℕ} {s t : State w} {m : Mem w} {l : Layout w}
    {i k : ℕ} {j : Job Entry} (hk : k<l.cap)
    (h : JobAt s m l k j)
    (hf : ∀ x : Word w,Outside x (l.term+4*i) 4 → t.mem x=s.mem x) :
    JobAt t m l k j := by
  have hraw := l.termOrder
  have hq := l.rawOrder
  have hw := l.fits
  obtain ⟨p,hp,h1,h2,h3⟩ := h
  refine ⟨p,hp,?_,?_,?_⟩
  · rw [hf _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
    exact h1
  · rw [hf _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
    exact h2
  · rw [hf _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
    exact h3

theorem advance_runs {w : ℕ} (s : State w) (l : Layout w) (i p next : ℕ)
    (hnext : i+1≤next) (hcap : next<l.cap)
    (hr : CleanRAMFlattenChild.Ready s l.queue l.raw i p (l.term+4*i) next)
    (h17 : regVal s 17=l.queue+i) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 13 ∧
      Ready t l (i+1) (next-(i+1)) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hq := l.rawOrder
  have hraw := l.termOrder
  have hw := l.fits
  have h1 : l.queue+i+1<2^w := by omega
  have h2 : l.raw+6*i+6<2^w := by omega
  have h3 : 4<2^w := by omega
  have h4 : l.term+4*i+4<2^w := by omega
  have h5 : i+1<2^w := by omega
  have h6 : next-(i+1)<2^w := by omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,h17,
      hr.row,hr.one,hr.six,hr.term,hr.indexReg,hr.nextReg,h1,h2,h3,h4,h5,h6]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hs
  have he : i+1+(next-(i+1))=next := by omega
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h17,hr.row,hr.one,hr.six,hr.term,hr.indexReg,hr.nextReg,
      hr.queueTail,hr.rawTail,Nat.mul_succ,Nat.add_assoc,he]

theorem body_runs {w : ℕ} (s : State w) (m : Mem w) (l : Layout w)
    (i : ℕ) (j : Job Entry) (js : List (Job Entry))
    (hr : Ready s l i (j::js).length)
    (hs : SourceAt s m l) (hjobs : JobsAt s m l i (j::js))
    (hcap : i+weight (j::js)<l.cap) :
    let next := i+1+js.length
    let pending := js++children j i
    ∃ t k,Runs code s t k ∧ k≤212 ∧
      Ready t l (i+1) pending.length ∧
      SourceAt t m l ∧ JobsAt t m l (i+1) pending ∧
      RowAt t l i (row j i next) ∧
      PriorFrame s t l i ∧ GlobalFrame s t l ∧ t.bits=s.bits := by
  dsimp only
  have hnon := jobs_nonempty hjobs
  have hjnon := hnon j (by simp)
  have hjs : ∀ x∈js,nonempty x.tree := fun x hx=>hnon x (by simp [hx])
  have hchild := children_weight j i hjnon
  have hjlen := CleanTrieTrace.nonempty_le_weight js hjs
  have hclen := CleanTrieTrace.nonempty_le_weight (children j i) (children_nonempty j i)
  have hcap' : i+1+js.length+(children j i).length<l.cap := by
    rw [weight_cons] at hcap
    omega
  have hq := l.rawOrder
  have hraw := l.termOrder
  have hw := l.fits
  have hsrc := l.queueOrder
  have hhead := jobs_head s m l i j js hjobs
  obtain ⟨p,hp,hqp,hh,hl⟩ := hhead
  have hpreg := source_job_region hp
  have hpf := nonnull_node m p j.tree hp.tree hp.nonnull
  let u := (Instr.load 24 17).exec s
  have hu : Runs (.prim (.load 24 17)) s u 1 := Runs.prim _ _
  have hu24 : regVal u 24=p := by
    change (s.mem (s.get 17)).val=_
    rw [get_of_regVal s 17 _ hr.head (by omega),hqp,encode_exact _ _ (by omega)]
  have huReady : CleanRAMFlattenChild.Ready u l.queue l.raw i p (l.term+4*i) (i+1+js.length) := by
    refine ⟨?_,?_,?_,?_,hu24,?_,?_,?_,?_⟩
    · simpa [u,Instr.exec,at_put_other] using hr.rawHead
    · simpa [u,Instr.exec,at_put_other,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr.queueTail
    · simpa [u,Instr.exec,at_put_other,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr.rawTail
    · simpa [u,Instr.exec,at_put_other,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr.tail
    · simpa [u,Instr.exec,at_put_other] using hr.indexReg
    · simpa [u,Instr.exec,at_put_other] using hr.one
    · simpa [u,Instr.exec,at_put_other] using hr.six
    · simpa [u,Instr.exec,at_put_other] using hr.termHead
  obtain ⟨v,kv,hv,hkv,hvr,hvs,hvc,hvj,hvf,hvx,hvg,hvb⟩ :=
    all_runs u m l i p j js hp hs ⟨p,hp,hqp,hh,hl⟩
      (jobs_tail s m l i j js hjobs) hcap' huReady
  have hv17 : regVal v 17=l.queue+i :=
    (congrArg Fin.val (run_frame hv all_preserves_head)).trans
      (by change regVal (s.put 24 (s.mem (s.get 17))) 17=_; rw [at_put_other _ _ _ _ (by decide)]; exact hr.head)
  obtain ⟨z,kz,hz,hkz,hzp,hzf,hzb⟩ :=
    CleanRAMFlattenPayload.payload_runs v p (l.term+4*i) (value j.tree)
      hpf (by omega) (by omega) (source_terminal hvs hp) hvr.ptr hvr.term
  have hreg (r : Reg) (h : 5<r.val) : regVal z r=regVal v r :=
    congrArg Fin.val (run_frame hz (CleanRAMFlattenPayload.preserves_high r h))
  have hzReady : CleanRAMFlattenChild.Ready z l.queue l.raw i p (l.term+4*i)
      (i+1+js.length+(children j i).length) :=
    ⟨(hreg 19 (by decide)).trans hvr.row,(hreg 20 (by decide)).trans hvr.queueTail,
      (hreg 21 (by decide)).trans hvr.rawTail,(hreg 22 (by decide)).trans hvr.nextReg,
      (hreg 24 (by decide)).trans hvr.ptr,(hreg 25 (by decide)).trans hvr.indexReg,
      (hreg 27 (by decide)).trans hvr.one,(hreg 28 (by decide)).trans hvr.six,
      (hreg 29 (by decide)).trans hvr.term⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs z l i p _ (by omega) hcap' hzReady
    ((hreg 17 (by decide)).trans hv17)
  have htr' : Ready t l (i+1) (js++children j i).length := by
    have he : i+1+js.length+(children j i).length-(i+1)=(js++children j i).length := by simp; omega
    rwa [he] at htr
  have htSource : SourceAt t m l := by
    intro x hx hy
    rw [htm,hzf _ (by left; omega)]
    exact hvs x hx hy
  have htJobs : JobsAt t m l (i+1) (js++children j i) := by
    intro k
    have hk := k.isLt
    have hvj' := hvj k
    have hzj := payload_frame_job (i:=i) (by simp at hk; omega) hvj' hzf
    obtain ⟨p',hp',ha,hb,hc⟩ := hzj
    exact ⟨p',hp',by rw [htm]; exact ha,by rw [htm]; exact hb,by rw [htm]; exact hc⟩
  have hzcur := payload_frame_job (i:=i) (k:=i) (by omega) hvc hzf
  obtain ⟨_,_,_,hzparent,hzlast⟩ := hzcur
  have htRow : RowAt t l i (row j i (i+1+js.length)) := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · rw [htm]; exact hzparent
    · rw [htm]; exact hzlast
    · intro a
      have ha := a.isLt
      rw [htm,hzf _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
      exact hvf a ha
    · intro a
      rw [htm]
      exact hzp a
  have hprior : PriorFrame s t l i := by
    intro x hx
    rw [htm,hzf _ (by unfold Outside; omega)]
    exact hvx x (by omega)
  have hglobal : GlobalFrame s t l := by
    intro x hx
    rw [htm,hzf _ (by unfold Outside; omega)]
    exact hvg x hx
  exact ⟨t,_,Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),by omega,
    htr',htSource,htJobs,htRow,hprior,hglobal,htb.trans (hzb.trans hvb)⟩

#print axioms body_runs
end AssemblyP1.CleanRAMFlattenBody

