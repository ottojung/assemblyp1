import AssemblyP1.CleanRAMRepresentativePairs
import AssemblyP1.CleanRAMStreamStep5

/-! Fixed materialization of the candidate-local source zip. Class IDs
and AC state IDs are separate addressed arrays. The latter index the
four-word terminal payload table (zero row for none). One five-word
histogram item is written per start. The anchor flag is computed during
this same pass, including absent terminals. No source-level map, zip,
or dictionary lookup is a primitive RAM operation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLocalItems
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMLocalHistogram CleanCandidateHistogram CleanFixedTrie
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
open CleanRAMNumeric
open CleanRAMRepresentativePairs (IDsAt)

def TerminalsAt {w : ℕ} (s : State w) (base : ℕ) (a : Array (Option Entry)) : Prop :=
  ∀ i, i<a.size → PayloadAt s (base+4*i) a[i]!

def hit (aid : ℕ) (p : Option Entry) : Bool :=
  p.any (fun e => e.id==aid)

def items (a : Array (Option Entry)) (ids states : List ℕ) : List Item :=
  ids.zip (states.map (fun q => a[q]!))

-- 10 class ptr, 11 state ptr, 12 count, 13 dst, 14 one, 15 four,
-- 16 terminal base, 17 anchor ID+1, 18 five, 23 anchor flag.
def headInstrs : List Instr :=
  [.load 6 11,.bin .mul 0 6 15,.bin .add 0 16 0,.load 5 0,.bin .eq 5 5 17,
   .load 3 10,.store 13 3,.bin .add 1 13 14,.mov 4 14,.mov 2 15]
def hitCode : Code := .branch 5 (.prim (.imm 23 1)) .skip
def advance : List Arith :=
  [.bin .add 10 10 14,.bin .add 11 11 14,.bin .add 13 13 18,.bin .sub 12 12 14]
def body : Code := .seq (block headInstrs)
  (.seq hitCode (.seq CleanRAMCopy.code (block (advance.map Arith.instr))))
def code : Code := .loop 12 body

structure Ready {w : ℕ} (s : State w) (ids states dst left base aid : ℕ) (found : Bool) : Prop where
  idsPtr : regVal s 10=ids
  statesPtr : regVal s 11=states
  remaining : regVal s 12=left
  dstPtr : regVal s 13=dst
  one : regVal s 14=1
  four : regVal s 15=4
  termBase : regVal s 16=base
  anchorID : regVal s 17=aid+1
  five : regVal s 18=5
  anchor : regVal s 23=(if found then 1 else 0)

theorem hit_word {w : ℕ} (aid : ℕ) (p : Option Entry)
    (ha : aid+1<2^w) (hf : payloadWord p ⟨0,by decide⟩<2^w) :
    (encode w (payloadWord p ⟨0,by decide⟩)=encode w (aid+1)) ↔ hit aid p=true := by
  have he : ∀ x y : ℕ,x<2^w → y<2^w → (encode w x=encode w y ↔ x=y) := by
    intro x y hx hy
    constructor
    · intro h
      have hh := congrArg Fin.val h
      rwa [encode_exact _ _ hx,encode_exact _ _ hy] at hh
    · intro h; rw [h]
  rw [he _ _ hf ha]
  cases p <;> simp [payloadWord,hit]

theorem head_runs {w : ℕ} (s : State w) (ids states dst left base aid i q : ℕ)
    (found : Bool) (p : Option Entry)
    (hr : Ready s ids states dst left base aid found)
    (hi : ids<2^w) (hq : states<2^w) (hd : dst+5<2^w)
    (hb : base+4*q+4<2^w)
    (hfit : payloadWord p ⟨0,by decide⟩<2^w)
    (hid : s.mem (encode w ids)=encode w i)
    (hst : s.mem (encode w states)=encode w q)
    (ht : PayloadAt s (base+4*q) p) :
    ∃ u,Runs (block headInstrs) s u 21 ∧ Ready u ids states dst left base aid found ∧
      CleanRAMCopy.Ready u (base+4*q) (dst+1) 4 ∧
      regVal u 5=(if hit aid p then 1 else 0) ∧
      u.mem=Function.update s.mem (encode w dst) (encode w i) ∧ u.bits=s.bits := by
  let a := (Instr.load 6 11).exec s
  have ha6 : regVal a 6=q := by
    change (s.mem (s.get 11)).val=_
    rw [get_of_regVal s 11 states hr.statesPtr hq,hst,encode_exact _ _ (by omega)]
  have ha15 : regVal a 15=4 := by simpa [a,Instr.exec,at_put_other] using hr.four
  let b := (Instr.bin .mul 0 6 15).exec a
  have hb0 : regVal b 0=4*q := by
    change (CleanRAMArithmetic.mul (a.get 6) (a.get 15)).val=_
    rw [mul_exact _ _ (by change regVal a 6*regVal a 15<2^w; rw [ha6,ha15]; omega)]
    change regVal a 6*regVal a 15=_
    rw [ha6,ha15]; omega
  have hb16 : regVal b 16=base := by simpa [b,a,Instr.exec,at_put_other] using hr.termBase
  let c := (Instr.bin .add 0 16 0).exec b
  have hc0 : regVal c 0=base+4*q := by
    change (CleanRAMArithmetic.add (b.get 16) (b.get 0)).val=_
    rw [add_exact _ _ (by change regVal b 16+regVal b 0<2^w; rw [hb16,hb0]; omega)]
    change regVal b 16+regVal b 0=_
    rw [hb16,hb0]
  let e := (Instr.load 5 0).exec c
  have he5 : e.get 5=encode w (payloadWord p ⟨0,by decide⟩) := by
    change c.mem (c.get 0)=_
    rw [get_of_regVal c 0 _ hc0 (by omega)]
    exact ht ⟨0,by decide⟩
  have he17 : regVal e 17=aid+1 := by simpa [e,c,b,a,Instr.exec,at_put_other] using hr.anchorID
  have haid : aid+1<2^w := he17 ▸ (e.get 17).isLt
  have he17w := get_of_regVal e 17 _ he17 haid
  let f := (Instr.bin .eq 5 5 17).exec e
  have hf5 : regVal f 5=(if hit aid p then 1 else 0) := by
    change (encode w (if e.get 5=e.get 17 then 1 else 0)).val=_
    rw [he5,he17w]
    by_cases h : hit aid p=true
    · rw [ite_eq_left ((hit_word aid p haid hfit).mpr h)]
      simp [h,encode_exact _ _ (by omega : 1<2^w)]
    · rw [ite_eq_right (fun he => h ((hit_word aid p haid hfit).mp he))]
      simp [h,encode_exact _ _ (by omega : 0<2^w)]
  have hf10 : regVal f 10=ids := by simpa [f,e,c,b,a,Instr.exec,at_put_other] using hr.idsPtr
  let g := (Instr.load 3 10).exec f
  have hg3 : g.get 3=encode w i := by
    change f.mem (f.get 10)=_
    rw [get_of_regVal f 10 ids hf10 hi]
    exact hid
  have hg13 : regVal g 13=dst := by simpa [g,f,e,c,b,a,Instr.exec,at_put_other] using hr.dstPtr
  let v := (Instr.store 13 3).exec g
  have hvm : v.mem=Function.update s.mem (encode w dst) (encode w i) := by
    change Function.update g.mem (g.get 13) (g.get 3)=_
    rw [get_of_regVal g 13 dst hg13 (by omega),hg3]
    rfl
  have hv13 : regVal v 13=dst := hg13
  have hv14 : regVal v 14=1 := by
    change regVal g 14=_
    simpa [g,f,e,c,b,a,Instr.exec,at_put_other] using hr.one
  let z := (Instr.bin .add 1 13 14).exec v
  have hz1 : regVal z 1=dst+1 := by
    change (CleanRAMArithmetic.add (v.get 13) (v.get 14)).val=_
    rw [add_exact _ _ (by change regVal v 13+regVal v 14<2^w; rw [hv13,hv14]; omega)]
    change regVal v 13+regVal v 14=_
    rw [hv13,hv14]
  let u := execBlock [.mov 4 14,.mov 2 15] z
  have hrun : Runs (block headInstrs) s u 21 := block_runs headInstrs s
  have h0 : regVal u 0=base+4*q := by
    change regVal (z.put 4 (z.get 14) |>.put 2 ((z.put 4 (z.get 14)).get 15)) 0=_
    rw [at_put_other _ _ _ _ (by decide),at_put_other _ _ _ _ (by decide)]
    change regVal (v.put 1 (CleanRAMArithmetic.add (v.get 13) (v.get 14))) 0=_
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal g 0=_
    simpa [g,f,e,Instr.exec,at_put_other] using hc0
  have h1 : regVal u 1=dst+1 := by simpa [u,execBlock,Instr.exec,at_put_other] using hz1
  have h2 : regVal u 2=4 := by
    change ( (z.put 4 (z.get 14)).get 15).val=_
    rw [get_put_other _ _ _ _ (by decide)]
    change regVal (v.put 1 (CleanRAMArithmetic.add (v.get 13) (v.get 14))) 15=_
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal g 15=_
    simpa [g,f,e,c,b,a,Instr.exec,at_put_other] using hr.four
  have h4 : regVal u 4=1 := by
    change regVal (z.put 4 (z.get 14) |>.put 2 ((z.put 4 (z.get 14)).get 15)) 4=_
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal z 14=_
    simpa [z,Instr.exec,at_put_other] using hv14
  have h5 : regVal u 5=(if hit aid p then 1 else 0) := by
    change regVal (z.put 4 (z.get 14) |>.put 2 ((z.put 4 (z.get 14)).get 15)) 5=_
    rw [at_put_other _ _ _ _ (by decide),at_put_other _ _ _ _ (by decide)]
    change regVal (v.put 1 (CleanRAMArithmetic.add (v.get 13) (v.get 14))) 5=_
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal g 5=_
    simpa [g,Instr.exec,at_put_other] using hf5
  have hp (r : Reg) (h : preserves r (block headInstrs)) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hrun h)
  refine ⟨u,hrun,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨h0,h1,h2,h4⟩,h5,hvm,rfl⟩
  · exact (hp 10 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.idsPtr
  · exact (hp 11 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.statesPtr
  · exact (hp 12 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.remaining
  · exact (hp 13 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.dstPtr
  · exact (hp 14 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.one
  · exact (hp 15 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.four
  · exact (hp 16 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.termBase
  · exact (hp 17 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.anchorID
  · exact (hp 18 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.five
  · exact (hp 23 (by simp [headInstrs,block,preserves,preservesInstr])).trans hr.anchor

theorem hit_runs {w : ℕ} (s : State w) (found h : Bool)
    (h23 : regVal s 23=(if found then 1 else 0))
    (h5 : regVal s 5=(if h then 1 else 0)) (hw : 1<2^w) :
    ∃ t,Runs hitCode s t 2 ∧ regVal t 23=(if found || h then 1 else 0) ∧
      (∀ r : Reg,r≠23 → t.get r=s.get r) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  cases h with
  | false =>
    exact ⟨s,Runs.no h5 (Runs.skip s),by simpa using h23,fun _ _=>rfl,rfl,rfl⟩
  | true =>
    let t := (Instr.imm 23 1).exec s
    refine ⟨t,Runs.yes (by change regVal s 5≠0; rw [h5]; decide) (Runs.prim _ s),?_,?_,rfl,rfl⟩
    · simp [t,Instr.exec,encode_exact _ _ hw]
    · intro r hr
      exact get_put_other _ _ _ _ hr

theorem advance_runs {w : ℕ} (s : State w) (ids states dst left base aid : ℕ)
    (found : Bool) (hr : Ready s ids states dst (left+1) base aid found)
    (hi : ids+1<2^w) (hq : states+1<2^w) (hd : dst+5<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 9 ∧
      Ready t (ids+1) (states+1) (dst+5) left base aid found ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 12).isLt
    change regVal s 12<2^w at h
    rw [hr.remaining] at h
    omega
  have hsafe : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.idsPtr,hr.statesPtr,hr.remaining,hr.dstPtr,hr.one,hr.five,hi,hq,hd,hl]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hsafe
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.idsPtr,hr.statesPtr,hr.remaining,hr.dstPtr,hr.one,hr.four,hr.termBase,
      hr.anchorID,hr.five,hr.anchor]

theorem body_runs {w : ℕ} (s : State w) (ids states dst left base aid i q : ℕ)
    (found : Bool) (p : Option Entry)
    (hr : Ready s ids states dst (left+1) base aid found)
    (hi : ids+1<2^w) (hq : states+1<2^w) (hd : dst+5<2^w)
    (hb : base+4*q+4<2^w)
    (hsep : base+4*q+4 ≤ dst ∨ dst+5≤base+4*q)
    (hfit : payloadWord p ⟨0,by decide⟩<2^w)
    (hid : s.mem (encode w ids)=encode w i)
    (hst : s.mem (encode w states)=encode w q)
    (hp : PayloadAt s (base+4*q) p) :
    ∃ t,Runs body s t 84 ∧
      Ready t (ids+1) (states+1) (dst+5) left base aid (found || hit aid p) ∧
      ItemAt t dst (i,p) ∧ (∀ a : Word w,Outside a dst 5 → t.mem a=s.mem a) ∧
      t.bits=s.bits := by
  obtain ⟨u,hu,hur,hcopy,h5,hum,hub⟩ :=
    head_runs s ids states dst (left+1) base aid i q found p hr (by omega) (by omega) hd hb hfit hid hst hp
  obtain ⟨v,hv,hv23,hvr,hvm,hvb⟩ := hit_runs u found (hit aid p) hur.anchor h5 (by omega)
  have hreg (r : Reg) (h : r≠23) : regVal v r=regVal u r := congrArg Fin.val (hvr r h)
  have hvReady : Ready v ids states dst (left+1) base aid (found || hit aid p) :=
    ⟨(hreg 10 (by decide)).trans hur.idsPtr,(hreg 11 (by decide)).trans hur.statesPtr,
      (hreg 12 (by decide)).trans hur.remaining,(hreg 13 (by decide)).trans hur.dstPtr,
      (hreg 14 (by decide)).trans hur.one,(hreg 15 (by decide)).trans hur.four,
      (hreg 16 (by decide)).trans hur.termBase,(hreg 17 (by decide)).trans hur.anchorID,
      (hreg 18 (by decide)).trans hur.five,hv23⟩
  have hvcopy : CleanRAMCopy.Ready v (base+4*q) (dst+1) 4 :=
    ⟨(hreg 0 (by decide)).trans hcopy.source,(hreg 1 (by decide)).trans hcopy.dest,
      (hreg 2 (by decide)).trans hcopy.count,(hreg 4 (by decide)).trans hcopy.one⟩
  obtain ⟨a,ha,_,hac,haf,hab⟩ := CleanRAMCopy.loop_runs v (base+4*q) (dst+1) 4
    hvcopy hb (by omega) (by omega)
  have har (r : Reg) (h : preserves r CleanRAMCopy.code) : regVal a r=regVal v r :=
    congrArg Fin.val (run_frame ha h)
  have hpreg (r : Reg) (h0 : r≠0) (h1 : r≠1) (h2 : r≠2) (h3 : r≠3) :
      preserves r CleanRAMCopy.code := by
    simp [CleanRAMCopy.code,CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block,
      preserves,preservesInstr,h0,h1,h2,h3]
  have hreg' (r : Reg) (h0 : r≠0) (h1 : r≠1) (h2 : r≠2) (h3 : r≠3) :
      regVal a r=regVal v r := har r (hpreg r h0 h1 h2 h3)
  have haReady : Ready a ids states dst (left+1) base aid (found || hit aid p) :=
    ⟨(hreg' 10 (by decide) (by decide) (by decide) (by decide)).trans hvReady.idsPtr,
      (hreg' 11 (by decide) (by decide) (by decide) (by decide)).trans hvReady.statesPtr,
      (hreg' 12 (by decide) (by decide) (by decide) (by decide)).trans hvReady.remaining,
      (hreg' 13 (by decide) (by decide) (by decide) (by decide)).trans hvReady.dstPtr,
      (hreg' 14 (by decide) (by decide) (by decide) (by decide)).trans hvReady.one,
      (hreg' 15 (by decide) (by decide) (by decide) (by decide)).trans hvReady.four,
      (hreg' 16 (by decide) (by decide) (by decide) (by decide)).trans hvReady.termBase,
      (hreg' 17 (by decide) (by decide) (by decide) (by decide)).trans hvReady.anchorID,
      (hreg' 18 (by decide) (by decide) (by decide) (by decide)).trans hvReady.five,
      (hreg' 23 (by decide) (by decide) (by decide) (by decide)).trans hvReady.anchor⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs a ids states dst left base aid _ haReady hi hq hd
  have hframe (b : Word w) (ho : Outside b dst 5) : t.mem b=s.mem b := by
    rw [htm,haf _ (by unfold Outside at *; omega),hvm,hum,Function.update_of_ne]
    intro he
    have hh := congrArg Fin.val he
    rw [encode_exact _ _ (by omega : dst<2^w)] at hh
    unfold Outside at ho
    omega
  refine ⟨t,Runs.seq hu (Runs.seq hv (Runs.seq ha ht)),htr,⟨?_,?_⟩,hframe,
    htb.trans (hab.trans (hvb.trans hub))⟩
  · rw [htm,haf _ (by unfold Outside; rw [encode_exact _ _ (by omega : dst<2^w)]; omega),
      hvm,hum,Function.update_self]
  · intro j
    have hj := j.isLt
    rw [htm,hac j.val hj,hvm,hum,Function.update_of_ne]
    · exact hp j
    · intro he
      have hh := congrArg Fin.val he
      rw [encode_exact _ _ (by omega : base+4*q+j.val<2^w),
        encode_exact _ _ (by omega : dst<2^w)] at hh
      omega

def materialized (a : Array (Option Entry)) (xs : List (ℕ×ℕ)) : List Item :=
  xs.map (fun e => (e.1,a[e.2]!))

theorem ids_frame {w : ℕ} (s t : State w) (ptr : ℕ) (xs : List ℕ)
    (h : IDsAt s ptr xs)
    (hf : ∀ i<xs.length,t.mem (encode w (ptr+i))=s.mem (encode w (ptr+i))) :
    IDsAt t ptr xs := by
  intro i hi
  exact (hf i hi).trans (h i hi)

theorem terminals_frame {w : ℕ} (s t : State w) (base : ℕ) (a : Array (Option Entry))
    (h : TerminalsAt s base a)
    (hf : ∀ i<4*a.size,t.mem (encode w (base+i))=s.mem (encode w (base+i))) :
    TerminalsAt t base a := by
  intro i hi j
  have hj := j.isLt
  rw [show base+4*i+j.val=base+(4*i+j.val) by omega,hf _ (by omega)]
  simpa [Nat.add_assoc] using h i hi j

/-- The fixed loop writes every item and accumulates exactly the Boolean
anchor test, in the original order, without altering any input array. -/
theorem loop_runs {w : ℕ} (s : State w) (ids states dst base aid : ℕ) (found : Bool)
    (xs : List (ℕ×ℕ)) (a : Array (Option Entry))
    (hr : Ready s ids states dst xs.length base aid found)
    (hi : ids+xs.length<2^w) (hs : states+xs.length<2^w)
    (hd : dst+5*xs.length<2^w) (hb : base+4*a.size<2^w)
    (hdi : ids+xs.length ≤ dst ∨ dst+5*xs.length ≤ ids)
    (hds : states+xs.length ≤ dst ∨ dst+5*xs.length ≤ states)
    (hdb : base+4*a.size ≤ dst ∨ dst+5*xs.length ≤ base)
    (hvalid : ∀ e∈xs,e.2<a.size)
    (hfit : ∀ q<a.size,payloadWord a[q]! ⟨0,by decide⟩<2^w)
    (hid : IDsAt s ids (xs.map Prod.fst))
    (hst : IDsAt s states (xs.map Prod.snd))
    (hterm : TerminalsAt s base a) :
    ∃ t,Runs code s t (85*xs.length+1) ∧
      Ready t (ids+xs.length) (states+xs.length) (dst+5*xs.length) 0 base aid
        (found || (xs.any fun e => hit aid a[e.2]!)) ∧
      ItemsAt t dst (materialized a xs) ∧
      (∀ b : Word w,Outside b dst (5*xs.length) → t.mem b=s.mem b) ∧ t.bits=s.bits := by
  induction xs generalizing s ids states dst found with
  | nil =>
    exact ⟨s,Runs.done hr.remaining,by simpa using hr,trivial,fun _ _=>rfl,rfl⟩
  | cons e es ih =>
    have hq := hvalid e (by simp)
    have hid0 : s.mem (encode w ids)=encode w e.1 := by
      have hh := hid 0 (by simp)
      exact hh
    have hst0 : s.mem (encode w states)=encode w e.2 := by
      have hh := hst 0 (by simp)
      exact hh
    obtain ⟨u,hu,hur,hum,huf,hub⟩ :=
      body_runs s ids states dst es.length base aid e.1 e.2 found a[e.2]! hr
        (by simp at hi; omega) (by simp at hs; omega) (by simp at hd; omega)
        (by omega) (by simp at hdb; omega) (hfit _ hq) hid0 hst0 (hterm _ hq)
    have huid : IDsAt u (ids+1) (es.map Prod.fst) := by
      intro i hi'
      have hh := hid (i+1) (by simp at hi' ⊢; omega)
      change s.mem (encode w (ids+(i+1)))=encode w (es.map Prod.fst)[i] at hh
      rw [show ids+(i+1)=ids+1+i by omega] at hh
      rw [huf _ (by unfold Outside; rw [encode_exact _ _ (by simp at hi hi'; omega)]; simp at hdi hi'; omega)]
      exact hh
    have hust : IDsAt u (states+1) (es.map Prod.snd) := by
      intro i hi'
      have hh := hst (i+1) (by simp at hi' ⊢; omega)
      change s.mem (encode w (states+(i+1)))=encode w (es.map Prod.snd)[i] at hh
      rw [show states+(i+1)=states+1+i by omega] at hh
      rw [huf _ (by unfold Outside; rw [encode_exact _ _ (by simp at hs hi'; omega)]; simp at hds hi'; omega)]
      exact hh
    have hut : TerminalsAt u base a := by
      apply terminals_frame s u base a hterm
      intro i hi'
      apply huf
      unfold Outside
      rw [encode_exact _ _ (by omega)]
      simp at hdb
      omega
    obtain ⟨t,ht,htr,htm,htf,htb⟩ :=
      ih u (ids+1) (states+1) (dst+5) (found || hit aid a[e.2]!) hur
        (by simp at hi; omega) (by simp at hs; omega) (by simp at hd; omega)
        (by simp at hdi; omega) (by simp at hds; omega) (by simp at hdb; omega)
        (by intro e' he'; exact hvalid e' (by simp [he'])) huid hust hut
    have hgo : (s.get 12).val≠0 := by change regVal s 12≠0; rw [hr.remaining]; simp
    refine ⟨t,?_,?_,?_,?_,htb.trans hub⟩
    · simpa [code,show 1+84+(85*es.length+1)=85*(es.length+1)+1 by omega] using Runs.more hgo hu ht
    · simpa [List.any_cons,Bool.or_assoc,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
        show 5*(es.length+1)=5+5*es.length by omega] using htr
    · change ItemAt t dst (e.1,a[e.2]!) ∧ ItemsAt t (dst+5) (materialized a es)
      refine ⟨⟨?_,?_⟩,htm⟩
      · rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by simp at hd; omega)]; omega)]
        exact hum.1
      · intro j
        have hj := j.isLt
        rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by simp at hd; omega)]; omega)]
        exact hum.2 j
    · intro q hq'
      exact (htf q (by unfold Outside at *; simp at hq'; omega)).trans
        (huf q (by unfold Outside at *; simp at hq'; omega))

#print axioms loop_runs
#print axioms hit_runs
#print axioms advance_runs
#print axioms body_runs
#print axioms head_runs
end AssemblyP1.CleanRAMLocalItems
