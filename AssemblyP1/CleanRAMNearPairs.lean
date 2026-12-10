import AssemblyP1.CleanRAMNearAttempt
import AssemblyP1.CleanRAMNumeric
import AssemblyP1.CleanNearLengthScan

/-! Outer loop over the actual consecutive disjoint read pairs. Every
pair invokes the fixed placement grid, with an explicit candidate evaluator
contract. No list of pairs or candidates is materialized by the RAM driver.
The input pair region and controller state are preserved by each evaluator. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearPairs
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame CleanRAMNumeric
open CleanRAMNearGrid CleanRAMNearAttempt CleanRAMPlacement CleanRAMCopy
open ResearchQuestions CleanPlacementScan CleanNearEnumerator

-- 10/12 pair read pointers, 11 candidate scratch, 13=L, 18 pairs left,
-- 19=1, 23=rmax. The grid uses 14..17.
def setup : List Instr := [.bin .add 14 13 19,.mov 16 23]
def advancePair : List Arith :=
  [.bin .add 0 13 13,.bin .add 10 10 0,.bin .add 12 12 0,.bin .sub 18 18 19]
def pairsCode (eval : Code) : Code :=
  .loop 18 (.seq (block setup) (.seq (outer (CleanRAMNearAttempt.code eval)) (acode advancePair)))

def PairMem {w L : ℕ} (s : State w) (base : ℕ) : List (DNARead L × DNARead L) → Prop
  | [] => True
  | p::ps => ReadAt s base p.1 ∧ ReadAt s (base+L) p.2 ∧ PairMem s (base+2*L) ps

theorem pairMem_frame {w L : ℕ} (s t : State w) (base : ℕ) (ps : List (DNARead L × DNARead L))
    (hp : PairMem s base ps)
    (hf : ∀ i<2*L*ps.length,t.mem (encode w (base+i))=s.mem (encode w (base+i))) :
    PairMem t base ps := by
  induction ps generalizing base with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,?_,?_⟩
    · intro j
      have he := j.isLt
      have hb : j.val<2*L*(p::ps).length := by rw [List.length_cons,Nat.mul_succ]; omega
      rw [hf j.val hb]
      exact hp.1 j
    · intro j
      have he := j.isLt
      have hb : L+j.val<2*L*(p::ps).length := by rw [List.length_cons,Nat.mul_succ]; omega
      rw [show base+L+j.val=base+(L+j.val) by omega,hf (L+j.val) hb]
      simpa [Nat.add_assoc] using hp.2.1 j
    · apply ih (base+2*L) hp.2.2
      intro i hi
      rw [show base+2*L+i=base+(2*L+i) by omega]
      apply hf
      rw [List.length_cons,Nat.mul_succ]
      omega

structure PairReady {w : ℕ} (s : State w) (base dst L r left : ℕ) : Prop where
  first : regVal s 10=base
  second : regVal s 12=base+L
  output : regVal s 11=dst
  len : regVal s 13=L
  count : regVal s 18=left
  one : regVal s 19=1
  cap : regVal s 23=r

def PairStable {w : ℕ} {A : Type} (P : State w → A → Prop) : Prop :=
  ∀ s t a,t.mem=s.mem → t.bits=s.bits →
    (∀ j : Reg,10≤j.val → j≠10 → j≠12 → j≠14 → j≠15 → j≠16 → j≠17 → j≠18 → t.get j=s.get j) →
    P s a → P t a

def WithPair {w L : ℕ} {A : Type} (P : State w → A → Prop) (base r : ℕ)
    (ps : List (DNARead L × DNARead L)) (s : State w) (a : A) : Prop :=
  P s a ∧ PairMem s base ps ∧ regVal s 18=ps.length ∧ regVal s 23=r ∧
    regVal s 13=L ∧ regVal s 19=1

theorem with_stable {w L : ℕ} {A : Type} {P : State w → A → Prop}
    (hP : PairStable P) (base r : ℕ) (ps : List (DNARead L × DNARead L)) :
    Stable (WithPair P base r ps) := by
  intro s t a hm hb hreg hI
  have hv (j : Reg) (h14 : j≠14) (h15 : j≠15) (h16 : j≠16) (h17 : j≠17) :
      regVal t j=regVal s j := congrArg Fin.val (hreg j h14 h15 h16 h17)
  exact ⟨hP s t a hm hb (fun j _ _ _ h14 h15 h16 h17 _=>hreg j h14 h15 h16 h17) hI.1,
    pairMem_frame s t base ps hI.2.1 (fun _ _=>congrFun hm _),
    (hv 18 (by decide) (by decide) (by decide) (by decide)).trans hI.2.2.1,
    (hv 23 (by decide) (by decide) (by decide) (by decide)).trans hI.2.2.2.1,
    (hv 13 (by decide) (by decide) (by decide) (by decide)).trans hI.2.2.2.2.1,
    (hv 19 (by decide) (by decide) (by decide) (by decide)).trans hI.2.2.2.2.2⟩

theorem with_placement_stable {w L dst : ℕ} {A : Type} {P : State w → A → Prop}
    (hP : PlacementStable P dst L) (base r : ℕ) (ps : List (DNARead L × DNARead L))
    (hf : base+2*L*ps.length<2^w)
    (hsep : base+2*L*ps.length ≤ dst ∨ dst+2*L ≤ base) :
    PlacementStable (WithPair P base r ps) dst L := by
  intro s t a hm hb hreg hI
  have hv (j : Reg) (hj : 10≤j.val) : regVal t j=regVal s j := congrArg Fin.val (hreg j hj)
  refine ⟨hP s t a hm hb hreg hI.1,?_,
    (hv 18 (by decide)).trans hI.2.2.1,(hv 23 (by decide)).trans hI.2.2.2.1,
    (hv 13 (by decide)).trans hI.2.2.2.2.1,(hv 19 (by decide)).trans hI.2.2.2.2.2⟩
  apply pairMem_frame s t base ps hI.2.1
  intro i hi
  apply hm
  unfold Outside
  rw [encode_exact _ _ (by omega)]
  omega

theorem setup_runs {w : ℕ} {A : Type} {P : State w → A → Prop}
    (hP : PairStable P) (s : State w) (a : A) (base dst L r left : ℕ)
    (hfit : L+1<2^w) (hr : PairReady s base dst L r left) (hI : P s a) :
    ∃ t,Runs (block setup) s t 5 ∧ PairReady t base dst L r left ∧
      Ready t L (L+1) (regVal t 15) r (regVal t 17) ∧ t.mem=s.mem ∧ P t a := by
  let u := (Instr.bin .add 14 13 19).exec s
  let t := (Instr.mov 16 23).exec u
  have hu14 : regVal u 14=L+1 := by
    change (CleanRAMArithmetic.add (s.get 13) (s.get 19)).val=_
    rw [add_exact _ _ (by change regVal s 13+regVal s 19<2^w; rw [hr.len,hr.one]; exact hfit)]
    change regVal s 13+regVal s 19=_
    rw [hr.len,hr.one]
  have ht14 : regVal t 14=L+1 := by simpa [t,Instr.exec,at_put_other] using hu14
  have ht16 : regVal t 16=r := by
    change regVal u 23=r
    simpa [u,Instr.exec,at_put_other] using hr.cap
  have hrun : Runs (block setup) s t 5 := block_runs setup s
  have hreg (j : Reg) (h14 : j≠14) (h16 : j≠16) : t.get j=s.get j :=
    run_frame hrun (by simp [setup,block,preserves,preservesInstr,h14,h16])
  have hv (j : Reg) (h14 : j≠14) (h16 : j≠16) : regVal t j=regVal s j :=
    congrArg Fin.val (hreg j h14 h16)
  have htr : PairReady t base dst L r left :=
    ⟨(hv 10 (by decide) (by decide)).trans hr.first,(hv 12 (by decide) (by decide)).trans hr.second,
      (hv 11 (by decide) (by decide)).trans hr.output,(hv 13 (by decide) (by decide)).trans hr.len,
      (hv 18 (by decide) (by decide)).trans hr.count,(hv 19 (by decide) (by decide)).trans hr.one,
      (hv 23 (by decide) (by decide)).trans hr.cap⟩
  exact ⟨t,hrun,htr,⟨htr.len,ht14,rfl,ht16,rfl,htr.one⟩,rfl,
    hP s t a rfl rfl (fun j _ _ _ h14 _ h16 _ _=>hreg j h14 h16) hI⟩

theorem advance_runs {w : ℕ} {A : Type} {P : State w → A → Prop}
    (hP : PairStable P) (s : State w) (a : A) (base dst L r left : ℕ)
    (hfit : base+3*L<2^w) (hr : PairReady s base dst L r (left+1)) (hI : P s a) :
    ∃ t,Runs (acode advancePair) s t 9 ∧ PairReady t (base+2*L) dst L r left ∧
      t.mem=s.mem ∧ P t a := by
  obtain ⟨h10,h12,h11,h13,h18,h19,h23⟩ := hr
  have hleft : left+1<2^w := h18 ▸ (s.get 18).isLt
  have hs : Safe w advancePair (regVal s) := by
    simp [advancePair,Safe,Arith.result,Arith.update,Arith.dst,natEval,h10,h12,h13,h18,h19]
    omega
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advancePair s hs
  have htr : PairReady t (base+2*L) dst L r left := by
    constructor <;> rw [hv] <;>
      simp [advancePair,calculate,Arith.result,Arith.update,Arith.dst,natEval,h10,h12,h11,h13,h18,h19,h23] <;> omega
  refine ⟨t,ht,htr,hm,hP s t a hm hb ?_ hI⟩
  intro j hj h10' h12' _ _ _ _ h18'
  have h0 : j≠0 := by intro he; rw [he] at hj; omega
  exact run_frame ht (by simp [advancePair,Arith.instr,block,preserves,preservesInstr,h0,h10',h12',h18'])

def EvalAll {w L : ℕ} {A : Type} (P : State w → A → Prop) (r dst : ℕ)
    (step : A → (Σ h : ℕ,DNARead h) → A) (eval : Code) (budget : ℕ)
    (allowed : List (DNARead L × DNARead L)) (limit : ℕ) : Prop :=
  ∀ (base : ℕ) (p : DNARead L × DNARead L) (ps : List (DNARead L × DNARead L)),
    p∈allowed → base+2*L*(p::ps).length≤ limit →
    EvalContract (WithPair P base r (p::ps)) base (base+L) dst (L+r) p.1 p.2 step eval budget

theorem pairs_runs {w L : ℕ} {A : Type} (P : State w → A → Prop)
    (r dst : ℕ) (step : A → (Σ h : ℕ,DNARead h) → A) (eval : Code) (budget : ℕ)
    (hP : PairStable P) (hplace : PlacementStable P dst L)
    (allowed : List (DNARead L × DNARead L)) (limit : ℕ)
    (heval : EvalAll (L:=L) P r dst step eval budget allowed limit)
    (hw : 4≤2^w) (hf : 2*L+1<2^w) (hdst : dst+2*L<2^w) (hrmax : r≤L)
    (s : State w) (a : A) (base : ℕ) (ps : List (DNARead L × DNARead L))
    (hfit : base+2*L*ps.length+L<2^w)
    (hsep : base+2*L*ps.length ≤ dst ∨ dst+2*L ≤ base)
    (hr : PairReady s base dst L r ps.length)
    (hmem : PairMem s base ps) (hallowed : ∀ p∈ps,p∈allowed)
    (hlimit : base+2*L*ps.length≤ limit) (hI : P s a) :
    ∃ t k,Runs (pairsCode eval) s t k ∧
      P t ((ps.flatMap (fun p=>nearCandidatesScan L r p.1 p.2)).foldl step a) ∧
      PairReady t (base+2*L*ps.length) dst L r 0 ∧
      k≤ps.length*(r*L*(36*L+62+budget)+16*r+18)+1 := by
  induction ps generalizing s a base with
  | nil => exact ⟨s,1,Runs.done hr.count,hI,by simpa using hr,by simp⟩
  | cons p ps ih =>
    have hlen : base+2*L*(p::ps).length=base+2*L+2*L*ps.length := by
      simp [Nat.mul_succ]; omega
    have hfit' : base+2*L+2*L*ps.length+L<2^w := by rw [hlen] at hfit; exact hfit
    have hsep' : base+2*L+2*L*ps.length ≤ dst ∨ dst+2*L ≤ base := by rwa [hlen] at hsep
    obtain ⟨u,hu,hur,hgrid,hum,huI⟩ := setup_runs hP s a base dst L r (p::ps).length (by omega) hr hI
    have humem : PairMem u base (p::ps) := pairMem_frame s u base _ hmem (fun _ _=>congrFun hum _)
    have huP : WithPair P base r (p::ps) u a :=
      ⟨huI,humem,hur.count,hur.cap,hur.len,hur.one⟩
    have huInv : Inv (WithPair P base r (p::ps)) base (base+L) dst p.1 p.2 u a :=
      ⟨⟨hur.first,hur.output,hur.second,humem.1,humem.2.1⟩,huP⟩
    obtain ⟨v,kv,hv,hvI,hkv⟩ := pair_runs (WithPair P base r (p::ps)) base (base+L) dst p.1 p.2
      step eval budget r (regVal u 15) (regVal u 17) u a hw hf
      (by omega) (by omega) hdst (by omega) (by omega)
      (with_placement_stable hplace base r (p::ps) (by omega) hsep)
      (with_stable hP base r (p::ps)) (heval base p ps (hallowed p (by simp)) hlimit) hrmax hgrid huInv
    have hvr : PairReady v base dst L r (ps.length+1) :=
      ⟨hvI.1.first,hvI.1.second,hvI.1.output,hvI.2.2.2.2.2.1,
        hvI.2.2.2.1,hvI.2.2.2.2.2.2,hvI.2.2.2.2.1⟩
    obtain ⟨b,hb,hbr,hbm,hbP⟩ := advance_runs hP v _ base dst L r ps.length (by omega) hvr hvI.2.1
    have hbmem : PairMem b (base+2*L) ps :=
      pairMem_frame v b _ ps hvI.2.2.1.2.2 (fun _ _=>congrFun hbm _)
    obtain ⟨t,k,ht,htP,htr,hk⟩ := ih b _ (base+2*L) (by omega) (by omega) hbr hbmem (fun p hp=>hallowed p (by simp [hp])) (by omega) hbP
    have hgo : (s.get 18).val≠0 := by change regVal s 18≠0; rw [hr.count]; simp
    refine ⟨t,1+(1+5+(1+kv+9))+k,Runs.more hgo (Runs.seq hu (Runs.seq hv hb)) ht,?_,?_,?_⟩
    · simpa [List.flatMap_cons,List.foldl_append] using htP
    · rw [hlen]
      exact htr
    · rw [List.length_cons,Nat.succ_mul]
      omega

#print axioms pairs_runs
end AssemblyP1.CleanRAMNearPairs
