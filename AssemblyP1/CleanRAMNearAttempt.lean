import AssemblyP1.CleanRAMNearGrid
import AssemblyP1.CleanRAMNearPlacement

/-! Connect the fixed placement program to the fixed grid controller.
Only successful placements invoke the candidate evaluator. The latter
must have a concrete Runs proof and restore the controller registers;
the spill protocol is provided by CleanRAMSpillCall. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearAttempt
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMNearGrid
open CleanRAMCopy (Outside)
open ResearchQuestions
open CleanRAMPlacement (ReadAt)
open CleanPlacementScan CleanNearEnumerator

def code (eval : Code) : Code :=
  .seq CleanRAMNearPlacement.code (.branch 9 eval .skip)

theorem placement_preserves (r : Reg) (hr : 10≤r.val) :
    preserves r CleanRAMNearPlacement.code := by
  have hne (j : Reg) (hj : j.val<10) : r≠j := by intro e; rw [e] at hr; omega
  change preserves r CleanRAMNearPlacement.scan ∧
    (preserves r (block CleanRAMNearPlacement.flagCode) ∧
      (preserves r CleanRAMNearPlacement.accept ∧ True))
  refine ⟨CleanRAMNearPlacement.scan_preserves r hr,
    CleanRAMNearPlacement.flag_preserves r hr,?_,trivial⟩
  simp [CleanRAMNearPlacement.accept,CleanRAMNearPlacement.matSetup,
    CleanRAMNearMaterialize.code,CleanRAMNearMaterialize.tailSetup,
    CleanRAMCopy.code,CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block,preserves,preservesInstr]
  all_goals repeat first | apply And.intro | exact hne _ (by decide) | trivial

structure Context {w L : ℕ} (s : State w) (uBase vBase dst : ℕ) (u v : DNARead L) : Prop where
  first : regVal s 10=uBase
  output : regVal s 11=dst
  second : regVal s 12=vBase
  uRead : ReadAt s uBase u
  vRead : ReadAt s vBase v

def Inv {w L : ℕ} {A : Type} (P : State w → A → Prop)
    (uBase vBase dst : ℕ) (u v : DNARead L) (s : State w) (a : A) : Prop :=
  Context s uBase vBase dst u v ∧ P s a

def PlacementStable {w : ℕ} {A : Type} (P : State w → A → Prop) (dst L : ℕ) : Prop :=
  ∀ s t a, (∀ p : Word w,Outside p dst (2*L) → t.mem p=s.mem p) →
    t.bits=s.bits → (∀ r : Reg,10≤r.val → t.get r=s.get r) → P s a → P t a

theorem inv_stable {w L : ℕ} {A : Type} {P : State w → A → Prop}
    (hP : Stable P) (uBase vBase dst : ℕ) (u v : DNARead L) :
    Stable (Inv P uBase vBase dst u v) := by
  intro s t a hm hb hr hI
  refine ⟨⟨?_,?_,?_,?_,?_⟩,hP s t a hm hb hr hI.2⟩
  · exact (congrArg Fin.val (hr 10 (by decide) (by decide) (by decide) (by decide))).trans hI.1.first
  · exact (congrArg Fin.val (hr 11 (by decide) (by decide) (by decide) (by decide))).trans hI.1.output
  · exact (congrArg Fin.val (hr 12 (by decide) (by decide) (by decide) (by decide))).trans hI.1.second
  · intro i; rw [hm]; exact hI.1.uRead i
  · intro i; rw [hm]; exact hI.1.vRead i

def sourceStep {L : ℕ} {A : Type} (u v : DNARead L)
    (step : A → (Σ h : ℕ,DNARead h) → A) (a : A) (p : ℕ × ℕ) : A :=
  match placeScan? L p.1 p.2 u v with
  | none => a
  | some f => step a ⟨p.1,f⟩

theorem fold_placements {L : ℕ} {A : Type} (u v : DNARead L)
    (step : A → (Σ h : ℕ,DNARead h) → A) (a : A) (ps : List (ℕ × ℕ)) :
    ps.foldl (sourceStep u v step) a =
      (ps.filterMap (fun p=>(placeScan? L p.1 p.2 u v).map (fun f=>⟨p.1,f⟩))).foldl step a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons,sourceStep,List.filterMap_cons]
    cases hp : placeScan? L p.1 p.2 u v <;> simp [ih]

def EvalContract {w L : ℕ} {A : Type} (P : State w → A → Prop)
    (uBase vBase dst maxH : ℕ) (u v : DNARead L)
    (step : A → (Σ h : ℕ,DNARead h) → A) (eval : Code) (budget : ℕ) : Prop :=
  ∀ s a h d r q (f : DNARead h),
    L<h → h≤ maxH → h≤d+L → d≤L → placeScan? L h d u v=some f →
    Ready s L h d (r+1) (q+1) →
    Inv P uBase vBase dst u v s a →
    regVal s 9=1 → ReadAt s dst f →
    ∃ t k,Runs eval s t k ∧ Ready t L h d (r+1) (q+1) ∧
      Inv P uBase vBase dst u v t (step a ⟨h,f⟩) ∧ k≤budget

theorem attempt_correct {w L maxH : ℕ} {A : Type} (P : State w → A → Prop)
    (uBase vBase dst : ℕ) (u v : DNARead L)
    (step : A → (Σ h : ℕ,DNARead h) → A) (eval : Code) (budget : ℕ)
    (hw : 4≤2^w) (hu : uBase+L<2^w) (hv : vBase+L<2^w)
    (hdst : dst+2*L<2^w)
    (husep : uBase+L ≤ dst ∨ dst+2*L ≤ uBase)
    (hvsep : vBase+L ≤ dst ∨ dst+2*L ≤ vBase)
    (hP : PlacementStable P dst L)
    (heval : EvalContract P uBase vBase dst maxH u v step eval budget) :
    Attempt L maxH (36*L+55+budget) (Inv P uBase vBase dst u v) (sourceStep u v step) (code eval) := by
  intro s a h d r q hh hcap hc hd hr hI
  have hinput : CleanRAMNearPlacement.Inputs s uBase vBase dst L h d :=
    ⟨hI.1.first,hI.1.output,hI.1.second,hr.len,hr.height,hr.disp⟩
  obtain ⟨b,k,hb,hp,hframe,hbits,hk⟩ :=
    CleanRAMNearPlacement.placement_runs s uBase vBase dst d u v hd (by omega) hc hw
      hI.1.uRead hI.1.vRead hu hv (by omega) (by omega) (by omega) hinput
  have hreg (j : Reg) (hj : 10≤j.val) : b.get j=s.get j :=
    run_frame hb (placement_preserves j hj)
  have hrv (j : Reg) (hj : 10≤j.val) : regVal b j=regVal s j := congrArg Fin.val (hreg j hj)
  have hbr : Ready b L h d (r+1) (q+1) :=
    ⟨(hrv 13 (by decide)).trans hr.len,(hrv 14 (by decide)).trans hr.height,
      (hrv 15 (by decide)).trans hr.disp,(hrv 16 (by decide)).trans hr.rows,
      (hrv 17 (by decide)).trans hr.cols,(hrv 19 (by decide)).trans hr.one⟩
  have hbI : Inv P uBase vBase dst u v b a := by
    refine ⟨⟨(hrv 10 (by decide)).trans hI.1.first,
      (hrv 11 (by decide)).trans hI.1.output,(hrv 12 (by decide)).trans hI.1.second,?_,?_⟩,?_⟩
    · intro i
      have hi := i.isLt
      rw [hframe _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
      exact hI.1.uRead i
    · intro i
      have hi := i.isLt
      rw [hframe _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
      exact hI.1.vRead i
    · exact hP s b a (fun p hp=>hframe p (by unfold Outside at *; omega)) hbits hreg hI.2
  cases hplace : placeScan? L h d u v with
  | none =>
    rw [hplace] at hp
    have hrun : Runs (code eval) s b (1+k+2) :=
      Runs.seq hb (Runs.no hp.1 (Runs.skip b))
    refine ⟨b,1+k+2,hrun,hbr,?_,by omega⟩
    simpa [sourceStep,hplace] using hbI
  | some f =>
    rw [hplace] at hp
    obtain ⟨t,kt,ht,htr,htI,hkt⟩ := heval b a h d r q f hh hcap hc hd hplace hbr hbI hp.1 hp.2
    have hgo : (b.get 9).val≠0 := by change regVal b 9≠0; rw [hp.1]; decide
    have hrun : Runs (code eval) s t (1+k+(1+kt)) := Runs.seq hb (Runs.yes hgo ht)
    refine ⟨t,1+k+(1+kt),hrun,htr,?_,by omega⟩
    simpa [sourceStep,hplace] using htI

theorem pair_runs {w L : ℕ} {A : Type} (P : State w → A → Prop)
    (uBase vBase dst : ℕ) (u v : DNARead L)
    (step : A → (Σ h : ℕ,DNARead h) → A) (eval : Code) (budget : ℕ)
    (r d q : ℕ) (s : State w) (a : A)
    (hw : 4≤2^w) (hf : 2*L+1<2^w) (hu : uBase+L<2^w) (hv : vBase+L<2^w)
    (hdst : dst+2*L<2^w)
    (husep : uBase+L ≤ dst ∨ dst+2*L ≤ uBase)
    (hvsep : vBase+L ≤ dst ∨ dst+2*L ≤ vBase)
    (hP : PlacementStable P dst L) (hstable : Stable P)
    (heval : EvalContract P uBase vBase dst (L+r) u v step eval budget)
    (hr : r≤L) (hready : Ready s L (L+1) d r q)
    (hI : Inv P uBase vBase dst u v s a) :
    ∃ t k,Runs (outer (code eval)) s t k ∧
      Inv P uBase vBase dst u v t ((nearCandidatesScan L r u v).foldl step a) ∧
      k≤r*L*(36*L+62+budget)+16*r+1 := by
  have hA := attempt_correct (maxH:=L+r) P uBase vBase dst u v step eval budget hw hu hv hdst husep hvsep hP heval
  obtain ⟨t,k,ht,_,_,htI,hk⟩ :=
    full_grid_runs (inv_stable hstable uBase vBase dst u v) L r _ (sourceStep u v step) (code eval)
      hA s a d q hr hf hready hI
  rw [fold_placements] at htI
  exact ⟨t,k,ht,htI,by
    have he : 36*L+55+budget+7=36*L+62+budget := by omega
    rwa [he] at hk⟩

#print axioms attempt_correct
#print axioms pair_runs
end AssemblyP1.CleanRAMNearAttempt
