import AssemblyP1.CleanRAMNearPairs

/-! Identify the concrete pair region and the exact source nearList fold.
All pair words are still read from the original row-major input. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearSource
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNearPairs
open CleanNearLengthScan CleanNearGuarded CleanPairFlatten CleanLinearRuntime
open CleanPlacementScan CleanStreamSelection ResearchQuestions CleanRAMPlacement
open CleanNearRuntime CleanWorkAccounting

theorem pairMem_of_get {w L : ℕ} (s : State w) (base : ℕ) (ps : List (DNARead L × DNARead L))
    (h : ∀ i : Fin ps.length, ReadAt s (base+2*L*i.val) (ps.get i).1 ∧
      ReadAt s (base+2*L*i.val+L) (ps.get i).2) :
    PairMem s base ps := by
  induction ps generalizing base with
  | nil => trivial
  | cons p ps ih =>
    have h0 := h ⟨0,by simp⟩
    refine ⟨by simpa using h0.1,by simpa using h0.2,?_⟩
    apply ih (base+2*L)
    intro i
    have he := h ⟨i.val+1,by simp⟩
    have e : base+2*L*(i.val+1)=base+2*L+2*L*i.val := by ring
    rw [e] at he
    exact he

def pairList (L m q : ℕ) (x : Fin m → DNARead L) (hq : q * 2 ≤ m) :
    List (DNARead L × DNARead L) := List.ofFn (pairs (fun i=>x (Fin.castLE hq i)))

theorem pairList_length (L m q : ℕ) (x : Fin m → DNARead L) (hq : q * 2 ≤ m) :
    (pairList L m q x hq).length=q := by simp [pairList]

theorem input_pairs {w L m q : ℕ} (s : State w) (base : ℕ) (x : Fin m → DNARead L)
    (hq : q * 2 ≤ m) (hx : ∀ i : Fin m,ReadAt s (base+i.val*L) (x i)) :
    PairMem s base (pairList L m q x hq) := by
  apply pairMem_of_get
  intro i
  let j : Fin q := ⟨i.val,by simpa [pairList] using i.isLt⟩
  have he : (pairList L m q x hq).get i=pairs (fun k=>x (Fin.castLE hq k)) j := by
    exact List.get_ofFn _ i
  rw [he]
  unfold pairs
  have h0 : (Fin.castLE hq (finProdFinEquiv (j,(0:Fin 2)))).val=2*i.val := by
    simp [finProdFinEquiv,j]
  have h1 : (Fin.castLE hq (finProdFinEquiv (j,(1:Fin 2)))).val=2*i.val+1 := by
    simp [finProdFinEquiv,j]; omega
  constructor
  · have hh := hx (Fin.castLE hq (finProdFinEquiv (j,(0:Fin 2))))
    rw [h0,show base+(2*i.val)*L=base+2*L*i.val by ring] at hh
    exact hh
  · have hh := hx (Fin.castLE hq (finProdFinEquiv (j,(1:Fin 2))))
    rw [h1,show base+(2*i.val+1)*L=base+2*L*i.val+L by ring] at hh
    exact hh

def sigmaStep {A : Type} (step : A → DNAGenome → A) (a : A) (p : Σ h : ℕ,DNARead h) : A :=
  match asGenome p with
  | none => a
  | some D => step a D

theorem fold_filterMap {A : Type} (step : A → DNAGenome → A) (a : A) (ps : List (Σ h : ℕ,DNARead h)) :
    ps.foldl (sigmaStep step) a=(ps.filterMap asGenome).foldl step a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons,List.filterMap_cons,sigmaStep]
    cases asGenome p <;> simp [ih]

theorem fold_flatMap {L : ℕ} {A : Type} (r : ℕ) (step : A → DNAGenome → A) (a : A)
    (ps : List (DNARead L × DNARead L)) :
    (ps.flatMap (fun p=>nearCandidatesScan L r p.1 p.2)).foldl (sigmaStep step) a =
    (ps.flatMap (fun p=>(nearCandidatesScan L r p.1 p.2).filterMap asGenome)).foldl step a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.foldl_append]
    rw [ih,fold_filterMap]

theorem nearList_fold {A : Type} (L n t : ℕ) (x : Fin (n/3) → DNARead L)
    (hg : nearQ t*2≤n/3) (step : A → DNAGenome → A) (a : A) :
    ((pairList L (n/3) (nearQ t) x hg).flatMap
      (fun p=>nearCandidatesScan L (nearRmax L n t) p.1 p.2)).foldl (sigmaStep step) a =
      (nearList L n t x).foldl step a := by
  rw [fold_flatMap]
  unfold nearList pairList
  rw [dite_eq_left hg]

/-- The exact outer pair and grid loop budgets remain linear even when
every placement is rejected or the height cap is zero. The only
remaining cost hypothesis is the genuine evaluator's linear bound. -/
theorem pair_budget_linear (L n t budget c : ℕ) (hL : 2≤L)
    (hg : nearQ t*2≤n/3) (hb : budget≤c*L) :
    nearQ t*(nearRmax L n t*L*(36*L+62+budget)+16*nearRmax L n t+18)+1
      ≤ (32*(67+c)+530)*n*L+1 := by
  let q := nearQ t
  let r := nearRmax L n t
  have hqrL : q*r*L≤32*n := by
    dsimp [q,r]
    unfold nearQ
    calc 32*t*nearRmax L n t*L = 32*(nearRmax L n t*(L*t)) := by ring
         _ ≤ 32*n := Nat.mul_le_mul_left _ (nearRmax_mul_le L n t)
  have hqr : q*r≤32*n := by
    have he : q*r*1≤q*r*L := Nat.mul_le_mul_left _ (by omega)
    omega
  have hq : q≤n := by dsimp [q]; omega
  have hper : 36*L+62+budget≤(67+c)*L := by nlinarith
  have hterm := Nat.mul_le_mul hqrL hper
  have ho1 := Nat.mul_le_mul_left 16 hqr
  have ho2 := Nat.mul_le_mul_left 18 hq
  have hnL : n≤n*L := by
    simpa using Nat.mul_le_mul_left n (show 1≤L by omega)
  change q*(r*L*(36*L+62+budget)+16*r+18)+1≤_
  calc
    _ = (q*r*L)*(36*L+62+budget)+16*(q*r)+18*q+1 := by ring
    _ ≤ 32*n*((67+c)*L)+16*(32*n)+18*n+1 := by omega
    _ ≤ (32*(67+c)+530)*n*L+1 := by nlinarith

/-- The entire pair controller on the actual input prefix, with the
source-level nearList fold and the linear aggregate budget. The driver
must supply the initialized guard registers and a genuine evaluator. -/
theorem near_source_runs {w L : ℕ} {A : Type} (P : State w → A → Prop)
    (n t dst : ℕ) (step : A → DNAGenome → A) (eval : Code) (budget c : ℕ)
    (hP : PairStable P) (hplace : CleanRAMNearAttempt.PlacementStable P dst L)
    (limit : ℕ)
    (hL : 2≤L) (hw : 4≤2^w) (hf : 2*L+1<2^w) (hdst : dst+2*L<2^w)
    (hg : nearQ t*2≤n/3) (hb : budget≤c*L)
    (s : State w) (a : A) (base : ℕ) (x : Fin (n/3) → DNARead L)
    (heval : EvalAll (L:=L) P (nearRmax L n t) dst (sigmaStep step) eval budget
      (pairList L (n/3) (nearQ t) x hg) limit)
    (hlimit : base+2*L*nearQ t≤ limit)
    (hfit : base+2*L*nearQ t+L<2^w)
    (hsep : base+2*L*nearQ t ≤ dst ∨ dst+2*L ≤ base)
    (hr : PairReady s base dst L (nearRmax L n t) (nearQ t))
    (hmem : ∀ i : Fin (n/3), ReadAt s (base+i.val*L) (x i))
    (hI : P s a) :
    ∃ u k,Runs (pairsCode eval) s u k ∧
      P u ((nearList L n t x).foldl step a) ∧
      k≤(32*(67+c)+530)*n*L+1 := by
  let ps := pairList L (n/3) (nearQ t) x hg
  have hlen : ps.length=nearQ t := pairList_length _ _ _ _ _
  have hcap : nearRmax L n t≤L := (Nat.min_le_left _ _).trans (Nat.div_le_self _ _)
  obtain ⟨u,k,hu,hout,_,hk⟩ := pairs_runs P (nearRmax L n t) dst
    (sigmaStep step) eval budget hP hplace ps limit heval hw hf hdst hcap s a base ps
    (by rwa [hlen]) (by rwa [hlen]) (by rwa [hlen])
    (input_pairs s base x hg hmem) (fun _ hp=>hp) (by rwa [hlen]) hI
  rw [hlen] at hk
  refine ⟨u,k,hu,?_,hk.trans (pair_budget_linear L n t budget c hL hg hb)⟩
  exact (nearList_fold L n t x hg step a) ▸ hout

#print axioms near_source_runs
#print axioms input_pairs
#print axioms nearList_fold
#print axioms pair_budget_linear
end AssemblyP1.CleanRAMNearSource
