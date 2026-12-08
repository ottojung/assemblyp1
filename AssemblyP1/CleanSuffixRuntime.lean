import AssemblyP1.CleanSuffixRedirectMembership
import AssemblyP1.CleanLocalWorkBounds

/-! Exact recursive visit accounting for the actual array suffix builder.
The word-RAM model charges a constant per invocation and per fixed-size
record operation (unique-owner array updates, amortized array push).
This module does not claim a bound on arbitrary Lean heap evaluation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRuntime
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk CleanSuffixArrayStep
open CleanSuffixArrayBuild CleanSuffixRedirectMembership CleanSuffixBatch
open CleanSuffixLiveIndex CleanSuffixLinkThreshold CleanCircularMatcher
open SourceFaithfulIs ResearchQuestions CleanNearIndex
variable {N : ℕ} [NeZero N]

/-- Count every actual recursion entry, including terminal calls. -/
def walkVisits (a : Arr N) (cur : Fin N) (c : Fin 4) :
    ℕ → Fin N → ℕ
  | 0,_ => 1
  | f+1,p =>
    if (a.get p).next c=none then
      if p=0 then 1 else
        1+walkVisits (setTransA a p c cur) cur c f (a.get p).link
    else 1

theorem walkVisits_le (a : Arr N) (cur : Fin N) (c : Fin 4) (f : ℕ) (p : Fin N) :
    walkVisits a cur c f p ≤ (walkA a cur c f p).2.2+1 := by
  induction f generalizing a p with
  | zero => simp [walkVisits,walkA]
  | succ f ih =>
    simp only [walkVisits,walkA]
    split_ifs <;> simp only
    all_goals try omega
    have h := ih (setTransA a p c cur) (a.get p).link
    omega

def redirectVisits (a : Arr N) (cl q : Fin N) (c : Fin 4) :
    ℕ → Fin N → ℕ
  | 0,_ => 1
  | f+1,p =>
    if (a.get p).next c=some q then
      if p=0 then 1 else
        1+redirectVisits (setTransA a p c cl) cl q c f (a.get p).link
    else 1

theorem redirectVisits_le (a : Arr N) (cl q : Fin N) (c : Fin 4) (f : ℕ) (p : Fin N) :
    redirectVisits a cl q c f p ≤ (redirectA a cl q c f p).2.2+1 := by
  induction f generalizing a p with
  | zero => simp [redirectVisits,redirectA]
  | succ f ih =>
    simp only [redirectVisits,redirectA]
    split_ifs <;> simp only
    all_goals try omega
    have h := ih (setTransA a p c cl) (a.get p).link
    omega

/-- The redirect recursion is called only in the actual clone branch.
A unit is charged for the fixed finish branch decision itself. -/
def finishVisits (a : Arr N) (p : Fin N) (n m : ℕ) (cur cl : Fin N)
    (c : Fin 4) (rf : ℕ) : ℕ :=
  match (a.get p).next c with
  | none => 1
  | some q =>
    if q=cur then 1
    else if (a.get p).len+1=(a.get q).len then 1
    else if (a.get (a.get q).link).len<(a.get p).len+1 then
      if (a.get p).len + 1 < m + 1 then
        1+redirectVisits (cloneA a cl q ((a.get p).len+1)) cl q c rf p
      else 1
    else 1

theorem finishVisits_le (a : Arr N) (p : Fin N) (n m : ℕ) (cur cl : Fin N)
    (c : Fin 4) (rf : ℕ) :
    finishVisits a p n m cur cl c rf ≤ (finishA a p n m cur cl c rf).2.2+2 := by
  unfold finishVisits finishA
  cases h : (a.get p).next c with
  | none => split_ifs <;> simp
  | some q =>
    dsimp only
    split_ifs <;> simp only
    all_goals try omega
    have h := redirectVisits_le (cloneA a cl q ((a.get p).len+1)) cl q c rf p
    omega

/-- Count the outer step, push, actual missing and redirect visits,
and finish branch decision. Each unit has a bounded word-op cost;
a four-symbol transition row is materialized at every write. -/
def stepVisits (b : Build N) (c : Fin 4) : ℕ :=
  if h : b.live+2≤N then
    let cur : Fin N := ⟨b.live,by omega⟩
    let cl : Fin N := ⟨b.live+1,by omega⟩
    let a := pushA b.store cur b.len
    let r := walkA a cur c (b.len+1) b.last
    2+walkVisits a cur c (b.len+1) b.last+
      finishVisits r.1 r.2.1 b.live b.len cur cl c (b.len+1)
  else 1

theorem stepVisits_le (b : Build N) (c : Fin 4) :
    stepVisits b c+b.writes≤(step b c).writes+5 := by
  unfold stepVisits step
  split_ifs with h
  · dsimp only
    let cur : Fin N := ⟨b.live,by omega⟩
    let cl : Fin N := ⟨b.live+1,by omega⟩
    let a := pushA b.store cur b.len
    let r := walkA a cur c (b.len+1) b.last
    have hw := walkVisits_le a cur c (b.len+1) b.last
    change walkVisits a cur c (b.len+1) b.last ≤ r.2.2+1 at hw
    have hf := finishVisits_le r.1 r.2.1 b.live b.len cur cl c (b.len+1)
    change 2+walkVisits a cur c (b.len+1) b.last+
      finishVisits r.1 r.2.1 b.live b.len cur cl c (b.len+1)+b.writes≤
      b.writes+r.2.2+(finishA r.1 r.2.1 b.live b.len cur cl c (b.len+1)).2.2+5
    omega
  · omega

def foldVisits (b : Build N) : List (Fin 4) → ℕ
  | [] => 0
  | c::cs => stepVisits b c+foldVisits (step b c) cs

theorem foldVisits_le (b : Build N) (xs : List (Fin 4)) :
    foldVisits b xs+b.writes≤(buildAux b xs).writes+5*xs.length := by
  induction xs generalizing b with
  | nil => simp [foldVisits,buildAux]
  | cons c cs ih =>
    have hs := stepVisits_le b c
    have ht := ih (step b c)
    simp only [foldVisits,buildAux,List.foldl_cons,List.length_cons] at *
    omega

/-- Initial capacity allocation, input length scan and every builder
step are covered; this is unconditional for every input text. -/
def buildVisits (xs : List (Fin 4)) : ℕ :=
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  2*xs.length+1+xs.length+foldVisits (start : Build (2*xs.length+1)) xs

theorem buildVisits_le (xs : List (Fin 4)) :
    buildVisits xs≤11*xs.length+2 := by
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  have h := foldVisits_le (start : Build (2*xs.length+1)) xs
  change foldVisits start xs+0≤(build xs).writes+5*xs.length at h
  have hw := writes_le xs
  unfold buildVisits
  omega

/-- One threshold batch allocates its buckets and output array,
inserts each state once, scans the buckets once, emits each state
once, and assigns each label once. Count visits, not machine
instructions. -/
def batchVisits {K : ℕ} (F : LinkForest K) (M : ℕ) : ℕ :=
  (buckets F.len M).size+K+(M+1)+(order F.len M).length+K+
    (order F.len M).length

theorem batchVisits_eq {K : ℕ} (F : LinkForest K) (M : ℕ)
    (hf : ∀ v,F.len v≤M) : batchVisits F M=2*(M+1)+4*K := by
  unfold batchVisits
  rw [buckets_size,order_length _ _ hf]
  omega

def indexVisits (D : DNAGenome) (L : ℕ) : ℕ :=
  let xs := circularText D L
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  let b := build xs
  let hb := (build_valid xs).1
  xs.length+buildVisits xs+2*batchVisits (liveForest b hb) b.len

/-- Includes circular text materialization, suffix build and both
threshold batches. Subsequent junction and scoring passes are separate. -/
theorem indexVisits_le (D : DNAGenome) (L : ℕ) (hL : L≤D.len) :
    indexVisits D L≤64*D.len+14 := by
  let xs := circularText D L
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  let b := build xs
  let hb := (build_valid xs).1
  have hcap : b.live≤2*xs.length+1 := hb.1.n_le
  have hm : b.len=xs.length := (build_valid xs).2
  have hw := buildVisits_le xs
  have hx : xs.length=D.len+L-1 := circularText_len D L
  change xs.length+buildVisits xs+2*batchVisits (liveForest b hb) b.len≤_
  rw [batchVisits_eq _ _ (live_len_bound b hb)]
  have hG := D.len_pos
  omega

#print axioms walkVisits_le
#print axioms redirectVisits_le
#print axioms buildVisits_le
#print axioms indexVisits_le
end AssemblyP1.CleanSuffixRuntime
