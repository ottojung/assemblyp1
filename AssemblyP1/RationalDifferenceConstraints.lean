import AssemblyP1.OrientedRigidity
import Mathlib.Data.Int.LeastGreatest

/-! A discrete shortest-walk proof of rational potential existence.
Integer denominator clearing avoids any appeal to real LP duality. -/
namespace AssemblyP1.RationalDifferenceConstraints
open OrientedRigidity
open scoped BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

inductive WeightWalk (tail head : E → V) (w : E → ℤ) : V → V → ℤ → Prop
  | refl (u : V) : WeightWalk tail head w u u 0
  | snoc {u v : V} {k : ℤ} :
      WeightWalk tail head w u v k → (e : E) → tail e = v →
      WeightWalk tail head w u (head e) (k + w e)

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem WeightWalk.append {tail head : E → V} {w : E → ℤ}
    {u v z : V} {a b : ℤ} (h : WeightWalk tail head w u v a)
    (g : WeightWalk tail head w v z b) : WeightWalk tail head w u z (a+b) := by
  induction g with
  | refl => simpa using h
  | snoc g e he ih =>
    rw [← add_assoc]
    exact .snoc ih e he

omit [DecidableEq E] [DecidableEq V] in
theorem walk_of_reachable (tail head : E → V) (w : E → ℤ)
    {u v : V} (h : Reachable tail head Finset.univ u v) :
    ∃ k, WeightWalk tail head w u v k := by
  induction h with
  | refl => exact ⟨0,.refl u⟩
  | step e h hm ht hh ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+w e,hh ▸ .snoc hk e ht⟩

/-- Every weighted walk has nonnegative integral edge counts. Their net
divergence is one at the start and minus one at the end. -/
theorem walk_counts (tail head : E → V) (w : E → ℤ)
    {u v : V} {k : ℤ} (h : WeightWalk tail head w u v k) :
    ∃ c : E → ℕ, (∑ e, (c e:ℤ)*w e) = k ∧
      ∀ x, (∑ e, (c e:ℤ) * ((if tail e = x then 1 else 0) -
        (if head e = x then 1 else 0))) =
        (if u=x then 1 else 0) - (if v=x then 1 else 0) := by
  classical
  induction h with
  | refl =>
    exact ⟨fun _ => 0,by simp,fun x => by simp⟩
  | @snoc v k h e he ih =>
    obtain ⟨c,hc,hdiv⟩ := ih
    let c' : E → ℕ := fun f => c f + if f=e then 1 else 0
    have hadd (f : E → ℤ) :
        (∑ a, (c' a:ℤ)*f a) = (∑ a, (c a:ℤ)*f a)+f e := by
      simp only [c',Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_mul,Finset.sum_add_distrib]
      simp [ite_mul]
    refine ⟨c',by rw [hadd,hc],?_⟩
    intro x
    rw [hadd,hdiv,he]
    ring

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- If every closed integer-weighted walk is nonnegative, shortest-walk
distances from a root exist. A fixed return walk gives a lower bound;
discreteness gives an attained minimum without a simple-path lemma. -/
theorem integer_potential (tail head : E → V) (w : E → ℤ) (root : V)
    (hconn : ∀ u v, ∃ k, WeightWalk tail head w u v k)
    (hcycle : ∀ u k, WeightWalk tail head w u u k → 0 ≤ k) :
    ∃ φ : V → ℤ, ∀ e, φ (head e)-φ (tail e) ≤ w e := by
  classical
  have hmin (v : V) : ∃ k : ℤ, WeightWalk tail head w root v k ∧
      ∀ z, WeightWalk tail head w root v z → k ≤ z := by
    obtain ⟨b,hb⟩ := hconn v root
    apply Int.exists_least_of_bdd (P:=WeightWalk tail head w root v)
    · refine ⟨-b,?_⟩
      intro z hz
      have hh := hcycle root (z+b) (hz.append hb)
      omega
    · exact hconn root v
  choose φ hφ hleast using hmin
  refine ⟨φ,fun e => ?_⟩
  have hh := hleast (head e) (φ (tail e)+w e)
    (.snoc (hφ (tail e)) e rfl)
  omega

omit [DecidableEq E] in
/-- Common positive denominator for a signed rational edge cost vector. -/
theorem clear_signed (w : E → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : E → ℤ, ∀ e, (z e:ℚ) = N*w e := by
  classical
  let N := ∏ e, (w e).den
  have hN : 0 < N := Finset.prod_pos (fun e _ => Rat.den_pos (w e))
  let z : E → ℤ := fun e => (N/(w e).den:ℕ)*(w e).num
  refine ⟨N,hN,z,fun e => ?_⟩
  have hd : (w e).den ∣ N :=
    Finset.dvd_prod_of_mem (fun f => (w f).den) (Finset.mem_univ e)
  have he := Nat.div_mul_cancel hd
  have heQ : ((N/(w e).den:ℕ):ℚ)*(w e).den = N := by exact_mod_cast he
  have hnz : ((w e).den:ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (w e)).ne'
  change (((((N/(w e).den:ℕ):ℤ)*(w e).num):ℤ):ℚ) = (N:ℚ)*w e
  simp only [Int.cast_mul, Int.cast_natCast]
  have hnum : ((w e).num:ℚ) = ((w e).den:ℚ)*w e := by
    calc
      _ = ((w e).num:ℚ)/((w e).den:ℚ)*((w e).den:ℚ) := (div_mul_cancel₀ _ hnz).symm
      _ = _ := by rw [Rat.num_div_den]; ring
  rw [hnum, ← heQ]
  ring

#print axioms integer_potential
#print axioms walk_counts
#print axioms clear_signed
end AssemblyP1.RationalDifferenceConstraints
