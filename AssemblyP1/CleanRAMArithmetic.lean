import AssemblyP1.CleanGuardWordBounds

/-!
Bounded-word interpretation of the exact arithmetic used by the clean
estimator. The width is a fixed multiple of the input-size logarithm,
not the (unknown) genome length or the confidence exponent.

This module verifies local arithmetic refinement. It is not a
compiler simulation: the program's finite loop/array visit bounds
and the source-level operation audit provide the time accounting.
-/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMArithmetic

open CleanScoreWidth CleanCounterWidth CleanGuardWordBounds CleanTableCost
open CleanLogPrecision CleanLogLoop CleanActualWordBounds

def width (n L : ℕ) : ℕ := 16 * W n L

abbrev Word (w : ℕ) := Fin (2^w)

def encode (w x : ℕ) : Word w :=
  ⟨x % 2^w,Nat.mod_lt _ (by positivity)⟩

theorem encode_exact (w x : ℕ) (h : x<2^w) : (encode w x).val=x :=
  Nat.mod_eq_of_lt h

def add {w : ℕ} (a b : Word w) : Word w := encode w (a.val+b.val)
def mul {w : ℕ} (a b : Word w) : Word w := encode w (a.val*b.val)
def sub {w : ℕ} (a b : Word w) : Word w :=
  if a.val<b.val then encode w 0 else encode w (a.val-b.val)
def div {w : ℕ} (a b : Word w) : Word w :=
  if b.val=0 then encode w 0 else encode w (a.val/b.val)
def mod {w : ℕ} (a b : Word w) : Word w :=
  if b.val=0 then a else encode w (a.val%b.val)

theorem add_exact {w : ℕ} (a b : Word w) (h : a.val+b.val<2^w) :
    (add a b).val=a.val+b.val := encode_exact _ _ h

theorem mul_exact {w : ℕ} (a b : Word w) (h : a.val*b.val<2^w) :
    (mul a b).val=a.val*b.val := encode_exact _ _ h

theorem sub_exact {w : ℕ} (a b : Word w) :
    (sub a b).val=a.val-b.val := by
  unfold sub
  split
  · rw [encode_exact _ _ (by positivity),Nat.sub_eq_zero_of_le (by omega)]
  · exact encode_exact _ _ ((Nat.sub_le _ _).trans_lt a.isLt)

theorem div_exact {w : ℕ} (a b : Word w) :
    (div a b).val=a.val/b.val := by
  unfold div
  split
  · rename_i h
    rw [h,Nat.div_zero,encode_exact _ _ (by positivity)]
  · exact encode_exact _ _ ((Nat.div_le_self _ _).trans_lt a.isLt)

theorem mod_exact {w : ℕ} (a b : Word w) :
    (mod a b).val=a.val%b.val := by
  unfold mod
  split
  · rename_i h
    rw [h,Nat.mod_zero]
  · exact encode_exact _ _ ((Nat.mod_le _ _).trans_lt a.isLt)

/-- Signed values use a sign word and an unsigned magnitude word.
Addition uses one unsigned addition if signs agree, and otherwise one
comparison and one saturated subtraction. No variable-width integer
operation is required. -/
structure Signed (w : ℕ) where
  negative : Bool
  magnitude : Word w

def value {w : ℕ} (a : Signed w) : ℤ :=
  if a.negative then -(a.magnitude.val:ℤ) else a.magnitude.val

def negate {w : ℕ} (a : Signed w) : Signed w :=
  ⟨!a.negative,a.magnitude⟩

def signedAdd {w : ℕ} (a b : Signed w) : Signed w :=
  if a.negative=b.negative then ⟨a.negative,add a.magnitude b.magnitude⟩
  else if a.magnitude.val<b.magnitude.val then
    ⟨b.negative,sub b.magnitude a.magnitude⟩
  else ⟨a.negative,sub a.magnitude b.magnitude⟩

def signedSub {w : ℕ} (a b : Signed w) : Signed w := signedAdd a (negate b)

theorem negate_exact {w : ℕ} (a : Signed w) : value (negate a)= -value a := by
  cases a with
  | mk s x => cases s <;> simp [value,negate]

theorem signedAdd_exact {w : ℕ} (a b : Signed w)
    (h : |value a+value b|<(2^w:ℕ)) :
    value (signedAdd a b)=value a+value b := by
  rcases a with ⟨sa,a⟩
  rcases b with ⟨sb,b⟩
  cases sa <;> cases sb
  · simp only [value,Bool.false_eq_true,ite_false] at h
    have hab : a.val+b.val<2^w := by
      rw [abs_of_nonneg (by positivity)] at h
      exact_mod_cast h
    simp [signedAdd,value,add_exact _ _ hab]
  · simp only [signedAdd,Bool.false_eq_true,ite_false]
    split <;> rename_i hc
    · simp [value,sub_exact,Int.ofNat_sub (Nat.le_of_lt hc)]
      ring
    · simp [value,sub_exact,Int.ofNat_sub (show b.val≤a.val by omega)]
      ring
  · simp only [signedAdd,Bool.true_eq_false,ite_false]
    split <;> rename_i hc
    · simp [value,sub_exact,Int.ofNat_sub (Nat.le_of_lt hc)]
      ring
    · simp [value,sub_exact,Int.ofNat_sub (show b.val≤a.val by omega)]
      ring
  · simp only [value,ite_true] at h
    have hab : a.val+b.val<2^w := by
      rw [abs_of_nonpos (by omega)] at h
      have hz : -(-(a.val:ℤ) + -(b.val:ℤ)) = ((a.val+b.val:ℕ):ℤ) := by
        push_cast
        ring
      rw [hz] at h
      exact_mod_cast h
    simp [signedAdd,value,add_exact _ _ hab]
    ring

theorem signedSub_exact {w : ℕ} (a b : Signed w)
    (h : |value a-value b|<(2^w:ℕ)) :
    value (signedSub a b)=value a-value b := by
  unfold signedSub
  rw [signedAdd_exact,negate_exact,sub_eq_add_neg]
  rw [negate_exact,←sub_eq_add_neg]
  exact h

/-- Signed multiplication uses a sign test and one word product. -/
def signedMul {w : ℕ} (a b : Signed w) : Signed w :=
  ⟨a.negative != b.negative,mul a.magnitude b.magnitude⟩

theorem signedMul_exact {w : ℕ} (a b : Signed w)
    (h : |value a*value b|<(2^w:ℕ)) :
    value (signedMul a b)=value a*value b := by
  rcases a with ⟨sa,a⟩
  rcases b with ⟨sb,b⟩
  have hv : |value (⟨sa,a⟩ : Signed w)|=(a.val:ℤ) := by
    cases sa <;> simp [value,abs_of_nonneg (by positivity : (0:ℤ)≤a.val)]
  have hw : |value (⟨sb,b⟩ : Signed w)|=(b.val:ℤ) := by
    cases sb <;> simp [value,abs_of_nonneg (by positivity : (0:ℤ)≤b.val)]
  rw [abs_mul,hv,hw] at h
  have hab : a.val*b.val<2^w := by exact_mod_cast h
  cases sa <;> cases sb <;> simp [signedMul,value,mul_exact _ _ hab]

/-- A sign-magnitude comparison treats either encoding of zero as zero. -/
def signedLT {w : ℕ} (a b : Signed w) : Bool :=
  if a.negative then
    if b.negative then decide (b.magnitude.val<a.magnitude.val)
    else decide ((0:ℕ)<a.magnitude.val ∨ (0:ℕ)<b.magnitude.val)
  else
    if b.negative then false
    else decide (a.magnitude.val<b.magnitude.val)

theorem signedLT_exact {w : ℕ} (a b : Signed w) :
    signedLT a b=true ↔ value a<value b := by
  rcases a with ⟨sa,a⟩
  rcases b with ⟨sb,b⟩
  cases sa <;> cases sb
  · change decide (a.val<b.val)=true ↔ (a.val:ℤ)<b.val
    simp only [decide_eq_true_eq]
    omega
  · change false=true ↔ (a.val:ℤ)< -(b.val:ℤ)
    constructor
    · intro h; contradiction
    · intro h; omega
  · change decide ((0:ℕ)<a.val ∨ (0:ℕ)<b.val)=true ↔ -(a.val:ℤ)<b.val
    simp only [decide_eq_true_eq]
    omega
  · change decide (b.val<a.val)=true ↔ -(a.val:ℤ)< -(b.val:ℤ)
    simp only [decide_eq_true_eq]
    omega

/-- A magnitude bound suffices for representation, including zero. -/
def encodeSigned (w : ℕ) (z : ℤ) : Signed w :=
  ⟨decide (z<0),encode w z.natAbs⟩

theorem encodeSigned_exact (w : ℕ) (z : ℤ) (h : |z|<(2^w:ℕ)) :
    value (encodeSigned w z)=z := by
  have hm : z.natAbs<2^w := by
    rw [←Int.natCast_natAbs] at h
    exact_mod_cast h
  unfold encodeSigned value
  simp only [encode_exact _ _ hm,decide_eq_true_eq]
  rw [Int.natCast_natAbs]
  split_ifs with hz
  · rw [abs_of_neg hz,neg_neg]
  · exact abs_of_nonneg (by omega)

/-- Every previously verified arithmetic width is below the chosen
RAM word size, even when no candidate or branch succeeds. -/
theorem widen {n L x k : ℕ} (hk : k≤16) (hx : x<2^(k*W n L)) :
    x<2^width n L := by
  unfold width
  exact hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk))

theorem widenSigned {n L k : ℕ} {x : ℤ} (hk : k≤16)
    (hx : |x|<(2^(k*W n L):ℕ)) : |x|<(2^width n L:ℕ) := by
  have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (Nat.mul_le_mul_right (W n L) hk)
  exact hx.trans_le (by exact_mod_cast h)

theorem table_products_fit (n L a : ℕ) (hn : 1≤n) (hL : 2≤L)
    (ha : a≤precisionParam n L) :
    scaleInt (precisionParam n L)^2 < 2^width n L ∧
    scaleInt (precisionParam n L)*a^2 < 2^width n L := by
  have hW : 1≤W n L := by unfold W wordBits; omega
  have h1 : scaleInt (precisionParam n L)^2 < 2^(8*W n L+1) :=
    loop_product_fit n L hn hL
  have h2 : scaleInt (precisionParam n L)*a^2 < 2^(6*W n L+1) :=
    init_numerator_fit n L a hn hL ha
  unfold width
  refine ⟨h1.trans_le ?_,h2.trans_le ?_⟩ <;>
    apply Nat.pow_le_pow_right (by decide) <;> omega

theorem filter_bound_fit (n L : ℕ) (hL : 2≤L) :
    32*(n+L)*(n+L)+32*(n+L)<2^width n L := by
  let P := 2^W n L
  obtain ⟨hd,hp⟩ := power_bound n L hL
  have hN : n+L≤P := by omega
  have hp' : 256≤P := hp
  have hmul := Nat.mul_le_mul hN hN
  have hsq : P≤P*P := by nlinarith
  have hstep : 32*(n+L)*(n+L)+32*(n+L)≤64*(P*P) := by nlinarith
  have hcube : 64*(P*P)≤P^3 := by
    have h := Nat.mul_le_mul_right (P*P) (show 64≤P by omega)
    nlinarith
  apply hstep.trans_lt
  apply hcube.trans_lt
  dsimp [P,width]
  rw [←pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have hW : 1≤W n L := by unfold W wordBits; omega
  omega

#print axioms add_exact
#print axioms mul_exact
#print axioms signedAdd_exact
#print axioms signedSub_exact
#print axioms signedMul_exact
#print axioms signedLT_exact
#print axioms encodeSigned_exact
#print axioms table_products_fit
#print axioms filter_bound_fit

end AssemblyP1.CleanRAMArithmetic
