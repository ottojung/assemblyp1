import Init

/-!
# Lemma PC (periodic window counts), formalized

This module formalizes the five combinatorial items of Lemma PC from
`docs/research/lemma-pc-periodic-window-counts-506.md` under the #506
milestone-2 scope lock (`docs/research/joint-input-linear-goal-506.md`).

The formalization works for an arbitrary finite circular word `S` of length
`h > 0` and an arbitrary periodic phase word `P` of period `p > 0` over
`Fin q`; it does not need primitivity or `p < h`, because the identities are
purely combinatorial once the GAP hypothesis is imposed.  The statements are:

* `positions_N`, `positions_c`: `N` and `c` are the position counts with
  match length at least `k` and `lambda`.
* `count_formula`: under `Gap h p k lam S P`,
  `c h p lam S P phi = N h p k S P phi -
    sum_{psi < p} aClosed phi psi k lam p * T h p lam S P psi`.
* `necessity_no_gap`: if `Gap` fails, some phase `phi < p` makes the
  right-hand side strictly exceed `c`.
* `end_patterns`: the `T` counts equal the corresponding sums of cyclic
  occurrences of `(k+1)`- and `(lam+1)`-words with a nonmatching break letter.
* `start_patterns`: the analogous start-phase counts.

No Mathlib import is needed; the module is self-contained in `Init`.
-/

set_option autoImplicit false

namespace AssemblyP1.leanm3lemmaPC506

variable {q : Nat}

/-! Core definitions for Lemma PC (periodic window counts). -/

/-- Indicator of a Boolean as a natural number. -/
def ind (b : Bool) : Nat := if b then 1 else 0

/-- Sum of `f 0, ..., f (n-1)`. -/
def sumUpTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumUpTo n f + f n

/-- Count of indices `i < n` satisfying Boolean predicate `b`. -/
def countUpTo (n : Nat) (b : Nat → Bool) : Nat :=
  sumUpTo n (fun i => ind (b i))

/-- Right match: the first `l` symbols of `S` starting at `x` agree with
the periodic word `P` starting at phase `phi`. -/
def rmatch (h p : Nat) (S P : Nat → Fin q) (x phi : Nat) : Nat → Bool
  | 0 => true
  | l + 1 =>
      decide (S ((x + l) % h) = P ((phi + l) % p)) &&
        rmatch h p S P x phi l

/-- Left match encoded as a right match from `l` positions earlier. -/
def lmatch (h p : Nat) (S P : Nat → Fin q) (e psi : Nat) (l : Nat) : Bool :=
  rmatch h p S P ((e + h - (l % h)) % h) ((psi + p - (l % p)) % p) l

/-- Break after end position `e` at phase `psi`. -/
def breakAfter (h p : Nat) (S P : Nat → Fin q) (e psi : Nat) : Bool :=
  !decide (S (e % h) = P (psi % p))

/-- Break before start position `x` at phase `phi`. -/
def breakBefore (h p : Nat) (S P : Nat → Fin q) (x phi : Nat) : Bool :=
  !decide (S ((x + h - 1) % h) = P ((phi + p - 1) % p))

/-- `N_phi`: positions with match length at least `k`. -/
def N (h p k : Nat) (S P : Nat → Fin q) (phi : Nat) : Nat :=
  countUpTo h (fun x => rmatch h p S P x phi k)

/-- `c(F_phi)`: positions with match length at least `lambda`. -/
def c (h p lam : Nat) (S P : Nat → Fin q) (phi : Nat) : Nat :=
  countUpTo h (fun x => rmatch h p S P x phi lam)

/-- Count of breaks at end phase `psi` with backward match length at least `d`. -/
def Td (h p d : Nat) (S P : Nat → Fin q) (psi : Nat) : Nat :=
  countUpTo h (fun e => breakAfter h p S P e psi && lmatch h p S P e psi d)

/-- `T_psi`: breaks with backward match length at least `lambda`. -/
def T (h p lam : Nat) (S P : Nat → Fin q) (psi : Nat) : Nat :=
  Td h p lam S P psi

/-- The GAP_P(k) condition: every break with match length at least `k`
extends backward to match length at least `lambda`. -/
def Gap (h p k lam : Nat) (S P : Nat → Fin q) : Prop :=
  ∀ e psi, breakAfter h p S P e psi = true →
    lmatch h p S P e psi k = true → lmatch h p S P e psi lam = true

/-- Closed-form auxiliary count `a(phi, psi)`. -/
def aClosed (phi psi k lam p : Nat) : Nat :=
  let delta := (psi + p - ((phi + k) % p)) % p
  if delta ≤ lam - 1 - k then (lam - 1 - k - delta) / p + 1 else 0

/-- Brute-force auxiliary count `a(phi, psi)`
= number of `d` in `[k, lambda - 1]` with `d ≡ psi - phi (mod p)`. -/
def aBrute (phi psi k lam p : Nat) : Nat :=
  countUpTo (lam - k) (fun t => decide ((phi + (k + t)) % p = psi % p))




section Generic


theorem sumUpTo_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h1 : sumUpTo n f = sumUpTo n g :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have h2 : f n = g n := h n (Nat.lt_succ_self n)
      rw [sumUpTo, sumUpTo, h1, h2]

theorem sumUpTo_add {n : Nat} (f g : Nat → Nat) :
    sumUpTo n (fun i => f i + g i) = sumUpTo n f + sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [sumUpTo, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem sumUpTo_pos (n : Nat) (f : Nat → Nat) (i : Nat) (hi : i < n) (hpos : 0 < f i) :
    0 < sumUpTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [sumUpTo]
      by_cases hcase : i < n
      · have hpi := ih hcase
        omega
      · have hieq : i = n := by omega
        subst i
        omega

theorem sumUpTo_le {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : sumUpTo n f ≤ sumUpTo n g := by
  have hdec : sumUpTo n g = sumUpTo n f + sumUpTo n (fun i => g i - f i) := by
    rw [← sumUpTo_add]
    apply sumUpTo_congr
    intro i hi
    have hle := h i hi
    omega
  rw [hdec]
  omega

theorem sumUpTo_lt {n : Nat} {f g : Nat → Nat}
    (hle : ∀ i, i < n → f i ≤ g i)
    (hex : ∃ i, i < n ∧ f i < g i) : sumUpTo n f < sumUpTo n g := by
  have hdec : sumUpTo n g = sumUpTo n f + sumUpTo n (fun i => g i - f i) := by
    rw [← sumUpTo_add]
    apply sumUpTo_congr
    intro i hi
    have hle' := hle i hi
    omega
  have hpos : 0 < sumUpTo n (fun i => g i - f i) := by
    obtain ⟨i, hi, hlt⟩ := hex
    apply sumUpTo_pos n (fun i => g i - f i) i hi
    omega
  rw [hdec]
  omega

theorem countUpTo_le {n : Nat} {b c : Nat → Bool}
    (h : ∀ i, i < n → b i = true → c i = true) :
    countUpTo n b ≤ countUpTo n c := by
  unfold countUpTo
  apply sumUpTo_le
  intro i hi
  have himp := h i hi
  cases hb : b i <;> cases hc : c i <;> simp_all [ind]

theorem countUpTo_lt {n : Nat} {b c : Nat → Bool}
    (hle : ∀ i, i < n → b i = true → c i = true)
    (hex : ∃ i, i < n ∧ b i = false ∧ c i = true) :
    countUpTo n b < countUpTo n c := by
  unfold countUpTo
  apply sumUpTo_lt
  · intro i hi
    have himp := hle i hi
    cases hb : b i <;> cases hc : c i <;> simp_all [ind]
  · obtain ⟨i, hi, hb, hc⟩ := hex
    refine ⟨i, hi, ?_⟩
    rw [hb, hc]
    decide

theorem sumUpTo_add_range (a b : Nat) (f : Nat → Nat) :
    sumUpTo (a + b) f = sumUpTo a f + sumUpTo b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumUpTo]
  | succ b ih =>
      have hab : a + (b + 1) = (a + b) + 1 := by omega
      rw [hab, sumUpTo]
      rw [ih]
      have hb : sumUpTo (b + 1) (fun i => f (a + i)) =
          sumUpTo b (fun i => f (a + i)) + f (a + b) := rfl
      rw [hb]
      omega


theorem sumUpTo_zero (n : Nat) : sumUpTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumUpTo, ih]

theorem sumUpTo_swap (a b : Nat) (F : Nat → Nat → Nat) :
    sumUpTo a (fun x => sumUpTo b (fun t => F x t)) =
      sumUpTo b (fun t => sumUpTo a (fun x => F x t)) := by
  induction a with
  | zero =>
      change 0 = sumUpTo b (fun _ => 0)
      exact (sumUpTo_zero b).symm
  | succ a ih =>
      rw [sumUpTo, ih]
      -- sum_t sum_x + sum_t F a t = sum_t (sum_x + F a t)
      rw [← sumUpTo_add (fun t => sumUpTo a (fun x => F x t)) (fun t => F a t)]
      apply sumUpTo_congr
      intro t ht
      rw [sumUpTo]

theorem sumUpTo_mod_shift (n d : Nat) (hn : 0 < n) (f : Nat → Nat) :
    sumUpTo n (fun x => f ((x + d) % n)) = sumUpTo n f := by
  let r := d % n
  have hr : r < n := Nat.mod_lt d hn
  have hrew : ∀ x, (x + d) % n = (x + r) % n := by
    intro x
    have h := Nat.add_mod_mod x d n
    exact h.symm
  have h1 : sumUpTo n (fun x => f ((x + d) % n)) =
      sumUpTo n (fun x => f ((x + r) % n)) := by
    apply sumUpTo_congr; intro x hx; rw [hrew x]
  have hsplit : n = (n - r) + r := by omega
  have hleft : sumUpTo ((n - r) + r) (fun x => f ((x + r) % n)) =
      sumUpTo (n - r) (fun x => f (x + r)) + sumUpTo r f := by
    rw [sumUpTo_add_range]
    congr 1
    · apply sumUpTo_congr; intro x hx
      rw [Nat.mod_eq_of_lt]
      have hx' : x < n - r := hx
      omega
    · apply sumUpTo_congr; intro i hi
      have hlt : i < n := by omega
      have harg : n - r + i + r = n + i := by omega
      rw [harg]
      have hni : n + i = i + n := by omega
      rw [hni, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hright : sumUpTo n f =
      sumUpTo (n - r) (fun x => f (x + r)) + sumUpTo r f := by
    have hs : n = r + (n - r) := by omega
    have hstep : sumUpTo n f = sumUpTo (r + (n - r)) f :=
      congrArg (fun m => sumUpTo m f) hs
    calc sumUpTo n f = sumUpTo (r + (n - r)) f := hstep
      _ = sumUpTo r f + sumUpTo (n - r) (fun i => f (r + i)) :=
            sumUpTo_add_range r (n - r) f
      _ = sumUpTo (n - r) (fun i => f (r + i)) + sumUpTo r f := by
            rw [Nat.add_comm]
      _ = sumUpTo (n - r) (fun x => f (x + r)) + sumUpTo r f := by
            congr 1
            apply sumUpTo_congr; intro x hx; congr 1; omega
  calc sumUpTo n (fun x => f ((x + d) % n))
      = sumUpTo n (fun x => f ((x + r) % n)) := h1
    _ = sumUpTo ((n - r) + r) (fun x => f ((x + r) % n)) :=
          congrArg (fun m => sumUpTo m (fun x => f ((x + r) % n))) hsplit
    _ = sumUpTo (n - r) (fun x => f (x + r)) + sumUpTo r f := hleft
    _ = sumUpTo n f := hright.symm
theorem mod_add_sub_cancel (n x d : Nat) (hn : 0 < n) (hx : x < n) :
    (((x + d) % n) + (n - (d % n))) % n = x := by
  have hd : n * (d / n) + d % n = d := Nat.div_add_mod d n
  have hlt : d % n < n := Nat.mod_lt d hn
  have h1 : (((x + d) % n) + (n - d % n)) % n = (x + d + (n - d % n)) % n := by
    rw [← Nat.mod_add_mod (x + d) n (n - d % n)]
  rw [h1]
  have h2 : x + d + (n - d % n) = x + n * (d / n) + n := by omega
  rw [h2]
  have h3 : (x + n * (d / n) + n) % n = (x + n * (d / n)) % n := by
    have : x + n * (d / n) + n = (x + n * (d / n)) + n * 1 := by omega
    rw [this]
    exact Nat.add_mul_mod_self_left (x + n * (d / n)) n 1
  rw [h3]
  have h4 : x + n * (d / n) = n * (d / n) + x := by omega
  rw [h4]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

theorem mod_sub_add_cancel (n e d : Nat) (hn : 0 < n) (he : e < n) :
    ((((e + n - (d % n)) % n) + d) % n) = e := by
  have hd : n * (d / n) + d % n = d := Nat.div_add_mod d n
  have hlt : d % n < n := Nat.mod_lt d hn
  have hsub : e + n - d % n = e + (n - d % n) := by omega
  rw [hsub]
  rw [Nat.mod_add_mod (e + (n - d % n)) n d]
  have harg : e + (n - d % n) + d = e + n * (d / n) + n := by omega
  rw [harg]
  have : e + n * (d / n) + n = (n * (d / n) + e) + n * 1 := by omega
  rw [this]
  rw [Nat.add_mul_mod_self_left]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he]

theorem countUpTo_congr {n : Nat} {b c : Nat → Bool}
    (h : ∀ i, i < n → b i = c i) : countUpTo n b = countUpTo n c := by
  apply sumUpTo_congr
  intro i hi
  rw [h i hi]

theorem countUpTo_mod_shift (n : Nat) (hn : 0 < n) (d : Nat) (b : Nat → Bool) :
    countUpTo n (fun x => b ((x + d) % n)) = countUpTo n b := by
  unfold countUpTo
  exact sumUpTo_mod_shift n d hn (fun i => ind (b i))


theorem ind_step (a b : Bool) (h : b = true → a = true) :
    ind a = ind b + ind (a && !b) := by
  cases a <;> cases b <;> simp_all [ind]

theorem telescope (f : Nat → Bool)
    (hmono : ∀ n, f (n + 1) = true → f n = true) (k m : Nat) :
    ind (f k) =
      ind (f (k + m)) +
        sumUpTo m (fun t => ind (f (k + t) && !f (k + t + 1))) := by
  induction m with
  | zero => simp [sumUpTo]
  | succ m ih =>
      have hstep := ind_step (f (k + m)) (f (k + m + 1)) (hmono (k + m))
      have hk : k + (m + 1) = k + m + 1 := by omega
      rw [hk, sumUpTo]
      rw [ih, hstep]
      omega

end Generic


section Matches

theorem rmatch_true_succ (h p : Nat) (S P : Nat → Fin q) (x phi l : Nat) :
    rmatch h p S P x phi (l + 1) = true ↔
      S ((x + l) % h) = P ((phi + l) % p) ∧
        rmatch h p S P x phi l = true := by
  simp [rmatch]


theorem rmatch_succ_eq (h p : Nat) (S P : Nat → Fin q) (x phi d : Nat) :
    rmatch h p S P x phi (d + 1) =
      (decide (S ((x + d) % h) = P ((phi + d) % p)) &&
        rmatch h p S P x phi d) := rfl

theorem rmatch_stepB (h p : Nat) (S P : Nat → Fin q) (x phi d : Nat) :
    (rmatch h p S P x phi d && !rmatch h p S P x phi (d + 1)) =
      (rmatch h p S P x phi d &&
        !decide (S ((x + d) % h) = P ((phi + d) % p))) := by
  rw [rmatch_succ_eq]
  cases hd : rmatch h p S P x phi d <;> simp

theorem rmatch_mono (h p : Nat) (S P : Nat → Fin q) (x phi i l : Nat)
    (hle : i ≤ l) (hl : rmatch h p S P x phi l = true) :
    rmatch h p S P x phi i = true := by
  induction l generalizing i with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      rfl
  | succ l ih =>
      by_cases hieq : i = l + 1
      · subst i
        exact hl
      · have hile : i ≤ l := by omega
        have hlow : rmatch h p S P x phi l = true :=
          ((rmatch_true_succ h p S P x phi l).mp hl).2
        exact ih i hile hlow

theorem rmatch_suffix (h p : Nat) (S P : Nat → Fin q) (x phi l : Nat) :
    rmatch h p S P x phi (l + 1) = true →
      rmatch h p S P (x + 1) (phi + 1) l = true := by
  induction l generalizing x phi with
  | zero => intro _; rfl
  | succ l ih =>
      intro hl
      obtain ⟨heq, hlow⟩ :=
        (rmatch_true_succ h p S P x phi (l + 1)).mp hl
      rw [rmatch_true_succ]
      constructor
      · have hx : (x + 1) + l = x + (l + 1) := by omega
        have hp' : (phi + 1) + l = phi + (l + 1) := by omega
        rw [hx, hp']
        exact heq
      · exact ih x phi hlow

theorem mod_sub_succ (n e l : Nat) (hn : 0 < n) :
    ((((e + n - ((l + 1) % n)) % n) + 1) % n) =
      (e + n - (l % n)) % n := by
  have hr : l % n < n := Nat.mod_lt l hn
  by_cases hlt : l % n + 1 < n
  · have hsucc : (l + 1) % n = l % n + 1 := by
      have h1 : (l + 1) % n = (l % n + 1) % n := by
        have := Nat.add_mod l 1 n
        rw [this]
        have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1mod]
      rw [h1]
      exact Nat.mod_eq_of_lt hlt
    rw [hsucc]
    have hnonneg : e + n - (l % n + 1) + 1 = e + n - l % n := by omega
    have hmod : (((e + n - (l % n + 1)) % n) + 1) % n =
        (e + n - (l % n + 1) + 1) % n := by
      exact Nat.mod_add_mod (e + n - (l % n + 1)) n 1
    rw [hmod, hnonneg]
  · have heq : l % n = n - 1 := by omega
    have hsucc0 : (l + 1) % n = 0 := by
      have hd := Nat.div_add_mod l n
      have hl1 : l + 1 = n * (l / n) + n := by
        have hstep1 : l + 1 = (n * (l / n) + l % n) + 1 :=
          congrArg (fun t => t + 1) hd.symm
        have hstep2 : (n * (l / n) + l % n) + 1 =
            (n * (l / n) + (n - 1)) + 1 :=
          congrArg (fun t => (n * (l / n) + t) + 1) heq
        calc l + 1 = (n * (l / n) + l % n) + 1 := hstep1
          _ = (n * (l / n) + (n - 1)) + 1 := hstep2
          _ = n * (l / n) + n := by omega
      rw [hl1]
      have hmul : n * (l / n) + n = n * (l / n + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hmul, Nat.mul_mod_right]
    rw [hsucc0]
    have h1 : (e + n - 0) % n = e % n := by
      rw [Nat.sub_zero]
      have : e + n = e + n * 1 := by omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [h1]
    have h2 : (e % n + 1) % n = (e + 1) % n :=
      Nat.mod_add_mod e n 1
    rw [h2]
    have hrhs : e + n - (l % n) = e + 1 := by omega
    rw [hrhs]

theorem rmatch_mod_congr (h p : Nat) (S P : Nat → Fin q) (x x' phi phi' l : Nat)
    (hx : x % h = x' % h) (hphi : phi % p = phi' % p) :
    rmatch h p S P x phi l = rmatch h p S P x' phi' l := by
  induction l generalizing x x' phi phi' with
  | zero => rfl
  | succ l ih =>
      have hxadd : (x + l) % h = (x' + l) % h := by
        calc (x + l) % h = (x % h + l % h) % h := Nat.add_mod x l h
          _ = (x' % h + l % h) % h := by rw [hx]
          _ = (x' + l) % h := (Nat.add_mod x' l h).symm
      have hpadd : (phi + l) % p = (phi' + l) % p := by
        calc (phi + l) % p = (phi % p + l % p) % p := Nat.add_mod phi l p
          _ = (phi' % p + l % p) % p := by rw [hphi]
          _ = (phi' + l) % p := (Nat.add_mod phi' l p).symm
      simp [rmatch, ih x x' phi phi' hx hphi, hxadd, hpadd]

theorem rmatch_mod_self (h p : Nat) (S P : Nat → Fin q) (x phi l : Nat) :
    rmatch h p S P x phi l = rmatch h p S P (x % h) (phi % p) l := by
  apply rmatch_mod_congr
  · exact (Nat.mod_mod x h).symm
  · exact (Nat.mod_mod phi p).symm

theorem lmatch_mono (h p : Nat) (S P : Nat → Fin q) (e psi l : Nat)
    (hn : 0 < h) (hp : 0 < p) :
    lmatch h p S P e psi (l + 1) = true →
      lmatch h p S P e psi l = true := by
  intro hl
  unfold lmatch at hl ⊢
  have hsuf := rmatch_suffix h p S P
    ((e + h - ((l + 1) % h)) % h) ((psi + p - ((l + 1) % p)) % p) l hl
  have hxmod : (((e + h - ((l + 1) % h)) % h) + 1) % h =
      (e + h - (l % h)) % h := mod_sub_succ h e l hn
  have hpmod : (((psi + p - ((l + 1) % p)) % p) + 1) % p =
      (psi + p - (l % p)) % p := mod_sub_succ p psi l hp
  have hmod := rmatch_mod_self h p S P
    (((e + h - ((l + 1) % h)) % h) + 1)
    (((psi + p - ((l + 1) % p)) % p) + 1) l
  rw [hmod, hxmod, hpmod] at hsuf
  exact hsuf

theorem lmatch_mono_le (h p : Nat) (S P : Nat → Fin q) (e psi i l : Nat)
    (hn : 0 < h) (hp : 0 < p) (hle : i ≤ l)
    (hl : lmatch h p S P e psi l = true) :
    lmatch h p S P e psi i = true := by
  induction l generalizing i with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      rfl
  | succ l ih =>
      by_cases hieq : i = l + 1
      · subst i; exact hl
      · have hile : i ≤ l := by omega
        exact ih i hile (lmatch_mono h p S P e psi l hn hp hl)


theorem mod_sub_const_congr (n a b r : Nat) (_hn : 0 < n) (hr : r ≤ n)
    (h : a % n = b % n) : (a + n - r) % n = (b + n - r) % n := by
  have ha : a + n - r = a + (n - r) := by omega
  have hb : b + n - r = b + (n - r) := by omega
  rw [ha, hb]
  calc (a + (n - r)) % n = (a % n + (n - r) % n) % n :=
        Nat.add_mod a (n - r) n
    _ = (b % n + (n - r) % n) % n := by rw [h]
    _ = (b + (n - r)) % n := (Nat.add_mod b (n - r) n).symm

theorem lmatch_mod_e (h p : Nat) (S P : Nat → Fin q) (e psi l : Nat)
    (hn : 0 < h) :
    lmatch h p S P e psi l = lmatch h p S P (e % h) psi l := by
  unfold lmatch
  have hr : l % h ≤ h := Nat.le_of_lt (Nat.mod_lt l hn)
  have heq : (e + h - l % h) % h = (e % h + h - l % h) % h :=
    mod_sub_const_congr h e (e % h) (l % h) hn hr (Nat.mod_mod e h).symm
  rw [heq]

theorem lmatch_mod_phase (h p : Nat) (S P : Nat → Fin q) (e psi l : Nat)
    (hp : 0 < p) :
    lmatch h p S P e psi l = lmatch h p S P e (psi % p) l := by
  unfold lmatch
  have hr : l % p ≤ p := Nat.le_of_lt (Nat.mod_lt l hp)
  have hpeq : (psi + p - l % p) % p = (psi % p + p - l % p) % p :=
    mod_sub_const_congr p psi (psi % p) (l % p) hp hr (Nat.mod_mod psi p).symm
  rw [hpeq]

theorem breakAfter_mod (h p : Nat) (S P : Nat → Fin q) (e psi : Nat) :
    breakAfter h p S P (e % h) (psi % p) = breakAfter h p S P e psi := by
  unfold breakAfter
  rw [Nat.mod_mod, Nat.mod_mod]

theorem lmatch_shift (h p : Nat) (S P : Nat → Fin q) (x phi d : Nat)
    (hn : 0 < h) (hp : 0 < p) (hx : x < h) (hphi : phi < p) :
    lmatch h p S P ((x + d) % h) ((phi + d) % p) d =
      rmatch h p S P x phi d := by
  unfold lmatch
  congr 2
  · have hsub : (x + d) % h + h - d % h =
        (x + d) % h + (h - d % h) := by
      have := Nat.mod_lt d hn
      omega
    rw [hsub, mod_add_sub_cancel h x d hn hx]
  · have hsub : (phi + d) % p + p - d % p =
        (phi + d) % p + (p - d % p) := by
      have := Nat.mod_lt d hp
      omega
    rw [hsub, mod_add_sub_cancel p phi d hp hphi]

theorem lmatch_shift_break (h p : Nat) (S P : Nat → Fin q) (x phi d : Nat)
    (hn : 0 < h) (hp : 0 < p) (hx : x < h) (hphi : phi < p) :
    (breakAfter h p S P ((x + d) % h) ((phi + d) % p) &&
        lmatch h p S P ((x + d) % h) ((phi + d) % p) d) =
      (rmatch h p S P x phi d &&
        !decide (S ((x + d) % h) = P ((phi + d) % p))) := by
  unfold breakAfter
  rw [lmatch_shift h p S P x phi d hn hp hx hphi]
  rw [Nat.mod_mod, Nat.mod_mod]
  exact Bool.and_comm _ _

theorem count_Bd_eq_Td (h p : Nat) (S P : Nat → Fin q) (phi d : Nat)
    (hn : 0 < h) (hp : 0 < p) (hphi : phi < p) :
    countUpTo h (fun x =>
        rmatch h p S P x phi d && !rmatch h p S P x phi (d + 1)) =
      Td h p d S P ((phi + d) % p) := by
  have h1 : countUpTo h (fun x =>
        rmatch h p S P x phi d && !rmatch h p S P x phi (d + 1)) =
      countUpTo h (fun x =>
        rmatch h p S P x phi d &&
          !decide (S ((x + d) % h) = P ((phi + d) % p))) := by
    apply countUpTo_congr
    intro x hx
    exact rmatch_stepB h p S P x phi d
  rw [h1]
  have h2 : countUpTo h (fun x =>
        rmatch h p S P x phi d &&
          !decide (S ((x + d) % h) = P ((phi + d) % p))) =
      countUpTo h (fun x =>
        breakAfter h p S P ((x + d) % h) ((phi + d) % p) &&
          lmatch h p S P ((x + d) % h) ((phi + d) % p) d) := by
    apply countUpTo_congr
    intro x hx
    exact (lmatch_shift_break h p S P x phi d hn hp hx hphi).symm
  rw [h2]
  exact countUpTo_mod_shift h hn d
    (fun e => breakAfter h p S P e ((phi + d) % p) &&
      lmatch h p S P e ((phi + d) % p) d)


theorem countUpTo_succ (n : Nat) (b : Nat → Bool) :
    countUpTo (n + 1) b = countUpTo n b + ind (b n) := rfl

theorem sumUpTo_single (p a : Nat) (ha : a < p) (g : Nat → Nat) :
    sumUpTo p (fun psi => if psi = a then g psi else 0) = g a := by
  induction p with
  | zero => omega
  | succ p ih =>
      by_cases h : a = p
      · subst a
        rw [sumUpTo]
        have hzero : sumUpTo p (fun psi => if psi = p then g psi else 0) = 0 := by
          have hcongr : sumUpTo p (fun psi => if psi = p then g psi else 0) =
              sumUpTo p (fun _ => 0) := by
            apply sumUpTo_congr
            intro i hi
            have hne : i ≠ p := by omega
            simp [hne]
          rw [hcongr, sumUpTo_zero]
        rw [hzero]
        simp
      · have hap : a < p := by omega
        rw [sumUpTo]
        have hlast : (if p = a then g p else 0) = 0 := by
          have hne : p ≠ a := by omega
          simp [hne]
        rw [hlast, Nat.add_zero]
        exact ih hap

theorem sumUpTo_phase_fiber (p phi k m : Nat) (hp : 0 < p) (f : Nat → Nat) :
    sumUpTo m (fun t => f ((phi + (k + t)) % p)) =
      sumUpTo p (fun psi =>
        countUpTo m (fun t => decide ((phi + (k + t)) % p = psi % p)) * f psi) := by
  induction m with
  | zero =>
      change 0 = sumUpTo p (fun psi => 0 * f psi)
      have hzero : sumUpTo p (fun psi => 0 * f psi) = 0 := by
        rw [sumUpTo_congr (g := fun _ => 0) (fun psi hpsi => by simp)]
        exact sumUpTo_zero p
      rw [hzero]
  | succ m ih =>
      rw [sumUpTo]
      rw [ih]
      let b : Nat → Nat → Bool := fun psi t =>
        decide ((phi + (k + t)) % p = psi % p)
      have hcongr :
          sumUpTo p (fun psi => countUpTo (m + 1) (b psi) * f psi) =
            sumUpTo p (fun psi =>
              countUpTo m (b psi) * f psi + ind (b psi m) * f psi) := by
        apply sumUpTo_congr
        intro psi hpsi
        rw [countUpTo_succ, Nat.add_mul]
      rw [hcongr, sumUpTo_add]
      have hdelta :
          sumUpTo p (fun psi => ind (b psi m) * f psi) =
            f ((phi + (k + m)) % p) := by
        let a := (phi + (k + m)) % p
        have ha : a < p := Nat.mod_lt _ hp
        have hsingle :
            sumUpTo p (fun psi => ind (b psi m) * f psi) =
              sumUpTo p (fun psi => if psi = a then f psi else 0) := by
          apply sumUpTo_congr
          intro psi hpsi
          have hpmod : psi % p = psi := Nat.mod_eq_of_lt hpsi
          have hdec : b psi m = decide (a = psi) := by
            unfold b a
            rw [hpmod]
          rw [hdec]
          by_cases hpa : psi = a
          · subst psi; simp [ind]
          · have hne : ¬ a = psi := fun h => hpa h.symm
            simp [hpa, hne, ind]
        rw [hsingle]
        exact sumUpTo_single p a ha f
      rw [hdelta]

theorem N_decomp (h p k lam : Nat) (S P : Nat → Fin q) (phi : Nat)
    (hk : k ≤ lam) (hn : 0 < h) (hp : 0 < p) (hphi : phi < p) :
    N h p k S P phi =
      c h p lam S P phi +
        sumUpTo (lam - k) (fun t =>
          Td h p (k + t) S P ((phi + (k + t)) % p)) := by
  have hpoint : ∀ x, ind (rmatch h p S P x phi k) =
      ind (rmatch h p S P x phi lam) +
        sumUpTo (lam - k) (fun t =>
          ind (rmatch h p S P x phi (k + t) &&
            !rmatch h p S P x phi (k + t + 1))) := by
    intro x
    have htel := telescope (fun n => rmatch h p S P x phi n)
      (fun n hn' => ((rmatch_true_succ h p S P x phi n).mp hn').2) k (lam - k)
    have hkl : k + (lam - k) = lam := by omega
    rw [hkl] at htel
    exact htel
  unfold N c countUpTo
  rw [sumUpTo_congr (fun x hx => hpoint x)]
  rw [sumUpTo_add]
  congr 1
  rw [sumUpTo_swap]
  apply sumUpTo_congr
  intro t ht
  exact count_Bd_eq_Td h p S P phi (k + t) hn hp hphi

theorem Td_eq_T_under_gap (h p k lam d : Nat) (S P : Nat → Fin q)
    (hd1 : k ≤ d) (hd2 : d ≤ lam) (hn : 0 < h) (hp : 0 < p)
    (hGap : Gap h p k lam S P) (psi : Nat) :
    Td h p d S P psi = T h p lam S P psi := by
  unfold Td T
  apply countUpTo_congr
  intro e he
  cases hb : breakAfter h p S P e psi <;> simp
  have hiff : lmatch h p S P e psi d = true ↔
      lmatch h p S P e psi lam = true := by
    constructor
    · intro hd
      have hk := lmatch_mono_le h p S P e psi k d hn hp hd1 hd
      exact hGap e psi hb hk
    · intro hl
      exact lmatch_mono_le h p S P e psi d lam hn hp hd2 hl
  cases hld : lmatch h p S P e psi d <;>
    cases hll : lmatch h p S P e psi lam <;> simp_all

end Matches


section Arithmetic

theorem mod_add_cancel (n a b d : Nat) (hn : 0 < n)
    (h : (a + d) % n = (b + d) % n) : a % n = b % n := by
  let a0 := a % n
  let b0 := b % n
  let r := d % n
  have ha0 : a0 < n := Nat.mod_lt a hn
  have hb0 : b0 < n := Nat.mod_lt b hn
  have ha : (a + d) % n = (a0 + r) % n := by
    rw [Nat.add_mod, Nat.add_mod]
  have hb : (b + d) % n = (b0 + r) % n := by
    rw [Nat.add_mod, Nat.add_mod]
  have hy : (a0 + r) % n = (b0 + r) % n := by
    rw [← ha, ← hb, h]
  have hcancelA : (((a0 + r) % n) + (n - (r % n))) % n = a0 :=
    mod_add_sub_cancel n a0 r hn ha0
  have hcancelB : (((b0 + r) % n) + (n - (r % n))) % n = b0 :=
    mod_add_sub_cancel n b0 r hn hb0
  rw [hy] at hcancelA
  exact hcancelA.symm.trans hcancelB

theorem mod_solution_iff (p a b t : Nat) (hp : 0 < p)
    (ha : a < p) (hb : b < p) :
    (a + t) % p = b ↔ t % p = (b + p - a) % p := by
  constructor
  · intro h
    let x := t % p
    have hx : x < p := Nat.mod_lt t hp
    have hsum : (x + a) % p = b := by
      have h1 : (x + a) % p = (t + a) % p := by
        rw [← Nat.mod_add_mod t p a]
      rw [h1]
      rw [Nat.add_comm t a]
      exact h
    have hsub := mod_add_sub_cancel p x a hp hx
    rw [hsum] at hsub
    rw [Nat.mod_eq_of_lt ha] at hsub
    have hba : b + p - a = b + (p - a) := by omega
    rw [hba]
    exact hsub.symm
  · intro h
    have hx : t % p < p := Nat.mod_lt t hp
    have hadd : (a + t) % p = (t % p + a) % p := by
      have h1 := Nat.mod_add_mod t p a
      rw [Nat.add_comm t a] at h1
      exact h1.symm
    rw [hadd, h]
    have hback := mod_sub_add_cancel p b a hp hb
    rw [Nat.mod_eq_of_lt ha] at hback
    exact hback

theorem sum_mod_block (p delta : Nat) (_hp : 0 < p) (hd : delta < p) :
    sumUpTo p (fun i => ind (decide (i % p = delta))) = 1 := by
  have hcongr : sumUpTo p (fun i => ind (decide (i % p = delta))) =
      sumUpTo p (fun i => if i = delta then 1 else 0) := by
    apply sumUpTo_congr
    intro i hi
    have himod : i % p = i := Nat.mod_eq_of_lt hi
    by_cases h : i = delta
    · subst i
      simp [ind, himod]
    · have hne : i % p ≠ delta := by
        rw [himod]
        exact h
      simp [ind, h, hne]
  rw [hcongr]
  have hsingle := sumUpTo_single p delta hd (fun _ => 1)
  simpa using hsingle

theorem sum_mod_period (p delta q : Nat) (hp : 0 < p) (hd : delta < p) :
    sumUpTo (q * p) (fun t => ind (decide (t % p = delta))) = q := by
  induction q with
  | zero =>
      simp [Nat.zero_mul, sumUpTo]
  | succ q ih =>
      have hmul : (q + 1) * p = q * p + p := by
        rw [Nat.succ_mul]
      rw [hmul, sumUpTo_add_range]
      rw [ih]
      have hsecond : sumUpTo p (fun i =>
          ind (decide ((q * p + i) % p = delta))) =
          sumUpTo p (fun i => ind (decide (i % p = delta))) := by
        apply sumUpTo_congr
        intro i hi
        have hmod : (q * p + i) % p = i % p := by
          rw [Nat.mul_comm q p]
          exact Nat.mul_add_mod p q i
        rw [hmod]
      rw [hsecond, sum_mod_block p delta hp hd]

theorem sum_mod_prefix (p delta r : Nat) (_hp : 0 < p) (hd : delta < p)
    (hr : r ≤ p) :
    sumUpTo r (fun i => ind (decide (i % p = delta))) =
      if delta < r then 1 else 0 := by
  induction r with
  | zero => simp [sumUpTo]
  | succ r ih =>
      have hrp : r < p := by omega
      have hstep := ih (by omega)
      rw [sumUpTo, hstep]
      have hrrec : r % p = r := Nat.mod_eq_of_lt hrp
      by_cases heq : delta = r
      · subst delta
        have hnot : ¬ r < r := Nat.lt_irrefl r
        have hlt : r < r + 1 := Nat.lt_succ_self r
        simp [hrrec, hlt, ind]
      · by_cases hlt : delta < r
        · have hlt' : delta < r + 1 := Nat.lt_succ_of_lt hlt
          have hne : ¬ r = delta := fun h => heq h.symm
          simp [hrrec, hlt, hlt', hne, ind]
        · have hge : ¬ delta < r + 1 := by omega
          have hne : ¬ r = delta := fun h => heq h.symm
          simp [hrrec, hlt, hge, hne, ind]

theorem sum_mod_shift_zero (p delta L : Nat) (hp : 0 < p) (hd : delta < p) :
    sumUpTo L (fun i => ind (decide ((delta + i) % p = delta))) =
      sumUpTo L (fun i => ind (decide (i % p = 0))) := by
  apply sumUpTo_congr
  intro i hi
  have hiff : (delta + i) % p = delta ↔ i % p = 0 := by
    have hdeltaMod : delta % p = delta := Nat.mod_eq_of_lt hd
    constructor
    · intro h
      have h' : (i + delta) % p = (0 + delta) % p := by
        rw [Nat.add_comm i delta, Nat.zero_add, hdeltaMod]
        exact h
      have hc := mod_add_cancel p i 0 delta hp h'
      have h0mod : 0 % p = 0 := Nat.mod_eq_of_lt hp
      rw [h0mod] at hc
      exact hc
    · intro h
      have hsub := mod_sub_add_cancel p delta i hp hd
      rw [h] at hsub
      have hdp : (delta + p - 0) % p = delta := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
      rw [hdp] at hsub
      exact hsub
  by_cases h : (delta + i) % p = delta
  · have h0 : i % p = 0 := hiff.mp h
    simp [ind, h, h0]
  · have h0 : i % p ≠ 0 := fun h0 => h (hiff.mpr h0)
    simp [ind, h, h0]

theorem aClosed_eq_aBrute (phi psi k lam p : Nat) (hp : 0 < p)
    (hk : k < lam) :
    aClosed phi psi k lam p = aBrute phi psi k lam p := by
  let a := (phi + k) % p
  let b := psi % p
  let delta := (psi + p - a) % p
  have ha : a < p := Nat.mod_lt _ hp
  have hb : b < p := Nat.mod_lt _ hp
  have hdeltaP : delta < p := Nat.mod_lt _ hp
  have hdeltaEq : delta = (b + p - a) % p := by
    have hpsi := Nat.div_add_mod psi p
    have harg : psi + p - a = (b + p - a) + p * (psi / p) := by
      have hpsi' : b + p * (psi / p) = psi := by
        unfold b
        rw [Nat.add_comm]
        exact hpsi
      omega
    unfold delta
    rw [harg]
    exact Nat.add_mul_mod_self_left (b + p - a) p (psi / p)
  have hM : lam - k = (lam - 1 - k) + 1 := by omega
  have hbrute : aBrute phi psi k lam p =
      sumUpTo (lam - 1 - k + 1)
        (fun t => ind (decide (t % p = delta))) := by
    unfold aBrute countUpTo
    rw [hM]
    apply sumUpTo_congr
    intro t ht
    change ind (decide ((phi + (k + t)) % p = psi % p)) =
      ind (decide (t % p = delta))
    have hiff : (a + t) % p = b ↔ t % p = delta := by
      rw [mod_solution_iff p a b t hp ha hb, hdeltaEq]
    have hleft : (phi + (k + t)) % p = (a + t) % p := by
      have hassoc : phi + (k + t) = (phi + k) + t := by omega
      rw [hassoc]
      exact (Nat.mod_add_mod (phi + k) p t).symm
    by_cases h1 : (phi + (k + t)) % p = psi % p
    · have h1' : (a + t) % p = b := by
        unfold b
        rw [← hleft]
        exact h1
      have h2 : t % p = delta := hiff.mp h1'
      rw [decide_eq_true h1, decide_eq_true h2]
    · have h1' : ¬ (a + t) % p = b := by
        intro hcase
        unfold b at hcase
        apply h1
        rw [hleft]
        exact hcase
      have h2 : ¬ t % p = delta := fun hcase => h1' (hiff.mpr hcase)
      rw [decide_eq_false h1, decide_eq_false h2]
  rw [hbrute]
  unfold aClosed
  let N := lam - 1 - k
  change (if delta ≤ N then (N - delta) / p + 1 else 0) =
    sumUpTo (N + 1) (fun t => ind (decide (t % p = delta)))
  by_cases hle : delta ≤ N
  · rw [ite_eq_left hle]
    let q := (N - delta) / p
    let s := (N - delta) % p
    have hs : s < p := Nat.mod_lt _ hp
    have hdecomp : p * q + s = N - delta := by
      have := Nat.div_add_mod (N - delta) p
      have hq : (N - delta) / p = q := rfl
      have hs' : (N - delta) % p = s := rfl
      rw [hq, hs'] at this
      exact this
    have hNdecomp : N = delta + (p * q + s) := by omega
    have hMtot : N + 1 = delta + (q * p + (s + 1)) := by
      have hpq : p * q = q * p := Nat.mul_comm p q
      omega
    symm
    change sumUpTo (N + 1) (fun t => ind (decide (t % p = delta))) = q + 1
    rw [hMtot]
    rw [sumUpTo_add_range]
    have hfirst : sumUpTo delta (fun t => ind (decide (t % p = delta))) = 0 := by
      have hzero : sumUpTo delta (fun t => ind (decide (t % p = delta))) =
          sumUpTo delta (fun _ => 0) := by
        apply sumUpTo_congr
        intro t ht
        have htmod : t % p = t := Nat.mod_eq_of_lt (by omega)
        have hne : t ≠ delta := by omega
        have hdec : decide (t % p = delta) = false := by
          rw [htmod]
          exact decide_eq_false hne
        simp [ind, hdec]
      rw [hzero, sumUpTo_zero]
    rw [hfirst, Nat.zero_add]
    have htail : sumUpTo (q * p + (s + 1)) (fun i =>
        ind (decide ((delta + i) % p = delta))) =
        sumUpTo (q * p + (s + 1)) (fun i => ind (decide (i % p = 0))) :=
      sum_mod_shift_zero p delta (q * p + (s + 1)) hp hdeltaP
    rw [htail]
    rw [sumUpTo_add_range]
    rw [sum_mod_period p 0 q hp hp]
    have hrem : sumUpTo (s + 1) (fun i =>
        ind (decide ((q * p + i) % p = 0))) =
        sumUpTo (s + 1) (fun i => ind (decide (i % p = 0))) := by
      apply sumUpTo_congr
      intro i hi
      have hmod : (q * p + i) % p = i % p := by
        rw [Nat.mul_comm q p]
        exact Nat.mul_add_mod p q i
      rw [hmod]
    rw [hrem]
    have hsp : s + 1 ≤ p := by omega
    rw [sum_mod_prefix p 0 (s + 1) hp hp hsp]
    have h0lt : 0 < s + 1 := Nat.succ_pos s
    simp [h0lt]
  · rw [ite_eq_right hle]
    change 0 = sumUpTo (N + 1) (fun t => ind (decide (t % p = delta)))
    have hzero : sumUpTo (N + 1) (fun t => ind (decide (t % p = delta))) =
        sumUpTo (N + 1) (fun _ => 0) := by
      apply sumUpTo_congr
      intro t ht
      have htN : t ≤ N := by omega
      have htlt : t < delta := by omega
      have htltp : t < p := by omega
      have hmod : t % p = t := Nat.mod_eq_of_lt htltp
      have hne : t % p ≠ delta := by
        rw [hmod]
        omega
      have hdec : decide (t % p = delta) = false := decide_eq_false hne
      simp [ind, hdec]
    rw [hzero, sumUpTo_zero]

end Arithmetic


section Items12

theorem positions_N (h p k : Nat) (S P : Nat → Fin q) (phi : Nat) :
    N h p k S P phi = countUpTo h (fun x => rmatch h p S P x phi k) := rfl

theorem positions_c (h p lam : Nat) (S P : Nat → Fin q) (phi : Nat) :
    c h p lam S P phi = countUpTo h (fun x => rmatch h p S P x phi lam) := rfl

theorem count_formula (h p k lam : Nat) (S P : Nat → Fin q) (phi : Nat)
    (hklt : k < lam) (hn : 0 < h) (hp : 0 < p) (hphi : phi < p)
    (hGap : Gap h p k lam S P) :
    c h p lam S P phi =
      N h p k S P phi -
        sumUpTo p (fun psi => aClosed phi psi k lam p * T h p lam S P psi) := by
  have hk : k ≤ lam := by omega
  have hnd := N_decomp h p k lam S P phi hk hn hp hphi
  have hterm : ∀ t, t < lam - k →
      Td h p (k + t) S P ((phi + (k + t)) % p) =
        T h p lam S P ((phi + (k + t)) % p) := by
    intro t ht
    exact Td_eq_T_under_gap h p k lam (k + t) S P
      (by omega) (by omega) hn hp hGap ((phi + (k + t)) % p)
  have hsum1 : sumUpTo (lam - k) (fun t =>
        Td h p (k + t) S P ((phi + (k + t)) % p)) =
      sumUpTo (lam - k) (fun t =>
        T h p lam S P ((phi + (k + t)) % p)) :=
    sumUpTo_congr hterm
  have h2 := sumUpTo_phase_fiber p phi k (lam - k) hp
    (fun psi => T h p lam S P psi)
  have hsum3 : sumUpTo p (fun psi =>
        countUpTo (lam - k) (fun t =>
          decide ((phi + (k + t)) % p = psi % p)) *
          T h p lam S P psi) =
      sumUpTo p (fun psi =>
        aBrute phi psi k lam p * T h p lam S P psi) := by
    apply sumUpTo_congr
    intro psi hpsi
    unfold aBrute
    rfl
  have hsum4 : sumUpTo p (fun psi =>
        aBrute phi psi k lam p * T h p lam S P psi) =
      sumUpTo p (fun psi =>
        aClosed phi psi k lam p * T h p lam S P psi) := by
    apply sumUpTo_congr
    intro psi hpsi
    rw [aClosed_eq_aBrute phi psi k lam p hp hklt]
  have hsumEq : sumUpTo (lam - k) (fun t =>
        Td h p (k + t) S P ((phi + (k + t)) % p)) =
      sumUpTo p (fun psi =>
        aClosed phi psi k lam p * T h p lam S P psi) := by
    calc sumUpTo (lam - k) (fun t =>
          Td h p (k + t) S P ((phi + (k + t)) % p))
        = sumUpTo (lam - k) (fun t =>
          T h p lam S P ((phi + (k + t)) % p)) := hsum1
      _ = sumUpTo p (fun psi =>
          countUpTo (lam - k) (fun t =>
            decide ((phi + (k + t)) % p = psi % p)) *
            T h p lam S P psi) := h2
      _ = sumUpTo p (fun psi =>
          aBrute phi psi k lam p * T h p lam S P psi) := hsum3
      _ = sumUpTo p (fun psi =>
          aClosed phi psi k lam p * T h p lam S P psi) := hsum4
  have hNformula : N h p k S P phi =
      c h p lam S P phi +
        sumUpTo p (fun psi =>
          aClosed phi psi k lam p * T h p lam S P psi) := by
    calc N h p k S P phi
        = c h p lam S P phi +
          sumUpTo (lam - k) (fun t =>
            Td h p (k + t) S P ((phi + (k + t)) % p)) := hnd
      _ = c h p lam S P phi +
          sumUpTo p (fun psi =>
            aClosed phi psi k lam p * T h p lam S P psi) := by
            rw [hsumEq]
  rw [hNformula]
  omega

end Items12


section Item3

theorem T_le_Td (h p d lam : Nat) (S P : Nat → Fin q) (psi : Nat)
    (hd : d ≤ lam) (hn : 0 < h) (hp : 0 < p) :
    T h p lam S P psi ≤ Td h p d S P psi := by
  unfold T Td
  apply countUpTo_le
  intro e he hb
  have hb1 : breakAfter h p S P e psi = true := by
    cases hbreak : breakAfter h p S P e psi <;> simp_all
  have hl : lmatch h p S P e psi lam = true := by
    cases hlm : lmatch h p S P e psi lam <;> simp_all
  have hld : lmatch h p S P e psi d = true :=
    lmatch_mono_le h p S P e psi d lam hn hp hd hl
  simp [hb1, hld]

theorem not_gap_witness (h p k lam : Nat) (S P : Nat → Fin q)
    (hfail : ¬ Gap h p k lam S P) :
    ∃ e psi, breakAfter h p S P e psi = true ∧
      lmatch h p S P e psi k = true ∧
      lmatch h p S P e psi lam = false := by
  apply Classical.byContradiction
  intro hnone
  apply hfail
  intro e psi hb hk
  by_cases hlam : lmatch h p S P e psi lam = true
  · exact hlam
  · have hlf : lmatch h p S P e psi lam = false := by
      cases h : lmatch h p S P e psi lam <;> simp_all
    exact False.elim (hnone ⟨e, psi, hb, hk, hlf⟩)

theorem necessity_no_gap (h p k lam : Nat) (S P : Nat → Fin q)
    (hklt : k < lam) (hn : 0 < h) (hp : 0 < p)
    (hfail : ¬ Gap h p k lam S P) :
    ∃ phi, phi < p ∧
      c h p lam S P phi <
        N h p k S P phi -
          sumUpTo p (fun psi =>
            aClosed phi psi k lam p * T h p lam S P psi) := by
  obtain ⟨e, psi, hbe, hlk, hll⟩ := not_gap_witness h p k lam S P hfail
  -- normalize e and psi
  let e0 := e % h
  let psi0 := psi % p
  have he0 : e0 < h := Nat.mod_lt e hn
  have hpsi0 : psi0 < p := Nat.mod_lt psi hp
  have hbe0 : breakAfter h p S P e0 psi0 = true := by
    unfold e0 psi0
    rw [breakAfter_mod]
    exact hbe
  have hlk0 : lmatch h p S P e0 psi0 k = true := by
    have htmp := hlk
    rw [lmatch_mod_e h p S P e psi k hn] at htmp
    rw [lmatch_mod_phase h p S P (e % h) psi k hp] at htmp
    exact htmp
  have hll0 : lmatch h p S P e0 psi0 lam = false := by
    have htmp := hll
    rw [lmatch_mod_e h p S P e psi lam hn] at htmp
    rw [lmatch_mod_phase h p S P (e % h) psi lam hp] at htmp
    exact htmp
  let phi := (psi0 + p - (k % p)) % p
  have hphi : phi < p := Nat.mod_lt _ hp
  have hphik : (phi + k) % p = psi0 := by
    unfold phi
    exact mod_sub_add_cancel p psi0 k hp hpsi0
  refine ⟨phi, hphi, ?_⟩
  let m := lam - k
  have hmpos : 0 < m := by omega
  let f : Nat → Nat := fun t =>
    Td h p (k + t) S P ((phi + (k + t)) % p)
  let g : Nat → Nat := fun t =>
    T h p lam S P ((phi + (k + t)) % p)
  have hTd_gt : T h p lam S P psi0 < Td h p k S P psi0 := by
    unfold T Td
    apply countUpTo_lt
    · intro x hx hb
      have hb1 : breakAfter h p S P x psi0 = true := by
        cases hbreak : breakAfter h p S P x psi0 <;> simp_all
      have hl : lmatch h p S P x psi0 lam = true := by
        cases hlm : lmatch h p S P x psi0 lam <;> simp_all
      have hk' : lmatch h p S P x psi0 k = true :=
        lmatch_mono_le h p S P x psi0 k lam hn hp (by omega) hl
      simp [hb1, hk']
    · refine ⟨e0, he0, ?_, ?_⟩
      · simp [hbe0, hll0]
      · simp [hbe0, hlk0]
  have hle : ∀ t, t < m → g t ≤ f t := by
    intro t ht
    apply T_le_Td h p (k + t) lam S P _ (by omega) hn hp
  have hstrict : g 0 < f 0 := by
    dsimp [f, g]
    rw [hphik]
    exact hTd_gt
  have hsum_gt : sumUpTo m g < sumUpTo m f := by
    apply sumUpTo_lt
    · intro t ht
      exact hle t ht
    · exact ⟨0, hmpos, hstrict⟩
  have hgA : sumUpTo m g =
      sumUpTo p (fun psi =>
        aClosed phi psi k lam p * T h p lam S P psi) := by
    have h2 := sumUpTo_phase_fiber p phi k m hp
      (fun psi => T h p lam S P psi)
    calc sumUpTo m g
        = sumUpTo p (fun psi =>
            countUpTo m (fun t =>
              decide ((phi + (k + t)) % p = psi % p)) *
              T h p lam S P psi) := h2
      _ = sumUpTo p (fun psi =>
            aBrute phi psi k lam p * T h p lam S P psi) := by
          apply sumUpTo_congr
          intro psi hpsi
          unfold aBrute m
          rfl
      _ = sumUpTo p (fun psi =>
            aClosed phi psi k lam p * T h p lam S P psi) := by
          apply sumUpTo_congr
          intro psi hpsi
          rw [aClosed_eq_aBrute phi psi k lam p hp hklt]
  have hnd := N_decomp h p k lam S P phi (by omega) hn hp hphi
  change N h p k S P phi =
    c h p lam S P phi + sumUpTo m f at hnd
  rw [hnd, ← hgA]
  omega

end Item3


section Patterns

/-- Match of an arbitrary finite word `W` at start `x` in circular `S`. -/
def wordMatch (h : Nat) (S W : Nat → Fin q) (x : Nat) : Nat → Bool
  | 0 => true
  | m + 1 => decide (S ((x + m) % h) = W m) && wordMatch h S W x m

/-- Number of cyclic occurrences of the length-`m` word `W` in `S`. -/
def cWord (h : Nat) (S W : Nat → Fin q) (m : Nat) : Nat :=
  countUpTo h (fun x => wordMatch h S W x m)

/-- The `b`-th letter of an alphabet `Fin q` (totalized outside `[0,q)`). -/
def letter (q : Nat) (hq : 0 < q) (b : Nat) : Fin q :=
  if hb : b < q then ⟨b, hb⟩ else ⟨0, hq⟩

/-- Length `d+1` word: a `d`-prefix of `P` ending at phase `psi = start+d`,
then a break letter `b`. -/
def suffixWord (P : Nat → Fin q) (p start d : Nat) (b : Fin q) : Nat → Fin q :=
  fun i => if i = d then b else P ((start + i) % p)

/-- Length `d+1` word: break letter `b` followed by the `d`-word of `P`
starting at phase `phi`. -/
def prefixWord (P : Nat → Fin q) (p phi _d : Nat) (b : Fin q) : Nat → Fin q :=
  fun i => if i = 0 then b else P ((phi + (i - 1)) % p)

/-- Number of starts of maximal `P`-matches of length at least `d`
with start phase `phi` (i.e. break before and forward match of length `d`). -/
def StartCount (h p d : Nat) (S P : Nat → Fin q) (phi : Nat) : Nat :=
  countUpTo h (fun x => breakBefore h p S P x phi && rmatch h p S P x phi d)

theorem wordMatch_congr (h : Nat) (S : Nat → Fin q) (x m : Nat)
    {W1 W2 : Nat → Fin q}
    (hagree : ∀ i, i < m → W1 i = W2 i) :
    wordMatch h S W1 x m = wordMatch h S W2 x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hlast : W1 m = W2 m := hagree m (Nat.lt_succ_self m)
      have hprev : wordMatch h S W1 x m = wordMatch h S W2 x m :=
        ih (fun i hi => hagree i (Nat.lt_trans hi (Nat.lt_succ_self m)))
      simp [wordMatch, hlast, hprev]

theorem wordMatch_agrees_period (h p : Nat) (S P : Nat → Fin q)
    (x start m : Nat) {W : Nat → Fin q}
    (hagree : ∀ i, i < m → W i = P ((start + i) % p)) :
    wordMatch h S W x m = rmatch h p S P x start m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hlast : W m = P ((start + m) % p) :=
        hagree m (Nat.lt_succ_self m)
      have hprev : wordMatch h S W x m = rmatch h p S P x start m :=
        ih (fun i hi => hagree i (Nat.lt_trans hi (Nat.lt_succ_self m)))
      rw [wordMatch, rmatch_succ_eq, hlast, hprev]

theorem wordMatch_suffix (h p : Nat) (S P : Nat → Fin q)
    (x start d : Nat) (b : Fin q) :
    wordMatch h S (suffixWord P p start d b) x (d + 1) =
      (decide (S ((x + d) % h) = b) &&
        rmatch h p S P x start d) := by
  have hprev : wordMatch h S (suffixWord P p start d b) x d =
      rmatch h p S P x start d := by
    apply wordMatch_agrees_period h p S P x start d
    intro i hi
    simp [suffixWord, Nat.ne_of_lt hi]
  have hlast : suffixWord P p start d b d = b := by
    simp [suffixWord]
  rw [wordMatch, hlast, hprev]

theorem wordMatch_prefix (h p : Nat) (S P : Nat → Fin q)
    (x phi d : Nat) (b : Fin q) :
    wordMatch h S (prefixWord P p phi d b) x (d + 1) =
      (decide (S (x % h) = b) &&
        rmatch h p S P ((x + 1) % h) phi d) := by
  induction d with
  | zero => simp [wordMatch, prefixWord, rmatch]
  | succ d ih =>
      rw [wordMatch]
      have hsame : wordMatch h S (prefixWord P p phi (d + 1) b) x (d + 1) =
          wordMatch h S (prefixWord P p phi d b) x (d + 1) := by
        apply wordMatch_congr
        intro i hi
        simp [prefixWord]
      have hlast : prefixWord P p phi (d + 1) b (d + 1) =
          P ((phi + d) % p) := by
        simp [prefixWord]
      rw [hsame, ih, hlast]
      rw [rmatch_succ_eq]
      have hpos : ((((x + 1) % h) + d) % h) = (x + d + 1) % h := by
        rw [Nat.mod_add_mod (x + 1) h d]
        congr 1
        omega
      rw [hpos]
      cases hA : decide (S ((x + d + 1) % h) = P ((phi + d) % p)) <;>
        cases hB : decide (S (x % h) = b) <;> simp

theorem letter_lt (q : Nat) (hq : 0 < q) (b : Nat) (hb : b < q) :
    letter q hq b = ⟨b, hb⟩ := by
  unfold letter
  simp [hb]

theorem letter_val (q : Nat) (hq : 0 < q) (s : Fin q) :
    letter q hq s.val = s := by
  unfold letter
  simp [s.isLt]

theorem letter_injective (q : Nat) (hq : 0 < q) (a b : Nat)
    (ha : a < q) (hb : b < q)
    (h : letter q hq a = letter q hq b) : a = b := by
  have hv := congrArg Fin.val h
  rw [letter_lt q hq a ha, letter_lt q hq b hb] at hv
  exact hv


theorem sum_suffix_occurrences (h p d start psi : Nat) (S P : Nat → Fin q)
    (hq : 0 < q) (hn : 0 < h) (hp : 0 < p)
    (hstartLt : start < p) (_hpsi : psi < p)
    (hstart : (start + d) % p = psi) :
    sumUpTo q (fun b =>
      if letter q hq b = P psi then 0
      else cWord h S (suffixWord P p start d (letter q hq b)) (d + 1)) =
      Td h p d S P psi := by
  have h1 : sumUpTo q (fun b =>
      if letter q hq b = P psi then 0
      else cWord h S (suffixWord P p start d (letter q hq b)) (d + 1)) =
      sumUpTo q (fun b =>
        sumUpTo h (fun x =>
          if letter q hq b = P psi then 0
          else ind (wordMatch h S
            (suffixWord P p start d (letter q hq b)) x (d + 1)))) := by
    apply sumUpTo_congr
    intro b hb
    unfold cWord countUpTo
    by_cases hc : letter q hq b = P psi
    · simp [hc, sumUpTo_zero]
    · simp [hc]
  rw [h1, sumUpTo_swap]
  have hcollapse : ∀ x,
      sumUpTo q (fun b =>
        if letter q hq b = P psi then 0
        else ind (wordMatch h S
          (suffixWord P p start d (letter q hq b)) x (d + 1))) =
      (if S ((x + d) % h) = P psi then 0
        else ind (rmatch h p S P x start d)) := by
    intro x
    let s := S ((x + d) % h)
    let sval := s.val
    have hsval : sval < q := s.isLt
    have hsingle : sumUpTo q (fun b =>
        if letter q hq b = P psi then 0
        else ind (wordMatch h S
          (suffixWord P p start d (letter q hq b)) x (d + 1))) =
        sumUpTo q (fun b =>
          if b = sval then
            (if s = P psi then 0 else ind (rmatch h p S P x start d))
          else 0) := by
      apply sumUpTo_congr
      intro b hb
      by_cases hbs : b = sval
      · subst b
        have hletter : letter q hq sval = s := letter_val q hq s
        have hwm : wordMatch h S
            (suffixWord P p start d (letter q hq sval)) x (d + 1) =
            rmatch h p S P x start d := by
          rw [wordMatch_suffix]
          have hdec : decide (S ((x + d) % h) = letter q hq sval) = true := by
            rw [hletter]
            exact decide_eq_true rfl
          simp [hdec]
        rw [hwm, hletter]
        simp
      · have hbq : b < q := hb
        have hletter_ne : letter q hq b ≠ s := by
          intro heq
          have hval : b = sval := by
            have hv := congrArg Fin.val heq
            rw [letter_lt q hq b hbq] at hv
            exact hv
          exact hbs hval
        have hdec : decide (S ((x + d) % h) = letter q hq b) = false := by
          exact decide_eq_false (fun h => hletter_ne h.symm)
        have hwm0 : wordMatch h S
            (suffixWord P p start d (letter q hq b)) x (d + 1) = false := by
          rw [wordMatch_suffix]
          simp [hdec]
        simp [hbs, hwm0, ind]
    rw [hsingle]
    have hsingleVal := sumUpTo_single q sval hsval
      (fun _ => if s = P psi then 0 else ind (rmatch h p S P x start d))
    simpa using hsingleVal
  rw [sumUpTo_congr (fun x hx => hcollapse x)]
  have hcount : sumUpTo h (fun x =>
      if S ((x + d) % h) = P psi then 0
      else ind (rmatch h p S P x start d)) =
      countUpTo h (fun x => rmatch h p S P x start d &&
        !decide (S ((x + d) % h) = P psi)) := by
    unfold countUpTo
    apply sumUpTo_congr
    intro x hx
    by_cases hEq : S ((x + d) % h) = P psi
    · have hdec : decide (S ((x + d) % h) = P psi) = true :=
        decide_eq_true hEq
      simp [hEq, ind]
    · have hdec : decide (S ((x + d) % h) = P psi) = false :=
        decide_eq_false hEq
      simp [hEq, ind]
  rw [hcount]
  have hbd : countUpTo h (fun x => rmatch h p S P x start d &&
        !decide (S ((x + d) % h) = P psi)) =
      countUpTo h (fun x => rmatch h p S P x start d &&
        !rmatch h p S P x start (d + 1)) := by
    apply countUpTo_congr
    intro x hx
    rw [rmatch_succ_eq]
    have hphase : P ((start + d) % p) = P psi := by rw [hstart]
    rw [hphase]
    cases hrd : rmatch h p S P x start d <;> simp
  rw [hbd]
  have htd := count_Bd_eq_Td h p S P start d hn hp hstartLt
  rw [htd, hstart]


theorem sum_prefix_occurrences (h p d phi : Nat) (S P : Nat → Fin q)
    (hq : 0 < q) (hn : 0 < h) (_hp : 0 < p) :
    sumUpTo q (fun b =>
      if letter q hq b = P ((phi + p - 1) % p) then 0
      else cWord h S (prefixWord P p phi d (letter q hq b)) (d + 1)) =
      StartCount h p d S P phi := by
  let prev := (phi + p - 1) % p
  have h1 : sumUpTo q (fun b =>
      if letter q hq b = P prev then 0
      else cWord h S (prefixWord P p phi d (letter q hq b)) (d + 1)) =
      sumUpTo q (fun b =>
        sumUpTo h (fun x =>
          if letter q hq b = P prev then 0
          else ind (wordMatch h S
            (prefixWord P p phi d (letter q hq b)) x (d + 1)))) := by
    apply sumUpTo_congr
    intro b hb
    unfold cWord countUpTo
    by_cases hc : letter q hq b = P prev
    · simp [hc, sumUpTo_zero]
    · simp [hc]
  have hcollapse : ∀ x,
      sumUpTo q (fun b =>
        if letter q hq b = P prev then 0
        else ind (wordMatch h S
          (prefixWord P p phi d (letter q hq b)) x (d + 1))) =
      (if S (x % h) = P prev then 0
        else ind (rmatch h p S P ((x + 1) % h) phi d)) := by
    intro x
    let s := S (x % h)
    let sval := s.val
    have hsval : sval < q := s.isLt
    have hsingle : sumUpTo q (fun b =>
        if letter q hq b = P prev then 0
        else ind (wordMatch h S
          (prefixWord P p phi d (letter q hq b)) x (d + 1))) =
        sumUpTo q (fun b =>
          if b = sval then
            (if s = P prev then 0 else ind (rmatch h p S P ((x + 1) % h) phi d))
          else 0) := by
      apply sumUpTo_congr
      intro b hb
      by_cases hbs : b = sval
      · subst b
        have hletter : letter q hq sval = s := letter_val q hq s
        have hwm : wordMatch h S
            (prefixWord P p phi d (letter q hq sval)) x (d + 1) =
            rmatch h p S P ((x + 1) % h) phi d := by
          rw [wordMatch_prefix]
          have hdec : decide (S (x % h) = letter q hq sval) = true := by
            rw [hletter]
            exact decide_eq_true rfl
          simp [hdec]
        rw [hwm, hletter]
        simp
      · have hbq : b < q := hb
        have hletter_ne : letter q hq b ≠ s := by
          intro heq
          have hval : b = sval := by
            have hv := congrArg Fin.val heq
            rw [letter_lt q hq b hbq] at hv
            exact hv
          exact hbs hval
        have hdec : decide (S (x % h) = letter q hq b) = false := by
          exact decide_eq_false (fun h => hletter_ne h.symm)
        have hwm0 : wordMatch h S
            (prefixWord P p phi d (letter q hq b)) x (d + 1) = false := by
          rw [wordMatch_prefix]
          simp [hdec]
        simp [hbs, hwm0, ind]
    rw [hsingle]
    have hsingleVal := sumUpTo_single q sval hsval
      (fun _ => if s = P prev then 0 else ind (rmatch h p S P ((x + 1) % h) phi d))
    simpa using hsingleVal
  rw [h1, sumUpTo_swap]
  rw [sumUpTo_congr (fun x hx => hcollapse x)]
  have hcount : sumUpTo h (fun x =>
      if S (x % h) = P prev then 0
      else ind (rmatch h p S P ((x + 1) % h) phi d)) =
      countUpTo h (fun x =>
        !decide (S (x % h) = P prev) &&
          rmatch h p S P ((x + 1) % h) phi d) := by
    unfold countUpTo
    apply sumUpTo_congr
    intro x hx
    by_cases hEq : S (x % h) = P prev
    · have hdec : decide (S (x % h) = P prev) = true := decide_eq_true hEq
      simp [hEq, ind]
    · have hdec : decide (S (x % h) = P prev) = false := decide_eq_false hEq
      simp [hEq, ind]
  rw [hcount]
  have hpred : ∀ x,
      (!decide (S (x % h) = P prev) &&
          rmatch h p S P ((x + 1) % h) phi d) =
      (breakBefore h p S P ((x + 1) % h) phi &&
          rmatch h p S P ((x + 1) % h) phi d) := by
    intro x
    unfold breakBefore
    have hidx : (((x + 1) % h + h - 1) % h) = x % h := by
      have hsub : (x + 1) % h + h - 1 = (x + 1) % h + (h - 1) := by omega
      rw [hsub, Nat.mod_add_mod (x + 1) h (h - 1)]
      have harg : x + 1 + (h - 1) = x + h := by omega
      rw [harg, Nat.add_mod_right]
    rw [hidx]
  have hstep : countUpTo h (fun x =>
        !decide (S (x % h) = P prev) &&
          rmatch h p S P ((x + 1) % h) phi d) =
      countUpTo h (fun x =>
        breakBefore h p S P ((x + 1) % h) phi &&
          rmatch h p S P ((x + 1) % h) phi d) := by
    apply countUpTo_congr
    intro x hx
    exact hpred x
  rw [hstep]
  have hshift := countUpTo_mod_shift h hn 1
    (fun y => breakBefore h p S P y phi && rmatch h p S P y phi d)
  rw [hshift]
  rfl


theorem rmatch_get (h p : Nat) (S P : Nat → Fin q) (x phi l i : Nat)
    (hl : rmatch h p S P x phi l = true) (hi : i < l) :
    S ((x + i) % h) = P ((phi + i) % p) := by
  induction l with
  | zero => omega
  | succ l ih =>
      by_cases hieq : i = l
      · subst i
        exact ((rmatch_true_succ h p S P x phi l).mp hl).1
      · have hil : i < l := by omega
        have hlow := ((rmatch_true_succ h p S P x phi l).mp hl).2
        exact ih hlow hil

theorem lmatch_symbol (h p : Nat) (S P : Nat → Fin q) (e psi l i : Nat)
    (hl : lmatch h p S P e psi l = true) (hi : i < l) :
    S ((((e + h - (l % h)) % h) + i) % h) =
      P ((((psi + p - (l % p)) % p) + i) % p) := by
  unfold lmatch at hl
  exact rmatch_get h p S P _ _ l i hl hi

theorem rmatch_of_no_break (h p : Nat) (S P : Nat → Fin q) (x phi d : Nat)
    (hnb : ∀ j, j < d →
      breakAfter h p S P ((x + j) % h) ((phi + j) % p) = false) :
    rmatch h p S P x phi d = true := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have hprev := ih (fun j hj => hnb j (by omega))
      have hb := hnb d (Nat.lt_succ_self d)
      unfold breakAfter at hb
      have heq : decide (S ((x + d) % h) = P ((phi + d) % p)) = true := by
        cases h : decide (S ((x + d) % h) = P ((phi + d) % p)) <;> simp_all
      rw [rmatch_succ_eq]
      simp [heq, hprev]

theorem exists_first_break (B : Nat → Bool) : ∀ M : Nat,
    (∃ d, d < M ∧ B d = true) →
    ∃ d, d < M ∧ B d = true ∧ ∀ j, j < d → B j = false := by
  intro M
  induction M with
  | zero =>
      intro hex
      obtain ⟨d, hd, _⟩ := hex
      omega
  | succ M ih =>
      intro hex
      by_cases hM : B M = true
      · by_cases hbefore : ∃ d, d < M ∧ B d = true
        · obtain ⟨d, hdM, hdB, hdmin⟩ := ih hbefore
          exact ⟨d, by omega, hdB, hdmin⟩
        · refine ⟨M, Nat.lt_succ_self M, hM, ?_⟩
          intro j hj
          by_cases hjB : B j = true
          · exact False.elim (hbefore ⟨j, by omega, hjB⟩)
          · cases h : B j <;> simp_all
      · have hexbefore : ∃ d, d < M ∧ B d = true := by
          obtain ⟨d, hd, hb⟩ := hex
          have hne : d ≠ M := by
            intro heq
            subst d
            exact hM hb
          exact ⟨d, by omega, hb⟩
        obtain ⟨d, hdM, hdB, hdmin⟩ := ih hexbefore
        exact ⟨d, by omega, hdB, hdmin⟩

theorem mod_mul_right_sub_one (n m x : Nat) (hn : 0 < n) (hm : 0 < m) :
    (x + (n * m - 1)) % n = (x + n - 1) % n := by
  have hm1 : m = (m - 1) + 1 := by omega
  have hmul : n * m = n * (m - 1) + n := by
    calc n * m = n * ((m - 1) + 1) := congrArg (fun t => n * t) hm1
      _ = n * (m - 1) + n * 1 := Nat.mul_add n (m - 1) 1
      _ = n * (m - 1) + n := by rw [Nat.mul_one]
  have harg : x + (n * m - 1) = (x + n - 1) + n * (m - 1) := by omega
  rw [harg]
  exact Nat.add_mul_mod_self_left (x + n - 1) n (m - 1)

theorem mod_mul_left_sub_one (n m x : Nat) (hn : 0 < n) (hm : 0 < m) :
    (x + (n * m - 1)) % m = (x + m - 1) % m := by
  have hmul0 : n * m = m * n := Nat.mul_comm n m
  have hn1 : n = (n - 1) + 1 := by omega
  have hmul : m * n = m * (n - 1) + m := by
    calc m * n = m * ((n - 1) + 1) := congrArg (fun t => m * t) hn1
      _ = m * (n - 1) + m * 1 := Nat.mul_add m (n - 1) 1
      _ = m * (n - 1) + m := by rw [Nat.mul_one]
  have harg : x + (n * m - 1) = (x + m - 1) + m * (n - 1) := by omega
  rw [harg]
  exact Nat.add_mul_mod_self_left (x + m - 1) m (n - 1)

theorem exists_break_ahead (h p : Nat) (S P : Nat → Fin q)
    (hn : 0 < h) (hp : 0 < p) (x phi : Nat)
    (hb : breakBefore h p S P x phi = true) :
    ∃ d, d < h * p ∧
      breakAfter h p S P ((x + d) % h) ((phi + d) % p) = true := by
  apply Classical.byContradiction
  intro hnone
  have hno : ∀ d, d < h * p →
      breakAfter h p S P ((x + d) % h) ((phi + d) % p) = false := by
    intro d hd
    by_cases htrue : breakAfter h p S P ((x + d) % h) ((phi + d) % p) = true
    · exact False.elim (hnone ⟨d, hd, htrue⟩)
    · cases hval : breakAfter h p S P ((x + d) % h) ((phi + d) % p) <;>
        simp_all
  have hrM : rmatch h p S P x phi (h * p) = true :=
    rmatch_of_no_break h p S P x phi (h * p) hno
  have hi : h * p - 1 < h * p := by
    have hMpos : 0 < h * p := Nat.mul_pos hn hp
    omega
  have hsym := rmatch_get h p S P x phi (h * p) (h * p - 1) hrM hi
  have hxmod := mod_mul_right_sub_one h p x hn hp
  have hpmod := mod_mul_left_sub_one h p phi hn hp
  rw [hxmod, hpmod] at hsym
  unfold breakBefore at hb
  have hdec : decide (S ((x + h - 1) % h) = P ((phi + p - 1) % p)) = false := by
    cases h : decide (S ((x + h - 1) % h) = P ((phi + p - 1) % p)) <;>
      simp_all
  have htrue := decide_eq_true hsym
  rw [hdec] at htrue
  contradiction

theorem breakBefore_false_of_lmatch (h p : Nat) (S P : Nat → Fin q)
    (x phi d lam : Nat) (hn : 0 < h) (hp : 0 < p)
    (hphi : phi < p) (hdlt : d < lam)
    (hlm : lmatch h p S P ((x + d) % h) ((phi + d) % p) lam = true) :
    breakBefore h p S P x phi = false := by
  let e := (x + d) % h
  let psi := (phi + d) % p
  have he : e < h := by
    dsimp [e]
    exact Nat.mod_lt _ hn
  have hpsi : psi < p := by
    dsimp [psi]
    exact Nat.mod_lt _ hp
  let start := (e + h - (lam % h)) % h
  let phase := (psi + p - (lam % p)) % p
  have hrm : rmatch h p S P start phase lam = true := by
    dsimp [start, phase]
    unfold lmatch at hlm
    exact hlm
  have hstart_e : (start + lam) % h = e :=
    mod_sub_add_cancel h e lam hn he
  have hphase_psi : (phase + lam) % p = psi :=
    mod_sub_add_cancel p psi lam hp hpsi
  let g := lam - d
  have hgd : d + g = lam := by dsimp [g]; omega
  let i := g - 1
  have hilt : i < lam := by dsimp [i, g]; omega
  have hsym := rmatch_get h p S P start phase lam i hrm hilt
  have hstepH : (start + i + 1 + d) % h = (x + d) % h := by
    have harg : start + i + 1 + d = start + lam := by
      dsimp [i, g]
      omega
    rw [harg]
    have hedef : e = (x + d) % h := rfl
    rw [← hedef]
    exact hstart_e
  have hcancelD := mod_add_cancel h (start + i + 1) x d hn hstepH
  have hxprev : (x + h - 1 + 1) % h = x % h := by
    have hargx : x + h - 1 + 1 = x + h := by omega
    rw [hargx, Nat.add_mod_right]
  have hstepH2 : (start + i + 1) % h = (x + h - 1 + 1) % h :=
    hcancelD.trans hxprev.symm
  have hposEq : (start + i) % h = (x + h - 1) % h := by
    apply mod_add_cancel h (start + i) (x + h - 1) 1 hn
    exact hstepH2
  have hstepP : (phase + i + 1 + d) % p = (phi + d) % p := by
    have harg : phase + i + 1 + d = phase + lam := by
      dsimp [i, g]
      omega
    rw [harg]
    have hpsidef : psi = (phi + d) % p := rfl
    rw [← hpsidef]
    exact hphase_psi
  have hcancelPd := mod_add_cancel p (phase + i + 1) phi d hp hstepP
  have hphiprev : (phi + p - 1 + 1) % p = phi % p := by
    have hargp : phi + p - 1 + 1 = phi + p := by omega
    rw [hargp, Nat.add_mod_right]
  have hphaseEq : (phase + i) % p = (phi + p - 1) % p := by
    apply mod_add_cancel p (phase + i) (phi + p - 1) 1 hp
    exact hcancelPd.trans hphiprev.symm
  rw [hposEq, hphaseEq] at hsym
  unfold breakBefore
  rw [decide_eq_true hsym]
  rfl

theorem rmatch_of_start_under_gap (h p k lam : Nat) (S P : Nat → Fin q)
    (x phi : Nat) (_hklt : k < lam) (hn : 0 < h) (hp : 0 < p)
    (hx : x < h) (hphi : phi < p) (hGap : Gap h p k lam S P)
    (hb : breakBefore h p S P x phi = true)
    (hrk : rmatch h p S P x phi k = true) :
    rmatch h p S P x phi lam = true := by
  obtain ⟨d0, hd0M, hd0B⟩ := exists_break_ahead h p S P hn hp x phi hb
  let B : Nat → Bool := fun j =>
    breakAfter h p S P ((x + j) % h) ((phi + j) % p)
  obtain ⟨d, hdM, hdB, hdmin⟩ :=
    exists_first_break B (h * p) ⟨d0, hd0M, hd0B⟩
  dsimp [B] at hdB
  have hrd : rmatch h p S P x phi d = true := by
    apply rmatch_of_no_break h p S P x phi d
    intro j hj
    dsimp [B] at hdmin
    exact hdmin j hj
  have hdk : k ≤ d := by
    by_cases hlt : d < k
    · have hsym := rmatch_get h p S P x phi k d hrk hlt
      have hdec : decide (S ((x + d) % h) = P ((phi + d) % p)) = false := by
        unfold breakAfter at hdB
        cases h : decide (S ((x + d) % h) = P ((phi + d) % p)) <;>
          simp_all
      have htrue := decide_eq_true hsym
      rw [hdec] at htrue
      contradiction
    · omega
  let e := (x + d) % h
  let psi := (phi + d) % p
  have hlmD : lmatch h p S P e psi d = true := by
    have hsh := lmatch_shift h p S P x phi d hn hp hx hphi
    dsimp [e, psi]
    rw [hsh]
    exact hrd
  have hlmK : lmatch h p S P e psi k = true :=
    lmatch_mono_le h p S P e psi k d hn hp hdk hlmD
  have hlmL : lmatch h p S P e psi lam = true :=
    hGap e psi hdB hlmK
  by_cases hle : lam ≤ d
  · exact rmatch_mono h p S P x phi lam d hle hrd
  · have hdlt : d < lam := by omega
    have hbf := breakBefore_false_of_lmatch h p S P x phi d lam hn hp hphi hdlt hlmL
    rw [hb] at hbf
    contradiction

end Patterns


section Items45

theorem end_patterns (h p k lam psi : Nat) (S P : Nat → Fin q)
    (hq : 0 < q) (hklt : k < lam) (hn : 0 < h) (hp : 0 < p)
    (hpsi : psi < p) (hGap : Gap h p k lam S P) :
    T h p lam S P psi =
      sumUpTo q (fun b =>
        if letter q hq b = P psi then 0
        else cWord h S
          (suffixWord P p ((psi + p - (k % p)) % p) k (letter q hq b))
          (k + 1)) ∧
    T h p lam S P psi =
      sumUpTo q (fun b =>
        if letter q hq b = P psi then 0
        else cWord h S
          (suffixWord P p ((psi + p - (lam % p)) % p) lam (letter q hq b))
          (lam + 1)) := by
  constructor
  · let startK := (psi + p - (k % p)) % p
    have hstartLt : startK < p := Nat.mod_lt _ hp
    have hstart : (startK + k) % p = psi :=
      mod_sub_add_cancel p psi k hp hpsi
    have hsum := sum_suffix_occurrences h p k startK psi S P
      hq hn hp hstartLt hpsi hstart
    have htd := Td_eq_T_under_gap h p k lam k S P
      (Nat.le_refl k) (by omega) hn hp hGap psi
    dsimp [startK] at hsum
    exact htd.symm.trans hsum.symm
  · let startL := (psi + p - (lam % p)) % p
    have hstartLt : startL < p := Nat.mod_lt _ hp
    have hstart : (startL + lam) % p = psi :=
      mod_sub_add_cancel p psi lam hp hpsi
    have hsum := sum_suffix_occurrences h p lam startL psi S P
      hq hn hp hstartLt hpsi hstart
    dsimp [startL] at hsum
    exact hsum.symm

theorem StartCount_eq_of_gap (h p k lam phi : Nat) (S P : Nat → Fin q)
    (hklt : k < lam) (hn : 0 < h) (hp : 0 < p) (hphi : phi < p)
    (hGap : Gap h p k lam S P) :
    StartCount h p k S P phi = StartCount h p lam S P phi := by
  unfold StartCount
  apply countUpTo_congr
  intro x hx
  by_cases hb : breakBefore h p S P x phi = true
  · by_cases hrk : rmatch h p S P x phi k = true
    · have hrl := rmatch_of_start_under_gap h p k lam S P x phi
        hklt hn hp hx hphi hGap hb hrk
      simp [hb, hrk, hrl]
    · have hkm : rmatch h p S P x phi k = false := by
        cases h : rmatch h p S P x phi k <;> simp_all
      have hlmfalse : rmatch h p S P x phi lam = false := by
        by_cases hrl : rmatch h p S P x phi lam = true
        · have hktrue := rmatch_mono h p S P x phi k lam (by omega) hrl
          contradiction
        · cases h : rmatch h p S P x phi lam <;> simp_all
      simp [hb, hkm, hlmfalse]
  · have hbf : breakBefore h p S P x phi = false := by
      cases h : breakBefore h p S P x phi <;> simp_all
    simp [hbf]

theorem start_patterns (h p k lam phi : Nat) (S P : Nat → Fin q)
    (hq : 0 < q) (hklt : k < lam) (hn : 0 < h) (hp : 0 < p)
    (hphi : phi < p) (hGap : Gap h p k lam S P) :
    StartCount h p lam S P phi =
      sumUpTo q (fun b =>
        if letter q hq b = P ((phi + p - 1) % p) then 0
        else cWord h S
          (prefixWord P p phi k (letter q hq b)) (k + 1)) ∧
    StartCount h p lam S P phi =
      sumUpTo q (fun b =>
        if letter q hq b = P ((phi + p - 1) % p) then 0
        else cWord h S
          (prefixWord P p phi lam (letter q hq b)) (lam + 1)) := by
  constructor
  · have hsumK := sum_prefix_occurrences h p k phi S P hq hn hp
    have hstartEq := StartCount_eq_of_gap h p k lam phi S P
      hklt hn hp hphi hGap
    exact hstartEq.symm.trans hsumK.symm
  · have hsumL := sum_prefix_occurrences h p lam phi S P hq hn hp
    exact hsumL.symm

end Items45

end AssemblyP1.leanm3lemmaPC506
