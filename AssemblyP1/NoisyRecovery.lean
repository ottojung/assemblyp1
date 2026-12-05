import AssemblyP1.NoisyReadModel
import AssemblyP1.OneSidedRateLimit

/-! A uniform, explicit noise-dependent separation bound for same-length
genomes, obtained by reconstructing a single clean-read probability
using a bounded signed inverse-channel statistic. -/
namespace AssemblyP1.NoisyRecovery
open ResearchQuestions ResearchPopulation FiniteReadRecovery
open FiniteReadRecoveryGenome GenomeSpectrumFibre
open NoisyReadModel PublicReadModel
open scoped Classical BigOperators

noncomputable def signal (ε : ℝ) : ℝ := 1 - 4*ε/3

noncomputable def inverseBase (ε : ℝ) (x y : DNA) : ℝ :=
  if x = y then 1-ε/3 else -ε/3

noncomputable def inverseRead (ε : ℝ) {L : ℕ} (x y : DNARead L) : ℝ :=
  ∏ i : Fin L, inverseBase ε (x i) (y i)

theorem inverseBase_eq (ε : ℝ) (hne : ε ≠ 3/4) (x y : DNA) :
    inverseBase ε x y = signal ε * baseChannel (-ε/signal ε) x y := by
  have hd : signal ε ≠ 0 := by unfold signal; intro h; apply hne; linarith
  unfold inverseBase baseChannel
  split
  · field_simp [hd]
    unfold signal
    ring
  · field_simp [hd]

theorem inverseRead_eq (ε : ℝ) (hne : ε ≠ 3/4) {L : ℕ} (x y : DNARead L) :
    inverseRead ε x y = signal ε ^ L * readChannel (-ε/signal ε) x y := by
  unfold inverseRead readChannel
  simp_rw [inverseBase_eq ε hne]
  rw [Finset.prod_mul_distrib]
  simp

theorem reconstruct_coordinate (ε : ℝ) (hne : ε ≠ 3/4) {L : ℕ}
    (p : DNARead L → ℝ) (x : DNARead L) :
    ∑ y : DNARead L, transform ε p y * inverseRead ε y x = signal ε ^ L * p x := by
  have hd : signal ε ≠ 0 := by unfold signal; intro h; apply hne; linarith
  have he : ε + (-ε/signal ε) - 4*ε*(-ε/signal ε)/3 = 0 := by
    field_simp [hd]
    unfold signal
    ring
  calc
    _ = signal ε ^ L * transform (-ε/signal ε) (transform ε p) x := by
      unfold transform
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [inverseRead_eq ε hne]
      ring
    _ = _ := by rw [transform_comp,he,transform_zero]

/-- A nonempty product of numbers in [-a,1-a] stays in that interval,
provided 0≤a≤1/2. -/
theorem interval_mul {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hb : -a ≤ b ∧ b ≤ 1-a) (hc : -a ≤ c ∧ c ≤ 1-a) :
    -a ≤ b*c ∧ b*c ≤ 1-a := by
  have hbabs : |b| ≤ 1-a := abs_le.mpr ⟨by linarith [hb.1],hb.2⟩
  have hcabs : |c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hu : b*c ≤ 1-a := calc
    b*c ≤ |b*c| := le_abs_self _
    _ = |b| * |c| := abs_mul _ _
    _ ≤ (1-a)*1 := mul_le_mul hbabs hcabs (abs_nonneg _) (by linarith)
    _ = 1-a := mul_one _
  refine ⟨?_,hu⟩
  rcases le_total 0 b with hb0|hb0 <;> rcases le_total 0 c with hc0|hc0
  · linarith [mul_nonneg hb0 hc0]
  · have h := mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith [hb.2]) (neg_nonneg.mpr hc0)
    nlinarith [hc.1]
  · have h := mul_le_mul_of_nonneg_left (show c ≤ 1 by linarith [hc.2]) (neg_nonneg.mpr hb0)
    nlinarith [hb.1]
  · linarith [mul_nonneg_of_nonpos_of_nonpos hb0 hc0]

theorem inverseBase_range (ε : ℝ) (_h0 : 0 ≤ ε) (_h1 : ε ≤ 1) (x y : DNA) :
    -(ε/3) ≤ inverseBase ε x y ∧ inverseBase ε x y ≤ 1-ε/3 := by
  unfold inverseBase
  split <;> constructor <;> linarith

theorem inverseRead_range (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {L : ℕ} (hL : 0 < L) (x y : DNARead L) :
    -(ε/3) ≤ inverseRead ε x y ∧ inverseRead ε x y ≤ 1-ε/3 := by
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [inverseRead,Fin.prod_univ_succ] using inverseBase_range ε h0 h1 (x 0) (y 0)
    | succ k =>
      unfold inverseRead
      rw [Fin.prod_univ_succ]
      exact interval_mul (by linarith : 0 ≤ ε/3) (by linarith)
        (inverseBase_range ε h0 h1 (x 0) (y 0))
        (ih (by omega) (fun i => x i.succ) (fun i => y i.succ))

/-- The inverse coordinate statistic can be centered into [-1/2,1/2].
Cauchy--Schwarz and the Hellinger identity then bound its expectation gap. -/
theorem centered_statistic_bound {W : Type} [Fintype W] (p q f : W → ℝ)
    (hp : IsPmf p) (hq : IsPmf q) (hf : ∀ w, |f w| ≤ 1/2) :
    (∑ w : W, (p w-q w)*f w)^2 ≤ 2*(1-hellinger p q) := by
  let a := fun w : W => Real.sqrt (p w)-Real.sqrt (q w)
  let b := fun w : W => f w*(Real.sqrt (p w)+Real.sqrt (q w))
  have hprod (w : W) : a w*b w = (p w-q w)*f w := by
    dsimp [a,b]
    calc
      _ = ((Real.sqrt (p w))^2-(Real.sqrt (q w))^2)*f w := by ring
      _ = _ := by rw [Real.sq_sqrt (hp.1 w),Real.sq_sqrt (hq.1 w)]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp_rw [hprod] at hc
  have ha : (∑ w : W, a w^2) = 2-2*hellinger p q :=
    hellinger_sq_identity p q hp.1 hq.1 hp.2 hq.2
  have hbpoint (w : W) : b w^2 ≤ (p w+q w)/2 := by
    have hfsq : f w^2 ≤ 1/4 := by
      have h := abs_le.mp (hf w)
      nlinarith [mul_nonneg (show 0 ≤ 1/2-f w by linarith [h.2])
        (show 0 ≤ 1/2+f w by linarith [h.1])]
    have hs : (Real.sqrt (p w)+Real.sqrt (q w))^2 ≤ 2*(p w+q w) := by
      nlinarith [Real.sq_sqrt (hp.1 w),Real.sq_sqrt (hq.1 w),
        sq_nonneg (Real.sqrt (p w)-Real.sqrt (q w))]
    dsimp [b]
    rw [mul_pow]
    calc
      _ ≤ (1/4:ℝ)*(Real.sqrt (p w)+Real.sqrt (q w))^2 :=
        mul_le_mul_of_nonneg_right hfsq (sq_nonneg _)
      _ ≤ (1/4:ℝ)*(2*(p w+q w)) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  have hb : (∑ w : W, b w^2) ≤ 1 := by
    calc
      _ ≤ ∑ w : W, (p w+q w)/2 := Finset.sum_le_sum (fun w _ => hbpoint w)
      _ = 1 := by rw [← Finset.sum_div,Finset.sum_add_distrib,hp.2,hq.2]; norm_num
  have han : 0 ≤ ∑ w : W, a w^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (∑ w : W, a w^2) * ∑ w : W, b w^2 := hc
    _ ≤ (∑ w : W, a w^2) * 1 := mul_le_mul_of_nonneg_left hb han
    _ = _ := by rw [ha]; ring

theorem coordinate_gap_bound (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) {L : ℕ} (hL : 0 < L)
    (p q : DNARead L → ℝ) (hp : IsPmf p) (hq : IsPmf q) (x : DNARead L) :
    (signal ε ^ L*(p x-q x))^2 ≤
      2*(1-hellinger (transform ε p) (transform ε q)) := by
  let P := transform ε p
  let Q := transform ε q
  have hP : IsPmf P := transform_isPmf ε h0 h1 p hp
  have hQ : IsPmf Q := transform_isPmf ε h0 h1 q hq
  let f := fun y : DNARead L => inverseRead ε y x + ε/3 - 1/2
  have hf (y : DNARead L) : |f y| ≤ 1/2 := by
    have h := inverseRead_range ε h0 h1 hL y x
    apply abs_le.mpr
    dsimp [f]
    constructor <;> linarith [h.1,h.2]
  have he : (∑ y : DNARead L, (P y-Q y)*f y) = signal ε ^ L*(p x-q x) := by
    have hp' : (∑ y : DNARead L, P y * inverseRead ε y x) = signal ε ^ L*p x :=
      reconstruct_coordinate ε hne p x
    have hq' : (∑ y : DNARead L, Q y * inverseRead ε y x) = signal ε ^ L*q x :=
      reconstruct_coordinate ε hne q x
    calc
      _ = (∑ y : DNARead L, P y*inverseRead ε y x) -
          (∑ y : DNARead L, Q y*inverseRead ε y x) +
          ((∑ y : DNARead L, P y)-(∑ y : DNARead L, Q y))*(ε/3-1/2) := by
        rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        dsimp [f]
        ring
      _ = _ := by rw [hp',hq',hP.2,hQ.2]; ring
  have h := centered_statistic_bound P Q f hP hQ hf
  rw [he] at h
  exact h

#print axioms coordinate_gap_bound

/-- The explicit guaranteed exponent for an identifiable known-length
truth. The even power makes this nonnegative on both sides of 3/4. -/
noncomputable def noiseExponent (ε : ℝ) (G L : ℕ) : ℝ :=
  signal ε ^ (2*L) / (2*(G:ℝ)^2)

theorem noiseExponent_pos (ε : ℝ) (hne : ε ≠ 3/4) (G L : ℕ) (hG : 0 < G) :
    0 < noiseExponent ε G L := by
  have hd : signal ε ≠ 0 := by unfold signal; intro h; apply hne; linarith
  unfold noiseExponent
  rw [Nat.mul_comm 2 L,pow_mul]
  exact div_pos (sq_pos_of_ne_zero (pow_ne_zero _ hd)) (by positivity)

theorem clean_coordinate_separation (S D : DNAGenome) (L : ℕ)
    (hlen : D.len = S.len) (hne : readLaw S L ≠ readLaw D L) :
    ∃ w : DNARead L, 1/(S.len:ℝ)^2 ≤ (readLaw S L w - readLaw D L w)^2 := by
  have hn : ExactReadLikelihood.readCount S L ≠ ExactReadLikelihood.readCount D L := by
    intro h
    exact hne (((KnownLengthIdentifiability.law_eq_iff_count_eq S D L hlen).mpr h.symm).symm)
  have hw : ∃ w, ExactReadLikelihood.readCount S L w ≠ ExactReadLikelihood.readCount D L w := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨w,hw⟩ := hw
  refine ⟨w,?_⟩
  let a := ExactReadLikelihood.readCount S L w
  let b := ExactReadLikelihood.readCount D L w
  have hsq : (1:ℝ) ≤ ((a:ℝ)-(b:ℝ))^2 := by
    change a ≠ b at hw
    rcases lt_or_gt_of_ne hw with hab|hab
    · have hc : (a:ℝ)+1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hab)
      nlinarith [mul_nonneg (show 0 ≤ (b:ℝ)-a-1 by linarith)
        (show 0 ≤ (b:ℝ)-a+1 by linarith)]
    · have hc : (b:ℝ)+1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt hab)
      nlinarith [mul_nonneg (show 0 ≤ (a:ℝ)-b-1 by linarith)
        (show 0 ≤ (a:ℝ)-b+1 by linarith)]
  unfold readLaw
  rw [circularReadPMF_eq_count,circularReadPMF_eq_count]
  change 1/(S.len:ℝ)^2 ≤ ((a:ℝ)/(S.len:ℝ)-(b:ℝ)/(D.len:ℝ))^2
  rw [hlen,← sub_div,div_pow]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg _)

theorem pairwise_affinity_bound (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (S D : DNAGenome) (L : ℕ) (hL : 0 < L)
    (hlen : D.len = S.len) (hdiff : readLaw S L ≠ readLaw D L) :
    hellinger (noisyLaw ε S L) (noisyLaw ε D L) ≤ 1-noiseExponent ε S.len L := by
  obtain ⟨w,hw⟩ := clean_coordinate_separation S D L hlen hdiff
  have h := coordinate_gap_bound ε h0 h1 hne hL (readLaw S L) (readLaw D L)
    (circularReadPMF_isPmf S L) (circularReadPMF_isPmf D L) w
  rw [mul_pow] at h
  have hmul := mul_le_mul_of_nonneg_left hw (sq_nonneg (signal ε ^ L))
  have hh := hmul.trans h
  unfold noiseExponent
  rw [Nat.mul_comm 2 L,pow_mul]
  change hellinger (transform ε (readLaw S L)) (transform ε (readLaw D L)) ≤ _
  rw [mul_one_div] at hh
  rw [show (signal ε ^ L)^2 / (2 * (S.len:ℝ)^2) =
    (signal ε ^ L)^2 / (S.len:ℝ)^2 / 2 by ring]
  linarith

/-- At most 4^G position-indexed words occur in the competitor family.
Rotations are removed by the filter, so the bound remains conservative. -/
theorem alternatives_card_le (S : DNAGenome) :
    (KnownLengthIdentifiability.alternatives S).card ≤ 4^S.len := by
  classical
  let f : (Fin S.len → DNA) → DNAGenome := fun w => ⟨S.len,S.len_pos,w⟩
  have hsub : KnownLengthIdentifiability.alternatives S ⊆ Finset.univ.image f := by
    intro D hd
    obtain ⟨hlen,_⟩ := (KnownLengthIdentifiability.mem_alternatives S D).mp hd
    obtain ⟨G,hG,w⟩ := D
    change G = S.len at hlen
    subst G
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  calc
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin S.len → DNA)).card := Finset.card_image_le
    _ = _ := by simp [DNA]

noncomputable def alternatives (ε : ℝ) (S : DNAGenome) (L : ℕ) :
    Finset (DNARead L → ℝ) :=
  (KnownLengthIdentifiability.alternatives S).image (fun D => noisyLaw ε D L)

theorem failure_eq (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (n : ℕ) :
    R.failureProbability n =
      eventProb (noisyLaw ε S L) n (wrongEvent (noisyLaw ε S L) (alternatives ε S L) n) := by
  unfold NoisyPopulation.failureProbability NoisyPopulation.probability
  have he : (fun r : Fin n → DNARead L => ∃ D : DNAGenome, D.len = S.len ∧
      ¬ IsRotation D S ∧ noisyMultinomialLikelihood ε S L n r ≤
        noisyMultinomialLikelihood ε D L n r) =
      wrongEvent (noisyLaw ε S L) (alternatives ε S L) n := by
    funext r
    apply propext
    unfold wrongEvent
    constructor
    · rintro ⟨D,hlen,hrot,hscore⟩
      exact ⟨noisyLaw ε D L,Finset.mem_image.mpr
        ⟨D,(KnownLengthIdentifiability.mem_alternatives S D).mpr ⟨hlen,hrot⟩,rfl⟩,
        (noisy_exact_le_iff_tuple_le ε S D L n r).mp hscore⟩
    · rintro ⟨q,hq,hscore⟩
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hlen,hrot⟩ := (KnownLengthIdentifiability.mem_alternatives S D).mp hD
      exact ⟨D,hlen,hrot,(noisy_exact_le_iff_tuple_le ε S D L n r).mpr hscore⟩
  rw [he]

/-- The explicit exponential bound is simultaneous, not just pairwise. -/
theorem failure_le (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (S : DNAGenome) (L : ℕ) (hL : 0 < L)
    (R : NoisyPopulation ε S L) (hi : spectrumFibreCard S L = 1) (n : ℕ) :
    R.failureProbability n ≤ (4:ℝ)^S.len * Real.exp (-(n:ℝ)*noiseExponent ε S.len L) := by
  let Θ := alternatives ε S L
  let p := noisyLaw ε S L
  let c := noiseExponent ε S.len L
  have hp := noisyLaw_isPmf ε h0 h1 S L
  have hq : ∀ q ∈ Θ, IsPmf q := by
    intro q hq
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hq
    exact noisyLaw_isPmf ε h0 h1 D L
  have hρ : ∀ q ∈ Θ, hellinger p q ≤ 1-c := by
    intro q hq
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hlen,hrot⟩ := (KnownLengthIdentifiability.mem_alternatives S D).mp hD
    apply pairwise_affinity_bound ε h0 h1 hne S D L hL hlen
    intro he
    exact hrot ((KnownLengthIdentifiability.fibre_one_iff_law S L).mp hi D hlen he.symm)
  have hc0 : 0 < c := noiseExponent_pos ε hne S.len L S.len_pos
  have hc1 : c ≤ 1 := by
    obtain ⟨D,hlen,hrot⟩ := exists_nonrotation S
    have hm : noisyLaw ε D L ∈ Θ := Finset.mem_image.mpr
      ⟨D,(KnownLengthIdentifiability.mem_alternatives S D).mpr ⟨hlen,hrot⟩,rfl⟩
    linarith [hρ _ hm,hellinger_nonneg p (noisyLaw ε D L)]
  rw [failure_eq]
  have h := eventProb_wrong_le_card p Θ n (1-c) hp hq hρ
  have hpow : (1-c)^n ≤ Real.exp (-(n:ℝ)*c) := by
    have he : 1-c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
    calc
      _ ≤ (Real.exp (-c))^n := pow_le_pow_left₀ (by linarith) he _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hcard : (Θ.card:ℝ) ≤ (4:ℝ)^S.len := by
    exact_mod_cast (Finset.card_image_le.trans (alternatives_card_le S))
  exact h.trans ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)))

theorem failure_eq_one_of_twin (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (S D : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L)
    (hlen : D.len = S.len) (hrot : ¬ IsRotation D S)
    (hlaw : noisyLaw ε D L = noisyLaw ε S L) (n : ℕ) :
    R.failureProbability n = 1 := by
  rw [failure_eq]
  have hm : noisyLaw ε D L ∈ alternatives ε S L := Finset.mem_image.mpr
    ⟨D,(KnownLengthIdentifiability.mem_alternatives S D).mpr ⟨hlen,hrot⟩,rfl⟩
  have he : wrongEvent (noisyLaw ε S L) (alternatives ε S L) n = fun _ => True := by
    funext t
    apply propext
    constructor
    · intro _; trivial
    · intro _
      exact ⟨noisyLaw ε D L,hm,by rw [hlaw]⟩
  rw [he]
  unfold eventProb
  simp only [ite_true]
  rw [sum_tupleLikelihood,(noisyLaw_isPmf ε h0 h1 S L).2,one_pow]

theorem failure_eq_one (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L)
    (h : ¬ (ε ≠ 3/4 ∧ spectrumFibreCard S L = 1)) (n : ℕ) :
    R.failureProbability n = 1 := by
  by_cases he : ε = 3/4
  · subst ε
    obtain ⟨D,hlen,hrot⟩ := exists_nonrotation S
    apply failure_eq_one_of_twin _ h0 h1 S D L R hlen hrot _ n
    unfold noisyLaw
    rw [transform_singular (readLaw D L) (circularReadPMF_isPmf D L),
      transform_singular (readLaw S L) (circularReadPMF_isPmf S L)]
  · have hn : ¬ (∀ D : DNAGenome, D.len = S.len → readLaw D L = readLaw S L → IsRotation D S) := by
      intro H
      exact h ⟨he,(KnownLengthIdentifiability.fibre_one_iff_law S L).mpr H⟩
    push Not at hn
    obtain ⟨D,hlen,hlaw,hrot⟩ := hn
    exact failure_eq_one_of_twin ε h0 h1 S D L R hlen hrot
      ((noisyLaw_eq_iff ε he S D L).mpr hlaw) n

/-- The exact exponential base of the full same-length ML failure event.
The generic one-sided rate theorem also handles zero masses at the endpoints. -/
theorem exact_failure_base (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L) :
    ∃ q₀ ∈ alternatives ε S L,
      (∀ q ∈ alternatives ε S L,
        OneSidedMomentBound.optimalMoment (noisyLaw ε S L) q ≤
          OneSidedMomentBound.optimalMoment (noisyLaw ε S L) q₀) ∧
      Filter.Tendsto (fun n : ℕ => (R.failureProbability n)^(1/(n:ℝ)))
        Filter.atTop (nhds (OneSidedMomentBound.optimalMoment (noisyLaw ε S L) q₀)) := by
  let C := alternatives ε S L
  let p := noisyLaw ε S L
  let f := fun q => OneSidedMomentBound.optimalMoment p q
  have hp := noisyLaw_isPmf ε h0 h1 S L
  have hC : ∀ q ∈ C, IsPmf q := by
    intro q hq
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hq
    exact noisyLaw_isPmf ε h0 h1 D L
  have hn : C.Nonempty := by
    obtain ⟨D,hlen,hrot⟩ := exists_nonrotation S
    exact ⟨noisyLaw ε D L,Finset.mem_image.mpr
      ⟨D,(KnownLengthIdentifiability.mem_alternatives S D).mpr ⟨hlen,hrot⟩,rfl⟩⟩
  obtain ⟨q₀,hq₀,he⟩ := Finset.exists_mem_eq_sup' hn f
  have hm : ∀ q ∈ C, f q ≤ f q₀ := by
    intro q hq
    rw [← he]
    exact Finset.le_sup' f hq
  refine ⟨q₀,hq₀,hm,?_⟩
  simp_rw [failure_eq]
  exact OneSidedRateLimit.family_base_limit p hp C hC q₀ hq₀ hm

#print axioms exact_failure_base
#print axioms failure_le
#print axioms failure_eq_one

end AssemblyP1.NoisyRecovery

