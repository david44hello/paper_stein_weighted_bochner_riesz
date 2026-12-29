-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
public import Stein.Spacing
public import Stein.Packet
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform ComplexConjugate
namespace Stein

/-! ### One-dimensional spacing for exponential sums -/

/-- Quadratic decay of the Fourier transform in the norm on ℂ. -/
def FourierDecay (χ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ ξ : ℝ, ‖𝓕 (fun t : ℝ => (χ t : ℂ)) ξ‖ ≤ C * (1 + |ξ|)⁻¹ ^ 2

variable {ι : Type*}

def expSum (S : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, c i * (Real.fourierChar (t * ν i) : ℂ)

theorem continuous_expSum (S : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) :
    Continuous (expSum S c ν) := by
  unfold expSum
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
    (continuous_id.mul continuous_const))

private theorem compact_dilated_bump {χ : ℝ → ℝ} (hc : HasCompactSupport χ)
    {Z : ℝ} (hZ : 0 < Z) : HasCompactSupport (fun t => χ (t / Z)) := by
  simp only [div_eq_mul_inv]
  exact hc.comp_homeomorph (Homeomorph.mulRight₀ Z⁻¹ (inv_ne_zero hZ.ne'))

theorem integrable_expSum_sq {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {Z : ℝ} (hZ : 0 < Z) (S : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) :
    Integrable (fun t : ℝ => χ (t / Z) * ‖expSum S c ν t‖ ^ 2) :=
  ((hχ.comp (continuous_id.div_const Z)).mul
    ((continuous_expSum S c ν).norm.pow 2)).integrable_of_hasCompactSupport
      (compact_dilated_bump hc hZ).mul_right

private theorem expSum_sq (S : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) (t b : ℝ) :
    ((b * ‖expSum S c ν t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, c i * conj (c j) *
        ((Real.fourierChar (-(t * (ν j - ν i))) : ℂ) * (b : ℂ)) := by
  rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
  rw [expSum, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show -(t * (ν j - ν i)) = t * ν i + -(t * ν j) by ring,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
    map_mul (starRingEnd ℂ)]
  ring

/-- The finite Fourier expansion. The sign here uses Mathlib's forward transform. -/
theorem expSum_integral_eq {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (S : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) :
    ((∫ t : ℝ, χ t * ‖expSum S c ν t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, c i * conj (c j) *
        𝓕 (fun t : ℝ => (χ t : ℂ)) (ν j - ν i) := by
  let f (i j : ι) (t : ℝ) := c i * conj (c j) *
    ((Real.fourierChar (-(t * (ν j - ν i))) : ℂ) * (χ t : ℂ))
  have hi (i j : ι) : Integrable (f i j) := by
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine Continuous.mul ?_ (Complex.continuous_ofReal.comp hχ)
      exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_id.mul continuous_const).neg)
    · exact (hc.comp_left Complex.ofReal_zero).mul_left
  rw [← integral_complex_ofReal]
  simp_rw [expSum_sq]
  rw [integral_finsetSum S (f := fun i t => ∑ j ∈ S, f i j t)
    (fun i _ => integrable_finsetSum S (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum S (f := f i) (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f, integral_const_mul, Real.fourier_real_eq, Circle.smul_def, smul_eq_mul]

theorem expSum_integral_scale (χ : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (S : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) :
    (∫ t : ℝ, χ (t / Z) * ‖expSum S c ν t‖ ^ 2) =
      Z * ∫ t : ℝ, χ t * ‖expSum S c (fun i => Z * ν i) t‖ ^ 2 := by
  have h := Measure.integral_comp_div
    (fun t => χ t * ‖expSum S c (fun i => Z * ν i) t‖ ^ 2) Z
  simpa only [abs_of_pos hZ, smul_eq_mul, expSum, ← mul_assoc, div_mul_cancel₀ _ hZ.ne']
    using h

/-- Spacing in the coordinates in which the test function is unscaled. -/
theorem spacing_integral_unit
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) (hn : ∀ t, 0 ≤ χ t)
    {C Q : ℝ} (hC : 0 ≤ C) (hf : FourierDecay χ C) (hQ : 0 ≤ Q)
    (S : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) (hu : ∀ i ∈ S, ‖c i‖ = 1)
    (hs : ∀ v : ℝ, ((S.filter fun i => ν i ∈ Icc v (v + 1)).card : ℝ) ≤ Q) :
    (∫ t : ℝ, χ t * ‖expSum S c ν t‖ ^ 2) ≤ 4 * C * Q * S.card := by
  have hp : 0 ≤ ∫ t : ℝ, χ t * ‖expSum S c ν t‖ ^ 2 :=
    integral_nonneg fun t => mul_nonneg (hn t) (sq_nonneg _)
  let η := 𝓕 (fun t : ℝ => (χ t : ℂ))
  have hrow (i : ι) (hi : i ∈ S) :
      ‖∑ j ∈ S, c i * conj (c j) * η (ν j - ν i)‖ ≤ C * (4 * Q) := by
    calc
      _ ≤ ∑ j ∈ S, ‖c i * conj (c j) * η (ν j - ν i)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ S, C * (1 + |ν j - ν i|)⁻¹ ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_mul, RCLike.norm_conj, hu i hi, hu j hj, one_mul, one_mul]
        exact hf _
      _ ≤ C * (4 * Q) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (strip_decay S ν hQ hs (ν i)) hC
  calc
    _ = ‖((∫ t : ℝ, χ t * ‖expSum S c ν t‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    _ ≤ ∑ _i ∈ S, C * (4 * Q) := by
      rw [expSum_integral_eq hχ hc]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum hrow)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The one-dimensional spacing estimate for the actual dilated integral. -/
theorem spacing_integral
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) (hn : ∀ t, 0 ≤ χ t)
    {C Z Q : ℝ} (hC : 0 ≤ C) (hf : FourierDecay χ C) (hZ : 0 < Z) (hQ : 0 ≤ Q)
    (S : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) (hu : ∀ i ∈ S, ‖c i‖ = 1)
    (hs : ∀ v : ℝ, ((S.filter fun i => ν i ∈ Icc v (v + Z⁻¹)).card : ℝ) ≤ Q) :
    (∫ t : ℝ, χ (t / Z) * ‖expSum S c ν t‖ ^ 2) ≤ 4 * C * Z * Q * S.card := by
  have hs' (v : ℝ) : ((S.filter fun i => Z * ν i ∈ Icc v (v + 1)).card : ℝ) ≤ Q := by
    refine le_trans ?_ (hs (v / Z))
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hi, hlo, hhi⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi, (div_le_iff₀ hZ).mpr ?_, ?_⟩
    · rwa [mul_comm]
    · rw [← one_div, ← add_div, le_div_iff₀ hZ, mul_comm]
      exact hhi
  rw [expSum_integral_scale χ hZ]
  refine (mul_le_mul_of_nonneg_left (spacing_integral_unit hχ hc hn hC hf hQ S c
    (fun i => Z * ν i) hu hs') hZ.le).trans_eq ?_
  ring

/-! ### Covering longer strips -/

/-- Cover a closed interval of relative length d by at most d + 1 unit strips. -/
private theorem card_strip_cover (S : Finset ι) (f : ι → ℝ) {δ L : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L)
    (hs : ∀ v : ℝ, ((S.filter fun i => f i ∈ Icc v (v + δ)).card : ℝ) ≤ L)
    (v : ℝ) {d : ℝ} (hd : 0 < d) :
    ((S.filter fun i => f i ∈ Icc v (v + d * δ)).card : ℝ) ≤ (d + 1) * L := by
  classical
  let seg (a b : ℝ) := S.filter fun i => f i ∈ Icc a b
  have haux (k : ℕ) (hk : 0 < k) : ((seg v (v + k * δ)).card : ℝ) ≤ k * L := by
    induction k, hk using Nat.le_induction with
    | base => simpa [seg] using hs v
    | succ k _ ih =>
      let w := v + k * δ
      have hsub : seg v (v + (↑(k+1 : ℕ) : ℝ) * δ) ⊆ seg v w ∪ seg w (w + δ) := by
        intro i hi
        obtain ⟨hi, ha, hb⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_union.mpr ?_
        rcases le_total (f i) w with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨hi, ha, h⟩)
        · refine Or.inr (Finset.mem_filter.mpr ⟨hi, h, ?_⟩)
          dsimp [w]
          push_cast at hb
          linarith
      have hun := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      refine (Nat.cast_le (α := ℝ) |>.mpr hun).trans ?_
      rw [Nat.cast_add, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hs w)
  have hsub : seg v (v + d * δ) ⊆ seg v (v + ⌈d⌉₊ * δ) := by
    intro i hi
    obtain ⟨hi, ha, hb⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, ha, hb.trans (by gcongr; exact Nat.le_ceil d)⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    ((haux _ (Nat.ceil_pos.mpr hd)).trans
      (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hd.le).le hL))

variable {B : Finset (ℝ × ℝ)} {H L : ℝ}

/-- Counting with the horizontal strip direction alone. -/
theorem xray_card_le (hH : 1 ≤ H) (hL : 0 ≤ L) (hB : ∀ p ∈ B, |p.2| ≤ 1)
    (hs : StripBound B H L) : (B.card : ℝ) ≤ 3 * H * L := by
  have hH' : 0 < H := by linarith
  have ha := card_strip_cover B (fun p => p.2 - 2 * 0 * p.1) (inv_pos.mpr hH') hL
    (hs 0) (-1) (d := 2 * H) (by positivity)
  rw [mul_assoc, mul_inv_cancel₀ hH'.ne', mul_one, show (-1 + 2 : ℝ) = 1 by norm_num] at ha
  refine le_trans ?_ (ha.trans (mul_le_mul_of_nonneg_right (by linarith) hL))
  refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => Finset.mem_filter.mpr ⟨hp, ?_⟩)
  simpa using abs_le.mp (hB p hp)

private theorem scaled_interval {a : ℝ} (ha : a ≠ 0) (v w : ℝ) :
    ∃ b : ℝ, ∀ y : ℝ, a * y ∈ Icc v (v + w) → y ∈ Icc b (b + w / |a|) := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · refine ⟨(v + w) / a, fun y hy => ⟨(div_le_iff_of_neg' hn).mpr hy.2, ?_⟩⟩
    rw [abs_of_neg hn, div_neg, ← sub_eq_add_neg, ← sub_div, add_sub_cancel_right]
    exact (le_div_iff_of_neg' hn).mpr hy.1
  · refine ⟨v / a, fun y hy => ⟨(div_le_iff₀' hp).mpr hy.1, ?_⟩⟩
    rw [abs_of_pos hp, ← add_div]
    exact (le_div_iff₀' hp).mpr hy.2

/-- The frequency interval count after projecting and dilating the strip direction. -/
theorem xray_frequency_count (hH : 0 < H) (hL : 0 ≤ L) (hs : StripBound B H L)
    {μ h T cT : ℝ} (hμ : μ ≠ 0) (hh : 0 < h) (hT : 0 < T) (hct : 0 < cT)
    (hscale : h ^ 2 * T = cT * H) (s v : ℝ) :
    ((B.filter fun p => μ / 2 * h ^ 2 * (p.2 - 2 * s * p.1) ∈
      Icc v (v + T⁻¹)).card : ℝ) ≤ (2 / (|μ| * cT) + 1) * L := by
  have hm := abs_pos.mpr hμ
  have he : T⁻¹ / |μ / 2 * h ^ 2| = 2 / (|μ| * cT) * H⁻¹ := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (pow_pos hh _)]
    field_simp
    linarith
  obtain ⟨b, hb⟩ := scaled_interval (a := μ / 2 * h ^ 2) (by positivity) v T⁻¹
  rw [he] at hb
  refine le_trans ?_ (card_strip_cover B (fun p => p.2 - 2 * s * p.1)
    (inv_pos.mpr hH) hL (hs s) b (d := 2 / (|μ| * cT)) (by positivity))
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hp, hmem⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp, hb _ hmem⟩

/-! ### The weight and its pointwise majorants -/

def xrayWave (B : Finset (ℝ × ℝ)) (μ h a t : ℝ) : ℂ :=
  ∑ p ∈ B, (Real.fourierChar (h * p.1 * a + μ / 2 * h ^ 2 * p.2 * t) : ℂ)

variable {n : ℕ} {χ : ℝ → ℝ} {C μ h Y T cT : ℝ}

/-- The weight in dimension n + 1, with time last. It is smooth when χ is smooth. -/
def xrayWeight (χ : ℝ → ℝ) (B : Finset (ℝ × ℝ)) (μ h Y T t₀ : ℝ)
    (x : Space (n + 1)) : ℝ :=
  χ ((x (Fin.last n) - t₀) / T) * (∏ j : Fin n, χ (x j.castSucc / Y)) *
    ‖xrayWave B μ h (x 0) (x (Fin.last n) - t₀)‖ ^ 2

theorem xrayWave_norm_le (B : Finset (ℝ × ℝ)) (μ h a t : ℝ) :
    ‖xrayWave B μ h a t‖ ≤ B.card := by
  unfold xrayWave
  refine (norm_sum_le _ _).trans ?_
  simp

theorem xrayWeight_nonneg (hn : ∀ t, 0 ≤ χ t)
    (B : Finset (ℝ × ℝ)) (μ h Y T t₀ : ℝ) (x : Space (n + 1)) :
    0 ≤ xrayWeight χ B μ h Y T t₀ x :=
  mul_nonneg (mul_nonneg (hn _) (Finset.prod_nonneg fun _ _ => hn _)) (sq_nonneg _)

private theorem prod_bump_le_one (hn : ∀ t, 0 ≤ χ t) (hu : ∀ t, χ t ≤ 1)
    (s : Finset ι) (f : ι → ℝ) : (∏ i ∈ s, χ (f i)) ≤ 1 := by
  exact Finset.prod_le_one₀ (fun i _ => hn (f i)) (fun i _ => hu (f i))

theorem xrayWeight_le_time (hn : ∀ t, 0 ≤ χ t) (hu : ∀ t, χ t ≤ 1)
    (B : Finset (ℝ × ℝ)) (μ h Y T t₀ : ℝ) (x : Space (n + 1)) :
    xrayWeight χ B μ h Y T t₀ x ≤ χ ((x (Fin.last n) - t₀) / T) *
      ‖xrayWave B μ h (x 0) (x (Fin.last n) - t₀)‖ ^ 2 :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hn _)
    (prod_bump_le_one hn hu _ (fun j : Fin n => x j.castSucc / Y))) (sq_nonneg _)

theorem xrayWeight_le_space (hn : ∀ t, 0 ≤ χ t) (hu : ∀ t, χ t ≤ 1)
    (B : Finset (ℝ × ℝ)) (μ h Y T t₀ : ℝ) (x : Space (n + 1)) (j : Fin n) :
    xrayWeight χ B μ h Y T t₀ x ≤ χ (x j.castSucc / Y) * (B.card : ℝ) ^ 2 := by
  unfold xrayWeight
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (xrayWave_norm_le ..) 2)
    (sq_nonneg _) (hn _)
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => hn _) (hu _)).trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact mul_le_of_le_one_right (hn _)
    (prod_bump_le_one hn hu _ (fun i : Fin n => x i.castSucc / Y))

theorem xrayWeight_le_card_sq (hn : ∀ t, 0 ≤ χ t) (hu : ∀ t, χ t ≤ 1)
    (B : Finset (ℝ × ℝ)) (μ h Y T t₀ : ℝ) (x : Space (n + 1)) :
    xrayWeight χ B μ h Y T t₀ x ≤ (B.card : ℝ) ^ 2 :=
  (xrayWeight_le_time hn hu B μ h Y T t₀ x).trans
    ((mul_le_of_le_one_left (sq_nonneg _) (hu _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (xrayWave_norm_le ..) 2))

/-- The mass needed for the transverse estimate is controlled at frequency zero. -/
theorem FourierDecay.integral_le (hf : FourierDecay χ C) : (∫ t : ℝ, χ t) ≤ C := by
  refine (le_abs_self _).trans ?_
  simpa [Real.fourier_real_eq, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
    using hf 0

private theorem integral_bump_bound (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {Z : ℝ} (hZ : 0 < Z) (F : ℝ → ℝ) (hF : Continuous F)
    {f : ℝ → ℝ} (hn : ∀ t, 0 ≤ f t) {a b D M : ℝ} (hb : b ≠ 0) (hD : |b|⁻¹ ≤ D)
    (hM : 0 ≤ M) (hcomp : ∀ r, f r ≤ χ ((a + r * b) / Z) * F (a + r * b))
    (hint : (∫ t : ℝ, χ (t / Z) * F t) ≤ M) : (∫ r : ℝ, f r) ≤ D * M := by
  let g (t : ℝ) := χ (t / Z) * F t
  let φ := (Homeomorph.mulRight₀ b hb).trans (Homeomorph.addLeft a)
  have hg : Continuous g := (hχ.comp (continuous_id.div_const Z)).mul hF
  have hcg : HasCompactSupport g := (compact_dilated_bump hc hZ).mul_right
  have hi : Integrable (fun r => g (a + r * b)) :=
    (hg.comp φ.continuous).integrable_of_hasCompactSupport (hcg.comp_homeomorph φ)
  calc
    _ ≤ ∫ r : ℝ, g (a + r * b) := integral_mono_of_nonneg
      (Eventually.of_forall hn) hi (Eventually.of_forall hcomp)
    _ = |b|⁻¹ * ∫ t : ℝ, g t := by
      rw [Measure.integral_comp_mul_right (fun t => g (a + t)) b, integral_add_left_eq_self,
        smul_eq_mul, abs_inv]
    _ ≤ |b|⁻¹ * M := mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hD hM

/-! ### Integrating along a line -/

/-- The time parametrization has affine first coordinate with intercept a and slope m. -/
theorem xrayWave_affine (B : Finset (ℝ × ℝ)) (hμ : μ ≠ 0) (hh : 0 < h)
    (a m t : ℝ) :
    xrayWave B μ h (a + m * t) t =
      expSum B (fun p => (Real.fourierChar (h * p.1 * a) : ℂ))
        (fun p => μ / 2 * h ^ 2 * (p.2 - 2 * (-m / (μ * h)) * p.1)) t := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have he : h * p.1 * (a + m * t) + μ / 2 * h ^ 2 * p.2 * t =
      h * p.1 * a + t * (μ / 2 * h ^ 2 * (p.2 - 2 * (-m / (μ * h)) * p.1)) := by
    field_simp
    ring
  rw [he, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- A line written as a graph over the last coordinate. -/
theorem xrayWave_integral
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hn : ∀ t, 0 ≤ χ t)
    (hC : 0 ≤ C) (hf : FourierDecay χ C)
    (hH : 0 < H) (hL : 0 ≤ L) (hs : StripBound B H L)
    (hμ : μ ≠ 0) (hh : 0 < h) (hT : 0 < T) (hct : 0 < cT)
    (hscale : h ^ 2 * T = cT * H) (a m : ℝ) :
    (∫ t : ℝ, χ (t / T) * ‖xrayWave B μ h (a + m * t) t‖ ^ 2) ≤
      4 * C * (2 / (|μ| * cT) + 1) * T * L * B.card := by
  simp_rw [xrayWave_affine B hμ hh]
  refine (spacing_integral hχ hc hn hC hf hT (Q := (2 / (|μ| * cT) + 1) * L)
    (by positivity) B _ _ (fun p _ => Circle.norm_coe _)
    (xray_frequency_count hH hL hs hμ hh hT hct hscale _)).trans_eq ?_
  ring

private theorem xray_time_line
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hn : ∀ t, 0 ≤ χ t) (hu : ∀ t, χ t ≤ 1)
    (hC : 0 ≤ C) (hf : FourierDecay χ C)
    (hH : 0 < H) (hL : 0 ≤ L) (hs : StripBound B H L)
    (hμ : μ ≠ 0) (hh : 0 < h) (hT : 0 < T) (hct : 0 < cT)
    (hscale : h ^ 2 * T = cT * H) (Y t₀ : ℝ) (x u : Space (n + 1))
    (hb : u (Fin.last n) ≠ 0) {D : ℝ} (hD : |u (Fin.last n)|⁻¹ ≤ D) :
    (∫ r : ℝ, xrayWeight χ B μ h Y T t₀ (x + r • u)) ≤
      D * (4 * C * (2 / (|μ| * cT) + 1) * T * L * B.card) := by
  let a := x (Fin.last n) - t₀
  let m := u 0 / u (Fin.last n)
  let b := x 0 - m * a
  let F (t : ℝ) := ‖xrayWave B μ h (b + m * t) t‖ ^ 2
  have hF : Continuous F := by
    dsimp [F]
    simp_rw [xrayWave_affine B hμ hh]
    exact (continuous_expSum _ _ _).norm.pow 2
  refine integral_bump_bound hχ hc hT F hF
    (fun r => xrayWeight_nonneg hn B μ h Y T t₀ (x + r • u)) (a := a) hb hD
    (by positivity) ?_ (xrayWave_integral hχ hc hn hC hf hH hL hs hμ hh hT hct hscale b m)
  intro r
  refine (xrayWeight_le_time hn hu B μ h Y T t₀ (x + r • u)).trans_eq ?_
  have htime : (x + r • u) (Fin.last n) - t₀ = a + r * u (Fin.last n) := by
    simp only [a, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hspace : (x + r • u) 0 = b + m * (a + r * u (Fin.last n)) := by
    simp only [b, m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [htime, hspace]

private theorem xray_space_line (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hn : ∀ t, 0 ≤ χ t) (hu : ∀ t, χ t ≤ 1) (hC : 0 ≤ C) (hf : FourierDecay χ C)
    (hY : 0 < Y) (B : Finset (ℝ × ℝ)) (μ h T t₀ : ℝ) (x u : Space (n + 1))
    (j : Fin n) (hb : u j.castSucc ≠ 0) {D : ℝ} (hD : |u j.castSucc|⁻¹ ≤ D) :
    (∫ r : ℝ, xrayWeight χ B μ h Y T t₀ (x + r • u)) ≤ D * (Y * C * (B.card : ℝ) ^ 2) := by
  refine integral_bump_bound hχ hc hY (fun _ => (B.card : ℝ) ^ 2) continuous_const
    (fun r => xrayWeight_nonneg hn B μ h Y T t₀ (x + r • u)) (a := x j.castSucc) hb hD
    (by positivity) ?_ ?_
  · intro r
    exact xrayWeight_le_space hn hu B μ h Y T t₀ (x + r • u) j
  · rw [integral_mul_const, Measure.integral_comp_div χ, abs_of_pos hY, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.integral_le hY.le) (sq_nonneg _)

private theorem large_coordinate (u : Space (n + 1)) (hunit : ‖u‖ = 1) :
    ∃ i : Fin (n + 1), u i ≠ 0 ∧ |u i|⁻¹ ≤ Real.sqrt (n + 1 : ℝ) := by
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖u j‖ ^ 2)
    Finset.univ_nonempty
  have hsq := Finset.sum_le_card_nsmul Finset.univ (fun j => ‖u j‖ ^ 2) (‖u i‖ ^ 2) hmax
  rw [← EuclideanSpace.norm_sq_eq, hunit, one_pow, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hsq
  have hm := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
    Real.norm_eq_abs] at hm
  have hne : u i ≠ 0 := by
    intro hi
    norm_num [hi] at hm
  exact ⟨i, hne, (inv_le_iff_one_le_mul₀ (abs_pos.mpr hne)).mpr hm⟩

private theorem xray_space_cost (hC : 0 ≤ C) (hH : 2 ≤ H) (hL : 0 ≤ L)
    (hB : ∀ p ∈ B, |p.2| ≤ 1) (hs : StripBound B H L) (hY : 0 < Y)
    (μ : ℝ) (hct : 0 < cT) (hYT : Y * H ≤ T) :
    Y * C * (B.card : ℝ) ^ 2 ≤ 4 * C * (2 / (|μ| * cT) + 1) * T * L * B.card := by
  have hq : 3 ≤ 4 * (2 / (|μ| * cT) + 1) := by
    have : 0 ≤ 2 / (|μ| * cT) := by positivity
    linarith
  calc
    _ = Y * C * B.card * B.card := by ring
    _ ≤ Y * C * (3 * H * L) * B.card := by
      gcongr
      exact xray_card_le (by linarith) hL hB hs
    _ = 3 * C * (Y * H) * L * B.card := by ring
    _ ≤ (4 * (2 / (|μ| * cT) + 1)) * C * T * L * B.card := by gcongr
    _ = _ := by ring

/-- The X-ray bound for the paper's weight. We use a largest coordinate of the
unit direction, so the Jacobian for either parametrization costs at most √(n + 1). -/
theorem xrayWeight_XBound
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hn : ∀ t, 0 ≤ χ t) (hu : ∀ t, χ t ≤ 1)
    (hC : 0 ≤ C) (hf : FourierDecay χ C)
    (hH : 2 ≤ H) (hL : 0 ≤ L) (hB : ∀ p ∈ B, |p.2| ≤ 1) (hs : StripBound B H L)
    (hμ : μ ≠ 0) (hh : 0 < h) (hY : 0 < Y) (hT : 0 < T)
    (hct : 0 < cT) (hYT : Y * H ≤ T) (hscale : h ^ 2 * T = cT * H) (t₀ : ℝ) :
    XBound (xrayWeight (n := n) χ B μ h Y T t₀)
      (4 * C * (2 / (|μ| * cT) + 1) * Real.sqrt (n + 1 : ℝ) * T * L * B.card) := by
  intro x u hunit
  obtain ⟨i, hi, hD⟩ := large_coordinate u hunit
  suffices (∫ r : ℝ, xrayWeight χ B μ h Y T t₀ (x + r • u)) ≤
      Real.sqrt (n + 1 : ℝ) * (4 * C * (2 / (|μ| * cT) + 1) * T * L * B.card) by
    exact this.trans_eq (by ring)
  cases i using Fin.lastCases with
  | last =>
    exact xray_time_line hχ hc hn hu hC hf (by linarith) hL hs hμ hh hT hct hscale
      Y t₀ x u hi hD
  | cast j =>
    exact (xray_space_line hχ hc hn hu hC hf hY B μ h T t₀ x u j hi hD).trans
      (mul_le_mul_of_nonneg_left (xray_space_cost hC hH hL hB hs hY μ hct hYT)
        (Real.sqrt_nonneg _))

/-! ### Support and integration in the last coordinate -/

/-- The spatial and temporal support bounds for the normalized bump. -/
theorem xrayWeight_support (hχ : Function.support χ ⊆ Icc (-1) 1)
    (hY : 0 < Y) (hT : 0 < T) (B : Finset (ℝ × ℝ)) (μ h t₀ : ℝ) :
    Function.support (xrayWeight (n := n) χ B μ h Y T t₀) ⊆
      {x | |x (Fin.last n) - t₀| ≤ T ∧ ∀ j : Fin n, |x j.castSucc| ≤ Y} := by
  have hbound (v Z : ℝ) (hZ : 0 < Z) (hne : χ (v / Z) ≠ 0) : |v| ≤ Z := by
    have hv := abs_le.mpr (hχ (show v / Z ∈ Function.support χ from hne))
    rwa [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, one_mul] at hv
  intro x hx
  rw [Function.mem_support, xrayWeight, mul_ne_zero_iff, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hx
  exact ⟨hbound _ _ hT hx.1.1, fun j => hbound _ _ hY (hx.1.2 j (Finset.mem_univ j))⟩

theorem xrayWeight_hasCompactSupport (hχ : Function.support χ ⊆ Icc (-1) 1)
    (hY : 0 < Y) (hT : 0 < T) (B : Finset (ℝ × ℝ)) (μ h t₀ : ℝ) :
    HasCompactSupport (xrayWeight (n := n) χ B μ h Y T t₀) := by
  let M := T + |t₀| + Y
  let K := Icc (fun _ : Fin (n + 1) => -M) (fun _ => M)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm
  refine HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact K from isCompact_Icc).image e.continuous) ?_
  intro x hx
  obtain ⟨ht, hy⟩ := xrayWeight_support hχ hY hT B μ h t₀ hx
  have hall (i : Fin (n + 1)) : |x i| ≤ M := by
    dsimp [M]
    cases i using Fin.lastCases with
    | last =>
      have hv := abs_add_le (x (Fin.last n) - t₀) t₀
      rw [sub_add_cancel] at hv
      linarith
    | cast j => linarith [hy j, abs_nonneg t₀]
  exact ⟨x.ofLp, ⟨fun i => (abs_le.mp (hall i)).1, fun i => (abs_le.mp (hall i)).2⟩, rfl⟩

open scoped ContDiff

/-- Smoothness of the finite oscillatory weight, including at the zeros of its sum. -/
theorem contDiff_xrayWeight {k : ℕ∞ω} (hχ : ContDiff ℝ k χ)
    (B : Finset (ℝ × ℝ)) (μ h Y T t₀ : ℝ) :
    ContDiff ℝ k (xrayWeight (n := n) χ B μ h Y T t₀) := by
  have hv (i : Fin (n + 1)) : ContDiff ℝ k (fun x : Space (n + 1) => x i) :=
    (EuclideanSpace.proj i : Space (n + 1) →L[ℝ] ℝ).contDiff
  have htime := (hv (Fin.last n)).sub (contDiff_const (c := t₀))
  unfold xrayWeight xrayWave
  refine ContDiff.mul (ContDiff.mul (hχ.comp (htime.div_const T))
    (contDiff_prod fun i _ => hχ.comp ((hv i.castSucc).div_const Y))) ?_
  refine ContDiff.norm_sq ℝ (ContDiff.sum fun p _ => ?_)
  simp only [Real.fourierChar_apply]
  have hp := ((contDiff_const (c := h * p.1)).mul (hv 0)).add
    ((contDiff_const (c := μ / 2 * h ^ 2 * p.2)).mul htime)
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := 2 * π)).mul hp)).mul
      (contDiff_const (c := Complex.I)))

theorem continuous_xrayWeight (hχ : Continuous χ)
    (B : Finset (ℝ × ℝ)) (μ h Y T t₀ : ℝ) :
    Continuous (xrayWeight (n := n) χ B μ h Y T t₀) :=
  (contDiff_xrayWeight (contDiff_zero.mpr hχ) B μ h Y T t₀).continuous

theorem xrayWeight_vert (hχ : tsupport χ ⊆ Icc (-1) 1)
    (hY : 0 < Y) (hT : 0 < T) {B : Finset (ℝ × ℝ)} {μ h t₀ : ℝ}
    {x : Space (n + 1)} (hx : xrayWeight χ B μ h Y T t₀ x ≠ 0) :
    |vert x - t₀| ≤ T :=
  (xrayWeight_support (n := n) (subset_closure.trans hχ) hY hT B μ h t₀ hx).1

/-- For a pulse centered at ten times the time scale, the closed support lies
strictly inside the ambient test ball. -/
theorem xrayWeight_inside (hχ : tsupport χ ⊆ Icc (-1) 1)
    (hY : 0 < Y) (hT : 0 < T) (hsize : (n : ℝ) * Y ^ 2 ≤ T ^ 2)
    (B : Finset (ℝ × ℝ)) (μ h : ℝ) :
    tsupport (xrayWeight (n := n) χ B μ h Y T (10 * T)) ⊆ Metric.ball 0 (21 * T) := by
  have hclosed : IsClosed (Metric.closedBall (0 : Space (n + 1)) (12 * T)) :=
    Metric.isClosed_closedBall
  refine Subset.trans (closure_minimal ?_ hclosed) (Metric.closedBall_subset_ball (by linarith))
  intro x hx
  obtain ⟨ht, hy⟩ := xrayWeight_support (n := n) (subset_closure.trans hχ)
    hY hT B μ h (10 * T) hx
  have hs : ∑ j : Fin n, ‖x j.castSucc‖ ^ 2 ≤ T ^ 2 := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (Y ^ 2) ?_) ?_
    · intro j _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy j) _
    · simpa [nsmul_eq_mul] using hsize
  have ht' : ‖x (Fin.last n)‖ ≤ 11 * T := by
    rw [Real.norm_eq_abs]
    obtain ⟨h1, h2⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : ‖x‖ ^ 2 ≤ (12 * T) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht' 2]
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x]

/-- At the center every phase vanishes and every bump factor equals one. -/
theorem xrayWeight_center (hn : 0 < n) (hχ : χ 0 = 1) (B : Finset (ℝ × ℝ))
    (μ h Y T t₀ : ℝ) :
    xrayWeight (n := n) χ B μ h Y T t₀ (joinCoord 0 t₀) = (B.card : ℝ) ^ 2 := by
  have hv : (joinCoord (0 : Space n) t₀) (Fin.last n) = t₀ := by
    simp [joinCoord]
  have hy (i : Fin n) : (joinCoord (0 : Space n) t₀) i.castSucc = 0 := by
    simp [joinCoord]
  have hf : (joinCoord (0 : Space n) t₀) 0 = 0 := hy ⟨0, hn⟩
  simp [xrayWeight, hv, hy, hf, hχ, xrayWave]

theorem xrayWeight_ne_zero (hn : 0 < n) (hχ : χ 0 = 1) (hB : B.Nonempty)
    (μ h Y T t₀ : ℝ) : xrayWeight (n := n) χ B μ h Y T t₀ ≠ 0 := by
  intro he
  have hz := xrayWeight_center hn hχ B μ h Y T t₀
  rw [he, Pi.zero_apply] at hz
  have hb := hB.card_pos
  exact (show (0 : ℝ) < (B.card : ℝ) ^ 2 by positivity).ne hz

theorem integrable_xrayWeight (hχ : Continuous χ) (hs : tsupport χ ⊆ Icc (-1) 1)
    (hY : 0 < Y) (hT : 0 < T) (B : Finset (ℝ × ℝ)) (μ h t₀ : ℝ) :
    Integrable (xrayWeight (n := n) χ B μ h Y T t₀) :=
  (continuous_xrayWeight hχ B μ h Y T t₀).integrable_of_hasCompactSupport
    (xrayWeight_hasCompactSupport (subset_closure.trans hs) hY hT B μ h t₀)

/-- Each line integral is absolutely convergent for the compactly supported weight. -/
theorem integrable_xrayWeight_line (hχ : Continuous χ) (hs : tsupport χ ⊆ Icc (-1) 1)
    (hY : 0 < Y) (hT : 0 < T) (B : Finset (ℝ × ℝ)) (μ h t₀ : ℝ)
    (x u : Space (n + 1)) (hu : ‖u‖ = 1) :
    Integrable (fun r : ℝ => xrayWeight χ B μ h Y T t₀ (x + r • u)) := by
  have hi : Isometry (fun r : ℝ => x + r • u) := by
    refine Isometry.of_dist_eq fun r s => ?_
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one,
      dist_eq_norm]
  have hc := xrayWeight_hasCompactSupport (n := n) (subset_closure.trans hs) hY hT B μ h t₀
  exact ((continuous_xrayWeight hχ B μ h Y T t₀).comp hi.continuous).integrable_of_hasCompactSupport
    (hc.comp_isClosedEmbedding hi.isClosedEmbedding)

/-! ### The mass estimate -/

/-- Fubini along vertical lines for weights with bounded horizontal support. -/
theorem XBound.integral_le {w : Space (n + 1) → ℝ} {X : ℝ} (hx : XBound w X)
    (hw : Integrable w) (hY : 0 ≤ Y)
    (hs : ∀ x ∈ Function.support w, ∀ j : Fin n, |x j.castSucc| ≤ Y) :
    (∫ x, w x) ≤ (2 * Y) ^ n * X := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ Space (n + 1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
  have he : MeasurePreserving e :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm).comp
      ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm)
  have htime (t : ℝ) (y : Fin n → ℝ) : e (t, y) (Fin.last n) = t :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) _ t y
  have hspace (t : ℝ) (y : Fin n → ℝ) (j : Fin n) : e (t, y) j.castSucc = y j := by
    rw [← Fin.succAbove_last]
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ t y j
  let u : Space (n + 1) := PiLp.single 2 (Fin.last n) 1
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hv (t : ℝ) (y : Fin n → ℝ) : e (t, y) = e (0, y) + t • u := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [htime, u]
    | cast j => simp [hspace, u, Fin.castSucc_ne_last]
  let g (y : Fin n → ℝ) := ∫ t : ℝ, w (e (t, y))
  have hg (y : Fin n → ℝ) : g y ≤ X := by
    dsimp [g]
    refine le_trans ?_ (hx (e (0, y)) u hu)
    exact le_of_eq (integral_congr_ae (Eventually.of_forall fun t => congrArg w (hv t y)))
  let K := Icc (fun _ : Fin n => -Y) (fun _ => Y)
  have hzero (y : Fin n → ℝ) (hy : y ∉ K) : g y = 0 := by
    have hz (t : ℝ) : w (e (t, y)) = 0 := by
      by_contra hn
      have hbound (j : Fin n) : |y j| ≤ Y := by
        rw [← hspace t y j]
        exact hs _ hn j
      exact hy ⟨fun j => (abs_le.mp (hbound j)).1, fun j => (abs_le.mp (hbound j)).2⟩
    simp [g, hz]
  have hwi : Integrable (w ∘ e) (volume.prod volume) :=
    he.integrable_comp_of_integrable hw
  have hvol : volume.real K = (2 * Y) ^ n := by
    simp [K, Measure.real_def, Real.volume_Icc_pi, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal hY]
  calc
    _ = ∫ p, (w ∘ e) p ∂(volume.prod volume) := (he.integral_comp' w).symm
    _ = ∫ y, g y := integral_prod_symm _ hwi
    _ = ∫ y in K, g y := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ _y in K, X := integral_mono hwi.integral_prod_right.integrableOn
      (integrableOn_const (show volume K ≠ ⊤ from isCompact_Icc.measure_lt_top.ne)) hg
    _ = _ := by rw [setIntegral_const, hvol, smul_eq_mul]

/-- The mass bound for the nonnegative weight, with the horizontal volume explicit. -/
theorem xrayWeight_integral_le (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Icc (-1) 1)
    (hn : ∀ t, 0 ≤ χ t) (hu : ∀ t, χ t ≤ 1)
    (hC : 0 ≤ C) (hf : FourierDecay χ C)
    (hH : 2 ≤ H) (hL : 0 ≤ L) (hB : ∀ p ∈ B, |p.2| ≤ 1) (hs : StripBound B H L)
    (hμ : μ ≠ 0) (hh : 0 < h) (hY : 0 < Y) (hT : 0 < T)
    (hct : 0 < cT) (hYT : Y * H ≤ T) (hscale : h ^ 2 * T = cT * H) (t₀ : ℝ) :
    (∫ x, xrayWeight (n := n) χ B μ h Y T t₀ x) ≤
      (2 * Y) ^ n * (4 * C * (2 / (|μ| * cT) + 1) * Real.sqrt (n + 1 : ℝ) * T * L * B.card) := by
  have hsup : Function.support χ ⊆ Icc (-1) 1 := subset_closure.trans hsupp
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup
  exact (xrayWeight_XBound hχ hc hn hu hC hf hH hL hB hs hμ hh hY hT hct hYT hscale t₀).integral_le
    (integrable_xrayWeight hχ hsupp hY hT B μ h t₀) hY.le
    (fun _ hx => (xrayWeight_support hsup hY hT B μ h t₀ hx).2)

end Stein
