-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Model
public import Stein.Sphere
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {d : ℕ}

/-- Cut off the squared radius inside the square root, keeping the radicand
strictly positive everywhere. -/
private lemma exists_sphere_phase :
    ∃ θ : Space d → ℝ, ContDiff ℝ 2 θ ∧ fderiv ℝ θ 0 = 0 ∧
      ∀ u, ‖u‖ ≤ 1 / 4 → θ u = -Real.sqrt (1 - ‖u‖ ^ 2) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let g := fun t : ℝ => -Real.sqrt (1 - b t * t)
  have hg : ContDiff ℝ 2 g := by
    refine ((contDiff_const.sub (b.contDiff.mul contDiff_id)).sqrt ?_).neg
    intro t
    change 1 - b t * t ≠ 0
    by_cases ht : 1 / 2 ≤ |t|
    · have hz : b t = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact ht)
      simp [hz]
    · have hbt : b t * t ≤ |t| := by
        exact (mul_le_mul_of_nonneg_left (le_abs_self t) b.nonneg).trans
          (mul_le_of_le_one_left (abs_nonneg _) b.le_one)
      linarith
  have hsq : ContDiff ℝ 2 (fun u : Space d => ‖u‖ ^ 2) := contDiff_norm_sq ℝ
  refine ⟨g ∘ (fun u : Space d => ‖u‖ ^ 2), hg.comp hsq, ?_, ?_⟩
  · rw [fderiv_comp _ (hg.differentiable (by norm_num) _)
      (hsq.differentiable (by norm_num) _)]
    simp
  · intro u hu
    have hb : b (‖u‖ ^ 2) = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change ‖u‖ ^ 2 ≤ 1 / 4
      nlinarith [norm_nonneg u]
    simp [g, hb]

private lemma sphere_slope {θ : Space d → ℝ} (hθ : ContDiff ℝ 2 θ)
    (h0 : fderiv ℝ θ 0 = 0) :
    ∃ L : ℝ, ∀ u, ‖u‖ ≤ 1 / 4 → ‖fderiv ℝ θ u‖ ≤ L * ‖u‖ := by
  have h : ContDiff ℝ 1 (fderiv ℝ θ) := hθ.fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := h.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Space d) (1 / 4)) (isCompact_closedBall _ _)
  refine ⟨L, fun u hu => ?_⟩
  have hu' : u ∈ Metric.closedBall (0 : Space d) (1 / 4) := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  simpa only [h0, dist_zero_right] using
    hL.dist_le_mul u hu' 0 (Metric.mem_closedBall_self (by norm_num))

private lemma sphere_join_norm_sq (u : Space d) (t : ℝ) :
    ‖joinCoord u t‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [joinCoord]

private lemma sphere_power_bound (δ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (1 : ℝ) 2, |x ^ δ - 2 ^ δ| ≤ K * |x - 2| := by
  have h : ContDiffOn ℝ 1 (fun x : ℝ => x ^ δ) (Icc 1 2) := by
    exact contDiffOn_id.rpow_const_of_ne (fun x hx => (zero_lt_one.trans_le hx.1).ne')
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨K, K.coe_nonneg, fun x hx => ?_⟩
  simpa only [Real.dist_eq] using hK.dist_le_mul x hx 2 (right_mem_Icc.mpr one_le_two)

private lemma sphere_axis {θ : Space d → ℝ}
    (hθ : ∀ u, ‖u‖ ≤ 1 / 4 → θ u = -Real.sqrt (1 - ‖u‖ ^ 2))
    {D : ℝ} (hD : 1 ≤ D) {v : Space d} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |θ (t • v) - θ 0 - 1 / 2 * t ^ 2| ≤ D * |t| ^ ((2 : ℝ) + 2) := by
  have htv : ‖t • v‖ = |t| := by simp [norm_smul, hv]
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    obtain ⟨hl, hr⟩ := abs_le.mp ht
    nlinarith
  rw [hθ _ (htv.le.trans ht), hθ 0 (by norm_num), htv, sq_abs, norm_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one]
  calc
    _ = |1 - t ^ 2 / 2 - Real.sqrt (1 - t ^ 2)| := by congr 1; ring
    _ ≤ (t ^ 2) ^ 2 / 6 := sphere_error (sq_nonneg _) ht2
    _ ≤ D * |t| ^ ((2 : ℝ) + 2) := by
      rw [show (2 : ℝ) + 2 = 4 by norm_num, Real.rpow_ofNat,
        show |t| ^ 4 = (t ^ 2) ^ 2 by rw [← sq_abs t]; ring]
      exact (div_le_self (sq_nonneg _) (by norm_num)).trans
        (le_mul_of_one_le_left (sq_nonneg _) hD)

/-- For ‖u‖ ≤ 1/4 the gap equals σ times (2√(1 − ‖u‖²) − σ).
The next lemma bounds this coefficient when 0 < σ ≤ 1/2. -/
private lemma sphere_gap {u : Space d} (hu : ‖u‖ ≤ 1 / 4) (σ : ℝ) :
    1 - ‖joinCoord u (-Real.sqrt (1 - ‖u‖ ^ 2) + σ)‖ ^ 2 =
      (2 * Real.sqrt (1 - ‖u‖ ^ 2) - σ) * σ := by
  have h : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  rw [sphere_join_norm_sq]
  nlinarith [Real.sq_sqrt h]

private lemma sphere_coefficient {s σ : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) :
    2 * Real.sqrt (1 - s ^ 2) - σ ∈ Icc (1 : ℝ) 2 ∧
    |2 * Real.sqrt (1 - s ^ 2) - σ - 2| ≤ 2 * (s + σ) := by
  have hl : 1 - s ≤ Real.sqrt (1 - s ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hr : Real.sqrt (1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  exact ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma sphere_symbol {θ : Space d → ℝ}
    (hθ : ∀ u, ‖u‖ ≤ 1 / 4 → θ u = -Real.sqrt (1 - ‖u‖ ^ 2))
    {δ K D : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hpow : ∀ x ∈ Icc (1 : ℝ) 2, |x ^ δ - 2 ^ δ| ≤ K * |x - 2|)
    (hD : 2 * K ≤ D) :
    SymbolEstimate (ballSymbol (d+1) δ) θ δ (2 ^ δ) D (1 / 4) (1 / 2) := by
  constructor
  · unfold ballSymbol
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  · intro ξ
    unfold ballSymbol
    split
    · next h => exact ⟨Real.rpow_nonneg h.le _, Real.rpow_le_one h.le (by nlinarith) hδ⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro u hu σ _ hσ
    rw [ballSymbol, hθ u hu, sphere_gap hu, ite_eq_right]
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hσ.le.trans (by positivity))) hσ.le)
  · intro u hu σ hσ hσ'
    let x := 2 * Real.sqrt (1 - ‖u‖ ^ 2) - σ
    obtain ⟨hx, hclose⟩ := sphere_coefficient (norm_nonneg u) hu hσ hσ'
    have hxpos : 0 < x := zero_lt_one.trans_le hx.1
    rw [ballSymbol, hθ u hu, sphere_gap hu, ite_eq_left (mul_pos hxpos hσ),
      Real.mul_rpow hxpos.le hσ.le, ← sub_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hσ δ)]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hσ.le _)
    calc
      |x ^ δ - 2 ^ δ| ≤ K * |x - 2| := hpow x hx
      _ ≤ K * (2 * (‖u‖ + σ)) := mul_le_mul_of_nonneg_left hclose hK
      _ = 2 * K * (‖u‖ + σ) := by ring
      _ ≤ D * (‖u‖ + σ) := mul_le_mul_of_nonneg_right hD (by positivity)

/-- The south-pole phase of the ball multiplier has second derivative one
and a fourth-order phase remainder along the distinguished axis. -/
theorem ball_model [NeZero d] {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (LocalModel (ballSymbol (d+1) δ) δ 2) := by
  obtain ⟨θ, hreg, h0, hθ⟩ := exists_sphere_phase (d := d)
  obtain ⟨L, hL⟩ := sphere_slope hreg h0
  obtain ⟨K, hK, hpow⟩ := sphere_power_bound δ
  let D := max 1 (max L (2 * K))
  have hD : 1 ≤ D := le_max_left _ _
  have hLD : L ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hKD : 2 * K ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨{
    θ := θ
    μ := 1
    D := D
    r := 1 / 4
    a := 1 / 2
    c := 2 ^ δ
    curved := one_ne_zero
    bound := hD
    hr := by norm_num
    ha := by norm_num
    hc := by positivity
    regular := hreg.of_le (by norm_num)
    slope := fun u hu => (hL u hu).trans (mul_le_mul_of_nonneg_right hLD (norm_nonneg _))
    axis := fun _ ht => sphere_axis hθ hD (by simp [EuclideanSpace.single]) ht
    symbol := sphere_symbol hθ hδ hK hpow hKD
  }⟩

end Stein
