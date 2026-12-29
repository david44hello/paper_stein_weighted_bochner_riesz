-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

/-! Uniform vertical Taylor estimates applied after flattening the graph. -/

namespace GaugePatch
variable {m : ℕ} {F : Space m × ℝ → ℝ}

/-- The Fréchet derivative at (x, 0) applied to (0, 1), using zero if it is undefined. -/
def verticalSlope (F : Space m × ℝ → ℝ) (x : Space m) : ℝ :=
  fderiv ℝ F (x, 0) (0, 1)

private theorem hasDerivAt_vertical {x : Space m} {t : ℝ}
    (hd : DifferentiableAt ℝ F (x, t)) :
    HasDerivAt (fun s => F (x, s)) (fderiv ℝ F (x, t) (0, 1)) t :=
  hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

theorem verticalSlope_regular (hf : ContDiffAt ℝ 2 F 0) :
    ContDiffAt ℝ 1 (verticalSlope F) 0 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) ((0 : Space m), (0 : ℝ)) :=
    hf.fderiv_right (by norm_num)
  have hg : ContDiffAt ℝ 1 (fun x : Space m => (x, (0 : ℝ))) 0 := by fun_prop
  exact (hd.comp (f := fun x : Space m => (x, (0 : ℝ))) 0 hg).clm_apply contDiffAt_const

private theorem vertical_taylor_at {f g : ℝ → ℝ} {t L : ℝ} (hf : f 0 = 0)
    (hd : ∀ s : ℝ, |s| ≤ |t| → HasDerivAt f (g s) s)
    (hb : ∀ s : ℝ, |s| ≤ |t| → |g s - g 0| ≤ L * |t|) :
    |f t - g 0 * t| ≤ L * t ^ 2 := by
  let R := fun s => f s - g 0 * s
  have hR (s : ℝ) (hs : s ∈ Icc (-|t|) |t|) : HasDerivAt R (g s - g 0) s := by
    simpa using! (hd s (abs_le.mpr hs)).sub ((hasDerivAt_id' s).const_mul (g 0))
  have ht : t ∈ Icc (-|t|) |t| := abs_le.mp le_rfl
  have h0 : (0 : ℝ) ∈ Icc (-|t|) |t| := abs_le.mp (by simp)
  have hr := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hR s hs).differentiableAt)
    (C := L * |t|) (fun s hs => by
      rw [(hR s hs).deriv, Real.norm_eq_abs]
      exact hb s (abs_le.mpr hs)) h0 ht
  simpa [R, hf, Real.norm_eq_abs, mul_assoc, ← sq] using hr

/-- On a small cylinder, the slope is Lipschitz and the remainder with
the varying slope is uniformly quadratic, on both sides of the graph. -/
theorem vertical_taylor (hf : ContDiffAt ℝ 2 F 0)
    (hz : ∀ᶠ x : Space m in 𝓝 0, F (x, 0) = 0) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧ ∀ x : Space m, ‖x‖ ≤ r →
      HasDerivAt (fun t => F (x, t)) (verticalSlope F x) 0 ∧
      (∀ y : Space m, ‖y‖ ≤ r → |verticalSlope F x - verticalSlope F y| ≤ L * ‖x - y‖) ∧
      ∀ t : ℝ, |t| ≤ r → |F (x, t) - verticalSlope F x * t| ≤ L * t ^ 2 := by
  let D := fun z => fderiv ℝ F z (0, 1)
  have hc : ContDiffAt ℝ 1 D 0 := (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨K, s, hs, hK⟩ := hc.exists_lipschitzOnWith
  have ht : ∀ᶠ z : Space m × ℝ in 𝓝 0, z ∈ s ∧ DifferentiableAt ℝ F z ∧ F (z.1, 0) = 0 := by
    have hfst : Tendsto (@Prod.fst (Space m) ℝ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [hs, hf.eventually (by norm_num), hfst.eventually hz] with z hz hd h0
    exact ⟨hz, hd.differentiableAt (by norm_num), h0⟩
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff.mp ht
  have hr := half_pos ha
  have hbox (x : Space m) (t : ℝ) (hx : ‖x‖ ≤ a / 2) (ht : |t| ≤ a / 2) :
      (x, t) ∈ s ∧ DifferentiableAt ℝ F (x, t) ∧ F (x, 0) = 0 := by
    apply hball
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact (max_le hx ht).trans_lt (half_lt_self ha)
  have hb {x y : Space m × ℝ} (hx : x ∈ s) (hy : y ∈ s) :
      |D x - D y| ≤ ((K : ℝ) + 1) * ‖x - y‖ := by
    have hd := hK.dist_le_mul x hx y hy
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨K + (1 : ℝ), a / 2, by positivity, hr, ?_⟩
  intro x hx
  obtain ⟨hsx, hdx, hzx⟩ := hbox x 0 hx (by simpa using hr.le)
  refine ⟨hasDerivAt_vertical hdx, ?_, ?_⟩
  · intro y hy
    have hsy := (hbox y 0 hy (by simpa using hr.le)).1
    simpa [D, verticalSlope, Prod.norm_def] using hb hsx hsy
  · intro t ht
    refine vertical_taylor_at (f := fun u => F (x, u)) (g := fun u => D (x, u)) hzx ?_ ?_
    · intro u hu
      exact hasDerivAt_vertical (hbox x u hx (hu.trans ht)).2.1
    · intro u hu
      have hsu := (hbox x u hx (hu.trans ht)).1
      have he : ‖(x, u) - (x, (0 : ℝ))‖ ≤ |t| := by
        simp [Prod.norm_def, Real.norm_eq_abs, hu]
      exact (hb hsu hsx).trans (mul_le_mul_of_nonneg_left he (by positivity))

private theorem factor_error {v d c L u t : ℝ} (hc : 0 < c)
    (h₁ : |v - d * t| ≤ L * t ^ 2) (h₂ : |d - c| ≤ L * u) :
    ∃ E : ℝ, |E| ≤ L / c * (u + |t|) ∧ v = c * t * (1 + E) := by
  have hb : |v - c * t| ≤ L / c * (u + |t|) * |c * t| := by
    calc
      _ = |(v - d * t) + (d - c) * t| := by ring_nf
      _ ≤ |v - d * t| + |(d - c) * t| := abs_add_le _ _
      _ ≤ L * t ^ 2 + L * u * |t| := by
        rw [abs_mul]
        exact add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
      _ = _ := by
        rw [abs_mul, abs_of_pos hc, ← sq_abs t]
        field_simp
        ring
  by_cases ht : t = 0
  · subst t
    simp at hb
    refine ⟨0, ?_, by simp [hb]⟩
    simp only [abs_zero, add_zero]
    rw [div_mul_eq_mul_div]
    exact div_nonneg ((abs_nonneg _).trans h₂) hc.le
  · refine ⟨(v - c * t) / (c * t), ?_, ?_⟩
    · rw [abs_div]
      exact (div_le_iff₀ (abs_pos.mpr (mul_ne_zero hc.ne' ht))).mpr hb
    · field_simp
      ring

/-- The first-order expansion relative to the single slope at the origin,
with a radius chosen so the error is at most one half. -/
theorem relative_taylor (hf : ContDiffAt ℝ 2 F 0)
    (hz : ∀ᶠ x : Space m in 𝓝 0, F (x, 0) = 0) (hc : 0 < verticalSlope F 0) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ C * (r + r) ≤ 1 / 2 ∧
      ∀ x : Space m, ‖x‖ ≤ r → ∀ t : ℝ, |t| ≤ r →
        ∃ E : ℝ, |E| ≤ C * (‖x‖ + |t|) ∧ F (x, t) = verticalSlope F 0 * t * (1 + E) := by
  obtain ⟨L, a, hL, ha, h⟩ := vertical_taylor hf hz
  let C := L / verticalSlope F 0
  have hC : 0 < C := div_pos hL hc
  let r := min a (1 / (4 * C))
  have hr : 0 < r := lt_min ha (by positivity)
  have hra : r ≤ a := min_le_left _ _
  have hsmall : C * (r + r) ≤ 1 / 2 := by
    have hb : r * (4 * C) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 4 * C)).mp (min_le_right _ _)
    linarith
  refine ⟨C, r, hC, hr, hsmall, ?_⟩
  intro x hx t ht
  obtain ⟨_, hdiff, hrem⟩ := h x (hx.trans hra)
  exact factor_error hc (hrem t (ht.trans hra))
    (by simpa using hdiff 0 (by simpa using ha.le))

end GaugePatch
end Stein
