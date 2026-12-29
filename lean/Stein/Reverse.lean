-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Rigid
public import Stein.Maximal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {n : ℕ} {w : Space n → ℝ}

/-! ### Averages over the last part of a segment -/

/-- The average from `x + u • (z - x)` to `z`, parameterized so it extends to `u = 1`. -/
private def segmentTail (w : Space n → ℝ) (x : Space n) (u : ℝ) (z : Space n) : ℝ :=
  ∫ t in (0 : ℝ)..1, w (x + (u + (1 - u) * t) • (z - x))

private theorem continuous_segmentTail (hc : Continuous w) (x : Space n) :
    Continuous (fun p : ℝ × Space n => segmentTail w x p.1 p.2) := by
  simp only [segmentTail, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry
  fun_prop

private theorem segmentTail_zero (w : Space n → ℝ) (x z : Space n) :
    segmentTail w x 0 z = ∫ t in (0 : ℝ)..1, w (x + t • (z - x)) := by
  simp [segmentTail]

private theorem segmentTail_one (w : Space n → ℝ) (x z : Space n) :
    segmentTail w x 1 z = w z := by
  simp [segmentTail]

private theorem segmentTail_nonneg (hw : ∀ z, 0 ≤ w z) (x : Space n) (u : ℝ) (z : Space n) :
    0 ≤ segmentTail w x u z :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => hw _

/-- A one-sided segment is half of an admissible centered segment. -/
private theorem segmentTail_zero_le (hc : Continuous w) (hk : HasCompactSupport w)
    (hw : ∀ z, 0 ≤ w z) {x z : Space n} (hz : z ≠ x) :
    segmentTail w x 0 z ≤ 2 * lineMax w x := by
  let f (s : ℝ) := w (x + s • (z - x))
  have hf : Continuous f := by unfold f; fun_prop
  have hv := sub_ne_zero.mpr hz
  rw [segmentTail_zero]
  calc
    (∫ t in (0 : ℝ)..1, f t) ≤ ∫ t in (-1 : ℝ)..1, f t :=
      intervalIntegral.integral_mono_interval (by norm_num) zero_le_one le_rfl
        (ae_of_all _ fun _ => hw _) (hf.intervalIntegrable _ _)
    _ = 2 * ∫ t in (0 : ℝ)..1, f (2 * t - 1) := by
      simpa only [smul_eq_mul, mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num]
        using (intervalIntegral.smul_integral_comp_mul_sub (a := 0) (b := 1) f 2 1).symm
    _ = 2 * lineAvg w x (NormedSpace.normalize (z - x)) ‖z - x‖ := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      unfold lineAvg f
      congr 2
      funext t
      rw [show 2 * ‖z - x‖ * (t - 1 / 2) = (2 * t - 1) * ‖z - x‖ by ring,
        mul_smul, NormedSpace.norm_smul_normalize]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (lineAvg_le_lineMax hc hk x (NormedSpace.norm_normalize hv) (norm_pos_iff.mpr hv))
      (by norm_num)

/-- Split the full segment at relative position `u`. -/
private theorem segmentTail_split (hc : Continuous w) (x : Space n) (u : ℝ) (z : Space n) :
    (1 - u) * segmentTail w x u z =
      segmentTail w x 0 z - u * segmentTail w x 0 (x + u • (z - x)) := by
  let f (s : ℝ) := w (x + s • (z - x))
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ : (1 - u) * segmentTail w x u z = ∫ t in u..1, f t := by
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel, segmentTail, f]
      using intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f (1 - u) u
  have h₀ : u * segmentTail w x 0 (x + u • (z - x)) = ∫ t in (0 : ℝ)..u, f t := by
    rw [segmentTail_zero, add_sub_cancel_left]
    simpa only [smul_eq_mul, zero_mul, one_mul, f, smul_smul, mul_comm u]
      using intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f u
  rw [h₁, h₀, segmentTail_zero, eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-! ### Contraction of a convex set about one of its points -/

/-- The Jacobian of a contraction of ratio `u` is `u ^ n`. -/
private theorem integral_contraction (g : Space n → ℝ) {P : Set (Space n)}
    (hP : MeasurableSet P) (x : Space n) {u : ℝ} (hu : 0 < u) :
    (∫ z in (fun y => x + u • (y - x)) '' P, g z) =
      u ^ n * ∫ z in P, g (x + u • (z - x)) := by
  let D := u • ContinuousLinearMap.id ℝ (Space n)
  have hd (z : Space n) : HasFDerivAt (fun y => x + u • (y - x)) D z :=
    (((hasFDerivAt_id z).sub_const x).const_smul u).const_add x
  have hdet : D.det = u ^ n := by
    change LinearMap.det (u • (LinearMap.id : Space n →ₗ[ℝ] Space n)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hinj : Function.Injective (fun y => x + u • (y - x)) := by
    intro y z h
    exact sub_left_inj.mp (smul_right_injective (Space n) hu.ne' (add_left_cancel h))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hP
    (fun z _ => (hd z).hasFDerivWithinAt) hinj.injOn g]
  simp only [hdet, abs_of_nonneg (pow_nonneg hu.le n), smul_eq_mul, integral_const_mul]

/-- Integrate the nonnegative difference `C - F` on the contracted body.
This bounds the integral of `F` over the part removed by the contraction. -/
private theorem integral_sub_contraction_le {P : Set (Space n)}
    (hP : IsCompact P) (hp : Convex ℝ P) {x : Space n} (hx : x ∈ P)
    {F : Space n → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ᵐ z, F z ≤ C)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (∫ z in P, F z) - u ^ n * (∫ z in P, F (x + u • (z - x))) ≤
      (1 - u ^ n) * (volume.real P * C) := by
  have hsub : (fun y => x + u • (y - x)) '' P ⊆ P := by
    rintro _ ⟨y, hy, rfl⟩
    exact hp.add_smul_sub_mem hx hy ⟨hu.1.le, hu.2.le⟩
  have hnonneg : 0 ≤ᵐ[volume.restrict P] fun z => C - F z := by
    filter_upwards [ae_restrict_of_ae hC] with z hz
    exact sub_nonneg.mpr hz
  have hle := setIntegral_mono_set (f := fun z => C - F z)
    ((continuous_const.sub hF).continuousOn.integrableOn_compact hP) hnonneg
    (Eventually.of_forall (fun _ hz => hsub hz))
  have hi : IntegrableOn (fun z => F (x + u • (z - x))) P := by
    apply ContinuousOn.integrableOn_compact hP
    fun_prop
  have hconst : IntegrableOn (fun _ => C) P := integrableOn_const hP.measure_lt_top.ne
  rw [integral_contraction _ hP.measurableSet x hu.1, integral_sub hconst hi,
    integral_sub hconst (hF.continuousOn.integrableOn_compact hP),
    setIntegral_const, smul_eq_mul] at hle
  linarith only [hle]

private theorem isCompact_rigidBox (z : Space n) (U : Space n ≃ₗᵢ[ℝ] Space n) (l : Fin n → ℝ) :
    IsCompact (rigidBox z U l) :=
  isCompact_Icc.image (continuous_const.add (U.continuous.comp (PiLp.continuous_toLp 2 _)))

private theorem convex_rigidBox (z : Space n) (U : Space n ≃ₗᵢ[ℝ] Space n) (l : Fin n → ℝ) :
    Convex ℝ (rigidBox z U l) := by
  let L := U.toLinearEquiv.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have h := ((convex_Icc (𝕜 := ℝ) 0 l).linear_image L).translate z
  rw [image_image] at h
  exact h

/-! ### Reverse maximal comparison -/

private theorem integral_segmentTail_le (hn : 2 ≤ n) (hc : Continuous w)
    (hk : HasCompactSupport w) (hw : ∀ z, 0 ≤ w z)
    {P : Set (Space n)} (hP : IsCompact P) (hp : Convex ℝ P) {x : Space n} (hx : x ∈ P)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (∫ z in P, segmentTail w x u z) ≤ 2 * n * lineMax w x * volume.real P := by
  have : NeZero n := ⟨by omega⟩
  let F := segmentTail w x 0
  have hF : Continuous F :=
    (continuous_segmentTail hc x).comp (continuous_const.prodMk continuous_id)
  have hC : ∀ᵐ z, F z ≤ 2 * lineMax w x := by
    filter_upwards [volume.ae_ne x] with z hz
    exact segmentTail_zero_le hc hk hw hz
  have hi : IntegrableOn (fun z => u * F (x + u • (z - x))) P := by
    apply ContinuousOn.integrableOn_compact hP
    fun_prop
  have hpow : 1 - u ^ n ≤ (n : ℝ) * (1 - u) := by
    have h := one_add_mul_le_pow (a := u - 1) (by linarith [hu.1]) n
    rw [add_sub_cancel] at h
    linarith
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu.2)
  calc
    _ = (∫ z in P, F z) - u * ∫ z in P, F (x + u • (z - x)) := by
      rw [← integral_const_mul]
      simp_rw [segmentTail_split hc]
      rw [integral_sub (hF.continuousOn.integrableOn_compact hP) hi, integral_const_mul]
    _ ≤ (∫ z in P, F z) - u ^ n * ∫ z in P, F (x + u • (z - x)) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (pow_le_of_le_one hu.1.le hu.2.le (by omega))
        (integral_nonneg fun _ => segmentTail_nonneg hw _ _ _)) _
    _ ≤ (1 - u ^ n) * (volume.real P * (2 * lineMax w x)) :=
      integral_sub_contraction_le hP hp hx hF hC hu
    _ ≤ n * (1 - u) * (volume.real P * (2 * lineMax w x)) := by
      have := lineMax_nonneg hw x
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

/-- The estimate applies to any compact convex set containing `x`. -/
theorem integral_convex_le_lineMax (hn : 2 ≤ n) (hc : Continuous w)
    (hk : HasCompactSupport w) (hw : ∀ z, 0 ≤ w z)
    {P : Set (Space n)} (hP : IsCompact P) (hp : Convex ℝ P) {x : Space n} (hx : x ∈ P) :
    (∫ z in P, w z) ≤ 2 * n * lineMax w x * volume.real P := by
  have h : Continuous (fun u => ∫ z in P, segmentTail w x u z) :=
    continuous_parametric_integral_of_continuous (continuous_segmentTail hc x) hP
  have hlim := h.continuousWithinAt (x := 1) (s := Iio 1)
  simp only [ContinuousWithinAt, segmentTail_one] at hlim
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with u hu
  exact integral_segmentTail_le hn hc hk hw hP hp hx hu

/-- Reverse comparison of the oriented-box and centered line maximal operators
in Lemma 2.1. -/
theorem rectMax_le_lineMax (hn : 2 ≤ n) (hc : Continuous w)
    (hk : HasCompactSupport w) (hw : ∀ z, 0 ≤ w z) (x : Space n) :
    rectMax w x ≤ 2 * n * lineMax w x := by
  rw [rectMax_eq_sSup_rigidBox]
  have := lineMax_nonneg hw x
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨z, U, l, hl, hx, rfl⟩
  have hv : 0 < volume.real (rigidBox z U l) := by
    rw [volume_real_rigidBox z U hl]
    exact Finset.prod_pos fun i _ => hl i
  exact (div_le_iff₀ hv).mpr (integral_convex_le_lineMax hn hc hk hw
    (isCompact_rigidBox z U l) (convex_rigidBox z U l) hx)

end Stein
