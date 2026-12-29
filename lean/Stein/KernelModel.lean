-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.KernelBound
public import Stein.Model
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

/-! ## Matching the graph kernel along one curved axis

A nonzero tile lies close to its axis centre. The slope bound controls
travel from the centre to the tile, while the axis expansion controls
the error at the centre. The parabola collision cancels both leading terms. -/

variable {d : ℕ} {b : Space d → ℝ} {z h Y T r a : ℝ}

/-- Rescaled distance to the centre on the nonzero set of a tile. -/
theorem kernel_tile_radius (hb : PacketBump b z) (hY : 0 < Y)
    {v u : Space d} (hu : tile b v h Y a u ≠ 0) :
    Y * ‖u - (h * a) • v‖ ≤ z / 2 := by
  have hu' : b (Y • (u - (h * a) • v)) ≠ 0 := hu
  have hin := hb.inside (subset_tsupport b hu')
  rwa [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hY] at hin

variable [NeZero d] {m : Space (d+1) → ℝ} {δ γ : ℝ}

/-- The mean value bound on the entire smaller ball of radius `2*h`. -/
theorem LocalModel.kernel_mvt (M : LocalModel m δ γ) (hchart : 2 * h ≤ M.r)
    {u v : Space d} (hu : ‖u‖ ≤ 2 * h) (hv : ‖v‖ ≤ 2 * h) :
    |M.θ u - M.θ v| ≤ M.D * (2 * h) * ‖u - v‖ := by
  have hd (x : Space d) (hx : x ∈ Metric.closedBall 0 (2 * h)) :
      ‖fderiv ℝ M.θ x‖ ≤ M.D * (2 * h) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (M.slope x (hx.trans hchart)).trans
      (mul_le_mul_of_nonneg_left hx (zero_le_one.trans M.bound))
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall (0 : Space d) (2 * h)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => M.regular.differentiable one_ne_zero x) hd
    (by rwa [Metric.mem_closedBall, dist_zero_right])
    (by rwa [Metric.mem_closedBall, dist_zero_right])

/-- Each tile uses half the allowable time-phase error. The two contributions
from the slope and the axis remainder each use at most one quarter. -/
theorem LocalModel.kernel_tile_phase (M : LocalModel m δ γ) (hγ : 0 < γ)
    (ha : |a| ≤ 1) (hb : PacketBump b z)
    (hh : 0 < h) (hY : 0 < Y) (hT : 0 < T) (hz : 0 < z) (hz' : z ≤ 1/2)
    (hsep : 2 ≤ h * Y) (hchart : 2 * h ≤ M.r) (hscale : T * h ≤ Y)
    (hslope : 4 * M.D * z ≤ r) (haxis : 4 * M.D * T * h ^ (2 + γ) ≤ r)
    {u : Space d} (hu : tile b (kernelE1 d) h Y a u ≠ 0) :
    T * |M.θ u - M.θ 0 - M.μ / 2 * (h * a) ^ 2| ≤ r / 2 := by
  let v := (h * a) • kernelE1 d
  have hD : 0 ≤ M.D := zero_le_one.trans M.bound
  have hha : |h * a| ≤ h := by
    rw [abs_mul, abs_of_pos hh]
    simpa using mul_le_mul_of_nonneg_left ha hh.le
  have hv : ‖v‖ ≤ h := by
    have hunit : ‖kernelE1 d‖ = 1 := by simp [kernelE1, EuclideanSpace.single]
    unfold v
    rw [norm_smul, hunit, mul_one, Real.norm_eq_abs]
    exact hha
  have hdist : Y * ‖u - v‖ ≤ z / 2 := kernel_tile_radius hb hY hu
  have hrad : ‖u - v‖ ≤ h := by
    apply le_of_mul_le_mul_left _ hY
    calc
      _ ≤ z / 2 := hdist
      _ ≤ z := half_le_self hz.le
      _ ≤ Y * h := by linarith only [hz', hsep]
  have hu' : ‖u‖ ≤ 2 * h := by
    have htri := norm_add_le (u - v) v
    rw [sub_add_cancel] at htri
    linarith only [htri, hrad, hv]
  have hmove : T * |M.θ u - M.θ v| ≤ r / 4 := by
    calc
      _ ≤ T * (M.D * (2 * h) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (M.kernel_mvt hchart hu' (hv.trans (by linarith only [hh]))) hT.le
      _ = 2 * M.D * (T * h * ‖u - v‖) := by ring
      _ ≤ 2 * M.D * (z / 2) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans hdist) (by positivity)
      _ ≤ r / 4 := by linarith only [hslope]
  have hcentre : T * |M.θ v - M.θ 0 - M.μ / 2 * (h * a) ^ 2| ≤ r / 4 := by
    calc
      _ ≤ T * (M.D * |h * a| ^ (2 + γ)) :=
        mul_le_mul_of_nonneg_left (M.axis _ (hha.trans (by linarith only [hh, hchart]))) hT.le
      _ ≤ T * (M.D * h ^ (2 + γ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hha (by positivity)) hD) hT.le
      _ ≤ r / 4 := by linarith only [haxis]
  rw [show M.θ u - M.θ 0 - M.μ / 2 * (h * a) ^ 2 =
      (M.θ u - M.θ v) + (M.θ v - M.θ 0 - M.μ / 2 * (h * a) ^ 2) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hT.le).trans ?_
  rw [mul_add]
  linarith only [hmove, hcentre]

/-- A collision in the parabola sum cancels the centre displacements and
the quadratic axis phases. No assumptions on the locations of B are needed. -/
theorem LocalModel.kernelMatch (M : LocalModel m δ γ) (hγ : 0 < γ)
    (A : Finset ℝ) (B : Finset (ℝ × ℝ)) (hA : ∀ a ∈ A, |a| ≤ 1) (hb : PacketBump b z)
    (hh : 0 < h) (hY : 0 < Y) (hT : 0 < T) (hz : 0 < z) (hz' : z ≤ 1/2)
    (hsep : 2 ≤ h * Y) (hchart : 2 * h ≤ M.r) (hscale : T * h ≤ Y)
    (hslope : 4 * M.D * z ≤ r) (hzr : z ≤ r)
    (haxis : 4 * M.D * T * h ^ (2 + γ) ≤ r) :
    KernelMatch A B M.θ b M.μ h Y T r := by
  intro p hp q hq heq u hu v hv
  have h₁ : p.2.1 - q.2.1 = q.1 - p.1 := by
    have he : p.1 + p.2.1 = q.1 + q.2.1 := congrArg Prod.fst heq
    linarith only [he]
  have h₂ : p.2.2 - q.2.2 = q.1 ^ 2 - p.1 ^ 2 := by
    have he : p.1 ^ 2 + p.2.2 = q.1 ^ 2 + q.2.2 := congrArg Prod.snd heq
    linarith only [he]
  constructor
  · have hcancel : u - v + (h * (p.2.1 - q.2.1)) • kernelE1 d =
        (u - (h * p.1) • kernelE1 d) - (v - (h * q.1) • kernelE1 d) := by
      rw [h₁, mul_sub, sub_smul]
      abel
    rw [hcancel]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hY.le).trans ?_
    rw [mul_add]
    linarith only [kernel_tile_radius hb hY hu, kernel_tile_radius hb hY hv, hzr]
  · have hu' := M.kernel_tile_phase hγ (hA p.1 (Finset.mem_product.mp hp).1)
      hb hh hY hT hz hz' hsep hchart hscale hslope haxis hu
    have hv' := M.kernel_tile_phase hγ (hA q.1 (Finset.mem_product.mp hq).1)
      hb hh hY hT hz hz' hsep hchart hscale hslope haxis hv
    have hcancel : M.θ u - M.θ v + M.μ / 2 * h ^ 2 * (p.2.2 - q.2.2) =
        (M.θ u - M.θ 0 - M.μ / 2 * (h * p.1) ^ 2) +
        -(M.θ v - M.θ 0 - M.μ / 2 * (h * q.1) ^ 2) := by
      rw [h₂]
      ring
    rw [hcancel]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hT.le).trans ?_
    rw [abs_neg, mul_add]
    linarith only [hu', hv']

end Stein
