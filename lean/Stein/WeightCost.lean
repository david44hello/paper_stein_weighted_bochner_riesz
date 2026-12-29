-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

theorem cost_bound {B L H D s : ℝ} (hB : 0 < B) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hD : 1 ≤ D) (hs : 1 ≤ s) (hcard : B ≤ 3 * H * L) :
    (B ^ 2) ^ (1 - 1/s) * (D * L * B) ^ (1/s) ≤
      3 * D * L * B * H ^ (1 - 1/s) := by
  have hL_pos : 0 < L := by linarith
  have hH_pos : 0 < H := by linarith
  have hD_pos : 0 < D := by linarith
  have hs_pos : 0 < s := by linarith
  have h3_nonneg : (0 : ℝ) ≤ 3 := by norm_num
  have h3_ge_one : (1 : ℝ) ≤ 3 := by norm_num
  have hinv_nonneg : 0 ≤ 1 / s := div_nonneg zero_le_one hs_pos.le
  have hinv_mul : 1 / s * s = 1 := by rw [one_div, inv_mul_cancel₀ hs_pos.ne']
  have hinv_le : 1 / s ≤ 1 := by
    have h1 : 0 ≤ 1 / s * (s - 1) := mul_nonneg hinv_nonneg (by linarith)
    rw [mul_sub, hinv_mul, mul_one] at h1
    linarith
  have hexp_nonneg : 0 ≤ 1 - 1 / s := by linarith
  have hexp_le : 1 - 1 / s ≤ 1 := by linarith
  have hB2 : (B ^ 2) ^ (1 - 1 / s) = B ^ (1 - 1 / s) * B ^ (1 - 1 / s) := by
    rw [sq, Real.mul_rpow hB.le hB.le]
  have hDLB : (D * L * B) ^ (1 / s) = D ^ (1 / s) * L ^ (1 / s) * B ^ (1 / s) := by
    rw [Real.mul_rpow (mul_nonneg hD_pos.le hL_pos.le) hB.le,
        Real.mul_rpow hD_pos.le hL_pos.le]
  have h3HL : (3 * H * L) ^ (1 - 1 / s) =
      (3 : ℝ) ^ (1 - 1 / s) * H ^ (1 - 1 / s) * L ^ (1 - 1 / s) := by
    rw [Real.mul_rpow (mul_nonneg h3_nonneg hH_pos.le) hL_pos.le,
        Real.mul_rpow h3_nonneg hH_pos.le]
  have hB_le : B ^ (1 - 1 / s) ≤ (3 * H * L) ^ (1 - 1 / s) :=
    Real.rpow_le_rpow hB.le hcard hexp_nonneg
  have hL_comb : L ^ (1 - 1 / s) * L ^ (1 / s) = L := by
    rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
  have hB_comb : B ^ (1 - 1 / s) * B ^ (1 / s) = B := by
    rw [← Real.rpow_add hB, sub_add_cancel, Real.rpow_one]
  have h3_le : (3 : ℝ) ^ (1 - 1 / s) ≤ 3 := by
    calc (3 : ℝ) ^ (1 - 1 / s) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h3_ge_one hexp_le
      _ = 3 := by rw [Real.rpow_one]
  have hD_le : D ^ (1 / s) ≤ D := by
    calc D ^ (1 / s) ≤ D ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD hinv_le
      _ = D := by rw [Real.rpow_one]
  have h3D_le : (3 : ℝ) ^ (1 - 1 / s) * D ^ (1 / s) ≤ 3 * D :=
    mul_le_mul h3_le hD_le (Real.rpow_nonneg hD_pos.le (1 / s)) h3_nonneg
  calc
    (B ^ 2) ^ (1 - 1 / s) * (D * L * B) ^ (1 / s)
        = B ^ (1 - 1 / s) * B ^ (1 - 1 / s) *
            (D ^ (1 / s) * L ^ (1 / s) * B ^ (1 / s)) := by
          rw [hB2, hDLB]
    _ ≤ (3 * H * L) ^ (1 - 1 / s) * B ^ (1 - 1 / s) *
          (D ^ (1 / s) * L ^ (1 / s) * B ^ (1 / s)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg hB.le (1 - 1 / s)))
            (mul_nonneg
              (mul_nonneg (Real.rpow_nonneg hD_pos.le (1 / s))
                (Real.rpow_nonneg hL_pos.le (1 / s)))
              (Real.rpow_nonneg hB.le (1 / s)))
    _ = ((3 : ℝ) ^ (1 - 1 / s) * H ^ (1 - 1 / s) * L ^ (1 - 1 / s)) * B ^ (1 - 1 / s) *
          (D ^ (1 / s) * L ^ (1 / s) * B ^ (1 / s)) := by
          rw [h3HL]
    _ = (3 : ℝ) ^ (1 - 1 / s) * D ^ (1 / s) * (L ^ (1 - 1 / s) * L ^ (1 / s)) *
          (B ^ (1 - 1 / s) * B ^ (1 / s)) * H ^ (1 - 1 / s) := by
          ring
    _ = (3 : ℝ) ^ (1 - 1 / s) * D ^ (1 / s) * L * B * H ^ (1 - 1 / s) := by
          rw [hL_comb, hB_comb]
    _ ≤ 3 * D * L * B * H ^ (1 - 1 / s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h3D_le hL_pos.le)
              hB.le)
            (Real.rpow_nonneg hH_pos.le (1 - 1 / s))
end Stein
