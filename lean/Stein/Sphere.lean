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

theorem sphere_error {t : ℝ} (ht : 0 ≤ t) (hub : t ≤ 1/4) :
    |1 - t/2 - Real.sqrt (1-t)| ≤ t^2/6 := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg (1 - t)
  have hsqrt_lb : (3 : ℝ) / 4 ≤ Real.sqrt (1 - t) := by
    by_contra h
    have hlt : Real.sqrt (1 - t) < 3 / 4 := not_le.mp h
    have hprod : 0 < (3 / 4 - Real.sqrt (1 - t)) * (3 / 4 + Real.sqrt (1 - t)) :=
      mul_pos (by linarith) (by linarith)
    have hring : (3 / 4 - Real.sqrt (1 - t)) * (3 / 4 + Real.sqrt (1 - t)) =
        9 / 16 - Real.sqrt (1 - t) ^ 2 := by ring
    linarith
  have hs_lb : (3 : ℝ) / 2 ≤ 1 - t / 2 + Real.sqrt (1 - t) := by linarith
  have hs_pos : 0 < 1 - t / 2 + Real.sqrt (1 - t) := by linarith
  have hrat : (1 - t / 2 - Real.sqrt (1 - t)) * (1 - t / 2 + Real.sqrt (1 - t)) = t ^ 2 / 4 := by
    have h1 : (1 - t / 2 - Real.sqrt (1 - t)) * (1 - t / 2 + Real.sqrt (1 - t)) =
        (1 - t / 2) ^ 2 - Real.sqrt (1 - t) ^ 2 := by ring
    rw [h1, hsq]
    ring
  have hdiff_nn : 0 ≤ 1 - t / 2 - Real.sqrt (1 - t) := by
    by_contra h
    have hlt : 1 - t / 2 - Real.sqrt (1 - t) < 0 := not_le.mp h
    have hneg : (1 - t / 2 - Real.sqrt (1 - t)) * (1 - t / 2 + Real.sqrt (1 - t)) < 0 :=
      mul_neg_of_neg_of_pos hlt hs_pos
    have ht2 : 0 ≤ t ^ 2 := by rw [sq]; exact mul_nonneg ht ht
    linarith
  have hdiff_ub : 1 - t / 2 - Real.sqrt (1 - t) ≤ t ^ 2 / 6 := by
    have hmul : (1 - t / 2 - Real.sqrt (1 - t)) * (3 / 2) ≤
        (1 - t / 2 - Real.sqrt (1 - t)) * (1 - t / 2 + Real.sqrt (1 - t)) :=
      mul_le_mul_of_nonneg_left hs_lb hdiff_nn
    rw [hrat] at hmul
    linarith
  rw [abs_of_nonneg hdiff_nn]
  exact hdiff_ub

def positivePartPower (x δ : ℝ) := if 0 < x then x ^ δ else 0

theorem sphere_factor {c : ℝ} (hc : 0 < c) (σ δ : ℝ) :
    positivePartPower (c*σ - σ^2) δ =
      c ^ δ * positivePartPower σ δ * positivePartPower (1 - σ/c) δ := by
  have hinv : c * c⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hc)
  have hmul : c * (1 - σ / c) = c - σ := by
    rw [div_eq_mul_inv]
    calc
      c * (1 - σ * c⁻¹) = c - σ * (c * c⁻¹) := by ring
      _ = c - σ := by rw [hinv]; ring
  have hfac : c * σ - σ ^ 2 = c * σ * (1 - σ / c) := by
    rw [div_eq_mul_inv]
    calc
      c * σ - σ ^ 2 = c * σ - σ ^ 2 * (c * c⁻¹) := by rw [hinv]; ring
      _ = c * σ * (1 - σ * c⁻¹) := by ring
  by_cases hσ : 0 < σ
  · by_cases hσc : σ < c
    · have h1s_pos : 0 < 1 - σ / c := by
        by_contra h
        have hle : 1 - σ / c ≤ 0 := not_lt.mp h
        have hnp : c * (1 - σ / c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hle
        linarith
      have hlhs_pos : 0 < c * σ - σ ^ 2 := by
        have h1 : 0 < σ * (c - σ) := mul_pos hσ (by linarith)
        have h2 : c * σ - σ ^ 2 = σ * (c - σ) := by ring
        linarith
      simp only [positivePartPower, ite_eq_left hlhs_pos, ite_eq_left hσ, ite_eq_left h1s_pos]
      rw [hfac, Real.mul_rpow (mul_nonneg (le_of_lt hc) (le_of_lt hσ)) (le_of_lt h1s_pos),
        Real.mul_rpow (le_of_lt hc) (le_of_lt hσ)]
    · have hle_c : c ≤ σ := not_lt.mp hσc
      have h1s_le : 1 - σ / c ≤ 0 := by
        by_contra h
        have hlt : 0 < 1 - σ / c := not_le.mp h
        have hpos : 0 < c * (1 - σ / c) := mul_pos hc hlt
        linarith
      have hlhs_le : c * σ - σ ^ 2 ≤ 0 := by
        have h1 : σ * (c - σ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hσ) (by linarith)
        have h2 : c * σ - σ ^ 2 = σ * (c - σ) := by ring
        linarith
      simp only [positivePartPower, ite_eq_right (not_lt.mpr hlhs_le), ite_eq_right (not_lt.mpr h1s_le),
        mul_zero]
  · have hσ_le : σ ≤ 0 := not_lt.mp hσ
    have hlhs_le : c * σ - σ ^ 2 ≤ 0 := by
      have h1 : c * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hσ_le
      have h2 : 0 ≤ σ ^ 2 := sq_nonneg σ
      linarith
    simp only [positivePartPower, ite_eq_right (not_lt.mpr hlhs_le), ite_eq_right hσ, mul_zero, zero_mul]
end Stein
