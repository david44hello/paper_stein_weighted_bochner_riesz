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

theorem scale_bracket {C p κ R : ℝ} (hC : 1 < C) (hp : 1 ≤ p) (hκ : 1 ≤ κ)
    (j₀ : ℕ) (hR : κ * (C ^ (2 ^ j₀ : ℕ)) ^ p ≤ R) :
    ∃ j : ℕ, j₀ ≤ j ∧ κ * (C ^ (2 ^ j : ℕ)) ^ p ≤ R ∧
      R < κ * (C ^ (2 ^ j : ℕ)) ^ (2*p) := by
  classical
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * (C - 1) ≤ C ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (1 + (k : ℝ) * (C - 1)) * C ≤ C ^ k * C :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 0 ≤ (k : ℝ) * (C - 1) * (C - 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (by linarith)
      have h3 : (1 + (k : ℝ) * (C - 1)) * C =
          1 + ((k : ℝ) + 1) * (C - 1) + (k : ℝ) * (C - 1) * (C - 1) := by ring
      push_cast
      rw [pow_succ]
      linarith
  have hC_ge1 : ∀ k : ℕ, 1 ≤ C ^ k := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * (C - 1) :=
      mul_nonneg (Nat.cast_nonneg k) (by linarith)
    linarith [hbern k]
  have hC_mono : ∀ {a b : ℕ}, a ≤ b → C ^ a ≤ C ^ b := by
    intro a b hab
    rw [← Nat.add_sub_of_le hab, pow_add]
    have ha : 0 ≤ C ^ a := by linarith [hC_ge1 a]
    have hd : 1 ≤ C ^ (b - a) := hC_ge1 (b - a)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd ha
  have h2_mono : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [pow_succ]
      omega
  have h2pow : ∀ n : ℕ, n < 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      omega
  have hf_mono : ∀ {a b : ℕ}, a ≤ b →
      κ * (C ^ (2 ^ a : ℕ)) ^ p ≤ κ * (C ^ (2 ^ b : ℕ)) ^ p := by
    intro a b hab
    have h1 : C ^ (2 ^ a : ℕ) ≤ C ^ (2 ^ b : ℕ) := hC_mono (h2_mono hab)
    have h2 : (C ^ (2 ^ a : ℕ)) ^ p ≤ (C ^ (2 ^ b : ℕ)) ^ p :=
      Real.rpow_le_rpow (by linarith [hC_ge1 (2 ^ a)]) h1 (by linarith)
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  have hstep : ∀ j : ℕ, (C ^ (2 ^ (j + 1) : ℕ)) ^ p = (C ^ (2 ^ j : ℕ)) ^ (2 * p) := by
    intro j
    have hx : 0 ≤ C ^ (2 ^ j : ℕ) := by linarith [hC_ge1 (2 ^ j)]
    rw [pow_succ, pow_mul, ← Real.rpow_natCast (C ^ (2 ^ j : ℕ)) 2, ← Real.rpow_mul hx,
      show ((2 : ℕ) : ℝ) = 2 by norm_num]
  have hex : ∃ n : ℕ, R < κ * (C ^ (2 ^ n : ℕ)) ^ p := by
    obtain ⟨n, hn⟩ := exists_nat_gt (R / (C - 1))
    refine ⟨n, ?_⟩
    have hRn : R < (n : ℝ) * (C - 1) := by
      have h1 : (R / (C - 1)) * (C - 1) < (n : ℝ) * (C - 1) :=
        mul_lt_mul_of_pos_right hn (by linarith)
      have h2 : (R / (C - 1)) * (C - 1) = R := by
        rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ (ne_of_gt (by linarith : 0 < C - 1)), mul_one]
      linarith
    have hn2 : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt (h2pow n))
    have hRC : R < C ^ (2 ^ n : ℕ) := by
      have hmul : (n : ℝ) * (C - 1) ≤ ((2 ^ n : ℕ) : ℝ) * (C - 1) :=
        mul_le_mul_of_nonneg_right hn2 (by linarith)
      linarith [hbern (2 ^ n)]
    have hxp : C ^ (2 ^ n : ℕ) ≤ (C ^ (2 ^ n : ℕ)) ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hC_ge1 (2 ^ n)) hp
    have hxp0 : 0 ≤ (C ^ (2 ^ n : ℕ)) ^ p := by linarith [hC_ge1 (2 ^ n), hxp]
    have hκx : (C ^ (2 ^ n : ℕ)) ^ p ≤ κ * (C ^ (2 ^ n : ℕ)) ^ p := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hκ hxp0
    linarith
  let m := Nat.find hex
  have hm_spec : R < κ * (C ^ (2 ^ m : ℕ)) ^ p := Nat.find_spec hex
  have hm_gt : j₀ < m := by
    by_contra hlt
    have hle : m ≤ j₀ := by omega
    have hfm : κ * (C ^ (2 ^ m : ℕ)) ^ p ≤ κ * (C ^ (2 ^ j₀ : ℕ)) ^ p := hf_mono hle
    linarith
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · have hlt : m - 1 < m := by omega
    have hnot : ¬ (R < κ * (C ^ (2 ^ (m - 1) : ℕ)) ^ p) := Nat.find_min hex hlt
    exact not_lt.mp hnot
  · have hm_eq : m - 1 + 1 = m := by omega
    rw [← hstep (m - 1), hm_eq]
    exact hm_spec

theorem scale_power {H p κ R b : ℝ} (hH : 1 ≤ H) (hp : 1 ≤ p) (hκ : 1 ≤ κ)
    (hR : 0 < R) (hub : R ≤ κ * H ^ p) (hb : 0 < b) (hb' : b ≤ 1) :
    R ^ (b / p) ≤ κ * H ^ b := by
  have hH0 : 0 ≤ H := by linarith
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hbp0 : 0 ≤ b / p := div_nonneg (le_of_lt hb) (le_of_lt hp0)
  have hbp1 : b / p ≤ 1 := by
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ (ne_of_gt hp0)]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (le_of_lt hp0))
  have hHp0 : 0 ≤ H ^ p := Real.rpow_nonneg hH0 p
  have hHb0 : 0 ≤ H ^ b := Real.rpow_nonneg hH0 b
  have hκ_le : κ ^ (b / p) ≤ κ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hκ hbp1
  have hp_mul : p * (b / p) = b := by
    have hpne : p ≠ 0 := ne_of_gt hp0
    rw [div_eq_mul_inv]
    calc p * (b * p⁻¹) = b * (p * p⁻¹) := by ring
      _ = b * 1 := by rw [mul_inv_cancel₀ hpne]
      _ = b := by ring
  calc R ^ (b / p)
      ≤ (κ * H ^ p) ^ (b / p) := Real.rpow_le_rpow (le_of_lt hR) hub hbp0
    _ = κ ^ (b / p) * (H ^ p) ^ (b / p) := Real.mul_rpow hκ0 hHp0
    _ = κ ^ (b / p) * H ^ (p * (b / p)) := by rw [← Real.rpow_mul hH0]
    _ = κ ^ (b / p) * H ^ b := by rw [hp_mul]
    _ ≤ κ * H ^ b := mul_le_mul_of_nonneg_right hκ_le hHb0
end Stein
