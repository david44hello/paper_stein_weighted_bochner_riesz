-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform ComplexConjugate
namespace Stein

/-! ## Translated tensor bumps and their mass -/

variable {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {Y r : ℝ}

/-- Product of the values of φ at the scaled coordinate differences Y(u j − c j). -/
def packetBump (φ : ℝ → ℝ) (Y : ℝ) (c u : ι → ℝ) : ℝ :=
  ∏ j, φ (Y * (u j - c j))

theorem packetBump_nonneg (hφ : ∀ t, 0 ≤ φ t) (Y : ℝ) (c u : ι → ℝ) :
    0 ≤ packetBump φ Y c u := Finset.prod_nonneg fun _ _ => hφ _

theorem integrable_packetBump (hφ : Integrable φ) (hY : 0 < Y) (c : ι → ℝ) :
    Integrable (packetBump φ Y c) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun j t => φ (Y * (t - c j)))
    (fun j => ((integrable_comp_mul_left_iff φ hY.ne').2 hφ).comp_sub_right (c j))

theorem packetBump_support (hs : ∀ t, φ t ≠ 0 → |t| ≤ r / 2)
    (hY : 0 < Y) {c u : ι → ℝ} (hu : packetBump φ Y c u ≠ 0) (j : ι) :
    |u j - c j| ≤ r / (2 * Y) := by
  have h := hs _ (Finset.prod_ne_zero_iff.mp hu j (Finset.mem_univ j))
  rw [abs_mul, abs_of_pos hY] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem integral_packetBump (φ : ℝ → ℝ) (hY : 0 < Y) (c : ι → ℝ) :
    (∫ u, packetBump φ Y c u) = ((∫ t, φ t) / Y) ^ Fintype.card ι := by
  unfold packetBump
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
    (fun j t => φ (Y * (t - c j)))]
  simp_rw [integral_sub_right_eq_self (fun t => φ (Y * t)), Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hY), smul_eq_mul, Finset.prod_const, Finset.card_univ,
    div_eq_inv_mul]

/-- The interval on which the bump dominates one already contributes `r/2`. -/
theorem integral_ge_of_plateau (hφ : Integrable φ) (hφ₀ : ∀ t, 0 ≤ φ t)
    (hφ₁ : ∀ t, |t| ≤ r / 4 → 1 ≤ φ t) :
    r / 2 ≤ ∫ t, φ t := by
  let s := Icc (-(r / 4)) (r / 4)
  calc
    r / 2 ≤ volume.real s := by
      rw [Real.volume_real_Icc]
      exact le_max_of_le_left (by linarith)
    _ = ∫ t, s.indicator 1 t := (integral_indicator_one measurableSet_Icc).symm
    _ ≤ ∫ t, φ t := by
      refine integral_mono_of_nonneg (Eventually.of_forall
        (Set.indicator_nonneg fun _ _ => zero_le_one)) hφ ?_
      refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht]
        exact hφ₁ t (abs_le.mpr ht)
      · rw [Set.indicator_of_notMem ht]
        exact hφ₀ t

/-- Each translated bump has at least the volume of its inner box. -/
theorem integral_packetBump_lower (hφ : Integrable φ) (hφ₀ : ∀ t, 0 ≤ φ t)
    (hφ₁ : ∀ t, |t| ≤ r / 4 → 1 ≤ φ t) (hr : 0 ≤ r) (hY : 0 < Y) (c : ι → ℝ) :
    (r / (2 * Y)) ^ Fintype.card ι ≤ ∫ u, packetBump φ Y c u := by
  rw [integral_packetBump φ hY c, show r / (2 * Y) = r / 2 / Y by ring]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (integral_ge_of_plateau hφ hφ₀ hφ₁) hY.le) _

variable [DecidableEq ι]

/-- A vector supported in the distinguished spatial coordinate. -/
def packetAxis (k : ι) (t : ℝ) (j : ι) : ℝ := if j = k then t else 0

/-- The sum of the bumps in the tangential Fourier density. -/
def packetDensity (A : Finset ℝ) (φ : ℝ → ℝ) (k : ι) (h Y : ℝ) (u : ι → ℝ) : ℝ :=
  ∑ a ∈ A, packetBump φ Y (packetAxis k (h * a)) u

theorem packetDensity_eq (A : Finset ℝ) (φ : ℝ → ℝ) (k : ι) (h Y : ℝ) (u : ι → ℝ) :
    packetDensity A φ k h Y u =
      (∑ a ∈ A, φ (Y * (u k - h * a))) *
        ∏ j ∈ Finset.univ.erase k, φ (Y * u j) := by
  rw [packetDensity, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [packetBump, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · simp [packetAxis]
  · exact Finset.prod_congr rfl fun j hj => by
      simp [packetAxis, (Finset.mem_erase.mp hj).1]

end Stein
