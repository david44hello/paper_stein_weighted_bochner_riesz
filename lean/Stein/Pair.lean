-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.WaveRegularity
public import Stein.Plancherel
public import Stein.Vertical
public import Stein.DomainModel
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff SchwartzMap

variable {d : ℕ} {T : ℝ}

theorem integrable_output {n : ℕ} {m : Space n → ℝ} {f : Space n → ℂ} {w : Space n → ℝ}
    (hm : Measurable m) (hb : ∀ ξ, 0 ≤ m ξ ∧ m ξ ≤ 1)
    (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) {W : ℝ} (hW : ∀ x, w x ≤ W) :
    Integrable (fun x => ‖multiplier m f x‖ ^ 2 * w x) := by
  let F := 𝓕 (hk.toSchwartzMap hs)
  have h₁ : Integrable (𝓕 f) := F.integrable
  have h₂ : MemLp (𝓕 f) 2 volume := F.memLp 2 (by norm_num) volume
  exact (fourierInv_mul_contraction h₁ h₂ hm hb).1.mul_bdd
    hw.aestronglyMeasurable (c := W) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp x)]
      exact hW x)

lemma output_ne_zero {n : ℕ} {m : Space n → ℝ} {f : Space n → ℂ} {w : Space n → ℝ}
    (h : 0 < output m f w) : f ≠ 0 ∧ w ≠ 0 := by
  constructor
  · rintro rfl
    have h0 : multiplier m (0 : Space n → ℂ) = 0 := by
      funext x
      simp [multiplier, Real.fourierInv_eq, Real.fourier_eq]
    simp [output, h0] at h
  · rintro rfl
    simp [output] at h

lemma slab_separation {f : Space (d+1) → ℂ} {w : Space (d+1) → ℝ} (hT : 0 < T)
    (hf : ∀ x, T/10 < |vert x| → f x = 0)
    (hw : ∀ x, w x ≠ 0 → |vert x - 10*T| ≤ T)
    (x : Space (d+1)) (hx : f x ≠ 0) (y : Space (d+1)) (hy : w y ≠ 0) :
    T ≤ ‖y - x‖ := by
  have hx' := abs_le.mp (le_of_not_gt (mt (hf x) hx))
  have hy' := abs_le.mp (hw y hy)
  have hdiff : T ≤ |vert y - vert x| :=
    le_trans (by linarith : T ≤ vert y - vert x) (le_abs_self _)
  exact hdiff.trans (PiLp.norm_apply_le (y-x) (Fin.last d))

end Stein
