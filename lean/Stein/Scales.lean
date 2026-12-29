-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Model
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

/-- The common scale conditions used for the support, collision and error estimates. -/
structure Scales (d : ℕ) (D r γ z H h Y T : ℝ) : Prop where
  hH : 2 ≤ H
  hh : 0 < h
  hY : 0 < Y
  hT : 1 ≤ T
  small : 2*h ≤ r
  thin : h*H ≤ 1/4
  sep : h*Y = 2*H
  relation : h^2*T = H
  size : Y*H ≤ T
  radius : (d : ℝ)*Y^2 ≤ T^2
  phase : 4*D*T*h^(2+γ) ≤ z

variable {d : ℕ} {D r γ z H h Y T η u : ℝ}

lemma Scales.posH (q : Scales d D r γ z H h Y T) : 0 < H := by linarith [q.hH]
lemma Scales.posT (q : Scales d D r γ z H h Y T) : 0 < T := by linarith [q.hT]

lemma Scales.aspect (q : Scales d D r γ z H h Y T) : 2 * (T*h) = Y := by
  apply mul_right_cancel₀ q.hh.ne'
  linarith only [q.sep, q.relation]

lemma Scales.large (q : Scales d D r γ z H h Y T) : H ≤ T := by
  have h1 : h ≤ 1 := by nlinarith [q.thin,q.hH,q.hh]
  calc
    H = h^2*T := q.relation.symm
    _ ≤ 1*T := mul_le_mul_of_nonneg_right (by nlinarith [q.hh]) q.posT.le
    _ = T := one_mul _

lemma Scales.small_error (q : Scales d D r γ z H h Y T) :
    2*h + 1/T ≤ 2/H := by
  have h₁ : 2*h ≤ 1/H := (le_div_iff₀ q.posH).mpr (by linarith [q.thin])
  have h₂ := one_div_le_one_div_of_le q.posH q.large
  linarith [show (2:ℝ)/H = 1/H + 1/H by ring]

lemma scaled_time {p : ℝ} (hu : 0 < u) (hH : 0 < H) (hp : p = 1 + 2*η) :
    (u * H ^ (-η))^2 * ((u^2)⁻¹ * H ^ p) = H := by
  rw [mul_pow, ← Real.rpow_mul_natCast hH.le]
  push_cast
  calc
    _ = (u^2 * (u^2)⁻¹) * (H ^ (-η * 2) * H ^ p) := by ring
    _ = H := by
      rw [mul_inv_cancel₀ (by positivity), one_mul, ← Real.rpow_add hH,
        show -η*2+p = 1 by linarith, Real.rpow_one]

lemma phase_at_scale (hh : 0 < h) (ht : h^2*T = H) :
    4*D*T*h^(2+γ) = 4*D*H*h^γ := by
  rw [Real.rpow_add hh, Real.rpow_two, ← ht]
  ring

lemma scales_eventually (d : ℕ) (hD : 1 ≤ D) (hr : 0 < r)
    (hγ : 0 < γ) (hz : 0 < z) (hη : 1 ≤ η) (hu : 0 < u) (hu' : u ≤ 1/4)
    (hreg : η*γ = 2 ∨ (η = 1 ∧ γ = 1 ∧ 4*D*u ≤ z)) :
    ∀ᶠ H : ℝ in atTop,
      ∃ h Y : ℝ, Scales d D r γ z H h Y ((u^2)⁻¹ * H ^ (1+2*η)) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (d : ℝ),
    eventually_ge_atTop (1/r), eventually_ge_atTop (4*D/z)] with H hH hd hR hZ
  let h := u * H ^ (-η)
  let Y := 2*H/h
  let T := (u^2)⁻¹ * H ^ (1+2*η)
  have hH₀ : 0 < H := by linarith
  have hH₁ : 1 ≤ H := by linarith
  have hh : 0 < h := by unfold h; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hT : 0 < T := by unfold T; positivity
  have ht : h^2*T = H := scaled_time hu hH₀ rfl
  have hthin : h*H ≤ 1/4 := by
    have hb := Real.rpow_le_rpow_of_exponent_le hH₁ (show -η ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at hb
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hu.le) hH₀.le).trans
      (by rwa [mul_assoc, inv_mul_cancel₀ hH₀.ne', mul_one])
  have hsep : h*Y = 2*H := by unfold Y; field_simp
  have hsize : Y*H ≤ T := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
    rw [ht]
    calc
      h^2 * (Y*H) = (h*Y)*(h*H) := by ring
      _ ≤ 2*H*(1/4) := by rw [hsep]; gcongr
      _ ≤ H := by linarith
  have hlarge : H ≤ T := by
    have h1 : h ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show h^2 ≤ 1 by nlinarith) hT.le]
  refine ⟨h,Y,hH,hh,hY,hH₁.trans hlarge,?_,hthin,hsep,ht,hsize,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hH₀
    linarith [(div_le_iff₀ hr).mp hR]
  · calc
      (d:ℝ)*Y^2 ≤ H^2*Y^2 := by gcongr; nlinarith
      _ = (Y*H)^2 := by ring
      _ ≤ T^2 := by gcongr
  · rw [phase_at_scale hh ht]
    rcases hreg with hreg | ⟨rfl, rfl, hreg⟩
    · have hpow : h^γ ≤ H⁻¹ ^ 2 := by
        unfold h
        rw [Real.mul_rpow hu.le (by positivity), ← Real.rpow_mul hH₀.le, neg_mul, hreg,
          Real.rpow_neg hH₀.le, Real.rpow_two, inv_pow]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one hu.le (by linarith) hγ.le)
      have hD₀ : 0 ≤ D := by linarith
      calc
        4*D*H*h^γ ≤ 4*D*H*(H⁻¹ ^ 2) := by gcongr
        _ = 4*D/H := by field_simp
        _ ≤ z := (div_le_iff₀ hH₀).mpr (by linarith [(div_le_iff₀ hz).mp hZ])
    · rw [Real.rpow_one]
      unfold h
      rw [Real.rpow_neg_one]
      calc
        _ = 4*D*u := by field_simp
        _ ≤ z := hreg

end Stein
