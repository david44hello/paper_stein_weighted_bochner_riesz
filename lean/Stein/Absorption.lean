-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Consequences
public import Stein.Scales
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {H A B L E α p δ V K J X c Z F b Y T h W a U : ℝ}

lemma exponent_slack (hH : 1 ≤ H) (hδ : 0 ≤ δ) (hp : 1 ≤ p) (ha : 2*p*δ < α)
    (hE : H^α * (L*A*B) ≤ E) (hL : 0 < L) (hA : 0 < A) (hB : 0 < B) :
    L*A*B ≤ E * H^(-2*p*δ) ∧ L*A*B ≤ E := by
  have hH' := zero_lt_one.trans_le hH
  have hpos : 0 ≤ 2*p*δ := by have := zero_lt_one.trans_le hp; positivity
  have hpow := Real.rpow_le_rpow_of_exponent_le hH ha.le
  constructor
  · rw [show (-2*p*δ) = -(2*p*δ) by ring, Real.rpow_neg hH'.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hH' _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans hE
  · exact (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hH (hpos.trans ha.le))).trans hE

/-- The two squared errors are absorbed at relative cost O(1/H).
The horizontal error is compared after using the order threshold. -/
lemma absorb_errors (hH : 0 < H) (hA : 0 < A) (hB : 0 < B) (hL : 0 < L)
    (hV : 0 < V) (hK : 0 < K) (hJ : 0 < J) (ha : 0 < a)
    (hW : 0 < W) (hpackA : A ≤ 3*H) (hpackB : B ≤ 3*H*L)
    (hE₁ : L*A*B ≤ E*W) (hE₂ : L*A*B ≤ E)
    (hZ : a * (E*W*V) ≤ 4*F + 4*(B^2 * (K*A*V/H^2)) + J*(A^2*L*B*W*V)/H^2)
    (hsmall : 2*(12*K + 3*J)/a ≤ H) (hconst : 8/a ≤ c) :
    0 < F ∧ W*E*V ≤ c*F := by
  have ht : 0 < E*W*V := mul_pos ((mul_pos (mul_pos hL hA) hB).trans_le hE₁) hV
  have h₁ : 4*(B^2 * (K*A*V/H^2)) ≤ 12*K * (E*W*V)/H := by
    calc
      _ = 4*K*V*(A*B)*B/H^2 := by ring
      _ ≤ 4*K*V*(A*B)*(3*H*L)/H^2 := by gcongr
      _ = 12*K*((L*A*B)*V)/H := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have h₂ : J*(A^2*L*B*W*V)/H^2 ≤ 3*J * (E*W*V)/H := by
    calc
      _ = J*(L*A*B)*W*V*A/H^2 := by ring
      _ ≤ J*(L*A*B)*W*V*(3*H)/H^2 := by gcongr
      _ = 3*J*((L*A*B)*W*V)/H := by field_simp
      _ ≤ _ := by gcongr
  have h₃ : (12*K + 3*J) * (E*W*V)/H ≤ a*(E*W*V)/2 := by
    rw [div_le_iff₀ hH]
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hsmall) ht.le
    linarith
  have h₄ : a*(E*W*V) ≤ 8*F := by
    simp only [add_mul, add_div] at h₃
    linarith only [hZ,h₁,h₂,h₃]
  have hF : 0 < F := by linarith [mul_pos ha ht]
  refine ⟨hF, ?_⟩
  rw [mul_comm W E]
  exact le_trans (b := 8/a * F) (by rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith)
    (mul_le_mul_of_nonneg_right hconst hF.le)

/-- Passage from physical time to the arithmetic power. -/
lemma time_power (hH : 0 < H) (hU : 0 < U) (hT : T = U * H ^ p) (δ : ℝ) :
    (T ^ (-δ)) ^ 2 = (U ^ (-δ)) ^ 2 * H ^ (-2*p*δ) := by
  rw [hT, Real.mul_rpow hU.le (by positivity), mul_pow, ← Real.rpow_mul hH.le,
    ← Real.rpow_mul_natCast hH.le]
  push_cast
  ring_nf

lemma vertical_power (hT : 0 < T) (δ : ℝ) :
    T ^ (-1-δ) = T ^ (-δ) / T := by
  rw [show (-1-δ) = -δ - 1 by ring, Real.rpow_sub_one hT.ne']

lemma laplace_power (hT : 0 < T) (δ : ℝ) :
    (11.1*T)^(-δ-1) = (11.1:ℝ)^(-δ-1) * (T^(-δ) / T) := by
  rw [Real.mul_rpow (by norm_num) hT.le, Real.rpow_sub_one hT.ne']

end Stein
