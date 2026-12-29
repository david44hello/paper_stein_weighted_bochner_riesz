-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Laplace
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

theorem amplitude_bounds (ψ : ℝ → ℝ) (hc : Continuous ψ) (hp : ∀ u, 0 ≤ ψ u)
    (hn : ∫ u in Icc (-1 : ℝ) 1, ψ u = 1)
    {δ T t : ℝ} (hδ : 0 ≤ δ) (hT : 1 ≤ T) (ht : |t| ≤ T) :
    (11.1*T) ^ (-δ-1) ≤ amplitude ψ δ T t ∧ amplitude ψ δ T t ≤ (8.9*T) ^ (-δ-1) := by
  have h89 : (8.9 : ℝ) = 89 / 10 := by norm_num
  have h111 : (11.1 : ℝ) = 111 / 10 := by norm_num
  have h89T_pos : 0 < 8.9 * T := by rw [h89]; linarith
  have h111T_pos : 0 < 11.1 * T := by rw [h111]; linarith
  have hδ1_nonneg : 0 ≤ δ + 1 := by linarith
  have h89_pow_pos : 0 < (8.9 * T) ^ (δ + 1) := Real.rpow_pos_of_pos h89T_pos (δ + 1)
  have h111_pow_pos : 0 < (11.1 * T) ^ (δ + 1) := Real.rpow_pos_of_pos h111T_pos (δ + 1)
  have ht_bounds : -T ≤ t ∧ t ≤ T := abs_le.mp ht
  have hfreq_bounds : ∀ u ∈ Icc (-1 : ℝ) 1,
      8.9 * T ≤ frequency T t u ∧ frequency T t u ≤ 11.1 * T := by
    intro u hu
    have hTu_lo : -(T / 10) ≤ T / 10 * u := by
      have := mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ T / 10 by linarith)
      linarith
    have hTu_hi : T / 10 * u ≤ T / 10 := by
      have := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ T / 10 by linarith)
      linarith
    unfold frequency
    rw [h89, h111]
    constructor <;> linarith [ht_bounds.1, ht_bounds.2]
  have hfreq_pos : ∀ u ∈ Icc (-1 : ℝ) 1, 0 < frequency T t u := fun u hu =>
    lt_of_lt_of_le h89T_pos (hfreq_bounds u hu).1
  have hfreq_cont : Continuous (fun u => frequency T t u) := by
    unfold frequency
    exact continuous_const.sub (continuous_const.mul continuous_id)
  have hpow_cont : ContinuousOn (fun u => (frequency T t u) ^ (δ + 1)) (Icc (-1 : ℝ) 1) :=
    hfreq_cont.continuousOn.rpow_const (fun u hu => Or.inl (ne_of_gt (hfreq_pos u hu)))
  have hamp_cont : ContinuousOn (fun u => ψ u / (frequency T t u) ^ (δ + 1)) (Icc (-1 : ℝ) 1) :=
    hc.continuousOn.div hpow_cont
      (fun u hu => ne_of_gt (Real.rpow_pos_of_pos (hfreq_pos u hu) (δ + 1)))
  have hamp_int : IntegrableOn (fun u => ψ u / (frequency T t u) ^ (δ + 1)) (Icc (-1 : ℝ) 1) :=
    hamp_cont.integrableOn_Icc
  have hlo_int : IntegrableOn (fun u => (11.1 * T) ^ (-δ - 1) * ψ u) (Icc (-1 : ℝ) 1) :=
    (continuous_const.mul hc).continuousOn.integrableOn_Icc
  have hhi_int : IntegrableOn (fun u => (8.9 * T) ^ (-δ - 1) * ψ u) (Icc (-1 : ℝ) 1) :=
    (continuous_const.mul hc).continuousOn.integrableOn_Icc
  have hpow_lo_eq : (11.1 * T) ^ (-δ - 1) = ((11.1 * T) ^ (δ + 1))⁻¹ := by
    rw [show -δ - 1 = -(δ + 1) by ring, Real.rpow_neg h111T_pos.le (δ + 1)]
  have hpow_hi_eq : (8.9 * T) ^ (-δ - 1) = ((8.9 * T) ^ (δ + 1))⁻¹ := by
    rw [show -δ - 1 = -(δ + 1) by ring, Real.rpow_neg h89T_pos.le (δ + 1)]
  constructor
  · have hmono : ∫ u in Icc (-1 : ℝ) 1, (11.1 * T) ^ (-δ - 1) * ψ u ≤
        ∫ u in Icc (-1 : ℝ) 1, ψ u / (frequency T t u) ^ (δ + 1) := by
      apply setIntegral_mono_on hlo_int hamp_int measurableSet_Icc
      intro u hu
      have hfp : 0 < (frequency T t u) ^ (δ + 1) :=
        Real.rpow_pos_of_pos (hfreq_pos u hu) (δ + 1)
      have hle : (frequency T t u) ^ (δ + 1) ≤ (11.1 * T) ^ (δ + 1) :=
        Real.rpow_le_rpow (hfreq_pos u hu).le (hfreq_bounds u hu).2 hδ1_nonneg
      rw [hpow_lo_eq, le_div_iff₀ hfp,
        show ((11.1 * T) ^ (δ + 1))⁻¹ * ψ u * (frequency T t u) ^ (δ + 1) =
          ψ u * (frequency T t u) ^ (δ + 1) / (11.1 * T) ^ (δ + 1) by rw [div_eq_mul_inv]; ring,
        div_le_iff₀ h111_pow_pos]
      exact mul_le_mul_of_nonneg_left hle (hp u)
    rw [integral_const_mul, hn, mul_one] at hmono
    exact hmono
  · have hmono : ∫ u in Icc (-1 : ℝ) 1, ψ u / (frequency T t u) ^ (δ + 1) ≤
        ∫ u in Icc (-1 : ℝ) 1, (8.9 * T) ^ (-δ - 1) * ψ u := by
      apply setIntegral_mono_on hamp_int hhi_int measurableSet_Icc
      intro u hu
      have hfp : 0 < (frequency T t u) ^ (δ + 1) :=
        Real.rpow_pos_of_pos (hfreq_pos u hu) (δ + 1)
      have hle : (8.9 * T) ^ (δ + 1) ≤ (frequency T t u) ^ (δ + 1) :=
        Real.rpow_le_rpow h89T_pos.le (hfreq_bounds u hu).1 hδ1_nonneg
      rw [hpow_hi_eq, div_le_iff₀ hfp,
        show ((8.9 * T) ^ (δ + 1))⁻¹ * ψ u * (frequency T t u) ^ (δ + 1) =
          ψ u * (frequency T t u) ^ (δ + 1) / (8.9 * T) ^ (δ + 1) by rw [div_eq_mul_inv]; ring,
        le_div_iff₀ h89_pow_pos]
      exact mul_le_mul_of_nonneg_left hle (hp u)
    rw [integral_const_mul, hn, mul_one] at hmono
    exact hmono
end Stein
