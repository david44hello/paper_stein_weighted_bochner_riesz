-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.KernelModel
public import Stein.Bumps
public import Stein.Profiles
public import Stein.Comparison
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff

structure Window where
  χ : ℝ → ℝ
  z : ℝ
  κ : ℝ
  C : ℝ
  even : Function.Even χ
  center : χ 0 = 1
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ t, 0 ≤ χ t
  bounded : ∀ t, χ t ≤ 1
  inside : tsupport χ ⊆ Icc (-1) 1
  small : 0 < z
  upper : z ≤ 1/2
  lower : 0 < κ
  decayConst : 1 ≤ C
  positive : ∀ s, 0 ≤ kernelEta χ s
  peak : ∀ s, |s| ≤ z → κ ≤ kernelEta χ s
  decay : FourierDecay χ C

theorem window_exists : Nonempty Window := by
  obtain ⟨χ,z,k,C,he,hc,_,hs,hb,ht,hz,hz',hk,hC,hp,hq,_,hd⟩ := exists_even_fourier_bump
  exact ⟨⟨χ,z,k,C,he,hc,hs,fun t => (hb t).1,fun t => (hb t).2,ht,hz,hz',hk,hC,hp,hq,hd⟩⟩

theorem pulse_exists : ∃ ψ : ℝ → ℝ, Pulse ψ := by
  obtain ⟨ψ,hs,hp,ht,hi⟩ := exists_normalized_bump
  refine ⟨ψ,hs,ht,hp,?_⟩
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => not_ne_iff.mp fun h => hx (ht (subset_tsupport ψ h)))]

lemma Window.compact (w : Window) : HasCompactSupport w.χ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans w.inside)

lemma Window.integrable (w : Window) : Integrable w.χ :=
  w.smooth.continuous.integrable_of_hasCompactSupport w.compact

variable {d : ℕ} [NeZero d] {m : Space (d+1) → ℝ} {δ γ : ℝ}

def Window.xrayConstant (w : Window) (d : ℕ) (μ : ℝ) :=
  4 * w.C * (2 / (|μ| * 1) + 1) * Real.sqrt (d + 1 : ℝ)

lemma Window.xray_pos (w : Window) (d : ℕ) {μ : ℝ} (hμ : μ ≠ 0) :
    0 < w.xrayConstant d μ := by
  have := zero_lt_one.trans_le w.decayConst
  unfold xrayConstant
  positivity

lemma Window.choose_bump (w : Window) (M : LocalModel m δ γ) :
    ∃ (z : ℝ) (b : Space d → ℝ), 0 < z ∧ z ≤ 1/2 ∧ z ≤ w.z ∧ 4*M.D*z ≤ w.z ∧
      PacketBump b z := by
  have hp := mul_pos (show (0:ℝ) < 4 by norm_num) (zero_lt_one.trans_le M.bound)
  let z := min w.z (w.z / (4*M.D))
  have hz : 0 < z := lt_min w.small (div_pos w.small hp)
  obtain ⟨b,hb⟩ := exists_packetBump (d := d) hz
  exact ⟨z,b,hz,(min_le_left _ _).trans w.upper,min_le_left _ _,
    (le_div_iff₀' hp).mp (min_le_right _ _),hb⟩

end Stein
