-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Scales
public import Stein.Profiles
public import Stein.Plancherel
public import Stein.Inversion
public import Stein.WaveRegularity
public import Stein.Moment
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff

variable {d : ℕ}

/-- The pulse and the horizontal profile contribute independent dilation factors. -/
private lemma input_mass_scale {K P B A Y T : ℝ} (hK : 10 * P * B ≤ K)
    (hA : 0 ≤ A) (hY : 0 < Y) (hT : 0 < T) :
    10 / T * P * (A * B / Y ^ d) ≤ K * A * (1 / (Y ^ d * T)) := by
  calc
    _ = 10 * P * B * A * (1 / (Y ^ d * T)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by gcongr

/-- On the profile support the phase derivative contributes one power of Y,
just as differentiating the profile does. -/
private lemma input_moment_scale {K P B E A D R γ r H h Y T : ℝ}
    (s : Scales d D R γ r H h Y T)
    (hK : 10 * P * (2 * (d : ℝ) * (E + (22 * π * D) ^ 2 * B)) ≤ K)
    (hA : 0 ≤ A) :
    10 / T * P * (2 * (d : ℝ) * (Y ^ 2 * A * E / Y ^ d +
      (2 * π * (11 * T) * (D * (2 * h))) ^ 2 * (A * B / Y ^ d))) ≤
      Y ^ 2 * (K * A * (1 / (Y ^ d * T))) := by
  have he : 2 * π * (11 * T) * (D * (2 * h)) = 22 * π * D * Y := by
    rw [← s.aspect]
    ring
  rw [he]
  have hY := s.hY
  have hT := s.posT
  calc
    _ = Y ^ 2 * (10 * P * (2 * (d : ℝ) * (E + (22 * π * D) ^ 2 * B)) *
        A * (1 / (Y ^ d * T))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by gcongr

/-- The spatial cutoff gains a factor of H⁻² since Y * H ≤ T. -/
private lemma input_tail_scale {D R γ r H h Y T U : ℝ}
    (s : Scales d D R γ r H h Y T) (hU : 0 ≤ U) :
    1 / T ^ 2 * (Y ^ 2 * U) ≤ U / H ^ 2 := by
  have hT := s.posT
  have hH := s.posH
  have hY := s.hY
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = U * (Y * H) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) s.size 2) hU

variable [NeZero d] {m : Space (d+1) → ℝ} {γ δ z : ℝ}
    {b : Space d → ℝ} {ψ : ℝ → ℝ} {ρ : Space d → ℝ}

/-- Spatial truncation decreases the input mass. The contraction estimate reduces
the weighted output loss to the horizontal second moment of the uncut packet. -/
private lemma input_cutoff (M : LocalModel m δ γ) {g : Space d → ℝ} {T W : ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) (hψ : Pulse ψ) (hρ : Cutoff ρ)
    (hT : 0 < T) (hi : Integrable (fun x => ‖hor x‖ ^ 2 * ‖phys M.θ g ψ T x‖ ^ 2))
    {w : Space (d+1) → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x) (hwW : ∀ x, w x ≤ W) :
    let p := phys M.θ g ψ T
    let f := trunc p ρ T
    (∫ x, ‖f x‖ ^ 2) ≤ (∫ x, ‖p x‖ ^ 2) ∧
    Integrable (fun x => ‖freqOut m M.θ g ψ T x - multiplier m f x‖ ^ 2 * w x) ∧
    (∫ x, ‖freqOut m M.θ g ψ T x - multiplier m f x‖ ^ 2 * w x) ≤
      W * (1 / T ^ 2 * ∫ x, ‖hor x‖ ^ 2 * ‖p x‖ ^ 2) := by
  intro p f
  have hθ := M.regular.continuous
  have hf : ContDiff ℝ ∞ f := contDiff_trunc (contDiff_phys hθ hg hc hψ T) hρ T
  have hfc : HasCompactSupport f := hasCompactSupport_trunc (phys_eq_zero M.θ g hψ hT) hρ hT
  have hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hF := integrable_freq hθ hg hc hψ hT
  have hF₂ := memLp_freq hθ hg hc hψ hT
  have hp := integrable_norm_sq_fourierInv hF hF₂
  obtain ⟨hwint, hsub, hle⟩ := weighted_cutoff_error hF hF₂ M.symbol.measurable
    M.symbol.range hf hfc hw hw₀ hwW
  have he : 𝓕⁻ (freq M.θ g ψ T) = p := funext (fourierInv_freq_eq_phys hθ hg hc hψ hT)
  rw [he] at hp hsub hle
  refine ⟨integral_mono hf₂.norm.integrable_sq hp (fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_trunc_le p hρ T x) 2), hwint,
    hle.trans (mul_le_mul_of_nonneg_left ?_ ((hw₀ 0).trans (hwW 0)))⟩
  rw [← integral_const_mul]
  exact integral_mono hsub (hi.const_mul (1 / T ^ 2)) (norm_sub_trunc_sq_le p hρ hT)

/-- One scale-independent constant controls both the truncated input mass and
the weighted multiplier error, with a further gain of (C^k)⁻² in the error. -/
theorem input_mass_cutoff (M : LocalModel m δ γ) (hb : PacketBump b z)
    (hz : z ≤ 1/2) (hψ : Pulse ψ) (hρ : Cutoff ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {C c₀ : ℝ} {k : ℕ} (q : Configuration C c₀ k) {h Y T r : ℝ},
      Scales d M.D M.r γ r (C^k) h Y T → ∀ (w : Space (d+1) → ℝ),
      Continuous w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ (q.B.card:ℝ)^2) →
       let g := profile q.A b (EuclideanSpace.single (0 : Fin d) (1:ℝ)) h Y
       let f := trunc (phys M.θ g ψ T) ρ T
       let V := 1 / (Y^d * T)
       (∫ x, ‖f x‖^2) ≤ K * q.A.card * V ∧
       Integrable (fun x => ‖freqOut m M.θ g ψ T x - multiplier m f x‖^2 * w x) ∧
       (∫ x, ‖freqOut m M.θ g ψ T x - multiplier m f x‖^2 * w x) ≤
         (q.B.card:ℝ)^2 * (K * q.A.card * V / (C^k)^2) := by
  let P := ∫ t, ψ t ^ 2
  let B := ∫ u, b u ^ 2
  let E := ∫ u, ‖fderiv ℝ b u‖ ^ 2
  let mass := 10 * P * B
  let moment := 10 * P * (2 * (d : ℝ) * (E + (22 * π * M.D) ^ 2 * B))
  let K := max 1 (max mass moment)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hK₁ : mass ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : moment ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  intro C c₀ k q h Y T r s w hw hw₀ hwW g f V
  have hv : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single]
  have hg : ContDiff ℝ 1 g := hb.profile_smooth.of_le (by norm_num)
  have hc : HasCompactSupport g := hb.profile_compact s.hY
  have hp := (contDiff_phys M.regular.continuous hg.continuous hc hψ T).continuous
  have hi := integrable_moment_phys M.regular hg hc hψ s.posT hp
  obtain ⟨hmass, hint, herr⟩ := input_cutoff M hg.continuous hc hψ hρ s.posT hi hw hw₀ hwW
  -- Separation gives exact mass and derivative identities for the profile.
  have hsq : (∫ u, g u ^ 2) = q.A.card * B / Y ^ d :=
    hb.integral_profile_sq hz hv s.hh s.hY s.hH s.sep.ge q.sep
  refine ⟨hmass.trans ?_, hint, herr.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  · rw [integral_norm_sq_phys M.regular.continuous hg.continuous hc hψ s.posT hp, hsq]
    exact input_mass_scale hK₁ (Nat.cast_nonneg _) s.hY s.posT
  · have hslope : ∀ u ∈ tsupport g, ‖fderiv ℝ M.θ u‖ ≤ M.D * (2 * h) := by
      intro u hu
      have hu' := hb.profile_inside hz hv s.hh s.hY s.hH s.sep.ge q.boxA hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu'
      exact (M.slope u (hu'.trans s.small)).trans
        (mul_le_mul_of_nonneg_left hu' (zero_le_one.trans M.bound))
    have hder : (∫ u, ‖fderiv ℝ g u‖ ^ 2) = Y ^ 2 * q.A.card * E / Y ^ d :=
      hb.integral_fderiv_profile_sq hz hv s.hh s.hY s.hH s.sep.ge q.sep
    have hm := integral_moment_phys_le M.regular hg hc hψ s.posT hp hslope
    rw [hder, hsq] at hm
    have hY := s.hY
    have hT := s.posT
    have hV : 0 < V := by unfold V; positivity
    refine le_trans ?_ (input_tail_scale s (U := K * q.A.card * V) (by positivity))
    exact mul_le_mul_of_nonneg_left
      (hm.trans (input_moment_scale s hK₂ (Nat.cast_nonneg _))) (by positivity)

end Stein
