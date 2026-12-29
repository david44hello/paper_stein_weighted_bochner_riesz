-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Packet
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff SchwartzMap

variable {n : ℕ} {F G : Space n → ℂ}

/-- Moving the inverse Fourier integral onto a test function only requires L¹. -/
private theorem integral_fourierInv_smul (hF : Integrable F) (g : 𝓢(Space n, ℂ)) :
    (∫ x, 𝓕⁻ g x • F x) = ∫ x, g x • 𝓕⁻ F x := by
  have hflip : (-innerₗ (Space n)).flip = -innerₗ (Space n) := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (L := -innerₗ (Space n))
    Real.continuous_fourierChar continuous_inner.neg g.integrable hF
  rw [hflip] at h
  rw [SchwartzMap.fourierInv_coe]
  exact h

/-- The inverse transform defined by integration represents the L² inverse transform. -/
theorem fourierInv_toLp_ae_eq (hF : Integrable F) (hF₂ : MemLp F 2 volume) :
    ⇑(𝓕⁻ (hF₂.toLp F) : Lp (α := Space n) ℂ 2 volume) =ᵐ[volume] 𝓕⁻ F := by
  have hc : Continuous (𝓕⁻ F) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ (Space n))
      Real.continuous_fourierChar continuous_inner.neg hF
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hg'
  have hgc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg'.comp_left rfl
  have hgs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let φ := hgc.toSchwartzMap hgs
  calc
    _ = Lp.toTemperedDistribution (𝓕⁻ (hF₂.toLp F)) φ := by simp [φ]
    _ = Lp.toTemperedDistribution (hF₂.toLp F) (𝓕⁻ φ) := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply]
    _ = ∫ x, 𝓕⁻ φ x • F x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hF₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, φ x • 𝓕⁻ F x := integral_fourierInv_smul hF φ
    _ = _ := by simp [φ]

/-- Inverse Fourier integrals of integrable L² data are square integrable. -/
theorem memLp_fourierInv (hF : Integrable F) (hF₂ : MemLp F 2 volume) :
    MemLp (𝓕⁻ F) 2 volume :=
  MemLp.ae_eq (fourierInv_toLp_ae_eq hF hF₂) (Lp.memLp _)

/-- Parseval's identity for the inverse Fourier integrals of two L¹ ∩ L² functions. -/
theorem integral_inner_fourierInv_fourierInv (hF : Integrable F) (hF₂ : MemLp F 2 volume)
    (hG : Integrable G) (hG₂ : MemLp G 2 volume) :
    (∫ x, inner ℂ (𝓕⁻ F x) (𝓕⁻ G x)) = ∫ ξ, inner ℂ (F ξ) (G ξ) := by
  calc
    _ = inner ℂ (𝓕⁻ (hF₂.toLp F)) (𝓕⁻ (hG₂.toLp G)) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fourierInv_toLp_ae_eq hF hF₂, fourierInv_toLp_ae_eq hG hG₂] with x hx hy
      rw [hx, hy]
    _ = inner ℂ (hF₂.toLp F) (hG₂.toLp G) :=
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm.inner_map_map _ _
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hF₂.coeFn_toLp, hG₂.coeFn_toLp] with ξ hξ hξ'
      rw [hξ, hξ']

/-- Plancherel's identity for the inverse Fourier integral on any Euclidean space. -/
theorem integral_norm_sq_fourierInv (hF : Integrable F) (hF₂ : MemLp F 2 volume) :
    (∫ x, ‖𝓕⁻ F x‖ ^ 2) = ∫ ξ, ‖F ξ‖ ^ 2 := by
  apply Complex.ofRealLI.injective
  simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using
    integral_inner_fourierInv_fourierInv hF hF₂ hF hF₂

/-- The spatial energy in the inverse Plancherel identity is integrable. -/
theorem integrable_norm_sq_fourierInv (hF : Integrable F) (hF₂ : MemLp F 2 volume) :
    Integrable (fun x => ‖𝓕⁻ F x‖ ^ 2) :=
  (memLp_fourierInv hF hF₂).norm.integrable_sq

private theorem fourierInv_sub (hF : Integrable F) (hG : Integrable G) :
    𝓕⁻ (F - G) = 𝓕⁻ F - 𝓕⁻ G := by
  funext x
  simp only [Pi.sub_apply, Real.fourierInv_eq_fourier_neg, Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff _).mpr hF)
    ((Real.fourierIntegral_convergent_iff _).mpr hG)

variable {m : Space n → ℝ}

private theorem norm_symbol_mul_le (hm₁ : ∀ ξ, 0 ≤ m ξ ∧ m ξ ≤ 1) (ξ : Space n) (z : ℂ) :
    ‖(m ξ : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm₁ ξ).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm₁ ξ).2

private theorem memLp_symbol_mul {p : ENNReal} (hm : Measurable m)
    (hm₁ : ∀ ξ, 0 ≤ m ξ ∧ m ξ ≤ 1) (hF : MemLp F p volume) :
    MemLp (fun ξ => (m ξ : ℂ) * F ξ) p volume := by
  refine hF.of_le ?_ (Eventually.of_forall fun ξ => norm_symbol_mul_le hm₁ ξ (F ξ))
  exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
    hF.aestronglyMeasurable

private theorem integrable_symbol_mul (hm : Measurable m)
    (hm₁ : ∀ ξ, 0 ≤ m ξ ∧ m ξ ≤ 1) (hF : Integrable F) :
    Integrable (fun ξ => (m ξ : ℂ) * F ξ) :=
  memLp_one_iff_integrable.mp (memLp_symbol_mul hm hm₁ (memLp_one_iff_integrable.mpr hF))

/-- A measurable symbol with values in the unit interval contracts inverse Fourier
integrals in L². Both integrals are finite. -/
theorem fourierInv_mul_contraction (hF : Integrable F) (hF₂ : MemLp F 2 volume)
    (hm : Measurable m) (hm₁ : ∀ ξ, 0 ≤ m ξ ∧ m ξ ≤ 1) :
    Integrable (fun x => ‖𝓕⁻ (fun ξ => (m ξ : ℂ) * F ξ) x‖ ^ 2) ∧
    Integrable (fun x => ‖𝓕⁻ F x‖ ^ 2) ∧
    (∫ x, ‖𝓕⁻ (fun ξ => (m ξ : ℂ) * F ξ) x‖ ^ 2) ≤ ∫ x, ‖𝓕⁻ F x‖ ^ 2 := by
  have h₁ := integrable_symbol_mul hm hm₁ hF
  have h₂ := memLp_symbol_mul hm hm₁ hF₂
  refine ⟨integrable_norm_sq_fourierInv h₁ h₂, integrable_norm_sq_fourierInv hF hF₂, ?_⟩
  rw [integral_norm_sq_fourierInv h₁ h₂, integral_norm_sq_fourierInv hF hF₂]
  apply integral_mono h₂.norm.integrable_sq hF₂.norm.integrable_sq
  intro ξ
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_symbol_mul_le hm₁ ξ (F ξ)) 2

variable {f : Space n → ℂ}

/-- Compare the frequency data with the transform of the smooth spatial cutoff.
There is no need for the uncut inverse transform to be in L¹. -/
theorem cutoff_error (hF : Integrable F) (hF₂ : MemLp F 2 volume)
    (hm : Measurable m) (hm₁ : ∀ ξ, 0 ≤ m ξ ∧ m ξ ≤ 1)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖𝓕⁻ (fun ξ => (m ξ : ℂ) * F ξ) x - multiplier m f x‖ ^ 2) ∧
    Integrable (fun x => ‖𝓕⁻ F x - f x‖ ^ 2) ∧
    (∫ x, ‖𝓕⁻ (fun ξ => (m ξ : ℂ) * F ξ) x - multiplier m f x‖ ^ 2) ≤
      ∫ x, ‖𝓕⁻ F x - f x‖ ^ 2 := by
  let g := hc.toSchwartzMap hs
  have hg : Integrable (𝓕 f) := (𝓕 g).integrable
  have hg₂ : MemLp (𝓕 f) 2 volume := (𝓕 g).memLp 2 (by norm_num) volume
  have hsub : 𝓕⁻ (F - 𝓕 f) = 𝓕⁻ F - f := by
    rw [fourierInv_sub hF hg, hs.continuous.fourierInv_fourier_eq g.integrable hg]
  have hmsub : 𝓕⁻ (fun ξ => (m ξ : ℂ) * (F - 𝓕 f) ξ) =
      𝓕⁻ (fun ξ => (m ξ : ℂ) * F ξ) - multiplier m f := by
    simp only [Pi.sub_apply, mul_sub]
    exact fourierInv_sub (integrable_symbol_mul hm hm₁ hF) (integrable_symbol_mul hm hm₁ hg)
  have h := fourierInv_mul_contraction (hF.sub hg) (hF₂.sub hg₂) hm hm₁
  rw [hmsub, hsub] at h
  exact h

/-- The weighted cutoff loss is bounded by the weight bound times the unweighted
energy of the spatial error. -/
theorem weighted_cutoff_error {w : Space n → ℝ} {W : ℝ}
    (hF : Integrable F) (hF₂ : MemLp F 2 volume)
    (hm : Measurable m) (hm₁ : ∀ ξ, 0 ≤ m ξ ∧ m ξ ≤ 1)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x) (hwW : ∀ x, w x ≤ W) :
    Integrable (fun x => ‖𝓕⁻ (fun ξ => (m ξ : ℂ) * F ξ) x - multiplier m f x‖ ^ 2 * w x) ∧
    Integrable (fun x => ‖𝓕⁻ F x - f x‖ ^ 2) ∧
    (∫ x, ‖𝓕⁻ (fun ξ => (m ξ : ℂ) * F ξ) x - multiplier m f x‖ ^ 2 * w x) ≤
      W * ∫ x, ‖𝓕⁻ F x - f x‖ ^ 2 := by
  obtain ⟨hleft, hright, hle⟩ := cutoff_error hF hF₂ hm hm₁ hs hc
  have hweighted := hleft.mul_bdd hw.aestronglyMeasurable (c := W)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ x)]
      exact hwW x)
  refine ⟨hweighted, hright, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hle ((hw₀ 0).trans (hwW 0)))
  rw [mul_comm W, ← integral_mul_const]
  exact integral_mono hweighted (hleft.mul_const W) fun x =>
    mul_le_mul_of_nonneg_left (hwW x) (sq_nonneg _)

end Stein
