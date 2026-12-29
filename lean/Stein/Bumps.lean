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

open scoped ContDiff Convolution ComplexConjugate SchwartzMap Pointwise

/-- A smooth even probability density with a prescribed support radius. -/
theorem exists_normalized_bump_of_pos (r : ℝ) (hr : 0 < r) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 ≤ ψ t) ∧ Function.Even ψ ∧
      tsupport ψ = Icc (-r) r ∧ (∫ t, ψ t) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.nonneg_normed, b.normed_neg,
    ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc, zero_sub, zero_add]

/-- A nonnegative smooth bump of integral one supported in the unit interval about zero. -/
theorem exists_normalized_bump :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 ≤ ψ t) ∧
      tsupport ψ ⊆ Icc (-1) 1 ∧ (∫ t, ψ t) = 1 := by
  obtain ⟨ψ, hs, hn, _, ht, hi⟩ := exists_normalized_bump_of_pos 1 one_pos
  exact ⟨ψ, hs, hn, ht.subset, hi⟩

private lemma conj_fourier_of_even {f : ℝ → ℝ} (he : Function.Even f) (ξ : ℝ) :
    conj (𝓕 (fun x => (f x : ℂ)) ξ) = 𝓕 (fun x => (f x : ℂ)) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  simp [smul_eq_mul, ← Complex.exp_conj, he _, mul_neg, neg_mul, map_ofNat]

/-- For a real even function, convolution with itself gives a squared Fourier modulus. -/
private lemma fourier_self_convolution_div {f : ℝ → ℝ} (hf : Integrable f)
    (he : Function.Even f) (d ξ : ℝ) :
    𝓕 (fun x => (((f ⋆ f) x / d : ℝ) : ℂ)) ξ =
      ((‖𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2 / d : ℝ) : ℂ) := by
  let F := fun x => (f x : ℂ)
  have hF : Integrable F := hf.ofReal
  have hconv : (fun x => ((f ⋆ f) x : ℂ)) = F ⋆[ContinuousLinearMap.mul ℂ ℂ] F := by
    funext x
    change ((∫ t, f t * f (x - t) : ℝ) : ℂ) = ∫ t, (f t : ℂ) * (f (x - t) : ℂ)
    simp only [← integral_complex_ofReal, Complex.ofReal_mul]
  have hdiv : 𝓕 (fun x => (((f ⋆ f) x / d : ℝ) : ℂ)) ξ =
      𝓕 (fun x => ((f ⋆ f) x : ℂ)) ξ / (d : ℂ) := by
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, Complex.ofReal_div,
      ← mul_div_assoc, integral_div]
  rw [hdiv, hconv, Real.fourier_mul_convolution_eq hF hF, Complex.ofReal_div,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, conj_fourier_of_even he]

private lemma schwartz_decay_bound (g : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, ‖g x‖ ≤ C * (1 + |x|)⁻¹ ^ k := by
  let m : ℕ × ℕ := (k, 0)
  let B := 2 ^ k * (Finset.Iic m).sup (fun i => SchwartzMap.seminorm ℝ i.1 i.2) g
  refine ⟨max 1 B, le_max_left _ _, fun x => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  apply le_trans _ (le_max_right _ _)
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := m) (k := k) (n := 0)
      le_rfl le_rfl g x

private lemma lower_bound_near_zero {g : ℝ → ℝ} (hg : Continuous g) (h0 : 0 < g 0) :
    ∃ z κ : ℝ, 0 < z ∧ z ≤ 1 / 2 ∧ 0 < κ ∧ ∀ x, |x| ≤ z → κ ≤ g x := by
  have h : {x | g 0 / 2 < g x} ∈ 𝓝 (0 : ℝ) :=
    hg.continuousAt (lt_mem_nhds (half_lt_self h0))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨min r (1 / 2), g 0 / 2, lt_min hr (by norm_num), min_le_right _ _,
    half_pos h0, fun x hx => le_of_lt (hball ?_)⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact hx.trans (min_le_left _ _)

private lemma support_self_convolution_div {f : ℝ → ℝ}
    (ht : tsupport f ⊆ Icc (-(1 / 2)) (1 / 2)) (d : ℝ) :
    tsupport (fun x => (f ⋆ f) x / d) ⊆ Icc (-1) 1 := by
  apply closure_minimal _ isClosed_Icc
  rw [Function.support_div]
  refine (inter_subset_left.trans (support_convolution_subset _)).trans ?_
  rintro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
  obtain ⟨ha₁, ha₂⟩ := ht (subset_closure ha)
  obtain ⟨hb₁, hb₂⟩ := ht (subset_closure hb)
  exact ⟨by linarith, by linarith⟩

/-- Bound the convolution square by the squared L² norm using translation invariance. -/
private lemma self_convolution_le_integral_sq {f : ℝ → ℝ} (hc : Continuous f)
    (ht : HasCompactSupport f) (hsq : Integrable (fun t => f t ^ 2)) (x : ℝ) :
    (f ⋆ f) x ≤ ∫ t, f t ^ 2 := by
  have hi : Integrable f := hc.integrable_of_hasCompactSupport ht
  have hx : Integrable (fun t => f t * f (x - t)) :=
    ht.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hi.locallyIntegrable hc x
  calc
    (f ⋆ f) x = ∫ t, f t * f (x - t) := rfl
    _ ≤ ∫ t, (f t ^ 2 + f (x - t) ^ 2) / 2 := by
      apply integral_mono hx ((hsq.add (hsq.comp_sub_left x)).div_const _)
      intro t
      dsimp
      nlinarith [sq_nonneg (f t - f (x - t))]
    _ = ∫ t, f t ^ 2 := by
      rw [integral_div, integral_add hsq (hsq.comp_sub_left x),
        integral_sub_left_eq_self (fun t => f t ^ 2) volume x]
      ring

private lemma integral_sq_pos {f : ℝ → ℝ} (hc : Continuous f)
    (hsq : Integrable (fun t => f t ^ 2)) (hi : (∫ t, f t) = 1) :
    0 < ∫ t, f t ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hz
    simp [hz] at hi
  exact integral_pos_of_integrable_nonneg_ne_zero (hc.pow 2) hsq (fun t => sq_nonneg _)
    (pow_ne_zero 2 hx)

private lemma even_fourier {F : ℝ → ℂ} (he : Function.Even F) : Function.Even (𝓕 F) := by
  intro ξ
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  simp_rw [he _]

private lemma fourier_regular {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ)
    (ht : HasCompactSupport χ) :
    Continuous (𝓕 (fun x => (χ x : ℂ))) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ ξ, ‖𝓕 (fun x => (χ x : ℂ)) ξ‖ ≤ C * (1 + |ξ|)⁻¹ ^ 2 := by
  have hcs : HasCompactSupport (fun x => (χ x : ℂ)) :=
    ht.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hsm : ContDiff ℝ ∞ (fun x => (χ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hs
  let g := 𝓕 (hcs.toSchwartzMap hsm)
  exact ⟨g.continuous, schwartz_decay_bound g 2⟩

/-- The even bump and its Fourier bounds, with the convolution normalized to equal one
at the origin. Both the bump and its Fourier transform are even. -/
theorem exists_even_fourier_bump :
    ∃ (χ : ℝ → ℝ) (z κ C : ℝ),
      Function.Even χ ∧ χ 0 = 1 ∧ Function.Even (𝓕 (fun x => (χ x : ℂ))) ∧
      ContDiff ℝ ∞ χ ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      tsupport χ ⊆ Icc (-1) 1 ∧
      0 < z ∧ z ≤ 1 / 2 ∧ 0 < κ ∧ 1 ≤ C ∧
      (∀ ξ, 0 ≤ (𝓕 (fun x => (χ x : ℂ)) ξ).re) ∧
      (∀ ξ, |ξ| ≤ z → κ ≤ (𝓕 (fun x => (χ x : ℂ)) ξ).re) ∧
      (∀ ξ, (𝓕 (fun x => (χ x : ℂ)) ξ).im = 0) ∧
      (∀ ξ, ‖𝓕 (fun x => (χ x : ℂ)) ξ‖ ≤ C * (1 + |ξ|)⁻¹ ^ 2) := by
  obtain ⟨ψ, hs, hn, he, ht, hi⟩ := exists_normalized_bump_of_pos (1 / 2) (by norm_num)
  have hc : HasCompactSupport ψ := by
    rw [HasCompactSupport, ht]
    exact isCompact_Icc
  have hiψ : Integrable ψ := hs.continuous.integrable_of_hasCompactSupport hc
  have hsq : Integrable (fun t => ψ t ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hs.continuous.pow 2
    · exact hc.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  let d := ∫ t, ψ t ^ 2
  have hd : 0 < d := integral_sq_pos hs.continuous hsq hi
  let χ := fun x => (ψ ⋆ ψ) x / d
  have hχs : ContDiff ℝ ∞ χ :=
    (hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hiψ.locallyIntegrable hs).div_const d
  have hχt : tsupport χ ⊆ Icc (-1) 1 := support_self_convolution_div ht.subset d
  have hχe : Function.Even χ := by
    intro x
    have hae : ∀ᵐ t, ψ (-t) = ψ t := Eventually.of_forall he
    exact congrArg (· / d) (convolution_neg_of_neg_eq _ hae hae)
  have hχ0 : χ 0 = 1 := by
    change (∫ t, ψ t * ψ (0 - t)) / d = 1
    simp only [zero_sub, he _, ← pow_two]
    exact div_self hd.ne'
  have hχb (x : ℝ) : 0 ≤ χ x ∧ χ x ≤ 1 := by
    refine ⟨div_nonneg ?_ hd.le, (div_le_one hd).mpr ?_⟩
    · exact integral_nonneg (fun t => mul_nonneg (hn t) (hn (x - t)))
    · exact self_convolution_le_integral_sq hs.continuous hc hsq x
  let F := 𝓕 (fun x => (χ x : ℂ))
  have hF (ξ : ℝ) : F ξ = ((‖𝓕 (fun x => (ψ x : ℂ)) ξ‖ ^ 2 / d : ℝ) : ℂ) :=
    fourier_self_convolution_div hiψ he d ξ
  have hF0 : 0 < (F 0).re := by
    have hψ0 : 𝓕 (fun x => (ψ x : ℂ)) 0 = 1 := by
      simp [Real.fourier_real_eq_integral_exp_smul, integral_complex_ofReal, hi]
    rw [hF, hψ0, Complex.ofReal_re, norm_one, one_pow]
    exact div_pos one_pos hd
  obtain ⟨hcont, C, hC, hdec⟩ := fourier_regular hχs
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hχt)
  obtain ⟨z, κ, hz, hz', hκ, hlow⟩ :=
    lower_bound_near_zero (Complex.continuous_re.comp hcont) hF0
  refine ⟨χ, z, κ, C, hχe, hχ0, even_fourier ?_, hχs, hχb, hχt, hz, hz', hκ, hC,
    ?_, hlow, ?_, hdec⟩
  · exact fun x => congrArg Complex.ofReal (hχe x)
  · intro ξ
    change 0 ≤ (F ξ).re
    rw [hF, Complex.ofReal_re]
    exact div_nonneg (sq_nonneg _) hd.le
  · intro ξ
    change (F ξ).im = 0
    rw [hF, Complex.ofReal_im]

/-- A smooth unit-scale cutoff with nonnegative real Fourier transform, uniformly positive
near zero and bounded by an inverse square at infinity. -/
theorem exists_fourier_bump :
    ∃ (χ : ℝ → ℝ) (z κ C : ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      tsupport χ ⊆ Icc (-1) 1 ∧
      0 < z ∧ z ≤ 1 / 2 ∧ 0 < κ ∧ 1 ≤ C ∧
      (∀ ξ, 0 ≤ (𝓕 (fun x => (χ x : ℂ)) ξ).re) ∧
      (∀ ξ, |ξ| ≤ z → κ ≤ (𝓕 (fun x => (χ x : ℂ)) ξ).re) ∧
      (∀ ξ, (𝓕 (fun x => (χ x : ℂ)) ξ).im = 0) ∧
      (∀ ξ, ‖𝓕 (fun x => (χ x : ℂ)) ξ‖ ≤ C * (1 + |ξ|)⁻¹ ^ 2) := by
  obtain ⟨χ, z, κ, C, _, _, _, h⟩ := exists_even_fourier_bump
  exact ⟨χ, z, κ, C, h⟩

end Stein
