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
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein
open scoped ContDiff SchwartzMap

def frequency (T t u : ℝ) := 10*T + t - T/10*u

def amplitude (ψ : ℝ → ℝ) (δ T t : ℝ) :=
  ∫ u in Icc (-1 : ℝ) 1, ψ u / (frequency T t u) ^ (δ+1)

/-- The scalar in the positive-frequency boundary value of the Laplace transform. -/
def laplaceConst (δ : ℝ) : ℂ :=
  ↑(Real.Gamma (δ + 1) / (2 * π) ^ (δ + 1)) *
    Complex.exp (↑(π / 2 * (δ + 1)) * Complex.I)

theorem laplaceConst_ne_zero {δ : ℝ} (hδ : 0 ≤ δ) : laplaceConst δ ≠ 0 := by
  have hΓ : 0 < Real.Gamma (δ + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)

private lemma laplace_real {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) :
    (∫ x : ℝ in Ioi 0, x ^ δ * Real.exp (-(r * x))) =
      Real.Gamma (δ + 1) * r ^ (-(δ + 1)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < δ + 1 by linarith) hr
  rw [add_sub_cancel_right, one_div, ← Real.rpow_neg_eq_inv_rpow, mul_comm] at h
  exact h

private lemma laplace_integrable {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x ^ δ * Real.exp (-(r * x))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [laplace_real hδ hr]
  exact (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hr _)).ne'

private def laplaceKernel (δ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ↑(x ^ δ) * Complex.exp (-(z * x))

private lemma laplaceKernel_norm (δ : ℝ) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖laplaceKernel δ z x‖ = x ^ δ * Real.exp (-(z.re * x)) := by
  simp [laplaceKernel, Complex.norm_exp, Real.norm_of_nonneg (Real.rpow_nonneg hx.le δ)]

private lemma laplaceKernel_continuous {δ : ℝ} (hδ : 0 ≤ δ) (z : ℂ) :
    Continuous (laplaceKernel δ z) :=
  (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hδ)).mul
    (Complex.continuous_exp.comp (by fun_prop))

/-- On a smaller right half-plane the derivative gains one power of the variable,
which is integrable against the remaining exponential. -/
private lemma laplace_analytic {δ : ℝ} (hδ : 0 ≤ δ) :
    AnalyticOnNhd ℂ (fun z => ∫ x : ℝ in Ioi 0, laplaceKernel δ z x)
      {z : ℂ | 0 < z.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  obtain ⟨r, hr, hrz⟩ := exists_between (show 0 < z.re from hz)
  have hs : {w : ℂ | r < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hrz
  have hint : IntegrableOn (laplaceKernel δ z) (Ioi 0) := by
    refine (laplace_integrable hδ (show 0 < z.re from hz)).mono'
      (laplaceKernel_continuous hδ z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (laplaceKernel_norm δ z hx).le
  let D := fun (w : ℂ) (x : ℝ) => laplaceKernel δ w x * (-↑x : ℂ)
  have hd : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), ∀ w ∈ {w : ℂ | r < w.re},
      HasDerivAt (fun v => laplaceKernel δ v x) (D w x) w := by
    filter_upwards with x w _
    simpa [D, laplaceKernel, mul_assoc] using
      (((hasDerivAt_id' w).mul_const (x : ℂ)).neg.cexp.const_mul (↑(x ^ δ) : ℂ))
  have hb : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), ∀ w ∈ {w : ℂ | r < w.re},
      ‖D w x‖ ≤ x ^ (δ + 1) * Real.exp (-(r * x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
    change 0 < x at hx
    change r < w.re at hw
    dsimp [D]
    rw [norm_mul, laplaceKernel_norm δ w hx, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hx.le, Real.rpow_add_one hx.ne', mul_right_comm]
    gcongr
  have hm : AEStronglyMeasurable (D z) (volume.restrict (Ioi 0)) :=
    ((laplaceKernel_continuous hδ z).mul Complex.continuous_ofReal.neg).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := laplaceKernel δ) (F' := D)
    hs (.of_forall fun w => (laplaceKernel_continuous hδ w).aestronglyMeasurable)
    hint hm hb (laplace_integrable (by linarith : 0 ≤ δ + 1) hr) hd).2.differentiableAt.differentiableWithinAt

/-- Evaluation on the right half-plane by analytic continuation from positive reals. -/
theorem laplace_rpow {δ : ℝ} (hδ : 0 ≤ δ) {z : ℂ} (hz : 0 < z.re) :
    (∫ x : ℝ in Ioi 0, (↑(x ^ δ) : ℂ) * Complex.exp (-(z * x))) =
      ↑(Real.Gamma (δ + 1)) * z ^ (↑(-(δ + 1)) : ℂ) := by
  have hg : AnalyticOnNhd ℂ (fun w : ℂ =>
      ↑(Real.Gamma (δ + 1)) * w ^ (↑(-(δ + 1)) : ℂ)) {w | 0 < w.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
    intro w hw
    exact ((differentiableAt_id.cpow_const (Or.inl hw)).const_mul _).differentiableWithinAt
  refine (laplace_analytic hδ).eqOn_of_preconnected_of_frequently_eq hg
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_ hz
  have hlim : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (show 1 < r from hr).ne'
  apply hlim.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := zero_lt_one.trans hr
  dsimp only [laplaceKernel]
  rw [← Complex.ofReal_cpow hr'.le, ← Complex.ofReal_mul, ← laplace_real hδ hr',
    ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_exp]

/-- A nonzero dilation of the Fourier transform of the cutoff is Schwartz. -/
theorem laplace_fourier_schwartz (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ ⊆ Icc (-1 : ℝ) 1) {a : ℝ} (ha : a ≠ 0) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ x, f x = 𝓕 (fun u => (ψ u : ℂ)) (a * x) := by
  have hc : HasCompactSupport (fun u => (ψ u : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-1) 1) isCompact_Icc ?_
    intro x hx
    exact hs (by simpa [Function.mem_support] using hx)
  have hd : ContDiff ℝ ∞ (fun u => (ψ u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hψ
  let e := (LinearEquiv.smulOfNeZero ℝ ℝ a ha).toContinuousLinearEquiv
  exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 (hc.toSchwartzMap hd)), fun _ => rfl⟩

/-- Absolute convergence for the undamped integral, including nonintegral powers. -/
theorem laplace_integrand_integrable (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ ⊆ Icc (-1 : ℝ) 1)
    {δ a : ℝ} (hδ : 0 ≤ δ) (ha : a ≠ 0) (b : ℝ) :
    IntegrableOn (fun x : ℝ => (↑(x ^ δ) : ℂ) *
      Complex.exp (↑(2 * π * (b * x)) * Complex.I) *
      𝓕 (fun u => (ψ u : ℂ)) (a * x)) (Ioi 0) := by
  obtain ⟨f, hf⟩ := laplace_fourier_schwartz ψ hψ hs ha
  simp_rw [← hf]
  obtain ⟨n, hn⟩ := exists_nat_gt δ
  have hmajor : Integrable (fun x : ℝ => ‖f x‖ + ‖x‖ ^ n * ‖f x‖) :=
    f.integrable.norm.add (f.integrable_pow_mul volume n)
  refine hmajor.integrableOn.mono' ?_ ?_
  · have hc := Real.continuous_rpow_const hδ
    exact (((Complex.continuous_ofReal.comp hc).mul (by fun_prop)).mul
      f.continuous).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.norm_of_nonneg hx.le]
  rcases le_total x 1 with hx1 | hx1
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hx.le hx1 hδ)
  · refine le_add_of_nonneg_of_le (norm_nonneg _) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hn.le

private lemma laplace_damping_limit {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ in Ioi 0, (↑(Real.exp (-(ε * x))) : ℂ) * f x)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ in Ioi 0, f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (.of_forall fun ε => AEStronglyMeasurable.mul (by fun_prop) hf.aestronglyMeasurable)
    ?_ hf.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le hx.le)))
  · filter_upwards with x
    have hc : Continuous (fun ε : ℝ => (↑(Real.exp (-(ε * x))) : ℂ) * f x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private def laplacePoint (ε w : ℝ) : ℂ := ↑ε + ↑(2 * π * w) * (-Complex.I)

private lemma laplacePoint_re (ε w : ℝ) : (laplacePoint ε w).re = ε := by
  simp [laplacePoint]

private lemma laplacePoint_im (ε w : ℝ) : (laplacePoint ε w).im = -(2 * π * w) := by
  simp [laplacePoint]

private lemma laplacePoint_slitPlane (ε : ℝ) {w : ℝ} (hw : 0 < w) :
    laplacePoint ε w ∈ Complex.slitPlane := by
  right
  rw [laplacePoint_im]
  exact neg_ne_zero.mpr (by positivity)

private def laplaceValue (δ ε w : ℝ) : ℂ :=
  ↑(Real.Gamma (δ + 1)) * laplacePoint ε w ^ (↑(-(δ + 1)) : ℂ)

/-- At the boundary, factor out the positive real scale before taking the
principal logarithm of the remaining direction `-I`. -/
private lemma laplaceValue_zero (δ : ℝ) {w : ℝ} (hw : 0 < w) :
    laplaceValue δ 0 w = laplaceConst δ / ↑(w ^ (δ + 1)) := by
  have hphase : (-Complex.I) ^ (↑(-(δ + 1)) : ℂ) =
      Complex.exp (↑(π / 2 * (δ + 1)) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
    congr 1
    push_cast
    ring
  unfold laplaceValue laplacePoint laplaceConst
  rw [Complex.ofReal_zero, zero_add, Complex.ofReal_mul_cpow (by positivity),
    hphase, ← Complex.ofReal_cpow (by positivity), Real.rpow_neg (by positivity),
    Real.mul_rpow (by positivity) hw.le, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_div, mul_inv_rev]
  simp only [div_eq_mul_inv]
  ring

private lemma laplace_frequency_lower {T t u : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T)
    (hu : u ∈ Icc (-1 : ℝ) 1) : 1 ≤ frequency T t u := by
  unfold frequency
  have hTu := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ T / 10 by linarith)
  linarith [(abs_le.mp ht).1]

private lemma laplaceValue_bound {δ w : ℝ} (hδ : 0 ≤ δ) (hw : 1 ≤ w) (ε : ℝ) :
    ‖laplaceValue δ ε w‖ ≤ ‖(Real.Gamma (δ + 1) : ℂ)‖ := by
  have hm : 1 ≤ ‖laplacePoint ε w‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [laplacePoint_im, abs_neg]
    refine le_trans ?_ (le_abs_self _)
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hw
  unfold laplaceValue
  rw [norm_mul, Complex.norm_cpow_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hm
    (by linarith))

private lemma laplace_amplitude_limit (ψ : ℝ → ℝ) (hc : Continuous ψ)
    {δ T t : ℝ} (hδ : 0 ≤ δ) (hT : 1 ≤ T) (ht : |t| ≤ T) :
    Tendsto (fun ε : ℝ => ∫ u in Icc (-1 : ℝ) 1,
      laplaceValue δ ε (frequency T t u) * (ψ u : ℂ))
      (𝓝[>] 0) (𝓝 (laplaceConst δ * ↑(amplitude ψ δ T t))) := by
  have hpos : ∀ u ∈ Icc (-1 : ℝ) 1, 0 < frequency T t u :=
    fun _ hu => zero_lt_one.trans_le (laplace_frequency_lower hT ht hu)
  have heq : (∫ u in Icc (-1 : ℝ) 1, laplaceValue δ 0 (frequency T t u) * (ψ u : ℂ)) =
      laplaceConst δ * ↑(amplitude ψ δ T t) := by
    rw [amplitude, ← integral_complex_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    rw [laplaceValue_zero δ (hpos u hu), Complex.ofReal_div]
    ring
  rw [← heq]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => ‖(Real.Gamma (δ + 1) : ℂ)‖ * ‖(ψ u : ℂ)‖) ?_ ?_ ?_ ?_
  · refine .of_forall fun ε => ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    have hp : Continuous (fun u => laplacePoint ε (frequency T t u)) := by
      unfold laplacePoint frequency
      fun_prop
    exact (continuousOn_const.mul (hp.continuousOn.cpow_const
      (fun u hu => laplacePoint_slitPlane ε (hpos u hu)))).mul
        (Complex.continuous_ofReal.comp hc).continuousOn
  · filter_upwards with ε
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (laplaceValue_bound hδ (laplace_frequency_lower hT ht hu) ε) (norm_nonneg _)
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp hc).norm).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hp : Continuous (fun ε => laplacePoint ε (frequency T t u)) := by
      unfold laplacePoint
      fun_prop
    exact ((tendsto_const_nhds.mul
      ((hp.tendsto 0).cpow tendsto_const_nhds (laplacePoint_slitPlane 0 (hpos u hu)))).mul
        tendsto_const_nhds).mono_left nhdsWithin_le_nhds

/-- Expand the actual Fourier transform and combine its phase with both the
oscillation and the damping. -/
private lemma laplace_expand (ψ : ℝ → ℝ) (hs : Function.support ψ ⊆ Icc (-1 : ℝ) 1)
    (δ T t ε x : ℝ) :
    (↑(Real.exp (-(ε * x))) : ℂ) * ((↑(x ^ δ) : ℂ) *
      Complex.exp (↑(2 * π * ((10*T + t) * x)) * Complex.I) *
      𝓕 (fun u => (ψ u : ℂ)) (T/10 * x)) =
    ∫ u in Icc (-1 : ℝ) 1, laplaceKernel δ (laplacePoint ε (frequency T t u)) x *
      (ψ u : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, ← integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [smul_eq_mul, Complex.ofReal_exp]
    have he : Complex.exp (↑(-(ε * x))) *
        (Complex.exp (↑(2 * π * ((10*T + t) * x)) * Complex.I) *
        Complex.exp (↑(-2 * π * u * (T/10 * x)) * Complex.I)) =
        Complex.exp (-(laplacePoint ε (frequency T t u) * x)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      unfold laplacePoint frequency
      push_cast
      ring
    rw [laplaceKernel, ← he]
    ring
  · intro u hu
    have hzero : ψ u = 0 := by
      by_contra h
      exact hu (hs h)
    simp [hzero]

private lemma laplace_product_integrable (ψ : ℝ → ℝ) (hc : Continuous ψ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (T t : ℝ) :
    Integrable (Function.uncurry (fun x u : ℝ =>
      laplaceKernel δ (laplacePoint ε (frequency T t u)) x * (ψ u : ℂ)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  have hi : IntegrableOn (fun u => (ψ u : ℂ)) (Icc (-1 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp hc).integrableOn_Icc
  refine ((laplace_integrable hδ hε).norm.mul_prod hi.norm).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hx : Continuous (fun p : ℝ × ℝ => p.1 ^ δ) :=
      (Real.continuous_rpow_const hδ).comp continuous_fst
    unfold Function.uncurry laplaceKernel laplacePoint frequency
    fun_prop
  · filter_upwards with p
    simp [Function.uncurry, laplaceKernel, Complex.norm_exp, laplacePoint_re,
      Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma laplace_regularized (ψ : ℝ → ℝ) (hc : Continuous ψ)
    (hs : Function.support ψ ⊆ Icc (-1 : ℝ) 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (T t : ℝ) :
    (∫ x : ℝ in Ioi 0, (↑(Real.exp (-(ε * x))) : ℂ) * ((↑(x ^ δ) : ℂ) *
      Complex.exp (↑(2 * π * ((10*T + t) * x)) * Complex.I) *
      𝓕 (fun u => (ψ u : ℂ)) (T/10 * x))) =
    ∫ u in Icc (-1 : ℝ) 1, laplaceValue δ ε (frequency T t u) * (ψ u : ℂ) := by
  simp_rw [laplace_expand ψ hs]
  rw [integral_integral_swap (laplace_product_integrable ψ hc hδ hε T t)]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  rw [integral_mul_const]
  have hz : 0 < (laplacePoint ε (frequency T t u)).re := by rwa [laplacePoint_re]
  exact congrArg (fun v : ℂ => v * (ψ u : ℂ)) (laplace_rpow hδ hz)

/-- Exact Laplace evaluation (Lemma 2.5). Positivity and normalization of the
cutoff are only needed for the separate bounds on the real amplitude. -/
theorem laplace_identity (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ ⊆ Icc (-1 : ℝ) 1)
    {δ T t : ℝ} (hδ : 0 ≤ δ) (hT : 1 ≤ T) (ht : |t| ≤ T) :
    (∫ σ : ℝ in Ioi 0, (↑(σ ^ δ) : ℂ) *
      Complex.exp (↑(2 * π * ((10*T + t) * σ)) * Complex.I) *
      𝓕 (fun u => (ψ u : ℂ)) (T/10 * σ)) =
      laplaceConst δ * ↑(amplitude ψ δ T t) := by
  have ha : T / 10 ≠ 0 := by linarith
  have hi := laplace_integrand_integrable ψ hψ hs hδ ha (10*T + t)
  refine tendsto_nhds_unique (laplace_damping_limit hi) ?_
  refine (laplace_amplitude_limit ψ hψ.continuous hδ hT ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (laplace_regularized ψ hψ.continuous hs hδ hε T t).symm

end Stein
